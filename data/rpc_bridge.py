#!/usr/bin/env python3
"""AI SLOP AHEAD"""

"""rpc_bridge.py - push lust's published CS2 state to Discord Rich Presence.

The Lua side (discord_presence.lua) writes
    <CS2>/game/csgo/lust/scripts/data/discord_presence.presence.json
this bridge finds that file, watches it, and speaks Discord's local IPC
protocol (no third-party packages needed).

Setup:
  1. Create an application at https://discord.com/developers/applications
     (any name; it only hosts your logo).
  2. General Information -> App Icon -> upload lust.png.
  3. Copy its Application ID into APP_ID below.
  4. python rpc_bridge.py --install   (autoload, see below)
     or python rpc_bridge.py          (run by hand)

Autoload: lust's Lua sandbox cannot spawn processes, so this file registers a
hidden logon launcher in the Startup folder. It stays dormant (no Discord
connection) until the Lua script writes an active state, which is the moment
the script runs in Lust. --uninstall removes it and stops the running copy.

How the override works:
  Discord keys an activity by application id, and its game detection already
  owns 1158877933042143272 ("Counter-Strike 2"). Connecting under that same id
  makes SET_ACTIVITY edit the existing CS2 card instead of adding a second one
  Discord will not show. The card's large image is your own app's icon, fetched
  from Discord's CDN as a plain URL, so no Rich Presence art assets are needed.
"""

import atexit
import json
import os
import re
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
import urllib.request
import uuid

try:
    import ctypes
    import msvcrt
except ImportError:  # pragma: no cover - windows only
    raise SystemExit("rpc_bridge.py runs on Windows: Discord IPC uses named pipes.")

_KERNEL32 = ctypes.WinDLL("kernel32", use_last_error=True)
_KERNEL32.PeekNamedPipe.argtypes = (
    ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32,
    ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32), ctypes.c_void_p,
)
_KERNEL32.PeekNamedPipe.restype = ctypes.c_int
_KERNEL32.CreateMutexW.argtypes = (ctypes.c_void_p, ctypes.c_int, ctypes.c_wchar_p)
_KERNEL32.CreateMutexW.restype = ctypes.c_void_p
_KERNEL32.OpenProcess.argtypes = (ctypes.c_uint32, ctypes.c_int, ctypes.c_uint32)
_KERNEL32.OpenProcess.restype = ctypes.c_void_p
_KERNEL32.QueryFullProcessImageNameW.argtypes = (
    ctypes.c_void_p, ctypes.c_uint32, ctypes.c_wchar_p,
    ctypes.POINTER(ctypes.c_uint32),
)
_KERNEL32.QueryFullProcessImageNameW.restype = ctypes.c_int
_KERNEL32.CloseHandle.argtypes = (ctypes.c_void_p,)

_MUTEX = None
_WATCH_MUTEX = None
PID_FILE = os.path.join(tempfile.gettempdir(), "lust_discord_presence.pid")
WATCH_PID_FILE = os.path.join(tempfile.gettempdir(), "lust_discord_presence_watch.pid")
STARTUP_ENTRY = "LustDiscordPresence.vbs"
WATCH_IDLE_GRACE = 20.0       # seconds inactive before the bridge is stopped
WATCH_RETRY_SECONDS = 30.0    # spawn backoff if the bridge exits immediately

# Your Discord application: used only to source the logo (its app icon).
APP_ID = "1581415531062497363"

# Counter-Strike 2's application id from Discord's detectable-games list.
CS2_APP_ID = "1158877933042143272"
# False: connect with APP_ID, so the header icon is your app's icon (the
# lust.rip logo). True: connect as Counter-Strike 2, which replaces the detected
# game card but forces Counter-Strike 2's icon in the header.
USE_GAME_APP_ID = False
# Header name shown for the activity; empty uses the application's own name.
ACTIVITY_NAME = "Counter-Strike 2"

# Small image: the padded lust.rip mark, hosted in the project repo. Discord
# crops the small-image slot to a circle, and the original 91x120 artwork lost
# its top and bottom; this copy is the mark at 76% on a transparent 256x256
# canvas, so the whole logo fits. The same file is copied/downloaded into the
# data folder as lust_small.png.
REPO_BASE = ("https://raw.githubusercontent.com/halibaes/"
             "lust.rip-discord-rich-presence/main/data")
LOGO_URL = f"{REPO_BASE}/lust_small.png"
LOGO_FORMAT = "webp"          # app-icon format from Discord's CDN: webp, png or jpg
LOGO_TEXT = "lust.rip"        # hover text on the small image

# Large image: Counter-Strike 2's own icon. Leave empty to pull it from
# Discord's API; set a URL to pin a specific image instead.
CS2_LOGO_URL = ""
CS2_TEXT = "Counter-Strike 2"  # hover text on the large image
CS2_ICON_FALLBACK = (
    "https://cdn.discordapp.com/app-icons/1158877933042143272/"
    "558f5a26ecb3b17c3dea3d15c1df537a.webp?size=256"
)

# Large image: the current map's artwork when available, otherwise the game
# icon. Source: MurkyYT/cs2-map-icons, extracted from the CS2 depot on every
# Valve update (512x512 icons, 1024x1024 radars).
MAP_IMAGES = True
MAP_IMAGE_KIND = "icon"      # "icon" (artwork) or "radar" (top-down)
MAP_IMAGE_URLS = {
    "icon": "https://raw.githubusercontent.com/MurkyYT/cs2-map-icons/main/images/{map}.png",
    "radar": ("https://raw.githubusercontent.com/MurkyYT/cs2-map-icons/main/"
              "images/radars/{map}_radar_psd.png"),
}

BUTTON_LABEL = "lust.rip"
BUTTON_URL = "https://lust.rip"

POLL_SECONDS = 2.0            # how often the JSON is checked
RESEND_SECONDS = 20.0         # re-assert the activity (discord allows ~5/20s)
RECONNECT_SECONDS = 10.0      # minimum gap between IPC connection attempts
STALE_AFTER = 90.0            # clear the presence if CS2 stops heartbeating

STORE_NAME = "discord_presence.presence.json"

# Leave as None to auto-discover; or set an explicit path.
STORE_PATH = None


# --------------------------------------------------------------------------
# Finding the store file
# --------------------------------------------------------------------------

def _steam_library_roots():
    candidates = []
    try:
        import winreg

        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Valve\Steam") as key:
            steam = winreg.QueryValueEx(key, "SteamPath")[0].replace("/", "\\")
        candidates.append(steam)

        vdf = os.path.join(steam, "steamapps", "libraryfolders.vdf")
        if os.path.isfile(vdf):
            with open(vdf, "r", encoding="utf-8", errors="ignore") as fh:
                for match in re.finditer(r'"path"\s+"([^"]+)"', fh.read()):
                    candidates.append(match.group(1).replace("\\\\", "\\"))
    except Exception:
        pass

    for env in ("ProgramFiles(x86)", "ProgramFiles"):
        base = os.environ.get(env)
        if base:
            candidates.append(os.path.join(base, "Steam"))

    roots = []
    for candidate in candidates:
        common = os.path.join(candidate, "steamapps", "common")
        if os.path.isdir(common) and common not in roots:
            roots.append(common)
    return roots


def _data_candidates(base):
    return (
        os.path.join("lust", "scripts", "data"),
        os.path.join("game", "csgo", "lust", "scripts", "data"),
        os.path.join("csgo", "lust", "scripts", "data"),
    )


def find_store():
    if STORE_PATH:
        return STORE_PATH

    for root in _steam_library_roots():
        base = os.path.join(root, "Counter-Strike Global Offensive")
        if not os.path.isdir(base):
            continue

        # The usual layouts first; a short walk covers custom installs.
        for rel in _data_candidates(base):
            candidate = os.path.join(base, rel, STORE_NAME)
            if os.path.isfile(candidate):
                return candidate

        base_depth = base.rstrip(os.sep).count(os.sep)
        for dirpath, dirnames, filenames in os.walk(base):
            if dirpath.count(os.sep) - base_depth > 6:
                dirnames[:] = []
                continue
            if STORE_NAME in filenames and os.path.basename(dirpath).lower() == "data":
                parts = [p.lower() for p in dirpath.split(os.sep)]
                if "lust" in parts and "scripts" in parts:
                    return os.path.join(dirpath, STORE_NAME)
    return None


def find_data_dir():
    """The Lua's data folder: lust\\scripts\\data next to the script itself."""
    if STORE_PATH:
        folder = os.path.dirname(STORE_PATH)
        if os.path.isdir(folder):
            return folder

    for root in _steam_library_roots():
        base = os.path.join(root, "Counter-Strike Global Offensive")
        if not os.path.isdir(base):
            continue
        for rel in _data_candidates(base):
            candidate = os.path.join(base, rel)
            if os.path.isdir(candidate):
                return candidate

        base_depth = base.rstrip(os.sep).count(os.sep)
        for dirpath, dirnames, _filenames in os.walk(base):
            if dirpath.count(os.sep) - base_depth > 6:
                dirnames[:] = []
                continue
            parts = [p.lower() for p in dirpath.split(os.sep)]
            if (os.path.basename(dirpath).lower() == "data"
                    and "lust" in parts and "scripts" in parts):
                return dirpath
    return ""


def load_state(path):
    try:
        with open(path, "r", encoding="utf-8") as fh:
            state = json.load(fh)
        return state if isinstance(state, dict) else None
    except (OSError, ValueError):
        return None  # mid-write or gone; the next poll retries


# --------------------------------------------------------------------------
# Logo: an image URL (png/jpg/webp/gif) or your app's icon from Discord's CDN
# --------------------------------------------------------------------------

def logo_format():
    fmt = (LOGO_FORMAT or "").strip().lower().lstrip(".")
    if fmt == "jpeg":
        fmt = "jpg"
    if fmt not in ("webp", "png", "jpg"):
        print(f"LOGO_FORMAT {LOGO_FORMAT!r} is not served by Discord's CDN; using webp",
              file=sys.stderr)
        return "webp"
    return fmt


def normalize_logo_url(url):
    url = (url or "").strip()
    if not url:
        return ""
    if url.startswith("mp:"):
        return url
    if url.startswith("//"):
        url = "https:" + url
    elif "://" not in url:
        url = "https://" + url
    if not url.lower().startswith(("http://", "https://")):
        print(f"logo URL ignored (not http/https): {url}", file=sys.stderr)
        return ""
    return url


def logo_reachable(url):
    """Discord proxies external images, so a dead link would render as nothing."""
    if url.startswith("mp:"):
        return True
    request = urllib.request.Request(
        url, headers={"User-Agent": "lust-discord-presence/1.0"})
    try:
        with urllib.request.urlopen(request, timeout=8) as response:
            kind = (response.headers.get("Content-Type") or "").split(";")[0].strip()
            size = response.headers.get("Content-Length") or "?"
            print(f"logo check: {url} ({response.status}, {kind or 'unknown'}, {size} bytes)")
            return kind.startswith("image/")
    except Exception as exc:
        print(f"logo fetch failed ({exc})", file=sys.stderr)
        return False


def app_icon_url(app_id):
    """Discord's public app-icon endpoint: no auth, returns the icon hash."""
    request = urllib.request.Request(
        f"https://discord.com/api/v10/applications/{app_id}/rpc",
        headers={"User-Agent": "lust-discord-presence/1.0"},
    )
    with urllib.request.urlopen(request, timeout=10) as response:
        icon = json.load(response).get("icon")
    if not icon:
        raise LookupError("application has no icon")
    return (f"https://cdn.discordapp.com/app-icons/{app_id}/{icon}."
            f"{logo_format()}?size=256")


def resolve_logo():
    url = normalize_logo_url(LOGO_URL)
    if url and logo_reachable(url):
        return url
    if url:
        print("falling back to your application's icon", file=sys.stderr)
    if APP_ID.startswith("PUT_"):
        return ""

    try:
        return app_icon_url(APP_ID)
    except LookupError:
        print("your application has no app icon; upload one under General Information",
              file=sys.stderr)
    except Exception as exc:
        print(f"app icon lookup failed ({exc})", file=sys.stderr)
    return ""


def resolve_cs2_logo():
    url = normalize_logo_url(CS2_LOGO_URL)
    if url and logo_reachable(url):
        return url
    if url:
        print("falling back to Counter-Strike 2's app icon", file=sys.stderr)

    try:
        return app_icon_url(CS2_APP_ID)
    except Exception as exc:
        print(f"could not fetch the Counter-Strike 2 icon ({exc}); "
              f"using the bundled URL known to work", file=sys.stderr)
        return CS2_ICON_FALLBACK


_MAP_IMAGE_CACHE = {}


def map_image_url(map_name):
    """Artwork for the map being played; empty when the map has none."""
    if not MAP_IMAGES or not map_name:
        return ""
    if map_name in _MAP_IMAGE_CACHE:
        return _MAP_IMAGE_CACHE[map_name]

    template = MAP_IMAGE_URLS.get(MAP_IMAGE_KIND) or MAP_IMAGE_URLS["icon"]
    url = template.format(map=map_name)
    request = urllib.request.Request(
        url, headers={"User-Agent": "lust-discord-presence/1.0"})
    try:
        with urllib.request.urlopen(request, timeout=8) as response:
            kind = (response.headers.get("Content-Type") or "").split(";")[0].strip()
            ok = kind.startswith("image/")
    except Exception:
        ok = False

    _MAP_IMAGE_CACHE[map_name] = url if ok else ""
    if ok:
        print(f"map image: {url}")
    else:
        print(f"map image: none for {map_name}; using the game icon")
    return _MAP_IMAGE_CACHE[map_name]


# --------------------------------------------------------------------------
# Discord IPC (opcodes over \\.\pipe\discord-ipc-N)
# --------------------------------------------------------------------------

def _open_pipe(path):
    return open(path, "r+b", buffering=0)


class DiscordIPC:
    """Synchronous named-pipe client.

    Windows serializes I/O on a synchronous pipe handle: a blocking read in a
    background thread held the connection until Discord's 10 s handshake
    timeout fired, so the handshake never arrived and the loop reconnected
    forever. PeekNamedPipe reports whether a frame is waiting, so reads only
    happen when they cannot block and writes never sit behind one.
    """

    def __init__(self, client_id):
        self.client_id = str(client_id)
        self.pipe = None
        self.handle = None
        self.pipe_name = ""
        self.buffer = b""
        self.last_error = ""

    # -- connection --------------------------------------------------------

    def connect(self):
        self.close()
        self.last_error = ""
        errors = []
        for index in range(10):
            path = rf"\\.\pipe\discord-ipc-{index}"
            try:
                pipe = _open_pipe(path)
            except OSError as exc:
                errors.append(exc)
                continue

            self.pipe = pipe
            self.handle = msvcrt.get_osfhandle(pipe.fileno())
            self.pipe_name = f"discord-ipc-{index}"
            self.buffer = b""

            if not self._send(0, {"v": 1, "client_id": self.client_id}):
                errors.append(OSError(self.last_error or "handshake write failed"))
                continue

            if self._wait_ready(3.0):
                return True
            errors.append(OSError(self.last_error or "no handshake reply"))

        self.last_error = (
            f"no usable discord-ipc-0..9 pipe ({errors[0]})" if errors
            else "no discord-ipc-0..9 pipe found - is the desktop app running?"
        )
        return False

    def _wait_ready(self, seconds):
        deadline = time.time() + seconds
        while time.time() < deadline:
            if self.pipe is None:
                return False
            frames = self.poll(0.0)
            if frames is None:
                return False
            for payload in frames:
                if payload.get("evt") == "READY":
                    return True
            time.sleep(0.01)
        return self.pipe is not None

    def close(self):
        pipe, self.pipe = self.pipe, None
        self.handle = None
        self.buffer = b""
        if pipe is not None:
            try:
                pipe.close()
            except OSError:
                pass

    @property
    def alive(self):
        return self.pipe is not None

    # -- wire format -------------------------------------------------------

    def _send(self, op, payload):
        if self.pipe is None:
            return False
        data = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        try:
            self.pipe.write(struct.pack("<II", op, len(data)) + data)
            return True
        except (OSError, ValueError, AttributeError):
            self._fail("write failed")
            return False

    def _pending(self):
        count = ctypes.c_uint32(0)
        ok = _KERNEL32.PeekNamedPipe(
            ctypes.c_void_p(self.handle), None, 0, None,
            ctypes.byref(count), None)
        return count.value if ok else -1

    def _drain(self):
        frames = []
        while len(self.buffer) >= 8:
            op, length = struct.unpack("<II", self.buffer[:8])
            if len(self.buffer) < 8 + length:
                break
            body, self.buffer = self.buffer[8:8 + length], self.buffer[8 + length:]
            try:
                payload = json.loads(body)
            except ValueError:
                continue
            if not isinstance(payload, dict):
                continue
            if op == 4 or ("code" in payload and "message" in payload) \
                    or payload.get("evt") == "ERROR":
                print(f"discord error: {payload}", file=sys.stderr)
                self.last_error = str(payload.get("message") or payload)
                continue
            frames.append(payload)
        return frames

    def poll(self, seconds=0.0):
        """Read waiting frames; returns None once the pipe is gone."""
        if self.pipe is None:
            return None
        deadline = time.time() + seconds
        frames = []
        while True:
            pending = self._pending()
            if pending < 0:
                self._fail("connection lost")
                return None
            if pending:
                try:
                    chunk = self.pipe.read(pending)
                except (OSError, ValueError):
                    self._fail("read failed")
                    return None
                if not chunk:
                    self._fail("connection closed")
                    return None
                self.buffer += chunk
            frames.extend(self._drain())
            if time.time() >= deadline:
                return frames
            time.sleep(0.01)

    def _fail(self, message):
        self.last_error = message
        self.close()

    # -- activity ----------------------------------------------------------

    def set_activity(self, activity):
        ok = self._send(1, {
            "cmd": "SET_ACTIVITY",
            "args": {"pid": os.getpid(), "activity": activity},
            "nonce": str(uuid.uuid4()),
        })
        if ok:
            self.poll(0.1)  # surface an error reply without waiting for the next tick
        return ok


# --------------------------------------------------------------------------
# Building the activity from the published state
# --------------------------------------------------------------------------

def build_activity(state, logo="", game_logo=""):
    if not state:
        return None
    if state.get("active") is False:
        return None

    updated = float(state.get("updated") or 0)
    if updated <= 0 or time.time() - updated > STALE_AFTER:
        return None

    in_match = bool(state.get("in_match"))
    map_name = (state.get("map_pretty") or "").strip()
    mode_name = (state.get("mode_pretty") or "").strip()

    # Fields the dropdown publishes; stores from older versions have no flags.
    show_name = state.get("show_name")
    show_map = state.get("show_map")
    show_uid = state.get("show_uid")
    show_name = True if show_name is None else bool(show_name)
    show_map = True if show_map is None else bool(show_map)
    show_uid = False if show_uid is None else bool(show_uid)

    try:
        uid = int(state.get("uid") or 0)
    except (TypeError, ValueError):
        uid = 0

    details = ""
    if show_name:
        details = (state.get("name") or "").strip() or "lust user"
        if show_uid and uid > 0:
            details += f" (UID {uid})"
    elif show_uid and uid > 0:
        details = f"UID {uid}"

    parts = []
    if show_map:
        if in_match and map_name:
            parts.append("Playing " + map_name + (f" · {mode_name}" if mode_name else ""))
        else:
            parts.append("In the menus")

    activity = {"buttons": [{"label": BUTTON_LABEL, "url": BUTTON_URL}]}
    if ACTIVITY_NAME:
        activity["name"] = ACTIVITY_NAME
    if details:
        activity["details"] = details
    if parts:
        activity["state"] = " · ".join(parts)

    # Large image: the current map's artwork only while the Map field is on,
    # otherwise (or when the map has none) the game icon. Small image: the
    # lust.rip logo.
    map_icon = ""
    if in_match and show_map:
        map_icon = map_image_url((state.get("map") or "").strip())
    large = map_icon or game_logo

    assets = {}
    if large:
        assets["large_image"] = large
        assets["large_text"] = (map_name or CS2_TEXT) if map_icon else CS2_TEXT
    if logo:
        assets["small_image"] = logo
        assets["small_text"] = LOGO_TEXT
    if assets:
        activity["assets"] = assets

    started = int(state.get("started") or 0)
    if in_match and started > 0:
        activity["timestamps"] = {"start": started}

    return activity


# --------------------------------------------------------------------------
# Autostart: run hidden at logon, dormant until the Lua script publishes
# --------------------------------------------------------------------------

def acquire_single_instance():
    """One bridge per session; a second copy would only fight for the activity."""
    global _MUTEX
    _MUTEX = _KERNEL32.CreateMutexW(None, False, "Local\\LustDiscordPresence")
    if not _MUTEX:
        return True  # cannot tell, so do not block the bridge
    return ctypes.get_last_error() != 183  # ERROR_ALREADY_EXISTS


def _read_pid_file(path):
    try:
        with open(path, "r", encoding="ascii") as fh:
            return int(fh.read().strip())
    except (OSError, ValueError):
        return 0


def _write_pid_file(path):
    try:
        with open(path, "w", encoding="ascii") as fh:
            fh.write(str(os.getpid()))
    except OSError:
        pass
    atexit.register(_clear_pid_file, path)


def _clear_pid_file(path):
    if _read_pid_file(path) != os.getpid():
        return
    try:
        os.remove(path)
    except OSError:
        pass


def _remove_pid_file(path):
    try:
        os.remove(path)
    except OSError:
        pass


def _read_pid():
    return _read_pid_file(PID_FILE)


def _write_pid():
    _write_pid_file(PID_FILE)


def _clear_pid():
    _clear_pid_file(PID_FILE)


def _pythonw():
    exe = sys.executable
    quiet = os.path.join(os.path.dirname(exe), "pythonw.exe")
    return quiet if os.path.isfile(quiet) else exe


LOCAL_LOGO = "lust_small.png"


def ensure_local_logo(folder=None):
    """Keep a copy of the small-image source beside the bridge."""
    folder = folder or os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(folder, LOCAL_LOGO)
    if os.path.isfile(path):
        return path

    url = normalize_logo_url(LOGO_URL)
    if not url or url.startswith("mp:"):
        return ""

    request = urllib.request.Request(
        url, headers={"User-Agent": "lust-discord-presence/1.0"})
    try:
        with urllib.request.urlopen(request, timeout=10) as response:
            data = response.read()
    except Exception as exc:
        print(f"could not download {LOCAL_LOGO}: {exc}", file=sys.stderr)
        return ""

    if not data.startswith(b"\x89PNG\r\n\x1a\n"):
        print(f"{LOCAL_LOGO}: not a PNG, nothing saved", file=sys.stderr)
        return ""
    try:
        with open(path, "wb") as fh:
            fh.write(data)
    except OSError as exc:
        print(f"could not save {LOCAL_LOGO}: {exc}", file=sys.stderr)
        return ""
    print(f"downloaded: {path}")
    return path


def _startup_entry():
    appdata = os.environ.get("APPDATA")
    if not appdata:
        return ""
    return os.path.join(appdata, "Microsoft", "Windows", "Start Menu",
                        "Programs", "Startup", STARTUP_ENTRY)


def _is_python(pid):
    process_query_limited = 0x1000
    handle = _KERNEL32.OpenProcess(process_query_limited, False, pid)
    if not handle:
        return False
    try:
        size = ctypes.c_uint32(1024)
        buffer = ctypes.create_unicode_buffer(size.value)
        ok = _KERNEL32.QueryFullProcessImageNameW(
            handle, 0, buffer, ctypes.byref(size))
        return bool(ok) and os.path.basename(buffer.value).lower().startswith("python")
    finally:
        _KERNEL32.CloseHandle(handle)


def _stop_recorded():
    pid = _read_pid()
    if not pid:
        return 0
    try:
        if _is_python(pid):
            os.kill(pid, signal.SIGTERM)
            print(f"stopped bridge (pid {pid})")
            time.sleep(0.3)
    except OSError:
        pass
    try:
        os.remove(PID_FILE)
    except OSError:
        pass
    return pid


def _acquire_watch_lock():
    global _WATCH_MUTEX
    _WATCH_MUTEX = _KERNEL32.CreateMutexW(None, False, "Local\\LustDiscordPresenceWatch")
    if not _WATCH_MUTEX:
        return True
    return ctypes.get_last_error() != 183  # ERROR_ALREADY_EXISTS


def _is_active(state):
    if not state or state.get("active") is False:
        return False
    try:
        updated = float(state.get("updated") or 0)
    except (TypeError, ValueError):
        return False
    return updated > 0 and time.time() - updated <= STALE_AFTER


def watch():
    """Start the bridge from this directory as soon as the Lua publishes."""
    if not _acquire_watch_lock():
        print("another watcher is already running", file=sys.stderr)
        return 0

    _write_pid_file(WATCH_PID_FILE)
    script = os.path.abspath(__file__)
    child = None
    last_active = 0.0
    next_spawn = 0.0
    store = None
    last_lookup = 0.0
    print("watching for an active presence to start the bridge ...")

    while True:
        now = time.time()
        if store is None or not os.path.isfile(store):
            if now - last_lookup >= 5.0:
                last_lookup = now
                store = find_store()
        state = load_state(store) if store and os.path.isfile(store) else None

        if _is_active(state):
            last_active = now
            if child is None or child.poll() is not None:
                child = None
                if now >= next_spawn:
                    child = subprocess.Popen(
                        [_pythonw(), script],
                        creationflags=(subprocess.DETACHED_PROCESS
                                       | subprocess.CREATE_NEW_PROCESS_GROUP),
                        close_fds=True,
                    )
                    next_spawn = now + WATCH_RETRY_SECONDS
                    print("started bridge")
        elif child is not None and child.poll() is None:
            if now - last_active >= WATCH_IDLE_GRACE:
                child.terminate()
                try:
                    child.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    child.kill()
                child = None
                print("stopped bridge")

        time.sleep(2)


def _stop_watch():
    pid = _read_pid_file(WATCH_PID_FILE)
    if pid:
        try:
            if _is_python(pid):
                os.kill(pid, signal.SIGTERM)
                print(f"stopped watcher (pid {pid})")
                time.sleep(0.3)
        except OSError:
            pass
    _remove_pid_file(WATCH_PID_FILE)


def _legacy_target():
    """Where --install used to copy the bridge; cleaned up on install/uninstall."""
    base = os.environ.get("LOCALAPPDATA") or os.path.expanduser("~")
    folder = os.path.join(base, "LustDiscordPresence")
    return folder, os.path.join(folder, "rpc_bridge.py")


def _remove_legacy(keep=""):
    folder, target = _legacy_target()
    if keep and os.path.normcase(target) == os.path.normcase(keep):
        return
    try:
        os.remove(target)
    except OSError:
        pass
    try:
        os.rmdir(folder)
    except OSError:
        pass


def install():
    source = os.path.abspath(__file__)
    data_dir = find_data_dir()
    if not data_dir:
        print("cannot find lust\\scripts\\data - load discord_presence.lua once, "
              "or set STORE_PATH", file=sys.stderr)
        return 1

    target = os.path.join(data_dir, "rpc_bridge.py")
    logo_target = os.path.join(data_dir, "lust_small.png")
    logo_source = os.path.join(os.path.dirname(source), "lust_small.png")
    entry = _startup_entry()
    if not entry:
        print("APPDATA is not set; cannot locate the Startup folder", file=sys.stderr)
        return 1

    try:
        if os.path.normcase(source) != os.path.normcase(target):
            shutil.copyfile(source, target)
        if (os.path.isfile(logo_source)
                and os.path.normcase(logo_source) != os.path.normcase(logo_target)):
            shutil.copyfile(logo_source, logo_target)
        os.makedirs(os.path.dirname(entry), exist_ok=True)
        content = (
            'Set sh = CreateObject("WScript.Shell")\r\n'
            f'sh.Run """{_pythonw()}"" ""{target}"" --watch", 0, False\r\n'
        )
        with open(entry, "w", encoding="utf-8", newline="") as fh:
            fh.write(content)
    except OSError as exc:
        print(f"install failed: {exc}", file=sys.stderr)
        return 1

    ensure_local_logo(data_dir)
    print(f"installed: {target}")
    if os.path.isfile(logo_target):
        print(f"logo: {logo_target}")
    print(f"autoload registered: {entry}")

    # A copy from a previous install would ignore the freshly copied file, so
    # stop it first (Discord drops its activity when the pipe closes).
    _stop_watch()
    _stop_recorded()
    _remove_legacy(target)

    subprocess.Popen(
        [_pythonw(), target, "--watch"],
        creationflags=subprocess.DETACHED_PROCESS | subprocess.CREATE_NEW_PROCESS_GROUP,
        close_fds=True,
    )
    print("watcher started: the bridge launches from here when the Lua script runs")
    return 0


def uninstall():
    entry = _startup_entry()
    if entry and os.path.isfile(entry):
        try:
            os.remove(entry)
            print(f"autoload removed: {entry}")
        except OSError as exc:
            print(f"could not remove {entry}: {exc}", file=sys.stderr)
    else:
        print("no autoload entry found")

    _stop_watch()
    _stop_recorded()

    data_dir = find_data_dir()
    if data_dir:
        for name in ("rpc_bridge.py", "lust_small.png"):
            path = os.path.join(data_dir, name)
            try:
                os.remove(path)
                print(f"removed: {path}")
            except OSError:
                pass

    _remove_legacy()
    return 0


# --------------------------------------------------------------------------
# Main loop
# --------------------------------------------------------------------------

def main():
    if APP_ID.startswith("PUT_"):
        print("Set APP_ID to your Discord application's ID first (see the header).",
              file=sys.stderr)
        return 1

    client_id = CS2_APP_ID if USE_GAME_APP_ID else APP_ID

    if not acquire_single_instance():
        print("another rpc_bridge.py is already running", file=sys.stderr)
        return 0
    _write_pid()

    ensure_local_logo()

    logo = resolve_logo()
    game_logo = resolve_cs2_logo()
    print(f"small image: {logo or '(none)'}")
    print(f"large image: {game_logo or '(none)'}")

    ipc = DiscordIPC(client_id)
    store = None
    sent = object()  # sentinel: force the first push
    last_push = 0.0
    last_attempt = 0.0
    announced = False
    warned = False

    print("watching for discord_presence.presence.json ...")
    while True:
        if store is None or not os.path.isfile(store):
            found = find_store()
            if found:
                if found != store:
                    print(f"store: {found}")
                store = found
            else:
                time.sleep(POLL_SECONDS * 2)
                continue

        activity = build_activity(load_state(store), logo, game_logo)

        if activity is None:
            # Dormant: the script is off, unloaded or stale. Drop the Discord
            # connection instead of holding it open and re-sending clears.
            if ipc.alive:
                ipc.set_activity(None)
                ipc.close()
                sent = object()
                print("presence cleared")
            time.sleep(POLL_SECONDS)
            continue

        if ipc.alive:
            ipc.poll(0.0)  # drain replies/events and notice a closed pipe

        if not ipc.alive:
            # Reconnect quietly and never faster than RECONNECT_SECONDS, so a
            # flapping pipe cannot flood the terminal.
            if time.time() - last_attempt < RECONNECT_SECONDS:
                time.sleep(POLL_SECONDS)
                continue
            last_attempt = time.time()
            if not ipc.connect():
                if not warned:
                    print(f"discord: {ipc.last_error}; retrying quietly",
                          file=sys.stderr)
                    warned = True
                continue
            warned = False
            sent = object()  # new pipe: resend whatever we have
            if not announced:
                print(f"discord: connected on {ipc.pipe_name} as {client_id}")
                announced = True

        now = time.time()
        if activity != sent or now - last_push >= RESEND_SECONDS:
            ok = ipc.set_activity(activity)
            last_push = now
            if ok:
                if activity != sent:
                    if activity is None:
                        print("presence cleared")
                    else:
                        label = " / ".join(
                            part for part in (activity.get("details"),
                                              activity.get("state")) if part)
                        print(f"presence: {label or '(images only)'}")
                sent = activity
            else:
                sent = object()  # pipe died; reconnect and resend

        time.sleep(POLL_SECONDS)


if __name__ == "__main__":
    if "--install" in sys.argv:
        sys.exit(install())
    if "--uninstall" in sys.argv:
        sys.exit(uninstall())
    if "--watch" in sys.argv:
        try:
            sys.exit(watch())
        except KeyboardInterrupt:
            sys.exit(0)
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(0)

