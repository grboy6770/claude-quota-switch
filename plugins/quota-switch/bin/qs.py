#!/usr/bin/python3
"""claude-quota-switch — move registered Orca Claude sessions to another signed-in account
when the weekly usage of their account reaches a threshold, and resume the same conversation.

Subcommands: register | unregister | status | tick | usage | manual <sid8> | install | uninstall
Design: design_quota-switch.md (ADR-1..11, §3 tick, §3a reconciliation table, §4 procedures, §5 verify).
Standard library only. macOS only.
"""
import argparse
import calendar
import ctypes
import ctypes.util
import errno
import fcntl
import glob
import json
import os
import re
import shlex
import shutil
import signal
import stat
import struct
import subprocess
import sys
import time
import uuid

VERSION = "0.2.0"
PLUGIN_ID = "quota-switch@claude-quota-switch"
MARKET = "claude-quota-switch"
LABEL = "com.claude-quota-switch.watcher"
DEFAULT_HOME = os.path.expanduser("~/Library/Application Support/claude-quota-switch")
PLIST = os.path.expanduser(f"~/Library/LaunchAgents/{LABEL}.plist")
DEFAULT_ORCA = "/Applications/Orca.app/Contents/Resources/bin/orca"
UUID_RE = re.compile(r"^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$")
ORCA_SID_RE = re.compile(r"^[A-Za-z0-9_-]{8,80}$")
HANDLE_RE = re.compile(r"^term_[A-Za-z0-9-]{8,80}$")
SHELLS = {"zsh", "bash", "sh"}
TAIL_BYTES = 4 << 20
DEFAULTS = {
    "threshold": 90, "order": [], "probe_ttl": 300, "idle_settle_s": 15, "cooldown_s": 600,
    "max_retries": 3, "orca_bin": DEFAULT_ORCA, "claude_bin": "", "tick_budget_s": 300,
    "switch_budget_s": 420, "auto_consent_copy": True, "remind_interrupted": True, "relaunch_wait_s": 60,
    "consent_wait_s": 1800, "auto_watch": True,
}
USER_KEYS = ("threshold", "order", "auto_consent_copy", "remind_interrupted", "auto_watch")
TIMEOUT = {"orca": 30, "send": 60, "probe": 60, "osascript": 10, "plugin": 180}
# ADR-6 whitelist: flag -> takes a value?
FLAGS = {
    "--model": True, "--effort": True, "--permission-mode": True, "--dangerously-skip-permissions": False,
    "--add-dir": True, "--chrome": False, "--settings": True, "--plugin-dir": True, "--mcp-config": True,
    "--strict-mcp-config": False, "--append-system-prompt": True, "--agents": True, "--fallback-model": True,
}
DROP_WITH_VALUE = {"--resume", "-r", "--session-id"}
DROP_BARE = {"--continue", "-c"}
CONSENT_MARKERS = ("do you trust", "trust the files", "trust this folder", "yes, proceed", "bypass permissions mode",
                   "yes, i accept", "resume session", "enter to confirm", "esc to cancel", "esc to exit",
                   "belongs to another account", "copy this session to")  # matched case-insensitively
D1_MARK = "This session belongs to another account"  # Claude Code 2.1.346, measured 2026-12-15 (plan D6 F3)
D2_PREFIX = "Copy this session to "
ENTER_WAIT_S = 15
TYPE_WINDOW_S = 60  # D11 G3: the launcher is typed only this soon after the SIGTERM
SCREEN_TAIL = 20  # lines from the bottom that belong to the live TUI (input box, footer, a dialog)
AFTERCARE_KEYS = ("pid", "start", "sid", "chain", "status", "self", "request", "tabId", "enter", "reminded", "done",
                  "odd", "seen_dialog")
INPUT_MARKERS = ("│ >", "> ", "❯")

TEST = {"on": False}  # set by --test-home


# ---------------------------------------------------------------- secure state files (design §1)
class Fatal(Exception):
    pass


def home_dir(args=None):
    return STATE["home"]


STATE = {"home": DEFAULT_HOME}


def p(*parts):
    return os.path.join(STATE["home"], *parts)


def check_dir(path):
    """Create 0700 if missing; refuse symlink / foreign owner / unrepairable permissive mode."""
    try:
        os.mkdir(path, 0o700)
    except FileExistsError:
        pass
    st = os.lstat(path)
    import stat as _s
    if _s.S_ISLNK(st.st_mode) or not _s.S_ISDIR(st.st_mode):
        raise Fatal(f"state path is not a plain directory: {path}")
    if st.st_uid != os.getuid():
        raise Fatal(f"state path not owned by this user: {path}")
    if st.st_mode & 0o077:
        os.chmod(path, 0o700)
        if os.lstat(path).st_mode & 0o077:
            raise Fatal(f"state path permissions cannot be repaired: {path}")


def ensure_state():
    os.umask(0o077)
    check_dir(STATE["home"])
    for sub in ("inbox", "bin", "launch"):
        check_dir(p(sub))


def fsync_dir(d):
    try:
        fd = os.open(d, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    except OSError:
        pass


def create_file(path):
    return os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW, 0o600)


def write_bytes_atomic(path, data):
    d = os.path.dirname(path)
    tmp = os.path.join(d, f".tmp-{os.getpid()}-{uuid.uuid4().hex[:8]}")
    fd = create_file(tmp)
    try:
        os.write(fd, data)
        os.fsync(fd)
    finally:
        os.close(fd)
    os.replace(tmp, path)
    fsync_dir(d)


def write_json(path, obj):
    write_bytes_atomic(path, json.dumps(obj, ensure_ascii=False, indent=1).encode())


def read_json(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default
    except (OSError, ValueError):
        return default


def log(event, **fields):
    """ADR-11: callers pass only safe fields (ids, prefixes, counts, percentages)."""
    line = json.dumps({"ts": time.strftime("%Y-%m-%dT%H:%M:%S"), "event": event, **fields}, ensure_ascii=False)
    try:
        fd = os.open(p("log.ndjson"), os.O_CREAT | os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW, 0o600)
        try:
            os.write(fd, (line + "\n").encode())
        finally:
            os.close(fd)
    except OSError:
        sys.stderr.write(line + "\n")


class Flock:
    def __init__(self, name, blocking, timeout=300):
        self.path, self.blocking, self.timeout, self.fd = p(name), blocking, timeout, None

    def __enter__(self):
        self.fd = os.open(self.path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
        t0 = time.time()
        while True:
            try:
                fcntl.flock(self.fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return True
            except BlockingIOError:
                if not self.blocking or time.time() - t0 > self.timeout:
                    os.close(self.fd)
                    self.fd = None
                    return False
                time.sleep(0.2)

    def __exit__(self, *a):
        if self.fd is not None:
            fcntl.flock(self.fd, fcntl.LOCK_UN)
            os.close(self.fd)


def load_config():
    cfg = dict(DEFAULTS)
    cfg.update(read_json(p("config.json"), {}))
    return cfg


# ---------------------------------------------------------------- inbox (ADR-10)
def next_seq():
    with Flock("seq.lock", blocking=True, timeout=30) as ok:
        if not ok:
            raise Fatal("seq lock timeout")
        n = int(read_json(p("seq.json"), {"n": 0}).get("n", 0)) + 1
        write_json(p("seq.json"), {"n": n})
        return n


def publish(sid, op, body):
    inbox = p("inbox")
    data = json.dumps({**body, "sid": sid, "op": op}, ensure_ascii=False).encode()
    tmp = os.path.join(inbox, f".tmp-{os.getpid()}-{uuid.uuid4().hex[:8]}")
    fd = create_file(tmp)
    try:
        os.write(fd, data)
        os.fsync(fd)
    finally:
        os.close(fd)
    try:
        for _ in range(20):
            seq = next_seq()
            final = os.path.join(inbox, f"{seq:012d}.{sid}.{op}.json")
            try:
                os.link(tmp, final)
                fsync_dir(inbox)
                return seq
            except FileExistsError:
                continue
        raise Fatal("could not publish inbox request")
    finally:
        try:
            os.unlink(tmp)
        except OSError:
            pass


INBOX_RE = re.compile(r"^(\d{12})\.([0-9a-f-]{36})\.(watch|unwatch)\.json$")


def inbox_files():
    out = []
    try:
        names = os.listdir(p("inbox"))
    except OSError:
        return out
    for n in names:
        m = INBOX_RE.match(n)
        if m:
            out.append((int(m.group(1)), m.group(2), m.group(3), os.path.join(p("inbox"), n)))
        elif n.startswith(".tmp-"):
            fp = os.path.join(p("inbox"), n)
            try:
                if time.time() - os.lstat(fp).st_mtime > 3600:
                    os.unlink(fp)
            except OSError:
                pass
    return sorted(out)


def chain_of(entry):
    return list(entry.get("sid_chain") or []) + [entry["sid"]]


def cancelled(entry):
    if entry.get("cancelled"):
        return True
    ids = set(chain_of(entry))
    for seq, sid, op, _ in inbox_files():
        if sid in ids and op == "unwatch" and seq > entry.get("watch_seq", 0):
            return True
    return False


# ---------------------------------------------------------------- process inspection (ADR-3, ADR-5)
_libc = ctypes.CDLL(ctypes.util.find_library("c"), use_errno=True)


def _sysctl(mib, size):
    arr = (ctypes.c_int * len(mib))(*mib)
    buf = ctypes.create_string_buffer(size)
    sz = ctypes.c_size_t(size)
    if _libc.sysctl(arr, len(mib), buf, ctypes.byref(sz), None, 0) != 0:
        return None
    return buf.raw[:sz.value]


def kinfo(pid):
    """(start_sec, start_usec) from kinfo_proc.kp_proc.p_un.__p_starttime, or None."""
    if not isinstance(pid, int) or pid <= 1:
        return None
    raw = _sysctl([1, 14, 1, pid], 1024)  # CTL_KERN, KERN_PROC, KERN_PROC_PID
    if not raw or len(raw) < 16:
        return None
    sec, usec = struct.unpack_from("qi", raw, 0)
    if sec <= 0:
        return None
    return [int(sec), int(usec)]


def procargs(pid):
    """(exec_path, argv, env) via KERN_PROCARGS2, or None."""
    if not isinstance(pid, int) or pid <= 1:
        return None
    raw = _sysctl([1, 49, pid], 1 << 20)
    if not raw or len(raw) < 8:
        return None
    argc = struct.unpack_from("i", raw, 0)[0]
    rest = raw[4:]
    end = rest.find(b"\0")
    exe = rest[:end].decode("utf-8", "replace")
    i = end
    while i < len(rest) and rest[i] == 0:
        i += 1
    parts = rest[i:].split(b"\0")
    argv = [x.decode("utf-8", "surrogateescape") for x in parts[:argc]]
    env = {}
    for x in parts[argc:]:
        if not x:
            break
        k, _, v = x.decode("utf-8", "surrogateescape").partition("=")
        env[k] = v
    return exe, argv, env


def ps_field(pid, field):
    try:
        return subprocess.run(["/bin/ps", "-o", f"{field}=", "-p", str(pid)], capture_output=True,
                              text=True, timeout=10).stdout.strip()
    except Exception:
        return ""


def alive(pid):
    if not isinstance(pid, int) or pid <= 1:
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError as e:
        return e.errno == errno.EPERM


def children(pid):
    try:
        out = subprocess.run(["/usr/bin/pgrep", "-P", str(pid)], capture_output=True, text=True, timeout=10).stdout
        return [int(x) for x in out.split()]
    except Exception:
        return None


def parse_procstart(text):
    try:
        return calendar.timegm(time.strptime(text, "%a %b %d %H:%M:%S %Y"))
    except Exception:
        return None


def same_identity(pid, start):
    """True only if pid is alive with exactly this kernel start time (A2: errors = mismatch)."""
    if not isinstance(pid, int) or pid <= 1 or pid == os.getpid():
        return False
    k = kinfo(pid)
    return bool(k) and k == list(start)


# ---------------------------------------------------------------- binary provenance (plan D1/D4 re-gate)
_GROUPS = {}


def group_safe(gid):
    """True if every member of the group is root or this user (any other account, system ones included, is foreign).
    Members = GroupMembership + users whose primary group is gid; nested groups or lookup errors → unsafe."""
    if gid in _GROUPS:
        return _GROUPS[gid]
    import grp
    import pwd
    ok = False
    try:
        name = grp.getgrgid(gid).gr_name
        me = pwd.getpwuid(os.getuid()).pw_name
        rc, out, _ = run(["/usr/bin/dscl", ".", "-read", f"/Groups/{name}", "GroupMembership", "NestedGroups"], 10)
        members = set()
        nested = False
        for ln in (out or "").splitlines():
            if ln.startswith("GroupMembership:"):
                members.update(ln.split()[1:])
            if ln.startswith("NestedGroups:"):
                nested = True
        rc2, out2, _ = run(["/usr/bin/dscl", ".", "-list", "/Users", "PrimaryGroupID"], 10)
        if rc2 == 0:
            for ln in out2.splitlines():
                parts = ln.split()
                if len(parts) == 2 and parts[1] == str(gid):
                    members.add(parts[0])
        ok = rc2 == 0 and not nested and all(m in ("root", me) for m in members)
    except (KeyError, OSError):
        ok = False
    _GROUPS[gid] = ok
    return ok


def strict_writable(path):
    """True if anyone other than root or this user could modify path or any parent:
    foreign owner, world-writable (sticky or not), or group-writable by a group with other members."""
    cur = path
    while True:
        try:
            st = os.stat(cur)
        except OSError:
            return True
        if st.st_uid not in (0, os.getuid()) or st.st_mode & 0o002:
            return True
        if st.st_mode & 0o020 and not group_safe(st.st_gid):
            return True
        parent = os.path.dirname(cur)
        if parent == cur:
            return False
        cur = parent


def in_git_tree(path):
    cur = os.path.dirname(path)
    while True:
        if os.path.lexists(os.path.join(cur, ".git")):
            return True
        parent = os.path.dirname(cur)
        if parent == cur:
            return False
        cur = parent


def resolve_chain(path, hops=10):
    """Follow every symlink hop; -> [path, ..., final regular executable] or None (loop, missing, relative start)."""
    if not path or not os.path.isabs(path):
        return None
    chain, cur = [path], path
    for _ in range(hops):
        try:
            st = os.lstat(cur)
        except OSError:
            return None
        import stat as _s
        if _s.S_ISLNK(st.st_mode):
            nxt = os.readlink(cur)
            cur = os.path.normpath(os.path.join(os.path.dirname(cur), nxt))
            if cur in chain:
                return None
            chain.append(cur)
            continue
        if _s.S_ISREG(st.st_mode) and os.access(cur, os.X_OK):
            return chain
        return None
    return None


def codesign(path):
    """-> {'team','ident'} if `codesign --verify --strict` passes, else None."""
    rc, _, _ = run(["/usr/bin/codesign", "--verify", "--strict", path], 60)
    if rc != 0:
        return None
    rc, out, err = run(["/usr/bin/codesign", "-dv", path], 30)
    info = {}
    for ln in (err or "").splitlines() + (out or "").splitlines():
        k, _, v = ln.partition("=")
        if k == "TeamIdentifier":
            info["team"] = v.strip()
        elif k == "Identifier":
            info["ident"] = v.strip()
    return info if info.get("team") and info["team"] != "not set" else None


def app_of(path):
    m = re.match(r"^(/.+?\.app)/Contents/", path or "")
    return m.group(1) if m else None


def check_claude_bin(path, team=None, ident=None):
    """Every hop safe, final target signed (and matching the recorded signer when given). -> info or None."""
    chain = resolve_chain(path)
    if not chain:
        return None
    for hop in chain:
        if strict_writable(os.path.dirname(hop)) or in_git_tree(hop):
            return None
    if strict_writable(chain[-1]):
        return None
    info = codesign(chain[-1])
    if not info or (team and info["team"] != team) or (ident and info.get("ident") != ident):
        return None
    return info


def check_orca_bin(path, team=None):
    """The CLI must be a regular file inside a code-signed .app whose seal covers it. Returns info with
    'replaceable' = True when some path component is writable by another principal (e.g. /Applications is
    root:admin 0775 and admin also holds _mbsetupuser): then the signature is re-checked around every spawn."""
    app = app_of(path)
    if not app or os.path.islink(path) or not os.path.isfile(path):
        return None
    info = codesign(app)  # the app seal covers Contents/Resources/bin/orca and the Electron binary it execs
    if not info or (team and info["team"] != team):
        return None
    info["replaceable"] = strict_writable(path)
    return info


ORCA_ENV_DROP = ("ORCA_CLI_COMMAND", "ORCA_CLI_HANDOFF", "NODE_OPTIONS", "NODE_REPL_EXTERNAL_MODULE",
                 "ELECTRON_RUN_AS_NODE")


def orca_env():
    """The orca launcher execs $ORCA_CLI_COMMAND when set; drop it so only the verified CLI runs."""
    return {k: v for k, v in os.environ.items() if k not in ORCA_ENV_DROP}


_TRUST = {}


# ---------------------------------------------------------------- orca CLI (timeouts, E2)
def run(cmd, timeout, env=None, cwd=None):
    """-> (rc, stdout, stderr); rc None on timeout. The process group is killed on expiry."""
    try:
        pr = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, cwd=cwd,
                              start_new_session=True)
    except OSError as e:
        return -1, "", str(e)
    try:
        out, err = pr.communicate(timeout=timeout)
        return pr.returncode, out, err
    except subprocess.TimeoutExpired:
        try:
            os.killpg(pr.pid, signal.SIGKILL)
        except OSError:
            pass
        pr.communicate()
        return None, "", "timeout"


class Orca:
    def __init__(self, cfg):
        self.bin = cfg.get("orca_bin") or DEFAULT_ORCA
        self.team = cfg.get("orca_team")
        key = ("orca", self.bin, self.team)
        if key not in _TRUST:
            _TRUST[key] = check_orca_bin(self.bin, self.team)
            if not _TRUST[key]:
                log("orca-untrusted", path=self.bin)
        self.info = _TRUST[key]
        self.trusted = bool(self.info)

    def verify_now(self):
        """Cheap path checks always; when another principal could replace the app, the full signature too."""
        if not self.trusted or os.path.islink(self.bin) or not os.path.isfile(self.bin):
            return False
        if not self.info.get("replaceable") and not strict_writable(self.bin):
            return True
        if check_orca_bin(self.bin, self.team):
            return True
        log("orca-untrusted", path=self.bin)
        self.trusted = False
        _TRUST[("orca", self.bin, self.team)] = None
        return False

    def call(self, args, timeout=TIMEOUT["orca"]):
        if not self.verify_now():
            return None, "untrusted"
        rc, out, err = run([self.bin] + args + ["--json"], timeout, env=orca_env())
        if self.info.get("replaceable") and not self.verify_now():
            return None, "untrusted"  # replaced around the call: discard the result, stop using Orca
        if rc is None:
            return None, "timeout"
        try:
            d = json.loads(out)
        except ValueError:
            return None, "bad-json"
        return d, ("ok" if d.get("ok") else "not-ok")

    def accounts(self):
        """{'accounts': [{'id','home'}], 'active': id, 'rate': {...}} or None (unobservable)."""
        d, st = self.call(["account", "list"])
        if st != "ok":
            return None
        r = d.get("result") or {}
        c = r.get("claude") or {}
        # email: dialog text match (plan D6) + status display only (owner 12-16); never logged or notified (ADR-11)
        accts = [{"id": a["id"], "home": a["home"], "email": a.get("email") or ""}
                 for a in c.get("accounts", []) if a.get("id") and a.get("home")]
        return {"accounts": accts, "active": c.get("activeAccountId"),
                "rate": ((r.get("rateLimits") or {}).get("claude") or {})}

    def select(self, acc):
        d, st = self.call(["account", "select", "--agent", "claude", "--account", acc])
        return st == "ok"

    def agent_send(self, osid, text):
        d, st = self.call(["agent", "send", osid, text], timeout=TIMEOUT["send"])
        if st == "ok":
            return "ok"
        if st == "not-ok":
            return "rejected"
        return "ambiguous"

    def rows(self):
        d, st = self.call(["terminal", "list", "--limit", "500"])
        if st != "ok":
            return None
        return [t for t in ((d.get("result") or {}).get("terminals") or []) if isinstance(t, dict)]

    def terminal(self, handle):
        rows = self.rows()
        if rows is None:
            return None
        for t in rows:
            if t.get("handle") == handle:
                return t
        return {}

    def raw_send(self, handle, data):
        """Bytes written to the pty verbatim (no --enter): arrow keys and Enter for a dialog (plan D6 F3)."""
        d, st = self.call(["terminal", "send", "--terminal", handle, "--text", data])
        return st == "ok"

    def terminal_send(self, handle, text):
        d, st = self.call(["terminal", "send", "--terminal", handle, "--text", text, "--enter"])
        return st == "ok"

    def screen(self, handle):
        d, st = self.call(["terminal", "read", "--terminal", handle, "--screen", "--limit", "80"])
        if st != "ok":
            return None
        t = ((d.get("result") or {}).get("terminal") or {})
        return [str(x) for x in (t.get("tail") or [])]

    def wait_idle(self, handle, ms=60000):
        d, st = self.call(["terminal", "wait", "--terminal", handle, "--for", "tui-idle", "--timeout-ms", str(ms)],
                          timeout=ms / 1000 + 15)
        return st == "ok"


# ---------------------------------------------------------------- usage (ADR-4, REQ-015)
def probe(home, cfg):
    if TEST["on"] and os.environ.get("QS_PROBE_CMD"):
        rc, out, _ = run(shlex.split(os.environ["QS_PROBE_CMD"]) + [home], TIMEOUT["probe"])
    else:
        claude = cfg.get("claude_bin") or ""
        if not claude or not check_claude_bin(claude, cfg.get("claude_team"), cfg.get("claude_ident")):
            log("claude-untrusted", path=claude)
            return None
        env = {"HOME": os.path.expanduser("~"), "USER": os.environ.get("USER", ""), "LANG": "en_US.UTF-8",
               "PATH": "/usr/bin:/bin:/usr/sbin:/sbin:" + os.path.dirname(claude),
               "TMPDIR": os.environ.get("TMPDIR", "/tmp"), "CLAUDE_CONFIG_DIR": home}
        rc, out, _ = run([claude, "-p", "ok", "--model", "haiku", "--tools", "", "--strict-mcp-config",
                          "--setting-sources", "local", "--max-turns", "1", "--no-session-persistence",
                          "--output-format", "stream-json", "--verbose"], TIMEOUT["probe"], env=env, cwd=STATE["home"])
    if rc is None:
        return None
    for line in out.splitlines():
        try:
            d = json.loads(line)
        except ValueError:
            continue
        if d.get("type") == "rate_limit_event":
            w = (((d.get("rate_limit_info") or {}).get("unifiedWindows") or {}).get("seven_day") or {})
            if w.get("utilization") is not None:
                return {"pct": round(float(w["utilization"]) * 100), "resets": w.get("resetsAt")}
    return None


WEEK_S = 604800


def same_schedule(a, b):
    """Plan G5: two weekly reset epochs belong to the same schedule (rollover-safe, 60 s tolerance both ways)."""
    d = abs(int(a) - int(b)) % WEEK_S
    return min(d, WEEK_S - d) < 60


def hm(epoch):
    return time.strftime("%m-%d %H:%M", time.localtime(epoch))


def usage(acc, accts, cfg, cache):
    """-> {'pct', 'resets'} or None (unknown). Never 0 for a missing reading."""
    if TEST["on"] and os.environ.get("QS_USAGE_OVERRIDE"):  # live-test scaffolding, honoured only with --test-home
        for kv in os.environ["QS_USAGE_OVERRIDE"].split(","):
            k, _, v = kv.partition("=")
            if k and acc.startswith(k) and v.isdigit():
                return {"pct": int(v), "resets": 0}
    now = time.time()
    rate = accts.get("rate") or {}
    meta = rate.get("usageMetadata") or {}
    weekly = rate.get("weekly") or {}
    upd = (rate.get("updatedAt") or 0) / 1000
    if (acc == accts.get("active") and (meta.get("readingAccount") or {}).get("accountId") == acc
            and rate.get("status") == "ok" and weekly.get("usedPercent") is not None and now - upd < 600):
        return {"pct": int(weekly["usedPercent"]), "resets": (weekly.get("resetsAt") or 0) / 1000}
    c = cache.get(acc)
    if c and now - c.get("at", 0) < (cfg["probe_ttl"] if c.get("v") else 60):
        return c.get("v")
    home = next((a["home"] for a in accts["accounts"] if a["id"] == acc), None)
    v = probe(home, cfg) if home and os.path.isdir(home) else None
    cache[acc] = {"at": now, "v": v}
    return v


# ---------------------------------------------------------------- holders (§3a observation)
def ppid_of(pid):
    try:
        return int(ps_field(pid, "ppid") or 0)
    except ValueError:
        return 0


def term_parent_ok(pid):
    """Plan D6 item 2: structural terminal parent (every Orca relaunch brings a new login shell).
    claude -> zsh/bash/sh on the same ttysN -> (/usr/bin/login ->) orca-terminal-host under /orca/daemon-host/."""
    sh = ppid_of(pid)
    if sh <= 1:
        return False
    spa = procargs(sh)
    if not spa:
        return False
    name = os.path.basename(spa[1][0] if spa[1] else spa[0]).lstrip("-")
    if name not in SHELLS:
        return False
    tty = ps_field(pid, "tty")
    if not re.match(r"^ttys\d+$", tty or "") or tty != ps_field(sh, "tty"):
        return False
    up = ppid_of(sh)
    if ps_field(up, "comm") == "/usr/bin/login":
        up = ppid_of(up)
    return is_terminal_host(up)


def parent_ok(pid, entry):
    """ADR-3 expected parent: orca-provider-exec for chat; structural Orca terminal parent for terminal (D6)."""
    if not entry:
        return False
    if entry.get("kind") == "chat":
        par = ppid_of(pid)
        if par <= 1:
            return False
        pa = procargs(par)
        return bool(pa) and os.path.basename(pa[0]) == "orca-provider-exec"
    return term_parent_ok(pid)


def live_sessions(accts):
    """Every live claude process with a valid sessions file in any account home (identity-checked)."""
    out = []
    for a in accts["accounts"]:
        for f in glob.glob(os.path.join(a["home"], "sessions", "*.json")):
            try:
                pid = int(os.path.basename(f)[:-5])
            except ValueError:
                continue
            d = read_json(f, None)
            if not isinstance(d, dict) or d.get("pid") != pid or pid <= 1 or not UUID_RE.match(str(d.get("sessionId"))):
                continue
            if not alive(pid):
                continue
            k = kinfo(pid)
            if not k or parse_procstart(str(d.get("procStart", ""))) != k[0]:
                continue
            pa = procargs(pid)
            if not pa or not pa[1] or os.path.basename(pa[1][0]) != "claude":
                continue
            upd = d.get("statusUpdatedAt") or 0
            former = [x.get("sessionId") for x in (d.get("formerNames") or []) if isinstance(x, dict)]
            out.append({"pid": pid, "start": k, "home": a["home"], "account": a["id"], "status": d.get("status"),
                        "status_at": upd / 1000 if upd > 1e12 else upd, "file": f, "sid": d["sessionId"],
                        "former": [x for x in former if isinstance(x, str)], "entrypoint": d.get("entrypoint")})
    return out


def holders(sid, accts, entry=None, chain=None):
    """Live holders of sid or of any id in its chain, also through formerNames (plan D6 F4)."""
    ids = set(chain or (chain_of(entry) if entry and entry.get("sid") == sid else [sid]))
    sw = (entry or {}).get("sw") or {}
    pin = sw.get("new") or {}
    out = []
    for h in live_sessions(accts):
        # plan auto-watch D-AW1 (measured 12-15): with a SessionStart hook present, the copied session's file has no
        # formerNames. The claude our launcher started (pid + kernel start recorded in sw.new, target home) is ours.
        pinned = bool(pin) and h["pid"] == pin.get("pid") and list(h["start"]) == list(pin.get("start") or []) \
            and h["home"] == sw.get("target_home")
        if h["sid"] in ids or ids.intersection(h.get("former") or []) or pinned:
            h = dict(h)
            if pinned and h["sid"] not in ids:
                h["former"] = list(h.get("former") or []) + [entry["sid"]]
            h["parent_ok"] = parent_ok(h["pid"], entry)
            out.append(h)
    return out


def classify(entry, hs):
    sw = entry.get("sw") or {}
    if len(hs) > 1:
        return "multiple", None
    if not hs:
        return "none", None
    h = hs[0]
    old = sw.get("old") or {}
    if old and h["pid"] == old.get("pid") and h["start"] == old.get("start"):
        return "old", h
    if sw.get("target_home") and h["home"] == sw["target_home"] and h["parent_ok"]:
        return "target", h
    return "other", h


def transcript_token(sid, token, accts):
    """'present' | 'absent' | 'unreadable'. A partial last line is ignored (E9a)."""
    needle = f"[qs-op:{token}]"
    dirs = {os.path.realpath(os.path.join(a["home"], "projects")) for a in accts["accounts"]}
    dirs.add(os.path.realpath(os.path.expanduser("~/.claude/projects")))
    found_file, bad = False, False
    for d in dirs:
        for f in glob.glob(os.path.join(d, "*", f"{sid}.jsonl")):
            found_file = True
            try:
                with open(f, "rb") as fh:
                    fh.seek(0, os.SEEK_END)
                    size = fh.tell()
                    fh.seek(max(0, size - TAIL_BYTES))  # the token is written after the switch started: tail only
                    data = fh.read()
            except OSError:
                bad = True
                continue
            if not data.endswith(b"\n"):
                data = data[:data.rfind(b"\n") + 1]
            if needle.encode() in data:
                return "present"
    return "unreadable" if (bad and found_file) else "absent"


# ---------------------------------------------------------------- notifications (S4)
def notify(text, title="claude-quota-switch"):
    log("notify", text=text)
    if TEST["on"]:
        return
    run(["/usr/bin/osascript", "-e", "on run argv", "-e",
         "display notification (item 1 of argv) with title (item 2 of argv)", "-e", "end run", "--", text, title],
        TIMEOUT["osascript"])


def hint(sid):
    return f"run: /usr/bin/python3 -I '{p('bin', 'qs.py')}' manual {sid[:8]}"


def s8(x):
    return (x or "")[:8]


# ---------------------------------------------------------------- resume command (ADR-5/6, S2)
def unsafe(tok):
    try:
        tok.encode("utf-8")
    except UnicodeEncodeError:
        return True
    return any(ord(ch) < 0x20 or ord(ch) == 0x7f for ch in tok)


def resume_tokens(argv, sid):
    """argv of a running claude -> (argv0 + ['--resume', sid] + kept flags, stats) or (None, reason)."""
    if not UUID_RE.match(sid):
        return None, "bad-sid"
    keep, dropped_pos, dropped_unknown, i = [], 0, 0, 1
    while i < len(argv):
        a = argv[i]
        name, eq, val = a.partition("=")
        if name in DROP_WITH_VALUE:
            i += 1 if eq else 2
            continue
        if name in DROP_BARE:
            i += 1
            continue
        if name in FLAGS:
            if FLAGS[name]:
                if eq:
                    keep += [name, val]
                    i += 1
                elif i + 1 < len(argv):
                    keep += [name, argv[i + 1]]
                    i += 2
                else:
                    i += 1
            else:
                keep.append(name)
                i += 1
            continue
        if a.startswith("-"):
            dropped_unknown += 1
        else:
            dropped_pos += 1
        i += 1
    toks = [argv[0], "--resume", sid] + keep
    if any(unsafe(t) for t in toks):
        return None, "unsafe-argv"
    return toks, {"kept_flags": sorted({k for k in keep if k in FLAGS}), "dropped_positionals": dropped_pos,
                  "dropped_unknown_flags": dropped_unknown}


def build_resume_cmd(argv, sid, target_home):
    """-> (cmd, stats) or (None, reason)."""
    toks, st = resume_tokens(argv, sid)
    if toks is None:
        return None, st
    if unsafe(target_home):
        return None, "unsafe-argv"
    cmd = " ".join(["env", shlex.quote("CLAUDE_CONFIG_DIR=" + target_home)] + [shlex.quote(t) for t in toks])
    return cmd, st


ENV_NAME_RE = re.compile(r"^(ORCA|CLAUDE_CODE)_[A-Z0-9_]{1,64}$")
CLAUDE_CODE_KEEP = ("CLAUDE_CODE_PLUGIN_DIRS", "CLAUDE_CODE_FORCE_TERMINAL_IMAGES")
ENV_DENY_RE = re.compile(r"COMMAND|HANDOFF|TOKEN_?HELPER|API_?KEY|OAUTH|SECRET|PASSWORD")


def launcher_env(env, src_home, tgt_home):
    """Plan D11 + team review: the Orca tab/hook variables of the running claude (allow-listed by name), with the
    source home mapped to the target. Returns None when any kept value is unsafe (nothing is stopped then)."""
    out = {}
    for k, v in env.items():
        if not ENV_NAME_RE.match(k) or k in ORCA_ENV_DROP or ENV_DENY_RE.search(k):
            continue
        if k.startswith("CLAUDE_CODE_") and k not in CLAUDE_CODE_KEEP:
            continue
        if unsafe(v):
            return None
        out[k] = tgt_home if v == src_home else v
    if unsafe(tgt_home):
        return None
    out["CLAUDE_CONFIG_DIR"] = tgt_home
    return out


def write_launcher(op, env, toks):
    """Plan D11: <state>/launch/<op>.sh, 0700, created exclusively (no symlink follow), removes itself when run.
    Returns the path or None. Its contents (Orca hook tokens) are never logged."""
    if env is None or any(unsafe(t) for t in toks) or not re.match(r"^qs-[0-9a-f]{12}$", op):
        return None
    d = p("launch")
    check_dir(d)
    path = os.path.join(d, op + ".sh")
    body = "#!/bin/sh\nset +xv\nrm -f -- \"$0\"\n" \
        + "".join(f"export {k}={shlex.quote(v)}\n" for k, v in sorted(env.items())) \
        + "exec " + " ".join(shlex.quote(t) for t in toks) + "\n"
    fd = create_file(path)
    try:
        os.fchmod(fd, 0o700)
        os.write(fd, body.encode("utf-8"))
        os.fsync(fd)
    finally:
        os.close(fd)
    return path


def sweep_launchers(keep):
    """Every tick: remove launcher files no switching entry refers to (team review GAP 4)."""
    d = p("launch")
    try:
        names = os.listdir(d)
    except OSError:
        return
    for n in names:
        f = os.path.join(d, n)
        if f not in keep:
            remove_launcher(f)
            log("launcher-removed", op=n[3:11])


def remove_launcher(path):
    if path and os.path.dirname(path) == p("launch"):
        try:
            os.unlink(path)
        except OSError:
            pass


def tty_foreground(tty):
    """pids in the foreground process group of /dev/<tty> ('+' in ps stat)."""
    try:
        out = subprocess.run(["/bin/ps", "-t", tty, "-o", "pid=,stat="], capture_output=True, text=True,
                             timeout=10).stdout
    except Exception:
        return None
    fg = []
    for ln in out.splitlines():
        parts = ln.split()
        if len(parts) == 2 and "+" in parts[1] and parts[0].isdigit():
            fg.append(int(parts[0]))
    return fg


def message(token, src, tgt, pct, one_line=False):
    text = (f"[claude-quota-switch 자동 메시지 · 사람이 쓴 말이 아님] [qs-op:{token}]\n"
            f"계정 {s8(src)} 의 주간 사용량이 {pct}% 라서 이 세션을 계정 {s8(tgt)} 로 옮겨 다시 띄웠다. 같은 대화를 이어서 한다.\n"
            "- 마지막 요청이 중간에 끊겼으면 그것부터 다시 해라.\n"
            "- 이 세션이 띄운 백그라운드 작업(백그라운드 셸·서브에이전트·nohup)은 끝났을 수 있다. 확인하고 필요하면 다시 띄워라.\n"
            "- claude.ai 연결 도구(메일·문서·일정 등)는 이제 다른 계정에 붙는다.\n"
            "- 상태 메모를 읽고 하던 작업을 이어서 해라.\n"
            "- 이 전환 자체는 따로 보고하지 마라. 끊긴 작업이 있으면 그것만 이어서 하고, 없으면 \"이어서 진행 가능\" 한 줄만 답해라.")
    return " / ".join(text.split("\n")) if one_line else text


def screen_state(lines):
    """'consent' | 'draft' | 'empty' | 'unknown' for a Claude TUI screen."""
    if lines is None:
        return "unknown"
    low = "\n".join(lines).lower()
    if any(m in low for m in CONSENT_MARKERS):
        return "consent"
    for ln in reversed(lines):
        s = ln.strip()
        for m in INPUT_MARKERS:
            idx = s.find(m.strip())
            if s.startswith("│") or s.startswith(m.strip()):
                if idx >= 0:
                    after = s[idx + len(m.strip()):].strip(" │")
                    if not after or re.match(r'^Try "[^"]*"$', after):  # the TUI's grey placeholder, not a draft
                        return "empty"
                    return "draft"
    return "unknown"


def _opt(line):
    t = line.strip()
    cur = t.startswith("❯")
    return cur, t.lstrip("❯").strip()


def dialog_state(lines, email):
    """Plan D6 item 1: {'kind': 'd1'|'d2'|'mismatch'|<screen_state>, 'cur': idx, 'tgt': idx} by exact text.
    d1 = "This session belongs to another account" + option "Copy to <email> and continue";
    d2 = "Copy this session to <email>?" + option "Continue". The email must be the expected account's."""
    if lines is None:
        return {"kind": "unknown"}
    # D10 + team review G9: a TUI relaunched in the same pty keeps the old conversation above the dialog. Everything
    # is decided from the last dialog title down; with no title, from the bottom SCREEN_TAIL lines only.
    base = max(0, len(lines) - SCREEN_TAIL)
    tops = [i for i, ln in enumerate(lines) if i >= base and (D1_MARK in ln or D2_PREFIX in ln)]
    if not tops:
        return {"kind": screen_state(lines[-SCREEN_TAIL:])}
    top = tops[-1]
    area = lines[top:]
    cur = [top + i for i, ln in enumerate(area) if _opt(ln)[0]]
    if D1_MARK in lines[top]:
        want = f"Copy to {email} and continue"
        tgt = [top + i for i, ln in enumerate(area) if email and _opt(ln)[1] == want]
        if len(tgt) != 1 or len(cur) != 1:
            return {"kind": "mismatch"}
        return {"kind": "d1", "cur": cur[0], "tgt": tgt[0]}
    if not email or lines[top].strip() != f"{D2_PREFIX}{email}?":
        return {"kind": "mismatch"}
    tgt = [top + i for i, ln in enumerate(area) if _opt(ln)[1] == "Continue"]
    if len(tgt) != 1 or len(cur) != 1:
        return {"kind": "mismatch"}
    return {"kind": "d2", "cur": cur[0], "tgt": tgt[0]}


def settled(holder, kind):
    """Plan D9: a relaunched TUI paints its dialog over several frames, so a 'mismatch'/'consent' screen counts only
    when the same kind has been seen continuously for ENTER_WAIT_S. holder is the dict that keeps 'odd'."""
    now = time.time()
    odd = holder.get("odd")
    if not odd or odd.get("kind") != kind:
        holder["odd"] = {"kind": kind, "since": now}
        log("odd-screen", kind=kind)
        return False
    return now - odd["since"] >= ENTER_WAIT_S


def last_user_request(sid, accts, limit=200):
    """Last human-typed user text in the transcript tail (plan D6 item 5). Registry only — never logged (ADR-11)."""
    dirs = {os.path.realpath(os.path.join(a["home"], "projects")) for a in accts["accounts"]}
    for d in dirs:
        for f in glob.glob(os.path.join(d, "*", f"{sid}.jsonl")):
            try:
                with open(f, "rb") as fh:
                    fh.seek(0, os.SEEK_END)
                    fh.seek(max(0, fh.tell() - TAIL_BYTES))
                    data = fh.read().decode("utf-8", "replace")
            except OSError:
                continue
            last = None
            for ln in data.splitlines():
                try:
                    r = json.loads(ln)
                except ValueError:
                    continue
                if not isinstance(r, dict) or r.get("type") != "user" or r.get("isMeta"):
                    continue
                c = (r.get("message") or {}).get("content")
                t = c if isinstance(c, str) else " ".join(x.get("text", "") for x in (c or [])
                                                          if isinstance(x, dict) and x.get("type") == "text")
                t = t.strip()
                if t and not t.startswith("<") and not t.startswith("[quota-switch") and not t.startswith("[claude-quota-switch"):
                    last = t
            if last:
                last = "".join(ch if ord(ch) >= 0x20 and ord(ch) != 0x7f else " " for ch in last)
                return re.sub(r"\s+", " ", last)[:limit]
    return None


def reminder(token, src, tgt, status, request):
    head = f"[quota-switch 자동 메시지 · 사람이 쓴 말이 아님] [qs-op:{token}] 계정 전환({s8(src)}→{s8(tgt)}) 때문에 "
    if status == "shell":
        return head + "이 세션의 백그라운드 작업이 끊겼어. 확인하고 필요하면 다시 실행해."
    q = f' 끊긴 요청: "{request}".' if request else ""
    return (head + "진행 중이던 작업이 끊겼어." + q + " 끝난 단계는 건너뛰고 끊긴 단계부터 이어서 해."
            " 배포·push 처럼 두 번 하면 안 되는 명령은 실제로 실행됐는지 먼저 확인해.")


def launch_tab(pid):
    """(handle, tabId) Orca put in the environment it launched claude pid with, or None.
    Plan D8: the OSC title nonce only reaches tabs mounted in the UI (measured 2/48 connected), so the binding
    comes from the process's own launch environment (KERN_PROCARGS2, same-user only)."""
    pa = procargs(pid)
    if not pa:
        return None
    env = pa[2]
    handle, tab = env.get("ORCA_TERMINAL_HANDLE", ""), env.get("ORCA_TAB_ID", "")
    if not HANDLE_RE.match(handle) or not tab or not env.get("ORCA_PANE_KEY", "").startswith(tab + ":"):
        return None
    return handle, tab


def prove_tab(orca, pid):
    """Plan D6 item 3 / D8: the Orca row of the tab claude pid was launched in, or None.
    The caller has already checked the tty structure (shell under orca-terminal-host on the same ttys)."""
    if not re.match(r"^ttys\d+$", ps_field(pid, "tty") or ""):
        return None
    he = launch_tab(pid)
    if not he:
        return None
    r = orca.terminal(he[0])
    # `writable` is not a send gate: measured 46/47 rows false (incl. idle agent tabs) while sends were accepted (D7)
    if not r or r.get("handle") != he[0] or r.get("tabId") != he[1] or r.get("orphaned") \
            or not r.get("incarnationId"):
        return None
    return {k: r.get(k) for k in ("handle", "tabId", "ptyId", "incarnationId")}


def row_still(orca, row):
    """Cheap re-check before each keystroke batch: same handle, same incarnation, still writable."""
    t = orca.terminal(row["handle"])
    return bool(t) and t.get("incarnationId") == row["incarnationId"] and not t.get("orphaned") \
        and t.get("tabId") == row["tabId"]


def answer_dialog(orca, row, ds, email, mark):
    """Move the cursor to the target option, re-read, then Enter once. mark() persists the Enter intent first.
    Returns True if Enter was sent."""
    if not row_still(orca, row):
        return False
    n = ds["tgt"] - ds["cur"]
    for _ in range(abs(n)):
        if not orca.raw_send(row["handle"], "\x1b[B" if n > 0 else "\x1b[A"):
            return False
        time.sleep(0.25)
    time.sleep(0.3)
    again = dialog_state(orca.screen(row["handle"]), email)
    if again.get("kind") != ds["kind"] or again.get("cur") != again.get("tgt") or not row_still(orca, row):
        return False
    mark()
    return orca.raw_send(row["handle"], "\r")


# ---------------------------------------------------------------- the tick (design §3, §3a, §4, §5)
class Tick:
    def __init__(self, cfg, dry=False, threshold=None):
        self.cfg, self.dry = cfg, dry
        if threshold is not None:
            self.cfg["threshold"] = threshold
        self.orca = Orca(cfg)
        self.reg = read_json(p("registry.json"), {"entries": {}})
        self.reg.setdefault("entries", {})
        self.cache = read_json(p("usage-cache.json"), {})
        self.t0 = time.time()
        self.tick_id = uuid.uuid4().hex[:12]
        self.accts = None

    def save(self):
        write_json(p("registry.json"), self.reg)

    # ---- inbox merge (ADR-10, E7, A3)
    def merge(self):
        accts = self.accts
        if accts is None:
            return  # requests stay in the inbox; cancelled() still sees unwatch files
        for seq, sid, op, path in inbox_files():
            ents = self.reg["entries"]
            e = self.find_entry(sid)
            if e and seq <= e.get("last_seq", 0):
                self._rm(path)
                continue
            body = read_json(path, None)
            if not isinstance(body, dict) or body.get("sid") != sid:
                self._rm(path)
                continue
            if op == "watch":
                if body.get("auto") and (e or sid in optout_ids()):
                    log("auto-watch-skip", sid=s8(sid), reason="known" if e else "optout")
                    self._rm(path)
                    continue
                if not self._valid_watch(body, accts):
                    log("watch-rejected", sid=s8(sid))
                    self._rm(path)
                    continue
                if e and e.get("state") in ("switching", "cancel-observing", "stop-observing"):
                    e["watch_seq"], e["last_seq"], e["cancelled"] = seq, seq, False
                    if e["state"] == "cancel-observing":
                        e["state"] = "switching"
                else:
                    key = e["sid"] if e else sid
                    ents[key] = {"sid": key, "kind": body["kind"], "orca_session_id": body.get("orca_session_id"),
                                 "terminal": body.get("terminal"), "state": "watching", "watch_seq": seq,
                                 "last_seq": seq, "cancelled": False, "registered_at": time.time(),
                                 "sid_chain": (e or {}).get("sid_chain") or []}
                log("watch", sid=s8(sid), kind=body["kind"])
            else:
                if e:
                    e["last_seq"] = seq
                    if e.get("state") in ("switching", "cancel-observing", "stop-observing"):
                        e["cancelled"] = True
                    else:
                        ents.pop(e["sid"], None)
                log("unwatch", sid=s8(sid))
            self.save()
            self._rm(path)

    def _rm(self, path):
        try:
            os.unlink(path)
        except OSError:
            pass

    def _valid_watch(self, b, accts):
        if b.get("kind") not in ("chat", "terminal") or not UUID_RE.match(b.get("sid", "")):
            return False
        r = b.get("requester") or {}
        if not isinstance(r.get("pid"), int) or r["pid"] <= 1:
            return False
        if accts is None:
            return False
        if not any(h["pid"] == r["pid"] and h["start"] == r.get("start") and h["parent_ok"]
                   for h in holders(b["sid"], accts, b)):
            return False
        if b["kind"] == "chat":
            return bool(ORCA_SID_RE.match(str(b.get("orca_session_id", ""))))
        t = b.get("terminal") or {}
        return (bool(HANDLE_RE.match(str(t.get("handle", "")))) and isinstance(t.get("shell_pid"), int)
                and t.get("shell_name") in SHELLS)

    # ---- main
    def run(self):
        self.accts = self.orca.accounts()
        self.merge()
        ents = self.reg["entries"]
        for e in list(ents.values()):
            if e.get("state") == "switching":
                self.drive(e)
        for e in list(ents.values()):
            if e.get("state") in ("cancel-observing", "stop-observing"):
                self.observing(e)
        for e in list(ents.values()):
            if e.get("state") == "no-process":
                self.no_process(e)
        for e in list(ents.values()):
            if e.get("state") == "watching":
                if time.time() - self.t0 > self.cfg["tick_budget_s"]:
                    break
                self.evaluate(e)
        self.aftercare()
        self.billing_checks()
        self.account_notice()
        sweep_launchers({(x.get("sw") or {}).get("launcher") for x in ents.values() if x.get("state") == "switching"})
        write_json(p("usage-cache.json"), self.cache)

    # ---- session id chain (plan D6 item 2 / D6')
    def find_entry(self, sid):
        ents = self.reg["entries"]
        if sid in ents:
            return ents[sid]
        for e in ents.values():
            if sid in (e.get("sid_chain") or []):
                return e
        return None

    def rekey(self, e, new):
        old = e["sid"]
        if new == old or not UUID_RE.match(str(new)):
            return
        ents = self.reg["entries"]
        e.setdefault("sid_chain", []).append(old)
        e["sid"] = new
        ents.pop(old, None)
        ents[new] = e
        for b in self.reg.get("aftercare") or []:
            if b.get("owner") == old:
                b["owner"] = new
        log("rekey", sid=s8(old), new=s8(new))
        self.save()

    def follow(self, e, hs):
        """Re-key first when the single holder carries a new sessionId with our chain in formerNames."""
        if len(hs) == 1 and hs[0].get("sid") and hs[0]["sid"] != e["sid"] \
                and set(chain_of(e)).intersection(hs[0].get("former") or []):
            self.rekey(e, hs[0]["sid"])

    def email(self, acc):
        a = next((x for x in (self.accts or {}).get("accounts", []) if x["id"] == acc), None)
        return (a or {}).get("email") or ""

    def email_of_home(self, home):
        a = next((x for x in (self.accts or {}).get("accounts", []) if x["home"] == home), None)
        return (a or {}).get("email") or ""

    def no_process(self, e):
        if self.accts is None:
            return
        hs = holders(e["sid"], self.accts, e)
        if len(hs) > 1:
            return self.fail(e, "two-writers")
        self.follow(e, hs)
        if len(hs) == 1 and hs[0]["parent_ok"]:
            e["state"], e["holder"] = "watching", {"pid": hs[0]["pid"], "start": hs[0]["start"]}
            e.pop("no_process_since", None)
            log("holder-back", sid=s8(e["sid"]), pid=hs[0]["pid"])
            self.save()
            return
        if time.time() - e.get("no_process_since", time.time()) >= 7 * 86400:
            del self.reg["entries"][e["sid"]]
            log("dropped-no-process", sid=s8(e["sid"]))
            self.save()

    def evaluate(self, e):
        if self.accts is None:
            return
        if time.time() - e.get("last_switch", 0) < self.cfg["cooldown_s"]:
            return
        if cancelled(e):
            return
        hs = holders(e["sid"], self.accts, e)
        if len(hs) > 1:
            return self.fail(e, "two-writers")
        if not hs:
            e["state"], e["no_process_since"] = "no-process", time.time()
            log("no-process", sid=s8(e["sid"]))
            return self.save()
        self.follow(e, hs)
        h = hs[0]
        if not h["parent_ok"]:
            if e.get("last_note") != "foreign-holder":
                e["last_note"] = "foreign-holder"
                log("foreign-holder", sid=s8(e["sid"]), pid=h["pid"])
                self.save()
            return
        e["holder"] = {"pid": h["pid"], "start": h["start"]}
        u = usage(h["account"], self.accts, self.cfg, self.cache)
        if u is None:
            if e.get("last_note") != "usage-unknown":
                e["last_note"] = "usage-unknown"
                log("usage-unknown", sid=s8(e["sid"]), account=s8(h["account"]))
                self.save()
            return
        if u["pct"] < self.cfg["threshold"]:
            if e.get("last_note") != "below":
                e["last_note"] = "below"
                self.save()
            return
        if not self.idle(h):
            if e.get("last_note") != "waiting-idle":
                e["last_note"] = "waiting-idle"
                log("waiting-idle", sid=s8(e["sid"]), pct=u["pct"])
                self.save()
            return
        tgt = self.pick_target(h["account"])
        if not tgt:
            key = f"{h['account']}:{u.get('resets')}"
            if e.get("no_target_key") != key:
                e["no_target_key"] = key
                log("no-target", sid=s8(e["sid"]), account=s8(h["account"]), pct=u["pct"])
                notify(f"옮길 계정이 없음: 계정 {s8(h['account'])} {u['pct']}% · 다른 계정도 모두 기준 이상이거나 사용량을 알 수 없음")
                self.save()
            return
        if self.dry:
            log("dry-run-switch", sid=s8(e["sid"]), source=s8(h["account"]), target=s8(tgt["id"]), pct=u["pct"])
            return
        sw = {"source": h["account"], "target": tgt["id"], "target_home": tgt["home"], "pct": u["pct"],
              "old": {"pid": h["pid"], "start": h["start"]}, "phase": "planned", "phase_at": time.time(),
              "retries": 0, "started_at": time.time(), "op_token": None, "send_rejected": False,
              "tick_id": self.tick_id}
        e["sw"], e["state"] = sw, "switching"
        log("switch-start", sid=s8(e["sid"]), kind=e["kind"], source=s8(h["account"]), target=s8(tgt["id"]),
            pct=u["pct"])
        self.save()
        self.drive(e)

    def idle(self, h):
        if h["status"] != "idle" or time.time() - h["status_at"] < self.cfg["idle_settle_s"]:
            return False
        time.sleep(5)
        d = read_json(h["file"], {})
        upd = d.get("statusUpdatedAt") or 0
        upd = upd / 1000 if upd > 1e12 else upd
        return d.get("status") == "idle" and upd == h["status_at"] and same_identity(h["pid"], h["start"])

    def still_idle(self, h):
        d = read_json(h["file"], {}) if h else {}
        return d.get("status") == "idle"

    def pick_target(self, source):
        ids = [a["id"] for a in self.accts["accounts"]]
        order = resolve_order(self.cfg.get("order"), ids)
        if source in order:  # 순환: 지금 계정 다음부터 본다
            i = order.index(source)
            order = order[i + 1:] + order[:i]
        for acc in order:
            if acc == source:
                continue
            a = next(x for x in self.accts["accounts"] if x["id"] == acc)
            if not os.path.isdir(a["home"]):
                continue
            u = usage(acc, self.accts, self.cfg, self.cache)
            if u is not None and u["pct"] < self.cfg["threshold"]:
                return a
        return None

    # ---- outcomes
    def fail(self, e, reason):
        remove_launcher((e.get("sw") or {}).get("launcher"))
        e["state"] = f"failed:{reason}"
        e["failed_at"] = time.time()
        log("failed", sid=s8(e["sid"]), reason=reason, phase=(e.get("sw") or {}).get("phase"))
        notify(f"세션 {s8(e['sid'])} 전환 실패({reason}). {hint(e['sid'])}")
        if e.get("cancelled"):
            self.reg["entries"].pop(e["sid"], None)
        self.save()
        return "done"

    def success(self, e, h):
        sw = e["sw"]
        remove_launcher(sw.get("launcher"))
        log("switch-ok", sid=s8(e["sid"]), source=s8(sw["source"]), target=s8(sw["target"]), pid=h["pid"])
        notify(f"세션 {s8(e['sid'])} 을 계정 {s8(sw['target'])} 로 옮겨 이어서 진행 중 (이전 계정 {s8(sw['source'])} {sw.get('pct')}%)")
        if e.get("cancelled"):
            self.reg["entries"].pop(e["sid"], None)
        else:
            e.update(state="watching", holder={"pid": h["pid"], "start": h["start"]}, last_switch=time.time(),
                     last_note=None)
            e["last_sw"] = {k: sw.get(k) for k in ("source", "target", "pct", "started_at")}
            pick = ((self.cache.get(sw["target"]) or {}).get("v") or {}).get("resets")
            e["billing"] = {"source": sw["source"], "target": sw["target"], "holder": h["account"],
                            "pick_resets": pick, "t": None, "s": None, "tries": 0}
            e.pop("sw", None)
        self.save()
        return "done"

    # ---- billing check (plan billing-check G1-G6): which login the new claude sends requests with
    def billing_checks(self):
        ents = self.reg["entries"]
        if any(x.get("state") == "switching" for x in ents.values()):
            return
        if self.cfg["tick_budget_s"] - (time.time() - self.t0) < TIMEOUT["probe"] + 5:
            return
        e = next((x for x in ents.values() if x.get("state") == "watching" and x.get("billing")), None)
        if not e:
            return
        b = e["billing"]
        homes = {a["id"]: a["home"] for a in self.accts.get("accounts", [])}
        if b["holder"] != b["target"]:
            return self.billing_done(e, "holder-not-target")
        if b["target"] not in homes or b["source"] not in homes:
            return self.billing_done(e, "unknown")
        side = "t" if b["t"] is None else "s"
        r = probe(homes[b["target"] if side == "t" else b["source"]], self.cfg)
        if r is None or r.get("resets") is None:
            b["tries"] += 1
            if b["tries"] >= 3:
                return self.billing_done(e, "unknown")
        else:
            b[side] = {"pct": r["pct"], "resets": int(r["resets"])}
        self.save()
        if b["t"] and b["s"]:
            same = same_schedule(b["t"]["resets"], b["s"]["resets"])
            self.billing_done(e, "same-reset" if same else "distinct-login")

    def billing_done(self, e, result):
        b = e.pop("billing")
        t, s_ = b.get("t") or {}, b.get("s") or {}
        changed = None
        if b.get("pick_resets") is not None and t.get("resets") is not None:
            changed = 0 if same_schedule(int(b["pick_resets"]), t["resets"]) else 1
        log("billing-check", sid=s8(e["sid"]), holder=s8(b["holder"]), source=s8(b["source"]), target=s8(b["target"]),
            result=result, target_pct=t.get("pct"), target_resets=t.get("resets"), source_pct=s_.get("pct"),
            source_resets=s_.get("resets"), target_resets_changed=changed)
        sid, tg, sr = s8(e["sid"]), s8(b["target"]), s8(b["source"])
        if result == "distinct-login":
            text = (f"세션 {sid} 확인: 새 claude 는 이전 계정 {sr} 과 다른 계정 로그인으로 요청함 "
                    f"(새 계정 {tg} 초기화 {hm(t['resets'])} · 이전 계정 초기화 {hm(s_['resets'])})")
        elif result == "same-reset":
            text = f"세션 {sid} 확인 필요: 새 계정 {tg} 과 이전 계정 {sr} 의 초기화 시각이 같아 구분 못 함"
        elif result == "holder-not-target":
            text = f"세션 {sid} 확인 필요: 새 claude 가 옮겨 간 계정 폴더로 실행되지 않음"
        else:
            text = f"세션 {sid} 확인 필요: 사용량 응답을 읽지 못함"
        if changed == 1 and result == "distinct-login":
            text += " · 고를 때와 초기화 시각이 달라 확인 필요"
        notify(text)
        self.save()

    def phase(self, e, ph, **extra):
        e["sw"].update(phase=ph, phase_at=time.time(), **extra)
        self.save()

    def back_to_watching(self, e, why):
        remove_launcher((e.get("sw") or {}).get("launcher"))
        log("back-to-watching", sid=s8(e["sid"]), why=why)
        e["state"] = "watching"
        e.pop("sw", None)
        self.save()
        return "done"

    # ---- observing records (ADR-10 cancel-observing, §3a stop-observing; chat only since D6)
    def enter_observe(self, e, state, reason=None):
        now = time.time()
        e["state"] = state
        e["observe"] = {"reason": reason, "started_at": now, "until": now + 600}
        log(state, sid=s8(e["sid"]), reason=reason)
        self.save()
        return "done"

    def observing(self, e):
        sw, ob = e.get("sw") or {}, e.get("observe") or {}
        old = sw.get("old") or {}
        if same_identity(old.get("pid"), old.get("start") or []):
            if time.time() < ob.get("until", 0):
                return
            if e["state"] == "cancel-observing":
                return self.fail(e, "cancel-abandoned")
            return self.back_to_watching(e, "busy-at-stop-expired")
        e["state"] = "switching"
        e.pop("observe", None)
        self.phase(e, "stopped")
        self.drive(e)

    # ---- the switch machine: one dispatch per observation (§3a table, plan D5/D6)
    def drive(self, e):
        fresh = (e.get("sw") or {}).get("tick_id") == self.tick_id
        deadline = time.time() + self.cfg["switch_budget_s"]
        while time.time() < deadline:
            r = self.step(e, fresh)
            self.aftercare()
            if r == "done" or e.get("state") != "switching":
                return
            time.sleep(2)

    def step(self, e, fresh):
        sw, kind = e["sw"], e["kind"]
        accts = self.orca.accounts()
        if accts is None:
            sw.setdefault("unobs_since", time.time())
            if time.time() - sw["unobs_since"] > 3600 and not sw.get("unobs_notified"):
                sw["unobs_notified"] = True
                notify(f"세션 {s8(e['sid'])}: Orca 계정 목록을 1시간째 못 읽음. {hint(e['sid'])}")
            self.save()
            return "wait"
        self.accts = accts
        sw.pop("unobs_since", None)
        hs = holders(e["sid"], accts, e)
        self.follow(e, hs)  # D6': re-key before any phase logic
        cls, h = classify(e, hs)
        ph, age = sw["phase"], time.time() - sw.get("phase_at", 0)
        if sw.get("phase_at", 0) - time.time() > 300:
            age = 10 ** 9  # clock rollback guard
        if cls == "multiple":
            return self.fail(e, "two-writers")
        if ph == "planned":
            if cls == "old":
                if not fresh:
                    return self.back_to_watching(e, "reconcile-before-select")
                if cancelled(e):
                    return self.cancel_clean(e)
                if kind == "terminal":  # prove the tab and check for a draft before touching the global account
                    row = prove_tab(self.orca, h["pid"])
                    if not row or row["tabId"] != (e.get("terminal") or {}).get("tabId"):
                        return self.fail(e, "terminal-binding")
                    st = screen_state((self.orca.screen(row["handle"]) or [])[-SCREEN_TAIL:])
                    if st != "empty":
                        log("waiting-draft", sid=s8(e["sid"]), screen=st)
                        return self.back_to_watching(e, f"screen-{st}")
                if not self.still_idle(h):
                    return self.back_to_watching(e, "busy-before-select")
                if kind == "terminal":
                    return self.term_stop(e, h, row)  # D11: one tab, no global account select
                return self.do_select(e)
            if cls == "none":
                return self.fail(e, "holder-vanished-before-stop")
            return self.fail(e, "manual-resume")
        if ph == "selecting":
            return self.selecting(e, cls, h, age)
        if kind == "chat":
            return self.step_chat(e, cls, h, ph, age, fresh, accts)
        return self.step_terminal(e, cls, h, ph, age, accts)

    # ---- select with persisted intent (plan D6', D6'', D6''')
    def do_select(self, e):
        sw = e["sw"]
        now = time.time()
        batches = self.reg.setdefault("aftercare", [])
        b = next((x for x in batches if x.get("id") == sw.get("batch")), None)
        if b is None:
            b = {"id": uuid.uuid4().hex, "owner": e["sid"], "source": sw["source"], "target": sw["target"],
                 "select_at": now, "items": self.snapshot(e), "notified": False}
            batches.append(b)
            sw["batch"] = b["id"]
        else:
            b["select_at"] = now
        sw.update(phase="selecting", phase_at=now, select_at=now)
        self.save()  # one write: intent + snapshot before the side effect
        ok = self.orca.select(sw["target"])
        a = self.orca.accounts()
        log("select", sid=s8(e["sid"]), ok=ok)
        if ok and a and a.get("active") == sw["target"]:
            self.phase(e, "selected" if e["kind"] == "chat" else "relaunching")
        return "next"

    def selecting(self, e, cls, h, age):
        sw, chat = e["sw"], e["kind"] == "chat"
        active = (self.accts or {}).get("active")
        if cls == "old":
            if active == sw["target"]:
                self.phase(e, "selected" if chat else "relaunching")
                return "next"
            if active == sw["source"] and self.still_idle(h) and not sw.get("reselected") and not cancelled(e):
                sw["reselected"] = True
                sw["retries"] += 1
                return self.do_select(e)
            return self.back_to_watching(e, "select-not-effective")
        if cls == "target":
            self.phase(e, "selected" if chat else "relaunching")
            return "next"
        if cls == "other":
            return self.fail(e, "account-changed")
        if chat:
            if active == sw["target"]:
                self.phase(e, "selected")
                return "next"
            return self.fail(e, "account-changed")
        if age < self.cfg["relaunch_wait_s"]:
            return "wait"
        return self.fail(e, "no-relaunch")

    def account_notice(self):
        """Plan account-sync REQ-S5: one notice per account that appears later without the plugin. Reads only."""
        if self.accts is None or not self.cfg.get("auto_watch", True):
            return
        ids = [a["id"] for a in self.accts["accounts"]]
        d = read_json(p("accounts.json"), None)
        if not isinstance(d, dict) or not isinstance(d.get("seen"), list):
            write_json(p("accounts.json"), {"seen": ids})
            return
        seen, new = set(d["seen"]), False
        for a in self.accts["accounts"]:
            if a["id"] in seen:
                continue
            seen.add(a["id"])
            new = True
            if not has_plugin(a["home"]):
                notify(f"계정 {s8(a['id'])} 이 새로 보여. 이 계정에는 플러그인이 없어서 새 세션이 자동 등록되지 않아. "
                       "/quota-switch:install 을 다시 실행해.")
        if new:
            write_json(p("accounts.json"), {"seen": sorted(seen)})

    # ---- chat rows (design §3a, D5)
    def step_chat(self, e, cls, h, ph, age, fresh, accts):
        sw = e["sw"]
        if ph == "selected":
            if cls == "old":
                if not fresh:
                    return self.back_to_watching(e, "reconcile-before-stop")
                if cancelled(e):
                    return self.cancel_clean(e)
                return self.stop(e, h)
            if cls == "none":
                # measured: `orca account select` itself ends idle Orca chat processes within ~2 s
                log("stopped-by-orca-select", sid=s8(e["sid"]))
                self.phase(e, "stopped")
                return "next"
            return self.fail(e, "manual-resume")
        if ph == "stopping":
            if cls == "old":
                return self.stopping_old(e, h, age)
            if cls == "none":
                self.phase(e, "stopped")
                return "next"
            return self.fail(e, "manual-resume")
        if ph == "stopped":
            if cls == "none":
                return self.resume(e)
            return self.fail(e, "manual-resume")
        if ph in ("resuming", "resumed"):
            tok = transcript_token(e["sid"], sw["op_token"], accts)
            if cls == "none":
                if sw.get("send_rejected") and not sw.get("resent"):
                    if sw["retries"] >= self.cfg["max_retries"]:
                        return self.fail(e, "send-rejected")
                    sw["retries"] += 1
                    sw["resent"] = True
                    return self.resume(e)
                if age >= 180:
                    return self.fail(e, "uncertain")
                return "wait"
            if cls == "target":
                if tok == "present":
                    return self.verify(e, h)
                return self.fail(e, "uncertain") if age >= 180 else "wait"
            return self.fail(e, "manual-resume")
        return self.fail(e, f"unknown-phase-{ph}")

    # ---- terminal rows (plan D6)
    # ---- D11: stop this tab's claude, then type the launcher path into its shell
    def term_stop(self, e, h, row):
        sw, t = e["sw"], e.get("terminal") or {}
        if ppid_of(h["pid"]) != t.get("shell_pid") or not same_identity(t.get("shell_pid"), t.get("shell_start")):
            return self.fail(e, "terminal-binding")  # G5: the claude must run directly in the bound shell
        pa = procargs(h["pid"])
        toks, why = resume_tokens(pa[1], e["sid"]) if pa else (None, "procargs")
        if toks and not check_claude_bin(pa[0], self.cfg.get("claude_team"), self.cfg.get("claude_ident")):
            return self.fail(e, "claude-bin")  # before any signal: exec the verified running binary, not PATH
        if toks:
            toks[0] = pa[0]
        op = "qs-" + uuid.uuid4().hex[:12]
        path = write_launcher(op, launcher_env(pa[2], h["home"], sw["target_home"]), toks) if toks else None
        if not path:
            return self.fail(e, "launcher")
        self.phase(e, "stopping", launcher=path, row=row, stop_actions=[])
        return self.term_signal(e, h, signal.SIGTERM, "TERM")

    def old_ok(self, e, h):
        """D11': the exact registered claude: same pid + kernel start, holder of our chain, child of the bound shell."""
        old, t = e["sw"]["old"], e.get("terminal") or {}
        return bool(h) and h["pid"] == old["pid"] and same_identity(old["pid"], old["start"]) \
            and ppid_of(old["pid"]) == t.get("shell_pid")

    def term_signal(self, e, h, sig, name):
        sw = e["sw"]
        if not self.old_ok(e, h):
            # alive with the same pid+start but no longer the claude of the bound shell: never signal, never type
            return self.fail(e, "terminal-binding")
        sw["stop_actions"].append(name)
        if name == "TERM":
            sw["stop_at"] = time.time()
        self.save()  # intent first
        os.kill(h["pid"], sig)
        sw.setdefault("sent", []).append(name)
        self.save()
        log("stop-sent", sid=s8(e["sid"]), action=name)
        return "next"

    def term_type(self, e):
        sw, t = e["sw"], e.get("terminal") or {}
        row = sw.get("row") or {}
        tty = ps_field(t.get("shell_pid"), "tty")
        fg = tty_foreground(tty) if re.match(r"^ttys\d+$", tty or "") else None
        if not same_identity(t.get("shell_pid"), t.get("shell_start")) or fg != [t.get("shell_pid")] \
                or not row_still(self.orca, row):
            return self.fail(e, "terminal-binding")
        if time.time() - sw.get("stop_at", 0) > TYPE_WINDOW_S:
            return self.fail(e, "terminal-binding")  # G3: a person may be using that shell by now
        now = time.time()
        sw.update(phase="typing", phase_at=now, typed_at=now)
        self.save()  # intent first: never typed twice (D11'')
        ok = self.orca.terminal_send(row["handle"], " " + shlex.quote(sw["launcher"]))  # leading space: no history
        log("launcher-typed", sid=s8(e["sid"]), ok=ok)
        sw.update(phase="relaunching", phase_at=now)
        self.save()
        return "next"

    def step_terminal(self, e, cls, h, ph, age, accts):
        sw = e["sw"]
        if ph == "stopping":
            if cls == "old":
                acts, sent = sw.setdefault("stop_actions", []), sw.get("sent") or []
                if not acts:  # crash between the stopping write and the TERM intent: re-check before signalling
                    if age >= 30 or not self.still_idle(h):
                        return self.back_to_watching(e, "stop-not-started")
                    return self.term_signal(e, h, signal.SIGTERM, "TERM")
                # TERM intent without confirmation (crash around os.kill): never signal again — wait, then fail closed
                if age >= 45:
                    return self.fail(e, "stop")
                if age >= 30 and "KILL" not in acts and "TERM" in sent:
                    return self.term_signal(e, h, signal.SIGKILL, "KILL")
                return "wait"
            if cls == "none":
                return self.term_type(e)
            return self.fail(e, "manual-resume")
        if ph == "typing":  # a crash between the intent write and the phase update: never resend (D11'')
            sw.update(phase="relaunching", phase_at=sw.get("typed_at") or time.time())
            self.save()
            return "next"
        if ph in ("selected", "relaunching"):
            if cls in ("old", "none"):
                ran = bool(sw.get("launcher")) and not os.path.exists(sw["launcher"])
                if age < self.cfg["relaunch_wait_s"] * (2 if ran else 1):
                    return "wait"
                # G4: the launcher removed itself, so the shell ran it; claude may still appear -> no resume advice
                return self.fail(e, "relaunch-unclear" if ran else "no-relaunch")
            if cls == "target":
                if ppid_of(h["pid"]) != (e.get("terminal") or {}).get("shell_pid"):
                    return self.fail(e, "manual-resume")  # D11: only a claude started by our launcher in the bound shell
                sw["new"] = {"pid": h["pid"], "start": h["start"]}
                self.phase(e, "consenting")
                return "next"
            return self.fail(e, "manual-resume")
        if ph == "consenting":
            return self.consenting(e, cls, h, age)
        if ph == "continuing":
            if cls == "none":
                return self.fail(e, "uncertain")
            if cls == "target":
                tok = transcript_token(e["sid"], sw["op_token"], accts)
                if tok == "present":
                    return self.verify(e, h)
                return self.fail(e, "uncertain") if age >= 180 else "wait"
            return self.fail(e, "manual-resume")
        return self.fail(e, f"unknown-phase-{ph}")

    def consenting(self, e, cls, h, age):
        sw = e["sw"]
        if cls != "target":
            if cls == "none" and age < self.cfg["relaunch_wait_s"]:
                return "wait"
            return self.fail(e, "uncertain" if cls == "none" else "manual-resume")
        auto = bool(self.cfg.get("auto_consent_copy"))
        if not auto and h["status"] == "waiting" and sw.get("consent_notified"):
            return self.fail(e, "needs-consent") if age >= self.cfg["consent_wait_s"] else "wait"
        row = prove_tab(self.orca, h["pid"])
        if not row or row["tabId"] != (e.get("terminal") or {}).get("tabId"):
            return self.fail(e, "terminal-binding")
        email = self.email(sw["target"])
        ds = dialog_state(self.orca.screen(row["handle"]), email)
        k = ds["kind"]
        if k in ("d1", "d2"):
            sw.pop("odd", None)
            enter = sw.setdefault("enter", {})
            if k in enter:
                return "wait" if time.time() - enter[k] < ENTER_WAIT_S else self.fail(e, "dialog")
            if not auto:
                if not sw.get("consent_notified"):
                    sw["consent_notified"] = True
                    self.save()
                    notify(f"터미널 세션 {s8(e['sid'])} 이 계정 확인 창에서 기다림: 'Copy to … and continue' → 'Continue' 를 직접 골라줘")
                return self.fail(e, "needs-consent") if age >= self.cfg["consent_wait_s"] else "wait"

            def mark():
                enter[k] = time.time()
                self.save()
            if not answer_dialog(self.orca, row, ds, email, mark):
                return self.fail(e, "dialog")
            log("dialog-answered", sid=s8(e["sid"]), dialog=k)
            return "next"
        if k in ("mismatch", "consent"):
            if not settled(sw, k):
                self.save()
                return "wait"
            return self.fail(e, "needs-consent")
        sw.pop("odd", None)
        if h["status"] == "idle" and k == "empty":
            return self.continue_terminal(e, row)
        return self.fail(e, "needs-consent") if age >= self.cfg["consent_wait_s"] else "wait"

    def cancel_clean(self, e):
        remove_launcher((e.get("sw") or {}).get("launcher"))
        log("cancelled-clean", sid=s8(e["sid"]))
        self.reg["entries"].pop(e["sid"], None)
        self.save()
        return "done"

    # ---- stop (§4 chat 2)
    def stop(self, e, h):
        sw = e["sw"]
        self.phase(e, "stopping", stop_actions=[])
        if cancelled(e) or not same_identity(h["pid"], h["start"]) or not self.still_idle(h):
            return "next"  # stopping/old row decides (no stop action issued)
        os.kill(h["pid"], signal.SIGTERM)
        sw["stop_actions"].append("TERM")
        self.save()
        log("stop-sent", sid=s8(e["sid"]), pid=h["pid"], action="TERM")
        return "next"

    def stopping_old(self, e, h, age):
        sw = e["sw"]
        acts = sw.setdefault("stop_actions", [])
        if age < 45:
            if cancelled(e) or not sw.get("tick_id") == self.tick_id:
                return "wait"
            if age >= 30 and "KILL" not in acts and "TERM" in acts:
                if same_identity(h["pid"], h["start"]):
                    os.kill(h["pid"], signal.SIGKILL)
                    acts.append("KILL")
                    self.save()
            return "wait"
        if cancelled(e):
            e["cancelled"] = True
            return self.enter_observe(e, "cancel-observing")
        if self.still_idle(h) and acts:
            if sw["retries"] >= self.cfg["max_retries"]:
                return self.fail(e, "stop")
            sw["retries"] += 1
            sw["tick_id"] = self.tick_id
            return self.stop(e, h)
        return self.enter_observe(e, "stop-observing", "busy-at-stop")

    # ---- resume (§4 chat 3)
    def resume(self, e):
        sw = e["sw"]
        ok = False
        for _ in range(3):
            a = self.orca.accounts()
            if a and a.get("active") == sw["target"]:  # D6 item 4: never reselect the active account
                ok = True
                break
            if self.orca.select(sw["target"]):
                a = self.orca.accounts()
                if a and a.get("active") == sw["target"]:
                    ok = True
                    break
            time.sleep(2)
        if not ok:
            return self.fail(e, "account-confirm")
        if holders(e["sid"], self.accts, e):
            return "next"
        token = "qs-" + uuid.uuid4().hex[:12]
        self.phase(e, "resuming", op_token=token, send_rejected=False)
        r = self.orca.agent_send(e["orca_session_id"], message(token, sw["source"], sw["target"], sw.get("pct")))
        log("resume-send", sid=s8(e["sid"]), result=r)
        if r == "ok":
            self.phase(e, "resumed")
        elif r == "rejected":
            sw["send_rejected"] = True
            self.save()
        return "next"

    def continue_terminal(self, e, row):
        sw = e["sw"]
        if not self.orca.wait_idle(row["handle"], 60000):
            token = "qs-" + uuid.uuid4().hex[:12]
            self.phase(e, "continuing", op_token=token, row=row)
            log("tui-idle-timeout", sid=s8(e["sid"]))
            return "wait"
        if not row_still(self.orca, row):
            return self.fail(e, "terminal-binding")
        st = screen_state((self.orca.screen(row["handle"]) or [])[-SCREEN_TAIL:])
        if st == "consent":
            return self.fail(e, "needs-consent")
        if st != "empty":
            return self.fail(e, f"screen-{st}")
        token = "qs-" + uuid.uuid4().hex[:12]
        self.phase(e, "continuing", op_token=token, row=row)
        ok = self.orca.terminal_send(row["handle"],
                                     message(token, sw["source"], sw["target"], sw.get("pct"), one_line=True))
        log("continue-typed", sid=s8(e["sid"]), ok=ok)
        return "next"

    def verify(self, e, h):
        sw = e["sw"]
        old = sw["old"]
        if same_identity(old["pid"], old["start"]):
            return "wait"
        if h["home"] != sw["target_home"] or (e["kind"] == "chat" and h["pid"] == old["pid"]):
            return self.fail(e, "verify")
        if e["kind"] == "terminal" and sw.get("row"):
            r, t = sw["row"], e.setdefault("terminal", {})
            t.update(handle=r["handle"], ptyId=r.get("ptyId"), incarnationId=r["incarnationId"], tabId=r["tabId"])
            sh = ppid_of(h["pid"])
            if sh > 1:
                t.update(shell_pid=sh, shell_start=kinfo(sh))
        return self.success(e, h)

    # ---- aftercare (plan D6 item 5, D6', D6'', D6''')
    def snapshot(self, e):
        items, own = [], set(chain_of(e))
        for h in live_sessions(self.accts or {"accounts": []}):
            if h.get("entrypoint") != "cli":
                continue
            me = h["sid"] in own or bool(own.intersection(h.get("former") or []))
            it = {"pid": h["pid"], "start": h["start"], "sid": h["sid"], "chain": [], "status": h["status"],
                  "self": me}
            if h["status"] == "busy" and not me:
                it["request"] = last_user_request(h["sid"], self.accts)  # registry only (ADR-11)
            items.append(it)
        return items

    def aftercare(self):
        batches = self.reg.get("aftercare") or []
        if not batches or self.accts is None:
            return
        lives = live_sessions(self.accts)
        for b in list(batches):
            owner = self.find_entry(b.get("owner", ""))
            pending = 0
            for it in b["items"]:
                if not it.get("done") and self.care(b, it, owner, lives) == "consent":
                    pending += 1
            if pending and not b.get("notified"):
                b["notified"] = True
                notify(f"다른 터미널 {pending}개가 계정 확인 창에서 기다림: 'Copy to … and continue' → 'Continue' 를 직접 골라줘")
            if all(it.get("done") for it in b["items"]):
                batches.remove(b)
                log("aftercare-end", batch=b["id"][:8])
            self.save()

    def needs_reminder(self, it):
        return it.get("status") in ("busy", "shell") and bool(self.cfg.get("remind_interrupted")) \
            and not it.get("reminded")

    def drop(self, it, reason, lost=False):
        it["done"] = True
        log("aftercare-drop", sid=s8(it["sid"]), reason=reason)
        if lost and self.needs_reminder(it):
            notify(f"다른 터미널 {s8(it['sid'])} 에 이어서 하라는 메시지를 못 보냄({reason}). 그 터미널을 직접 확인해줘.")
        return "done"

    def care(self, b, it, owner, lives):
        now = time.time()
        deadline = b["select_at"] + self.cfg["relaunch_wait_s"] + self.cfg["consent_wait_s"]
        if it.get("self"):
            st = (owner or {}).get("state", "")
            if st in ("switching", "cancel-observing", "stop-observing"):
                return "dormant"
            if st not in ("failed:account-changed", "failed:no-relaunch"):
                it["done"] = True
                return "done"
        ids = set((it.get("chain") or []) + [it["sid"]])
        hs = [h for h in lives if h["sid"] in ids or ids.intersection(h.get("former") or [])]
        if len(hs) > 1:
            return self.drop(it, "multiple", lost=True)
        if not hs:
            return self.drop(it, "deadline", lost=True) if now >= deadline else "wait"
        h = hs[0]
        if h["pid"] == it["pid"] and list(h["start"]) == list(it["start"]):
            selecting = bool(owner) and (owner.get("sw") or {}).get("phase") == "selecting"
            if now >= b["select_at"] + self.cfg["relaunch_wait_s"] and not selecting:
                return self.drop(it, "not-relaunched")
            return "wait"
        if h["sid"] != it["sid"]:
            it.setdefault("chain", []).append(it["sid"])
            it["sid"] = h["sid"]
        if now >= deadline:
            return self.drop(it, "deadline", lost=True)
        if not parent_ok(h["pid"], {"kind": "terminal"}):
            return self.drop(it, "parent", lost=True)
        auto = bool(self.cfg.get("auto_consent_copy"))
        if h["status"] == "waiting" and not auto and it.get("seen_dialog"):
            return "consent"
        if h["status"] not in ("waiting", "idle"):
            return "wait"
        row = prove_tab(self.orca, h["pid"])
        if not row or (it.get("tabId") and row["tabId"] != it["tabId"]) or (
                it.get("self") and row["tabId"] != ((owner or {}).get("terminal") or {}).get("tabId")):
            return self.drop(it, "proof", lost=True)
        it["tabId"] = row["tabId"]
        email = self.email_of_home(h["home"])
        ds = dialog_state(self.orca.screen(row["handle"]), email)
        k = ds["kind"]
        if k in ("d1", "d2"):
            it.pop("odd", None)
            it["seen_dialog"] = True
            if not auto:
                return "consent"
            enter = it.setdefault("enter", {})
            if k in enter:
                return "wait" if now - enter[k] < ENTER_WAIT_S else self.drop(it, "dialog", lost=True)

            def mark():
                enter[k] = time.time()
                self.save()
            if not answer_dialog(self.orca, row, ds, email, mark):
                return self.drop(it, "dialog", lost=True)
            log("aftercare-dialog", sid=s8(it["sid"]), dialog=k)
            return "wait"
        if k in ("mismatch", "consent"):
            if not settled(it, k):
                self.save()
                return "wait"
            return self.drop(it, "needs-consent", lost=True)
        it.pop("odd", None)
        if h["status"] == "idle" and k == "empty":
            if self.needs_reminder(it):
                tok = "qs-" + uuid.uuid4().hex[:12]
                it["reminded"] = tok
                self.save()  # intent before the send; never resent
                ok = row_still(self.orca, row) and self.orca.terminal_send(
                    row["handle"], reminder(tok, b["source"], b["target"], it["status"], it.get("request")))
                log("aftercare-remind", sid=s8(it["sid"]), ok=ok, status=it["status"])
            it["done"] = True
            return "done"
        return "wait"


# ---------------------------------------------------------------- register / unregister (§6, S1, A3)
def own_claude(sid):
    """Walk up from this process to the claude process holding sid."""
    cfgdir = os.environ.get("CLAUDE_CONFIG_DIR") or os.path.expanduser("~/.claude")
    pid = os.getppid()
    for _ in range(12):
        if pid <= 1:
            return None
        d = read_json(os.path.join(cfgdir, "sessions", f"{pid}.json"), None)
        if isinstance(d, dict) and d.get("sessionId") == sid:
            k = kinfo(pid)
            if k:
                return pid, k
        try:
            pid = int(ps_field(pid, "ppid") or 0)
        except ValueError:
            return None
    return None


def is_terminal_host(pid):
    pa = procargs(pid)
    return bool(pa) and os.path.basename(pa[0]) == "orca-terminal-host" and "/orca/daemon-host/" in pa[0]


def terminal_binding(cfg, cpid, shell_pid, spa):
    """S1 + plan re-gate: prove the Orca handle is the pty claude runs on, then record it."""
    if not spa:
        raise Fatal("터미널 셸 정보를 읽지 못했어.")
    exe, argv, _ = spa
    shell = os.path.basename(argv[0] if argv else exe).lstrip("-")
    # the handle comes from the environment Orca launched claude with (read from the claude process itself, D8)
    he = launch_tab(cpid)
    handle, tab = he if he else ("", "")
    if he and (os.environ.get("ORCA_TERMINAL_HANDLE") != handle or os.environ.get("ORCA_TAB_ID") != tab):
        raise Fatal("이 명령의 Orca 탭 정보가 claude 프로세스와 달라서 등록하지 않아.")
    if not HANDLE_RE.match(handle):
        raise Fatal("Orca 터미널 탭이 아니야 (claude 프로세스에 ORCA_TERMINAL_HANDLE 없음). Orca 채팅이나 Orca 터미널에서만 쓸 수 있어.")
    if shell not in SHELLS:
        raise Fatal(f"지원하지 않는 셸이야 ({shell}). zsh · bash · sh 만 지원해.")
    up = ppid_of(shell_pid)
    if ps_field(up, "comm") == "/usr/bin/login":  # setuid-root: KERN_PROCARGS2 is refused for it
        up = ppid_of(up)
    if not is_terminal_host(up):
        raise Fatal("claude 가 Orca 터미널 셸 바로 아래에서 돌고 있지 않아 (tmux · screen · ssh 안이면 지원 안 함).")
    tty = ps_field(cpid, "tty")
    if not re.match(r"^ttys\d+$", tty) or tty != ps_field(shell_pid, "tty"):
        raise Fatal("claude 와 셸의 터미널이 달라서 등록하지 않아.")
    o = Orca(cfg)
    info = o.terminal(handle)
    if not info or not tab or info.get("tabId") != tab or info.get("orphaned") \
            or not info.get("ptyId") or not info.get("incarnationId"):
        raise Fatal("Orca 터미널 정보(탭 ID · 쓰기 가능 · 연결 상태)가 이 셸과 맞지 않아서 등록하지 않아.")
    return {"handle": handle, "ptyId": info["ptyId"], "incarnationId": info["incarnationId"], "tabId": tab,
            "shell_pid": shell_pid, "shell_start": kinfo(shell_pid), "shell_name": shell}


def resolve_order(order, ids):
    """config order(전체 id 나 앞부분 · 예: 8자리)를 전체 id 순서로. 한 계정에만 맞는 값만 쓰고 나머지 계정은 뒤에 붙인다."""
    want = []
    for x in order or []:
        m = [i for i in ids if isinstance(x, str) and x and i.startswith(x)]
        if len(m) == 1 and m[0] not in want:
            want.append(m[0])
    return want + [i for i in ids if i not in want]


def order_lines(order, ids, names=None):
    """status 용: 실제 적용되는 전환 순서와 무시된 order 값. names = {id: 메일} (status 출력 전용)."""
    names = names or {}
    lines = ["전환 순서(지금 계정 다음부터 돌아감): "
             + " → ".join(s8(i) + (f"({names[i]})" if names.get(i) else "") for i in resolve_order(order, ids))
             + ("" if order else " · order 비어 있어 Orca 목록 순서")]
    seen, bad = [], []
    for x in order or []:  # resolve_order 와 같은 규칙으로 무시된 값을 모은다
        m = [i for i in ids if isinstance(x, str) and x and i.startswith(x)]
        if len(m) == 1 and m[0] not in seen:
            seen.append(m[0])
        else:
            bad.append(x)
    if bad:
        lines.append("  무시한 order 값: " + ", ".join(repr(x) for x in bad) + " · 맞는 계정이 없음 · 여러 계정에 맞음 · 중복 중 하나")
    return lines


def optout_ids():
    d = read_json(p("optout.json"), {})
    return set(d.get("ids") or []) if isinstance(d, dict) else set()


def optout_update(add=(), remove=()):
    """Plan auto-watch REQ-A4/G5: ids the person unwatched by hand (with their sid chain); newest 500 kept."""
    drop = set(add) | set(remove)
    d = read_json(p("optout.json"), {})
    ids = [x for x in (d.get("ids") or [] if isinstance(d, dict) else []) if x not in drop]
    ids = (ids + [x for x in add if UUID_RE.match(str(x))])[-500:]
    write_json(p("optout.json"), {"ids": ids})


def chain_ids(sid):
    reg = read_json(p("registry.json"), {"entries": {}}).get("entries", {})
    for e in reg.values():
        if e.get("sid") == sid or sid in (e.get("sid_chain") or []):
            return [e["sid"]] + list(e.get("sid_chain") or [])
    return [sid]


def claude_by_env(sid):
    """Plan auto-watch G1: the detached hook child finds its claude by CLAUDE_PID, with the same proof as own_claude."""
    try:
        pid = int(os.environ.get("CLAUDE_PID", ""))
    except ValueError:
        return None
    cfgdir = os.environ.get("CLAUDE_CONFIG_DIR") or os.path.expanduser("~/.claude")
    d = read_json(os.path.join(cfgdir, "sessions", f"{pid}.json"), None)
    if pid > 1 and isinstance(d, dict) and d.get("sessionId") == sid:
        k = kinfo(pid)
        if k:
            return pid, k
    return None


def auto_register():
    """SessionStart hook body (plan auto-watch): silent; every outcome is a log code."""
    sid = os.environ.get("CLAUDE_CODE_SESSION_ID", "")

    def skip(code):
        log("auto-watch-skip", sid=s8(sid) if UUID_RE.match(sid) else None, reason=code)
    if not UUID_RE.match(sid):
        return skip("no-sid")
    cfg = load_config()
    if not cfg.get("auto_watch", True):
        return skip("off")
    if sid in optout_ids():
        return skip("optout")
    reg = read_json(p("registry.json"), {"entries": {}}).get("entries", {})
    if sid in reg or any(sid in (e.get("sid_chain") or []) for e in reg.values()):
        return skip("known")
    me = claude_by_env(sid)
    if not me:
        return skip("no-process")
    pa = procargs(me[0])
    if not pa:
        return skip("no-procargs")
    if any(a in ("-p", "--print") or a.startswith("--print=") for a in (pa[1] or [])[1:]):
        return skip("headless")
    try:
        body = binding_body(cfg, me)
    except Fatal:
        return skip("not-orca")
    body["auto"] = True
    publish(sid, "watch", body)
    log("auto-watch", sid=s8(sid), kind=body["kind"])


def cmd_register(args, cfg):
    sid = os.environ.get("CLAUDE_CODE_SESSION_ID", "")
    if not UUID_RE.match(sid):
        raise Fatal("이 명령은 Claude Code 세션 안에서만 쓸 수 있어 (CLAUDE_CODE_SESSION_ID 없음).")
    if not os.path.exists(PLIST) and not TEST["on"]:
        raise Fatal("감시기가 설치돼 있지 않아. 먼저 /quota-switch:install 을 실행해.")
    me = own_claude(sid)
    if not me:
        raise Fatal("이 세션의 claude 프로세스를 찾지 못했어.")
    body = binding_body(cfg, me)
    optout_update(remove=chain_ids(sid))
    seq = publish(sid, "watch", body)
    print(f"등록 요청 완료 · 세션 {sid[:8]} · 종류 {body['kind']} · 요청 번호 {seq}")
    print(f"감시기가 1분 안에 반영해. 이 계정의 주간 사용량이 {cfg['threshold']}% 이상이 되면, 이 세션이 쉬는 상태일 때 다른 계정으로 옮겨 다시 띄운다.")


def binding_body(cfg, me):
    cpid, cstart = me
    parent = ppid_of(cpid)
    ppa = procargs(parent)
    body = {"requester": {"pid": cpid, "start": cstart}}
    if ppa and os.path.basename(ppa[0]) == "orca-provider-exec":
        osid = os.environ.get("ORCA_AGENT_SESSION_ID", "")
        if not ORCA_SID_RE.match(osid):
            raise Fatal("Orca 채팅 ID(ORCA_AGENT_SESSION_ID)를 읽지 못했어.")
        body.update(kind="chat", orca_session_id=osid)
    else:
        body.update(kind="terminal", terminal=terminal_binding(cfg, cpid, parent, ppa))
    return body


def cmd_unregister(args, cfg):
    sid = args.sid or os.environ.get("CLAUDE_CODE_SESSION_ID", "")
    if not UUID_RE.match(sid):
        reg = read_json(p("registry.json"), {"entries": {}})["entries"]
        full = [k for k in reg if k.startswith(sid)] if sid else []
        if len(full) != 1:
            raise Fatal("세션 ID 를 알 수 없어.")
        sid = full[0]
    optout_update(add=chain_ids(sid))
    seq = publish(sid, "unwatch", {})
    print(f"해제 요청 완료 · 세션 {sid[:8]} · 요청 번호 {seq}")


# ---------------------------------------------------------------- status / usage / manual
def cmd_status(args, cfg):
    o = Orca(cfg)
    a = o.accounts()
    reg = read_json(p("registry.json"), {"entries": {}})["entries"]
    pending = [(s, s8(sid), op) for s, sid, op, _ in inbox_files()]
    loaded = run(["/bin/launchctl", "print", f"gui/{os.getuid()}/{LABEL}"], 10)[0] == 0
    print(f"감시기: {'설치·실행 중' if loaded else '실행 안 됨'} · 기준 {cfg['threshold']}% · 상태 폴더 {STATE['home']}")
    print(f"설정: 기록 공유 자동 동의(auto_consent_copy) {'켬' if cfg.get('auto_consent_copy') else '끔'}"
          f" · 끊긴 터미널 리마인드(remind_interrupted) {'켬' if cfg.get('remind_interrupted') else '끔'}")
    ac = read_json(p("registry.json"), {}).get("aftercare") or []
    if ac:
        print(f"전환 뒤 처리 중인 다른 터미널: {sum(1 for b in ac for it in b.get('items', []) if not it.get('done'))}개")
    if a is None:
        print("Orca 계정 목록: 읽기 실패")
    else:
        names = {x["id"]: x.get("email") or "" for x in a["accounts"]}  # status 출력에만 메일 표시(오너 결정 12-16)
        for x in a["accounts"]:
            mail = f" ({names[x['id']]})" if names[x["id"]] else ""
            print(f"  계정 {s8(x['id'])}{mail}{' (활성)' if x['id'] == a['active'] else ''}")
        for ln in order_lines(cfg.get("order"), [x["id"] for x in a["accounts"]], names):
            print(ln)
    print(f"등록 세션 {len(reg)}개" + (f" · 반영 대기 요청 {len(pending)}개" if pending else ""))
    for sid, e in reg.items():
        sw = e.get("sw") or {}
        print(f"  {sid[:8]} · {e.get('kind')} · {e.get('state')}" + (f" · 단계 {sw.get('phase')}" if sw else "")
              + (f" · 마지막 전환 {time.strftime('%m-%d %H:%M', time.localtime(e['last_switch']))}" if e.get("last_switch") else ""))
    try:
        with open(p("log.ndjson"), encoding="utf-8") as fh:
            lines = fh.read().splitlines()[-10:]
    except OSError:
        lines = []
    if lines:
        print("최근 기록:")
        for ln in lines:
            print("  " + ln)


def cmd_usage(args, cfg):
    o = Orca(cfg)
    a = o.accounts()
    if a is None:
        raise Fatal("Orca 계정 목록을 읽지 못했어.")
    cache = {}
    for x in a["accounts"]:
        u = usage(x["id"], a, cfg, cache)
        print(f"계정 {s8(x['id'])}{' (활성)' if x['id'] == a['active'] else ''}: "
              + (f"주간 {u['pct']}%" if u else "알 수 없음"))


def cmd_manual(args, cfg):
    reg = read_json(p("registry.json"), {"entries": {}})["entries"]
    m = [e for k, e in reg.items() if k.startswith(args.sid8)]
    if len(m) != 1:
        raise Fatal("해당 세션 기록이 없거나 여러 개야.")
    e = m[0]
    sw = e.get("sw") or e.get("last_sw") or {}
    tgt = sw.get("target")
    print(f"세션 {e['sid']} · 종류 {e['kind']} · 상태 {e.get('state')}")
    if e["kind"] == "chat":
        print("1) 같은 세션 ID 를 쥔 claude 프로세스가 없는지 확인한다.")
        if tgt:
            print(f"2) {shlex.quote(cfg['orca_bin'])} account select --agent claude --account {tgt}")
        print("3) Orca 화면에서 그 채팅에 아무 메시지나 입력한다 (Orca 가 활성 계정으로 다시 띄운다).")
        return
    # D11: terminals never use the global account select (it may restart, skip or kill other terminals)
    if e.get("state") == "failed:stop":
        print("예전 Claude 가 아직 그 탭에서 돌고 있어. 바뀐 것은 없어. 그대로 써도 돼.")
        return
    print("1) 그 터미널 탭을 본다. Claude 가 떠 있으면 아래 명령을 입력하지 않는다.")
    print("   확인 창이 있으면 'Copy to … and continue' → 'Continue' 를 고른다.")
    home = sw.get("target_home")
    if home:
        print("2) 탭에 셸 프롬프트만 있으면 아래 명령을 입력한다:")
        print("   " + " ".join(["env", shlex.quote("CLAUDE_CONFIG_DIR=" + home), "claude", "--resume",
                                shlex.quote(e["sid"])]))


# ---------------------------------------------------------------- install / uninstall (§6, A1, A4)
def inside(path, root):
    path, root = os.path.realpath(path), os.path.realpath(root)
    return path == root or path.startswith(root + os.sep)


# ---------------------------------------------------------------- plugin in every account (plan account-sync)
def current_cfgdir():
    return os.environ.get("CLAUDE_CONFIG_DIR") or os.path.expanduser("~/.claude")


def _source_id(src):
    if not isinstance(src, dict):
        return None
    kind = src.get("source")
    val = {"github": src.get("repo"), "git": src.get("url"), "directory": src.get("path")}.get(kind)
    if not isinstance(val, str) or not val:
        return None
    return (kind, os.path.realpath(val) if kind == "directory" else val)


def plugin_source(cfgdir):
    """-> (kind, value) recorded for MARKET in plugins/known_marketplaces.json (may be shared by several accounts
    through a symlinked plugins dir, fix-plan 1), or None. Compared whole; only value goes to the CLI."""
    d = read_json(os.path.join(cfgdir, "plugins", "known_marketplaces.json"), None)
    return _source_id(((d or {}).get(MARKET) or {}).get("source") if isinstance(d, dict) else None)


def _settings(home):
    d = read_json(os.path.join(home, "settings.json"), None)
    return d if isinstance(d, dict) else {}


def declared(home):
    """-> (kind, value) this account declares for MARKET in its own settings.json, or None."""
    m = _settings(home).get("extraKnownMarketplaces")
    return _source_id(((m or {}).get(MARKET) or {}).get("source") if isinstance(m, dict) else None)


def enabled(home):
    e = _settings(home).get("enabledPlugins")
    return isinstance(e, dict) and e.get(PLUGIN_ID) is True


def installed(home):
    d = read_json(os.path.join(home, "plugins", "installed_plugins.json"), None)
    rows = ((d or {}).get("plugins") or {}).get(PLUGIN_ID) if isinstance(d, dict) else None
    return isinstance(rows, list) and any(isinstance(r, dict) and r.get("scope") == "user" for r in rows)


def has_plugin(home):
    """Installed (record may be shared) and enabled in this account's own settings (fix-plan 1)."""
    return installed(home) and enabled(home)


def cli_env(home):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("CLAUDE", "ORCA_"))}
    env["CLAUDE_CONFIG_DIR"] = home
    return env


def plugin_cli(cfg, home, args):
    rc, _, _ = run([cfg["claude_bin"], "plugin"] + list(args), TIMEOUT["plugin"], env=cli_env(home))
    return rc == 0


def sync_one(cfg, home, src):
    """-> (line text, log code) for installing/updating the plugin in one account (plan G1)."""
    pre, replaced = plugin_source(home), False
    if pre is not None and pre != src:
        if not plugin_cli(cfg, home, ["marketplace", "remove", MARKET, "--scope", "user"]):
            return "실패(source-replace)", "fail-source-replace", False
        replaced = True
    if not plugin_cli(cfg, home, ["marketplace", "add", src[1], "--scope", "user"]):
        return "실패(marketplace)", "fail-marketplace", replaced
    if plugin_source(home) != src:
        return "실패(source)", "fail-source", replaced
    if src[0] != "directory" and not plugin_cli(cfg, home, ["marketplace", "update", MARKET]):
        return "실패(marketplace-update)", "fail-marketplace-update", replaced
    if has_plugin(home):
        ok = plugin_cli(cfg, home, ["update", PLUGIN_ID, "--scope", "user"])
        res = ("최신으로 맞춤", "updated", replaced) if ok else ("실패(update)", "fail-update", replaced)
    else:
        ok = plugin_cli(cfg, home, ["install", PLUGIN_ID, "--scope", "user"])
        res = ("설치함", "installed", replaced) if ok else ("실패(install)", "fail-install", replaced)
    if ok and not has_plugin(home):
        return "실패(not-enabled)", "fail-not-enabled", replaced
    return res


def remove_one(cfg, home):
    """-> (plugin code, marketplace code) for one account; works with a shared plugins dir (fix-plan 1)."""
    if enabled(home):
        verb = "uninstall" if installed(home) else "disable"
        pl = "지움" if plugin_cli(cfg, home, [verb, PLUGIN_ID, "--scope", "user"]) else "실패"
    else:
        pl = "없음"
    dec = declared(home)
    if dec is not None or plugin_source(home) is not None:
        ok = True
        if dec is not None and plugin_source(home) is None:
            ok = plugin_cli(cfg, home, ["marketplace", "add", dec[1], "--scope", "user"])
        ok = ok and plugin_cli(cfg, home, ["marketplace", "remove", MARKET, "--scope", "user"])
        mk = "지움" if ok else "실패"
    else:
        mk = "없음"
    if enabled(home):
        pl = "실패"
    if declared(home) is not None:
        mk = "실패"
    return pl, mk


def sync_accounts(cfg, remove=False):
    """Plan account-sync REQ-S1..S4: install/update (or remove) the plugin in every Orca Claude account.
    Returns output lines; never raises for one account. No e-mail or source value is printed or logged."""
    what = "지우기" if remove else "설치"
    if TEST["on"] and os.environ.get("QS_SYNC_TEST") != "1":
        return [f"test mode: 다른 계정 플러그인 {what} 건너뜀"]
    accts = Orca(cfg).accounts()
    if accts is None:
        return [f"다른 계정 플러그인 {what}: Orca 계정 목록을 읽지 못해 건너뜀"]
    if not cfg.get("claude_bin") or not check_claude_bin(cfg["claude_bin"], cfg.get("claude_team"), cfg.get("claude_ident")):
        return [f"다른 계정 플러그인 {what}: 서명이 확인된 claude 실행 파일이 없어 건너뜀"]
    src = None if remove else plugin_source(current_cfgdir())
    if not remove and src is None:
        return ["다른 계정 플러그인 설치: 지금 계정에 이 플러그인의 설치 출처 기록이 없어 건너뜀"]
    lines = []
    for a in accts["accounts"]:
        home, acc = a["home"], s8(a["id"])
        try:
            if remove:
                pl, mk = remove_one(cfg, home)
                lines.append(f"계정 {acc}: 플러그인 {pl} · 출처 {mk}")
                log("account-plugin", acc=acc, result="remove", plugin=pl, market=mk)
                continue
            text, code, replaced = sync_one(cfg, home, src)
        except Exception as ex:  # one account never stops the others
            text, code, replaced = "실패(error)", "fail-error", False
            log("account-plugin-error", acc=acc, error=type(ex).__name__)
        lines.append(f"계정 {acc}: " + ("출처 바꿈 · " if replaced else "") + text)
        log("account-plugin", acc=acc, result=code, source_replaced=replaced)
    if not remove:
        write_json(p("accounts.json"), {"seen": sorted(a["id"] for a in accts["accounts"])})
    return lines


def cmd_install(args, cfg):
    if sys.platform != "darwin":
        raise Fatal("macOS 에서만 지원해.")
    cwd = os.getcwd()
    rc, top, _ = run(["/usr/bin/git", "rev-parse", "--show-toplevel"], 10)
    roots = [cwd] + ([top.strip()] if rc == 0 and top.strip() else [])
    if any(inside(STATE["home"], r) for r in roots) and not TEST["on"]:
        raise Fatal("상태 폴더가 지금 작업 폴더 안에 있어서 설치하지 않아.")
    with Flock("lock", blocking=True, timeout=300) as ok:
        if not ok:
            raise Fatal("감시기가 전환 중이라 잠금을 얻지 못했어. 잠시 뒤 다시 해.")
        src = os.path.realpath(__file__)
        write_bytes_atomic(p("bin", "qs.py"), open(src, "rb").read())
        conf = read_json(p("config.json"), None)
        if conf is not None:
            missing = {k: DEFAULTS[k] for k in USER_KEYS if k not in conf}
            if missing:
                conf.update(missing)
                write_json(p("config.json"), conf)
        if conf is None:
            conf = {k: DEFAULTS[k] for k in USER_KEYS}
            occ = os.environ.get("ORCA_CLI_COMMAND", "")
            conf["orca_bin"] = occ if occ.startswith("/") and ".app/" in occ and os.path.exists(occ) else DEFAULT_ORCA
            claude = ""
            sid = os.environ.get("CLAUDE_CODE_SESSION_ID", "")
            me = own_claude(sid) if UUID_RE.match(sid) else None
            if me:
                pa = procargs(me[0])
                if pa and pa[1] and pa[1][0].startswith("/"):
                    claude = pa[1][0]
            claude = claude or shutil.which("claude") or ""
            for b in (conf["orca_bin"], claude):
                for hop in (resolve_chain(b) or [b]) if b else []:
                    if any(inside(hop, r) for r in roots):
                        raise Fatal(f"실행 파일(또는 그 링크 대상)이 작업 폴더 안에 있어서 설치하지 않아: {hop}")
            oi = check_orca_bin(conf["orca_bin"])
            if not oi:
                raise Fatal(f"Orca CLI 의 서명을 확인하지 못했어(.app 안 · codesign 통과 필요): {conf['orca_bin']}")
            conf["orca_team"] = oi["team"]
            ci = check_claude_bin(claude) if claude else None
            if ci:
                conf.update(claude_bin=claude, claude_team=ci["team"], claude_ident=ci.get("ident"))
            else:
                conf["claude_bin"] = ""
                print("주의: 서명이 확인된 claude 실행 파일을 찾지 못했어. 활성 계정이 아닌 계정의 사용량을 알 수 없어서"
                      " 자동 전환이 일어나지 않아. 공식 설치본(~/.local/bin/claude)에서 다시 설치해.")
            write_json(p("config.json"), conf)
    for line in sync_accounts(read_json(p("config.json"), conf)):
        print(line)
    if TEST["on"]:
        print("test mode: plist not written")
        return
    plist = f"""<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
 <key>Label</key><string>{LABEL}</string>
 <key>ProgramArguments</key><array><string>/usr/bin/python3</string><string>-I</string><string>{p('bin', 'qs.py')}</string><string>tick</string></array>
 <key>StartInterval</key><integer>60</integer>
 <key>RunAtLoad</key><true/>
 <key>ProcessType</key><string>Background</string>
 <key>EnvironmentVariables</key><dict><key>PATH</key><string>/usr/bin:/bin:/usr/sbin:/sbin</string></dict>
 <key>StandardErrorPath</key><string>{p('launchd.err')}</string>
</dict></plist>
"""
    os.makedirs(os.path.dirname(PLIST), exist_ok=True)
    tmp = PLIST + f".tmp-{os.getpid()}"
    fd = os.open(tmp, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW, 0o644)
    try:
        os.write(fd, plist.encode())
        os.fsync(fd)
    finally:
        os.close(fd)
    os.chmod(tmp, 0o644)
    os.replace(tmp, PLIST)
    st = os.stat(p("bin", "qs.py"))
    if st.st_uid != os.getuid() or st.st_mode & 0o022:
        raise Fatal("설치한 qs.py 의 소유자·권한이 맞지 않아.")
    run(["/bin/launchctl", "bootout", f"gui/{os.getuid()}/{LABEL}"], 15)
    rc, _, err = run(["/bin/launchctl", "bootstrap", f"gui/{os.getuid()}", PLIST], 15)
    if rc != 0:
        raise Fatal(f"launchctl bootstrap 실패: {err.strip()[:200]}")
    print(f"설치 완료 · 감시기 {LABEL} · 1분마다 확인 · 기준 {read_json(p('config.json'), {}).get('threshold', 90)}%")
    print(f"설정 파일: {p('config.json')} (threshold · order · auto_consent_copy · remind_interrupted 를 바꿀 수 있어)")


def cmd_uninstall(args, cfg):
    for line in sync_accounts(cfg, remove=True):
        print(line)
    run(["/bin/launchctl", "bootout", f"gui/{os.getuid()}/{LABEL}"], 15)
    try:
        os.unlink(PLIST)
    except FileNotFoundError:
        pass
    if args.purge:
        shutil.rmtree(STATE["home"], ignore_errors=True)
        print("감시기와 상태 폴더를 지웠어.")
    else:
        print(f"감시기를 지웠어. 기록은 남겨 뒀어: {STATE['home']} (지우려면 --purge)")


def cmd_tick(args, cfg):
    with Flock("lock", blocking=False) as ok:
        if not ok:
            return
        try:
            Tick(cfg, dry=args.dry_run, threshold=args.threshold).run()
        except Fatal:
            raise
        except Exception as ex:  # never crash-loop
            log("tick-error", error=type(ex).__name__, detail=str(ex)[:200])


def main(argv=None):
    ap = argparse.ArgumentParser(prog="qs.py")
    ap.add_argument("--test-home")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("register")
    r.add_argument("--auto", action="store_true")
    u = sub.add_parser("unregister")
    u.add_argument("sid", nargs="?")
    sub.add_parser("status")
    sub.add_parser("usage")
    m = sub.add_parser("manual")
    m.add_argument("sid8")
    sub.add_parser("install")
    un = sub.add_parser("uninstall")
    un.add_argument("--purge", action="store_true")
    t = sub.add_parser("tick")
    t.add_argument("--dry-run", action="store_true")
    t.add_argument("--threshold", type=int)
    args = ap.parse_args(argv)
    if args.test_home:
        TEST["on"] = True
        STATE["home"] = os.path.abspath(args.test_home)
    if args.cmd == "register" and args.auto:
        return auto_main()
    try:
        ensure_state()
        cfg = load_config()
        {"register": cmd_register, "unregister": cmd_unregister, "status": cmd_status, "usage": cmd_usage,
         "manual": cmd_manual, "install": cmd_install, "uninstall": cmd_uninstall, "tick": cmd_tick}[args.cmd](args, cfg)
    except Fatal as ex:
        sys.stderr.write(f"claude-quota-switch: {ex}\n")
        return 2
    return 0


def auto_main():
    """Plan auto-watch G1: return to the hook at once; a detached child does the silent work."""
    if not TEST["on"] and not os.path.exists(PLIST):
        return 0
    inline = TEST["on"] and os.environ.get("QS_AUTO_INLINE") == "1"
    if not inline:
        try:
            if os.fork():
                return 0
        except OSError:
            return 0
    try:
        if not inline:
            os.setsid()
            fd = os.open(os.devnull, os.O_RDWR)
            for n in (0, 1, 2):
                os.dup2(fd, n)
        ensure_state()
        auto_register()
    except BaseException:
        pass
    finally:
        if not inline:
            os._exit(0)
    return 0


if __name__ == "__main__":
    sys.exit(main())
