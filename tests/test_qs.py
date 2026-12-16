"""Unit and scenario tests for qs.py (no network, no real Orca, no real claude).

Run: /usr/bin/python3 -I -m unittest discover -s tests -v   (from the repository root)
"""
import io
import json
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time as _time
import types
import uuid
from contextlib import redirect_stderr, redirect_stdout
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
QS = os.path.join(ROOT, "plugins", "quota-switch", "bin", "qs.py")
sys.path.insert(0, os.path.dirname(QS))
import qs  # noqa: E402

SID = "1aa83ca4-1119-4a16-8e8e-6fae95b47b17"
NEW_SID = "2bb83ca4-1119-4a16-8e8e-6fae95b47b17"
OTHER_SID = "3cc83ca4-1119-4a16-8e8e-6fae95b47b17"
OTHER_NEW = "4dd83ca4-1119-4a16-8e8e-6fae95b47b17"
SRC, TGT, THIRD = "a1111111-aaaa-4e4a-91c2-085d5ca3a436", "b2222222-bbbb-4e4a-91c2-085d5ca3a436", "c3333333-cccc-4e4a-91c2-085d5ca3a436"
OLD_PID, NEW_PID, SHELL_PID, OTH_PID = 999001, 999002, 999003, 999501
EMAILS = {SRC: "sentinel-src@example.invalid", TGT: "sentinel-tgt@example.invalid",
          THIRD: "sentinel-third@example.invalid"}
REQ_SENTINEL = "SENTINEL-REQUEST 배포 마무리해줘"


class FakeTime:
    def __init__(self):
        self.now = 1_800_000_000.0

    def time(self):
        return self.now

    def sleep(self, s):
        self.now += s

    def __getattr__(self, name):
        return getattr(_time, name)


class World:
    """Fake processes, accounts, usage, transcripts and Orca terminal state shared by the fakes.
    Terminal behavior follows plan D6 F1–F5: an account select relaunches every terminal claude in its tab under the
    selected account; under a foreign account it waits on dialog 1 then dialog 2; Continue gives a new sessionId."""

    def __init__(self, tmp, kind="chat"):
        self.tmp, self.kind = tmp, kind
        self.homes = {a: os.path.join(tmp, "homes", a[:8]) for a in (SRC, TGT, THIRD)}
        for h in self.homes.values():
            os.makedirs(os.path.join(h, "sessions"), exist_ok=True)
        self.active = SRC
        self.pct = {SRC: 95, TGT: 30, THIRD: 50}
        R = 1_800_100_000
        self.resets = {SRC: R, TGT: R + 3 * 86400, THIRD: R + 5 * 86400}   # weekly schedules per account
        self.probe_fail = set()    # accounts whose probe returns None
        self.probe_calls = []      # accounts probed (billing check)
        self.probe_cost = 0        # fake seconds one probe takes
        self.drop_former = False   # measured 12-15: with a SessionStart hook the copied session has no formerNames
        self.clock = None
        self.procs = {}            # pid -> dict(start, account, status, status_at, parent_ok, sid, former, ep, tab)
        self.owner = {SID: SRC, OTHER_SID: SRC}   # account a session id belongs to
        self.dialogs = {}          # pid -> {"kind": "d1"|"d2", "cur": idx}
        self.tokens = set()        # op tokens present in the transcript
        self.calls = []            # (name, args)
        self.notes = []            # notify texts
        self.requests = {}
        self.select_works = True
        self.relaunch_on_select = True
        self.arrows_work = True
        self.enter_works = True
        self.dialog_email = None   # override the email shown in dialogs
        self.override_lines = None # a different dialog after relaunch
        self.half_frames = 0       # D9: first N screen reads of a dialog show it half painted
        self.proof_tab = None      # override the tab the proof returns
        self.screen_lines = ["╭────╮", "│ >  │", "╰────╯"]
        self.kill_takes = True
        self.send_result = "ok"
        self.next_pid = 999100
        self.launch_works = True     # D11: typing the launcher path starts claude under its CLAUDE_CONFIG_DIR
        self.shell_fg = True         # D11: the bound shell is the only foreground process after the stop
        self.handles = set()         # handles proven once stay valid (same pty) until the tab is gone
        self.history_above = False   # D10: old conversation "❯" lines above the dialog (same pty)
        self.shell_runs = True       # the shell executes what is typed into it
        self.spawn(OLD_PID, SRC, "idle", ep="cli" if kind == "terminal" else "orca")

    def spawn(self, pid, acc, status="idle", parent_ok=True, sid=SID, former=None, ep=None, tab="tab-1"):
        ep = ep or ("cli" if self.kind == "terminal" else "orca")
        f = os.path.join(self.homes[acc], "sessions", f"{pid}.json")
        at = qs.time.time() - 100
        with open(f, "w") as fh:
            json.dump({"pid": pid, "sessionId": sid, "status": status, "statusUpdatedAt": int(at * 1000)}, fh)
        self.procs[pid] = {"start": [pid, 7], "account": acc, "status": status, "status_at": at, "file": f,
                           "parent_ok": parent_ok, "sid": sid, "former": list(former or []), "ep": ep, "tab": tab}

    def set_status(self, pid, status):
        pr = self.procs[pid]
        pr["status"] = status
        with open(pr["file"], "w") as fh:
            json.dump({"pid": pid, "sessionId": pr["sid"], "status": status}, fh)

    def die(self, pid):
        pr = self.procs.pop(pid, None)
        if pr:
            os.unlink(pr["file"])
        self.dialogs.pop(pid, None)

    def relaunch(self, acc):
        for pid, pr in list(self.procs.items()):
            if pr["ep"] != "cli":
                continue
            self.die(pid)
            self.next_pid += 1
            foreign = self.owner.get(pr["sid"], SRC) != acc
            self.spawn(self.next_pid, acc, "waiting" if foreign else "idle", sid=pr["sid"], former=pr["former"],
                       ep="cli", tab=pr["tab"])
            if foreign:
                self.dialogs[self.next_pid] = {"kind": "d1", "cur": 0}

    def answer_by_hand(self, pid, new_sid):
        """The person picks Copy and Continue themselves."""
        pr = self.procs[pid]
        self.dialogs.pop(pid, None)
        if not self.drop_former:
            pr["former"] = pr["former"] + [pr["sid"]]
        pr["sid"] = new_sid
        self.owner[new_sid] = pr["account"]
        self.set_status(pid, "idle")

    # fakes for qs module functions
    def live_sessions(self, accts):
        return [{"pid": pid, "start": pr["start"], "home": self.homes[pr["account"]], "account": pr["account"],
                 "status": pr["status"], "status_at": pr["status_at"], "file": pr["file"], "sid": pr["sid"],
                 "former": list(pr["former"]), "entrypoint": pr["ep"]}
                for pid, pr in self.procs.items()]

    def parent_ok(self, pid, entry):
        pr = self.procs.get(pid)
        return bool(pr) and pr["parent_ok"]

    def prove_tab(self, orca, pid):
        pr = self.procs.get(pid)
        if not pr:
            return None
        self.calls.append(("prove", pid))
        self.handles.add(f"term_{pid}-aaaa-bbbb")
        return {"handle": f"term_{pid}-aaaa-bbbb", "tabId": self.proof_tab or pr["tab"], "ptyId": f"pty-{pid}",
                "incarnationId": f"inc-{pid}"}

    def same_identity(self, pid, start):
        if pid == SHELL_PID:
            return True
        pr = self.procs.get(pid)
        return bool(pr) and pr["start"] == list(start)

    def kill(self, pid, sig):
        self.calls.append(("kill", pid, sig))
        if self.kill_takes and pid in self.procs:
            self.die(pid)

    def usage(self, acc, accts, cfg, cache):
        v = self.pct.get(acc)
        return None if v is None else {"pct": v, "resets": 123}

    def probe(self, home, cfg):
        acc = next(a for a, h in self.homes.items() if h == home)
        self.probe_calls.append(acc)
        if self.clock is not None:
            self.clock.now += self.probe_cost
        if acc in self.probe_fail:
            return None
        return {"pct": self.pct[acc], "resets": self.resets[acc]}

    def transcript_token(self, sid, token, accts):
        return "present" if token in self.tokens else "absent"

    def last_user_request(self, sid, accts, limit=200):
        return self.requests.get(sid)

    def notify(self, text, title="claude-quota-switch"):
        self.notes.append(text)
        qs.log("notify", text=text)

    def procargs(self, pid):
        pr = self.procs.get(pid) or {}
        home = self.homes.get(pr.get("account"), "")
        return ("/Users/u/.local/bin/claude", ["/Users/u/.local/bin/claude", "--model", "opus", "--", "첫 프롬프트"],
                {"ORCA_TAB_ID": "tab-1", "ORCA_AGENT_HOOK_TOKEN": "SENTINEL-HOOK-TOKEN", "CLAUDE_CONFIG_DIR": home,
                 "ORCA_CLAUDE_CONFIG_DIR": home, "DB_PASSWORD": "SENTINEL-NOT-COPIED", "PATH": "/usr/bin"})

    def run_launcher(self, path):
        """The shell runs the typed launcher: it removes itself and execs claude --resume under its home."""
        try:
            with open(path) as fh:
                body = fh.read()
        except OSError:
            return
        os.unlink(path)
        self.calls.append(("launched", body))
        if not self.launch_works:
            return
        home = re.search(r"^export CLAUDE_CONFIG_DIR=(\S+)$", body, re.M).group(1).strip("'")
        acc = next(a for a, h in self.homes.items() if h == home)
        sid = re.search(r"--resume (\S+)", body).group(1)
        self.next_pid += 1
        foreign = self.owner.get(sid, SRC) != acc
        self.spawn(self.next_pid, acc, "waiting" if foreign else "idle", sid=sid, ep="cli", tab="tab-1")
        if foreign:
            self.dialogs[self.next_pid] = {"kind": "d1", "cur": 0}

    def render(self, pid):
        if self.override_lines is not None:
            return list(self.override_lines)
        if self.half_frames > 0:
            self.half_frames -= 1
            return ["This session belongs to another account", "  enter to confirm · esc to exit"]
        d = self.dialogs[pid]
        above = ["❯ 첫 프롬프트", "⏺ OK", "❯ 두 번째 질문"] if self.history_above else []
        email = self.dialog_email or EMAILS[self.procs[pid]["account"]]
        if d["kind"] == "d1":
            head = ["▔▔▔▔", f"  {qs.D1_MARK}", "  Started as    another account", f"  Logged in as  {email}"]
            opts = ["Exit Claude Code", "Change login", f"Copy to {email} and continue"]
            tail = ["  enter to confirm · esc to exit"]
        else:
            head = ["▔▔▔▔", f"  Copy this session to {email}?", "  Continuing this conversation shares its history."]
            opts = ["Continue", "Go Back"]
            tail = ["  enter to confirm · esc to cancel"]
        return above + head + [("  ❯ " if i == d["cur"] else "    ") + o for i, o in enumerate(opts)] + tail

    @staticmethod
    def pid_of(handle):
        return int(handle.split("_")[1].split("-")[0])

    def make_orca(world):
        class FakeOrca:
            def __init__(self, cfg):
                pass

            def accounts(self):
                return {"accounts": [{"id": a, "home": h, "email": EMAILS[a]} for a, h in world.homes.items()],
                        "active": world.active, "rate": {}}

            def select(self, acc):
                world.calls.append(("select", acc))
                if world.select_works:
                    changed = world.active != acc
                    world.active = acc
                    if changed and world.relaunch_on_select:
                        world.relaunch(acc)
                return world.select_works

            def agent_send(self, osid, text):
                world.calls.append(("agent_send", osid, text))
                if world.send_result == "ok":
                    tok = re.search(r"\[qs-op:([^\]]+)\]", text).group(1)
                    world.spawn(NEW_PID, world.active)
                    world.tokens.add(tok)
                return world.send_result

            def terminal(self, handle):
                pid = world.pid_of(handle)
                pr = world.procs.get(pid)
                if not pr:
                    if handle in world.handles:
                        return {"handle": handle, "ptyId": f"pty-{pid}", "incarnationId": f"inc-{pid}",
                                "orphaned": False, "tabId": "tab-1"}
                    return {}
                return {"handle": handle, "ptyId": f"pty-{pid}", "incarnationId": f"inc-{pid}", "writable": True,
                        "orphaned": False, "tabId": world.proof_tab or pr["tab"]}

            def rows(self):
                return [self.terminal(f"term_{pid}-aaaa-bbbb") for pid in world.procs]

            def raw_send(self, handle, data):
                pid = world.pid_of(handle)
                world.calls.append(("raw", pid, data))
                d = world.dialogs.get(pid)
                if not d:
                    return True
                n = 3 if d["kind"] == "d1" else 2
                if data == "\x1b[B" and world.arrows_work:
                    d["cur"] = min(n - 1, d["cur"] + 1)
                elif data == "\x1b[A" and world.arrows_work:
                    d["cur"] = max(0, d["cur"] - 1)
                elif data == "\r" and world.enter_works:
                    if d["kind"] == "d1" and d["cur"] == 2:
                        world.dialogs[pid] = {"kind": "d2", "cur": 1}
                    elif d["kind"] == "d1" and d["cur"] == 0:
                        world.die(pid)
                    elif d["kind"] == "d2" and d["cur"] == 0:
                        old = world.procs[pid]["sid"]
                        world.answer_by_hand(pid, NEW_SID if old == SID else OTHER_NEW)
                    elif d["kind"] == "d2":
                        world.dialogs[pid] = {"kind": "d1", "cur": 0}
                return True

            def terminal_send(self, handle, text):
                world.calls.append(("terminal_send", text))
                if text.strip().strip("'").endswith(".sh") and world.shell_runs:
                    world.run_launcher(text.strip().strip("'"))
                m = re.search(r"\[qs-op:([^\]]+)\]", text)
                if m:
                    world.tokens.add(m.group(1))
                return True

            def screen(self, handle):
                pid = world.pid_of(handle)
                if pid in world.dialogs:
                    return world.render(pid)
                return list(world.screen_lines)

            def wait_idle(self, handle, ms=60000):
                return True
        return FakeOrca


class Base(unittest.TestCase):
    kind = "chat"

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="qs-test-")
        self.clock = FakeTime()
        self.patches = [mock.patch.object(qs, "time", self.clock)]
        for p in self.patches:
            p.start()
        qs.TEST["on"] = True
        qs.STATE["home"] = os.path.join(self.tmp, "state")
        qs.ensure_state()
        self.w = World(self.tmp, self.kind)
        self.w.clock = self.clock
        real_kill = os.kill

        def kill(pid, sig):
            if pid >= 999000:
                return self.w.kill(pid, sig)
            return real_kill(pid, sig)
        for name, val in (("live_sessions", self.w.live_sessions), ("parent_ok", self.w.parent_ok),
                          ("prove_tab", self.w.prove_tab), ("same_identity", self.w.same_identity),
                          ("usage", self.w.usage), ("probe", self.w.probe),
                          ("transcript_token", self.w.transcript_token),
                          ("last_user_request", self.w.last_user_request), ("notify", self.w.notify),
                          ("procargs", self.w.procargs), ("ppid_of", lambda pid: SHELL_PID),
                          ("tty_foreground", lambda tty: [SHELL_PID] if self.w.shell_fg else [SHELL_PID, 4242]),
                          ("ps_field", lambda pid, f: "ttys777" if f == "tty" else ""),
                          ("check_claude_bin", lambda path, team=None, ident=None: {"team": "T"}),
                          ("Orca", self.w.make_orca())):
            p = mock.patch.object(qs, name, val)
            p.start()
            self.patches.append(p)
        p = mock.patch.object(qs.os, "kill", kill)
        p.start()
        self.patches.append(p)

    def tearDown(self):
        for p in reversed(self.patches):
            p.stop()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def register(self, kind=None, **cfg):
        kind = kind or self.kind
        e = {"sid": SID, "kind": kind, "state": "watching", "watch_seq": 1, "last_seq": 1, "cancelled": False}
        if kind == "chat":
            e["orca_session_id"] = "orca-chat-0001"
        else:
            e["terminal"] = {"handle": "term_0000-1111-2222", "ptyId": "pty-1", "incarnationId": "inc-1", "tabId": "tab-1",
                             "shell_pid": SHELL_PID, "shell_start": [1, 1], "shell_name": "zsh"}
        qs.write_json(qs.p("registry.json"), {"entries": {SID: e}})
        qs.write_json(qs.p("seq.json"), {"n": 1})
        if cfg:
            qs.write_json(qs.p("config.json"), cfg)

    def tick(self, **kw):
        cfg = qs.load_config()
        qs.Tick(cfg, **kw).run()
        return qs.read_json(qs.p("registry.json"), {"entries": {}})["entries"]

    def reg(self):
        return qs.read_json(qs.p("registry.json"), {"entries": {}})

    def names(self):
        return [c[0] for c in self.w.calls]

    def raws(self, data=None):
        return [c for c in self.w.calls if c[0] == "raw" and (data is None or c[2] == data)]

    def typed(self):
        """Messages typed into a TUI (the D11 launcher path typed into the shell is excluded)."""
        return [c[1] for c in self.w.calls if c[0] == "terminal_send" and not c[1].strip().strip("'").endswith(".sh")]

    def log_events(self):
        try:
            with open(qs.p("log.ndjson")) as fh:
                return [json.loads(x)["event"] for x in fh]
        except FileNotFoundError:
            return []

    def log_text(self):
        try:
            with open(qs.p("log.ndjson"), encoding="utf-8") as fh:
                return fh.read()
        except FileNotFoundError:
            return ""


# ------------------------------------------------------------------ pure helpers
class TestResumeCmd(unittest.TestCase):
    def test_whitelist_and_quoting(self):
        cmd, st = qs.build_resume_cmd(["/u/.local/bin/claude", "--model", "opus", "--resume", "old", "-c",
                                       "--add-dir=/a b", "--session-id", "x", "--weird", "free text"],
                                      SID, "/h/Application Support/p")
        self.assertEqual(cmd, f"env 'CLAUDE_CONFIG_DIR=/h/Application Support/p' /u/.local/bin/claude --resume {SID} "
                              "--model opus --add-dir '/a b'")
        self.assertEqual(st["dropped_positionals"], 1)
        self.assertEqual(st["dropped_unknown_flags"], 1)

    def test_unsafe_and_bad_sid(self):
        self.assertEqual(qs.build_resume_cmd(["claude", "--model", "op\x1bus"], SID, "/h")[1], "unsafe-argv")
        self.assertEqual(qs.build_resume_cmd(["claude"], "not-a-uuid", "/h")[1], "bad-sid")


class TestScreen(unittest.TestCase):
    def test_states(self):
        self.assertEqual(qs.screen_state(["╭──╮", "│ >   │", "╰──╯"]), "empty")
        self.assertEqual(qs.screen_state(["│ > half typed │"]), "draft")
        self.assertEqual(qs.screen_state(["Do you trust the files in this folder?", "│ > │"]), "consent")
        self.assertEqual(qs.screen_state(None), "unknown")
        self.assertEqual(qs.screen_state(["just output"]), "unknown")


class TestTranscript(unittest.TestCase):
    def test_present_partial_absent(self):
        tmp = tempfile.mkdtemp()
        try:
            proj = os.path.join(tmp, "projects", "-x")
            os.makedirs(proj)
            f = os.path.join(proj, f"{SID}.jsonl")
            with open(f, "w") as fh:
                fh.write('{"m":"[qs-op:qs-aaa]"}\n{"m":"[qs-op:qs-bbb]"}')  # second line partial
            accts = {"accounts": [{"id": SRC, "home": tmp}]}
            self.assertEqual(qs.transcript_token(SID, "qs-aaa", accts), "present")
            self.assertEqual(qs.transcript_token(SID, "qs-bbb", accts), "absent")
            self.assertEqual(qs.transcript_token(SID, "qs-ccc", accts), "absent")
        finally:
            shutil.rmtree(tmp)


class TestIdentity(unittest.TestCase):
    def test_kinfo_self_and_mismatch(self):
        k = qs.kinfo(os.getpid())
        self.assertIsNotNone(k)
        self.assertFalse(qs.same_identity(os.getpid(), k))  # own pid is never a holder
        self.assertFalse(qs.same_identity(os.getppid(), [1, 2]))
        self.assertFalse(qs.same_identity(1, [0, 0]))

    def test_spoof_sleep_symlink_is_not_ours(self):
        """A /bin/sleep exec'd through a symlink named claude holding the sid is found but parent_ok is False."""
        tmp = tempfile.mkdtemp()
        try:
            link = os.path.join(tmp, "claude")
            os.symlink("/bin/sleep", link)
            pr = subprocess.Popen([link, "30"])
            try:
                _time.sleep(0.3)
                k = qs.kinfo(pr.pid)
                home = os.path.join(tmp, "home")
                os.makedirs(os.path.join(home, "sessions"))
                with open(os.path.join(home, "sessions", f"{pr.pid}.json"), "w") as fh:
                    json.dump({"pid": pr.pid, "sessionId": SID, "status": "idle",
                               "procStart": _time.strftime("%a %b %d %H:%M:%S %Y", _time.gmtime(k[0]))}, fh)
                hs = qs.holders(SID, {"accounts": [{"id": SRC, "home": home}]},
                                {"kind": "chat", "sid": SID})
                self.assertEqual(len(hs), 1)
                self.assertFalse(hs[0]["parent_ok"])
                hs = qs.holders(SID, {"accounts": [{"id": SRC, "home": home}]},
                                {"kind": "terminal", "terminal": {"shell_pid": os.getpid(), "shell_start": [1, 1]}})
                self.assertFalse(hs[0]["parent_ok"])  # right parent pid, wrong start time
            finally:
                pr.kill()
                pr.wait()
        finally:
            shutil.rmtree(tmp)


class TestStateFiles(unittest.TestCase):
    def test_permissions_and_inbox_order(self):
        tmp = tempfile.mkdtemp()
        try:
            qs.STATE["home"] = os.path.join(tmp, "state")
            qs.ensure_state()
            self.assertEqual(stat.S_IMODE(os.stat(qs.STATE["home"]).st_mode), 0o700)
            qs.publish(SID, "watch", {"kind": "chat"})
            qs.publish(SID, "unwatch", {})
            files = qs.inbox_files()
            self.assertEqual([f[2] for f in files], ["watch", "unwatch"])
            self.assertLess(files[0][0], files[1][0])
            for f in files:
                self.assertEqual(stat.S_IMODE(os.stat(f[3]).st_mode), 0o600)
            os.symlink("/etc", os.path.join(tmp, "evil"))
            qs.STATE["home"] = os.path.join(tmp, "evil")
            with self.assertRaises(qs.Fatal):
                qs.ensure_state()
        finally:
            shutil.rmtree(tmp)


class TestUsageFailClosed(unittest.TestCase):
    def test_active_reading_and_probe_failure(self):
        now = _time.time()
        accts = {"accounts": [{"id": SRC, "home": "/nonexistent-a"}, {"id": TGT, "home": "/nonexistent-b"}],
                 "active": SRC,
                 "rate": {"status": "ok", "updatedAt": now * 1000, "weekly": {"usedPercent": 91, "resetsAt": 1},
                          "usageMetadata": {"readingAccount": {"accountId": SRC}}}}
        cfg = dict(qs.DEFAULTS)
        self.assertEqual(qs.usage(SRC, accts, cfg, {})["pct"], 91)
        self.assertIsNone(qs.usage(TGT, accts, cfg, {}))  # home missing -> unknown, never 0
        accts["rate"]["updatedAt"] = (now - 3600) * 1000      # stale reading -> not used
        self.assertIsNone(qs.usage(SRC, accts, cfg, {}))


# ------------------------------------------------------------------ chat scenarios
class TestChat(Base):
    def test_happy_path(self):
        self.register()
        ents = self.tick()
        e = ents[SID]
        self.assertEqual(e["state"], "watching")
        self.assertEqual(e["holder"]["pid"], NEW_PID)
        self.assertEqual(self.w.active, TGT)
        self.assertIn(("kill", OLD_PID, signal.SIGTERM), self.w.calls)
        sends = [c for c in self.w.calls if c[0] == "agent_send"]
        self.assertEqual(len(sends), 1)
        self.assertIn("자동 메시지", sends[0][2])
        self.assertIn("switch-ok", self.log_events())
        self.assertEqual(self.names().count("select"), 1)   # the resume guard does not reselect the active account

    def test_orca_select_stops_idle_chat_itself(self):
        """Measured 12-14: `orca account select` ends idle chat processes; the switch continues to resume."""
        self.register()
        Fake = qs.Orca
        orig = Fake.select

        def select(this, acc):
            ok = orig(this, acc)
            self.w.die(OLD_PID)
            return ok
        Fake.select = select
        try:
            ents = self.tick()
        finally:
            Fake.select = orig
        self.assertEqual(ents[SID]["state"], "watching")
        self.assertEqual(ents[SID]["holder"]["pid"], NEW_PID)
        self.assertNotIn("kill", self.names())
        self.assertEqual(self.names().count("agent_send"), 1)
        self.assertIn("stopped-by-orca-select", self.log_events())

    def test_below_threshold_and_busy_do_nothing(self):
        self.register()
        self.w.pct[SRC] = 89
        self.tick()
        self.assertEqual(self.w.calls, [])
        self.w.pct[SRC] = 95
        self.w.procs[OLD_PID]["status"] = "busy"
        ents = self.tick()
        self.assertEqual(self.w.calls, [])
        self.assertEqual(ents[SID]["last_note"], "waiting-idle")

    def test_unknown_usage_fail_closed(self):
        self.register()
        self.w.pct[SRC] = None
        self.tick()
        self.assertEqual(self.w.calls, [])
        self.assertIn("usage-unknown", self.log_events())

    def test_no_target_notifies_once(self):
        self.register()
        self.w.pct.update({TGT: 92, THIRD: None})
        self.tick()
        self.tick()
        self.assertEqual(self.w.calls, [])
        self.assertEqual(self.log_events().count("no-target"), 1)

    def test_order_config_respected(self):
        self.register()
        qs.write_json(qs.p("config.json"), {"order": [THIRD, TGT]})
        self.tick()
        self.assertEqual(self.w.active, THIRD)

    def test_order_is_cyclic_from_source(self):
        self.register()
        qs.write_json(qs.p("config.json"), {"order": [TGT, SRC, THIRD]})
        self.tick()
        self.assertEqual(self.w.active, THIRD)

    def test_order_accepts_8char_prefix(self):
        self.register()
        qs.write_json(qs.p("config.json"), {"order": [TGT[:8], SRC[:8], THIRD[:8]]})
        self.tick()
        self.assertEqual(self.w.active, THIRD)

    def test_order_ignores_ambiguous_or_unknown(self):
        self.register()
        qs.write_json(qs.p("config.json"), {"order": ["", "zzzzzzzz", 7, SRC[:8], THIRD[:8]]})
        self.tick()
        self.assertEqual(self.w.active, THIRD)

    def test_dry_run(self):
        self.register()
        self.tick(dry=True)
        self.assertEqual(self.w.calls, [])
        self.assertIn("dry-run-switch", self.log_events())

    def test_foreign_holder_not_switched(self):
        self.register()
        self.w.procs[OLD_PID]["parent_ok"] = False
        self.tick()
        self.assertEqual(self.w.calls, [])

    def test_two_writers_fail(self):
        self.register()
        self.w.spawn(NEW_PID, TGT)
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:two-writers")
        self.assertEqual(self.w.calls, [])

    def test_unwatch_before_switch(self):
        self.register()
        qs.publish(SID, "unwatch", {})
        ents = self.tick()
        self.assertNotIn(SID, ents)
        self.assertEqual(self.w.calls, [])

    def test_account_confirm_fails(self):
        self.register()
        self.w.select_works = False
        ents = self.tick()
        # first select fails -> back to watching, nothing killed
        self.assertEqual(ents[SID]["state"], "watching")
        self.assertNotIn("kill", self.names())

    def test_reconcile_planned_from_crashed_tick_does_not_stop(self):
        self.register()
        reg = qs.read_json(qs.p("registry.json"), {})
        reg["entries"][SID].update(state="switching", sw={
            "source": SRC, "target": TGT, "target_home": self.w.homes[TGT], "pct": 95,
            "old": {"pid": OLD_PID, "start": [OLD_PID, 7]}, "phase": "selected", "phase_at": self.clock.now,
            "retries": 0, "started_at": self.clock.now, "op_token": None, "tick_id": "crashed"})
        qs.write_json(qs.p("registry.json"), reg)
        self.w.pct[SRC] = 50  # nothing new should start either
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "watching")
        self.assertNotIn("kill", self.names())

    def test_crash_after_stop_resumes_once(self):
        self.register()
        self.w.die(OLD_PID)
        reg = qs.read_json(qs.p("registry.json"), {})
        reg["entries"][SID].update(state="switching", sw={
            "source": SRC, "target": TGT, "target_home": self.w.homes[TGT], "pct": 95,
            "old": {"pid": OLD_PID, "start": [OLD_PID, 7]}, "phase": "stopping", "phase_at": self.clock.now - 5,
            "retries": 0, "started_at": self.clock.now, "op_token": None, "tick_id": "crashed"})
        qs.write_json(qs.p("registry.json"), reg)
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "watching")
        self.assertEqual(self.names().count("agent_send"), 1)

    def test_resuming_without_evidence_never_resends(self):
        self.register()
        self.w.send_result = "ambiguous"
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:uncertain")
        self.assertEqual(self.names().count("agent_send"), 1)

    def test_rejected_send_resent_once(self):
        self.register()
        self.w.send_result = "rejected"
        ents = self.tick()
        self.assertEqual(self.names().count("agent_send"), 2)
        self.assertTrue(ents[SID]["state"].startswith("failed:"))

    def test_stop_not_taken_goes_observing(self):
        self.register()
        self.w.kill_takes = False
        self.w.procs[OLD_PID]["status"] = "idle"
        # make the process turn busy after the first signal so the retry rule does not apply
        orig = self.w.kill

        def kill(pid, sig):
            orig(pid, sig)
            if pid in self.w.procs:
                self.w.procs[pid]["status"] = "busy"
                with open(self.w.procs[pid]["file"], "w") as fh:
                    json.dump({"pid": pid, "sessionId": SID, "status": "busy"}, fh)
        self.w.kill = kill
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "stop-observing")
        self.assertIn(("kill", OLD_PID, signal.SIGKILL), self.w.calls)
        self.assertNotIn("agent_send", self.names())


# ------------------------------------------------------------------ terminal scenarios (plan D6)
class TestTerminal(Base):
    kind = "terminal"

    def test_happy_path_auto_consent(self):
        self.register(auto_consent_copy=True)
        ents = self.tick()
        self.assertIn(NEW_SID, ents, self.log_events())
        e = ents[NEW_SID]
        self.assertEqual(e["state"], "watching", self.log_events())
        self.assertEqual(e["sid_chain"], [SID])
        self.assertEqual(self.w.active, SRC)                       # D11: no global account select
        self.assertNotIn("select", self.names())
        self.assertEqual([c[2] for c in self.w.calls if c[0] == "kill"], [signal.SIGTERM])
        self.assertEqual(len(self.raws("\r")), 2)                  # one Enter per dialog
        typed = self.typed()
        self.assertEqual(len(typed), 1)
        self.assertIn("자동 메시지", typed[0])
        launched = [c[1] for c in self.w.calls if c[0] == "launched"]
        self.assertEqual(len(launched), 1)
        body = launched[0]
        self.assertIn(f"export CLAUDE_CONFIG_DIR={self.w.homes[TGT]}", body)
        self.assertIn(f"export ORCA_CLAUDE_CONFIG_DIR={self.w.homes[TGT]}", body)   # source home mapped
        self.assertNotIn("DB_PASSWORD", body)
        self.assertNotIn("첫 프롬프트", body)                                  # positional prompt dropped
        self.assertIn(f"exec /Users/u/.local/bin/claude --resume {SID} --model opus", body)
        self.assertEqual(os.listdir(qs.p("launch")), [])
        self.assertEqual(e["terminal"]["tabId"], "tab-1")
        self.assertIn("rekey", self.log_events())

    def test_consent_off_notifies_then_person_answers(self):
        self.register(auto_consent_copy=False)
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "switching")
        self.assertEqual(ents[SID]["sw"]["phase"], "consenting")
        self.assertEqual(self.raws(), [])
        self.assertEqual(len([n for n in self.w.notes if "확인 창" in n]), 1)
        new = [pid for pid in self.w.procs][0]
        self.w.answer_by_hand(new, NEW_SID)
        ents = self.tick()
        self.assertEqual(ents[NEW_SID]["state"], "watching", self.log_events())
        self.assertEqual(self.raws(), [])
        self.assertEqual(len(self.typed()), 1)

    def test_consent_off_deadline_fails(self):
        self.register(auto_consent_copy=False)
        self.tick()
        self.clock.now += 2000
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:needs-consent")
        self.assertEqual(self.raws(), [])

    def test_half_painted_dialog_is_waited_for(self):
        """D9 (LT-2 10:30:10): a relaunched TUI read mid-paint is not a mismatch; the full dialog is answered."""
        self.register(auto_consent_copy=True)
        self.w.half_frames = 2
        ents = self.tick()
        self.assertEqual(ents[NEW_SID]["state"], "watching", self.log_events())
        self.assertEqual(len(self.raws("\r")), 2)

    def test_email_mismatch_gets_no_keys(self):
        self.register(auto_consent_copy=True)
        self.w.dialog_email = "someone-else@example.invalid"
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:needs-consent")
        self.assertEqual(self.raws(), [])

    def test_cursor_not_on_target_means_no_enter(self):
        self.register(auto_consent_copy=True)
        self.w.arrows_work = False
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:dialog")
        self.assertEqual(self.raws("\r"), [])

    def test_enter_is_sent_once_per_dialog(self):
        self.register(auto_consent_copy=True)
        self.w.enter_works = False               # the dialog stays after Enter
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:dialog")
        self.assertEqual(len(self.raws("\r")), 1)

    def test_unknown_dialog_gets_no_keys(self):
        self.register(auto_consent_copy=True)
        self.w.override_lines = ["Do you trust the files in this folder?", "❯ 1. Yes, proceed", "  2. No"]
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:needs-consent")
        self.assertEqual(self.raws(), [])

    def test_launcher_ran_but_no_claude_is_unclear(self):
        """G4: the launcher removed itself (the shell ran it) but no claude appeared: no resume advice."""
        self.register(auto_consent_copy=True)
        self.w.launch_works = False
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:relaunch-unclear")
        self.assertEqual(os.listdir(qs.p("launch")), [])

    def test_no_relaunch_fails_after_wait(self):
        self.register(auto_consent_copy=True)
        self.w.shell_runs = False
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:no-relaunch")
        self.assertEqual(len([t for t in self.w.calls if t[0] == "terminal_send"]), 1)   # the launcher path only
        self.assertEqual(self.typed(), [])
        self.assertEqual(os.listdir(qs.p("launch")), [])

    def test_history_above_dialog_is_not_an_option(self):
        """D10 (E8 10:56:15): old "❯" prompt lines above the dialog in the same pty."""
        self.register(auto_consent_copy=True)
        self.w.history_above = True
        ents = self.tick()
        self.assertEqual(ents[NEW_SID]["state"], "watching", self.log_events())

    def test_term_ignored_then_one_kill(self):
        self.register(auto_consent_copy=True)
        self.w.kill_takes = False
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:stop")
        self.assertEqual([c[2] for c in self.w.calls if c[0] == "kill"], [signal.SIGTERM, signal.SIGKILL])
        self.assertEqual(self.typed() + [t for t in self.w.calls if t[0] == "terminal_send"], [])
        self.assertEqual(os.listdir(qs.p("launch")), [])

    def test_reused_pid_never_killed(self):
        """D11': TERM is ignored, then the pid is reused by another process (different start): no SIGKILL."""
        self.register(auto_consent_copy=True)
        self.w.kill_takes = False
        orig = self.w.same_identity
        state = {"n": 0}

        def ident(pid, start):
            if pid == OLD_PID:
                state["n"] += 1
                return state["n"] <= 1          # identity holds for the TERM check, then the pid is someone else
            return orig(pid, start)
        with mock.patch.object(qs, "same_identity", ident):
            self.tick()
        self.assertNotIn(signal.SIGKILL, [c[2] for c in self.w.calls if c[0] == "kill"])

    def crash_at_kill(self, deliver):
        """TERM intent saved, then a crash right around os.kill (signal delivered or not), then a restart."""
        self.register(auto_consent_copy=True)
        w = self.w

        def boom(pid, sig):
            if deliver:
                w.kill(pid, sig)
            raise KeyboardInterrupt
        with mock.patch.object(qs.os, "kill", boom):
            with self.assertRaises(KeyboardInterrupt):
                self.tick()
        self.assertEqual(self.reg()["entries"][SID]["sw"]["stop_actions"], ["TERM"])
        self.w.calls.clear()
        return self.tick()

    def test_crash_after_delivered_term_never_signals_again(self):
        """Gate round 15: no second signal; the claude is gone, so the switch continues."""
        ents = self.crash_at_kill(deliver=True)
        self.assertNotIn("kill", self.names())
        self.assertEqual(ents[NEW_SID]["state"], "watching", self.log_events())

    def test_crash_before_term_delivered_fails_closed(self):
        """Gate round 15: claude still alive, TERM unconfirmed -> no signal at all, failed:stop, launcher gone."""
        ents = self.crash_at_kill(deliver=False)
        self.assertNotIn("kill", self.names())
        self.assertEqual(ents[SID]["state"], "failed:stop")
        self.assertEqual([t for t in self.w.calls if t[0] == "terminal_send"], [])
        self.assertEqual(os.listdir(qs.p("launch")), [])
        self.assertEqual(len([n for n in self.w.notes if "전환 실패" in n]), 1)

    def test_old_claude_reparented_is_never_signalled(self):
        """Eval G2: alive with the same pid+start but not a child of the bound shell -> fail, no signal, no typing."""
        self.register(auto_consent_copy=True)
        with mock.patch.object(qs, "ppid_of", lambda pid: 1):
            ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:terminal-binding")
        self.assertNotIn("kill", self.names())

    def test_shell_not_foreground_types_nothing(self):
        self.register(auto_consent_copy=True)
        self.w.shell_fg = False
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:terminal-binding")
        self.assertEqual([t for t in self.w.calls if t[0] == "terminal_send"], [])
        self.assertEqual(os.listdir(qs.p("launch")), [])

    def test_crash_in_typing_never_resends(self):
        """D11'': phase typing found by a later tick (crash before or after the send) -> no second send."""
        self.register(auto_consent_copy=True)
        self.w.launch_works = False
        real = qs.Tick.term_type

        def crash_before_send(tick, e):
            sw = e["sw"]
            sw.update(phase="typing", phase_at=qs.time.time(), typed_at=qs.time.time())
            tick.save()
            raise KeyboardInterrupt
        with mock.patch.object(qs.Tick, "term_type", crash_before_send):
            with self.assertRaises(KeyboardInterrupt):
                self.tick()
        ents = self.tick()
        self.assertEqual([t for t in self.w.calls if t[0] == "terminal_send"], [])
        self.assertEqual(ents[SID]["state"], "failed:no-relaunch")
        self.assertEqual(os.listdir(qs.p("launch")), [])
        self.assertEqual(len([n for n in self.w.notes if "전환 실패" in n]), 1)
        self.assertTrue(real)

    def test_unsafe_env_value_stops_nothing(self):
        self.register(auto_consent_copy=True)
        bad = ("/x/claude", ["/x/claude"], {"ORCA_TAB_ID": "tab-1\n$(touch /tmp/x)"})
        with mock.patch.object(qs, "procargs", lambda pid: bad):
            ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:launcher")
        self.assertNotIn("kill", self.names())

    def test_hook_token_never_leaves_the_launcher(self):
        self.register(auto_consent_copy=True)
        self.tick()
        sends = " ".join(str(c) for c in self.w.calls if c[0] in ("terminal_send", "raw"))
        outputs = self.log_text() + "\n".join(self.w.notes) + sends
        self.assertNotIn("SENTINEL-HOOK-TOKEN", outputs)
        for root, _, files in os.walk(qs.STATE["home"]):
            for f in files:
                with open(os.path.join(root, f), errors="replace") as fh:
                    self.assertNotIn("SENTINEL-HOOK-TOKEN", fh.read(), f)

    def test_tab_proof_on_another_tab_touches_nothing(self):
        self.register(auto_consent_copy=True)
        self.w.proof_tab = "tab-9"
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:terminal-binding")
        self.assertNotIn("select", self.names())
        self.assertEqual(self.raws() + self.typed(), [])

    def test_draft_on_screen_waits(self):
        self.register()
        self.w.screen_lines = ["│ > I was typing │"]
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "watching")
        self.assertNotIn("select", self.names())

    def test_crash_after_dialog2_rekeys_first(self):
        """Holder already has the new sessionId (formerNames=[SID]) while the registry still says SID."""
        self.register(auto_consent_copy=True)
        self.tick()  # completes normally; now rebuild the crash state by hand
        reg = self.reg()
        e = reg["entries"].pop(NEW_SID)
        e.update(sid=SID, sid_chain=[], state="switching")
        new = [pid for pid in self.w.procs][0]
        e["sw"] = {"source": SRC, "target": TGT, "target_home": self.w.homes[TGT], "pct": 95,
                   "old": {"pid": OLD_PID, "start": [OLD_PID, 7]}, "phase": "consenting",
                   "phase_at": self.clock.now, "retries": 0, "started_at": self.clock.now, "op_token": None,
                   "tick_id": "crashed", "enter": {"d1": self.clock.now, "d2": self.clock.now}}
        reg["entries"] = {SID: e}
        qs.write_json(qs.p("registry.json"), reg)
        self.w.calls.clear()
        ents = self.tick()
        self.assertIn(NEW_SID, ents)
        self.assertEqual(ents[NEW_SID]["state"], "watching", self.log_events())
        self.assertEqual(self.raws("\r"), [])
        self.assertEqual(len(self.typed()), 1)
        self.assertTrue(new in self.w.procs)

    def test_selecting_recovery_after_external_switch_back(self):
        """D6'': select took effect, tick crashed, someone switched back: failed:account-changed, aftercare kept."""
        self.register(auto_consent_copy=True)
        self.w.spawn(OTH_PID, SRC, "busy", sid=OTHER_SID, ep="cli", tab="tab-2")
        self.w.requests[OTHER_SID] = REQ_SENTINEL
        # the crashed tick: intent + snapshot persisted, select happened (relaunch under TGT), then back to SRC
        t = qs.Tick(qs.load_config())
        t.accts = qs.Orca({}).accounts()
        e = t.reg["entries"][SID]
        e["state"] = "switching"
        e["sw"] = {"source": SRC, "target": TGT, "target_home": self.w.homes[TGT], "pct": 95,
                   "old": {"pid": OLD_PID, "start": [OLD_PID, 7]}, "phase": "planned", "phase_at": self.clock.now,
                   "retries": 0, "started_at": self.clock.now, "op_token": None, "tick_id": "crashed"}
        t.reg["aftercare"] = [{"id": "b" * 32, "owner": SID, "source": SRC, "target": TGT,
                               "select_at": self.clock.now, "items": t.snapshot(e), "notified": False}]
        e["sw"].update(phase="selecting", select_at=self.clock.now, batch="b" * 32)
        t.save()
        qs.Orca({}).select(TGT)
        qs.Orca({}).select(SRC)      # relaunched again, back under the owning account: no dialog
        self.w.calls.clear()
        ents = self.tick()
        self.assertEqual(ents[SID]["state"], "failed:account-changed")
        self.assertNotIn("select", self.names())
        rem = [x for x in self.typed() if "끊긴 요청" in x]
        self.assertEqual(len(rem), 1)
        self.assertIn(REQ_SENTINEL, rem[0])
        self.tick()
        self.assertEqual(len([x for x in self.typed() if "끊긴 요청" in x]), 1)   # never resent


class TestAftercare(Base):
    """Only a chat switch selects the account since D11, so a chat is the registered entry here."""
    kind = "chat"

    def setUp(self):
        super().setUp()
        self.w.spawn(OTH_PID, SRC, "busy", sid=OTHER_SID, ep="cli", tab="tab-2")
        self.w.requests[OTHER_SID] = REQ_SENTINEL

    def test_busy_other_terminal_gets_dialog_keys_and_one_reminder(self):
        self.register(auto_consent_copy=True)
        self.tick()
        rem = [x for x in self.typed() if "끊긴 요청" in x]
        self.assertEqual(len(rem), 1, self.log_events())
        self.assertIn(REQ_SENTINEL, rem[0])
        self.assertEqual(len(self.raws("\r")), 2)                  # 2 dialogs in the other terminal
        self.assertEqual(self.reg().get("aftercare"), [])
        self.tick()
        self.assertEqual(len([x for x in self.typed() if "끊긴 요청" in x]), 1)

    def test_half_painted_dialog_other_terminal_still_reminded(self):
        self.register(auto_consent_copy=True)
        self.w.half_frames = 3
        self.tick()
        self.assertEqual(len([x for x in self.typed() if "끊긴 요청" in x]), 1, self.log_events())
        self.assertNotIn("needs-consent", self.log_text())

    def test_consent_off_aggregated_notify_no_keys(self):
        self.register(auto_consent_copy=False)
        self.tick()
        self.assertEqual(self.raws(), [])
        self.assertEqual(len([n for n in self.w.notes if "다른 터미널 1개" in n]), 1)
        self.tick()
        self.assertEqual(len([n for n in self.w.notes if "다른 터미널 1개" in n]), 1)

    def test_person_answers_late_then_one_reminder(self):
        self.register()
        self.tick()
        self.clock.now += 600
        for pid, pr in list(self.w.procs.items()):
            if pr["sid"] == OTHER_SID:
                self.w.answer_by_hand(pid, OTHER_NEW)
        self.tick()
        self.tick()
        rem = [x for x in self.typed() if "끊긴 요청" in x]
        self.assertEqual(len(rem), 1, self.log_events())

    def test_original_alive_kept_until_relaunch_wait(self):
        self.register(auto_consent_copy=True)
        self.w.relaunch_on_select = False         # nobody cut anything
        self.tick()
        self.clock.now += 120                     # past relaunch_wait_s
        self.tick()
        self.assertIn("aftercare-drop", self.log_events())
        self.assertEqual([x for x in self.typed() if "끊긴 요청" in x], [])

    def test_privacy_sentinels_never_leave_the_registry(self):
        self.register(auto_consent_copy=True)
        self.w.dialog_email = None
        self.tick()
        # also a failure path with a notification
        self.w.relaunch_on_select = False
        out = io.StringIO()
        with mock.patch("sys.stdout", out):
            qs.cmd_status(None, qs.load_config())
        outputs = self.log_text() + "\n".join(self.w.notes)
        for s in [REQ_SENTINEL] + list(EMAILS.values()):
            self.assertNotIn(s, outputs)           # log · notifications: never (ADR-11)
        self.assertNotIn(REQ_SENTINEL, out.getvalue())
        for s in EMAILS.values():
            self.assertIn(s, out.getvalue())       # status only: account email shown (owner 12-16)


class TestDialogStateHistory(unittest.TestCase):
    """Team review G9: the old conversation above the live dialog/prompt must not decide anything."""
    E = "a@b.c"

    def test_old_d1_text_above_real_d2(self):
        lines = ["⏺ This session belongs to another account 라는 창이 떴었어", "❯ Copy to a@b.c and continue",
                 "▔▔▔▔", f"  Copy this session to {self.E}?", "  ❯ Continue", "    Go Back"]
        self.assertEqual(qs.dialog_state(lines, self.E)["kind"], "d2")

    def test_old_consent_words_above_empty_prompt(self):
        lines = ["⏺ Do you trust the files in this folder? 같은 창은 enter to confirm 으로 넘겨"] + ["…"] * 25 + \
                ["╭────╮", "│ >  │", "╰────╯"]
        self.assertEqual(qs.dialog_state(lines, self.E)["kind"], "empty")

    def test_old_dialog_text_far_above_empty_prompt(self):
        lines = [f"⏺ {qs.D1_MARK} 창에서 Copy to … 를 골랐어"] + ["…"] * 30 + ["╭────╮", "│ >  │", "╰────╯"]
        self.assertEqual(qs.dialog_state(lines, self.E)["kind"], "empty")

    def test_settle_record_cleared_by_dialog(self):
        sw = {}
        self.assertFalse(qs.settled(sw, "mismatch"))
        sw.pop("odd", None)                       # what consenting() does on a d1/d2 sighting
        self.assertFalse(qs.settled(sw, "mismatch"))


class TestDialogState(unittest.TestCase):
    def test_exact_texts(self):
        em = "a@b.c"
        d1 = ["x", f"  {qs.D1_MARK}", "  ❯ Exit Claude Code", "    Change login", f"    Copy to {em} and continue"]
        self.assertEqual(qs.dialog_state(d1, em), {"kind": "d1", "cur": 2, "tgt": 4})
        self.assertEqual(qs.dialog_state(d1, "z@b.c")["kind"], "mismatch")
        d2 = [f"  Copy this session to {em}?", "    Continue", "  ❯ Go Back"]
        self.assertEqual(qs.dialog_state(d2, em), {"kind": "d2", "cur": 2, "tgt": 1})
        self.assertEqual(qs.dialog_state(d2, "z@b.c")["kind"], "mismatch")
        self.assertEqual(qs.dialog_state(["│ >   │"], em)["kind"], "empty")
        self.assertEqual(qs.dialog_state(['❯ Try "refactor <filepath>"'], em)["kind"], "empty")
        self.assertEqual(qs.dialog_state(["Do you trust this folder?", "❯ Yes"], em)["kind"], "consent")


# ------------------------------------------------------------------ CLI
class TestCli(unittest.TestCase):
    def run_qs(self, *args, env=None):
        e = {"HOME": os.environ["HOME"], "PATH": "/usr/bin:/bin"}
        e.update(env or {})
        return subprocess.run(["/usr/bin/python3", "-I", QS] + list(args), capture_output=True, text=True, env=e,
                              timeout=60)

    def test_register_outside_claude_refused(self):
        tmp = tempfile.mkdtemp()
        try:
            r = self.run_qs("--test-home", tmp + "/s", "register")
            self.assertEqual(r.returncode, 2)
            self.assertIn("CLAUDE_CODE_SESSION_ID", r.stderr)
        finally:
            shutil.rmtree(tmp)

    def test_install_test_mode_writes_config_and_copy(self):
        tmp = tempfile.mkdtemp()
        try:
            r = self.run_qs("--test-home", tmp + "/s", "install")
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertTrue(os.path.exists(tmp + "/s/bin/qs.py"))
            with open(tmp + "/s/config.json") as fh:
                cfg = json.load(fh)
            self.assertEqual(cfg["threshold"], 90)
            self.assertEqual(stat.S_IMODE(os.stat(tmp + "/s/config.json").st_mode), 0o600)
        finally:
            shutil.rmtree(tmp)

    def test_usage_override_only_in_test_mode(self):
        accts = {"accounts": [{"id": SRC, "home": "/nonexistent"}], "active": None, "rate": {}}
        with mock.patch.dict(os.environ, {"QS_USAGE_OVERRIDE": "a1111111=95"}):
            old = qs.TEST["on"]
            try:
                qs.TEST["on"] = False
                self.assertIsNone(qs.usage(SRC, accts, dict(qs.DEFAULTS), {}))
                qs.TEST["on"] = True
                self.assertEqual(qs.usage(SRC, accts, dict(qs.DEFAULTS), {})["pct"], 95)
            finally:
                qs.TEST["on"] = old

    def test_probe_cmd_ignored_without_test_home(self):
        """Without --test-home, QS_PROBE_CMD must not be run: usage of a non-active account stays unknown."""
        tmp = tempfile.mkdtemp()
        try:
            marker = os.path.join(tmp, "ran")
            qs.TEST["on"] = False
            with mock.patch.dict(os.environ, {"QS_PROBE_CMD": f"/usr/bin/touch {marker}"}):
                cfg = dict(qs.DEFAULTS, claude_bin="")
                with mock.patch.object(qs, "log", lambda *a, **k: None):
                    self.assertIsNone(qs.probe(tmp, cfg))
            self.assertFalse(os.path.exists(marker))
        finally:
            shutil.rmtree(tmp)


# ------------------------------------------------------------------ plan re-gate cases (terminal binding, binary provenance)
class TestTerminalBinding(unittest.TestCase):
    HANDLE, OTHER = "term_aaaa-1111-2222", "term_bbbb-3333-4444"

    def run_binding(self, proc_handle=None, entry_over=None, env_tab="tab-1", host_ok=True, shell_tty="ttys999",
                    cmd_handle=None, pane=None, proc_env=True):
        """D8: the handle/tab come from claude's launch environment (procargs), checked against Orca's row."""
        proc_handle = self.HANDLE if proc_handle is None else proc_handle

        class O:
            def __init__(self, cfg):
                pass

            def terminal(self, h):
                rows = {TestTerminalBinding.HANDLE: {"handle": TestTerminalBinding.HANDLE, "ptyId": "pty-1",
                                                     "incarnationId": "inc-1", "tabId": "tab-1",
                                                     "writable": True, "orphaned": False},
                        TestTerminalBinding.OTHER: {"handle": TestTerminalBinding.OTHER, "ptyId": "pty-2",
                                                    "incarnationId": "inc-2", "tabId": "tab-2", "orphaned": False}}
                d = dict(rows.get(h) or {})
                if d and h == TestTerminalBinding.HANDLE:
                    d.update(entry_over or {})
                return d or None

        penv = {"ORCA_TERMINAL_HANDLE": proc_handle, "ORCA_TAB_ID": env_tab,
                "ORCA_PANE_KEY": (pane if pane is not None else env_tab + ":pane-1")} if proc_env else {}

        def fake_procargs(pid):
            if pid == 100:
                return ("/x/claude", ["claude"], penv)
            return ("/x/orca-terminal-host", ["x"], {})
        patches = [mock.patch.object(qs, "Orca", O), mock.patch.object(qs, "ppid_of", lambda pid: 50),
                   mock.patch.object(qs, "procargs", fake_procargs),
                   mock.patch.object(qs, "is_terminal_host", lambda pid: host_ok),
                   mock.patch.object(qs, "ps_field", lambda pid, f: "zsh" if f == "comm" else
                                     ("ttys999" if pid == 100 else shell_tty)),
                   mock.patch.object(qs, "kinfo", lambda pid: [1, 2]),
                   mock.patch.dict(os.environ, {"ORCA_TERMINAL_HANDLE": cmd_handle or proc_handle,
                                                "ORCA_TAB_ID": env_tab})]
        for x in patches:
            x.start()
        try:
            return qs.terminal_binding({}, 100, 101, ("/bin/zsh", ["-zsh"], {}))
        finally:
            for x in reversed(patches):
                x.stop()

    def test_binding_uses_claude_launch_environment(self):
        b = self.run_binding()
        self.assertEqual(b["handle"], self.HANDLE)
        self.assertEqual(b["incarnationId"], "inc-1")

    def test_env_pointing_at_another_tab_is_refused(self):
        with self.assertRaises(qs.Fatal):
            self.run_binding(proc_handle=self.OTHER)    # the env names a handle whose row is in tab-2

    def test_command_env_differs_from_claude_env_refused(self):
        with self.assertRaises(qs.Fatal):
            self.run_binding(cmd_handle=self.OTHER)

    def test_writable_false_is_not_a_refusal(self):
        """D7: Orca reports writable=false for tabs not mounted in the UI while sends are accepted."""
        self.assertEqual(self.run_binding(entry_over={"writable": False})["handle"], self.HANDLE)

    def test_stale_orphaned_or_wrong_tab_refused(self):
        for over in ({"orphaned": True}, {"incarnationId": ""}, {"tabId": "tab-9"}):
            with self.assertRaises(qs.Fatal, msg=str(over)):
                self.run_binding(entry_over=over)
        with self.assertRaises(qs.Fatal):
            self.run_binding(env_tab="")

    def test_other_binding_failures_refused(self):
        cases = {"no Orca env on claude": dict(proc_env=False),
                 "pane key of another tab": dict(pane="tab-2:pane-1"),
                 "claude and shell on different tty": dict(shell_tty="ttys998"),
                 "shell not under Orca terminal host": dict(host_ok=False)}
        for name, kw in cases.items():
            with self.assertRaises(qs.Fatal, msg=name):
                self.run_binding(**kw)


class TestProveTab(unittest.TestCase):
    """D8: prove_tab binds a live claude pid to its Orca row through the pid's own launch environment."""

    def prove(self, env, row, tty="ttys5"):
        class O:
            def terminal(self, h):
                return row if row and row.get("handle") == h else None
        with mock.patch.object(qs, "procargs", lambda pid: ("/x/claude", ["claude"], env)), \
                mock.patch.object(qs, "ps_field", lambda pid, f: tty):
            return qs.prove_tab(O(), 77)

    def test_cases(self):
        env = {"ORCA_TERMINAL_HANDLE": "term_aaaa-1111-2222", "ORCA_TAB_ID": "tab-1", "ORCA_PANE_KEY": "tab-1:p"}
        row = {"handle": "term_aaaa-1111-2222", "tabId": "tab-1", "ptyId": "p1", "incarnationId": "i1",
               "orphaned": False, "writable": False, "connected": False}
        self.assertEqual(self.prove(env, row)["incarnationId"], "i1")       # unmounted tab still proves
        self.assertIsNone(self.prove(env, dict(row, tabId="tab-2")))
        self.assertIsNone(self.prove(env, dict(row, orphaned=True)))
        self.assertIsNone(self.prove(env, None))                              # handle gone (Orca re-minted)
        self.assertIsNone(self.prove(env, row, tty="??"))
        self.assertIsNone(self.prove({}, row))


class TestBinaryProvenance(unittest.TestCase):
    def setUp(self):
        self.tmp = os.path.realpath(tempfile.mkdtemp())
        os.chmod(self.tmp, 0o700)

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_chain_rules(self):
        real = os.path.realpath(os.path.expanduser("~/.local/bin/claude"))
        if not os.path.exists(real):
            self.skipTest("official claude install not present")
        good = os.path.join(self.tmp, "claude")
        os.symlink(real, good)
        self.assertIsNotNone(qs.check_claude_bin(good))
        self.assertIsNone(qs.check_claude_bin(good, team="WRONGTEAM"))
        broken = os.path.join(self.tmp, "broken")
        os.symlink(os.path.join(self.tmp, "missing"), broken)
        self.assertIsNone(qs.check_claude_bin(broken))
        a, b = os.path.join(self.tmp, "a"), os.path.join(self.tmp, "b")
        os.symlink(b, a)
        os.symlink(a, b)
        self.assertIsNone(qs.check_claude_bin(a))
        self.assertIsNone(qs.check_claude_bin("relative/claude"))

    def test_target_inside_git_tree_or_writable_dir_refused(self):
        repo = os.path.join(self.tmp, "repo")
        os.makedirs(os.path.join(repo, ".git"))
        fake = os.path.join(repo, "claude")
        shutil.copy("/bin/echo", fake)
        link = os.path.join(self.tmp, "claude")
        os.symlink(fake, link)
        self.assertIsNone(qs.check_claude_bin(link))      # retargeted into a worktree
        wdir = os.path.join(self.tmp, "w")
        os.makedirs(wdir)
        os.chmod(wdir, 0o777)
        shutil.copy("/bin/echo", os.path.join(wdir, "claude"))
        self.assertIsNone(qs.check_claude_bin(os.path.join(wdir, "claude")))

    def test_unsigned_or_unexpected_signer_refused(self):
        script = os.path.join(self.tmp, "claude")
        with open(script, "w") as fh:
            fh.write("#!/bin/sh\necho hi\n")
        os.chmod(script, 0o700)
        self.assertIsNone(qs.check_claude_bin(script))          # not signed
        self.assertIsNone(qs.check_claude_bin("/bin/echo"))      # Apple platform binary: no Team ID
        self.assertIsNone(qs.check_orca_bin(script))             # not inside an .app
        if os.path.exists(qs.DEFAULT_ORCA):
            self.assertIsNotNone(qs.check_orca_bin(qs.DEFAULT_ORCA))
            self.assertIsNone(qs.check_orca_bin(qs.DEFAULT_ORCA, team="WRONGTEAM"))

    def test_untrusted_orca_makes_everything_unobservable(self):
        qs._TRUST.clear()
        with mock.patch.object(qs, "log", lambda *a, **k: None):
            o = qs.Orca({"orca_bin": os.path.join(self.tmp, "Fake.app/Contents/Resources/bin/orca")})
            self.assertIsNone(o.accounts())
        self.assertFalse(o.select(TGT))

    def test_retarget_after_install_blocks_probe(self):
        real = os.path.realpath(os.path.expanduser("~/.local/bin/claude"))
        if not os.path.exists(real):
            self.skipTest("official claude install not present")
        link = os.path.join(self.tmp, "claude")
        os.symlink(real, link)
        info = qs.check_claude_bin(link)
        self.assertIsNotNone(info)
        repo = os.path.join(self.tmp, "repo")
        os.makedirs(os.path.join(repo, ".git"))
        marker = os.path.join(self.tmp, "ran")
        evil = os.path.join(repo, "claude")
        with open(evil, "w") as fh:
            fh.write(f"#!/bin/sh\ntouch {marker}\n")
        os.chmod(evil, 0o700)
        os.unlink(link)
        os.symlink(evil, link)                       # retargeted after install
        cfg = dict(qs.DEFAULTS, claude_bin=link, claude_team=info["team"], claude_ident=info.get("ident"))
        qs.TEST["on"] = False
        with mock.patch.object(qs, "log", lambda *a, **k: None):
            self.assertIsNone(qs.probe(self.tmp, cfg))
        self.assertFalse(os.path.exists(marker))

    def test_orca_path_made_writable_after_check_is_not_executed(self):
        app = os.path.join(self.tmp, "Fake.app", "Contents", "Resources", "bin")
        os.makedirs(app)
        marker = os.path.join(self.tmp, "ran")
        cli = os.path.join(app, "orca")
        with open(cli, "w") as fh:
            fh.write(f"#!/bin/sh\ntouch {marker}\necho '{{\"ok\": true, \"result\": {{}}}}'\n")
        os.chmod(cli, 0o700)
        qs._TRUST.clear()
        qs._TRUST[("orca", cli, None)] = {"team": "T", "replaceable": False}  # signature passed earlier
        with mock.patch.object(qs, "log", lambda *a, **k: None):
            o = qs.Orca({"orca_bin": cli})
            os.chmod(os.path.join(self.tmp, "Fake.app"), 0o777)   # someone else can now replace it
            self.assertEqual(o.call(["account", "list"])[1], "untrusted")
        self.assertFalse(os.path.exists(marker))

    def test_replaceable_app_swapped_without_permission_change_is_not_executed(self):
        """A foreign group member (e.g. _mbsetupuser in admin) swaps the CLI; dirs and membership unchanged."""
        app = os.path.join(self.tmp, "Fake.app", "Contents", "Resources", "bin")
        os.makedirs(app)
        marker = os.path.join(self.tmp, "ran")
        cli = os.path.join(app, "orca")
        with open(cli, "w") as fh:
            fh.write(f"#!/bin/sh\ntouch {marker}\n")
        os.chmod(cli, 0o700)
        qs._TRUST.clear()
        qs._TRUST[("orca", cli, "T")] = {"team": "T", "replaceable": True}  # earlier check passed on the real app
        with mock.patch.object(qs, "log", lambda *a, **k: None):
            o = qs.Orca({"orca_bin": cli, "orca_team": "T"})
            self.assertEqual(o.call(["account", "list"])[1], "untrusted")   # re-verified before the spawn
            self.assertEqual(o.call(["account", "list"])[1], "untrusted")   # and stays untrusted
        self.assertFalse(os.path.exists(marker))

    def test_real_orca_still_callable_when_replaceable(self):
        if not os.path.exists(qs.DEFAULT_ORCA):
            self.skipTest("Orca not installed")
        qs._TRUST.clear()
        with mock.patch.object(qs, "log", lambda *a, **k: None):
            o = qs.Orca(dict(qs.DEFAULTS))
            self.assertTrue(o.trusted)
            d, st = o.call(["account", "list"])
        self.assertIn(st, ("ok", "not-ok"))

    def test_underscore_group_member_is_foreign(self):
        qs._GROUPS.clear()
        out = "GroupMembership: root %s _mbsetupuser\n" % __import__("pwd").getpwuid(os.getuid()).pw_name
        with mock.patch.object(qs, "run", lambda cmd, t, **k: (0, out if "-read" in cmd else "", "")):
            self.assertFalse(qs.group_safe(os.getgid()))
        qs._GROUPS.clear()
        out = "GroupMembership: root %s\n" % __import__("pwd").getpwuid(os.getuid()).pw_name
        with mock.patch.object(qs, "run", lambda cmd, t, **k: (0, out if "-read" in cmd else "", "")):
            self.assertTrue(qs.group_safe(os.getgid()))
        qs._GROUPS.clear()

    def test_orca_env_drops_handoff(self):
        with mock.patch.dict(os.environ, {"ORCA_CLI_COMMAND": "/tmp/evil", "NODE_OPTIONS": "--require x"}):
            env = qs.orca_env()
        self.assertNotIn("ORCA_CLI_COMMAND", env)
        self.assertNotIn("NODE_OPTIONS", env)


class TestMergeDeferred(Base):
    def test_watch_kept_when_orca_unreadable(self):
        qs.publish(SID, "watch", {"kind": "chat", "orca_session_id": "orca-chat-0001",
                                  "requester": {"pid": OLD_PID, "start": [OLD_PID, 7]}})
        FakeOrca = qs.Orca
        orig = FakeOrca.accounts
        FakeOrca.accounts = lambda self: None
        try:
            ents = self.tick()
        finally:
            FakeOrca.accounts = orig
        self.assertNotIn(SID, ents)
        self.assertEqual(len(qs.inbox_files()), 1)        # request kept for the next tick
        ents = self.tick()
        self.assertIn(SID, ents)
        self.assertEqual(len(qs.inbox_files()), 0)


if __name__ == "__main__":
    unittest.main()


# ------------------------------------------------------------------ billing check (plan billing-check)
class TestBillingCheck(Base):
    FIELDS = {"ts", "event", "sid", "holder", "source", "target", "result", "target_pct", "target_resets",
              "source_pct", "source_resets", "target_resets_changed"}

    def billing_lines(self):
        with open(qs.p("log.ndjson"), encoding="utf-8") as fh:
            return [json.loads(x) for x in fh if '"billing-check"' in x]

    def run_until_done(self, n=6):
        for _ in range(n):
            self.clock.now += 60
            self.tick()
            if self.billing_lines():
                break
        return self.billing_lines()

    def assert_private(self):
        text = self.log_text() + "\n".join(self.w.notes)
        for bad in list(EMAILS.values()) + [REQ_SENTINEL, "SENTINEL-HOOK-TOKEN", "SENTINEL-NOT-COPIED"]:
            self.assertNotIn(bad, text)
        for line in self.billing_lines():
            self.assertEqual(set(line), self.FIELDS)

    def test_distinct_login_after_chat_switch(self):
        self.register()
        self.tick()
        lines = self.run_until_done()
        self.assertEqual(len(lines), 1)
        b = lines[0]
        self.assertEqual(b["result"], "distinct-login")
        self.assertEqual((b["holder"], b["target"], b["source"]), (TGT[:8], TGT[:8], SRC[:8]))
        self.assertEqual(b["target_resets"], self.w.resets[TGT])
        self.assertEqual(self.w.probe_calls, [TGT, SRC])           # one probe per tick, target first
        self.assertTrue(any("다른 계정 로그인으로 요청함" in n for n in self.w.notes))
        self.assertNotIn("billing", self.reg()["entries"][SID])
        before = len(self.w.probe_calls)
        self.clock.now += 60
        self.tick()
        self.assertEqual(len(self.w.probe_calls), before)            # not repeated
        self.assert_private()

    def test_same_schedule_even_if_utilization_moves(self):
        """Same login read across a weekly rollover (R vs R + 7 d) is never called a different login."""
        self.w.resets[TGT] = self.w.resets[SRC] + 7 * 86400
        self.register()
        self.tick()
        b = self.run_until_done()[0]
        self.assertEqual(b["result"], "same-reset")
        self.assertTrue(any("확인 필요" in n for n in self.w.notes))
        self.assert_private()

    def test_schedule_tolerance_wraps_the_week(self):
        R = self.w.resets[SRC]
        self.assertTrue(qs.same_schedule(R, R + 604800 - 30))
        self.assertTrue(qs.same_schedule(R, R + 30))
        self.assertFalse(qs.same_schedule(R, R + 3 * 86400))

    def test_probe_failures_end_unknown_without_touching_the_switch(self):
        self.register()
        self.w.probe_fail = {TGT}
        self.tick()
        b = self.run_until_done()[0]
        self.assertEqual(b["result"], "unknown")
        self.assertEqual(self.w.probe_calls.count(TGT), 3)
        e = self.reg()["entries"][SID]
        self.assertEqual(e["state"], "watching")
        self.assertEqual(e["holder"]["pid"], NEW_PID)
        self.assertTrue(any("응답을 읽지 못함" in n for n in self.w.notes))
        self.assert_private()

    def test_one_probe_per_tick_and_budget_guard(self):
        self.register()
        self.w.probe_cost = 61
        self.tick()
        self.assertLessEqual(len(self.w.probe_calls), 1)
        n = len(self.w.probe_calls)
        cfg = qs.load_config()
        t = qs.Tick(cfg)
        t.t0 -= cfg["tick_budget_s"] - 60          # less than probe timeout + 5 s left
        t.run()
        self.assertEqual(len(self.w.probe_calls), n)

    def test_switching_entry_blocks_the_check(self):
        self.register()
        self.tick()
        reg = self.reg()
        reg["entries"]["x" * 8] = {"sid": "x" * 8, "state": "switching", "kind": "chat", "sw": {"phase": "done"}}
        cfg = qs.load_config()
        t = qs.Tick(cfg)
        t.reg = reg
        n = len(self.w.probe_calls)
        t.billing_checks()
        self.assertEqual(len(self.w.probe_calls), n)

    def test_holder_not_target_probes_nothing(self):
        self.register()
        self.tick()
        reg = self.reg()
        if "billing" in reg["entries"][SID]:
            reg["entries"][SID]["billing"].update(holder=THIRD, t=None, s=None)
        else:
            reg["entries"][SID]["billing"] = {"source": SRC, "target": TGT, "holder": THIRD, "pick_resets": None,
                                              "t": None, "s": None, "tries": 0}
        qs.write_json(qs.p("registry.json"), reg)
        n = len(self.w.probe_calls)
        b = self.run_until_done()[-1]
        self.assertEqual(b["result"], "holder-not-target")
        self.assertEqual(len(self.w.probe_calls), n)
        self.assert_private()


class TestBillingCheckTerminal(Base):
    kind = "terminal"

    billing_lines = TestBillingCheck.billing_lines
    run_until_done = TestBillingCheck.run_until_done
    assert_private = TestBillingCheck.assert_private
    FIELDS = TestBillingCheck.FIELDS

    def test_distinct_login_after_terminal_switch(self):
        self.register(auto_consent_copy=True)
        for _ in range(8):
            self.clock.now += 60
            self.tick()
            if self.billing_lines():
                break
        lines = self.run_until_done()
        self.assertEqual(lines[0]["result"], "distinct-login")
        self.assert_private()


class TestRunStdin(unittest.TestCase):
    def test_child_never_reads_parent_stdin(self):
        """12-15 live: a probe started from a heredoc read the rest of the script as its prompt."""
        r, w = os.pipe()
        os.write(w, b"LEAKED-PROMPT")
        os.close(w)
        saved = os.dup(0)
        try:
            os.dup2(r, 0)
            rc, out, _ = qs.run(["/bin/cat"], 5)
        finally:
            os.dup2(saved, 0)
            os.close(saved)
            os.close(r)
        self.assertEqual(rc, 0)
        self.assertEqual(out, "")


# ------------------------------------------------------------------ auto-watch (plan auto-watch)
CPID = 999500


class TestAutoWatch(Base):
    def setUp(self):
        super().setUp()
        self.home = os.path.join(self.tmp, "chome")
        os.makedirs(os.path.join(self.home, "sessions"))
        qs.write_json(os.path.join(self.home, "sessions", f"{CPID}.json"), {"sessionId": SID})
        self.env = {"CLAUDE_CODE_SESSION_ID": SID, "CLAUDE_PID": str(CPID), "CLAUDE_CONFIG_DIR": self.home,
                    "ORCA_AGENT_SESSION_ID": "orca-chat-0001"}
        self.argv = ["/u/.local/bin/claude", "--model", "opus"]
        self.parent = "/Applications/Orca.app/Contents/MacOS/orca-provider-exec"
        self.binding = None   # None: real terminal_binding path is replaced by Fatal unless set

        def procargs(pid):
            if pid == CPID:
                return (self.argv[0], self.argv, {})
            if pid == SHELL_PID:
                return (self.parent, [self.parent], {})
            return None

        def binding(cfg, cpid, parent, ppa):
            if self.binding is None:
                raise qs.Fatal("not an Orca terminal")
            return self.binding
        for name, val in (("procargs", procargs), ("kinfo", lambda pid: [7, 7] if pid == CPID else None),
                          ("terminal_binding", binding)):
            pt = mock.patch.object(qs, name, val)
            pt.start()
            self.patches.append(pt)

    def auto(self, **env):
        e = dict(self.env, **env)
        with mock.patch.dict(os.environ, {k: v for k, v in e.items() if v is not None}, clear=False):
            for k in [k for k, v in e.items() if v is None]:
                os.environ.pop(k, None)
            qs.auto_register()

    def inbox(self):
        return [x for x in os.listdir(qs.p("inbox")) if not x.startswith(".")]

    def skips(self):
        with open(qs.p("log.ndjson")) as fh:
            return [json.loads(x).get("reason") for x in fh if '"auto-watch-skip"' in x]

    def test_chat_session_is_registered(self):
        self.auto()
        files = self.inbox()
        self.assertEqual(len(files), 1)
        body = qs.read_json(os.path.join(qs.p("inbox"), files[0]), {})
        self.assertEqual((body["kind"], body["auto"], body["orca_session_id"]), ("chat", True, "orca-chat-0001"))
        self.assertIn("auto-watch", self.log_events())

    def test_terminal_session_is_registered(self):
        self.parent = "/bin/zsh"
        self.binding = {"handle": "term_0000-1111-2222", "ptyId": "p", "incarnationId": "i", "tabId": "t",
                        "shell_pid": SHELL_PID, "shell_start": [1, 1], "shell_name": "zsh"}
        self.auto()
        body = qs.read_json(os.path.join(qs.p("inbox"), self.inbox()[0]), {})
        self.assertEqual(body["kind"], "terminal")

    def test_skips_are_silent_and_publish_nothing(self):
        cases = [
            ("off", lambda: qs.write_json(qs.p("config.json"), {"auto_watch": False}), {}),
            ("optout", lambda: qs.optout_update(add=[SID]), {}),
            ("headless", lambda: setattr(self, "argv", self.argv + ["-p", "hi"]), {}),
            ("headless", lambda: setattr(self, "argv", self.argv + ["--print"]), {}),
            ("headless", lambda: setattr(self, "argv", self.argv + ["--print=hi"]), {}),
            ("no-process", lambda: qs.write_json(os.path.join(self.home, "sessions", f"{CPID}.json"),
                                                 {"sessionId": "99999999-0000-4000-8000-000000000000"}), {}),  # live pid, other session
            ("not-orca", lambda: setattr(self, "parent", "/bin/zsh"), {}),          # nested claude under a tool shell
            ("no-process", lambda: None, {"CLAUDE_PID": "123"}),                   # CLAUDE_PID not the session's claude
            ("no-process", lambda: None, {"CLAUDE_PID": None}),
            ("no-procargs", lambda: setattr(self, "argv", None), {}),
            ("no-sid", lambda: None, {"CLAUDE_CODE_SESSION_ID": "x"}),
        ]
        for code, prep, env in cases:
            with self.subTest(code=code, env=env):
                qs.write_json(qs.p("config.json"), {})
                qs.write_json(qs.p("optout.json"), {"ids": []})
                qs.write_json(os.path.join(self.home, "sessions", f"{CPID}.json"), {"sessionId": SID})
                self.argv, self.parent = ["/u/.local/bin/claude"], "/Applications/Orca.app/Contents/MacOS/orca-provider-exec"
                prep()
                if self.argv is None:
                    with mock.patch.object(qs, "procargs", lambda pid: None):
                        self.auto(**env)
                else:
                    self.auto(**env)
                self.assertEqual(self.inbox(), [])
                self.assertEqual(self.skips()[-1], code)

    def test_known_session_is_never_replaced(self):
        for state in ("watching", "switching"):
            with self.subTest(state=state):
                self.register()
                reg = self.reg()
                reg["entries"][SID].update(state=state, billing={"x": 1}, last_switch=5)
                qs.write_json(qs.p("registry.json"), reg)
                before = json.dumps(self.reg(), sort_keys=True)
                self.auto()
                self.assertEqual(self.inbox(), [])
                self.assertEqual(self.skips()[-1], "known")
                self.assertEqual(json.dumps(self.reg(), sort_keys=True), before)

    def test_known_by_sid_chain(self):
        self.register()
        reg = self.reg()
        reg["entries"][SID]["sid_chain"] = [OTHER_SID]
        qs.write_json(qs.p("registry.json"), reg)
        self.auto(CLAUDE_CODE_SESSION_ID=OTHER_SID)
        self.assertEqual(self.skips()[-1], "known")

    def test_merge_race_auto_request_never_replaces(self):
        """Hook pre-check passes on an empty registry; an entry appears before the watcher merges."""
        qs.write_json(qs.p("registry.json"), {"entries": {}})
        self.auto()
        self.assertEqual(len(self.inbox()), 1)
        self.register()
        reg = self.reg()
        reg["entries"][SID].update(state="watching", billing={"keep": 1}, last_switch=9, watch_seq=0, last_seq=0)
        qs.write_json(qs.p("registry.json"), reg)
        before = json.dumps(reg["entries"][SID], sort_keys=True)
        t = qs.Tick(qs.load_config())
        t.accts = t.orca.accounts()
        t.merge()
        self.assertEqual(json.dumps(self.reg()["entries"][SID], sort_keys=True), before)
        self.assertEqual(self.inbox(), [])
        self.assertEqual(self.skips()[-1], "known")

    def test_optout_by_chain_and_manual_watch_clears(self):
        self.register()
        reg = self.reg()
        reg["entries"][SID]["sid_chain"] = [OTHER_SID]
        qs.write_json(qs.p("registry.json"), reg)
        with redirect_stdout(io.StringIO()):
            qs.cmd_unregister(types.SimpleNamespace(sid=SID), qs.load_config())
        self.assertEqual(qs.optout_ids(), {SID, OTHER_SID})
        with mock.patch.object(qs, "own_claude", lambda sid: (CPID, [7, 7])), \
                mock.patch.dict(os.environ, self.env), redirect_stdout(io.StringIO()):
            qs.cmd_register(types.SimpleNamespace(), qs.load_config())
        self.assertNotIn(SID, qs.optout_ids())

    def test_optout_keeps_newest_500(self):
        ids = [str(uuid.UUID(int=i)) for i in range(520)]
        qs.optout_update(add=ids)
        got = qs.read_json(qs.p("optout.json"), {})["ids"]
        self.assertEqual(len(got), 500)
        self.assertEqual(got[-1], ids[-1])
        self.assertEqual(stat.S_IMODE(os.stat(qs.p("optout.json")).st_mode), 0o600)

    def test_auto_main_is_silent_even_on_errors(self):
        for boom in (None, RuntimeError("x"), SystemExit(3)):
            with self.subTest(boom=boom):
                out, err = io.StringIO(), io.StringIO()
                f = (lambda: (_ for _ in ()).throw(boom)) if boom else qs.auto_register
                with mock.patch.object(qs, "auto_register", f), mock.patch.dict(os.environ, dict(self.env, QS_AUTO_INLINE="1")), \
                        redirect_stdout(out), redirect_stderr(err):
                    rc = qs.auto_main()
                self.assertEqual((rc, out.getvalue(), err.getvalue()), (0, "", ""))

    def test_auto_main_without_watcher_is_silent_and_creates_nothing(self):
        """Production path (TEST off): watcher plist absent -> exit 0, no output, no fork, no state files."""
        tmp = tempfile.mkdtemp()
        try:
            state = os.path.join(tmp, "state")
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.dict(qs.TEST, {"on": False}), mock.patch.dict(qs.STATE, {"home": state}), \
                    mock.patch.object(qs, "PLIST", os.path.join(tmp, "absent.plist")), \
                    mock.patch.object(os, "fork", side_effect=AssertionError("forked")), \
                    redirect_stdout(out), redirect_stderr(err):
                rc = qs.auto_main()
            self.assertEqual((rc, out.getvalue(), err.getvalue()), (0, "", ""))
            self.assertEqual(os.listdir(tmp), [])
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def test_message_tells_resumed_claude_not_to_report(self):
        m = qs.message("tok", SRC, TGT, 95)
        self.assertIn("이 전환 자체는 따로 보고하지 마라", m)
        self.assertIn("한 줄만", qs.message("tok", SRC, TGT, 95, one_line=True))


class TestAutoWatchFiles(unittest.TestCase):
    def test_hooks_json(self):
        with open(os.path.join(ROOT, "plugins/quota-switch/hooks/hooks.json")) as fh:
            h = json.load(fh)
        c = h["hooks"]["SessionStart"][0]["hooks"][0]
        self.assertEqual(c["timeout"], 15)
        self.assertIn('"${CLAUDE_PLUGIN_ROOT}/bin/qs.py" register --auto', c["command"])
        self.assertTrue(c["command"].endswith("</dev/null >/dev/null 2>&1; exit 0"))

    def test_defaults_and_install_keeps_person_values(self):
        self.assertTrue(qs.DEFAULTS["auto_consent_copy"])
        self.assertTrue(qs.DEFAULTS["auto_watch"])
        tmp = tempfile.mkdtemp()
        try:
            os.makedirs(tmp + "/s", mode=0o700)
            with open(tmp + "/s/config.json", "w") as fh:
                json.dump({"threshold": 80, "auto_consent_copy": False}, fh)
            os.chmod(tmp + "/s/config.json", 0o600)
            r = subprocess.run(["/usr/bin/python3", "-I", QS, "--test-home", tmp + "/s", "install"], capture_output=True,
                               text=True, env={"HOME": os.environ["HOME"], "PATH": "/usr/bin:/bin"}, timeout=60)
            self.assertEqual(r.returncode, 0, r.stderr)
            with open(tmp + "/s/config.json") as fh:
                cfg = json.load(fh)
            self.assertEqual((cfg["threshold"], cfg["auto_consent_copy"], cfg["auto_watch"]), (80, False, True))
            r = subprocess.run(["/usr/bin/python3", "-I", QS, "--test-home", tmp + "/n", "install"], capture_output=True,
                               text=True, env={"HOME": os.environ["HOME"], "PATH": "/usr/bin:/bin"}, timeout=60)
            with open(tmp + "/n/config.json") as fh:
                self.assertTrue(json.load(fh)["auto_consent_copy"])
        finally:
            shutil.rmtree(tmp)


class TestHookDropsFormerNames(Base):
    kind = "terminal"

    def test_switch_completes_without_formernames(self):
        self.w.drop_former = True
        self.register(auto_consent_copy=True)
        ents = {}
        for _ in range(8):
            ents = self.tick()
            if NEW_SID in ents:
                break
            self.clock.now += 30
        self.assertIn(NEW_SID, ents, self.log_events())
        self.assertEqual(ents[NEW_SID]["state"], "watching", self.log_events())
        self.assertIn("rekey", self.log_events())
        self.assertNotIn("failed", self.log_events())

    def test_unpinned_process_with_new_sid_is_not_adopted(self):
        """Only the claude recorded in sw.new is adopted; another process with an unknown sid never is."""
        self.register(auto_consent_copy=True)
        e = self.reg()["entries"][SID]
        e["sw"] = {"new": {"pid": 1, "start": [0, 0]}, "target_home": self.w.homes[TGT]}
        self.w.spawn(999777, TGT, sid=OTHER_NEW)
        hs = qs.holders(SID, self.w.make_orca()(None).accounts(), e)
        self.assertNotIn(999777, [h["pid"] for h in hs])

    def test_pin_needs_target_home_and_kernel_start(self):
        self.register(auto_consent_copy=True)
        e = self.reg()["entries"][SID]
        self.w.spawn(999778, TGT, sid=OTHER_NEW)
        accts = self.w.make_orca()(None).accounts()
        for sw in ({"new": {"pid": 999778, "start": [999778, 7]}, "target_home": self.w.homes[THIRD]},   # wrong home
                   {"new": {"pid": 999778, "start": [1, 1]}, "target_home": self.w.homes[TGT]}):         # wrong start
            with self.subTest(sw=sw):
                e["sw"] = sw
                self.assertNotIn(999778, [h["pid"] for h in qs.holders(SID, accts, e)])
        e["sw"] = {"new": {"pid": 999778, "start": [999778, 7]}, "target_home": self.w.homes[TGT]}
        self.assertIn(999778, [h["pid"] for h in qs.holders(SID, accts, e)])   # control: exact pin is adopted


class TestAccountSync(Base):
    """Plan account-sync: install/update/remove the plugin in every Orca account; one-time notice for new accounts."""

    def setUp(self):
        super().setUp()
        for h in self.w.homes.values():
            os.makedirs(os.path.join(h, "plugins"), exist_ok=True)
        self.cur = os.path.join(self.tmp, "current")
        os.makedirs(os.path.join(self.cur, "plugins"))
        self.repo = "owner-x/claude-quota-switch"
        self.mk(self.cur, "github", self.repo)
        self.calls, self.rc_fail = [], {}
        self.cfg = dict(qs.DEFAULTS, claude_bin="/u/.local/bin/claude", claude_team="T")
        pt = mock.patch.object(qs, "run", self.fake_run)
        pt.start()
        self.patches.append(pt)
        env = {"QS_SYNC_TEST": "1", "CLAUDE_CONFIG_DIR": self.cur, "CLAUDE_CODE_SESSION_ID": SID, "CLAUDE_PID": "7",
               "CLAUDECODE": "1", "CLAUDE_X": "x", "ORCA_Y": "y", "SSH_AUTH_SOCK": "/tmp/agent.sock"}
        pt = mock.patch.dict(os.environ, env)
        pt.start()
        self.patches.append(pt)

    KEYS = {"github": "repo", "git": "url", "directory": "path"}

    @staticmethod
    def settings(home):
        return qs.read_json(os.path.join(home, "settings.json"), {}) or {}

    def set_settings(self, home, **kv):
        d = self.settings(home)
        d.update(kv)
        qs.write_json(os.path.join(home, "settings.json"), d)

    def mk(self, home, kind, val, declare=True):
        """Record the marketplace (plugins dir, maybe shared) and, by default, declare it in the account settings."""
        src = {"source": kind, self.KEYS[kind]: val}
        f = os.path.join(home, "plugins", "known_marketplaces.json")
        km = qs.read_json(f, {}) or {}
        km["claude-quota-switch"] = {"source": src}
        qs.write_json(f, km)
        if declare:
            ekm = self.settings(home).get("extraKnownMarketplaces", {})
            ekm["claude-quota-switch"] = {"source": src}
            self.set_settings(home, extraKnownMarketplaces=ekm)

    def put_plugin(self, home, on, enable=None):
        """Install record (plugins dir, maybe shared) and this account's enabledPlugins (default: same as on)."""
        f = os.path.join(home, "plugins", "installed_plugins.json")
        qs.write_json(f, {"version": 2, "plugins": {qs.PLUGIN_ID: [{"scope": "user"}]} if on else {}})
        en = dict(self.settings(home).get("enabledPlugins", {}))
        if (on if enable is None else enable):
            en[qs.PLUGIN_ID] = True
        else:
            en.pop(qs.PLUGIN_ID, None)
        self.set_settings(home, enabledPlugins=en)

    def share_plugins(self):
        shared = os.path.join(self.tmp, "shared-plugins")
        os.makedirs(shared, exist_ok=True)
        for h in self.homes():
            shutil.rmtree(os.path.join(h, "plugins"), ignore_errors=True)
            os.symlink(shared, os.path.join(h, "plugins"))

    def fake_run(self, cmd, timeout, env=None, cwd=None):
        """Measured 12-15 CLI semantics (plan Stage 3 and Fix-plan 1), shared or own plugins dir."""
        home = env["CLAUDE_CONFIG_DIR"]
        verb = " ".join(cmd[2:4]) if cmd[2] == "marketplace" else cmd[2]
        self.calls.append((home, verb, cmd, timeout, env))
        rc = self.rc_fail.get((home, verb), 0)
        if rc != 0:
            return rc, "", "boom"
        kmf = os.path.join(home, "plugins", "known_marketplaces.json")
        km = qs.read_json(kmf, {}) or {}
        st = self.settings(home)
        en, ekm = dict(st.get("enabledPlugins", {})), dict(st.get("extraKnownMarketplaces", {}))
        if verb == "marketplace add":
            kind = qs.plugin_source(self.cur)[0] if qs.plugin_source(self.cur) else "directory"
            self.mk(home, kind, cmd[4])
        elif verb == "marketplace remove":
            if "claude-quota-switch" not in km:
                return 1, "", "not found"
            km.pop("claude-quota-switch")
            qs.write_json(kmf, km)
            ekm.pop("claude-quota-switch", None)
            en.pop(qs.PLUGIN_ID, None)
            self.set_settings(home, enabledPlugins=en, extraKnownMarketplaces=ekm)
        elif verb == "install":
            if "claude-quota-switch" not in km:
                return 1, "", "no marketplace"
            self.put_plugin(home, True)
        elif verb == "update":
            if not qs.installed(home):
                return 1, "", "not installed"
        elif verb == "uninstall":
            if not qs.installed(home):
                return 1, "", "not installed in user scope"
            self.put_plugin(home, False)
        elif verb == "disable":
            en[qs.PLUGIN_ID] = False
            self.set_settings(home, enabledPlugins=en)
        return 0, "", ""

    def homes(self):
        return list(self.w.homes.values())

    def logtext(self):
        with open(qs.p("log.ndjson")) as fh:
            return fh.read()

    def test_install_everywhere_with_clean_env(self):
        h0 = self.homes()[0]
        self.mk(h0, "github", self.repo)
        self.put_plugin(h0, True)
        lines = qs.sync_accounts(self.cfg)
        self.assertEqual(len(lines), len(self.homes()))
        self.assertTrue(lines[0].endswith("최신으로 맞춤"))
        self.assertTrue(all(x.endswith("설치함") for x in lines[1:]))
        self.assertTrue(all(qs.has_plugin(h) for h in self.homes()))
        for home, verb, cmd, timeout, env in self.calls:
            self.assertEqual((env["CLAUDE_CONFIG_DIR"], timeout, cmd[0]), (home, 180, "/u/.local/bin/claude"))
            self.assertFalse([k for k in env if k.startswith(("CLAUDE_CODE", "ORCA_")) or k in ("CLAUDECODE", "CLAUDE_X", "CLAUDE_PID")])
            self.assertEqual(env["SSH_AUTH_SOCK"], "/tmp/agent.sock")
        add = [c for c in self.calls if c[1] == "marketplace add"][0][2]
        self.assertEqual(add[4], self.repo)
        out = "\n".join(lines) + self.logtext()
        for e in EMAILS.values():
            self.assertNotIn(e, out)
        self.assertNotIn(self.repo, out)
        self.assertEqual(qs.read_json(qs.p("accounts.json"), {})["seen"], sorted(self.w.homes))

    def test_skips(self):
        with mock.patch.object(qs, "Orca", lambda cfg: types.SimpleNamespace(accounts=lambda: None)):
            self.assertIn("Orca 계정 목록", qs.sync_accounts(self.cfg)[0])
        with mock.patch.object(qs, "check_claude_bin", lambda *a, **k: None):
            self.assertIn("claude 실행 파일", qs.sync_accounts(self.cfg)[0])
        os.unlink(os.path.join(self.cur, "plugins", "known_marketplaces.json"))
        self.assertIn("출처 기록이 없어", qs.sync_accounts(self.cfg)[0])
        self.assertEqual(self.calls, [])

    def test_one_failing_account_does_not_stop_others(self):
        h = self.homes()
        self.rc_fail[(h[0], "install")] = 1
        self.rc_fail[(h[1], "marketplace add")] = None   # timeout
        lines = qs.sync_accounts(self.cfg)
        self.assertTrue(lines[0].endswith("실패(install)"))
        self.assertTrue(lines[1].endswith("실패(marketplace)"))
        self.assertTrue(all(x.endswith("설치함") for x in lines[2:]))

    def test_other_source_is_replaced(self):
        h = self.homes()
        self.mk(h[0], "github", "someone/else")
        self.put_plugin(h[0], True)
        lines = qs.sync_accounts(self.cfg)
        verbs = [c[1] for c in self.calls if c[0] == h[0]]
        self.assertEqual(verbs[:2], ["marketplace remove", "marketplace add"])
        self.assertEqual(lines[0].split(": ", 1)[1], "출처 바꿈 · 설치함")
        self.assertEqual(qs.plugin_source(h[0]), ("github", self.repo))
        self.assertNotIn("someone/else", "\n".join(lines) + self.logtext())

    def test_same_string_other_kind_is_replaced(self):
        d = os.path.join(self.tmp, "mkt")
        os.makedirs(d)
        self.mk(self.cur, "directory", d)
        h = self.homes()
        self.mk(h[0], "git", os.path.realpath(d))
        qs.sync_accounts(self.cfg)
        self.assertEqual([c[1] for c in self.calls if c[0] == h[0]][:2], ["marketplace remove", "marketplace add"])
        self.assertEqual(qs.plugin_source(h[0]), ("directory", os.path.realpath(d)))
        self.assertNotIn("marketplace update", [c[1] for c in self.calls])  # directory sources load in place

    def test_source_replace_failure_stops_that_account(self):
        h = self.homes()
        self.mk(h[0], "github", "someone/else")
        self.rc_fail[(h[0], "marketplace remove")] = 1
        lines = qs.sync_accounts(self.cfg)
        self.assertTrue(lines[0].endswith("실패(source-replace)"))
        self.assertEqual([c[1] for c in self.calls if c[0] == h[0]], ["marketplace remove"])

    def test_uninstall_everywhere_truthful(self):
        h = self.homes()
        for x in h:
            self.mk(x, "github", self.repo)
            self.put_plugin(x, True)
        self.put_plugin(h[1], False)
        os.unlink(os.path.join(h[1], "plugins", "known_marketplaces.json"))
        self.set_settings(h[1], extraKnownMarketplaces={})
        self.rc_fail[(h[0], "uninstall")] = 1
        self.rc_fail[(h[2], "marketplace remove")] = None
        lines = qs.sync_accounts(self.cfg, remove=True)
        self.assertTrue(lines[0].endswith("플러그인 실패 · 출처 지움"))
        self.assertTrue(lines[1].endswith("플러그인 없음 · 출처 없음"))
        self.assertTrue(lines[2].endswith("플러그인 지움 · 출처 실패"))
        self.assertIn("marketplace remove", [c[1] for c in self.calls if c[0] == h[0]])

    def test_shared_dir_install_enables_every_account(self):
        self.share_plugins()
        h = self.homes()
        self.mk(h[0], "github", self.repo)
        self.put_plugin(h[0], True)          # shared record now exists; h[1], h[2] not enabled
        self.assertFalse(qs.has_plugin(h[1]))
        lines = qs.sync_accounts(self.cfg)
        self.assertTrue(lines[0].endswith("최신으로 맞춤"))
        self.assertTrue(all(x.endswith("설치함") for x in lines[1:]), lines)
        self.assertTrue(all(qs.has_plugin(x) and qs.declared(x) == ("github", self.repo) for x in h))
        self.assertEqual([c[1] for c in self.calls if c[0] == h[1]][-1], "install")

    def test_shared_dir_remove_clears_every_account(self):
        self.share_plugins()
        h = self.homes()
        for x in h:
            self.mk(x, "github", self.repo)
            self.put_plugin(x, True)
        lines = qs.sync_accounts(self.cfg, remove=True)
        self.assertEqual([x.split(": ", 1)[1] for x in lines], ["플러그인 지움 · 출처 지움"] * len(h))
        for x in h:
            self.assertFalse(qs.enabled(x))
            self.assertIsNone(qs.declared(x))
        self.assertIn("disable", [c[1] for c in self.calls if c[0] == h[1]])
        self.assertEqual([c[1] for c in self.calls if c[0] == h[1]][-2:], ["marketplace add", "marketplace remove"])

    def test_install_reports_not_enabled(self):
        real = self.fake_run

        def no_enable(cmd, timeout, env=None, cwd=None):
            rc = real(cmd, timeout, env, cwd)
            if cmd[2] == "install":
                self.put_plugin(env["CLAUDE_CONFIG_DIR"], True, enable=False)
            return rc
        with mock.patch.object(qs, "run", no_enable):
            lines = qs.sync_accounts(self.cfg)
        self.assertTrue(all(x.endswith("실패(not-enabled)") for x in lines))

    def test_notice_counts_disabled_account_as_missing(self):
        ids = sorted(self.w.homes)
        for a in ids:
            self.put_plugin(self.w.homes[a], True, enable=False)
        qs.write_json(qs.p("accounts.json"), {"seen": []})
        self.tick()
        self.assertEqual(len(self.w.notes), len(ids))

    def test_install_and_uninstall_commands_call_sync(self):
        seen = []
        with mock.patch.object(qs, "sync_accounts", lambda cfg, remove=False: seen.append(remove) or ["x"]), \
                mock.patch.object(qs, "run", lambda *a, **k: (0, "", "")), redirect_stdout(io.StringIO()):
            qs.cmd_uninstall(types.SimpleNamespace(purge=False), self.cfg)
        self.assertEqual(seen, [True])

    def tick(self):
        t = qs.Tick(dict(self.cfg), dry=False)
        t.accts = t.orca.accounts()
        t.account_notice()

    def test_notice_once_for_new_account_without_plugin(self):
        ids = sorted(self.w.homes)
        self.tick()  # no file yet: silent init
        self.assertEqual(self.w.notes, [])
        qs.write_json(qs.p("accounts.json"), {"seen": ids[:1]})
        self.put_plugin(self.w.homes[ids[1]], True)
        self.tick()
        self.assertEqual(len(self.w.notes), len(ids) - 2)
        self.assertNotIn(s8 := ids[1][:8], " ".join(self.w.notes))
        self.tick()
        self.assertEqual(len(self.w.notes), len(ids) - 2)
        self.assertEqual(qs.read_json(qs.p("accounts.json"), {})["seen"], ids)
        for e in EMAILS.values():
            self.assertNotIn(e, " ".join(self.w.notes))

    def test_notice_off_when_auto_watch_off(self):
        qs.write_json(qs.p("accounts.json"), {"seen": []})
        t = qs.Tick(dict(self.cfg, auto_watch=False), dry=False)
        t.accts = t.orca.accounts()
        t.account_notice()
        self.assertEqual(self.w.notes, [])

    def test_version_matches_manifest(self):
        with open(os.path.join(ROOT, "plugins/quota-switch/.claude-plugin/plugin.json")) as fh:
            self.assertEqual(json.load(fh)["version"], qs.VERSION)


class TestResolveOrder(unittest.TestCase):
    def test_prefix_ambiguous_unknown_and_duplicates(self):
        ids = ["abc11111-x", "abc22222-y", "xyz33333-z"]
        self.assertEqual(qs.resolve_order(["abc", "xyz3", "nope", "", 7, "xyz33333-z"], ids),
                         ["xyz33333-z", "abc11111-x", "abc22222-y"])
        self.assertEqual(qs.resolve_order(None, ids), ids)


class TestOrderLines(unittest.TestCase):
    def test_shows_applied_order_and_ignored_values(self):
        ids = ["abc11111-x", "abc22222-y", "xyz33333-z"]
        lines = qs.order_lines(["xyz33333", "abc", "nope", "xyz3"], ids)
        self.assertEqual(lines[0], "전환 순서(지금 계정 다음부터 돌아감): xyz33333 → abc11111 → abc22222")
        self.assertEqual(lines[1], "  무시한 order 값: 'abc', 'nope', 'xyz3' · 맞는 계정이 없음 · 여러 계정에 맞음 · 중복 중 하나")

    def test_names_shown_next_to_prefix(self):
        ids = ["abc11111-x", "xyz33333-z"]
        self.assertEqual(qs.order_lines(["xyz33333"], ids, {"xyz33333-z": "z@example.invalid", "abc11111-x": ""})[0],
                         "전환 순서(지금 계정 다음부터 돌아감): xyz33333(z@example.invalid) → abc11111")

    def test_empty_order_says_orca_list(self):
        self.assertEqual(qs.order_lines([], ["abc11111-x"]),
                         ["전환 순서(지금 계정 다음부터 돌아감): abc11111 · order 비어 있어 Orca 목록 순서"])


class TestPluginSource(unittest.TestCase):
    def test_kinds(self):
        tmp = tempfile.mkdtemp()
        try:
            os.makedirs(tmp + "/plugins")
            f = tmp + "/plugins/known_marketplaces.json"
            for src, want in (({"source": "github", "repo": "o/r"}, ("github", "o/r")),
                              ({"source": "git", "url": "https://h/x.git"}, ("git", "https://h/x.git")),
                              ({"source": "directory", "path": tmp}, ("directory", os.path.realpath(tmp))),
                              ({"source": "npm", "package": "x"}, None), ({"source": "github"}, None)):
                with open(f, "w") as fh:
                    json.dump({"claude-quota-switch": {"source": src}}, fh)
                self.assertEqual(qs.plugin_source(tmp), want)
            os.unlink(f)
            self.assertIsNone(qs.plugin_source(tmp))
        finally:
            shutil.rmtree(tmp)
