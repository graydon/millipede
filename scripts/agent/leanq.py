"""leanq: query Lean's language server from the shell (goals, diagnostics, tactic attempts).

Run through the wrapper `scripts/agent/leanq`. Lines are 1-based, as editors and Lean's error
messages show them. Nothing here writes to disk: `try` edits the file only in the server's memory.

Queries go to a host, one per worktree, that runs lean-lsp-mcp and keeps the Lean server loaded,
so a second query on a large file is fast. The first query starts the host in the background;
it exits after 20 idle minutes or when its worktree is deleted. If the host cannot start, the
commands that exist in direct mode (goal, diag, try, hover) start a fresh Lean server per call.

  leanq goal FILE LINE [LINE ...]     goal before and after the tactic on each line
  leanq diag FILE [START END]         errors/warnings/infos (optionally only lines START..END)
  leanq try  FILE LINE TAC [TAC ...]  replace line LINE by each TAC in turn; report the goal
                                      left after it and any messages on that line; TAC may be
                                      a search tactic (exact?, apply?, rw?, simp?, try?)
  leanq hover FILE LINE COL           type/doc of the term at a position (COL 1-based)
  leanq run CODE|-                    run self-contained Lean code (with imports); `-` reads stdin
  leanq search NAME [LIMIT]           declarations in the project and Lean sources whose name matches
  leanq verify FILE THEOREM           axioms THEOREM depends on, and suspicious source patterns
  leanq outline FILE                  imports and declarations with signatures
  leanq refs FILE LINE COL            all references to the symbol at a position
  leanq profile FILE LINE [N]         time the theorem starting at LINE; the N slowest lines
  leanq restart                       stop the host (the next query starts a fresh one); needed
                                      after `lake build` changes what a file imports
  leanq status                        whether the host runs, and its process id
  leanq selftest                      a seeded error must be reported by `diag` (exit 1 if not)

LEANQ_DIRECT=1 skips the host. Host log: .lake/leanq-host.log. Any failure (server, protocol,
unexpected reply) prints the error and exits non-zero, so a crash never looks like a clean file.

The file's imports must already be built (`lake build <Module>` for what it imports).
"""
import contextlib
import io
import json
import logging
import os
import shutil
import socket
import subprocess
import sys
import time
import leanclient

# leanclient's shutdown may leave an unretrieved asyncio future ("Future exception was never
# retrieved ... Language server process exited"), which is noise and not a result.
logging.getLogger("asyncio").setLevel(logging.CRITICAL)

def _root():
    """Git toplevel of the current directory (works from a worktree); else the repo of this script."""
    try:
        return subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True,
                                       stderr=subprocess.DEVNULL).strip()
    except Exception:
        return os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


ROOT = _root()
SEV = {1: "error", 2: "warning", 3: "info", 4: "hint"}


# ---- host mode -------------------------------------------------------------------------------

SOCK_DIR = f"{ROOT}/.lake"
SOCK_NAME = "leanq-host.sock"
START_TIMEOUT = float(os.environ.get("LEANQ_HOST_START_TIMEOUT", "30"))


class HostUnavailable(Exception):
    pass


class ToolError(Exception):
    pass


def _exchange(tool, args, timeout=None):
    """One request to the host; returns its reply dict. Raises HostUnavailable if there is none."""
    s = socket.socket(socket.AF_UNIX)
    cwd = os.getcwd()
    try:
        os.chdir(SOCK_DIR)  # a relative socket name stays under the 108-byte path limit
        try:
            s.connect(SOCK_NAME)
        finally:
            os.chdir(cwd)
        s.settimeout(timeout)
        s.sendall((json.dumps({"tool": tool, "args": args}) + "\n").encode())
        data = b""
        while not data.endswith(b"\n"):
            chunk = s.recv(1 << 16)
            if not chunk:
                break
            data += chunk
    except OSError as e:
        raise HostUnavailable(str(e))
    finally:
        s.close()
    if not data:
        raise HostUnavailable("host closed the connection")
    return json.loads(data)


def _start_host():
    uv = shutil.which("uv") or os.path.expanduser("~/tools/bin/uv")
    os.makedirs(SOCK_DIR, exist_ok=True)
    log = open(f"{SOCK_DIR}/leanq-host.log", "ab")
    here = os.path.dirname(os.path.abspath(__file__))
    cmd = [uv, "run", "-q", "--with", "lean-lsp-mcp", "python", f"{here}/leanq_host.py", ROOT]
    cg_run = f"{here}/cg-run"
    if os.access(cg_run, os.X_OK) and os.access("/run/agent-cgroup/agents", os.W_OK):
        mem = os.environ.get("MILLIPEDE_LEANQ_MEM", "12G")
        cmd = [cg_run, "--name", "leanq", "--mem", mem, "--new", "--", *cmd]
    subprocess.Popen(cmd,
                     stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True,
                     cwd=ROOT)


def host(tool, args):
    """Call a lean-lsp-mcp tool through the host, starting it if needed. Returns its reply."""
    try:
        _exchange("__ping__", {}, 5)
    except HostUnavailable:
        _start_host()
        deadline = time.time() + START_TIMEOUT
        while True:
            try:
                _exchange("__ping__", {}, 5)
                break
            except HostUnavailable as e:
                if time.time() > deadline:
                    raise HostUnavailable(f"host did not start within {START_TIMEOUT:.0f}s: {e}")
                time.sleep(0.3)
    r = _exchange(tool, args)
    if "Imports are out of date" in r["text"]:
        # `lake build` changed what the file imports after the host loaded it: reload once.
        _stop_host()
        r = host_retry(tool, args)
    return r


def host_retry(tool, args):
    _start_host()
    deadline = time.time() + START_TIMEOUT
    while True:
        try:
            _exchange("__ping__", {}, 5)
            return _exchange(tool, args)
        except HostUnavailable:
            if time.time() > deadline:
                raise
            time.sleep(0.3)


def _stop_host():
    try:
        _exchange("__quit__", {}, 5)
    except HostUnavailable:
        return False
    for _ in range(100):  # wait until the socket is gone
        try:
            _exchange("__ping__", {}, 2)
        except HostUnavailable:
            break
        time.sleep(0.1)
    return True


def call(tool, args):
    """Like `host`, but a tool error is an exception; returns the parsed JSON payload."""
    r = host(tool, args)
    if not r["ok"]:
        raise ToolError(r["text"] or "tool failed")
    try:
        return json.loads(r["text"])
    except ValueError:
        return r["text"]


def _goals(gs):
    gs = gs or []
    if not gs:
        return "  no goals"
    return "\n".join("  " + ln for g in gs for ln in str(g).rstrip("\n").split("\n"))


def _diag_line(f, d):
    return f"{f}:{d.get('line', 0)}:{d.get('column', 0)}: {d.get('severity', '?')}: {d.get('message', '')}"


def render(v, indent=0):
    """Plain-text rendering of a JSON payload: `key: value` lines, lists as `- ` items."""
    pad = "  " * indent
    if isinstance(v, dict):
        out = []
        for k, x in v.items():
            if isinstance(x, (dict, list)) and x:
                out.append(f"{pad}{k}:\n{render(x, indent + 1)}")
            else:
                out.append(f"{pad}{k}: " + str(x).replace("\n", "\n" + pad + "  "))
        return "\n".join(out)
    if isinstance(v, list):
        return "\n".join(f"{pad}- " + render(x, indent + 1).lstrip() if isinstance(x, (dict, list))
                         else f"{pad}- " + str(x).replace("\n", "\n" + pad + "  ") for x in v)
    return f"{pad}{v}"


def host_main(argv):
    """The commands through the host. Returns an exit code; raises HostUnavailable to fall back."""
    cmd = argv[1]
    f = argv[2] if len(argv) > 2 else None
    if cmd == "restart":
        print("host stopped" if _stop_host() else "no host was running")
        return 0
    if cmd == "status":
        try:
            _exchange("__ping__", {}, 5)
            print("host running at " + f"{SOCK_DIR}/{SOCK_NAME}")
        except HostUnavailable:
            print("no host running")
        return 0
    if cmd == "run":
        code = sys.stdin.read() if f == "-" else f
        print(render(call("lean_run_code", {"code": code})))
    elif cmd == "search":
        a = {"query": f}
        if len(argv) > 3:
            a["limit"] = int(argv[3])
        print(render(call("lean_local_search", a)))
    elif cmd == "goal":
        for a in argv[3:]:
            r = call("lean_goal", {"file_path": f, "line": int(a)})
            print(f"== {f}:{a}: {str(r.get('line_context', '')).strip()}")
            print(" before:\n" + _goals(r.get("goals_before")))
            print(" after:\n" + _goals(r.get("goals_after")))
    elif cmd == "diag":
        a = {"file_path": f}
        if len(argv) > 3:
            a["start_line"] = int(argv[3])
            a["end_line"] = int(argv[4]) if len(argv) > 4 else int(argv[3])
        items = call("lean_diagnostic_messages", a).get("items", [])
        print("\n".join(_diag_line(f, d) for d in items) if items else "no messages")
    elif cmd == "try":
        n = int(argv[3])
        r = call("lean_multi_attempt", {"file_path": f, "line": n, "snippets": argv[4:]})
        for it in r.get("items", []):
            print(f"== try at {f}:{n}: {it['snippet']}")
            diags = it.get("diagnostics", [])
            if any(d.get("severity") == "error" for d in diags):
                print("  FAILED (the goal below is Lean's error recovery, not a result):")
            print(_goals(it.get("goals")))
            for d in diags:
                print("  " + _diag_line(f, d).replace("\n", "\n  "))
            if not diags:
                print("  (no messages on this line)")
            if it.get("timed_out"):
                print("  timed out")
    elif cmd == "hover":
        r = call("lean_hover_info", {"file_path": f, "line": int(argv[3]), "column": int(argv[4])})
        print(r.get("info") or "(nothing)" if isinstance(r, dict) else r)
    elif cmd == "verify":
        print(render(call("lean_verify", {"file_path": f, "theorem_name": argv[3]})))
    elif cmd == "outline":
        print(render(call("lean_file_outline", {"file_path": f})))
    elif cmd == "refs":
        print(render(call("lean_references", {"file_path": f, "line": int(argv[3]),
                                              "column": int(argv[4])})))
    elif cmd == "profile":
        a = {"file_path": f, "line": int(argv[3])}
        if len(argv) > 4:
            a["top_n"] = int(argv[4])
        print(render(call("lean_profile_proof", a)))
    else:
        print(__doc__)
        return 2
    return 0


def show_goal(g):
    if g is None:
        return "  (no goal information here)"
    goals = g.get("goals", [])
    if not goals:
        return "  no goals"
    return "\n".join("  " + ln for gl in goals for ln in (gl + "\n").split("\n")).rstrip()


def _start(d):
    """Start of a diagnostic: `range`, else `fullRange` (Lean sends either); line 0 if neither."""
    r = d.get("range") or d.get("fullRange") or {}
    return r.get("start", {"line": 0, "character": 0})


def diags(c, f, lo=None, hi=None):
    r = c.get_diagnostics(f)  # whole file: waits for elaboration; filtered below
    items = getattr(r, "diagnostics", r)
    out = []
    for d in items:
        s = _start(d)
        if lo is not None and not (lo <= s["line"] <= (hi if hi is not None else lo)):
            continue
        out.append(f"{f}:{s['line'] + 1}:{s['character'] + 1}: "
                   f"{SEV.get(d.get('severity'), '?')}: {d['message']}")
    return out


def selftest():
    """`diag` on an in-memory file with a seeded error must report it as an error."""
    f = os.environ.get("LEANQ_SELFTEST_FILE") or next(
        (x for x in subprocess.check_output(["git", "ls-files", "*.lean"], cwd=ROOT,
                                            text=True).split() if x), None)
    if f is None:
        print("leanq selftest: no tracked .lean file to test on (set LEANQ_SELFTEST_FILE)")
        return 1
    c = leanclient.LeanLSPClient(ROOT, initial_build=False)
    try:
        c.open_file(f)
        c.update_file_content(f, "theorem leanqSeeded : 1 = 2 := rfl\n")
        errs = [m for m in diags(c, f) if ": error: " in m]
    finally:
        with contextlib.redirect_stderr(io.StringIO()):
            try:
                c.close()
            except Exception:
                pass
    print("leanq selftest: " + ("ok (seeded error reported)" if errs else "FAILED (seeded error not reported)"))
    return 0 if errs else 1


DIRECT_ONLY = ()


def main(argv):
    if len(argv) >= 2 and argv[1] == "selftest":
        return selftest()
    if len(argv) >= 2 and argv[1] in ("restart", "status") and not os.environ.get("LEANQ_DIRECT"):
        return host_main(argv)
    if len(argv) < 3 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return 2
    cmd, f = argv[1], argv[2]
    if cmd not in DIRECT_ONLY and not os.environ.get("LEANQ_DIRECT"):
        try:
            return host_main(argv)
        except HostUnavailable as e:
            print(f"leanq: host unavailable ({e}); using direct mode", file=sys.stderr)
            if cmd not in ("goal", "diag", "try", "hover"):
                print(f"leanq: `{cmd}` needs the host", file=sys.stderr)
                return 1
    c = leanclient.LeanLSPClient(ROOT, initial_build=False)
    try:
        src = open(f"{ROOT}/{f}" if not f.startswith("/") else f).read()
        lines = src.split("\n")
        c.open_file(f)
        if cmd == "goal":
            for a in argv[3:]:
                n = int(a) - 1
                text = lines[n]
                col = len(text) - len(text.lstrip())
                print(f"== {f}:{n + 1}: {text.strip()}")
                print(" before:")
                print(show_goal(c.get_goal(f, n, col)))
                print(" after:")
                print(show_goal(c.get_goal(f, n, len(text))))
        elif cmd == "diag":
            lo = int(argv[3]) - 1 if len(argv) > 3 else None
            hi = int(argv[4]) - 1 if len(argv) > 4 else lo
            out = diags(c, f, lo, hi)
            print("\n".join(out) if out else "no messages")
        elif cmd == "try":
            n = int(argv[3]) - 1
            indent = lines[n][: len(lines[n]) - len(lines[n].lstrip())]
            for tac in argv[4:]:
                new = lines[:n] + [indent + tac] + lines[n + 1:]
                c.update_file_content(f, "\n".join(new))
                print(f"== try at {f}:{n + 1}: {tac}")
                msgs = diags(c, f, n, n)
                errs = [m for m in msgs if ": error: " in m]
                before = c.get_goal(f, n, len(indent))
                after = c.get_goal(f, n, len(indent + tac))
                if before is None and after is None:
                    print("  no goal information here (not a tactic position)")
                elif errs:
                    print("  FAILED (the goal below is Lean's error recovery, not a result):")
                    print(show_goal(after))
                else:
                    print(show_goal(after))
                for m in msgs:
                    print("  " + m.replace("\n", "\n  "))
                if not msgs:
                    print("  (no messages on this line)")
            c.update_file_content(f, src)
        elif cmd == "hover":
            h = c.get_hover(f, int(argv[3]) - 1, int(argv[4]) - 1)
            print(h["contents"]["value"] if h else "(nothing)")
        else:
            print(__doc__)
            return 2
    finally:
        with contextlib.redirect_stderr(io.StringIO()):
            try:
                c.close()
            except Exception:
                pass
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except SystemExit:
        raise
    except ToolError as e:
        print(f"leanq: {e}", file=sys.stderr)
        sys.exit(1)
    except BaseException as e:  # never let a crash look like "no messages"
        import traceback
        traceback.print_exc()
        print(f"leanq: FAILED: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(1)
