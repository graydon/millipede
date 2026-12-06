"""leanq host: one lean-lsp-mcp server per worktree, kept warm behind a Unix socket.

Started in the background by `scripts/agent/leanq` on first use; not run by hand. It runs lean-lsp-mcp
as a child over stdio with LEAN_PROJECT_PATH set to the worktree root, keeps the MCP session
open so the Lean server stays loaded and incremental, and answers one JSON request per line on
`<root>/.lake/leanq-host.sock`:  {"tool": "lean_goal", "args": {...}}  ->
{"ok": bool, "text": str, "structured": object|null}.

The host exits after LEANQ_HOST_IDLE seconds (default 1200) without a request, and as soon as
the worktree directory is gone (checked every LEANQ_HOST_CHECK seconds, default 60). On exit it
terminates its child and every process below it, and only those.
"""
import asyncio
import fcntl
import json
import os
import signal
import sys
import time

import psutil
from mcp import ClientSession
from mcp.client.stdio import StdioServerParameters, stdio_client

ROOT = os.path.realpath(sys.argv[1])
SOCK = os.path.join(ROOT, ".lake", "leanq-host.sock")
LOCK = os.path.join(ROOT, ".lake", "leanq-host.lock")
IDLE = float(os.environ.get("LEANQ_HOST_IDLE", "1200"))
CHECK = float(os.environ.get("LEANQ_HOST_CHECK", "60"))
DISABLED = "lean_leansearch,lean_loogle,lean_leanfinder,lean_hammer_premise"

last_request = time.monotonic()
ready = asyncio.Event()
stop = asyncio.Event()
session: ClientSession | None = None
startup_error: str | None = None


def log(msg):
    print(time.strftime("%H:%M:%S"), msg, file=sys.stderr, flush=True)


def kill_descendants():
    """Terminate every descendant of this process, deepest first; nothing else."""
    me = psutil.Process()
    kids = me.children(recursive=True)
    for p in reversed(kids):
        try:
            p.terminate()
        except psutil.Error:
            pass
    _, alive = psutil.wait_procs(kids, timeout=3)
    for p in alive:
        try:
            p.kill()
        except psutil.Error:
            pass
    psutil.wait_procs(alive, timeout=3)


async def handle(reader, writer):
    global last_request
    try:
        line = await reader.readline()
        if not line:
            return
        last_request = time.monotonic()
        req = json.loads(line)
        if req.get("tool") == "__ping__":
            resp = {"ok": True, "text": "pong", "structured": None}
        elif req.get("tool") == "__quit__":
            resp = {"ok": True, "text": "bye", "structured": None}
            stop.set()
        else:
            await ready.wait()
            if session is None:
                resp = {"ok": False, "text": f"host could not start lean-lsp-mcp: {startup_error}",
                        "structured": None}
            else:
                try:
                    r = await session.call_tool(req["tool"], req.get("args") or {})
                    text = "\n".join(getattr(c, "text", "") for c in r.content)
                    resp = {"ok": not r.is_error, "text": text,
                            "structured": getattr(r, "structured_content", None)}
                except Exception as e:  # a failed call must not kill the host
                    resp = {"ok": False, "text": f"{type(e).__name__}: {e}", "structured": None}
        last_request = time.monotonic()
        writer.write((json.dumps(resp) + "\n").encode())
        await writer.drain()
    except Exception as e:
        log(f"request failed: {e!r}")
    finally:
        writer.close()


async def watchdog():
    while not stop.is_set():
        try:
            await asyncio.wait_for(stop.wait(), CHECK)
        except asyncio.TimeoutError:
            pass
        if not os.path.isdir(ROOT):
            log("worktree gone; exiting")
            stop.set()
        elif time.monotonic() - last_request > IDLE:
            log("idle; exiting")
            stop.set()


async def main():
    global session, startup_error
    os.makedirs(os.path.dirname(SOCK), exist_ok=True)
    lock = open(LOCK, "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        return  # another host owns this worktree
    try:
        os.unlink(SOCK)
    except FileNotFoundError:
        pass
    os.chdir(os.path.dirname(SOCK))  # a relative name stays under the 108-byte socket path limit
    server = await asyncio.start_unix_server(handle, path=os.path.basename(SOCK))
    os.chdir(ROOT)
    loop = asyncio.get_running_loop()
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        loop.add_signal_handler(s, stop.set)
    wd = asyncio.create_task(watchdog())
    params = StdioServerParameters(
        command=sys.executable, args=["-m", "lean_lsp_mcp"], cwd=ROOT,
        env={"LEAN_PROJECT_PATH": ROOT, "LEAN_MCP_DISABLED_TOOLS": DISABLED,
             "PATH": os.environ.get("PATH", "")})
    try:
        async with stdio_client(params, errlog=sys.stderr) as (r, w):
            async with ClientSession(r, w) as s:
                await s.initialize()
                session = s
                ready.set()
                log(f"ready, root {ROOT}")
                await stop.wait()
    except Exception as e:
        startup_error = f"{type(e).__name__}: {e}"
        log(startup_error)
        ready.set()
        await asyncio.sleep(0.5)  # let waiting requests report the error
    finally:
        ready.set()
        server.close()
        wd.cancel()
        try:
            os.unlink(SOCK)
        except OSError:
            pass
        kill_descendants()
        log("exited")


if __name__ == "__main__":
    asyncio.run(main())
