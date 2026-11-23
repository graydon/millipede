#!/usr/bin/env bash
# Runs the HTTP/1.1 server of Examples/Httpd on a corpus of request streams, for x64 and arm64,
# each natively on a host of its architecture and under qemu elsewhere, and compares its output,
# its access log and its exit status byte for byte with a reference written here in Python,
# independently of the Lean specification.
# Building Examples.Httpd.Main writes the unit file .lake/httpd.mpu with `#mp_emit`, and `mpc`
# compiles it for both targets into .lake/httpd-x64 and .lake/httpd-a64.
#
# The server reads requests on descriptor 0, writes responses on descriptor 1 and one log line per
# request on descriptor 2, and exits with 0 when the peer closes or a response closes the
# connection. The corpus has requests written by hand (each status the server gives, keep-alive
# and Connection: close, HTTP/1.0, bodies, pipelined requests, oversized and malformed requests)
# and request streams generated from fixed seeds. Every stream is run twice on each target: once
# from a file, and once through a pipe that a feeder fills in small pieces with pauses between
# them, so that requests arrive split across reads.
#
# `--selftest` runs the binaries against four wrong references, which accept a target of 65 bytes,
# compare header names with their case, ignore `Connection: close`, or put a space too many in
# the log line, and requires each of them to disagree with both binaries on some stream.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/host.sh
mode="${1:-}"
lake build mpc Examples.Httpd.Main >/dev/null
if [ ! -f .lake/httpd.mpu ]; then lake env lean Examples/Httpd/Main.lean >/dev/null; fi
MPC=.lake/build/bin/mpc
"$MPC" .lake/httpd.mpu -o .lake/httpd-x64 >/dev/null
"$MPC" --target arm64-linux .lake/httpd.mpu -o .lake/httpd-a64 >/dev/null
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/ref.py" <<'EOF'
import sys
# Reference for the server of Examples/Httpd: reads the whole input, writes the responses to the
# file argv[2], the log to argv[3], and prints the exit status. argv[4] names a seeded bug.
data = open(sys.argv[1], "rb").read()
mut = sys.argv[4] if len(sys.argv) > 4 else ""
CAP, MAXT = 1024, (65 if mut == "maxtarget" else 64)
TSPECIAL = b"!#$%&'*+-.^_`|~"
def tchar(c): return chr(c).isascii() and (chr(c).isalnum() or c in TSPECIAL)
def vchar(c): return 33 <= c <= 126
def fchar(c): return c == 9 or 32 <= c <= 126 or c >= 128
def ows(c): return c in (32, 9)
def digit(c): return 48 <= c <= 57
def lower(bs): return bs if mut == "nocase" else bytes(c + 32 if 65 <= c <= 90 else c for c in bs)
def first(b, lo, p):
    for k in range(lo, len(b)):
        if p(b[k]): return k
    return max(lo, len(b))
def req_line(l):
    i = first(l, 0, lambda c: c == 32)
    j = first(l, i + 1, lambda c: c == 32)
    m, t, v = l[:i], l[:j][i + 1:], l[j + 1:]
    if len(l) <= j: return 400
    if not m or not all(tchar(c) for c in m): return 400
    if not t or t[0] != 47 or not all(vchar(c) for c in t): return 400
    if not (len(v) == 8 and v[:5] == b"HTTP/" and digit(v[5]) and v[6] == 46 and digit(v[7])): return 400
    if MAXT < len(t): return 414
    if v[5] != 49 or v[7] > 49: return 505
    meth = {b"GET": "GET", b"HEAD": "HEAD", b"POST": "POST"}.get(m)
    if meth is None: return 501
    return (meth, t, v[7] - 48)
def is_word(val, w):
    return len(w) <= len(val) and lower(val[:len(w)]) == w and all(ows(c) for c in val[len(w):])
def hdr_line(h, l):
    c = first(l, 0, lambda x: x == 58)
    if len(l) <= c or c == 0: return 400
    if not all(tchar(x) for x in l[:c]): return 400
    if not all(fchar(x) for x in l[c + 1:]): return 400
    name = lower(l[:c])
    v = first(l, c + 1, lambda x: not ows(x))
    val = l[v:]
    if name == b"host": h["host"] = True
    elif name == b"content-length":
        d = first(l, v, lambda x: not digit(x))
        if d == v or not all(ows(x) for x in l[d:]) or h["cl"] is not None: return 400
        if d - v > 9: return 413
        h["cl"] = int(l[v:d])
    elif name == b"connection":
        if is_word(val, b"close"): h["close"] = mut != "noclose"
        elif is_word(val, b"keep-alive"): h["keep"] = True
    return None
def hdrs(b):
    h = {"host": False, "cl": None, "close": False, "keep": False}
    for _ in range(CAP):
        i = first(b, 0, lambda c: c == 13)
        if len(b) <= i + 1 or b[i + 1] != 10: return 400
        if i == 0: return h
        e = hdr_line(h, b[:i])
        if e is not None: return e
        b = b[i + 2:]
    return 400
REASON = {200: b"OK", 400: b"Bad Request", 404: b"Not Found", 405: b"Method Not Allowed",
          413: b"Content Too Large", 414: b"URI Too Long", 431: b"Request Header Fields Too Large",
          501: b"Not Implemented", 505: b"HTTP Version Not Supported"}
INDEX = (b"<!doctype html>\n<html><head><title>millipede</title></head>\n"
         b"<body><p>Hello from a server written in Millipede.</p></body></html>\n")
RES = {b"/": (b"text/html", INDEX), b"/index.html": (b"text/html", INDEX),
       b"/hello.txt": (b"text/plain", b"Hello, world!\n"),
       b"/style.css": (b"text/css", b"body { font-family: sans-serif; }\n")}
def response(code, ct, body, head, close):
    r = b"HTTP/1.1 %d " % code + REASON[code] + b"\r\n"
    if ct: r += b"Content-Type: " + ct + b"\r\n"
    r += b"Content-Length: %d\r\n" % len(body)
    if code == 405: r += b"Allow: GET, HEAD\r\n"
    if close: r += b"Connection: close\r\n"
    return r + b"\r\n" + (b"" if head else body)
def log_line(k, m, code, n):
    sep = b"  " if mut == "logspace" else b" "
    return b"%d" % k + sep + (m or "-").encode() + b" %d %d\n" % (code, n)
def serve(n, rl):
    meth, t, _ = rl
    p = t[:first(t, 0, lambda c: c == 63)]
    if p == b"/count":
        return (405, b"", b"") if meth == "POST" else (200, b"text/plain", b"%d\n" % (n + 1))
    if p in RES:
        return (405, b"", b"") if meth == "POST" else (200,) + RES[p]
    return (404, b"", b"")
def refuse(n, m, code): return (response(code, b"", b"", False, True), log_line(n + 1, m, code, 0), 0, True)
def answer(n, B):
    e = B.find(b"\r\n\r\n")
    if e < 0: return refuse(n, None, 431) if CAP <= len(B) else None
    le = first(B, 0, lambda c: c == 13)
    rl = req_line(B[:le]) if le + 1 < len(B) and B[le + 1] == 10 else 400
    if isinstance(rl, int): return refuse(n, None, rl)
    h = hdrs(B[:e + 4][le + 2:])
    if isinstance(h, int): return refuse(n, rl[0], h)
    used = e + 4 + (h["cl"] or 0)
    if rl[2] == 1 and not h["host"]: return refuse(n, rl[0], 400)
    if CAP < used: return refuse(n, rl[0], 413)
    if len(B) < used: return None
    close = h["close"] or (rl[2] == 0 and not h["keep"])
    code, ct, body = serve(n, rl)
    head = rl[0] == "HEAD"
    return (response(code, ct, body, head, close), log_line(n + 1, rl[0], code, 0 if head else len(body)),
            used, close)
out, log, pos, n = bytearray(), bytearray(), 0, 0
while True:
    a = answer(n, data[pos:pos + CAP])
    if a is None: break
    resp, line, used, close = a
    out += resp; log += line; n += 1
    if close: break
    pos += used
open(sys.argv[2], "wb").write(bytes(out))
open(sys.argv[3], "wb").write(bytes(log))
print(0)
EOF

cat > "$tmp/feed.py" <<'EOF'
import os, sys, time, random
# Writes the file argv[1] to standard output in pieces of 1 to 40 bytes with short pauses, and
# stops quietly when the server has closed its end.
data = open(sys.argv[1], "rb").read()
rnd = random.Random(len(data))
out = sys.stdout.buffer
i = 0
try:
    while i < len(data):
        k = rnd.randrange(1, 41)
        out.write(data[i:i + k]); out.flush()
        i += k
        time.sleep(0.002)
except BrokenPipeError:
    os._exit(0)
EOF

cat > "$tmp/gen.py" <<'EOF'
import random, sys
# A stream of requests from a fixed seed: valid requests over the resources and a few bad paths,
# with random header case, whitespace and bodies, sometimes ending in a malformed request.
rnd = random.Random(int(sys.argv[2]))
paths = [b"/", b"/index.html", b"/hello.txt", b"/style.css", b"/count", b"/missing", b"/count?x=1",
         b"/hello.txt?a=b&c"]
out = bytearray()
for _ in range(rnd.randrange(1, 8)):
    m = rnd.choice([b"GET", b"GET", b"HEAD", b"POST"])
    ver = rnd.choice([b"HTTP/1.1", b"HTTP/1.1", b"HTTP/1.0"])
    req = m + b" " + rnd.choice(paths) + b" " + ver + b"\r\n"
    hs = []
    if ver == b"HTTP/1.1" or rnd.random() < 0.5:
        hs.append(rnd.choice([b"Host", b"host", b"HOST"]) + b":" + rnd.choice([b" ", b"", b"\t "]) + b"example")
    if ver == b"HTTP/1.0" and rnd.random() < 0.6:
        hs.append(b"Connection: " + rnd.choice([b"keep-alive", b"Keep-Alive", b"keep-alive  "]))
    if rnd.random() < 0.3:
        hs.append(b"User-Agent: test/" + str(rnd.randrange(100)).encode())
    body = b""
    if m == b"POST" or rnd.random() < 0.1:
        body = bytes(rnd.randrange(32, 127) for _ in range(rnd.randrange(0, 40)))
        hs.append(b"Content-Length: " + str(len(body)).encode())
    rnd.shuffle(hs)
    out += req + b"".join(h + b"\r\n" for h in hs) + b"\r\n" + body
end = rnd.randrange(8)
if end == 1: out += b"GET /hello.txt HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"
elif end == 2: out += b"GET /x" + b"y" * 70 + b" HTTP/1.1\r\nHost: a\r\n\r\n"
elif end == 3: out += b"GET / HTTP/1.1\r\nHost a\r\n\r\n"
elif end == 4: out = out[:rnd.randrange(len(out) + 1)]
elif end == 5: out += b"GET / HTTP/1.1\r\nHost: a\r\nX: " + b"z" * 1100 + b"\r\n\r\n"
open(sys.argv[1], "wb").write(bytes(out))
EOF

# the corpus written by hand
mk() { printf '%b' "$2" > "$tmp/$1"; }
H='Host: example\r\n'
mk get "GET / HTTP/1.1\r\n${H}\r\n"
mk get-close "GET /hello.txt HTTP/1.1\r\n${H}Connection: close\r\n\r\nGET / HTTP/1.1\r\n${H}\r\n"
mk head "HEAD /style.css HTTP/1.1\r\n${H}\r\n"
mk post "POST /count HTTP/1.1\r\n${H}Content-Length: 5\r\n\r\nhelloGET /count HTTP/1.1\r\n${H}\r\n"
mk post-split "POST / HTTP/1.1\r\n${H}Content-Length: 12\r\n\r\nabc"
mk notfound "GET /nothing HTTP/1.1\r\n${H}\r\n"
mk query "GET /count?a=b HTTP/1.1\r\n${H}\r\nGET /count HTTP/1.1\r\n${H}\r\nGET /count HTTP/1.1\r\n${H}\r\n"
mk pipelined "GET / HTTP/1.1\r\n${H}\r\nHEAD /hello.txt HTTP/1.1\r\n${H}\r\nGET /style.css HTTP/1.1\r\n${H}\r\nGET /index.html HTTP/1.1\r\n${H}Connection: close\r\n\r\n"
mk http10 "GET / HTTP/1.0\r\n\r\nGET /hello.txt HTTP/1.0\r\n\r\n"
mk http10-keep "GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /hello.txt HTTP/1.0\r\nconnection:Keep-Alive \r\n\r\nGET /count HTTP/1.0\r\n\r\n"
mk case "GET /hello.txt HTTP/1.1\r\nHOST:example\r\nCONTENT-LENGTH:   0  \r\nConnection:\tCLOSE\t\r\n\r\n"
mk no-host "GET / HTTP/1.1\r\n\r\n"
mk bad-method "G(T / HTTP/1.1\r\n${H}\r\n"
mk unknown-method "BREW /pot HTTP/1.1\r\n${H}\r\n"
mk put "PUT / HTTP/1.1\r\n${H}\r\n"
mk bad-version "GET / HTTP/2.0\r\n${H}\r\n"
mk bad-version2 "GET / HTTP/1.2\r\n${H}\r\n"
mk bad-version3 "GET / HTTP/1.x\r\n${H}\r\n"
mk no-version "GET /\r\n${H}\r\n"
mk two-spaces "GET  / HTTP/1.1\r\n${H}\r\n"
mk no-slash "GET index.html HTTP/1.1\r\n${H}\r\n"
mk bare-lf "GET / HTTP/1.1\n${H}\r\n\r\n"
mk bare-cr "GET / HTTP/1.1\r\nHost: a\rb\r\n\r\n"
mk no-colon "GET / HTTP/1.1\r\nHost example\r\n\r\n"
mk empty-name "GET / HTTP/1.1\r\n: x\r\n${H}\r\n"
mk space-name "GET / HTTP/1.1\r\nHost : x\r\n\r\n"
mk folded "GET / HTTP/1.1\r\n${H} folded\r\n\r\n"
mk ctl-value "GET / HTTP/1.1\r\nX: a\001b\r\n${H}\r\n"
mk cl-twice "POST / HTTP/1.1\r\n${H}Content-Length: 1\r\nContent-Length: 1\r\n\r\nab"
mk cl-letters "POST / HTTP/1.1\r\n${H}Content-Length: 1a\r\n\r\nab"
mk cl-empty "POST / HTTP/1.1\r\n${H}Content-Length: \r\n\r\n"
mk cl-huge "POST / HTTP/1.1\r\n${H}Content-Length: 1234567890\r\n\r\n"
mk cl-big "POST / HTTP/1.1\r\n${H}Content-Length: 2000\r\n\r\n"
mk cl-fits "POST /count HTTP/1.1\r\n${H}Content-Length: 900\r\n\r\n$(printf 'x%.0s' $(seq 1 900))"
mk long-target "GET /$(printf 'a%.0s' $(seq 1 64)) HTTP/1.1\r\n${H}\r\n"
mk max-target "GET /$(printf 'a%.0s' $(seq 1 63)) HTTP/1.1\r\n${H}\r\n"
mk big-headers "GET / HTTP/1.1\r\n${H}X: $(printf 'y%.0s' $(seq 1 1100))\r\n\r\n"
mk big-line "GET /$(printf 'b%.0s' $(seq 1 1100)) HTTP/1.1\r\n${H}\r\n"
mk just-fits "GET / HTTP/1.1\r\n${H}X: $(printf 'y%.0s' $(seq 1 983))\r\n\r\n"
mk eof-mid "GET / HTTP/1.1\r\nHo"
mk empty ""
mk garbage "$(printf '\\x%02x' $(seq 128 200))\r\n\r\n"
inputs="get get-close head post post-split notfound query pipelined http10 http10-keep case no-host
  bad-method unknown-method put bad-version bad-version2 bad-version3 no-version two-spaces no-slash
  bare-lf bare-cr no-colon empty-name space-name folded ctl-value cl-twice cl-letters cl-empty cl-huge
  cl-big cl-fits long-target max-target big-headers big-line just-fits eof-mid empty garbage"
for i in $(seq 1 40); do python3 "$tmp/gen.py" "$tmp/gen$i" "$i"; inputs="$inputs gen$i"; done

run() {  # run <x64|a64> <input> <file|pipe> <reference flag>; prints a line and returns 1 on a mismatch
  local img="$1" in="$2" how="$3" flag="$4" want rc=0 cmd
  want="$(python3 "$tmp/ref.py" "$tmp/$in" "$tmp/$in.want" "$tmp/$in.wantlog" $flag)"
  # shellcheck disable=SC2206
  if [ "$img" = x64 ]; then cmd=($RUN_X64 .lake/httpd-x64); else cmd=($RUN_A64 .lake/httpd-a64); fi
  if [ "$how" = file ]; then "${cmd[@]}" < "$tmp/$in" > "$tmp/$in.got" 2> "$tmp/$in.gotlog" || rc=$?
  else
    set +e
    python3 "$tmp/feed.py" "$tmp/$in" | "${cmd[@]}" > "$tmp/$in.got" 2> "$tmp/$in.gotlog"
    rc="${PIPESTATUS[1]}"
    set -e
  fi
  if [ "$rc" != "$want" ]; then echo "httpd-check: $img $how < $in: exit $rc, expected $want"; return 1; fi
  if ! cmp -s "$tmp/$in.got" "$tmp/$in.want"; then echo "httpd-check: $img $how < $in: wrong output"; return 1; fi
  if ! cmp -s "$tmp/$in.gotlog" "$tmp/$in.wantlog"; then echo "httpd-check: $img $how < $in: wrong log"; return 1; fi
}

if [ "$mode" = --selftest ]; then
  fail=0
  for flag in maxtarget nocase noclose logspace; do
    for img in x64 a64; do
      caught=0
      for in in $inputs; do
        if ! run "$img" "$in" file "$flag" >/dev/null; then caught=1; break; fi
      done
      if [ "$caught" = 0 ]; then echo "httpd-check selftest: the wrong reference '$flag' agrees with $img"; fail=1; fi
    done
  done
  [ "$fail" = 0 ] && echo "httpd-check selftest: every wrong reference disagrees with both binaries"
  exit "$fail"
fi

fail=0; n=0
for img in x64 a64; do
  for how in file pipe; do
    for in in $inputs; do run "$img" "$in" "$how" "" || fail=1; n=$((n + 1)); done
  done
done
[ "$fail" = 0 ] && echo "httpd-check: $n runs agree with the reference"
exit "$fail"
