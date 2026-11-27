#!/usr/bin/env python3
"""Writes the benchmark inputs of this directory from fixed seeds. The generated files are
committed, so running this script again must change none of them."""
import os
import random
import sys

here = os.path.dirname(os.path.abspath(__file__))


def put(name, data):
    with open(os.path.join(here, name), "wb") as f:
        f.write(data)


# upper: 64 KiB of lower-case words with spaces and a line end every 72 columns
rnd = random.Random(1)
words = [bytes(rnd.randrange(97, 123) for _ in range(rnd.randrange(2, 9))) for _ in range(200)]
txt = bytearray()
col = 0
while len(txt) < 65536:
    w = rnd.choice(words)
    if col + len(w) + 1 > 72:
        txt += b"\n"
        col = 0
    else:
        txt += w + b" "
        col += len(w) + 1
put("upper.in", bytes(txt[:65536]))

# revchunks: 4 KiB of bytes
rnd = random.Random(2)
put("revchunks.in", bytes(rnd.randrange(256) for _ in range(4096)))

# frame: frames len:u8 payload sum:u8, a tenth with a wrong sum, about 3000 bytes in all
rnd = random.Random(3)
fr = bytearray()
while len(fr) < 2960:
    n = rnd.choice([0, 1, 5, 17, 40, 100, 255])
    p = bytes(rnd.randrange(256) for _ in range(n))
    s = sum(p) & 255
    if rnd.random() < 0.1:
        s ^= 1
    fr += bytes([n]) + p + bytes([s])
put("frame.in", bytes(fr))

# kvsrv: requests over a few keys, 256 bytes in all, ending in a whole request
rnd = random.Random(4)
keys = [b"a", b"b", b"c", b"d", b"e", b"0123456789abcdef", b""]
kv = bytearray()
while True:
    op = rnd.choice([1, 1, 2, 2, 2, 3])
    k = rnd.choice(keys)
    r = bytes([rnd.randrange(256), rnd.randrange(256), op, len(k)]) + k
    if op == 2:
        v = bytes(rnd.randrange(256) for _ in range(rnd.randrange(12)))
        r += bytes([0, len(v)]) + v
    if len(kv) + len(r) > 256:
        break
    kv += r
put("kvsrv.in", bytes(kv))
put("kvsrv-bad.in", bytes(kv[:60]) + bytes([0, 1, 1, 17]) + b"x" * 17)

# httpd
HEADERS = [
    b"User-Agent: bench/1.0 (x86_64; Linux)", b"Accept: text/html,application/xhtml+xml,*/*;q=0.8",
    b"Accept-Language: en-US,en;q=0.5", b"Accept-Encoding: gzip, deflate", b"Cache-Control: no-cache",
    b"Pragma: no-cache", b"DNT: 1", b"Upgrade-Insecure-Requests: 1", b"X-Request-Id: 0123456789abcdef",
    b"Referer: http://example.com/a/b?c=d", b"Cookie: a=1; b=2; c=3", b"Origin: http://example.com",
    b"X-Forwarded-For: 10.0.0.1", b"X-Trace:\t tab and spaces  ", b"If-None-Match: \"abcdef\"",
    b"Keep-Alive: 300", b"TE: trailers", b"X-Empty:",
]
req = (b"GET /index.html HTTP/1.1\r\nHost: example.com\r\n" + b"\r\n".join(HEADERS) + b"\r\n\r\n")
three = req + req.replace(b"/index.html", b"/hello.txt") + req.replace(b"/index.html", b"/style.css")
put("httpd-pipelined.in", three)
put("httpd-mixed.in",
    b"GET / HTTP/1.1\r\nHost: a\r\n\r\n"
    b"HEAD /hello.txt HTTP/1.1\r\nhost:b\r\nAccept: */*\r\n\r\n"
    b"POST /count HTTP/1.1\r\nHOST: a\r\nContent-Length: 5\r\n\r\nhello"
    b"GET /count?x=1 HTTP/1.1\r\nHost: a\r\nUser-Agent: t\r\n\r\n"
    b"GET /missing HTTP/1.1\r\nHost: a\r\n\r\n"
    b"POST /index.html HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n"
    b"GET /style.css HTTP/1.0\r\nConnection: keep-alive\r\n\r\n"
    b"GET /hello.txt HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"
    b"GET / HTTP/1.1\r\nHost: never\r\n\r\n")
put("httpd-malformed.in",
    b"GET /hello.txt HTTP/1.1\r\nHost: a\r\n\r\n"
    b"GET /count HTTP/1.1\r\nHost: a\r\n\r\n"
    b"GET / HTTP/1.1\r\nHost a\r\n\r\n"
    b"GET /hello.txt HTTP/1.1\r\nHost: a\r\n\r\n")
# a request that waits for its body, one byte at a time when fed by the slow feeder
put("httpd-slow.in",
    b"GET /hello.txt HTTP/1.1\r\nHost: a\r\nUser-Agent: slow\r\n\r\n"
    b"POST /count HTTP/1.1\r\nHost: a\r\nContent-Length: 12\r\n\r\nabcdefghijkl"
    b"HEAD / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n")
