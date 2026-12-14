"""Write the inputs of the key-value server's corpus into this directory, one file each. A request
is a frame: a big-endian 16-bit length and a body of the opcode, the identifier, the key's length,
the value's length, the key and the value. Run `python3 corpus.py` after changing a case."""
import os


def frame(body):
    return len(body).to_bytes(2, "big") + body


def req(op, ident, key=b"", value=b"", klen=None, vlen=None):
    klen = len(key) if klen is None else klen
    vlen = len(value) if vlen is None else vlen
    return frame(bytes([op]) + ident.to_bytes(4, "big") + klen.to_bytes(2, "big") +
                 vlen.to_bytes(2, "big") + key + value)


def get(i, k):
    return req(1, i, k)


def put(i, k, v):
    return req(2, i, k, v)


def delete(i, k):
    return req(3, i, k)


def stats(i):
    return req(4, i)


def quit_(i):
    return req(5, i)


CASES = {
    "empty": b"",
    "basic": put(1, b"alpha", b"one") + get(2, b"alpha") + get(3, b"beta") + delete(4, b"alpha") +
    get(5, b"alpha") + delete(6, b"alpha") + put(7, b"alpha", b"two") + get(8, b"alpha") +
    stats(9) + quit_(10) + get(11, b"alpha"),
    "malformed": frame(b"") + frame(b"\x01\x00\x00") + req(0, 20, b"k") + req(9, 21, b"k") +
    req(1, 22) + req(1, 23, b"k" * 17) + req(2, 24, b"k", b"v" * 33) +
    req(2, 25, b"k", b"v", vlen=3) + req(1, 26, b"k", b"v") + req(4, 27, b"k") +
    req(5, 28, b"", b"v") + frame(bytes(100)) + frame(bytes(65)) + frame(bytes(64)) +
    put(29, b"k", b"v") + get(30, b"k") + req(2, 0xFFFFFFFF, b"k" * 16, b"w" * 32) +
    get(31, b"k" * 16) + stats(32),
    "evict": b"".join(put(i, b"key%d" % i, b"val%d" % i) for i in range(20)) +
    b"".join(get(100 + i, b"key%d" % i) for i in range(20)) + stats(200) + quit_(201),
    "lru": b"".join(put(i, b"k%d" % i, b"v%d" % i) for i in range(16)) + get(50, b"k0") +
    put(51, b"new", b"n") + get(52, b"k0") + get(53, b"k1") + put(54, b"k2", b"again") +
    put(55, b"other", b"o") + get(56, b"k2") + get(57, b"k3") + stats(58),
    "partial": put(1, b"a", b"b") + get(2, b"a")[:7],
    "split": put(1, b"a", b"b")[:1],
    "zero": req(0, 0) + frame(bytes(9)),
}

here = os.path.dirname(os.path.abspath(__file__))
for name, data in CASES.items():
    with open(os.path.join(here, name + ".txt"), "wb") as f:
        f.write(data)
