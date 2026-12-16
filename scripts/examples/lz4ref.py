"""The reference side of the LZ4 test of scripts/test-examples.sh.

The frame is the one of Millipede/Examples/Lz4/Lz4Frame.lean: the magic `MLZ4`, the largest block
65536, then blocks of a four-byte little-endian length and LZ4 block data, a length of zero, and
the CRC-32 of the decompressed bytes. The blocks are compressed and decompressed by the reference
LZ4 library, `liblz4.so.1`, through ctypes.

  lz4ref.py frame      compresses standard input into a frame with liblz4
  lz4ref.py unframe    decompresses a frame from standard input with liblz4, exit 1 if malformed
  lz4ref.py time FILE  prints the seconds liblz4 takes to compress FILE and to decompress it
  lz4ref.py mutate SEED  writes a corrupted copy of the frame on standard input
  lz4ref.py corpus DIR   writes the inputs of the round trips into DIR

Exit status 77 means that liblz4 is not on the machine.
"""
import ctypes
import ctypes.util
import random
import struct
import sys
import time
import zlib

BLOCK = 65536
MAGIC = b"MLZ4"


def library():
    name = ctypes.util.find_library("lz4") or "liblz4.so.1"
    try:
        lib = ctypes.CDLL(name)
    except OSError:
        sys.exit(77)
    lib.LZ4_compress_default.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
    lib.LZ4_decompress_safe.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
    return lib


def compress(lib, data):
    bound = lib.LZ4_compressBound(len(data))
    out = ctypes.create_string_buffer(bound)
    size = lib.LZ4_compress_default(data, out, len(data), bound)
    return out.raw[:size]


def decompress(lib, data):
    out = ctypes.create_string_buffer(BLOCK)
    size = lib.LZ4_decompress_safe(data, out, len(data), BLOCK)
    if size < 0:
        sys.exit(1)
    return out.raw[:size]


def frame(lib, data):
    parts = [MAGIC, struct.pack("<I", BLOCK)]
    for start in range(0, len(data), BLOCK):
        block = compress(lib, data[start:start + BLOCK])
        parts += [struct.pack("<I", len(block)), block]
    parts += [struct.pack("<I", 0), struct.pack("<I", zlib.crc32(data))]
    return b"".join(parts)


def unframe(lib, data):
    if data[:8] != MAGIC + struct.pack("<I", BLOCK):
        sys.exit(1)
    pos, out = 8, []
    while True:
        (size,) = struct.unpack("<I", data[pos:pos + 4])
        pos += 4
        if size == 0:
            break
        out.append(decompress(lib, data[pos:pos + size]))
        pos += size
    raw = b"".join(out)
    if struct.unpack("<I", data[pos:pos + 4])[0] != zlib.crc32(raw):
        sys.exit(2)
    return raw


def mutate(data, seed):
    """A frame with a few bytes past the header changed, cut short, or replaced by noise."""
    rng = random.Random(seed)
    data = bytearray(data)
    kind = seed % 3
    if kind == 0 and len(data) > 9:
        for _ in range(rng.randint(1, 4)):
            data[rng.randrange(8, len(data))] = rng.randrange(256)
    elif kind == 1:
        data = data[:rng.randrange(len(data) + 1)]
    else:
        noise = bytes(rng.randrange(256) for _ in range(rng.randrange(1, 4096)))
        data = data[:12] + noise
    return bytes(data)


def corpus(directory):
    """Inputs at the edges of the format: empty, shorter than a match may start, a block exactly
    and one byte past it, overlapping runs, incompressible noise and English text."""
    rng = random.Random(1)
    text = open(__file__, "rb").read()
    files = {
        "empty": b"",
        "one": b"x",
        "twelve": b"abcdabcdabcd",
        "thirteen": b"abcdabcdabcda",
        "zeros": bytes(300000),
        "block": bytes(rng.randrange(4) for _ in range(BLOCK)),
        "block1": bytes(rng.randrange(4) for _ in range(BLOCK + 1)),
        "runs": b"".join(bytes([i % 251]) * (i % 300) for i in range(2000)),
        "period3": b"abc" * 50000,
        "noise": bytes(rng.randrange(256) for _ in range(150000)),
        "text": text * 40,
        "mixed": b"".join(text[:rng.randrange(len(text))] + bytes(rng.randrange(256) for _ in range(200))
                         for _ in range(60)),
    }
    for name, data in files.items():
        with open(f"{directory}/{name}", "wb") as out:
            out.write(data)


def main():
    command = sys.argv[1]
    if command == "corpus":
        corpus(sys.argv[2])
        return
    if command == "mutate":
        sys.stdout.buffer.write(mutate(sys.stdin.buffer.read(), int(sys.argv[2])))
        return
    lib = library()
    if command == "frame":
        sys.stdout.buffer.write(frame(lib, sys.stdin.buffer.read()))
    elif command == "unframe":
        sys.stdout.buffer.write(unframe(lib, sys.stdin.buffer.read()))
    elif command == "time":
        data = open(sys.argv[2], "rb").read()
        start = time.perf_counter()
        packed = frame(lib, data)
        middle = time.perf_counter()
        unframe(lib, packed)
        end = time.perf_counter()
        print(f"{middle - start:.3f} {end - middle:.3f} {len(packed)}")


main()
