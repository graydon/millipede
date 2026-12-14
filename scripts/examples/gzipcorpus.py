"""The inputs of the gzip test of scripts/test-examples.sh.

  gzipcorpus.py corpus DIR        writes the files that are compressed into DIR
  gzipcorpus.py mutate SEED       writes a corrupted copy of the gzip file on standard input,
                                  which a reader must refuse

The corpus holds files at the edges of the format: empty, one byte, text, binary with structure,
runs of zeros, a short period, incompressible noise, and a file of more than 1 MiB that mixes
them, so that `gzip` writes stored, fixed and dynamic blocks and the decoder's window slides.
"""
import random
import sys


def corpus(directory):
    rng = random.Random(7)
    text = open(__file__, "rb").read()
    words = text.split()
    prose = b" ".join(rng.choice(words) for _ in range(40000))
    binary = b"".join(i.to_bytes(4, "little") + bytes([i % 7] * (i % 5)) for i in range(30000))
    noise = bytes(rng.randrange(256) for _ in range(200000))
    files = {
        "empty": b"",
        "one": b"x",
        "short": b"abcabcabcabcabc\n",
        "text": prose,
        "binary": binary,
        "zeros": bytes(400000),
        "period3": b"abc" * 70000,
        "noise": noise,
        "large": b"".join([prose, noise[:50000], binary, bytes(100000), prose[::-1], text * 30]) * 2,
    }
    for name, data in files.items():
        with open(f"{directory}/{name}", "wb") as out:
            out.write(data)


def mutate(data, seed):
    """The gzip file with its trailer's CRC or length changed, cut short, or a bit of its
    compressed data flipped. The bits after the last code of the last byte are padding, which a
    reader ignores, so the flip spares that byte."""
    rng = random.Random(seed)
    data = bytearray(data)
    kind = seed % 4
    if kind == 0:
        data[len(data) - 8 + rng.randrange(4)] ^= 1 << rng.randrange(8)
    elif kind == 1:
        data[len(data) - 4 + rng.randrange(4)] ^= 1 << rng.randrange(8)
    elif kind == 2:
        return bytes(data[:rng.randrange(len(data) - 1)])
    else:
        # past the header and its name, which the reader skips without checking
        start = data.index(0, 10) + 1 if data[3] & 8 else 10
        data[rng.randrange(start, len(data) - 9)] ^= 1 << rng.randrange(8)
    return bytes(data)


def main():
    if sys.argv[1] == "corpus":
        corpus(sys.argv[2])
    elif sys.argv[1] == "mutate":
        sys.stdout.buffer.write(mutate(sys.stdin.buffer.read(), int(sys.argv[2])))


main()
