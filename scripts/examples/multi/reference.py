"""The reference behaviour of the program `multi` of Millipede/Examples/Features/MultiMain.lean: for each
line of standard input, the number its decimal digits spell, wrapping at 2^64, modulo 1000, as
three digits and a newline; a last line without a newline is ignored, and the exit status is the
number of lines modulo 256."""
import sys

data = sys.stdin.buffer.read()
acc, lines, out = 0, 0, []
for byte in data:
    if byte == 10:
        out.append(b"%03d\n" % (acc % 1000))
        acc, lines = 0, lines + 1
    elif 48 <= byte <= 57:
        acc = (acc * 10 + byte - 48) % 2**64
sys.stdout.buffer.write(b"".join(out))
sys.exit(lines % 256)
