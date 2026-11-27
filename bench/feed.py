#!/usr/bin/env python3
"""Writes the file argv[1] to standard output one byte at a time with a pause after each byte, as
a client that sends a request slowly, and stops quietly when the reader has closed its end."""
import os
import sys
import time

data = open(sys.argv[1], "rb").read()
out = sys.stdout.buffer
try:
    for i in range(len(data)):
        out.write(data[i:i + 1])
        out.flush()
        time.sleep(0.001)
except BrokenPipeError:
    os._exit(0)
