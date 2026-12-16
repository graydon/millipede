#!/usr/bin/env python3
"""Run the key-value client of Millipede/Examples/Kv/KvClient.lean against the server of
KvServer.lean. `kvpair.py SERVER CLIENT [FLIP]` starts both executables and relays the bytes
between them through pipes, one direction per thread, recording each. It prints the exit status of
each program and whether the server's output is what `reference.py kv` gives for the bytes the
client sent. With FLIP, the relay flips the low bit of the byte at that offset of the server's
output before the client reads it, a seeded bug the client must report by exiting with 1."""
import os
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))


def relay(source, sink, record, flip):
    # copy bytes from source to sink until source ends, then close sink
    while True:
        chunk = os.read(source, 4096)
        if not chunk:
            break
        if flip is not None and len(record) <= flip < len(record) + len(chunk):
            at = flip - len(record)
            chunk = chunk[:at] + bytes([chunk[at] ^ 1]) + chunk[at + 1:]
        record += chunk
        try:
            os.write(sink, chunk)
        except BrokenPipeError:
            break
    os.close(sink)


def main():
    server, client = sys.argv[1], sys.argv[2]
    flip = int(sys.argv[3]) if len(sys.argv) > 3 else None
    pipes = [os.pipe() for _ in range(4)]
    (srv_in_r, srv_in_w), (srv_out_r, srv_out_w), (cli_in_r, cli_in_w), (cli_out_r, cli_out_w) = pipes
    srv = subprocess.Popen([server], stdin=srv_in_r, stdout=srv_out_w)
    cli = subprocess.Popen([client], stdin=cli_in_r, stdout=cli_out_w)
    for fd in (srv_in_r, srv_out_w, cli_in_r, cli_out_w):
        os.close(fd)
    to_server, to_client = bytearray(), bytearray()
    threads = [threading.Thread(target=relay, args=(cli_out_r, srv_in_w, to_server, None)),
               threading.Thread(target=relay, args=(srv_out_r, cli_in_w, to_client, flip))]
    for t in threads:
        t.daemon = True
        t.start()
    try:
        statuses = (srv.wait(timeout=20), cli.wait(timeout=20))
    except subprocess.TimeoutExpired:
        srv.kill()
        cli.kill()
        print("timeout")
        return 1
    for t in threads:
        t.join(timeout=5)
    ref = subprocess.run([sys.executable, "-I", os.path.join(HERE, "reference.py"), "kv"],
                         input=bytes(to_server), capture_output=True)
    sent = bytes(to_client)
    if flip is not None and flip < len(sent):
        sent = sent[:flip] + bytes([sent[flip] ^ 1]) + sent[flip + 1:]
    agrees = "agrees" if ref.stdout == sent else "differs"
    print(f"server {statuses[0]} client {statuses[1]} reference {agrees}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
