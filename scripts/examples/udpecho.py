"""The test of the UDP echo server of Millipede/Examples/Net/UdpEcho.lean, run by
scripts/test-examples.sh as `python3 -I udpecho.py SERVER`. It starts SERVER on a free port of
127.0.0.1, sends it datagrams of 1 to 1500 bytes from two sockets, and checks that each comes back
unchanged to the socket that sent it. An empty datagram must then end the server with status 0.
It also checks that the server exits with status 2 when its argument is not a port. It prints
nothing and exits with 0 when every check passes, and prints each failed check on standard error
otherwise."""

import os
import random
import socket
import subprocess
import sys


def free_port():
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
        probe.bind(("127.0.0.1", 0))
        return probe.getsockname()[1]


def exchange(sock, port, payload, tries):
    """Send `payload` to the server and return the reply, sending again while none comes."""
    for _ in range(tries):
        sock.sendto(payload, ("127.0.0.1", port))
        try:
            reply, sender = sock.recvfrom(4096)
        except socket.timeout:
            continue
        if sender != ("127.0.0.1", port):
            return None
        return reply
    return None


def main():
    server = sys.argv[1]
    failures = []
    bad = subprocess.run([server, "http"], timeout=10)
    if bad.returncode != 2:
        failures.append(f"argument 'http' gave status {bad.returncode}")
    port = free_port()
    proc = subprocess.Popen([server, str(port)])
    rng = random.Random(7)
    clients = [socket.socket(socket.AF_INET, socket.SOCK_DGRAM) for _ in range(2)]
    try:
        for client in clients:
            client.settimeout(0.5)
        # the first exchange waits for the server to bind
        if exchange(clients[0], port, b"hello", 20) != b"hello":
            failures.append("no echo of the first datagram")
        sizes = [1, 2, 63, 64, 512, 1024, 1400, 1499, 1500] + [rng.randint(1, 1500) for _ in range(40)]
        for k, size in enumerate(sizes):
            payload = os.urandom(size)
            if exchange(clients[k % 2], port, payload, 3) != payload:
                failures.append(f"datagram {k} of {size} bytes")
        clients[1].sendto(b"", ("127.0.0.1", port))
        status = proc.wait(timeout=10)
        if status != 0:
            failures.append(f"the empty datagram ended the server with status {status}")
    finally:
        if proc.poll() is None:
            proc.kill()
            failures.append("the server did not exit")
        for client in clients:
            client.close()
    for failure in failures:
        print(f"udpEcho: {failure}", file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
