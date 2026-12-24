#!/usr/bin/env bash
# End-to-end SSH-2.0 / SFTP v3 pipe test: builds sshServer and sshClient with mp build,
# runs them against each other over named pipes (mkfifo), and verifies:
#   1. Full 5-stage SFTP v3 session succeeds (server exit 0, client exit 0).
#   2. Malformed banner/packet is rejected (server exits non-zero).
#   3. Auth rejection: flipping a byte of the Ed25519 public key in SSH_MSG_USERAUTH_REQUEST
#      causes server and client to both reject and exit non-zero.
set -euo pipefail

cd "$(dirname "$0")/../../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

taskset -c 18-23 lake build Millipede.Examples.Ssh.Session \
  Millipede.Examples.Ssh.SshServer Millipede.Examples.Ssh.SshClient millipede-link

gcc -O1 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/csys.o" "scripts/examples/sys.c"

cat >"$work/emit_link.lean" <<EOF
import Millipede.Examples.Ssh.SshServer
import Millipede.Examples.Ssh.SshClient
mp emit Millipede.Lib.Bytes "$work/bytes.o"
mp emit Millipede.Lib.Writer "$work/writer.o"
mp emit Millipede.Lib.Codec "$work/codec.o"
mp emit Millipede.Lib.Sys "$work/sys.o"
mp emit Millipede.Lib.Io "$work/io.o"
mp emit Millipede.Examples.Ssh.Base64 "$work/base64.o"
mp emit Millipede.Examples.Ssh.Transport "$work/transport.o"
mp emit Millipede.Examples.Ssh.KexAuth "$work/kexauth.o"
mp emit Millipede.Examples.Ssh.Channel "$work/channel.o"
mp emit Millipede.Examples.Ssh.Keys "$work/keys.o"
mp emit Millipede.Examples.Ssh.Sftp "$work/sftp.o"
mp emit Millipede.Examples.Ssh.Session "$work/session.o"
mp emit Millipede.Examples.Ssh.SshServer "$work/sshserver.o"
mp emit Millipede.Examples.Ssh.SshClient "$work/sshclient.o"
mp build Millipede.Examples.Ssh.Server.sshServer "$work/sshServer.run" c ["$work/csys.o"]
mp build Millipede.Examples.Ssh.Client.sshClient "$work/sshClient.run" c ["$work/csys.o"]
EOF

timeout 90s taskset -c 18-23 lake env lean -M 4096 "$work/emit_link.lean"

# 1. Positive end-to-end test over mkfifo named pipes
mkfifo "$work/c2s" "$work/s2c"
timeout 15s "$work/sshServer.run" >"$work/s2c" <"$work/c2s" &
srv_pid=$!
timeout 15s "$work/sshClient.run" <"$work/s2c" >"$work/c2s" &
cli_pid=$!
wait "$srv_pid"
srv_rc=$?
wait "$cli_pid"
cli_rc=$?
if [ "$srv_rc" -ne 0 ] || [ "$cli_rc" -ne 0 ]; then
  echo "FAIL: positive SSH/SFTP session exited server=$srv_rc client=$cli_rc"
  exit 1
fi

# 2. Negative test 1: malformed banner / packet rejected by server
set +e
printf 'NOT-AN-SSH-BANNER\r\n' | "$work/sshServer.run" >"$work/bad_out" 2>/dev/null
bad_rc=$?
set -e
if [ "$bad_rc" -eq 0 ]; then
  echo "FAIL: sshServer accepted malformed banner"
  exit 1
fi

# 3. Negative test 2: auth rejection (corrupt Ed25519 public key byte in transit)
python3 - "$work/sshServer.run" "$work/sshClient.run" <<'PY'
import os, subprocess, sys, threading

server, client = sys.argv[1], sys.argv[2]
c2s_r, c2s_w = os.pipe()
s2c_r, s2c_w = os.pipe()
srv_in_r, srv_in_w = os.pipe()
cli_in_r, cli_in_w = os.pipe()

srv = subprocess.Popen([server], stdin=srv_in_r, stdout=s2c_w)
cli = subprocess.Popen([client], stdin=cli_in_r, stdout=c2s_w)
for fd in (srv_in_r, s2c_w, cli_in_r, c2s_w):
    os.close(fd)

def relay_c2s():
    corrupted = False
    while True:
        chunk = os.read(c2s_r, 4096)
        if not chunk:
            break
        # Corrupt the first byte of the Ed25519 public key (0x42 * 32) in SSH_MSG_USERAUTH_REQUEST
        if not corrupted:
            idx = chunk.find(b"\x42" * 32)
            if idx != -1:
                chunk = chunk[:idx] + bytes([chunk[idx] ^ 1]) + chunk[idx + 1:]
                corrupted = True
        try:
            os.write(srv_in_w, chunk)
        except BrokenPipeError:
            break
    os.close(srv_in_w)

def relay_s2c():
    while True:
        chunk = os.read(s2c_r, 4096)
        if not chunk:
            break
        try:
            os.write(cli_in_w, chunk)
        except BrokenPipeError:
            break
    os.close(cli_in_w)

t1 = threading.Thread(target=relay_c2s, daemon=True)
t2 = threading.Thread(target=relay_s2c, daemon=True)
t1.start(); t2.start()
srv_rc = srv.wait(timeout=15)
cli_rc = cli.wait(timeout=15)
if srv_rc == 0 or cli_rc == 0:
    print(f"FAIL: auth-rejection test expected non-zero exit, got server={srv_rc} client={cli_rc}")
    sys.exit(1)
print(f"PASS: auth-rejection test rejected as expected (server={srv_rc}, client={cli_rc})")
PY

echo "PASS: SSH end-to-end pipe tests"
