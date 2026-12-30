#!/usr/bin/env bash
# End-to-end SSH-2.0 / SFTP v3 pipe test: builds sshServer and sshClient with mp build,
# runs them against each other over named pipes (mkfifo), and verifies:
#   1. Full 5-stage SFTP v3 session succeeds (server exit 0, client exit 0).
#   2. Malformed banner/packet is rejected (server exits non-zero).
#   3. Tampered AEAD ciphertext/tag after NEWKEYS is rejected by server.
#   4. Forged Ed25519 host-key signature in KEX reply is rejected by client.
set -euo pipefail

cd "$(dirname "$0")/../../.."
work=$(mktemp -d)
sshd_pid=""
cleanup() {
  if [ -n "$sshd_pid" ]; then
    kill "$sshd_pid" 2>/dev/null || true
    wait "$sshd_pid" 2>/dev/null || true
  fi
  rm -rf "$work"
}
trap cleanup EXIT

taskset -c 0-5 lake build Millipede.Examples.Ssh.Session \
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
mp emit Millipede.Lib.Args "$work/args.o"
mp emit Millipede.Lib.Crypto.Sha256 "$work/sha256.o"
mp emit Millipede.Lib.Crypto.Sha512 "$work/sha512.o"
mp emit Millipede.Lib.Crypto.Field25519 "$work/libf25519.o"
mp emit Millipede.Lib.Crypto.Ed25519 "$work/ed25519.o"
mp emit Millipede.Lib.Crypto.Sha3 "$work/sha3.o"
mp emit Millipede.Lib.Crypto.MlKemNtt "$work/mlkemntt.o"
mp emit Millipede.Lib.Crypto.MlKem "$work/mlkem.o"
mp emit Millipede.Lib.Crypto.CtA "$work/cta.o"
mp emit Millipede.Lib.Crypto.X25519 "$work/x25519.o"
mp emit Millipede.Lib.Crypto.Poly1305 "$work/poly1305.o"
mp emit Millipede.Lib.Crypto.Aead "$work/aead.o"
mp emit Millipede.Examples.Ssh.Base64 "$work/base64.o"
mp emit Millipede.Examples.Ssh.Transport "$work/transport.o"
mp emit Millipede.Examples.Ssh.KexAuth "$work/kexauth.o"
mp emit Millipede.Examples.Ssh.Channel "$work/channel.o"
mp emit Millipede.Examples.Ssh.Keys "$work/keys.o"
mp emit Millipede.Examples.Ssh.Sftp "$work/sftp.o"
mp emit Millipede.Examples.Ssh.AeadCipher "$work/aeadcipher.o"
mp emit Millipede.Examples.Ssh.Crypto "$work/crypto.o"
mp emit Millipede.Examples.Ssh.UserAuthCrypto "$work/userauthcrypto.o"
mp emit Millipede.Examples.Ssh.Session "$work/session.o"
mp emit Millipede.Examples.Ssh.SshWire "$work/sshwire.o"
mp emit Millipede.Examples.Ssh.ServerTypes "$work/servertypes.o"
mp emit Millipede.Examples.Ssh.ServerArgs "$work/serverargs.o"
mp emit Millipede.Examples.Ssh.ServerHandshake "$work/serverhandshake.o"
mp emit Millipede.Examples.Ssh.ServerSftpCodec "$work/serversftpcodec.o"
mp emit Millipede.Examples.Ssh.ServerSftp "$work/serversftp.o"
mp emit Millipede.Examples.Ssh.ServerPty "$work/serverpty.o"
mp emit Millipede.Examples.Ssh.SshServer "$work/sshserver.o"
mp emit Millipede.Examples.Ssh.ClientTypes "$work/clienttypes.o"
mp emit Millipede.Examples.Ssh.ClientArgs "$work/clientargs.o"
mp emit Millipede.Examples.Ssh.ClientHandshake "$work/clienthandshake.o"
mp emit Millipede.Examples.Ssh.ClientSftp "$work/clientsftp.o"
mp emit Millipede.Examples.Ssh.ClientPty "$work/clientpty.o"
mp emit Millipede.Examples.Ssh.SshClient "$work/sshclient.o"
mp build Millipede.Examples.Ssh.Server.sshServer "$work/sshServer.run" c ["$work/csys.o"]
mp build Millipede.Examples.Ssh.Client.sshClient "$work/sshClient.run" c ["$work/csys.o"]
EOF

timeout 180s taskset -c 0-5 lake env lean -M 4096 "$work/emit_link.lean"

# 1. Positive end-to-end test over mkfifo named pipes
mkfifo "$work/c2s" "$work/s2c"
timeout 15s "$work/sshServer.run" --test-keys >"$work/s2c" <"$work/c2s" &
srv_pid=$!
timeout 15s "$work/sshClient.run" --test-keys <"$work/s2c" >"$work/c2s" &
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
printf 'NOT-AN-SSH-BANNER\r\n' | "$work/sshServer.run" --test-keys >"$work/bad_out" 2>/dev/null
bad_rc=$?
set -e
if [ "$bad_rc" -eq 0 ]; then
  echo "FAIL: sshServer accepted malformed banner"
  exit 1
fi

# 3. Negative tests:
#    (a) Tampered post-NEWKEYS AEAD ciphertext/tag in C2S rejected by server.
#    (b) Forged Ed25519 host-key signature in S2C KEX reply rejected by client.
python3 - "$work/sshServer.run" "$work/sshClient.run" <<'PY'
import os, subprocess, sys, threading

server, client = sys.argv[1], sys.argv[2]

def run_mitm(tamper_dir, skip_pkts, tamper_offset_from_pkt_start, label):
    c2s_r, c2s_w = os.pipe()
    s2c_r, s2c_w = os.pipe()
    srv_in_r, srv_in_w = os.pipe()
    cli_in_r, cli_in_w = os.pipe()

    srv = subprocess.Popen([server, "--test-keys"], stdin=srv_in_r, stdout=s2c_w)
    cli = subprocess.Popen([client, "--test-keys"], stdin=cli_in_r, stdout=c2s_w)
    for fd in (srv_in_r, s2c_w, cli_in_r, c2s_w):
        os.close(fd)

    def make_relay(src_fd, dst_fd, do_tamper):
        buf = bytearray()
        banner_done = False
        pkts_seen = 0
        tampered = False
        while True:
            chunk = os.read(src_fd, 4096)
            if not chunk:
                break
            if do_tamper and not tampered:
                buf.extend(chunk)
                if not banner_done:
                    nl = buf.find(b"\n")
                    if nl != -1:
                        out = bytes(buf[:nl + 1])
                        del buf[:nl + 1]
                        banner_done = True
                        try:
                            os.write(dst_fd, out)
                        except BrokenPipeError:
                            break
                if banner_done:
                    while len(buf) >= 4:
                        pkt_len = int.from_bytes(buf[:4], "big")
                        # Plaintext packets have total 4 + pkt_len; post-NEWKEYS C2S has 4 + pkt_len + 16
                        if pkts_seen < skip_pkts:
                            total = 4 + pkt_len
                            if len(buf) < total:
                                break
                            out = bytes(buf[:total])
                            del buf[:total]
                            pkts_seen += 1
                            try:
                                os.write(dst_fd, out)
                            except BrokenPipeError:
                                break
                        else:
                            if len(buf) > tamper_offset_from_pkt_start:
                                buf[tamper_offset_from_pkt_start] ^= 1
                                tampered = True
                            out = bytes(buf)
                            buf.clear()
                            try:
                                os.write(dst_fd, out)
                            except BrokenPipeError:
                                break
                            break
                continue
            try:
                if buf:
                    os.write(dst_fd, bytes(buf))
                    buf.clear()
                os.write(dst_fd, chunk)
            except BrokenPipeError:
                break
        if buf:
            try:
                os.write(dst_fd, bytes(buf))
            except BrokenPipeError:
                pass
        os.close(dst_fd)

    t1 = threading.Thread(target=make_relay, args=(c2s_r, srv_in_w, tamper_dir == "c2s"), daemon=True)
    t2 = threading.Thread(target=make_relay, args=(s2c_r, cli_in_w, tamper_dir == "s2c"), daemon=True)
    t1.start(); t2.start()
    srv_rc = srv.wait(timeout=15)
    cli_rc = cli.wait(timeout=15)
    if srv_rc == 0 or cli_rc == 0:
        print(f"FAIL: {label} expected non-zero exit, got server={srv_rc} client={cli_rc}")
        sys.exit(1)
    print(f"PASS: {label} rejected as expected (server={srv_rc}, client={cli_rc})")

# C2S: skip KEXINIT(0), KEX_HYBRID_INIT(1), NEWKEYS(2); tamper 4th byte of SERVICE_REQUEST AEAD(3)
run_mitm("c2s", 3, 6, "AEAD-tamper")
# S2C: skip KEXINIT(0); tamper byte 1200 inside SSH_MSG_KEX_HYBRID_REPLY(1) signature
run_mitm("s2c", 1, 1200, "host-sig-tamper")
PY

echo "PASS: SSH end-to-end pipe tests"

# 4. Stage 3: Real TCP + OpenSSH key-file loading + jailed SFTP v3 tests
ssh-keygen -q -t ed25519 -N "" -f "$work/host_key"
ssh-keygen -q -t ed25519 -N "" -f "$work/client_key"
mkdir -p "$work/jail"

pick_port() {
  python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()'
}

# (a) Positive TCP SFTP v3 roundtrip (OPEN/WRITE/CLOSE/STAT/OPEN/READ/CLOSE/OPENDIR/READDIR/CLOSE)
port1=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port1" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv1=$!
sleep 0.2
timeout 15s "$work/sshClient.run" --connect "$port1" --key "$work/client_key" \
  --host-pub "$work/host_key.pub"
cli1_rc=$?
wait "$srv1"
srv1_rc=$?
if [ "$srv1_rc" -ne 0 ] || [ "$cli1_rc" -ne 0 ]; then
  echo "FAIL: TCP SFTP roundtrip exited server=$srv1_rc client=$cli1_rc"
  exit 1
fi
if [ ! -f "$work/jail/hello.txt" ] || [ "$(cat "$work/jail/hello.txt")" != "hello from millipede sftp" ]; then
  echo "FAIL: jailed file hello.txt missing or unexpected contents"
  exit 1
fi
echo "PASS: TCP SFTP v3 roundtrip + OpenSSH key files + jailed write/read/stat/readdir"

# (b) Path-traversal rejection (../etc/passwd)
port2=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port2" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv2=$!
sleep 0.2
timeout 15s "$work/sshClient.run" --connect "$port2" --key "$work/client_key" \
  --host-pub "$work/host_key.pub" --bad-path "../etc/passwd"
cli2_rc=$?
wait "$srv2"
srv2_rc=$?
if [ "$srv2_rc" -ne 0 ] || [ "$cli2_rc" -ne 0 ]; then
  echo "FAIL: path-traversal rejection test exited server=$srv2_rc client=$cli2_rc"
  exit 1
fi
echo "PASS: path-traversal ../etc/passwd rejected by sshServer"

# (c) Live OpenSSH /usr/bin/sftp full interop (hard assertion: ls, mkdir, cd, put >4KB, get+cmp,
#     rename, rm, rmdir, cd .., plus negative ../etc/passwd jail-escape rejection)
if ! command -v sftp >/dev/null 2>&1; then
  echo "FAIL: /usr/bin/sftp not found"
  exit 1
fi

python3 -c 'import sys; open(sys.argv[1], "wb").write((b"millipede-sftp-stream-test-0123456789abcdef\n" * 150)[:6144])' "$work/upload.bin"

port3=$(pick_port)
timeout 20s "$work/sshServer.run" --listen "$port3" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv3=$!
sleep 0.2
set +e
cat <<SFTP_EOF | timeout 18s sftp -v -P "$port3" -i "$work/client_key" \
  -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null \
  -o BatchMode=yes -o KexAlgorithms=mlkem768x25519-sha256 \
  -o Ciphers=chacha20-poly1305@openssh.com -o HostKeyAlgorithms=ssh-ed25519 \
  -b - test@127.0.0.1 >"$work/sftp_interop.log" 2>&1
ls
mkdir sub
cd sub
put $work/upload.bin big.bin
ls
get big.bin $work/download.bin
rename big.bin renamed.bin
ls
rm renamed.bin
cd ..
rmdir sub
ls
quit
SFTP_EOF
sftp_rc=$?
wait "$srv3"
srv3_rc=$?
set -e
if [ "$sftp_rc" -ne 0 ] || [ "$srv3_rc" -ne 0 ]; then
  echo "FAIL: Live OpenSSH sftp batch exited sftp=$sftp_rc server=$srv3_rc"
  cat "$work/sftp_interop.log"
  exit 1
fi
if ! cmp -s "$work/upload.bin" "$work/download.bin"; then
  echo "FAIL: Live OpenSSH sftp put/get 6144-byte roundtrip mismatch"
  exit 1
fi
if ! grep -q "hello.txt" "$work/sftp_interop.log" || [ -e "$work/jail/sub" ]; then
  echo "FAIL: Live OpenSSH sftp ls/rmdir post-state check failed"
  cat "$work/sftp_interop.log"
  exit 1
fi
echo "PASS: Live OpenSSH /usr/bin/sftp batch (ls, mkdir, cd, put/get 6KB, rename, rm, rmdir)"

# (c2) Live OpenSSH /usr/bin/sftp negative jail-escape rejection (get ../etc/passwd)
port3b=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port3b" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv3b=$!
sleep 0.2
set +e
printf 'get ../etc/passwd %s/escaped_passwd\n' "$work" | timeout 12s sftp -v -P "$port3b" \
  -i "$work/client_key" -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null \
  -o BatchMode=yes -o KexAlgorithms=mlkem768x25519-sha256 \
  -o Ciphers=chacha20-poly1305@openssh.com -o HostKeyAlgorithms=ssh-ed25519 \
  -b - test@127.0.0.1 >"$work/sftp_escape.log" 2>&1
sftp_esc_rc=$?
wait "$srv3b"
srv3b_rc=$?
set -e
if [ "$sftp_esc_rc" -eq 0 ] || [ "$srv3b_rc" -ne 0 ] || [ -e "$work/escaped_passwd" ]; then
  echo "FAIL: Live OpenSSH sftp traversal rejection failed (sftp=$sftp_esc_rc server=$srv3b_rc)"
  cat "$work/sftp_escape.log"
  exit 1
fi
echo "PASS: Live OpenSSH /usr/bin/sftp traversal get ../etc/passwd rejected cleanly"

# (c3) Live OpenSSH /usr/bin/sftp symlink-escape rejection (openat2 RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)
ln -s /etc "$work/jail/escape_link"
port3c=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port3c" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv3c=$!
sleep 0.2
set +e
printf 'get escape_link/passwd %s/symlink_passwd\n' "$work" | timeout 12s sftp -v -P "$port3c" \
  -i "$work/client_key" -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null \
  -o BatchMode=yes -o KexAlgorithms=mlkem768x25519-sha256 \
  -o Ciphers=chacha20-poly1305@openssh.com -o HostKeyAlgorithms=ssh-ed25519 \
  -b - test@127.0.0.1 >"$work/sftp_symlink.log" 2>&1
sftp_sym_rc=$?
wait "$srv3c"
srv3c_rc=$?
set -e
rm -f "$work/jail/escape_link"
if [ "$sftp_sym_rc" -eq 0 ] || [ "$srv3c_rc" -ne 0 ] || [ -e "$work/symlink_passwd" ]; then
  echo "FAIL: Live OpenSSH sftp symlink-escape rejection failed (sftp=$sftp_sym_rc server=$srv3c_rc)"
  cat "$work/sftp_symlink.log"
  exit 1
fi
echo "PASS: Live OpenSSH /usr/bin/sftp symlink escape escape_link/passwd rejected cleanly"

# (d) Interactive PTY --exec over TCP
port4=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port4" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv4=$!
sleep 0.2
timeout 15s "$work/sshClient.run" --connect "$port4" --key "$work/client_key" \
  --host-pub "$work/host_key.pub" --exec "echo hello_pty_ssh" </dev/null >"$work/pty_exec.out"
cli4_rc=$?
wait "$srv4"
srv4_rc=$?
if [ "$srv4_rc" -ne 0 ] || [ "$cli4_rc" -ne 0 ]; then
  echo "FAIL: TCP PTY --exec exited server=$srv4_rc client=$cli4_rc"
  exit 1
fi
if ! grep -q "hello_pty_ssh" "$work/pty_exec.out"; then
  echo "FAIL: TCP PTY --exec output missing hello_pty_ssh:"
  cat "$work/pty_exec.out"
  exit 1
fi
echo "PASS: TCP PTY --exec \"echo hello_pty_ssh\""

# (e) Interactive PTY --shell over TCP
port5=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port5" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv5=$!
sleep 0.2
printf 'echo hello_shell_ssh\nexit\n' | timeout 15s "$work/sshClient.run" --connect "$port5" \
  --key "$work/client_key" --host-pub "$work/host_key.pub" --shell >"$work/pty_shell.out"
cli5_rc=$?
wait "$srv5"
srv5_rc=$?
if [ "$srv5_rc" -ne 0 ] || [ "$cli5_rc" -ne 0 ]; then
  echo "FAIL: TCP PTY --shell exited server=$srv5_rc client=$cli5_rc"
  exit 1
fi
if ! grep -q "hello_shell_ssh" "$work/pty_shell.out"; then
  echo "FAIL: TCP PTY --shell output missing hello_shell_ssh:"
  cat "$work/pty_shell.out"
  exit 1
fi
echo "PASS: TCP PTY --shell"

# (f) Live OpenSSH /usr/bin/ssh non-interactive exec
port6=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port6" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv6=$!
sleep 0.2
set +e
timeout 15s ssh -v -p "$port6" -i "$work/client_key" \
  -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null \
  -o BatchMode=yes -o KexAlgorithms=mlkem768x25519-sha256 \
  -o Ciphers=chacha20-poly1305@openssh.com -o HostKeyAlgorithms=ssh-ed25519 \
  test@127.0.0.1 "echo hello_openssh_exec" </dev/null >"$work/openssh_exec.out" 2>"$work/openssh_exec.err"
cli6_rc=$?
wait "$srv6"
srv6_rc=$?
set -e
if [ "$cli6_rc" -ne 0 ] || [ "$srv6_rc" -ne 0 ]; then
  echo "FAIL: Live OpenSSH exec exited ssh=$cli6_rc server=$srv6_rc"
  cat "$work/openssh_exec.err"
  exit 1
fi
if ! grep -q "hello_openssh_exec" "$work/openssh_exec.out"; then
  echo "FAIL: Live OpenSSH exec output missing hello_openssh_exec:"
  cat "$work/openssh_exec.out"
  cat "$work/openssh_exec.err"
  exit 1
fi
echo "PASS: Live OpenSSH /usr/bin/ssh exec \"echo hello_openssh_exec\""

# (g) Live OpenSSH /usr/bin/ssh -tt interactive PTY shell
port7=$(pick_port)
timeout 15s "$work/sshServer.run" --listen "$port7" --host-key "$work/host_key" \
  --authorized-keys "$work/client_key.pub" --root "$work/jail" &
srv7=$!
sleep 0.2
set +e
printf 'echo hello_openssh_tty\nexit\n' | timeout 15s ssh -v -tt -p "$port7" -i "$work/client_key" \
  -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null \
  -o BatchMode=yes -o KexAlgorithms=mlkem768x25519-sha256 \
  -o Ciphers=chacha20-poly1305@openssh.com -o HostKeyAlgorithms=ssh-ed25519 \
  test@127.0.0.1 >"$work/openssh_tty.out" 2>"$work/openssh_tty.err"
cli7_rc=$?
wait "$srv7"
srv7_rc=$?
set -e
if [ "$cli7_rc" -ne 0 ] || [ "$srv7_rc" -ne 0 ]; then
  echo "FAIL: Live OpenSSH -tt PTY exited ssh=$cli7_rc server=$srv7_rc"
  cat "$work/openssh_tty.err"
  exit 1
fi
if ! grep -q "hello_openssh_tty" "$work/openssh_tty.out"; then
  echo "FAIL: Live OpenSSH -tt PTY output missing hello_openssh_tty:"
  cat "$work/openssh_tty.out"
  cat "$work/openssh_tty.err"
  exit 1
fi
echo "PASS: Live OpenSSH /usr/bin/ssh -tt interactive PTY"

# 5. Stage 5: Live sshClient.run -> stock OpenSSH /usr/sbin/sshd interop (4 hard assertions)
if [ ! -x /usr/sbin/sshd ]; then
  echo "FAIL: /usr/sbin/sshd not found"
  exit 1
fi

sshd_user="$(whoami)"
sshd_port=$(pick_port)
cat >"$work/sshd_config" <<SSHD_EOF
Port $sshd_port
ListenAddress 127.0.0.1
HostKey $work/host_key
AuthorizedKeysFile $work/client_key.pub
StrictModes no
UsePAM no
PasswordAuthentication no
PubkeyAuthentication yes
KexAlgorithms mlkem768x25519-sha256
Ciphers chacha20-poly1305@openssh.com
HostKeyAlgorithms ssh-ed25519
PidFile $work/sshd.pid
Subsystem sftp internal-sftp
LogLevel INFO
SSHD_EOF

/usr/sbin/sshd -D -e -f "$work/sshd_config" >"$work/sshd.log" 2>&1 &
sshd_pid=$!

python3 - "$sshd_port" <<'PY'
import socket, sys, time
port = int(sys.argv[1])
deadline = time.time() + 5.0
while time.time() < deadline:
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=0.5)
        s.close()
        sys.exit(0)
    except OSError:
        time.sleep(0.05)
print("FAIL: sshd did not start listening in time", file=sys.stderr)
sys.exit(1)
PY

# (h) Live sshClient.run --exec against stock OpenSSH sshd
set +e
timeout 15s "$work/sshClient.run" --connect "$sshd_port" --user "$sshd_user" \
  --key "$work/client_key" --host-pub "$work/host_key.pub" \
  --exec "echo hello_from_sshd" </dev/null >"$work/sshd_exec.out" 2>"$work/sshd_exec.err"
cli_sshd_exec_rc=$?
set -e
printf 'hello_from_sshd\n' >"$work/sshd_exec.expected"
if [ "$cli_sshd_exec_rc" -ne 0 ] || ! cmp -s "$work/sshd_exec.out" "$work/sshd_exec.expected"; then
  echo "FAIL: sshClient -> stock sshd --exec failed (rc=$cli_sshd_exec_rc)"
  echo "--- stdout ---"; cat "$work/sshd_exec.out"
  echo "--- stderr ---"; cat "$work/sshd_exec.err"
  echo "--- sshd.log ---"; cat "$work/sshd.log"
  exit 1
fi
echo "PASS: Live sshClient -> stock OpenSSH sshd --exec \"echo hello_from_sshd\""

# (i) Live sshClient.run --shell interactive PTY against stock OpenSSH sshd
python3 - "$work/sshClient.run" "$sshd_port" "$sshd_user" \
  "$work/client_key" "$work/host_key.pub" "$work/sshd.log" <<'PY'
import os, pty, select, subprocess, sys, time

client, port, user, key, host_pub, sshd_log = sys.argv[1:7]
master_fd, slave_fd = pty.openpty()
proc = subprocess.Popen(
    [client, "--connect", port, "--user", user, "--key", key,
     "--host-pub", host_pub, "--shell"],
    stdin=slave_fd, stdout=slave_fd, stderr=slave_fd, close_fds=True
)
os.close(slave_fd)

out = bytearray()
sent = False
start = time.time()
deadline = start + 15.0
while time.time() < deadline:
    if not sent and (time.time() - start > 0.4 or len(out) > 0):
        os.write(master_fd, b"printf 'hello_%s_sshd\\n' $((40+2))\nexit\n")
        sent = True
    r, _, _ = select.select([master_fd], [], [], 0.1)
    if r:
        try:
            chunk = os.read(master_fd, 4096)
            if not chunk:
                break
            out.extend(chunk)
        except OSError:
            break
    if proc.poll() is not None:
        while True:
            r2, _, _ = select.select([master_fd], [], [], 0.05)
            if not r2:
                break
            try:
                chunk = os.read(master_fd, 4096)
                if not chunk:
                    break
                out.extend(chunk)
            except OSError:
                break
        break

os.close(master_fd)
try:
    rc = proc.wait(timeout=5)
except subprocess.TimeoutExpired:
    proc.kill()
    proc.wait()
    text = out.decode("utf-8", errors="replace")
    print("FAIL: sshClient -> stock sshd --shell timed out waiting for exit")
    print("--- pty output ---", text)
    print("--- sshd.log ---", open(sshd_log).read())
    sys.exit(1)
text = out.decode("utf-8", errors="replace")
if rc != 0 or "hello_42_sshd" not in text:
    print(f"FAIL: sshClient -> stock sshd --shell failed (rc={rc})")
    print("--- pty output ---", text)
    print("--- sshd.log ---", open(sshd_log).read())
    sys.exit(1)
PY
echo "PASS: Live sshClient -> stock OpenSSH sshd --shell interactive PTY"

# (j) Live sshClient.run SFTP v3 roundtrip against stock OpenSSH sshd internal-sftp
mkdir -p "$work/sshd_sftp"
set +e
timeout 15s "$work/sshClient.run" --connect "$sshd_port" --user "$sshd_user" \
  --key "$work/client_key" --host-pub "$work/host_key.pub" \
  --path "$work/sshd_sftp" </dev/null >"$work/sshd_sftp.out" 2>"$work/sshd_sftp.err"
cli_sshd_sftp_rc=$?
set -e
printf 'hello from millipede sftp\n' >"$work/sshd_sftp.expected"
if [ "$cli_sshd_sftp_rc" -ne 0 ] || [ ! -f "$work/sshd_sftp/hello.txt" ] || \
   ! cmp -s "$work/sshd_sftp/hello.txt" "$work/sshd_sftp.expected"; then
  echo "FAIL: sshClient -> stock sshd internal-sftp roundtrip failed (rc=$cli_sshd_sftp_rc)"
  echo "--- stdout ---"; cat "$work/sshd_sftp.out"
  echo "--- stderr ---"; cat "$work/sshd_sftp.err"
  echo "--- sshd.log ---"; cat "$work/sshd.log"
  exit 1
fi
echo "PASS: Live sshClient -> stock OpenSSH sshd internal-sftp v3 roundtrip"

# (k) Negative host-key mismatch test against stock OpenSSH sshd
ssh-keygen -q -t ed25519 -N "" -f "$work/wrong_host_key"
sshd_log_lines_before=$(wc -l < "$work/sshd.log")
set +e
timeout 15s "$work/sshClient.run" --connect "$sshd_port" --user "$sshd_user" \
  --key "$work/client_key" --host-pub "$work/wrong_host_key.pub" \
  --exec "echo should_not_run" </dev/null >"$work/sshd_badhost.out" 2>"$work/sshd_badhost.err"
cli_badhost_rc=$?
set -e
sleep 0.1
accepted_count=$(grep -c 'Accepted publickey' "$work/sshd.log" || true)
preauth_match=$(tail -n +"$((sshd_log_lines_before + 1))" "$work/sshd.log" | grep -c '\[preauth\]' || true)
if [ "$cli_badhost_rc" -ne 1 ] || grep -q "should_not_run" "$work/sshd_badhost.out" || \
   [ "$accepted_count" -ne 3 ] || [ "$preauth_match" -lt 1 ]; then
  echo "FAIL: sshClient host-key mismatch assertion failed (rc=$cli_badhost_rc, accepted=$accepted_count, preauth=$preauth_match)"
  cat "$work/sshd_badhost.out"
  cat "$work/sshd.log"
  exit 1
fi
echo "PASS: Live sshClient -> stock OpenSSH sshd host-key mismatch rejected preauth (rc=$cli_badhost_rc, accepted=$accepted_count)"

kill "$sshd_pid" 2>/dev/null || true
wait "$sshd_pid" 2>/dev/null || true
sshd_pid=""
