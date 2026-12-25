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
trap 'rm -rf "$work"' EXIT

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
mp emit Millipede.Lib.Crypto.Sha256 "$work/sha256.o"
mp emit Millipede.Lib.Crypto.Field25519 "$work/libf25519.o"
mp emit Millipede.Lib.Crypto.Ed25519 "$work/ed25519.o"
mp emit Millipede.Lib.Crypto.MlKemNtt "$work/mlkemntt.o"
mp emit Millipede.Lib.Crypto.MlKem "$work/mlkem.o"
mp emit Millipede.Examples.Crypto.CtA "$work/cta.o"
mp emit Millipede.Examples.Crypto.Field25519 "$work/exf25519.o"
mp emit Millipede.Examples.Crypto.X25519 "$work/x25519.o"
mp emit Millipede.Examples.Crypto.Poly1305 "$work/poly1305.o"
mp emit Millipede.Examples.Crypto.Aead "$work/aead.o"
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
mp emit Millipede.Examples.Ssh.SshServer "$work/sshserver.o"
mp emit Millipede.Examples.Ssh.SshClient "$work/sshclient.o"
mp build Millipede.Examples.Ssh.Server.sshServer "$work/sshServer.run" c ["$work/csys.o"]
mp build Millipede.Examples.Ssh.Client.sshClient "$work/sshClient.run" c ["$work/csys.o"]
EOF

timeout 180s taskset -c 0-5 lake env lean -M 4096 "$work/emit_link.lean"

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

    srv = subprocess.Popen([server], stdin=srv_in_r, stdout=s2c_w)
    cli = subprocess.Popen([client], stdin=cli_in_r, stdout=c2s_w)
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
