#!/usr/bin/env bash
# The test of the example programs. Lake builds the modules Millipede/Examples/Small/Basic.lean,
# Upper.lean and Http.lean and the arenas Millipede/Lib/Bump.lean and Pool.lean, each of which
# ends with `mp unit` and so is compiled alone. A Lean file that imports them writes each
# module's object with `mp emit` and links the reactors `upper` and `http` with Millipede's
# linker through `mp build`. The script links the objects of Basic, of the reader parsers of
# ReaderA.lean and ReaderB.lean and of the arenas with the C harness scripts/examples/harness.c,
# which calls each function through the C calling convention, a reader as a pointer, a length
# and a pointer to its window, and runs each corpus scripts/examples/NAME.in through it. It links each reactor
# with gcc too, with the C functions of scripts/examples/sys.c, and runs both executables on each
# input of scripts/examples/upper and scripts/examples/http. The corpus `wire` writes DNS-style
# responses with the writers of Millipede/Examples/Features/WireA.lean and WireB.lean, once with a test of
# room and once with a sticky writer, and compares the bytes written; the inliner substitutes the
# sticky writer's `put`, so their objects name no `stickyPut` and link without the object of
# Millipede/Lib/Writer.lean. The reactor `capUpper` of
# Millipede/Examples/Small/CapUpper.lean, which reaches the world only through capability tokens, runs
# on the inputs of `upper`. The reactor `lineServer` of Millipede/Examples/Servers/LineServer.lean, whose
# C functions are declared in LineProto.lean, runs on the inputs of scripts/examples/lineServer, and
# its ledger must list the contract of `mp_readbyte`. The key-value server `kv` of
# Millipede/Examples/Kv/KvServer.lean, built from nine units of Millipede/Lib and Millipede/Examples and
# the instances of their generic functions, runs on the binary inputs of scripts/examples/kv, which
# scripts/examples/kv/corpus.py writes, malformed requests among them. Its client `kvClient` of
# Millipede/Examples/Kv/KvClient.lean runs against it, the two connected by pipes through
# scripts/examples/kvpair.py, which records both directions: both must exit with 0, and the server's
# output must be what the reference gives for the client's requests. A response whose byte the relay
# flips must make the client exit with 1. The reactor `crcRecords` of
# Millipede/Examples/Net/CrcRecords.lean runs on the inputs of scripts/examples/crcRecords, and the step
# bound of its ledger must be below the one its CRC-32's declared cost gives. Every output and exit
# status is compared with that of scripts/examples/reference.py.
#
# The corpora `blake2s`, `hkdf` and `x25519` run BLAKE2s, HMAC-BLAKE2s and WireGuard's key
# derivation of Millipede/Examples/Crypto/Blake2s.lean and Hkdf.lean, and X25519 of
# Millipede/Examples/Crypto/X25519.lean, which reference.py computes with Python's hashlib and with
# OpenSSL's libcrypto; the corpus of X25519 holds the vectors of RFC 7748 and points of small order.
# The corpus `cookie` runs HChaCha20, XChaCha20-Poly1305 and WireGuard's cookies and MACs of
# Millipede/Examples/Wg/WgCookie.lean, and its first line the vectors of sections 2.2.1 and A.3.1 of
# draft-irtf-cfrg-xchacha-03, which reference.py checks its own results against. The corpus `noise`
# runs WireGuard's handshake between the initiator of WgHandshake.lean and the responder of
# WgResponder.lean, which reference.py computes as section 5.4 of WireGuard's paper writes it, with
# a byte of the initiation flipped on some lines.
#
# The reactors `lz4c` and `lz4d` of Millipede/Examples/Lz4/Lz4.lean read and write through the buffered
# C functions of scripts/examples/bufio.c. Each file of the corpus that scripts/examples/lz4ref.py
# writes must come back unchanged through `lz4c` and then `lz4d`. When the reference library
# liblz4 is on the machine, lz4ref.py decompresses each frame of `lz4c` and compresses each file
# into a frame for `lz4d`, and both must give the file back. Frames that lz4ref.py corrupts must
# make `lz4d` exit with 0, 1 or 2, never by a signal or a timeout.
#
# The reactors `gunzip` and `gzip` of Millipede/Examples/Gzip/GzipTool.lean read and write through the
# same C functions. Each file of the corpus that scripts/examples/gzipcorpus.py writes must come
# back unchanged when the system's `gzip -c` compresses it and `gunzip` decompresses it, and when
# `gzip` compresses it and `gzip -dc` decompresses it. Files that `gzip` writes at levels 1 and 9,
# and two members joined, must decompress too. Copies of a gzip file that gzipcorpus.py corrupts,
# with a changed CRC or length, cut short or with a flipped bit, must make `gunzip` exit with 1 or
# 2. The seeded link replaces `verdict` with one that accepts every trailer, and the corrupted
# copies must then be caught.
#
# The programs of the bulk system calls of Millipede/Lib/Sys.lean read and write a block at a time.
# The reactor `cat` of Millipede/Examples/Small/Cat.lean must copy a file of 3 MiB unchanged, from
# standard input, from a pipe and from the path its first argument names, as must its link with
# gcc, and must exit with 1 on a path that does not exist. The reactor `sums` of
# Millipede/Examples/Sums/Sums.lean, linked from seven modules, runs on the inputs of scripts/examples/sums
# and on the file of 3 MiB, by its path. The UDP echo server `udpEcho` of
# Millipede/Examples/Net/UdpEcho.lean is driven by scripts/examples/udpecho.py over the loopback
# interface.
#
# The WireGuard peer `wg` of Millipede/Examples/Wg/Wg.lean runs against boringtun's `noise::Tunn` in
# the Rust harness of scripts/examples/wg, which cargo builds outside the repository. The harness
# checks that `wg` refuses malformed configurations, carries thousands of packets each way through
# its device across rekeys, refuses forgeries, replays and packets outside its window, resends a
# lost initiation and sends keepalives, keeps a packet that only an unconfirmed session as
# responder could carry and sends it within 6 seconds in a handshake of its own, and must report
# that every check passed. Three seeded links must fail its main run: one whose `mac1` writes
# zeros, one whose `tagHolds` accepts every tag, and one whose window `fresh` accepts every
# counter, from scripts/examples/wg/seeded.c.
# Without cargo the test is skipped with a message.
#
# The program `generic` of Millipede/Examples/Features/GenericC.lean calls no C function. Its three modules
# list every target in `set_option mp.targets`, so `mp unit` compiles each once per target, and
# `mp build ... target "T"` links the units of T. The script also links each target's objects with
# `millipede-link` and checks that it refuses objects out of order. The executables for
# aarch64-linux and riscv64-linux run under qemu-aarch64 and qemu-riscv64, and the executables for
# x86_64-windows run under wine when 64-bit wine runs here; each must give the output and exit
# status of the x86-64 run. `file` checks every executable across all five targets, and every
# ledger must name a non-empty entry code. A build for a target that a module's unit lacks must be
# refused, the check that a unit is never linked with another target's.
#
# The test then shows that it catches seeded bugs. The module Millipede/Examples/Small/Seeded.lean
# holds a `kindOf` whose table holds 92 where it should hold 91 and an `upperOf` that leaves `z`
# in lower case, under the symbols of the right functions. The script makes those symbols weak
# in the objects of Basic and Upper and links them with the object of Seeded, so the calls reach
# the seeded functions, and the comparison must fail on the corpus of `kindOf` and on the input
# `mixed` of `upper`. The seeded functions of scripts/examples/seeded-wg.c replace `hchacha20` and
# `stampAfter` of the corpora `cookie` and `noise` in the same way. The script fails if a seeded bug goes unnoticed. The corpus `cursor` caught
# the seeded bug of `skipSpaces` skipping `!` where it should skip spaces.
#
# The compiled code of a module, its .ir file, is loaded by every module that imports it with
# `meta import`, so it must hold no body either. The script checks that the .ir file of every
# example and library module names no Core term `f.core` and no hidden definition `f_body` that
# holds a body: Lean stores each component of a name once, so the string appears in the file
# exactly when a compiled declaration has it in its name. The check catches the seeded leak of
# `addMpDef` compiling every definition, the Core term with the rest, as `addAndCompile` does.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
corpus=scripts/examples
clean=$work/clean
jobs=$work/jobs
lean_dir=$work/lean
mkdir -p "$jobs" "$lean_dir" "$clean/examples" "$clean/upper" "$clean/http" "$clean/capupper" \
  "$clean/targets" "$clean/line" "$clean/lz4" "$clean/kv" "$clean/kvclient" "$clean/ssh" "$clean/crc" \
  "$clean/gzip/c" "$clean/cat" "$clean/sums" "$clean/echo" "$clean/wg"

# Build the Lean modules, linker, C support objects, and the Rust wg harness concurrently.
lake build Millipede.Examples Millipede.Lib Millipede.Examples.Net.CrcRecords \
  Millipede.Examples.Small.Seeded MillipedeMulti Millipede.Examples.Wg.WgCookie \
  Millipede.Examples.Wg.WgResponder millipede-link >"$work/build.log" 2>&1 &
build_pid=$!
gcc -O1 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/sys.o" "$corpus/sys.c" &
sys_pid=$!
gcc -O2 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/bufio.o" "$corpus/bufio.c" &
bufio_pid=$!

# Build the harness of `wg` and print its path, or print nothing and say why on standard error when
# cargo is missing.
build_wg_harness() {
  [ -d "$HOME/.cargo/bin" ] && PATH="$HOME/.cargo/bin:$PATH"
  if ! command -v cargo >/dev/null; then
    echo "test-examples: cargo is not on the PATH, so wg is not run against boringtun" >&2
    return 0
  fi
  # one build directory per checkout, so a worktree never runs another worktree's harness
  local checkout
  checkout=$(pwd -P | cksum | cut -d' ' -f1)
  local target=${XDG_CACHE_HOME:-$HOME/.cache}/millipede/wg-harness-$checkout
  CARGO_TARGET_DIR=$target cargo build -q --release --locked \
    --manifest-path "$corpus/wg/Cargo.toml" >"$work/cargo.log" 2>&1 \
    || { cat "$work/cargo.log" >&2; return 1; }
  echo "$target/release/wg-harness"
}

(
  harness=$(build_wg_harness)
  rc=$?
  printf '%s\n' "$harness" >"$work/wg-harness.path"
  exit "$rc"
) &
wg_harness_pid=$!

wait "$sys_pid" || exit 1
wait "$bufio_pid" || exit 1
wait "$build_pid" || { grep -E 'error' "$work/build.log" | head; exit 1; }

# Write one Lean file per independent emit/build group so each runs in its own Lean process.
cat >"$lean_dir/examples.lean" <<EOF
import Millipede.Examples.Small.Basic
import Millipede.Examples.Features.ReaderB
import Millipede.Examples.Features.WireB
import Millipede.Examples.Crypto.Aead
import Millipede.Examples.Crypto.Record
import Millipede.Examples.Crypto.Hkdf
import Millipede.Examples.Crypto.X25519
import Millipede.Examples.Wg.WgCookie
import Millipede.Examples.Wg.WgResponder
import Millipede.Lib
mp emit Millipede.Examples.Small.Basic "$clean/examples/basic.o"
mp emit Millipede.Examples.Features.ReaderA "$clean/examples/readera.o"
mp emit Millipede.Examples.Features.ReaderB "$clean/examples/readerb.o"
mp emit Millipede.Examples.Features.WireA "$clean/examples/wirea.o"
mp emit Millipede.Examples.Features.WireB "$clean/examples/wireb.o"
mp emit Millipede.Examples.Crypto.CtA "$clean/examples/cta.o"
mp emit Millipede.Examples.Crypto.Poly1305 "$clean/examples/poly1305.o"
mp emit Millipede.Examples.Crypto.Aead "$clean/examples/aead.o"
mp emit Millipede.Examples.Crypto.Record "$clean/examples/record.o"
mp emit Millipede.Examples.Crypto.Blake2s "$clean/examples/blake2s.o"
mp emit Millipede.Examples.Crypto.Hkdf "$clean/examples/hkdf.o"
mp emit Millipede.Examples.Crypto.Field25519 "$clean/examples/field25519.o"
mp emit Millipede.Examples.Crypto.X25519 "$clean/examples/x25519.o"
mp emit Millipede.Examples.Wg.WgNoise "$clean/examples/wgnoise.o"
mp emit Millipede.Examples.Wg.WgHandshake "$clean/examples/wghandshake.o"
mp emit Millipede.Lib.Writer "$clean/examples/writer.o"
mp emit Millipede.Lib.Codec "$clean/examples/codec.o"
mp emit Millipede.Examples.Wg.WgCookie "$clean/examples/wgcookie.o"
mp emit Millipede.Examples.Wg.WgResponder "$clean/examples/wgresponder.o"
mp emit Millipede.Lib.Bump "$clean/examples/bump.o"
mp emit Millipede.Lib.Pool "$clean/examples/pool.o"
EOF
cat >"$lean_dir/upper.lean" <<EOF
import Millipede.Examples.Small.Upper
mp emit Millipede.Examples.Small.Upper "$clean/upper/upper.o"
mp build Millipede.Examples.upper "$clean/upper/upper.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/http.lean" <<EOF
import Millipede.Examples.Small.Http
mp emit Millipede.Examples.Small.Http "$clean/http/http.o"
mp build Millipede.Examples.http "$clean/http/http.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/capupper.lean" <<EOF
import Millipede.Examples.Small.CapUpper
mp emit Millipede.Examples.Small.CapUpper "$clean/capupper/capupper.o"
mp build Millipede.Examples.capUpper "$clean/capupper/upper.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/line.lean" <<EOF
import Millipede.Examples.Servers.LineServer
mp emit Millipede.Examples.Servers.LineProto "$clean/line/lineproto.o"
mp emit Millipede.Examples.Servers.LineServer "$clean/line/lineserver.o"
mp build Millipede.Examples.Line.lineServer "$clean/line/lineServer.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/kv.lean" <<EOF
import Millipede.Examples.Kv.KvServer
mp emit Millipede.Lib.Bytes "$clean/kv/bytes.o"
mp emit Millipede.Lib.Writer "$clean/kv/writer.o"
mp emit Millipede.Lib.Codec "$clean/kv/codec.o"
mp emit Millipede.Lib.Mono "$clean/kv/mono.o"
mp emit Millipede.Lib.Map "$clean/kv/map.o"
mp emit Millipede.Lib.Links "$clean/kv/links.o"
mp emit Millipede.Examples.Lru.LruCache "$clean/kv/lrucache.o"
mp emit Millipede.Examples.Kv.KvProto "$clean/kv/kvproto.o"
mp emit Millipede.Examples.Kv.KvStore "$clean/kv/kvstore.o"
mp emit Millipede.Examples.Kv.KvServer "$clean/kv/kvserver.o"
mp build Millipede.Examples.Kv.kv "$clean/kv/kv.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/kvclient.lean" <<EOF
import Millipede.Examples.Kv.KvClient
mp emit Millipede.Examples.Kv.KvClient "$clean/kvclient/kvclient.o"
mp build Millipede.Examples.Kv.Client.kvClient "$clean/kvclient/kvClient.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/ssh.lean" <<EOF
import Millipede.Examples.Ssh.SshServer
import Millipede.Examples.Ssh.SshClient
mp emit Millipede.Lib.Bytes "$clean/ssh/bytes.o"
mp emit Millipede.Lib.Writer "$clean/ssh/writer.o"
mp emit Millipede.Lib.Codec "$clean/ssh/codec.o"
mp emit Millipede.Lib.Sys "$clean/ssh/sys.o"
mp emit Millipede.Lib.Io "$clean/ssh/io.o"
mp emit Millipede.Lib.Args "$clean/ssh/args.o"
mp emit Millipede.Examples.Ssh.Base64 "$clean/ssh/base64.o"
mp emit Millipede.Examples.Ssh.Transport "$clean/ssh/transport.o"
mp emit Millipede.Examples.Ssh.KexAuth "$clean/ssh/kexauth.o"
mp emit Millipede.Examples.Ssh.Channel "$clean/ssh/channel.o"
mp emit Millipede.Examples.Ssh.Keys "$clean/ssh/keys.o"
mp emit Millipede.Examples.Ssh.Sftp "$clean/ssh/sftp.o"
mp emit Millipede.Examples.Ssh.Session "$clean/ssh/session.o"
mp emit Millipede.Examples.Ssh.SshServer "$clean/ssh/sshserver.o"
mp emit Millipede.Examples.Ssh.SshClient "$clean/ssh/sshclient.o"
mp build Millipede.Examples.Ssh.Server.sshServer "$clean/ssh/sshServer.run" c ["$work/sys.o"]
mp build Millipede.Examples.Ssh.Client.sshClient "$clean/ssh/sshClient.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/crc.lean" <<EOF
import Millipede.Examples.Net.CrcRecords
mp emit Millipede.Examples.Net.Ipv4 "$clean/crc/ipv4.o"
mp emit Millipede.Examples.Net.Udp "$clean/crc/udp.o"
mp emit Millipede.Examples.Net.CrcRecords "$clean/crc/crcrecords.o"
mp build Millipede.Examples.CrcRecords.crcRecords "$clean/crc/crcRecords.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/cat.lean" <<EOF
import Millipede.Examples.Small.Cat
mp emit Millipede.Lib.Io "$clean/cat/io.o"
mp emit Millipede.Lib.Args "$clean/cat/args.o"
mp emit Millipede.Examples.Small.Cat "$clean/cat/cat.o"
mp build Millipede.Examples.Cat.cat "$clean/cat/cat.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/sums.lean" <<EOF
import Millipede.Examples.Sums.Sums
mp emit Millipede.Lib.Bytes "$clean/sums/bytes.o"
mp emit Millipede.Examples.Net.Ipv4 "$clean/sums/ipv4.o"
mp emit Millipede.Examples.Net.Udp "$clean/sums/udp.o"
mp emit Millipede.Lib.Io "$clean/sums/io.o"
mp emit Millipede.Lib.Args "$clean/sums/args.o"
mp emit Millipede.Examples.Sums.Sums "$clean/sums/sums.o"
mp build Millipede.Examples.Sums.sums "$clean/sums/sums.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/echo.lean" <<EOF
import Millipede.Examples.Net.UdpEcho
mp build Millipede.Examples.UdpEcho.udpEcho "$clean/echo/udpEcho.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/wg.lean" <<EOF
import Millipede.Examples.Wg.Wg
mp emit Millipede.Lib.Io "$clean/wg/io.o"
mp emit Millipede.Lib.Args "$clean/wg/args.o"
mp emit Millipede.Lib.Bytes "$clean/wg/bytes.o"
mp emit Millipede.Lib.Writer "$clean/wg/writer.o"
mp emit Millipede.Lib.Codec "$clean/wg/codec.o"
mp emit Millipede.Examples.Crypto.CtA "$clean/wg/cta.o"
mp emit Millipede.Examples.Crypto.Poly1305 "$clean/wg/poly1305.o"
mp emit Millipede.Examples.Crypto.Aead "$clean/wg/aead.o"
mp emit Millipede.Examples.Crypto.Blake2s "$clean/wg/blake2s.o"
mp emit Millipede.Examples.Crypto.Hkdf "$clean/wg/hkdf.o"
mp emit Millipede.Examples.Crypto.Field25519 "$clean/wg/field25519.o"
mp emit Millipede.Examples.Crypto.X25519 "$clean/wg/x25519.o"
mp emit Millipede.Examples.Wg.WgNoise "$clean/wg/wgnoise.o"
mp emit Millipede.Examples.Wg.WgRoute "$clean/wg/wgroute.o"
mp emit Millipede.Examples.Wg.WgText "$clean/wg/wgtext.o"
mp emit Millipede.Examples.Wg.WgConfig "$clean/wg/wgconfig.o"
mp emit Millipede.Examples.Wg.WgCookie "$clean/wg/wgcookie.o"
mp emit Millipede.Examples.Wg.WgReplay "$clean/wg/wgreplay.o"
mp emit Millipede.Examples.Wg.WgHandshake "$clean/wg/wghandshake.o"
mp emit Millipede.Examples.Wg.WgResponder "$clean/wg/wgresponder.o"
mp emit Millipede.Examples.Wg.WgTransport "$clean/wg/wgtransport.o"
mp emit Millipede.Examples.Wg.WgIo "$clean/wg/wgio.o"
mp emit Millipede.Examples.Wg.WgSend "$clean/wg/wgsend.o"
mp emit Millipede.Examples.Wg.WgRecv "$clean/wg/wgrecv.o"
mp emit Millipede.Examples.Wg.WgTimers "$clean/wg/wgtimers.o"
mp emit Millipede.Examples.Wg.WgTable "$clean/wg/wgtable.o"
mp emit Millipede.Examples.Wg.WgSetup "$clean/wg/wgsetup.o"
mp emit Millipede.Examples.Wg.Wg "$clean/wg/wg.o"
mp build Millipede.Examples.Wg.wg "$clean/wg/wg.run" c ["$work/sys.o"]
EOF
cat >"$lean_dir/lz4c.lean" <<EOF
import Millipede.Examples.Lz4.Lz4
mp build Millipede.Examples.Lz4.lz4c "$clean/lz4/lz4c.run" c ["$work/bufio.o"]
EOF
cat >"$lean_dir/lz4d.lean" <<EOF
import Millipede.Examples.Lz4.Lz4
mp build Millipede.Examples.Lz4.lz4d "$clean/lz4/lz4d.run" c ["$work/bufio.o"]
EOF
cat >"$lean_dir/gunzip.lean" <<EOF
import Millipede.Examples.Gzip.GzipTool
mp emit Millipede.Lib.Bytes "$clean/gzip/bytes.o"
mp emit Millipede.Lib.Writer "$clean/gzip/writer.o"
mp emit Millipede.Lib.Codec "$clean/gzip/codec.o"
mp emit Millipede.Lib.BitReader "$clean/gzip/bitreader.o"
mp emit Millipede.Lib.Crc32 "$clean/gzip/crc32.o"
mp emit Millipede.Examples.Lz4.Lz4Encode "$clean/gzip/lz4encode.o"
mp emit Millipede.Examples.Gzip.Huffman "$clean/gzip/huffman.o"
mp emit Millipede.Examples.Gzip.Inflate "$clean/gzip/inflate.o"
mp emit Millipede.Examples.Gzip.Gzip "$clean/gzip/gzip.o"
mp emit Millipede.Examples.Gzip.Deflate "$clean/gzip/deflate.o"
mp emit Millipede.Examples.Gzip.GzipTool "$clean/gzip/gziptool.o"
mp build Millipede.Examples.Deflate.gunzip "$clean/gzip/gunzip.run" c ["$work/bufio.o"]
EOF
cat >"$lean_dir/gzip.lean" <<EOF
import Millipede.Examples.Gzip.GzipTool
mp build Millipede.Examples.Deflate.gzip "$clean/gzip/c/gzip.run" c ["$work/bufio.o"]
EOF
cat >"$lean_dir/targets.lean" <<EOF
import Millipede.Examples.Features.GenericC
mp emit Millipede.Examples.Features.GenericA "$clean/targets/a.o"
mp emit Millipede.Examples.Features.GenericB "$clean/targets/b.o"
mp emit Millipede.Examples.Features.GenericC "$clean/targets/c.o"
mp build Millipede.Examples.Generic.generic "$clean/targets/x86_64-linux" unproved
mp build Millipede.Examples.Generic.generic "$clean/targets/aarch64-linux" unproved target "aarch64-linux"
mp build Millipede.Examples.Generic.generic "$clean/targets/riscv64-linux" unproved target "riscv64-linux"
mp build Millipede.Examples.Generic.generic "$clean/targets/arm64-macos" unproved target "arm64-macos"
mp build Millipede.Examples.Generic.generic "$clean/targets/x86_64-windows.exe" unproved target "x86_64-windows"
open Lean Elab Command Millipede Millipede.Meta in
run_cmd do
  let progName : Name := "Millipede.Examples.Generic.generic".toName
  let some declared := (programExt.getState (← getEnv)).find? progName
    | throwError "generic not found"
  for targetName in ["x86_64-linux", "aarch64-linux", "riscv64-linux", "arm64-macos", "x86_64-windows"] do
    let some toolchain := toolchainNamed? targetName | throwError "no toolchain {targetName}"
    let linked ← declared.units.mapM (linkedUnit .missing toolchain)
    let units ← match Driver.withInstances toolchain (linked.map (·.1)) with
      | .ok units => pure units
      | .error msg => throwError "{targetName}: {msg}"
    let rootBytes := declared.entry.root.size toolchain.width
    let stub ← match toolchain.entryStub { init := declared.entry.init, step := declared.entry.step, rootBytes } with
      | .ok s => pure s
      | .error msg => throwError "{targetName}: {msg}"
    let objects := units.map (·.object) ++ [stub]
    IO.FS.createDirAll s!"$clean/targets/objs/{targetName}"
    for (obj, idx) in objects.zipIdx do
      Emit.writeObjectFile s!"$clean/targets/objs/{targetName}/{idx}.o" obj toolchain.objectFormat
EOF
printf 'import Millipede.Examples.Small.Seeded\nmp emit Millipede.Examples.Small.Seeded "%s"\n' \
  "$work/seeded.o" >"$lean_dir/seeded.lean"
printf 'import Millipede.Examples.Small.Upper\nmp build Millipede.Examples.upper "%s" target "aarch64-linux"\n' \
  "$work/refused" >"$lean_dir/refused.lean"

# Run one Lean file from $lean_dir, capturing errors on failure.
run_emit() {
  local name=$1
  if ! lake env lean "$lean_dir/$name.lean" >"$jobs/$name.emit.log" 2>&1; then
    grep -E 'error' "$jobs/$name.emit.log" | head
    return 1
  fi
}

# Link the harness from the objects in DIR and print the name of each corpus whose results differ
# from the reference's.
run_examples() {
  local dir=$1
  gcc -O1 -o "$dir/harness" "$corpus/harness.c" "$dir"/*.o || { echo "link"; return; }
  local pids=() names=() input name
  for input in "$corpus"/*.in; do
    name=$(basename "$input" .in)
    names+=("$name")
    (
      python3 -I "$corpus/reference.py" "$name" <"$input" >"$dir/$name.expect"
      if ! timeout 10 "$dir/harness" "$name" <"$input" >"$dir/$name.got" 2>&1 \
          || ! cmp -s "$dir/$name.expect" "$dir/$name.got"; then
        echo "$name" >"$dir/$name.res"
      fi
    ) &
    pids+=($!)
  done
  for i in "${!pids[@]}"; do
    wait "${pids[$i]}"
    if [ -s "$dir/${names[$i]}.res" ]; then cat "$dir/${names[$i]}.res"; fi
  done
}

# Link the reactor P with gcc from the objects in DIR, which holds the object of P's entry that
# `mp build` wrote, and run it and DIR/P.run, when Millipede's linker built one, on each input of
# scripts/examples/P. Print P/NAME for each input on which an output or exit status differs from
# the reference's.
run_reactor() {
  local dir=$1 program=$2
  gcc -nostdlib -static -o "$dir/$program.gcc" "$dir"/*.o "$work/sys.o" \
    || { echo "$program-link"; return 0; }
  local pids=() names=() input name
  for input in "$corpus/$program"/*.txt; do
    name=$(basename "$input" .txt)
    names+=("$name")
    (
      python3 -I "$corpus/reference.py" "$program" <"$input" >"$dir/$name.expect"
      local expected=$?
      local exe
      for exe in "$dir/$program.gcc" "$dir/$program.run"; do
        [ -e "$exe" ] || continue
        timeout 10 "$exe" <"$input" >"$dir/$name.got"
        if [ "$?" != "$expected" ] || ! cmp -s "$dir/$name.expect" "$dir/$name.got"; then
          echo "$program/$name" >>"$dir/$name.res"
        fi
      done
    ) &
    pids+=($!)
  done
  for i in "${!pids[@]}"; do
    wait "${pids[$i]}"
    if [ -s "$dir/${names[$i]}.res" ]; then cat "$dir/${names[$i]}.res"; fi
  done
}

# Print lz4/NAME for each file of the corpus that does not come back unchanged through `lz4c` and
# `lz4d`, or through the reference on one side, and lz4/mutated/SEED for each corrupted frame on
# which `lz4d` fails other than by exiting with 0, 1 or 2.
run_lz4() {
  local dir=$clean/lz4 ref="python3 -I $corpus/lz4ref.py"
  mkdir -p "$dir/in"
  $ref corpus "$dir/in"
  local pids=() names=() input name limit
  limit=$(nproc 2>/dev/null || echo 4)
  for input in "$dir/in"/*; do
    while [ "$(jobs -rp | wc -l)" -ge "$limit" ]; do wait -n 2>/dev/null || true; done
    name=$(basename "$input")
    names+=("$name")
    (
      timeout 20 "$dir/lz4c.run" <"$input" >"$dir/$name.lz" \
        && timeout 20 "$dir/lz4d.run" <"$dir/$name.lz" >"$dir/$name.got" \
        && cmp -s "$input" "$dir/$name.got" || echo "lz4/$name" >>"$dir/$name.res"
      $ref unframe <"$dir/$name.lz" >"$dir/$name.ref"
      case $? in 77) ;; 0) cmp -s "$input" "$dir/$name.ref" || echo "lz4/$name-to-liblz4" >>"$dir/$name.res" ;;
        *) echo "lz4/$name-to-liblz4" >>"$dir/$name.res" ;; esac
      $ref frame <"$input" >"$dir/$name.rlz"
      [ $? = 77 ] || { timeout 20 "$dir/lz4d.run" <"$dir/$name.rlz" >"$dir/$name.rgot" \
        && cmp -s "$input" "$dir/$name.rgot"; } || echo "lz4/$name-from-liblz4" >>"$dir/$name.res"
    ) &
    pids+=($!)
  done
  for i in "${!pids[@]}"; do
    wait "${pids[$i]}"
    if [ -s "$dir/${names[$i]}.res" ]; then cat "$dir/${names[$i]}.res"; fi
  done
  local mpids=() seed
  for seed in $(seq 1 60); do
    (
      $ref mutate "$seed" <"$dir/text.lz" >"$dir/mutated-$seed.lz"
      timeout 10 "$dir/lz4d.run" <"$dir/mutated-$seed.lz" >/dev/null
      case $? in 0|1|2) ;; *) echo "lz4/mutated/$seed" >"$dir/mut-$seed.res" ;; esac
    ) &
    mpids+=($!)
  done
  for seed in $(seq 1 60); do
    wait "${mpids[$((seed - 1))]}"
    if [ -s "$dir/mut-$seed.res" ]; then cat "$dir/mut-$seed.res"; fi
  done
}

# Print cat/NAME for each copy of `cat` that differs from its input or exits other than with 0,
# and sums/big for a run of `sums` on the file of 3 MiB that differs from the reference's.
run_cat() {
  local dir=$clean/cat
  gcc -nostdlib -static -o "$dir/cat.gcc" "$dir"/*.o "$work/sys.o" || { echo "cat-link"; return 0; }
  python3 -I -c 'import random, sys; sys.stdout.buffer.write(random.Random(5).randbytes(3 << 20) + b"end\n")' \
    >"$dir/big.in"
  : >"$dir/empty.in"
  for exe in "$dir/cat.run" "$dir/cat.gcc"; do
    for input in big empty; do
      timeout 20 "$exe" <"$dir/$input.in" >"$dir/$input.got" && cmp -s "$dir/$input.in" "$dir/$input.got" \
        || echo "cat/$input-stdin"
      timeout 20 "$exe" "$dir/$input.in" >"$dir/$input.got" && cmp -s "$dir/$input.in" "$dir/$input.got" \
        || echo "cat/$input-path"
    done
    { timeout 20 "$exe" <"$dir/big.in" | timeout 20 "$exe" >"$dir/big.got"; } \
      && cmp -s "$dir/big.in" "$dir/big.got" || echo "cat/big-pipe"
    timeout 10 "$exe" "$dir/missing" >/dev/null
    [ $? = 1 ] || echo "cat/missing"
  done
  python3 -I "$corpus/reference.py" sums <"$dir/big.in" >"$dir/sums.expect"
  timeout 20 "$clean/sums/sums.run" "$dir/big.in" >"$dir/sums.got" \
    && cmp -s "$dir/sums.expect" "$dir/sums.got" || echo "sums/big"
}

# Print gzip/NAME for each file of the corpus that does not come back unchanged through `gzip -c`
# and the executable GUNZIP, or through the `gzip` in DIR and `gzip -dc`, and gzip/mutated/SEED for
# each corrupted copy that GUNZIP does not refuse with status 1 or 2. Without a `gzip` in DIR,
# only the corrupted copies are tried, which is how the seeded link runs.
run_gzip() {
  local dir=$1 gunzip=$2
  mkdir -p "$dir/in" "$dir/out"
  python3 -I "$corpus/gzipcorpus.py" corpus "$dir/in"
  local pids=() names=() input name limit
  limit=$(nproc 2>/dev/null || echo 4)
  for input in "$dir/in"/*; do
    while [ "$(jobs -rp | wc -l)" -ge "$limit" ]; do wait -n 2>/dev/null || true; done
    name=$(basename "$input")
    names+=("$name")
    (
      gzip -c "$input" >"$dir/out/$name.gz"
      [ -e "$dir/c/gzip.run" ] || exit 0
      timeout 45 "$gunzip" <"$dir/out/$name.gz" >"$dir/out/$name.got" \
        && cmp -s "$input" "$dir/out/$name.got" || echo "gzip/$name" >>"$dir/out/$name.res"
      timeout 45 "$dir/c/gzip.run" <"$input" >"$dir/out/$name.ours" \
        && gzip -dc <"$dir/out/$name.ours" >"$dir/out/$name.back" \
        && cmp -s "$input" "$dir/out/$name.back" || echo "gzip/$name-to-gzip" >>"$dir/out/$name.res"
    ) &
    pids+=($!)
  done
  for i in "${!pids[@]}"; do
    wait "${pids[$i]}"
    if [ -s "$dir/out/${names[$i]}.res" ]; then cat "$dir/out/${names[$i]}.res"; fi
  done
  if [ -e "$dir/c/gzip.run" ]; then
    gzip -1 -c <"$dir/in/large" >"$dir/out/fast.gz" &
    local p1=$!
    gzip -9 -c <"$dir/in/text" >"$dir/out/best.gz" &
    local p2=$!
    cat "$dir/out/text.gz" "$dir/out/binary.gz" >"$dir/out/two.gz" &
    local p3=$!
    cat "$dir/in/text" "$dir/in/binary" >"$dir/out/two" &
    local p4=$!
    wait "$p1" "$p2" "$p3" "$p4"
    local fpids=() pair
    for pair in fast:in/large best:in/text two:out/two; do
      (
        timeout 45 "$gunzip" <"$dir/out/${pair%%:*}.gz" | cmp -s "$dir/${pair##*:}" - \
          || echo "gzip/${pair%%:*}" >"$dir/out/pair-${pair%%:*}.res"
      ) &
      fpids+=($!)
    done
    local idx=0
    for pair in fast:in/large best:in/text two:out/two; do
      wait "${fpids[$idx]}"
      if [ -s "$dir/out/pair-${pair%%:*}.res" ]; then cat "$dir/out/pair-${pair%%:*}.res"; fi
      idx=$((idx + 1))
    done
  fi
  local mpids=() seed
  for seed in $(seq 1 40); do
    while [ "$(jobs -rp | wc -l)" -ge "$limit" ]; do wait -n 2>/dev/null || true; done
    (
      python3 -I "$corpus/gzipcorpus.py" mutate "$seed" <"$dir/out/text.gz" >"$dir/out/mutated-$seed.gz"
      timeout 10 "$gunzip" <"$dir/out/mutated-$seed.gz" >/dev/null
      case $? in 1|2) ;; *) echo "gzip/mutated/$seed" >"$dir/out/mut-$seed.res" ;; esac
    ) &
    mpids+=($!)
  done
  for seed in $(seq 1 40); do
    wait "${mpids[$((seed - 1))]}"
    if [ -s "$dir/out/mut-$seed.res" ]; then cat "$dir/out/mut-$seed.res"; fi
  done
}

# Print wg for a run of `wg` against boringtun that fails, and wg/seeded-SEED for each seeded link
# whose run the harness passes. Each seeded link is a copy of the objects of `wg` in which one
# symbol is weak, linked by gcc with scripts/examples/wg/seeded.c built with -DSEED_SEED.
run_wg() {
  local harness=$1
  [ -n "$harness" ] || return 0
  local wpids=()
  (
    if ! timeout 60 "$harness" "$clean/wg/wg.run" >"$clean/wg/run.log" 2>&1; then
      cat "$clean/wg/run.log" >&2; echo wg >"$clean/wg/main.res"
    fi
  ) &
  wpids+=($!)
  local pairs=(MAC:Millipede.Examples.Wg.mac1:wgnoise.o TAG:Millipede.Examples.Aead.tagHolds:aead.o WINDOW:Millipede.Examples.Wg.fresh:wgreplay.o)
  local pair
  for pair in "${pairs[@]}"; do
    (
      local seed=${pair%%:*} rest=${pair#*:}
      local dir=$work/wg-$seed
      mkdir -p "$dir"
      cp "$clean/wg"/*.o "$dir/"
      objcopy --weaken-symbol="${rest%%:*}" "$dir/${rest##*:}"
      gcc -O1 -ffreestanding -fno-stack-protector -fcf-protection=none -DSEED_$seed \
        -c -o "$dir/seeded.o" "$corpus/wg/seeded.c" \
        && gcc -nostdlib -static -o "$dir/wg" "$dir"/*.o "$work/sys.o" \
        || { echo "wg/seeded-$seed-link" >"$dir/res"; exit 0; }
      timeout 60 "$harness" --main "$dir/wg" >"$dir/run.log" 2>&1 && echo "wg/seeded-$seed" >"$dir/res"
      true
    ) &
    wpids+=($!)
  done
  wait "${wpids[0]}"
  if [ -s "$clean/wg/main.res" ]; then cat "$clean/wg/main.res"; fi
  local idx=1
  for pair in "${pairs[@]}"; do
    local seed=${pair%%:*}
    wait "${wpids[$idx]}"
    if [ -s "$work/wg-$seed/res" ]; then cat "$work/wg-$seed/res"; fi
    idx=$((idx + 1))
  done
}

# Run the executable of the target $1 under the emulator $2 and print its output and exit status.
run_target() { timeout 20 $2 "$clean/targets/$1" 2>&1; echo "exit $?"; }

# Launch every emit/build job directly from the parent shell so every `wait` operates on direct children.
(
  for source in Millipede/Examples/*/*.lean Millipede/Lib/*.lean; do
    ir=.lake/build/lib/lean/${source%.lean}.ir
    if [ ! -e "$ir" ]; then
      echo "test-examples: $ir is missing"
    elif strings "$ir" | grep -qxE 'core|.*_body'; then
      echo "test-examples: the compiled code $ir holds a body"
    fi
  done >"$jobs/ir.msg"
) &
p_ir=$!

run_emit wg >"$jobs/wg.emit.err" 2>&1 &
p_wg_emit=$!
run_emit gunzip >"$jobs/gunzip.emit.err" 2>&1 &
p_gunzip_emit=$!
run_emit gzip >"$jobs/gzip.emit.err" 2>&1 &
p_gzip_emit=$!
run_emit lz4c >"$jobs/lz4c.emit.err" 2>&1 &
p_lz4c_emit=$!
run_emit lz4d >"$jobs/lz4d.emit.err" 2>&1 &
p_lz4d_emit=$!
run_emit crc >"$jobs/crc.emit.err" 2>&1 &
p_crc_emit=$!
run_emit kv >"$jobs/kv.emit.err" 2>&1 &
p_kv_emit=$!
run_emit sums >"$jobs/sums.emit.err" 2>&1 &
p_sums_emit=$!
run_emit examples >"$jobs/examples.emit.err" 2>&1 &
p_examples_emit=$!
run_emit cat >"$jobs/cat.emit.err" 2>&1 &
p_cat_emit=$!
run_emit targets >"$jobs/targets.emit.err" 2>&1 &
p_targets_emit=$!
run_emit echo >"$jobs/echo.emit.err" 2>&1 &
p_echo_emit=$!
run_emit kvclient >"$jobs/kvclient.emit.err" 2>&1 &
p_kvclient_emit=$!
run_emit ssh >"$jobs/ssh.emit.err" 2>&1 &
p_ssh_emit=$!
run_emit line >"$jobs/line.emit.err" 2>&1 &
p_line_emit=$!
run_emit capupper >"$jobs/capupper.emit.err" 2>&1 &
p_capupper_emit=$!
run_emit http >"$jobs/http.emit.err" 2>&1 &
p_http_emit=$!
run_emit upper >"$jobs/upper.emit.err" 2>&1 &
p_upper_emit=$!
run_emit seeded >"$jobs/seeded.emit.err" 2>&1 &
p_seeded_emit=$!

(
  if ! lake env lean "$lean_dir/refused.lean" 2>&1 | grep -q 'not compiled for aarch64-linux'; then
    echo "test-examples: a unit was linked with another target's" >"$jobs/refused.msg"
  fi
) &
p_refused=$!

emit_ok=0
run_pids=()

wait "$p_seeded_emit" || emit_ok=1
wait "$p_upper_emit" || emit_ok=1
if [ "$emit_ok" = 0 ]; then
  run_reactor "$clean/upper" upper >"$jobs/upper.names" &
  run_pids+=($!)
  (
    mkdir -p "$work/seeded/upper"
    cp "$clean/upper"/*.o "$work/seeded/upper/"
    objcopy --weaken-symbol=Millipede.Examples.upperOf "$work/seeded/upper/upper.o"
    cp "$work/seeded.o" "$work/seeded/upper/"
    run_reactor "$work/seeded/upper" upper >"$jobs/seeded-upper.names"
  ) &
  run_pids+=($!)
fi

if wait "$p_http_emit"; then
  run_reactor "$clean/http" http >"$jobs/http.names" &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_capupper_emit"; then
  run_reactor "$clean/capupper" upper >"$jobs/capupper.names" &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_line_emit"; then
  (
    run_reactor "$clean/line" lineServer >"$jobs/line.names"
    if ! grep -q '^extern contract: mp_readbyte' "$clean/line/lineServer.run.ledger"; then
      echo "test-examples: the ledger of lineServer does not list the contract of mp_readbyte" >"$jobs/line.msg"
    fi
  ) &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_echo_emit"; then
  (
    if ! python3 -I "$corpus/udpecho.py" "$clean/echo/udpEcho.run"; then
      echo udpEcho >"$jobs/echo.names"
    fi
  ) &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_targets_emit"; then
  (
    linker=.lake/build/bin/millipede-link
    qemu_a64=$(command -v qemu-aarch64 || echo /usr/bin/qemu-aarch64)
    qemu_rv64=$(command -v qemu-riscv64 || echo /usr/bin/qemu-riscv64)
    if ! "$linker" -o "$clean/targets/x86_64-linux.emit.link" "$clean/targets/a.o" \
        "$clean/targets"/x86_64-linux.inst*.o "$clean/targets/b.o" "$clean/targets/c.o" \
        "$clean/targets/x86_64-linux.entry.o"; then
      echo "test-examples: millipede-link failed on x86_64-linux emit objects" >>"$jobs/tgt-link.msg"
    fi
    for tgt in x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows; do
      ext=""
      [ "$tgt" = x86_64-windows ] && ext=".exe"
      objs=$(ls "$clean/targets/objs/$tgt"/*.o | sort -V)
      if ! "$linker" -o "$clean/targets/$tgt.link$ext" $objs; then
        echo "test-examples: millipede-link failed on $tgt" >>"$jobs/tgt-link.msg"
      fi
      if "$linker" -o "$clean/targets/$tgt.bad" "$clean/targets/objs/$tgt/6.o" \
          "$clean/targets/objs/$tgt/0.o" 2>/dev/null; then
        echo "test-examples: millipede-link accepted misordered objects for $tgt" >>"$jobs/tgt-link.msg"
      fi
    done
    (
      expect=$(run_target x86_64-linux "")
      if [ "$expect" != "exit 31" ]; then
        echo "test-examples: generic for x86_64-linux gave: $expect" >"$jobs/tgt-x64.msg"
      fi
      printf '%s' "$expect" >"$work/targets.expect"
      for exe in x86_64-linux.link x86_64-linux.emit.link; do
        [ -e "$clean/targets/$exe" ] || continue
        got=$(run_target "$exe" "")
        if [ "$got" != "$expect" ]; then
          echo "test-examples: generic $exe gave: $got" >>"$jobs/tgt-link.msg"
        fi
      done
    ) &
    p_x64=$!
    (
      got=$(run_target aarch64-linux "$qemu_a64")
      printf '%s' "$got" >"$work/targets.a64"
      if [ -e "$clean/targets/aarch64-linux.link" ]; then
        run_target aarch64-linux.link "$qemu_a64" >"$work/targets.a64_link"
      fi
    ) &
    p_a64=$!
    (
      got=$(run_target riscv64-linux "$qemu_rv64")
      printf '%s' "$got" >"$work/targets.rv64"
      if [ -e "$clean/targets/riscv64-linux.link" ]; then
        run_target riscv64-linux.link "$qemu_rv64" >"$work/targets.rv64_link"
      fi
    ) &
    p_rv64=$!
    (
      if command -v wine >/dev/null; then
        mkdir -p "$work/xdg" && chmod 700 "$work/xdg"
        export WINEPREFIX="$work/wine" XDG_RUNTIME_DIR="$work/xdg" WINEDEBUG=-all \
          WINEDLLOVERRIDES="mscoree,mshtml=;winemenubuilder.exe=d"
        unset DISPLAY WAYLAND_DISPLAY
        probe=0
        timeout 30 wine cmd /c exit 42 >/dev/null 2>&1 || probe=$?
        if [ "$probe" -eq 42 ]; then
          echo yes >"$work/targets.wine_ok"
          { timeout 20 wine "$clean/targets/x86_64-windows.exe" 2>/dev/null; echo "exit $?"; } >"$work/targets.win"
          if [ -e "$clean/targets/x86_64-windows.link.exe" ]; then
            { timeout 20 wine "$clean/targets/x86_64-windows.link.exe" 2>/dev/null; echo "exit $?"; } >"$work/targets.win_link"
          fi
        else
          echo no >"$work/targets.wine_ok"
          echo "test-examples: wine does not run 64-bit PE here; checking Windows files only" >&2
        fi
      else
        echo no >"$work/targets.wine_ok"
      fi
    ) &
    p_win=$!
    wait "$p_x64" "$p_a64" "$p_rv64" "$p_win"
    expect=$(cat "$work/targets.expect")
    for arch in aarch64-linux:a64 riscv64-linux:rv64; do
      got=$(cat "$work/targets.${arch##*:}")
      if [ "$got" != "$expect" ]; then
        echo "test-examples: generic for ${arch%%:*} differs from x86_64-linux: $got" >>"$jobs/tgt-emu.msg"
      fi
      if [ -f "$work/targets.${arch##*:}_link" ]; then
        got=$(cat "$work/targets.${arch##*:}_link")
        if [ "$got" != "$expect" ]; then
          echo "test-examples: millipede-link generic for ${arch%%:*} differs from x86_64-linux: $got" >>"$jobs/tgt-link.msg"
        fi
      fi
    done
    if [ "$(cat "$work/targets.wine_ok")" = yes ]; then
      got=$(cat "$work/targets.win")
      if [ "$got" != "$expect" ]; then
        echo "test-examples: generic for x86_64-windows differs from x86_64-linux: $got" >>"$jobs/tgt-emu.msg"
      fi
      if [ -f "$work/targets.win_link" ]; then
        got=$(cat "$work/targets.win_link")
        if [ "$got" != "$expect" ]; then
          echo "test-examples: millipede-link generic for x86_64-windows differs from x86_64-linux: $got" >>"$jobs/tgt-link.msg"
        fi
      fi
    fi
    for exe in x86_64-linux x86_64-linux.link x86_64-linux.emit.link; do
      file "$clean/targets/$exe" | grep -q 'ELF 64-bit.*x86-64' || echo "test-examples: $exe file" >>"$jobs/tgt-file.msg"
    done
    for exe in aarch64-linux aarch64-linux.link; do
      file "$clean/targets/$exe" | grep -q 'ARM aarch64' || echo "test-examples: $exe file" >>"$jobs/tgt-file.msg"
    done
    for exe in riscv64-linux riscv64-linux.link; do
      file "$clean/targets/$exe" | grep -q 'RISC-V' || echo "test-examples: $exe file" >>"$jobs/tgt-file.msg"
    done
    for exe in arm64-macos arm64-macos.link; do
      file "$clean/targets/$exe" | grep -q 'Mach-O.*arm64' || echo "test-examples: $exe file" >>"$jobs/tgt-file.msg"
    done
    for exe in x86_64-windows.exe x86_64-windows.link.exe; do
      file "$clean/targets/$exe" | grep -q 'PE32+.*x86-64' || echo "test-examples: $exe file" >>"$jobs/tgt-file.msg"
    done
    grep -q '^entry code: X64\.reactorInstrs, run by ' "$clean/targets/x86_64-linux.ledger" \
      || echo "test-examples: x86_64-linux ledger missing entry code" >>"$jobs/tgt-ledger.msg"
    grep -q '^entry code: A64\.reactorInstrs, run by ' "$clean/targets/aarch64-linux.ledger" \
      || echo "test-examples: aarch64-linux ledger missing entry code" >>"$jobs/tgt-ledger.msg"
    grep -q '^entry code: RV64\.reactorInstrs, run by ' "$clean/targets/riscv64-linux.ledger" \
      || echo "test-examples: riscv64-linux ledger missing entry code" >>"$jobs/tgt-ledger.msg"
    grep -qE '^entry code: .+' "$clean/targets/arm64-macos.ledger" \
      || echo "test-examples: arm64-macos ledger missing entry code" >>"$jobs/tgt-ledger.msg"
    grep -qE '^entry code: .+' "$clean/targets/x86_64-windows.exe.ledger" \
      || echo "test-examples: x86_64-windows ledger missing entry code" >>"$jobs/tgt-ledger.msg"
  ) &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_examples_emit"; then
  run_examples "$clean/examples" >"$jobs/examples.names" &
  run_pids+=($!)
  if nm "$clean/examples/wirea.o" "$clean/examples/wireb.o" | grep -q stickyPut; then
    echo "test-examples: the object of WireA or WireB names stickyPut" >"$jobs/sticky.msg"
  fi
  if [ "$emit_ok" = 0 ]; then
    (
      mkdir -p "$work/seeded/examples"
      cp "$clean/examples"/*.o "$work/seeded/examples/"
      objcopy --weaken-symbol=Millipede.Examples.kindOf "$work/seeded/examples/basic.o"
      objcopy --weaken-symbol=Millipede.Examples.Wg.hchacha20 "$work/seeded/examples/wgcookie.o"
      objcopy --weaken-symbol=Millipede.Examples.Wg.stampAfter "$work/seeded/examples/wgresponder.o"
      gcc -O1 -c -o "$work/seeded/examples/seededwg.o" "$corpus/seeded-wg.c" || exit 1
      cp "$work/seeded.o" "$work/seeded/examples/"
      run_examples "$work/seeded/examples" >"$jobs/seeded-examples.names"
    ) &
    run_pids+=($!)
  fi
else emit_ok=1; fi

kv_ok=0
if wait "$p_kv_emit"; then
  run_reactor "$clean/kv" kv >"$jobs/kv.names" &
  run_pids+=($!)
else kv_ok=1; emit_ok=1; fi
if wait "$p_kvclient_emit" && [ "$kv_ok" = 0 ]; then
  pair="python3 -I $corpus/kvpair.py $clean/kv/kv.run $clean/kvclient/kvClient.run"
  (
    got=$($pair)
    if [ "$got" != "server 0 client 0 reference agrees" ]; then
      echo "test-examples: kvClient against kv gave: $got" >"$jobs/kvpair0.msg"
    fi
  ) &
  run_pids+=($!)
  (
    got=$($pair 32)
    if [ "$got" != "server 0 client 1 reference agrees" ]; then
      echo "test-examples: kvClient did not report a flipped byte: $got" >"$jobs/kvpair1.msg"
    fi
  ) &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_ssh_emit"; then
  (
    mkfifo "$clean/ssh/c2s" "$clean/ssh/s2c"
    timeout 15s "$clean/ssh/sshServer.run" >"$clean/ssh/s2c" <"$clean/ssh/c2s" &
    sp=$!
    timeout 15s "$clean/ssh/sshClient.run" <"$clean/ssh/s2c" >"$clean/ssh/c2s" &
    cp=$!
    wait "$sp"; src=$?
    wait "$cp"; crc=$?
    if [ "$src" -ne 0 ] || [ "$crc" -ne 0 ]; then
      echo "test-examples: sshClient against sshServer gave server=$src client=$crc" >"$jobs/ssh.msg"
    elif printf 'NOT-AN-SSH-BANNER\r\n' | "$clean/ssh/sshServer.run" >"$clean/ssh/bad_out" 2>/dev/null; then
      echo "test-examples: sshServer accepted malformed banner" >"$jobs/ssh.msg"
    elif ! python3 - "$clean/ssh/sshServer.run" "$clean/ssh/sshClient.run" <<'PY'
import os, subprocess, sys, threading
server, client = sys.argv[1], sys.argv[2]

def run_mitm(tamper_dir, skip_pkts, tamper_offset):
    c2s_r, c2s_w = os.pipe()
    s2c_r, s2c_w = os.pipe()
    srv_in_r, srv_in_w = os.pipe()
    cli_in_r, cli_in_w = os.pipe()
    srv = subprocess.Popen([server], stdin=srv_in_r, stdout=s2c_w)
    cli = subprocess.Popen([client], stdin=cli_in_r, stdout=c2s_w)
    for fd in (srv_in_r, s2c_w, cli_in_r, c2s_w):
        os.close(fd)
    did_tamper = [False]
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
                            if len(buf) > tamper_offset:
                                buf[tamper_offset] ^= 1
                                tampered = True
                                did_tamper[0] = True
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
    return did_tamper[0] and srv_rc != 0 and cli_rc != 0

if not run_mitm("c2s", 3, 8) or not run_mitm("s2c", 1, 100):
    sys.exit(1)
PY
    then
      echo "test-examples: sshServer/sshClient tamper-rejection negative test failed" >"$jobs/ssh.msg"
    fi
  ) &
  run_pids+=($!)
else emit_ok=1; fi

sums_ok=0
if wait "$p_sums_emit"; then
  run_reactor "$clean/sums" sums >"$jobs/sums.names" &
  run_pids+=($!)
else sums_ok=1; emit_ok=1; fi
if wait "$p_cat_emit" && [ "$sums_ok" = 0 ]; then
  run_cat >"$jobs/cat.names" &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_crc_emit"; then
  (
    run_reactor "$clean/crc" crcRecords >"$jobs/crc.names"
    bound=$(sed -n 's/^instruction bound per step: //p' "$clean/crc/crcRecords.run.ledger")
    if ! [ "${bound:-17179869184}" -lt 17179869184 ] 2>/dev/null; then
      echo "test-examples: the step bound of crcRecords is ${bound:-missing}" >"$jobs/crc.msg"
    fi
  ) &
  run_pids+=($!)
else emit_ok=1; fi

lz4_ok=0
wait "$p_lz4c_emit" || lz4_ok=1
wait "$p_lz4d_emit" || lz4_ok=1
if [ "$lz4_ok" = 0 ]; then
  run_lz4 >"$jobs/lz4.names" &
  run_pids+=($!)
else emit_ok=1; fi

gunzip_ok=0
if wait "$p_gunzip_emit"; then
  (
    mkdir -p "$work/seeded/gzip"
    cp "$clean/gzip"/*.o "$work/seeded/gzip/"
    objcopy --weaken-symbol=Millipede.Examples.Deflate.verdict "$work/seeded/gzip/gzip.o"
    cp "$work/seeded.o" "$work/seeded/gzip/"
    if ! gcc -nostdlib -static -o "$work/seeded/gzip/gunzip" "$work/seeded/gzip"/*.o "$work/bufio.o"; then
      echo "test-examples: the seeded gunzip does not link" >"$jobs/seeded-gzip-link.msg"
    fi
    run_gzip "$work/seeded/gzip" "$work/seeded/gzip/gunzip" >"$jobs/seeded-gzip.names"
  ) &
  run_pids+=($!)
else gunzip_ok=1; emit_ok=1; fi
if wait "$p_gzip_emit" && [ "$gunzip_ok" = 0 ]; then
  run_gzip "$clean/gzip" "$clean/gzip/gunzip.run" >"$jobs/gzip.names" &
  run_pids+=($!)
else emit_ok=1; fi

if wait "$p_wg_emit"; then
  if wait "$wg_harness_pid"; then
    wg_harness=$(cat "$work/wg-harness.path")
    run_wg "$wg_harness" >"$jobs/wg.names" &
    run_pids+=($!)
  else
    echo wg-harness >"$jobs/wg.names"
  fi
else emit_ok=1; fi

wait "$p_ir" "$p_refused"
for rp in "${run_pids[@]}"; do
  wait "$rp" || emit_ok=1
done

if [ "$emit_ok" != 0 ]; then
  for err in "$jobs"/*.emit.err; do
    [ -s "$err" ] && cat "$err"
  done
  exit 1
fi

status=0
if [ -s "$jobs/ir.msg" ]; then
  cat "$jobs/ir.msg"
  status=1
fi
for name in $(for f in "$jobs/examples.names" "$jobs/upper.names" "$jobs/http.names" \
    "$jobs/capupper.names" "$jobs/line.names" "$jobs/kv.names" "$jobs/crc.names" \
    "$jobs/lz4.names" "$jobs/gzip.names" "$jobs/sums.names" "$jobs/cat.names" \
    "$jobs/echo.names" "$jobs/wg.names"; do
      [ -f "$f" ] && cat "$f"
    done); do
  echo "test-examples: $name differs from the reference"
  status=1
done
for msg in sticky.msg kvpair0.msg kvpair1.msg ssh.msg line.msg crc.msg tgt-x64.msg tgt-emu.msg \
    tgt-file.msg tgt-link.msg tgt-ledger.msg refused.msg seeded-gzip-link.msg; do
  if [ -s "$jobs/$msg" ]; then
    cat "$jobs/$msg"
    status=1
  fi
done
seeded=$(for f in "$jobs/seeded-examples.names" "$jobs/seeded-upper.names" "$jobs/seeded-gzip.names"; do
  [ -f "$f" ] && cat "$f"
done)
if ! echo "$seeded" | grep -qx kindOf || ! echo "$seeded" | grep -qx upper/mixed \
    || ! echo "$seeded" | grep -qx cookie || ! echo "$seeded" | grep -qx noise \
    || ! echo "$seeded" | grep -q gzip/mutated/; then
  echo "test-examples: a seeded bug was not caught (failures: $(echo $seeded))"
  status=1
fi
if [ "$status" = 0 ]; then echo "test-examples: green"; else echo "test-examples: red"; exit 1; fi
