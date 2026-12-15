#!/usr/bin/env bash
# The test of the example programs. Lake builds the modules Millipede/Examples/Basic.lean,
# Upper.lean and Http.lean and the arenas Millipede/Lib/Bump.lean and Pool.lean, each of which
# ends with `mp unit` and so is compiled alone. A Lean file that imports them writes each
# module's object with `mp emit` and links the reactors `upper` and `http` with Millipede's
# linker through `mp build`. The script links the objects of Basic, of the cursor parsers of
# CursorA.lean and CursorB.lean and of the arenas with the C harness scripts/examples/harness.c,
# which calls each function through the C calling convention, a cursor as a pointer, a length
# and a pointer to its window, and runs each corpus scripts/examples/NAME.in through it. It links each reactor
# with gcc too, with the C functions of scripts/examples/sys.c, and runs both executables on each
# input of scripts/examples/upper and scripts/examples/http. The corpus `wire` writes DNS-style
# responses with the writers of Millipede/Examples/WireA.lean and WireB.lean, once with a test of
# room and once with a sticky writer, and compares the bytes written; the inliner substitutes the
# sticky writer's `put`, so their objects name no `stickyPut` and link without the object of
# Millipede/Lib/Writer.lean. The reactor `capUpper` of
# Millipede/Examples/CapUpper.lean, which reaches the world only through capability tokens, runs
# on the inputs of `upper`. The reactor `lineServer` of Millipede/Examples/LineServer.lean, whose
# C functions are declared in LineProto.lean, runs on the inputs of scripts/examples/lineServer, and
# its ledger must list the contract of `mp_readbyte`. The key-value server `kv` of
# Millipede/Examples/KvServer.lean, built from nine units of Millipede/Lib and Millipede/Examples and
# the instances of their generic functions, runs on the binary inputs of scripts/examples/kv, which
# scripts/examples/kv/corpus.py writes, malformed requests among them. Its client `kvClient` of
# Millipede/Examples/KvClient.lean runs against it, the two connected by pipes through
# scripts/examples/kvpair.py, which records both directions: both must exit with 0, and the server's
# output must be what the reference gives for the client's requests. A response whose byte the relay
# flips must make the client exit with 1. The reactor `crcRecords` of
# Millipede/Examples/CrcRecords.lean runs on the inputs of scripts/examples/crcRecords, and the step
# bound of its ledger must be below the one its CRC-32's declared cost gives. Every output and exit
# status is compared with that of scripts/examples/reference.py.
#
# The corpora `blake2s`, `hkdf` and `x25519` run BLAKE2s, HMAC-BLAKE2s and WireGuard's key
# derivation of Millipede/Examples/Blake2s.lean and Hkdf.lean, and X25519 of
# Millipede/Examples/X25519.lean, which reference.py computes with Python's hashlib and with
# OpenSSL's libcrypto; the corpus of X25519 holds the vectors of RFC 7748 and points of small order.
# The corpus `cookie` runs HChaCha20, XChaCha20-Poly1305 and WireGuard's cookies and MACs of
# Millipede/Examples/WgCookie.lean, and its first line the vectors of sections 2.2.1 and A.3.1 of
# draft-irtf-cfrg-xchacha-03, which reference.py checks its own results against. The corpus `noise`
# runs WireGuard's handshake between the initiator of WgHandshake.lean and the responder of
# WgResponder.lean, which reference.py computes as section 5.4 of WireGuard's paper writes it, with
# a byte of the initiation flipped on some lines.
#
# The reactors `lz4c` and `lz4d` of Millipede/Examples/Lz4.lean read and write through the buffered
# C functions of scripts/examples/bufio.c. Each file of the corpus that scripts/examples/lz4ref.py
# writes must come back unchanged through `lz4c` and then `lz4d`. When the reference library
# liblz4 is on the machine, lz4ref.py decompresses each frame of `lz4c` and compresses each file
# into a frame for `lz4d`, and both must give the file back. Frames that lz4ref.py corrupts must
# make `lz4d` exit with 0, 1 or 2, never by a signal or a timeout.
#
# The reactors `gunzip` and `gzip` of Millipede/Examples/GzipTool.lean read and write through the
# same C functions. Each file of the corpus that scripts/examples/gzipcorpus.py writes must come
# back unchanged when the system's `gzip -c` compresses it and `gunzip` decompresses it, and when
# `gzip` compresses it and `gzip -dc` decompresses it. Files that `gzip` writes at levels 1 and 9,
# and two members joined, must decompress too. Copies of a gzip file that gzipcorpus.py corrupts,
# with a changed CRC or length, cut short or with a flipped bit, must make `gunzip` exit with 1 or
# 2. The seeded link replaces `verdict` with one that accepts every trailer, and the corrupted
# copies must then be caught.
#
# The programs of the bulk system calls of Millipede/Lib/Sys.lean read and write a block at a time.
# The reactor `cat` of Millipede/Examples/Cat.lean must copy a file of 3 MiB unchanged, from
# standard input, from a pipe and from the path its first argument names, as must its link with
# gcc, and must exit with 1 on a path that does not exist. The reactor `sums` of
# Millipede/Examples/Sums.lean, linked from ten modules, runs on the inputs of scripts/examples/sums
# and on the file of 3 MiB, by its path. The UDP echo server `udpEcho` of
# Millipede/Examples/UdpEcho.lean is driven by scripts/examples/udpecho.py over the loopback
# interface.
#
# The WireGuard peer `wg` of Millipede/Examples/Wg.lean runs against boringtun's `noise::Tunn` in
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
# The program `generic` of Millipede/Examples/GenericC.lean calls no C function. Its three modules
# list every target in `set_option mp.targets`, so `mp unit` compiles each once per target, and
# `mp build ... target "T"` links the units of T. The executables for aarch64-linux and
# riscv64-linux run under qemu-aarch64 and qemu-riscv64 and must give the output and exit status of
# the x86-64 run. The files for arm64-macos and x86_64-windows must be recognised as a Mach-O
# arm64 and a PE32+ x86-64 executable. A build for a target that a module's unit lacks must be
# refused, the check that a unit is never linked with another target's.
#
# The test then shows that it catches seeded bugs. The module Millipede/Examples/Seeded.lean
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
# every module whose compiled code is checked below is built here, those of `multi` included
lake build Millipede.Examples Millipede.Lib Millipede.Examples.Seeded MillipedeMulti \
  Millipede.Examples.WgCookie Millipede.Examples.WgResponder >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }
gcc -O1 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/sys.o" "$corpus/sys.c" || exit 1
mkdir -p "$clean/examples" "$clean/upper" "$clean/http" "$clean/capupper" "$clean/targets" \
  "$clean/line" "$clean/lz4" "$clean/kv" "$clean/kvclient" "$clean/crc" "$clean/gzip/c" \
  "$clean/cat" "$clean/sums" "$clean/echo" "$clean/wg"
gcc -O2 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/bufio.o" "$corpus/bufio.c" || exit 1
cat >"$work/emit.lean" <<EOF
import Millipede.Examples.Basic
import Millipede.Examples.Http
import Millipede.Examples.CapUpper
import Millipede.Examples.GenericC
import Millipede.Examples.CursorB
import Millipede.Examples.WireB
import Millipede.Examples.LineServer
import Millipede.Examples.KvServer
import Millipede.Examples.KvClient
import Millipede.Examples.Lz4
import Millipede.Examples.GzipTool
import Millipede.Examples.Aead
import Millipede.Examples.CrcRecords
import Millipede.Examples.Record
import Millipede.Examples.Cat
import Millipede.Examples.Sums
import Millipede.Examples.UdpEcho
import Millipede.Examples.Hkdf
import Millipede.Examples.X25519
import Millipede.Examples.Wg
import Millipede.Examples.WgCookie
import Millipede.Examples.WgResponder
import Millipede.Lib
mp emit Millipede.Examples.Basic "$clean/examples/basic.o"
mp emit Millipede.Examples.CursorA "$clean/examples/cursora.o"
mp emit Millipede.Examples.CursorB "$clean/examples/cursorb.o"
mp emit Millipede.Examples.WireA "$clean/examples/wirea.o"
mp emit Millipede.Examples.WireB "$clean/examples/wireb.o"
mp emit Millipede.Examples.CtA "$clean/examples/cta.o"
mp emit Millipede.Examples.Poly1305 "$clean/examples/poly1305.o"
mp emit Millipede.Examples.Aead "$clean/examples/aead.o"
mp emit Millipede.Examples.Record "$clean/examples/record.o"
mp emit Millipede.Examples.Blake2s "$clean/examples/blake2s.o"
mp emit Millipede.Examples.Hkdf "$clean/examples/hkdf.o"
mp emit Millipede.Examples.Field25519 "$clean/examples/field25519.o"
mp emit Millipede.Examples.X25519 "$clean/examples/x25519.o"
mp emit Millipede.Examples.WgNoise "$clean/examples/wgnoise.o"
mp emit Millipede.Examples.WgHandshake "$clean/examples/wghandshake.o"
mp emit Millipede.Examples.WgCookie "$clean/examples/wgcookie.o"
mp emit Millipede.Examples.WgResponder "$clean/examples/wgresponder.o"
mp emit Millipede.Lib.Bump "$clean/examples/bump.o"
mp emit Millipede.Lib.Pool "$clean/examples/pool.o"
mp emit Millipede.Examples.Upper "$clean/upper/upper.o"
mp emit Millipede.Examples.Http "$clean/http/http.o"
mp build Millipede.Examples.upper "$clean/upper/upper.run" c ["$work/sys.o"]
mp build Millipede.Examples.http "$clean/http/http.run" c ["$work/sys.o"]
mp emit Millipede.Examples.CapUpper "$clean/capupper/capupper.o"
mp build Millipede.Examples.capUpper "$clean/capupper/upper.run" c ["$work/sys.o"]
mp emit Millipede.Examples.LineProto "$clean/line/lineproto.o"
mp emit Millipede.Examples.LineServer "$clean/line/lineserver.o"
mp build Millipede.Examples.Line.lineServer "$clean/line/lineServer.run" c ["$work/sys.o"]
mp emit Millipede.Lib.Bytes "$clean/kv/bytes.o"
mp emit Millipede.Lib.Writer "$clean/kv/writer.o"
mp emit Millipede.Lib.Mono "$clean/kv/mono.o"
mp emit Millipede.Lib.Map "$clean/kv/map.o"
mp emit Millipede.Lib.Links "$clean/kv/links.o"
mp emit Millipede.Examples.LruCache "$clean/kv/lrucache.o"
mp emit Millipede.Examples.WireA "$clean/kv/wirea.o"
mp emit Millipede.Examples.KvProto "$clean/kv/kvproto.o"
mp emit Millipede.Examples.KvStore "$clean/kv/kvstore.o"
mp emit Millipede.Examples.KvServer "$clean/kv/kvserver.o"
mp build Millipede.Examples.Kv.kv "$clean/kv/kv.run" c ["$work/sys.o"]
mp emit Millipede.Examples.KvClient "$clean/kvclient/kvclient.o"
mp build Millipede.Examples.Kv.Client.kvClient "$clean/kvclient/kvClient.run" c ["$work/sys.o"]
mp emit Millipede.Examples.Ipv4 "$clean/crc/ipv4.o"
mp emit Millipede.Examples.Udp "$clean/crc/udp.o"
mp emit Millipede.Examples.CrcRecords "$clean/crc/crcrecords.o"
mp build Millipede.Examples.CrcRecords.crcRecords "$clean/crc/crcRecords.run" c ["$work/sys.o"]
mp emit Millipede.Lib.Io "$clean/cat/io.o"
mp emit Millipede.Lib.Args "$clean/cat/args.o"
mp emit Millipede.Examples.Cat "$clean/cat/cat.o"
mp build Millipede.Examples.Cat.cat "$clean/cat/cat.run" c ["$work/sys.o"]
mp emit Millipede.Lib.Bytes "$clean/sums/bytes.o"
mp emit Millipede.Examples.Ipv4 "$clean/sums/ipv4.o"
mp emit Millipede.Examples.Udp "$clean/sums/udp.o"
mp emit Millipede.Lib.Io "$clean/sums/io.o"
mp emit Millipede.Lib.Args "$clean/sums/args.o"
mp emit Millipede.Examples.SumAdler "$clean/sums/sumadler.o"
mp emit Millipede.Examples.SumFnv "$clean/sums/sumfnv.o"
mp emit Millipede.Examples.SumHex "$clean/sums/sumhex.o"
mp emit Millipede.Examples.Sums "$clean/sums/sums.o"
mp build Millipede.Examples.Sums.sums "$clean/sums/sums.run" c ["$work/sys.o"]
mp build Millipede.Examples.UdpEcho.udpEcho "$clean/echo/udpEcho.run" c ["$work/sys.o"]
mp emit Millipede.Lib.Io "$clean/wg/io.o"
mp emit Millipede.Lib.Args "$clean/wg/args.o"
mp emit Millipede.Lib.Bytes "$clean/wg/bytes.o"
mp emit Millipede.Examples.CtA "$clean/wg/cta.o"
mp emit Millipede.Examples.Poly1305 "$clean/wg/poly1305.o"
mp emit Millipede.Examples.Aead "$clean/wg/aead.o"
mp emit Millipede.Examples.Blake2s "$clean/wg/blake2s.o"
mp emit Millipede.Examples.Hkdf "$clean/wg/hkdf.o"
mp emit Millipede.Examples.Field25519 "$clean/wg/field25519.o"
mp emit Millipede.Examples.X25519 "$clean/wg/x25519.o"
mp emit Millipede.Examples.WgNoise "$clean/wg/wgnoise.o"
mp emit Millipede.Examples.WgRoute "$clean/wg/wgroute.o"
mp emit Millipede.Examples.WgText "$clean/wg/wgtext.o"
mp emit Millipede.Examples.WgConfig "$clean/wg/wgconfig.o"
mp emit Millipede.Examples.WgCookie "$clean/wg/wgcookie.o"
mp emit Millipede.Examples.WgReplay "$clean/wg/wgreplay.o"
mp emit Millipede.Examples.WgHandshake "$clean/wg/wghandshake.o"
mp emit Millipede.Examples.WgResponder "$clean/wg/wgresponder.o"
mp emit Millipede.Examples.WgTransport "$clean/wg/wgtransport.o"
mp emit Millipede.Examples.WgIo "$clean/wg/wgio.o"
mp emit Millipede.Examples.WgSend "$clean/wg/wgsend.o"
mp emit Millipede.Examples.WgRecv "$clean/wg/wgrecv.o"
mp emit Millipede.Examples.WgTimers "$clean/wg/wgtimers.o"
mp emit Millipede.Examples.WgTable "$clean/wg/wgtable.o"
mp emit Millipede.Examples.WgSetup "$clean/wg/wgsetup.o"
mp emit Millipede.Examples.Wg "$clean/wg/wg.o"
mp build Millipede.Examples.Wg.wg "$clean/wg/wg.run" c ["$work/sys.o"]
mp build Millipede.Examples.Lz4.lz4c "$clean/lz4/lz4c.run" c ["$work/bufio.o"]
mp build Millipede.Examples.Lz4.lz4d "$clean/lz4/lz4d.run" c ["$work/bufio.o"]
mp emit Millipede.Lib.Bytes "$clean/gzip/bytes.o"
mp emit Millipede.Lib.Writer "$clean/gzip/writer.o"
mp emit Millipede.Lib.BitCursor "$clean/gzip/bitcursor.o"
mp emit Millipede.Examples.Ipv4 "$clean/gzip/ipv4.o"
mp emit Millipede.Examples.Udp "$clean/gzip/udp.o"
mp emit Millipede.Examples.Lz4Encode "$clean/gzip/lz4encode.o"
mp emit Millipede.Examples.Huffman "$clean/gzip/huffman.o"
mp emit Millipede.Examples.Inflate "$clean/gzip/inflate.o"
mp emit Millipede.Examples.Gzip "$clean/gzip/gzip.o"
mp emit Millipede.Examples.Deflate "$clean/gzip/deflate.o"
mp emit Millipede.Examples.GzipTool "$clean/gzip/gziptool.o"
mp build Millipede.Examples.Deflate.gunzip "$clean/gzip/gunzip.run" c ["$work/bufio.o"]
mp build Millipede.Examples.Deflate.gzip "$clean/gzip/c/gzip.run" c ["$work/bufio.o"]
mp build Millipede.Examples.Generic.generic "$clean/targets/x86_64-linux" unproved
mp build Millipede.Examples.Generic.generic "$clean/targets/aarch64-linux" unproved target "aarch64-linux"
mp build Millipede.Examples.Generic.generic "$clean/targets/riscv64-linux" unproved target "riscv64-linux"
mp build Millipede.Examples.Generic.generic "$clean/targets/arm64-macos" unproved target "arm64-macos"
mp build Millipede.Examples.Generic.generic "$clean/targets/x86_64-windows.exe" unproved target "x86_64-windows"
EOF
printf 'import Millipede.Examples.Seeded\nmp emit Millipede.Examples.Seeded "%s"\n' \
  "$work/seeded.o" >"$work/seeded.lean"
{ lake env lean "$work/emit.lean" && lake env lean "$work/seeded.lean"; } >"$work/emit.log" 2>&1 \
  || { grep -E 'error' "$work/emit.log" | head; exit 1; }

# The seeded links: the same objects, in which the symbols of the right functions are weak, so
# that the object of Seeded overrides them, and no executable of Millipede's linker.
cp -r "$clean" "$work/seeded"
rm -r "$work/seeded"/*/*.run "$work/seeded/lz4" "$work/seeded/gzip/c"
objcopy --weaken-symbol=Millipede.Examples.Deflate.verdict "$work/seeded/gzip/gzip.o"
cp "$work/seeded.o" "$work/seeded/gzip/"
objcopy --weaken-symbol=Millipede.Examples.kindOf "$work/seeded/examples/basic.o"
objcopy --weaken-symbol=Millipede.Examples.upperOf "$work/seeded/upper/upper.o"
cp "$work/seeded.o" "$work/seeded/examples/"
# `hchacha20` writes a subkey of zeros and `stampAfter` takes every timestamp for a later one
objcopy --weaken-symbol=Millipede.Examples.Wg.hchacha20 "$work/seeded/examples/wgcookie.o"
objcopy --weaken-symbol=Millipede.Examples.Wg.stampAfter "$work/seeded/examples/wgresponder.o"
gcc -O1 -c -o "$work/seeded/examples/seededwg.o" "$corpus/seeded-wg.c" || exit 1
cp "$work/seeded.o" "$work/seeded/upper/"

# Link the harness from the objects in DIR and print the name of each corpus whose results differ
# from the reference's.
run_examples() {
  local dir=$1
  gcc -O1 -o "$dir/harness" "$corpus/harness.c" "$dir"/*.o || { echo "link"; return; }
  for input in "$corpus"/*.in; do
    name=$(basename "$input" .in)
    python3 -I "$corpus/reference.py" "$name" <"$input" >"$dir/$name.expect"
    if ! timeout 10 "$dir/harness" "$name" <"$input" >"$dir/$name.got" 2>&1 \
        || ! cmp -s "$dir/$name.expect" "$dir/$name.got"; then
      echo "$name"
    fi
  done
}

# Link the reactor P with gcc from the objects in DIR, which holds the object of P's entry that
# `mp build` wrote, and run it and DIR/P.run, when Millipede's linker built one, on each input of
# scripts/examples/P. Print P/NAME for each input on which an output or exit status differs from
# the reference's.
run_reactor() {
  local dir=$1 program=$2
  gcc -nostdlib -static -o "$dir/$program.gcc" "$dir"/*.o "$work/sys.o" \
    || { echo "$program-link"; return; }
  for input in "$corpus/$program"/*.txt; do
    name=$(basename "$input" .txt)
    python3 -I "$corpus/reference.py" "$program" <"$input" >"$dir/$name.expect"
    expected=$?
    for exe in "$dir/$program.gcc" "$dir/$program.run"; do
      [ -e "$exe" ] || continue
      timeout 10 "$exe" <"$input" >"$dir/$name.got"
      if [ "$?" != "$expected" ] || ! cmp -s "$dir/$name.expect" "$dir/$name.got"; then
        echo "$program/$name"
      fi
    done
  done
}

# Print lz4/NAME for each file of the corpus that does not come back unchanged through `lz4c` and
# `lz4d`, or through the reference on one side, and lz4/mutated/SEED for each corrupted frame on
# which `lz4d` fails other than by exiting with 0, 1 or 2.
run_lz4() {
  local dir=$clean/lz4 ref="python3 -I $corpus/lz4ref.py"
  mkdir -p "$dir/in"
  $ref corpus "$dir/in"
  for input in "$dir/in"/*; do
    name=$(basename "$input")
    timeout 20 "$dir/lz4c.run" <"$input" >"$dir/$name.lz" \
      && timeout 20 "$dir/lz4d.run" <"$dir/$name.lz" >"$dir/$name.got" \
      && cmp -s "$input" "$dir/$name.got" || echo "lz4/$name"
    $ref unframe <"$dir/$name.lz" >"$dir/$name.ref"
    case $? in 77) ;; 0) cmp -s "$input" "$dir/$name.ref" || echo "lz4/$name-to-liblz4" ;;
      *) echo "lz4/$name-to-liblz4" ;; esac
    $ref frame <"$input" >"$dir/$name.rlz"
    [ $? = 77 ] || { timeout 20 "$dir/lz4d.run" <"$dir/$name.rlz" >"$dir/$name.rgot" \
      && cmp -s "$input" "$dir/$name.rgot"; } || echo "lz4/$name-from-liblz4"
  done
  for seed in $(seq 1 60); do
    $ref mutate "$seed" <"$dir/text.lz" >"$dir/mutated.lz"
    timeout 10 "$dir/lz4d.run" <"$dir/mutated.lz" >/dev/null
    case $? in 0|1|2) ;; *) echo "lz4/mutated/$seed" ;; esac
  done
}

# Print cat/NAME for each copy of `cat` that differs from its input or exits other than with 0,
# and sums/big for a run of `sums` on the file of 3 MiB that differs from the reference's.
run_cat() {
  local dir=$clean/cat
  gcc -nostdlib -static -o "$dir/cat.gcc" "$dir"/*.o "$work/sys.o" || { echo "cat-link"; return; }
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
  for input in "$dir/in"/*; do
    name=$(basename "$input")
    gzip -c "$input" >"$dir/out/$name.gz"
    [ -e "$dir/c/gzip.run" ] || continue
    timeout 20 "$gunzip" <"$dir/out/$name.gz" >"$dir/out/$name.got" \
      && cmp -s "$input" "$dir/out/$name.got" || echo "gzip/$name"
    timeout 20 "$dir/c/gzip.run" <"$input" >"$dir/out/$name.ours" \
      && gzip -dc <"$dir/out/$name.ours" >"$dir/out/$name.back" \
      && cmp -s "$input" "$dir/out/$name.back" || echo "gzip/$name-to-gzip"
  done
  if [ -e "$dir/c/gzip.run" ]; then
    gzip -1 -c <"$dir/in/large" >"$dir/out/fast.gz"
    gzip -9 -c <"$dir/in/text" >"$dir/out/best.gz"
    cat "$dir/out/text.gz" "$dir/out/binary.gz" >"$dir/out/two.gz"
    cat "$dir/in/text" "$dir/in/binary" >"$dir/out/two"
    for pair in fast:in/large best:in/text two:out/two; do
      timeout 20 "$gunzip" <"$dir/out/${pair%%:*}.gz" | cmp -s "$dir/${pair##*:}" - \
        || echo "gzip/${pair%%:*}"
    done
  fi
  for seed in $(seq 1 40); do
    python3 -I "$corpus/gzipcorpus.py" mutate "$seed" <"$dir/out/text.gz" >"$dir/out/mutated.gz"
    timeout 10 "$gunzip" <"$dir/out/mutated.gz" >/dev/null
    case $? in 1|2) ;; *) echo "gzip/mutated/$seed" ;; esac
  done
}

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

# Print wg for a run of `wg` against boringtun that fails, and wg/seeded-SEED for each seeded link
# whose run the harness passes. Each seeded link is a copy of the objects of `wg` in which one
# symbol is weak, linked by gcc with scripts/examples/wg/seeded.c built with -DSEED_SEED.
run_wg() {
  local harness
  harness=$(build_wg_harness) || { echo wg-harness; return; }
  [ -n "$harness" ] || return
  if ! timeout 60 "$harness" "$clean/wg/wg.run" >"$clean/wg/run.log" 2>&1; then
    cat "$clean/wg/run.log" >&2; echo wg
  fi
  for pair in MAC:Millipede.Examples.Wg.mac1:wgnoise.o TAG:Millipede.Examples.Aead.tagHolds:aead.o \
      WINDOW:Millipede.Examples.Wg.fresh:wgreplay.o; do
    local seed=${pair%%:*} rest=${pair#*:}
    local dir=$work/wg-$seed
    mkdir -p "$dir"
    cp "$clean/wg"/*.o "$dir/"
    objcopy --weaken-symbol="${rest%%:*}" "$dir/${rest##*:}"
    gcc -O1 -ffreestanding -fno-stack-protector -fcf-protection=none -DSEED_$seed \
      -c -o "$dir/seeded.o" "$corpus/wg/seeded.c" \
      && gcc -nostdlib -static -o "$dir/wg" "$dir"/*.o "$work/sys.o" \
      || { echo "wg/seeded-$seed-link"; continue; }
    timeout 60 "$harness" --main "$dir/wg" >"$dir/run.log" 2>&1 && echo "wg/seeded-$seed"
  done
}

status=0
for source in Millipede/Examples/*.lean Millipede/Lib/*.lean; do
  ir=.lake/build/lib/lean/${source%.lean}.ir
  if [ ! -e "$ir" ]; then
    echo "test-examples: $ir is missing"; status=1
  elif strings "$ir" | grep -qxE 'core|.*_body'; then
    echo "test-examples: the compiled code $ir holds a body"; status=1
  fi
done
for name in $(run_examples "$clean/examples"; run_reactor "$clean/upper" upper
    run_reactor "$clean/http" http; run_reactor "$clean/capupper" upper
    run_reactor "$clean/line" lineServer; run_reactor "$clean/kv" kv
    run_reactor "$clean/crc" crcRecords; run_lz4; run_gzip "$clean/gzip" "$clean/gzip/gunzip.run"
    run_reactor "$clean/sums" sums; run_cat
    python3 -I "$corpus/udpecho.py" "$clean/echo/udpEcho.run" || echo udpEcho
    run_wg); do
  echo "test-examples: $name differs from the reference"
  status=1
done
# The inliner substitutes a sticky writer's `put`, so the objects of WireA and WireB name no
# `stickyPut`, and the harness links them without the object of Millipede.Lib.Writer.
if nm "$clean/examples/wirea.o" "$clean/examples/wireb.o" | grep -q stickyPut; then
  echo "test-examples: the object of WireA or WireB names stickyPut"; status=1
fi
# The client of the key-value server runs against the server and both exit with 0, and the server's
# output is the reference's for the client's requests; a flipped byte of a response makes the client
# exit with 1.
pair="python3 -I $corpus/kvpair.py $clean/kv/kv.run $clean/kvclient/kvClient.run"
got=$($pair)
if [ "$got" != "server 0 client 0 reference agrees" ]; then
  echo "test-examples: kvClient against kv gave: $got"; status=1
fi
got=$($pair 32)
if [ "$got" != "server 0 client 1 reference agrees" ]; then
  echo "test-examples: kvClient did not report a flipped byte: $got"; status=1
fi
# The ledger `mp build` writes beside the line server lists the contract of `readByte` as an
# assumption about the world.
if ! grep -q '^extern contract: mp_readbyte' "$clean/line/lineServer.run.ledger"; then
  echo "test-examples: the ledger of lineServer does not list the contract of mp_readbyte"; status=1
fi
# The reactor crcRecords charges its call of the CRC-32 the cost at its slice of 64 bytes, so the
# step bound its ledger states is below 2^34, which charging the CRC-32's declared cost gives.
bound=$(sed -n 's/^instruction bound per step: //p' "$clean/crc/crcRecords.run.ledger")
if ! [ "${bound:-17179869184}" -lt 17179869184 ] 2>/dev/null; then
  echo "test-examples: the step bound of crcRecords is ${bound:-missing}"; status=1
fi
# Run the executable of the target $1 under the emulator $2 and print its output and exit status.
run_target() { timeout 20 $2 "$clean/targets/$1" 2>&1; echo "exit $?"; }
expect=$(run_target x86_64-linux "")
if [ "$expect" != "exit 31" ]; then
  echo "test-examples: generic for x86_64-linux gave: $expect"; status=1
fi
for pair in aarch64-linux:qemu-aarch64 riscv64-linux:qemu-riscv64; do
  got=$(run_target "${pair%%:*}" "/usr/bin/${pair##*:}")
  if [ "$got" != "$expect" ]; then
    echo "test-examples: generic for ${pair%%:*} differs from x86_64-linux: $got"; status=1
  fi
done
file "$clean/targets/aarch64-linux" | grep -q 'ARM aarch64' || { echo "test-examples: aarch64 file"; status=1; }
file "$clean/targets/riscv64-linux" | grep -q 'RISC-V' || { echo "test-examples: riscv64 file"; status=1; }
file "$clean/targets/arm64-macos" | grep -q 'Mach-O.*arm64' || { echo "test-examples: macos file"; status=1; }
file "$clean/targets/x86_64-windows.exe" | grep -q 'PE32+.*x86-64' \
  || { echo "test-examples: windows file"; status=1; }
# Millipede.Examples.Upper lists no target but x86-64 Linux, so a build for another is refused.
printf 'import Millipede.Examples.Upper\nmp build Millipede.Examples.upper "%s" target "aarch64-linux"\n' \
  "$work/refused" >"$work/refused.lean"
if ! lake env lean "$work/refused.lean" 2>&1 | grep -q 'not compiled for aarch64-linux'; then
  echo "test-examples: a unit was linked with another target's"; status=1
fi
gcc -nostdlib -static -o "$work/seeded/gzip/gunzip" "$work/seeded/gzip"/*.o "$work/bufio.o" \
  || echo "test-examples: the seeded gunzip does not link"
seeded=$(run_examples "$work/seeded/examples"; run_reactor "$work/seeded/upper" upper
  run_gzip "$work/seeded/gzip" "$work/seeded/gzip/gunzip")
if ! echo "$seeded" | grep -qx kindOf || ! echo "$seeded" | grep -qx upper/mixed \
    || ! echo "$seeded" | grep -qx cookie || ! echo "$seeded" | grep -qx noise \
    || ! echo "$seeded" | grep -q gzip/mutated/; then
  echo "test-examples: a seeded bug was not caught (failures: $(echo $seeded))"
  status=1
fi
if [ "$status" = 0 ]; then echo "test-examples: green"; else echo "test-examples: red"; exit 1; fi
