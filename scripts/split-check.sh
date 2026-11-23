#!/usr/bin/env bash
# Checks programs split over several objects (Tests/SplitEmit.lean, Tests/SplitSeed.lean). A split
# compiles a program as `compile` does and assembles its functions into two or three objects,
# contiguous runs or scattered, which call one another through global symbols; the last object
# defines the data region. For six registered programs on x64 and arm64 and five splits each:
#  1. Runs: the executable Millipede's linker makes from the split objects, and the executables GNU
#     ld and ld.lld make from the same `.o` files, print the same output and exit with the same
#     status as the whole program's executable, on a fixed input (x64 under qemu, arm64 natively).
#  2. Bytes: for a contiguous split, Millipede's executable equals the whole program's byte for
#     byte.
#  3. Symbols: each `.o` file defines as global exactly the symbols the emitter lists, which are
#     the entry and the names that other objects refer to; `readelf` reads them.
#  4. Differential harnesses: test functions of Tests/Differential/ that call other functions,
#     loop and use memory are compiled split (`MP_SPLIT`) for both targets and must print one dot
#     per case.
# With --selftest, each seeded bug of Tests/SplitSeed.lean (a cross-object relocation pointed at
# the wrong symbol, every symbol made global) must make checks 1 to 3 fail, and the script prints
# which. Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/tools/bin:$PATH"
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

lake build Tests.SplitEmit differential >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
fail=0
note() { echo "split-check: $*"; }

QEMU="$HOME/tools/bin/qemu-x86_64"
XLD=x86_64-linux-gnu-ld
for t in readelf ld ld.lld "$XLD" "$QEMU"; do
  command -v "$t" >/dev/null || { note "FAIL: $t not found"; exit 1; }
done

cat > "$src/Emit.lean" <<'LEAN'
import Tests.SplitEmit
def main (args : List String) : IO UInt32 := Millipede.Tests.Split.Emit.emit args
LEAN

INPUT="split over objects, and linked again"
# Runs an executable on the input and prints its output and exit status.
run() {
  local exe=$1 arch=$2 out rc=0
  if [ "$arch" = x64 ]; then
    out=$(printf '%s' "$INPUT" | timeout 20 "$QEMU" "$exe" 2>&1 | tr -d '\000'; exit "${PIPESTATUS[1]}") || rc=$?
  else
    out=$(printf '%s' "$INPUT" | timeout 20 "$exe" 2>&1 | tr -d '\000'; exit "${PIPESTATUS[1]}") || rc=$?
  fi
  printf '%s|exit %s' "$out" "$rc"
}

# The global symbols that an object file defines, sorted.
globals_of() {
  readelf -sW "$1" | awk '$5 == "GLOBAL" && $7 != "UND" {print $8}' | sort
}

# check DIR: runs checks 1 to 3 on the files in DIR and prints `FAIL[check]: ...` for each failure.
check() {
  local d=$1 entry n arch exp got objs prog l
  for e in "$d"/*.entry; do
    n=$(basename "$e" .entry); prog=${n%-*}; arch=${prog##*-}
    entry=$(cat "$e")
    exp=$(run "$d/$prog.whole" "$arch")
    objs=""; k=0
    while [ -e "$d/$n.$k.o" ]; do objs="$objs $d/$n.$k.o"; k=$((k + 1)); done
    # 1. runs
    if [ -x "$d/$n.mp" ]; then
      got=$(run "$d/$n.mp" "$arch")
      [ "$got" = "$exp" ] || echo "FAIL[run-mp]: $n: '$got', whole program '$exp'"
    else
      echo "FAIL[link-mp]: $n: Millipede's linker refused the objects"
    fi
    if [ "$arch" = x64 ]; then
      $XLD -static -e "$entry" -o "$d/$n.ld" $objs 2>"$d/$n.ld.err" || echo "FAIL[ld]: $n: $(head -c 200 "$d/$n.ld.err")"
      ld.lld -m elf_x86_64 -static -e "$entry" -o "$d/$n.lld" $objs 2>"$d/$n.lld.err" || echo "FAIL[ld.lld]: $n: $(head -c 200 "$d/$n.lld.err")"
    else
      ld -static -e "$entry" -o "$d/$n.ld" $objs 2>"$d/$n.ld.err" || echo "FAIL[ld]: $n: $(head -c 200 "$d/$n.ld.err")"
      ld.lld -static -e "$entry" -o "$d/$n.lld" $objs 2>"$d/$n.lld.err" || echo "FAIL[ld.lld]: $n: $(head -c 200 "$d/$n.lld.err")"
    fi
    for l in ld lld; do
      [ -x "$d/$n.$l" ] || continue
      got=$(run "$d/$n.$l" "$arch")
      [ "$got" = "$exp" ] || echo "FAIL[run-$l]: $n: '$got', whole program '$exp'"
    done
    # 2. bytes
    if [ -e "$d/$n.same" ] && [ -e "$d/$n.mp" ] && ! cmp -s "$d/$n.mp" "$d/$prog.whole"; then
      echo "FAIL[bytes]: $n: a contiguous split differs from the whole program"
    fi
    # 3. symbols
    for o in $objs; do
      k=$(basename "$o" .o); k=${k##*.}
      got=$(globals_of "$o" | tr '\n' ' ')
      want=$(sort "$d/$n.$k.globals" | tr '\n' ' ')
      [ "$got" = "$want" ] || echo "FAIL[globals]: $n.$k: defines '$got', should export '$want'"
    done
  done
}

seedarg=(); [ "$selftest" = 1 ] && seedarg=(--seeds)
lake env lean --run "$src/Emit.lean" "$work" "${seedarg[@]}" >"$work/emit.log" 2>&1 || {
  cat "$work/emit.log"; note "FAIL: emit"; exit 1; }

if [ "$selftest" = 0 ]; then
  out=$(check "$work")
  if [ -n "$out" ]; then
    echo "$out"; fail=1
  else
    note "$(ls "$work"/*.entry | wc -l) splits of $(ls "$work"/*.whole | wc -l) executables: Millipede's linker, GNU ld and ld.lld give executables that behave as the whole program's; contiguous splits are byte-equal to it; every object exports exactly the names others refer to"
  fi
  # 4. differential harnesses, split
  EXE=".lake/build/bin/differential"
  fns="arith collatz sumTo mBorrow rSliceArg mSliceArg lRev pField"
  for f in $fns; do
    "$EXE" list | grep -qx "$f" || { note "FAIL: no differential function $f"; fail=1; }
  done
  for tgt in x64-linux arm64-linux; do
    for sp in 2:c1 3:5; do
      for f in $fns; do
        dd="$work/diff-$tgt-${sp/:/_}"; mkdir -p "$dd"
        MP_TARGET=$tgt MP_SPLIT=$sp "$EXE" gen "$dd" "$f" 200 >/dev/null 2>"$dd/$f.err" || {
          echo "FAIL[differential]: $f $tgt $sp: $(head -c 200 "$dd/$f.err")"; fail=1; continue; }
        read -r _ cases _ < "$dd/$f.cases"
        if [ "$tgt" = x64-linux ]; then
          got=$(timeout 60 "$QEMU" "$dd/$f.0.elf" < "$dd/$f.0.in") || true
        else
          got=$(timeout 60 "$dd/$f.0.elf" < "$dd/$f.0.in") || true
        fi
        want=$(printf '%*s' "$cases" '' | tr ' ' '.')
        [ "$got" = "$want" ] || { echo "FAIL[differential]: $f $tgt $sp: '${got:0:60}'"; fail=1; }
      done
    done
  done
  [ "$fail" = 0 ] && note "differential: $fns split 2:c1 and 3:5 on both targets, one dot per case"
else
  for s in wrongsym leak; do
    out=$(check "$work/$s")
    if [ -z "$out" ]; then
      note "FAIL: seeded bug '$s' was not caught"; fail=1
    else
      caught=$(echo "$out" | grep -o '^FAIL\[[a-z0-9.-]*\]' | sort -u | tr -d '[]' | sed 's/FAIL//' | tr '\n' ' ')
      note "seeded bug '$s' caught by: $caught"
    fi
  done
fi

[ "$fail" = 0 ] && note "all checks passed"
exit "$fail"
