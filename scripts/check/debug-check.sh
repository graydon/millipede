#!/usr/bin/env bash
# Checks the debug information of a module object. The module of pD in Tests/Debug.lean is written
# by Mod.objectCDbg as a code object and a debug object, which GNU ld links into one executable
# that must exit with 42. llvm-dwarfdump --verify must accept the executable's DWARF and find a
# line for bumpPt at its mp def. gdb, stopped by a breakpoint at that line, must report the
# function bumpPt and print the fields of the struct that p points to, and the statements of
# ptStep must run in the order of their lines under breakpoints, `finish` and `next`. gdb must
# print the layout of struct Pt, a nested structure and an array among its fields, as it prints
# the layout that gcc gives the same C declarations. llvm-dwarfdump finds the line through the unit's
# address ranges, and gdb through the line table. The objects merged by ld -r must give the same
# result. Exit status 0 means every check passed.
#
# With `--selftest`, each seeded bug of Tests/Debug.lean must make its gdb check fail: `regs` puts
# the parameters in the wrong registers, which the field check catches, and `lines` moves each
# statement's line one node later, which the step check catches, and `fields` lays out each
# structure without padding, which the comparison with gcc's layout catches.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh

mp_build Tests.Debug >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "debug-check: $*"; }
# the lines of bumpPt's mp def and of its statement, and of ptStep's three statements
lineOf() { grep -n -F -- "$1" Tests/Debug.lean | head -1 | cut -d: -f1; }
lBump=$(lineOf "mp def bumpPt"); lBumpS=$((lBump + 1))
lCall=$(lineOf "  bumpPt (&mut p) 2"); lZ=$((lCall + 1)); lExit=$((lCall + 2))
# the line of pI's call of bumpPt
lCallI=$(grep -n -F -- "  bumpPt (&mut p) 2" Tests/Debug.lean | sed -n 2p | cut -d: -f1)

cat > "$src/Emit.lean" <<'LEAN'
import Tests.Debug
def main (args : List String) : IO UInt32 := do
  match Millipede.Tests.Debug.objD args[1]! (args[2]?.getD "") with
  | .error e => IO.eprintln e; pure 1
  | .ok (o, d) =>
    IO.FS.writeBinFile (args[0]! ++ "/code.o") o.bytes
    IO.FS.writeBinFile (args[0]! ++ "/debug.o") d
    IO.FS.writeFile (args[0]! ++ "/entry") o.entry
    match Millipede.Tests.Debug.Own.imgI args[1]! (args[2]?.getD "") with
    | .error e => IO.eprintln e; pure 1
    | .ok (x, d) =>
      IO.FS.writeBinFile (args[0]! ++ "/img.exe") ⟨x.toArray⟩
      IO.FS.writeBinFile (args[0]! ++ "/img.dbg") d
      pure 0
LEAN

# run_gdb OUT EXE DBG COMMAND...: runs gdb in batch mode on the executable EXE, with the symbols of
# the debug file DBG when it is not empty, and writes its output to OUT.
run_gdb() {
  local out=$1 exe=$2 dbg=$3; shift 3
  local args=() c
  for c in "$@"; do args+=(-ex "$c"); done
  if [ -n "$dbg" ]; then args=(-ex "file $exe" -ex "symbol-file $dbg" "${args[@]}"); else args+=("$exe"); fi
  timeout 60 gdb -batch -nx "${args[@]}" >"$out" 2>&1 || true
}

# gdb_fields EXE [DBG]: gdb stops at bumpPt's entry and prints the struct that p points to.
gdb_fields() {
  run_gdb "$work/gdb.txt" "$1" "${2:-}" "break Debug.lean:$lBump" run "print p->y" "print p->inner.b" \
    "print *p" kill
  grep -q "Millipede.Tests.Debug.bumpPt (p=" "$work/gdb.txt" && grep -q '^\$1 = 7$' "$work/gdb.txt" \
    && grep -q '^\$2 = 6$' "$work/gdb.txt" \
    && grep -qF '$3 = {x = 40, z = 1 '"'"'\001'"'"', y = 7, inner = {a = 5 '"'"'\005'"'"', b = 6}, tag = "\001\002\003"}' "$work/gdb.txt"
}

# The structures of Tests/Debug.lean as C declares them, compiled by gcc with debug information.
cat > "$src/types.c" <<'C'
struct In { unsigned char a; unsigned long b; };
struct Pt { unsigned long x; unsigned char z; unsigned long y; struct In inner; unsigned char tag[3]; };
struct Pt v;
C
"$CC_X64" -g -c -o "$work/types.o" "$src/types.c"
gdb -batch -nx -ex "ptype /o struct Pt" "$work/types.o" >"$work/types-c.txt" 2>&1

# gdb_types EXE [DBG]: gdb prints the layout of struct Pt, with every field's offset and size and
# every hole, as it prints the layout that gcc gives the same declarations.
gdb_types() {
  run_gdb "$work/types-mp.txt" "$1" "${2:-}" "ptype /o struct Pt"
  grep -q 'total size (bytes):   48' "$work/types-c.txt" \
    && diff "$work/types-c.txt" "$work/types-mp.txt" >"$work/types.diff"
}

# gdb_steps EXE [DBG]: gdb stops at ptStep's call of bumpPt, then in bumpPt, whose breakpoint gdb
# places at its first statement, and after the call returns it is at ptStep's second statement
# and steps to its third. For pI, which DBG describes, the steps end at the second statement.
gdb_steps() {
  if [ -n "${2:-}" ]; then
    run_gdb "$work/step.txt" "$1" "$2" "break Debug.lean:$lCallI" "break Debug.lean:$lBump" run \
      continue finish kill
    want="$lCallI $lBumpS $((lCallI + 1)) "
  else
    run_gdb "$work/step.txt" "$1" "" "break Debug.lean:$lCall" "break Debug.lean:$lBump" run \
      continue finish next kill
    want="$lCall $lBumpS $lZ $lExit "
  fi
  [ "$(grep -E '^[0-9]+'$'\t' "$work/step.txt" | cut -f1 | tr '\n' ' ')" = "$want" ]
}

# emit DIR BUG: writes the code and debug objects of pD with the seeded bug BUG, or none.
emit() { mp_lean --run "$src/Emit.lean" "$1" "$PWD" "$2"; }

if [ "${1:-}" = "--selftest" ]; then
  ok=1
  for pair in regs:gdb_fields lines:gdb_steps fields:gdb_types; do
    bug=${pair%%:*}; check=${pair#*:}
    mkdir -p "$work/$bug"
    emit "$work/$bug" "$bug" || { note "FAIL: emit $bug"; exit 1; }
    "$LD_X64" -static -e "$(cat "$work/$bug/entry")" -o "$work/$bug.exe" "$work/$bug/code.o" "$work/$bug/debug.o"
    chmod +x "$work/$bug/img.exe"
    if "$check" "$work/$bug.exe"; then note "selftest: seeded bug $bug NOT detected by $check"; ok=0
    else note "selftest: seeded bug $bug detected by $check"; fi
    if "$check" "$work/$bug/img.exe" "$work/$bug/img.dbg"; then
      note "selftest: seeded bug $bug NOT detected by $check in pI"; ok=0
    else note "selftest: seeded bug $bug detected by $check in pI"; fi
  done
  [ "$ok" = 1 ] || exit 1
  exit 0
fi

emit "$work" "" || { note "FAIL: emit"; exit 1; }
entry=$(cat "$work/entry")
fail=0
"$LD_X64" -r -o "$work/merged.o" "$work/code.o" "$work/debug.o" || { note "FAIL: ld -r"; exit 1; }
for v in two merged; do
  objs="$work/code.o $work/debug.o"; [ "$v" = merged ] && objs="$work/merged.o"
  # shellcheck disable=SC2086
  "$LD_X64" -static -e "$entry" -o "$work/$v.exe" $objs || { note "FAIL: ld ($v)"; fail=1; continue; }
  rc=0; $RUN_X64 "$work/$v.exe" </dev/null >/dev/null 2>&1 || rc=$?
  [ "$rc" = 42 ] && note "ok: $v, exit 42" || { note "FAIL: $v: exit $rc, expected 42"; fail=1; }
  if llvm-dwarfdump --verify "$work/$v.exe" >"$work/verify.txt" 2>&1; then note "ok: $v, dwarfdump --verify"
  else note "FAIL: $v, dwarfdump --verify"; head -20 "$work/verify.txt"; fail=1; fi
  addr=$(nm "$work/$v.exe" | awk '$3 == "Millipede.Tests.Debug.bumpPt" { print $1 }')
  if llvm-dwarfdump --lookup="0x$addr" "$work/$v.exe" | grep -q "Debug.lean', line $lBump,"; then
    note "ok: $v, bumpPt is at Debug.lean:$lBump"
  else note "FAIL: $v, no line Debug.lean:$lBump at bumpPt"; fail=1; fi
  if gdb_fields "$work/$v.exe"; then note "ok: $v, gdb stops in bumpPt and prints p->y = 7"
  else note "FAIL: $v, gdb fields"; cat "$work/gdb.txt"; fail=1; fi
  if gdb_types "$work/$v.exe"; then note "ok: $v, gdb lays out struct Pt as gcc does"
  else note "FAIL: $v, struct Pt laid out unlike gcc"; cat "$work/types.diff"; fail=1; fi
  if gdb_steps "$work/$v.exe"; then note "ok: $v, gdb steps through the lines of ptStep and bumpPt"
  else note "FAIL: $v, gdb steps"; cat "$work/step.txt"; fail=1; fi
done
img="$work/img.exe"; dbg="$work/img.dbg"; chmod +x "$img"
if llvm-dwarfdump --verify "$dbg" >"$work/verify.txt" 2>&1; then note "ok: pI, dwarfdump --verify"
else note "FAIL: pI, dwarfdump --verify"; head -20 "$work/verify.txt"; fail=1; fi
if gdb_fields "$img" "$dbg"; then note "ok: pI, gdb stops in bumpPt and prints p->y = 7"
else note "FAIL: pI, gdb fields"; cat "$work/gdb.txt"; fail=1; fi
if gdb_types "$img" "$dbg"; then note "ok: pI, gdb lays out struct Pt as gcc does"
else note "FAIL: pI, struct Pt laid out unlike gcc"; cat "$work/types.diff"; fail=1; fi
if gdb_steps "$img" "$dbg"; then note "ok: pI, gdb steps through the lines of ptStepI and bumpPt"
else note "FAIL: pI, gdb steps"; cat "$work/step.txt"; fail=1; fi
exit $fail
