#!/usr/bin/env bash
# The test of a program of three modules compiled one at a time. Lake builds the Lean modules
# Millipede/Examples/MultiA.lean, MultiB.lean and MultiMain.lean one after another, and each ends
# with `mp unit`, which compiles that module alone against the interfaces of the modules it
# imports. A Lean file that imports the three writes each module's object with `mp emit` and
# links the program `multi` with Millipede's linker through `mp build`, together with the C
# functions of scripts/examples/sys.c. The script links the same objects with gcc, runs both
# executables on each input of scripts/examples/multi and compares the output and exit status
# with those of scripts/examples/multi/reference.py.
#
# It then edits the body of `digitOf` in MultiA on the line marked MULTI-A-BODY, which keeps its
# declaration, and rebuilds. MultiA's object and the private part of its olean must change, while
# the public olean of MultiA must stay byte-identical, so that Lake rebuilds neither MultiB nor
# MultiMain: the build after the edit runs no job of theirs and leaves their oleans, ilean and
# traces as they were. The object of MultiB must be as before. The edit is a seeded bug,
# `c -% 47` for `c -% 48`, so the comparison with the reference must now fail on the input
# `mixed`. The source is restored on exit. Last, a module that calls `digitOf` at a signature
# other than its declaration's must be refused by Driver.compileUnit.
#
# The check of the public olean catches a body that leaks into it. When `mp def` does not add the
# equation lemmas of the normal form itself, its proofs make Lean add `digitOf.eq_1`, which Lean
# exports with the body in its statement, and the test fails because MultiA's public olean changed
# and MultiB and MultiMain were rebuilt.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
source_a=Millipede/Examples/MultiA.lean
cp "$source_a" "$work/MultiA.lean.orig"
restore() {
  if ! cmp -s "$work/MultiA.lean.orig" "$source_a"; then
    cp "$work/MultiA.lean.orig" "$source_a"
    lake build Millipede.Examples.MultiMain >/dev/null 2>&1
  fi
  rm -rf "$work"
}
trap restore EXIT
corpus=scripts/examples/multi
olean=.lake/build/lib/lean/Millipede/Examples
status=0

# Build the three modules, one Lake target each, append Lake's output to $work/build.log, and
# print the errors of a failed build.
build_modules() {
  for module in MultiA MultiB MultiMain; do
    lake build "Millipede.Examples.$module" >>"$work/build.log" 2>&1 \
      || { grep -E 'error' "$work/build.log" | head; return 1; }
  done
}

# The files of a built module that an importer reads or that change when Lake rebuilds it.
module_files() {
  for module in "$@"; do
    echo "$olean/$module.olean" "$olean/$module.olean.private" "$olean/$module.ilean" \
      "$olean/$module.trace"
  done
}

# Write the objects of the three units into DIR and link them with Millipede's linker and with
# gcc, as DIR/multi.run and DIR/multi.gcc.
emit_and_link() {
  local dir=$1
  mkdir -p "$dir"
  cat >"$dir/emit.lean" <<EOF
import Millipede.Examples.MultiMain
mp emit Millipede.Examples.MultiA "$dir/a.o"
mp emit Millipede.Examples.MultiB "$dir/b.o"
mp emit Millipede.Examples.MultiMain "$dir/main.o"
mp build Millipede.Examples.Multi.multi "$dir/multi.run" c ["$work/sys.o"] unproved
EOF
  lake env lean "$dir/emit.lean" || return 1
  gcc -nostdlib -static -o "$dir/multi.gcc" "$work/sys.o" "$dir/a.o" "$dir/b.o" "$dir/main.o" \
    "$dir/multi.run.entry.o" || return 1
}

# Run both executables of DIR on every input and print LINKER/NAME for each run whose output or
# exit status differs from the reference's.
run_corpus() {
  local dir=$1
  for input in "$corpus"/*.txt; do
    name=$(basename "$input" .txt)
    python3 -I "$corpus/reference.py" <"$input" >"$dir/$name.expect"
    expected=$?
    for linker in run gcc; do
      timeout 10 "$dir/multi.$linker" <"$input" >"$dir/$name.$linker.out"
      got=$?
      if [ "$got" != "$expected" ] || ! cmp -s "$dir/$name.expect" "$dir/$name.$linker.out"; then
        echo "$linker/$name"
      fi
    done
  done
}

gcc -O1 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/sys.o" scripts/examples/sys.c || exit 1
build_modules || { echo "test-multimodule: the modules do not build"; exit 1; }
emit_and_link "$work/clean" || { echo "test-multimodule: emit or link failed"; exit 1; }
failed=$(run_corpus "$work/clean")
if [ -n "$failed" ]; then
  echo "test-multimodule: runs differ from the reference: $(echo $failed)"
  status=1
fi
mkdir -p "$work/before"
cp $(module_files MultiA MultiB MultiMain) "$work/before/"

# The seeded edit of a body of MultiA, which keeps every declaration.
grep -q 'c -% 48 else 0 -- MULTI-A-BODY' "$source_a" || { echo "test-multimodule: no marked line"; exit 1; }
sed -i 's/c -% 48 else 0 -- MULTI-A-BODY/c -% 47 else 0 -- MULTI-A-BODY/' "$source_a"
: >"$work/build.log"
build_modules || { echo "test-multimodule: the edited modules do not build"; exit 1; }
changed() { ! cmp -s "$work/before/$1" "$olean/$1"; }
if ! changed MultiA.olean.private; then
  echo "test-multimodule: the edit of MultiA did not change the private part of its olean"; status=1
fi
if changed MultiA.olean; then
  echo "test-multimodule: an edit of a body of MultiA changed its public olean"; status=1
fi
for file in MultiB.olean MultiB.ilean MultiB.trace MultiMain.olean MultiMain.ilean MultiMain.trace; do
  if changed "$file"; then
    echo "test-multimodule: an edit of a body of MultiA changed $file"; status=1
  fi
done
rebuilt=$(grep -oE 'Built Millipede\.Examples\.(MultiB|MultiMain)\b' "$work/build.log" | sort -u)
if [ -n "$rebuilt" ]; then
  echo "test-multimodule: an edit of a body of MultiA rebuilt importers: $(echo $rebuilt)"; status=1
fi
emit_and_link "$work/seeded" || { echo "test-multimodule: emit or link of the edit failed"; exit 1; }
if cmp -s "$work/clean/a.o" "$work/seeded/a.o"; then
  echo "test-multimodule: the edit of MultiA did not change its object"; status=1
fi
if ! cmp -s "$work/clean/b.o" "$work/seeded/b.o"; then
  echo "test-multimodule: an edit of a body of MultiA changed the object of MultiB"; status=1
fi
seeded=$(run_corpus "$work/seeded")
if ! echo "$seeded" | grep -qx run/mixed || ! echo "$seeded" | grep -qx gcc/mixed; then
  echo "test-multimodule: the seeded bug was not caught (failures: $(echo $seeded))"; status=1
fi
cp "$work/MultiA.lean.orig" "$source_a"
build_modules || { echo "test-multimodule: the restored modules do not build"; exit 1; }

# A call at a signature other than the callee's declaration is refused.
cat >"$work/mismatch.lean" <<'EOF'
import Millipede.Examples.MultiMain
open Millipede in
/-- A module whose one function calls `digitOf` with two arguments, which takes one. -/
def mismatched : Core.Module :=
  let wrongSig : Core.Sig := { params := [.scalar .u64, .scalar .u64], result := .scalar .u64 }
  let callee : Core.Callee := .fn "Millipede.Examples.Multi.digitOf"
  let caller : Core.Fn :=
    { name := "caller", sig := { params := [], result := .scalar .u64 },
      body := .call callee wrongSig [] }
  { name := "Mismatch", fns := [caller],
    imports := [("Millipede.Examples.Multi.digitOf", wrongSig)] }
open Millipede in
#eval match Driver.compileUnit X64.linuxToolchain Millipede.Examples.MultiA.interface.exports
    mismatched with
  | .ok _ => "accepted"
  | .error msg => s!"refused: {msg}"
EOF
mismatch=$(lake env lean "$work/mismatch.lean" 2>&1)
if ! echo "$mismatch" | grep -q '"refused: imports:'; then
  echo "test-multimodule: a call at a mismatched signature was not refused: $mismatch"; status=1
fi

if [ "$status" = 0 ]; then echo "test-multimodule: green"; else echo "test-multimodule: red"; exit 1; fi
