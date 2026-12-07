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
# input of scripts/examples/upper and scripts/examples/http. The reactor `capUpper` of
# Millipede/Examples/CapUpper.lean, which reaches the world only through capability tokens, runs
# on the inputs of `upper`. Every output and exit status is compared with that of
# scripts/examples/reference.py.
#
# The test then shows that it catches seeded bugs. The module Millipede/Examples/Seeded.lean
# holds a `kindOf` whose table holds 92 where it should hold 91 and an `upperOf` that leaves `z`
# in lower case, under the symbols of the right functions. The script makes those symbols weak
# in the objects of Basic and Upper and links them with the object of Seeded, so the calls reach
# the seeded functions, and the comparison must fail on the corpus of `kindOf` and on the input
# `mixed` of `upper`. The script fails if a seeded bug goes unnoticed. The corpus `cursor` caught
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
lake build Millipede.Examples Millipede.Lib Millipede.Examples.Seeded MillipedeMulti >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }
gcc -O1 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/sys.o" "$corpus/sys.c" || exit 1
mkdir -p "$clean/examples" "$clean/upper" "$clean/http" "$clean/capupper"
cat >"$work/emit.lean" <<EOF
import Millipede.Examples.Basic
import Millipede.Examples.Http
import Millipede.Examples.CapUpper
import Millipede.Examples.CursorB
import Millipede.Lib
mp emit Millipede.Examples.Basic "$clean/examples/basic.o"
mp emit Millipede.Examples.CursorA "$clean/examples/cursora.o"
mp emit Millipede.Examples.CursorB "$clean/examples/cursorb.o"
mp emit Millipede.Lib.Bump "$clean/examples/bump.o"
mp emit Millipede.Lib.Pool "$clean/examples/pool.o"
mp emit Millipede.Examples.Upper "$clean/upper/upper.o"
mp emit Millipede.Examples.Http "$clean/http/http.o"
mp build Millipede.Examples.upper "$clean/upper/upper.run" c ["$work/sys.o"]
mp build Millipede.Examples.http "$clean/http/http.run" c ["$work/sys.o"]
mp emit Millipede.Examples.CapUpper "$clean/capupper/capupper.o"
mp build Millipede.Examples.capUpper "$clean/capupper/upper.run" c ["$work/sys.o"]
EOF
printf 'import Millipede.Examples.Seeded\nmp emit Millipede.Examples.Seeded "%s"\n' \
  "$work/seeded.o" >"$work/seeded.lean"
{ lake env lean "$work/emit.lean" && lake env lean "$work/seeded.lean"; } >"$work/emit.log" 2>&1 \
  || { grep -E 'error' "$work/emit.log" | head; exit 1; }

# The seeded links: the same objects, in which the symbols of the right functions are weak, so
# that the object of Seeded overrides them, and no executable of Millipede's linker.
cp -r "$clean" "$work/seeded"
rm "$work/seeded"/*/*.run
objcopy --weaken-symbol=Millipede.Examples.kindOf "$work/seeded/examples/basic.o"
objcopy --weaken-symbol=Millipede.Examples.upperOf "$work/seeded/upper/upper.o"
cp "$work/seeded.o" "$work/seeded/examples/"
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
    run_reactor "$clean/http" http; run_reactor "$clean/capupper" upper); do
  echo "test-examples: $name differs from the reference"
  status=1
done
seeded=$(run_examples "$work/seeded/examples"; run_reactor "$work/seeded/upper" upper)
if ! echo "$seeded" | grep -qx kindOf || ! echo "$seeded" | grep -qx upper/mixed; then
  echo "test-examples: a seeded bug was not caught (failures: $(echo $seeded))"
  status=1
fi
if [ "$status" = 0 ]; then echo "test-examples: green"; else echo "test-examples: red"; exit 1; fi
