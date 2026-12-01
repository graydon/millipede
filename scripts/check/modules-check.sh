#!/usr/bin/env bash
# Module compilation of the three-module program of Tests/Sep/ (A, called by B, both called by
# the program in C), on both targets. The script copies the three Lean files into a scratch
# directory, builds them there with `lean`, writes the module units with `#mp_emit_modules` and
# compiles and links them with scripts/check/modules.sh. It checks that
#   (a) the linked image exits with the status that #mp_compile's whole-program image gives and
#       that Lean computes, and no unit holds C's `init`, `cInit`, which nothing calls;
#       C's object calls its private copy `A.big%Tests.Sep.C` of the `inline` function `big`, which is
#       too large to inline, and neither C's unit nor its object names A's `big`;
#   (b) after an edit of C's body, only C is compiled again, and A's and B's objects keep their
#       bytes;
#   (c) after an edit of C that gives its step a local array in memory, which changes its frame
#       and the memory its callees run above, only C is compiled again, and A's and B's objects
#       keep their bytes;
#   (d) after an edit of C that calls its instance of the generic `A.addN` before B calls its own,
#       which changes the order in which the program first calls the two instances, only C is
#       compiled again, and A's and B's objects keep their bytes;
#   (e) after a new function in A that nothing calls, only A is compiled again, and after C calls
#       a function of A that the program did not call before, only C is compiled again; the other
#       objects keep their bytes;
#   (i) after an edit of C that passes A's function `sum2`, which has a reference parameter, a slice
#       through a function of C that passes its own slice parameter on, instead of a slice of an
#       array, only C is compiled again, and A's and B's objects keep their bytes;
#   (j) after an edit of C that calls the instance `A.addN (n := 3)` that B also calls, only C is
#       compiled again, the units of B and C name that instance `A.addN$3`, and its one unit is in
#       A's directory;
#   (l) after an edit of the body of the generic `A.addN`, only its two instances' units are
#       compiled again;
#   (m) after C calls a new instance `A.addN (n := 7)`, only C and the new instance are compiled;
#   (f) after an edit of A's body that keeps its signature, only A is compiled again, B's and
#       C's objects keep their bytes, and A's public .olean keeps its bytes, also after an edit
#       of the body of `sum2`, which has a precondition and a reference parameter;
#   (g) after an edit of A's body that changes the recorded bound of `mix`, A, B and C are all
#       compiled again;
#   (h) B's object from before (g), linked with the others, is refused at link;
#   (k) under the caller-saves convention (`mpc --no-abi`) the modules compile and link on both
#       targets, and the images exit with the status of (g).
# With --selftest it shows the checks have teeth: linking after an edit beyond the slack with the
# old objects of B and C is refused, a truncated object is refused, a wrong expected status
# fails the comparison, with every instance kept in its module's unit (the seeded bug
# `mp.selftest.instancesInModule`) the edit of (l) compiles A again, which (l) refuses, and with
# no private copies of `inline` functions (`mp.selftest.noPrivateCopies`) check (a) refuses C's
# unit, with the equation lemmas left to Lean (`mp.selftest.publicEqns`) the edit of (f) changes A's .olean,
# and with the macro scopes kept in binder names (`mp.selftest.binderScopes`) the edit of sum2's
# body changes A's .olean.
set -euo pipefail
cd "$(dirname "$0")/../.."
. scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1
mp_build mpc Tests.Sep.C >/dev/null
lp="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
mkdir -p "$T/Tests/Sep"
cp Tests/Sep/A.lean Tests/Sep/B.lean Tests/Sep/C.lean "$T/Tests/Sep/"
fail() { echo "modules-check: FAIL: $*"; exit 1; }

# runs the image $1 of target $2 on this host, natively or under qemu, and prints its exit status
runImg() {
  local rc=0
  if [ "$2" = x64-linux ]; then $RUN_X64 "$1" </dev/null || rc=$?; else $RUN_A64 "$1" </dev/null || rc=$?; fi
  echo "$rc"
}

# builds the copies of the modules named in "$@", in order, and writes the units and the
# whole-program images
leanBuild() {
  for m in "$@"; do
    LEAN_PATH="$T:$lp" "$lean" -R "$T" -o "$T/Tests/Sep/$m.olean" "$T/Tests/Sep/$m.lean" >/dev/null
  done
  rm -rf "$T/units"
  cat > "$T/emit.lean" <<EOF
import Tests.Sep.C
${EMIT_PRE:-}
#mp_emit_modules Millipede.Tests.Sep.C.prog "$T/units"
#mp_compile Millipede.Tests.Sep.C.prog "$T/whole-x64-linux"
#mp_compile Millipede.Tests.Sep.C.prog "$T/whole-arm64-linux" "arm64-linux"
EOF
  LEAN_PATH="$T:$lp" "$lean" "$T/emit.lean" > "$T/emit.log" || { cat "$T/emit.log"; fail "the frontend refused the program"; }
}

# compiles the copy of A, with the edit of sum2's body, to $1 and puts A back
sum2Olean() {
  cp "$T/Tests/Sep/A.lean" "$T/a-keep.lean"
  edit A '  s[0] +% s[1] *% 2' '  s[0] +% s[1] *% 3'
  LEAN_PATH="$T:$lp" "$lean" -R "$T" -o "$1" "$T/Tests/Sep/A.lean" >/dev/null
  cp "$T/a-keep.lean" "$T/Tests/Sep/A.lean"
}

# compiles for target $1 into $T/prog-$1 and prints the modules that were compiled
build() {
  scripts/check/modules.sh --target "$1" "$T/units" "$T/build" "$T/prog-$1" > "$T/log-$1"
  grep ' compiled$' "$T/log-$1" | awk '{print $2}' | sort | tr '\n' ' '
}

# checks that both targets' images and the whole-program images exit with status $1
checkRun() {
  for t in $MP_TARGETS; do
    local got whole
    got="$(runImg "$T/prog-$t" "$t")"
    whole="$(runImg "$T/whole-$t" "$t")"
    [ "$got" = "$1" ] || fail "$t: the linked image exits with $got, expected $1"
    [ "$whole" = "$1" ] || fail "$t: the whole-program image exits with $whole, expected $1"
  done
}

# checks that C's unit and object hold and call the private copy of A's `inline` function `big`,
# which exceeds the inliner's size limit, and that nothing in C's object names A's own `big`
checkCopy() {
  local copy='Millipede.Tests.Sep.A.big%Tests.Sep.C'
  for t in $MP_TARGETS; do
    grep -aqF "$copy" "$T/units/$t/Tests.Sep.C.mpm" || fail "(a) $t: C's unit holds no copy $copy"
    grep -aqF "$copy" "$T/build/$t/Tests.Sep.C.mpo" || fail "(a) $t: C's object does not name $copy"
    [ "$(grep -aoF 'Millipede.Tests.Sep.A.big' "$T/build/$t/Tests.Sep.C.mpo" | wc -l)" = \
      "$(grep -aoF "$copy" "$T/build/$t/Tests.Sep.C.mpo" | wc -l)" ] || fail "(a) $t: C's object names A's own big"
  done
}

sums() { (cd "$T/build/$1" && sha256sum ./*.mpo); }
sumOf() { sha256sum "$T/build/$1/$2.mpo" | cut -d' ' -f1; }

# after a rebuild on both targets, checks that exactly the modules "$2" were compiled and that the
# objects of the modules "$3" kept the bytes recorded in sums-$1-T; $1 names the check
rebuild() {
  for t in $MP_TARGETS; do
    local got
    got="$(build "$t")"
    [ "$got" = "$2" ] || fail "($1) $t: compiled '$got', expected '$2'"
    for m in $3; do
      grep -q "$(sumOf "$t" "$m")" "$T/sums-$1-$t" || fail "($1) $t: the object of $m changed"
    done
  done
}
record() { for t in $MP_TARGETS; do sums "$t" > "$T/sums-$1-$t"; done; }

# edits file $1 of the copies, replacing the line $2 by the lines $3, and checks the edit applied
edit() {
  local f="$T/Tests/Sep/$1.lean"
  python3 -I - "$f" "$2" "$3" <<'EOF'
import sys
f, old, new = sys.argv[1:]
s = open(f).read()
assert old in s, "edit: no line " + old
open(f, "w").write(s.replace(old, new, 1))
EOF
}

i3='Tests.Sep.A/Millipede.Tests.Sep.A.addN$3'
i5='Tests.Sep.A/Millipede.Tests.Sep.A.addN$5'
i7='Tests.Sep.A/Millipede.Tests.Sep.A.addN$7'
leanBuild A B C
for t in $MP_TARGETS; do
  got="$(build "$t")"
  [ "$got" = "Tests.Sep.A $i3 $i5 Tests.Sep.B Tests.Sep.C " ] || fail "$t: first build compiled '$got'"
done

if [ "$selftest" = 1 ]; then
  # with the equation lemmas left to Lean, an edit of mix's body changes A's public .olean
  cp "$T/Tests/Sep/A.lean" "$T/a-orig.lean"
  edit A '@[expose] public section' '@[expose] public section
set_option mp.selftest.publicEqns true'
  leanBuild A
  cp "$T/Tests/Sep/A.olean" "$T/a-pub.olean"
  edit A 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 7' 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 8'
  leanBuild A
  cmp -s "$T/a-pub.olean" "$T/Tests/Sep/A.olean" && fail "selftest: equation lemmas exported with the body were not caught"
  cp "$T/a-orig.lean" "$T/Tests/Sep/A.lean"
  # with the macro scopes kept in binder names, an edit of sum2's body changes A's public .olean
  edit A '@[expose] public section' '@[expose] public section
set_option mp.selftest.binderScopes true'
  leanBuild A
  sum2Olean "$T/a-sum2.olean"
  cmp -s "$T/a-sum2.olean" "$T/Tests/Sep/A.olean" && fail "selftest: binder names that follow the body were not caught"
  cp "$T/a-orig.lean" "$T/Tests/Sep/A.lean"
  leanBuild A B C
  # a wrong expected status must fail the comparison
  if (checkRun 32) >/dev/null 2>&1; then fail "selftest: a wrong status was not caught"; fi
  # a truncated object must be refused
  cp "$T/build/x64-linux/Tests.Sep.B.mpo" "$T/b.mpo"
  cp "$T/build/x64-linux/Tests.Sep.C.mpo" "$T/c.mpo"
  head -c 100 "$T/b.mpo" > "$T/build/x64-linux/Tests.Sep.B.mpo"
  if .lake/build/bin/mpc --target x64-linux --link "$T/build/x64-linux/"Tests.Sep.{A,B,C}.mpo "$T/build/x64-linux/Tests.Sep.A/"*.mpo \
      -o "$T/bad" >/dev/null 2>&1; then
    fail "selftest: a truncated object was linked"
  fi
  # after an edit beyond the slack, linking the objects that were not compiled again is refused
  edit A 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 7' \
    'mp def mix (x : UInt64) : UInt64 := ((((x *% 3 +% 7) *% 5 +% 1) *% 7 +% 2) *% 11 +% 3) *% 13 +% 4'
  leanBuild A B C
  rm -rf "$T/build"
  scripts/check/modules.sh --target x64-linux "$T/units" "$T/build" "$T/prog-x64-linux" >/dev/null
  cp "$T/b.mpo" "$T/build/x64-linux/Tests.Sep.B.mpo"
  cp "$T/c.mpo" "$T/build/x64-linux/Tests.Sep.C.mpo"
  if .lake/build/bin/mpc --target x64-linux --link "$T/build/x64-linux/"Tests.Sep.{A,B,C}.mpo "$T/build/x64-linux/Tests.Sep.A/"*.mpo \
      -o "$T/bad" >/dev/null 2>&1; then
    fail "selftest: an object compiled against an old signature was linked"
  fi
  # with every instance in its module's unit, an edit of a generic body compiles A again
  EMIT_PRE='set_option mp.selftest.instancesInModule true in'
  leanBuild A B C
  rm -rf "$T/build"
  build x64-linux > /dev/null
  edit A '    c := c +% 1' '    c := 1 +% c'
  leanBuild A B C
  case "$(build x64-linux)" in
    *"Tests.Sep.A "*) ;;
    *) fail "selftest: with the instances in A's unit, an edit of addN did not compile A again" ;;
  esac
  # with no private copies C calls A's own `big`, which the check of (a) refuses
  EMIT_PRE='set_option mp.selftest.noPrivateCopies true in'
  leanBuild A B C
  rm -rf "$T/build"
  for t in $MP_TARGETS; do build "$t" > /dev/null; done
  if (checkCopy) >/dev/null 2>&1; then fail "selftest: a client calling the defining module's own big was not caught"; fi
  echo "modules-check --selftest: OK (wrong status caught, truncated object refused, stale object refused, instances in the module's unit caught, a missing private copy caught, exported equation lemmas caught, binder names that follow the body caught)"
  exit 0
fi

# (a)
checkRun 39
# the program's `init` is dead in a module, so no unit holds it, while the called functions are there
grep -rq 'Tests.Sep.A.mix' "$T/units" || fail "the units do not name A's function mix"
! grep -rq 'cInit' "$T/units" || fail "a unit holds the program's init"
checkCopy
echo "modules-check: (a) linked images exit 39 on both targets, as the whole-program images"

# (b) an edit of the client's body
record b
edit C '  if r == 10 then' '  if r == 9 then'
leanBuild C
rebuild b "Tests.Sep.C " "Tests.Sep.A Tests.Sep.B"
checkRun 18
echo "modules-check: (b) after an edit of C only C is compiled; A's and B's objects keep their bytes"

# (c) an edit of the client that changes its frame and the memory its callees run above
record c
edit C '  r := r +% 1' '  let mut a : Arr UInt64 8 := Vector.replicate 8 0
  a[3] := r +% 1
  r := a[3]'
leanBuild C
rebuild c "Tests.Sep.C " "Tests.Sep.A Tests.Sep.B"
checkRun 18
echo "modules-check: (c) after C gets a local array only C is compiled; A's and B's objects keep their bytes"

# (d) C calls its instance of a generic function of A before B calls its own
record d
edit C '    let v := B.blend r +% A.mix 2 +% A.addN (n := 5) 0' '    let w := A.addN (n := 5) 0
    let v := B.blend r +% A.mix 2 +% w'
leanBuild C
rebuild d "Tests.Sep.C " "Tests.Sep.A Tests.Sep.B"
checkRun 18
echo "modules-check: (d) after C calls the instances of a generic function in another order only C is compiled; A's and B's objects keep their bytes"

# (e) a new function in A that nothing calls, then a call from C of A's function `extra`, which
# the program did not call before
record e
edit A 'end Millipede.Tests.Sep.A' '/-- A new function. -/
mp def more (x : UInt64) : UInt64 := x +% 200

end Millipede.Tests.Sep.A'
leanBuild A B C
rebuild e "Tests.Sep.A " "Tests.Sep.B Tests.Sep.C"
checkRun 18
record e2
edit C '    let v := B.blend r +% A.mix 2 +% w' '    let v := B.blend r +% A.mix 2 +% w +% A.extra 0'
leanBuild C
rebuild e2 "Tests.Sep.C " "Tests.Sep.A Tests.Sep.B"
checkRun 118
echo "modules-check: (e) after a new function in A only A is compiled, and after C calls a function of A that it did not call before only C is compiled; the other objects keep their bytes"

# (i) C passes `sum2` a slice in another way: a slice parameter passed on instead of a slice of an
# array
record i
edit C '    let q := A.sum2 (&sl[0...<2])' '    let q := fwd (&sl[0...<2])'
leanBuild C
rebuild i "Tests.Sep.C " "Tests.Sep.A Tests.Sep.B"
checkRun 118
echo "modules-check: (i) after C passes a function of A a slice in another way only C is compiled; A's and B's objects keep their bytes"

# (j) C calls the instance of a generic function of A that B calls, and every module names it alike
record j
edit C '    let w := A.addN (n := 5) 0' '    let w := A.addN (n := 5) 0 +% (A.addN (n := 3) 0 -% 3)'
leanBuild C
rebuild j "Tests.Sep.C " "Tests.Sep.A Tests.Sep.B"
checkRun 118
inst='Millipede.Tests.Sep.A.addN$3'
for m in B C; do
  grep -aqF "$inst" "$T/units/x64-linux/Tests.Sep.$m.mpm" || fail "(j) the unit of $m does not name $inst"
done
[ -f "$T/units/x64-linux/$i3.mpm" ] || fail "(j) no unit $i3"
[ "$(grep -c "addN" "$T/units/x64-linux/instances.txt")" = 2 ] || fail "(j) the manifest does not list two instances once each"
if grep -aqF 'addN#' "$T"/units/*/*.mpm; then fail "(j) a unit numbers an instance of addN"; fi
echo "modules-check: (j) after C calls B's instance of a generic function only C is compiled; B and C name it $inst, and its one unit is in A's directory"

# (l) an edit of the body of the generic `addN`
record l
edit A '    c := c +% 1' '    c := 1 +% c'
leanBuild A B C
rebuild l "$i3 $i5 " "Tests.Sep.A Tests.Sep.B Tests.Sep.C"
checkRun 118
echo "modules-check: (l) after an edit of a generic body only its instances are compiled"

# (m) C calls a new instance of `addN`
record m
edit C '    let w := A.addN (n := 5) 0' '    let w := A.addN (n := 5) 0 +% (A.addN (n := 7) 0 -% 7)'
leanBuild C
rebuild m "$i7 Tests.Sep.C " "Tests.Sep.A Tests.Sep.B"
checkRun 118
echo "modules-check: (m) after C calls a new instance only C and the instance are compiled"


# (f) an edit of A's body within the slack
record f
for t in $MP_TARGETS; do cp "$T/build/$t/Tests.Sep.A.sig" "$T/a-$t.sig"; done
cp "$T/Tests/Sep/A.olean" "$T/a-f.olean"
edit A 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 7' 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 8'
leanBuild A B C
cmp -s "$T/a-f.olean" "$T/Tests/Sep/A.olean" || fail "(f) A's public .olean changed"
sum2Olean "$T/a-sum2.olean"
cmp -s "$T/a-sum2.olean" "$T/Tests/Sep/A.olean" || fail "(f) an edit of sum2's body changed A's public .olean"
rebuild f "Tests.Sep.A " "Tests.Sep.B Tests.Sep.C"
for t in $MP_TARGETS; do
  cmp -s "$T/a-$t.sig" "$T/build/$t/Tests.Sep.A.sig" || fail "(f) $t: A's signatures changed"
  grep -q "$(sumOf "$t" Tests.Sep.A)" "$T/sums-f-$t" && fail "(f) $t: A's object did not change"
done
checkRun 126
echo "modules-check: (f) after an edit of A within the slack only A is compiled; B's and C's objects and A's public .olean keep their bytes, also after an edit of sum2's body"

# (g) an edit of A's body beyond the slack
for t in $MP_TARGETS; do cp "$T/build/$t/Tests.Sep.B.mpo" "$T/b-old-$t.mpo"; done
edit A 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 8' \
  'mp def mix (x : UInt64) : UInt64 := ((((x *% 3 +% 8) *% 5 +% 1) *% 7 +% 2) *% 11 +% 3) *% 13 +% 4'
leanBuild A B C
cat > "$T/expect.lean" <<'EOF'
def mix (x : UInt64) : UInt64 := ((((x * 3 + 8) * 5 + 1) * 7 + 2) * 11 + 3) * 13 + 4
def twist (x y : UInt64) : UInt64 := mix x + mix y * 5
def main : IO Unit := IO.println ((twist 9 10 + mix 9 + 3 + mix 2 + 5 + 100) % 256)
EOF
expect="$("$lean" --run "$T/expect.lean")"
for t in $MP_TARGETS; do
  got="$(build "$t")"
  [ "$got" = "Tests.Sep.A Tests.Sep.B Tests.Sep.C " ] || fail "(g) $t: compiled '$got', expected all three"
done
checkRun "$expect"
echo "modules-check: (g) after an edit of A beyond the slack A, B and C are compiled; images exit $expect"

# (h) a stale object
for t in $MP_TARGETS; do
  cp "$T/b-old-$t.mpo" "$T/build/$t/Tests.Sep.B.mpo"
  if out="$(.lake/build/bin/mpc --target "$t" --link "$T/build/$t/"Tests.Sep.{A,B,C}.mpo "$T/build/$t/Tests.Sep.A/"*.mpo -o "$T/stale" 2>&1)"; then
    fail "(h) $t: B's object from before the edit was linked"
  fi
  echo "$out" | grep -q "no longer exports" || fail "(h) $t: refused for another reason: $out"
done
echo "modules-check: (h) B's object compiled against A's old signature is refused at link"
# (k) the caller-saves convention
for t in $MP_TARGETS; do
  MPC_FLAGS=--no-abi scripts/check/modules.sh --target "$t" "$T/units" "$T/build-abi" "$T/abi-$t" \
    > "$T/log-abi" 2>&1 || fail "(k) $t: the modules were refused under --no-abi: $(cat "$T/log-abi")"
  got="$(runImg "$T/abi-$t" "$t")"
  [ "$got" = "$expect" ] || fail "(k) $t: the image exits with $got under --no-abi, expected $expect"
done
echo "modules-check: (k) under --no-abi the modules compile on both targets; images exit $expect"
echo "modules-check: OK"
