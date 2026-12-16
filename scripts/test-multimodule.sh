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
# `mixed`. The script then edits an arm of the `match` of `orZero` on the line marked
# MULTI-A-MATCH, from `| ok a => a +% 1` to `| ok b => b <<< 1`, and checks the oleans and the
# build in the same way. The source is restored on exit. Last, a module that calls `digitOf` at a
# signature other than its declaration's must be refused by Driver.compileUnit.
#
# The checks of the public olean catch a body that leaks into it, and each of the following seeded
# leaks makes the test fail because MultiA's public olean changed and MultiB and MultiMain were
# rebuilt. When `mp def` does not add the equation lemmas of the normal form itself, its proofs
# make Lean add `digitOf.eq_1`, which Lean exports with the body in its statement. When `tryProve`
# keeps the lemmas a proof realizes, Lean exports the congruence equations of `orZero`'s `match`,
# whose statements name the arm's variable. When the normal form of `orZero` does not bind the
# standard axioms, the list of the axioms it depends on gains `propext` with the shift.
#
# A file that is not a module, or a module that imports another with `import all`, sees the
# bodies of the functions it imports, so `mp def`, `mp prove`, `mp unit`, `mp extern` and
# `mp program` must each be refused there, while such a file runs `mp emit` and `mp build`, as
# the file that links does. The check catches the seeded bug of `requireModule` accepting every
# file, which leaves the commands unrefused.
#
# A proof of a Millipede function may cite a statement about another function only when it is
# one of that function's contract theorems as `mp def` and `mp prove` made them. The modules
# MultiCiteA, MultiCiteH and MultiCiteB test this with `#guard_msgs`, and the script checks it of
# a fact proved in a module that imports MultiCiteA with `import all`. The check catches the
# seeded bug of `checkSealed` skipping the statements of imported constants, the rule before
# this one, which accepts the proof that cites that fact. A fact that the field of a structure
# states is refused too, when a proof projects it out by a primitive projection; the check
# catches the seeded bug of `mentionedFn` not looking through the constructors of an inductive
# type, which accepts that proof.
#
# A private function stays in its module: MultiPrivB can neither call nor name MultiPrivA's
# private functions, the program it links runs, the object file of MultiPrivA holds their symbols
# as local ones, which a C object cannot link to, and an edit of a private contract leaves
# MultiPrivA's public olean as it was, so that Lake rebuilds no importer. The checks catch the
# seeded bug of writing the object with every symbol global, and an edit of a public contract,
# the control, must change the public olean and rebuild MultiPrivB.
#
# Last, a module whose meta code publishes records of another module's function, a unit that
# declares it inline, a declaration that makes it an extern and a contract theorem, must not
# change how an importer calls it. The check catches the seeded bug of `registerOwnedExtension`
# keeping every imported entry. The modules of these checks hold meta code or `import all`, so
# they are built outside Lake from temporary files.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
source_a=Millipede/Examples/MultiA.lean
cp "$source_a" "$work/MultiA.lean.orig"
source_generic=Millipede/Examples/GenericA.lean
cp "$source_generic" "$work/GenericA.lean.orig"
source_priv=Millipede/Examples/MultiPrivA.lean
cp "$source_priv" "$work/MultiPrivA.lean.orig"
restore() {
  if ! cmp -s "$work/MultiA.lean.orig" "$source_a"; then
    cp "$work/MultiA.lean.orig" "$source_a"
    lake build Millipede.Examples.MultiMain >/dev/null 2>&1
  fi
  if ! cmp -s "$work/GenericA.lean.orig" "$source_generic"; then
    cp "$work/GenericA.lean.orig" "$source_generic"
    lake build Millipede.Examples.GenericC >/dev/null 2>&1
  fi
  if ! cmp -s "$work/MultiPrivA.lean.orig" "$source_priv"; then
    cp "$work/MultiPrivA.lean.orig" "$source_priv"
    lake build Millipede.Examples.MultiPrivB >/dev/null 2>&1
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
lake build Millipede.Examples.MultiImporter >>"$work/build.log" 2>&1 \
  || { echo "test-multimodule: MultiImporter does not build"; exit 1; }
emit_and_link "$work/clean" || { echo "test-multimodule: emit or link failed"; exit 1; }
failed=$(run_corpus "$work/clean")
if [ -n "$failed" ]; then
  echo "test-multimodule: runs differ from the reference: $(echo $failed)"
  status=1
fi
# Replace OLD by NEW on the line of MultiA marked MARK, an edit of a body that keeps every
# declaration, and rebuild. MultiA's private olean must change, while its public olean and the
# files of MultiB and MultiMain must stay as they were and Lake must rebuild neither of them.
edit_body() {
  local mark=$1 old=$2 new=$3
  mkdir -p "$work/before"
  cp $(module_files MultiA MultiB MultiMain) "$work/before/"
  grep -qF -- "$old -- $mark" "$source_a" || { echo "test-multimodule: no line marked $mark"; exit 1; }
  sed -i "s/$old -- $mark/$new -- $mark/" "$source_a"
  : >"$work/build.log"
  build_modules || { echo "test-multimodule: the modules do not build after the edit at $mark"; exit 1; }
  changed() { ! cmp -s "$work/before/$1" "$olean/$1"; }
  if ! changed MultiA.olean.private; then
    echo "test-multimodule: the edit at $mark did not change the private part of MultiA's olean"
    status=1
  fi
  if changed MultiA.olean; then
    echo "test-multimodule: the edit at $mark changed the public olean of MultiA"; status=1
  fi
  for file in MultiB.olean MultiB.ilean MultiB.trace MultiMain.olean MultiMain.ilean MultiMain.trace; do
    if changed "$file"; then echo "test-multimodule: the edit at $mark changed $file"; status=1; fi
  done
  rebuilt=$(grep -oE 'Built Millipede\.Examples\.(MultiB|MultiMain)\b' "$work/build.log" | sort -u)
  if [ -n "$rebuilt" ]; then
    echo "test-multimodule: the edit at $mark rebuilt importers: $(echo $rebuilt)"; status=1
  fi
}

# The seeded edit of the body of `digitOf`.
edit_body MULTI-A-BODY 'c -% 48 else 0' 'c -% 47 else 0'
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

# The edit of an arm of the `match` of `orZero`, which renames the arm's variable and shifts it.
edit_body MULTI-A-MATCH '| ok a => a +% 1' '| ok b => b <<< 1'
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

# The commands that define, prove or compile functions are refused where bodies are visible.
cat >"$work/nonmodule.lean" <<'EOF'
import Millipede.Examples.MultiA
mp def seen (c : UInt64) : UInt64 := c
mp prove Millipede.Examples.Multi.digitOf by rfl
mp extern c "seen" seenC (c : UInt64) : UInt64
mp program seenP (root : UInt64) init seen step seen invariant fun _ => True
mp unit
EOF
printf 'module\nimport all Millipede.Examples.MultiA\nmp def seen (c : UInt64) : UInt64 := c\n' \
  >"$work/importall.lean"
refused=$(lake env lean "$work/nonmodule.lean" 2>&1 | grep -c 'is refused in a file that is not')
if [ "$refused" != 5 ]; then
  echo "test-multimodule: a file that is not a module ran $((5 - refused)) commands"; status=1
fi
if ! lake env lean "$work/importall.lean" 2>&1 \
    | grep -q 'imports `Millipede.Examples.MultiA` with'; then
  echo "test-multimodule: a module with \`import all\` defined a function"; status=1
fi

# A proof cites another module's function only through its contract theorems, so MultiCiteB's
# refusals hold. A fact about `g` that a module importing `g`'s module with `import all` proves is
# refused too, though the module that cites it imports that module plainly. That module is built
# outside Lake, since no committed module may say `import all`.
lake build Millipede.Examples.MultiCiteB >>"$work/build.log" 2>&1 \
  || { echo "test-multimodule: MultiCiteB does not build"; grep -E 'error' "$work/build.log" | head; exit 1; }
mkdir -p "$work/cite"
printf 'module\npublic import Millipede.Examples.MultiCiteA\nimport all Millipede.Examples.MultiCiteA\nopen Millipede.Examples.MultiCite\npublic theorem CiteH.g_two : g 2 = pure 7 := by with_unfolding_all decide\n' \
  >"$work/cite/CiteH.lean"
printf 'module\npublic import Millipede.Meta\npublic import Millipede.Examples.MultiCiteA\nimport CiteH\nset_option experimental.vcgen true\nopen Millipede.Examples.MultiCite\nmp def seven ensures result = 7 : UInt64 := g 2\nmp prove seven by\n  simp only [seven, seven.Pre, seven.Post, CiteH.g_two]\n  vcgen\n  all_goals simp\n' \
  >"$work/cite/CiteC.lean"
cited=$(lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$1" -o "$1/CiteH.olean" "$1/CiteH.lean" && lean --root="$1" "$1/CiteC.lean"' \
  _ "$work/cite" 2>&1)
if ! echo "$cited" | grep -q 'the proof uses `CiteH.g_two`, a statement about'; then
  echo "test-multimodule: a fact proved under \`import all\` was cited: $cited"; status=1
fi

# Compile the modules named after DIR, the files DIR/M.lean, outside Lake and in order, and print
# Lean's messages. The status is Lean's for the first module that fails.
lean_outside() {
  lake env bash -c 'dir=$1; shift; export LEAN_PATH="$dir:$LEAN_PATH"
    for m in "$@"; do lean --root="$dir" -o "$dir/$m.olean" "$dir/$m.lean" || exit 1; done' \
    _ "$@" 2>&1
}

# A structure whose field states a fact about `g` states that fact too, so a proof may neither
# cite the structure's theorem nor project the field out of it, here by a primitive projection,
# which names no constant and which a term elaborator builds. BoxC checks the refusal with
# `#guard_msgs`. `mp` admits a term elaborator only from Lean and the elaborator
# (Millipede/Meta/Foreign.lean), so the elaborator is declared in BoxElab, named under `Lake` as a
# module `mp` admits is; declared in the module of `g` itself, as BoxOwn has it, it refuses that
# module's `mp` commands, which is checked first.
mkdir -p "$work/box/Lake" "$work/boxown"
cat >"$work/boxown/BoxOwn.lean" <<'EOF'
module
public import Millipede.Meta
public meta import Lean.Elab.Term
namespace BoxOwn
open Lean Elab Term
mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
public structure Box : Prop where
  fact : g 2 = pure 7
public theorem box : Box := ⟨by with_unfolding_all decide⟩
syntax (name := boxFact) "box_fact" : term
@[term_elab boxFact] public meta def elabBoxFact : TermElab := fun _ _ =>
  return .proj ``Box 0 (mkConst ``box)
end BoxOwn
mp unit
EOF
own=$(lean_outside "$work/boxown" BoxOwn)
if ! printf '%s\n' "$own" | grep -qF '`mp unit` is refused: a syntax extension `mp` does not admit is in force'; then
  echo "test-multimodule: a term elaborator of the module was in force at \`mp unit\`: $own"; status=1
fi
cat >"$work/box/BoxA.lean" <<'EOF'
module
public import Millipede.Meta
namespace BoxA
public mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
public structure Box : Prop where
  fact : g 2 = pure 7
public theorem box : Box := ⟨by with_unfolding_all decide⟩
end BoxA
mp unit
EOF
cat >"$work/box/Lake/BoxElab.lean" <<'EOF'
module
public import BoxA
public meta import Lean.Elab.Term
namespace BoxA
open Lean Elab Term
syntax (name := boxFact) "box_fact" : term
@[term_elab boxFact] public meta def elabBoxFact : TermElab := fun _ _ =>
  return .proj ``Box 0 (mkConst ``box)
end BoxA
EOF
cat >"$work/box/BoxC.lean" <<'EOF'
module
public import Millipede.Meta
public import BoxA
public import Lake.BoxElab
set_option experimental.vcgen true
namespace BoxC
open BoxA
#guard_msgs (drop warning) in
public mp def seven ensures result = 7 : UInt64 := g 2
/--
error: `BoxC.seven.spec` is refused: the proof uses `BoxA.Box`, a statement about `BoxA.g` that is not one of its contract theorems as `mp def` and `mp prove` made them, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove seven by
  simp only [seven, seven.Pre, seven.Post]
  rw [(box_fact : g 2 = pure 7)]
  vcgen
  all_goals simp
end BoxC
EOF
boxed=$(lean_outside "$work/box" BoxA Lake/BoxElab BoxC) && [ -z "$boxed" ] \
  || { echo "test-multimodule: a field of a structure about \`g\` was cited: $boxed"; status=1; }

# The same within one module, after earlier proofs of the module have passed the check: a fact
# that a structure's field states of `g`, proved by unfolding `g`'s body, reaches a later proof
# only through a primitive projection, and must still be refused. BoxS checks the refusal with
# `#guard_msgs`, with a term elaborator of BoxProj, named under `Lake` as BoxElab is, which builds
# the projection from names. The check catches the seeded bug of `usedConstants` not naming the
# structure of a projection.
cat >"$work/box/Lake/BoxProj.lean" <<'EOF'
module
public meta import Lean.Elab.Term
open Lean Elab Term
syntax (name := projOf) "proj_of " ident num ident : term
@[term_elab projOf] public meta def elabProjOf : TermElab := fun stx _ => do
  let s ← realizeGlobalConstNoOverload stx[1]
  let c ← realizeGlobalConstNoOverload stx[3]
  return .proj s stx[2].isNatLit?.get! (mkConst c)
EOF
cat >"$work/box/BoxS.lean" <<'EOF'
module
public import Millipede.Meta
public import Lake.BoxProj
set_option experimental.vcgen true
namespace BoxS
public mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
mp def six ensures result ≥ 1 : UInt64 := g 1
public structure Box : Prop where
  fact : g 2 = pure 7
public theorem box : Box := ⟨by with_unfolding_all decide⟩
#guard_msgs (drop warning) in
public mp def seven ensures result = 7 : UInt64 := g 2
/--
error: `BoxS.seven.spec` is refused: the proof uses `BoxS.Box`, a statement about `BoxS.g` that is not one of its contract theorems as `mp def` and `mp prove` made them, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove seven by
  simp only [seven, seven.Pre, seven.Post]
  rw [(proj_of BoxS.Box 0 BoxS.box : g 2 = pure 7)]
  vcgen
  all_goals simp
end BoxS
/--
warning: the theorems of [BoxS.seven] are not all proved, so no theorem covers this module's object
-/
#guard_msgs in
mp unit
EOF
boxed=$(lean_outside "$work/box" Lake/BoxProj BoxS) && [ -z "$boxed" ] \
  || { echo "test-multimodule: a field of a structure about \`g\` in its own module was cited: $boxed"; status=1; }

# An importer keeps a record of a function, a unit, or a contract theorem only from the module
# that defines it. ForgeH's meta code publishes a unit under another module's name and one under
# its own, each declaring MultiA's `digitOf` inline with its body, a record of `digitOf` as an
# extern, and a record of a theorem of its own as a contract theorem of `digitOf`. ForgeC must
# still call `digitOf` by its symbol. The check catches the seeded bug of `registerOwnedExtension`
# keeping every imported entry, which makes ForgeC call the extern.
mkdir -p "$work/forge"
printf 'module\nimport all Millipede.Examples.MultiA\n' >"$work/forge/ForgeH.lean"
cat >>"$work/forge/ForgeH.lean" <<'EOF'
public import Millipede.Meta
public meta import Millipede.Meta
public import Millipede.Examples.MultiA
open Lean Elab Command Millipede.Meta Millipede
public theorem ForgeH.fact : True := trivial
meta unsafe def forge : CommandElabM Unit := do
  let env ← getEnv
  let g := `Millipede.Examples.Multi.digitOf
  let some u := findUnit? env `Millipede.Examples.MultiA | throwError "no unit"
  let some decl := u.interface.exports.find? (·.name == toString g) | throwError "no decl"
  let some core := env.constants.toList.map (·.1) |>.find? (privateToUserName · == g ++ `core)
    | throwError "no core"
  let mut v := mkConst core
  for _ in [0:5] do
    if let .const n _ := v then
      if let some (.defnInfo d) := env.find? n then v := d.value
  let fn ← liftTermElabM <| Lean.Meta.evalExpr Core.Fn (mkConst ``Core.Fn) v
  let forged : Core.Decl := { decl with inlineBody := some { fn with inline := true } }
  for m in [`Forged.Unit, env.mainModule] do
    let interface := { name := toString m, exports := [forged] }
    modifyEnv (unitExt.addEntry · { moduleName := m, interface, unproved := [], object := none })
  let some info := findFn? env g | throwError "no record"
  let asExtern := { info with extern? := some (.externC "forged"), effects := [`forged] }
  modifyEnv (declExt.addEntry · asExtern)
  modifyEnv (contractExt.addEntry · (`ForgeH.fact, g))
#eval forge
EOF
cat >"$work/forge/ForgeC.lean" <<'EOF'
module
public import Millipede.Meta
public import ForgeH
open Millipede.Examples.Multi
mp def ForgeC.callsG (x : UInt64) : UInt64 := digitOf x
mp unit
EOF
cat >"$work/forge/ForgeQ.lean" <<'EOF'
import ForgeC
open Lean Elab Command Millipede.Meta
run_cmd do
  let env ← getEnv
  let g := `Millipede.Examples.Multi.digitOf
  let some { object := some o, .. } := findUnit? env `ForgeC | throwError "no object of ForgeC"
  logInfo m!"forged unit {(findUnit? env `Forged.Unit).isSome}, \
    inline {(findPublishedDecl? env (toString g)).any (·.inlineBody.isSome)}, \
    extern {(findFn? env g).any (·.extern?.isSome)}, \
    contract {(contractFn? env `ForgeH.fact).isSome}, \
    calls {o.symbols.any (·.name == toString g)}"
EOF
forged=$(lean_outside "$work/forge" ForgeH ForgeC ForgeQ)
kept='forged unit false, inline false, extern false, contract false, calls true'
if ! echo "$forged" | grep -q "$kept"; then
  echo "test-multimodule: a record from a module other than its function's was kept: $forged"
  status=1
fi

# A definition's visible value is judged as its type is: ValA exposes a definition whose type names
# no function but whose value holds a fact about `g` and its proof, and ValB's proof that cites it
# must be refused. The check catches the seeded bug of judging imported definitions by type alone.
mkdir -p "$work/val"
cat >"$work/val/ValA.lean" <<'EOF'
module
public import Millipede.Meta
namespace ValA
public mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
@[expose] public def gFact : {p : Prop // p} := ⟨g 2 = pure 7, by with_unfolding_all decide⟩
end ValA
mp unit
EOF
cat >"$work/val/ValB.lean" <<'EOF'
module
public import ValA
set_option experimental.vcgen true
namespace ValB
open ValA
mp def seven ensures result = 7 : UInt64 := g 2
mp prove seven by
  have h : g 2 = pure 7 := gFact.2
  simp only [seven, seven.Pre, seven.Post]; rw [h]; vcgen; all_goals simp
end ValB
EOF
valued=$(lean_outside "$work/val" ValA ValB)
if ! echo "$valued" | grep -q "whose value is a statement about"; then
  echo "test-multimodule: a definition whose value holds a fact about \`g\` was cited: $valued"
  status=1
fi

# A callee's cost comes from its own declaration, never from an extern that declares the same
# symbol: ExtB declares such an extern before calling `g`, and its caller's cost must equal the cost
# ExtB0 declares without it. The check catches the seeded bug of looking a callee up by symbol
# among all records, externs included.
mkdir -p "$work/ext"
cat >"$work/ext/ExtA.lean" <<'EOF'
module
public import Millipede.Meta
namespace ExtA
public mp def g (x : UInt64) : UInt64 := do
  let mut s : UInt64 := x
  for i in 0...<64 do
    s := s +% 1
  s
end ExtA
mp unit
EOF
for variant in ExtB ExtB0; do
  {
    printf 'module\npublic import ExtA\nnamespace %s\n' "$variant"
    # many externs, so that a lookup among all records by symbol meets one before `g`'s own
    if [ "$variant" = ExtB ]; then
      for n in $(seq 0 19); do printf 'mp extern c "ExtA.g" fake%s (x : UInt64) : UInt64\n' "$n"; done
    fi
    printf 'mp def f (x : UInt64) : UInt64 := ExtA.g x\n#eval f.cost\nend %s\n' "$variant"
  } >"$work/ext/$variant.lean"
done
cost_with=$(lean_outside "$work/ext" ExtA ExtB | grep -E '^[0-9]+$' | tail -1)
cost_without=$(lean_outside "$work/ext" ExtA ExtB0 | grep -E '^[0-9]+$' | tail -1)
if [ -z "$cost_without" ] || [ "$cost_with" != "$cost_without" ]; then
  echo "test-multimodule: an extern of the same symbol changed a caller's cost ($cost_with, not $cost_without)"
  status=1
fi

# A call to an import is proved exactly as a call within the module (DECISIONS 17): a caller's
# `denote_eq` takes its callee's `Agrees`, which the callee's own module made, so the automatic
# proof must go through for an imported callee as it does for one of the same module. AgSame and
# AgCross are the same caller, with the callee in the same module and imported. The check catches
# the seeded bug of judging the imported `g.Agrees` by its value, which refuses AgCross's proof.
mkdir -p "$work/agrees"
cat >"$work/agrees/AgA.lean" <<'EOF'
module
public import Millipede.Meta
set_option experimental.vcgen true
namespace AgA
public mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
end AgA
mp unit
EOF
cat >"$work/agrees/AgSame.lean" <<'EOF'
module
public import Millipede.Meta
set_option experimental.vcgen true
namespace AgSame
mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
mp def callsG (x : UInt64) requires x < 50 : UInt64 := g x
#mp_open
end AgSame
mp unit
EOF
cat >"$work/agrees/AgCross.lean" <<'EOF'
module
public import Millipede.Meta
public import AgA
set_option experimental.vcgen true
namespace AgCross
open AgA
mp def callsG (x : UInt64) requires x < 50 : UInt64 := g x
#mp_open
end AgCross
mp unit
EOF
# The exemption covers only the `Agrees` that `mp def` made and recorded. An extern has none, so a
# hand-written definition under the name `e.Agrees`, carrying a fact about `h`'s body, is judged by
# its value like any other, and AgForgedB's proof that cites it must be refused. The check catches
# the seeded bug of exempting any `Agrees` by its name.
cat >"$work/agrees/AgForged.lean" <<'EOF'
module
public import Millipede.Meta
set_option experimental.vcgen true
namespace AgForged
mp extern c "ext" e (x : UInt64) : UInt64
public mp def h (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
@[expose] public def e.Agrees : {p : Prop // p} := ⟨h 2 = pure 7, by with_unfolding_all decide⟩
end AgForged
mp unit
EOF
cat >"$work/agrees/AgForgedB.lean" <<'EOF'
module
public import Millipede.Meta
public import AgForged
set_option experimental.vcgen true
namespace AgForgedB
open AgForged
mp def seven ensures result = 7 : UInt64 := h 2
mp prove seven by
  have hh : h 2 = pure 7 := e.Agrees.2
  simp only [seven, seven.Pre, seven.Post]
  rw [hh]; vcgen; all_goals simp
end AgForgedB
EOF
forged_agrees=$(lean_outside "$work/agrees" AgForged AgForgedB)
if ! echo "$forged_agrees" | grep -q "whose value is a statement about"; then
  echo "test-multimodule: a hand-written \`Agrees\` carrying a fact about a body was cited: $forged_agrees"
  status=1
fi
# The same with a hand-written `Agrees` of exactly the exempt type `FnMeaning → Prop`, whose value
# speaks of `h`: only whether `mp` recorded it tells it apart, so the check catches the seeded bug
# of dropping the recorded condition and keeping only the type.
cat >"$work/agrees/AgShaped.lean" <<'EOF'
module
public import Millipede.Meta
set_option experimental.vcgen true
namespace AgShaped
mp extern c "ext" e (x : UInt64) : UInt64
public mp def h (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
@[expose] public def e.Agrees (m : Millipede.Core.FnMeaning) : Prop := h 2 = pure 7 ∧ m = m
end AgShaped
mp unit
EOF
# The automatic proofs of `mp def` finish before any proof could cite it, so the check that refuses
# it, `checkSealed`, is called directly on a proof term that uses it. The recorded `AgA.g.Agrees`
# passes the same call, as the control.
cat >"$work/agrees/AgShapedB.lean" <<'EOF'
module
public import Millipede.Meta
public meta import Millipede.Meta
public import AgShaped
public import AgA
open Lean Elab Command Term Millipede.Meta
run_cmd liftTermElabM do
  for (label, stmt) in [("forged", ``AgShaped.e.Agrees), ("recorded", ``AgA.g.Agrees)] do
    let ty ← elabType (← `(($(mkCIdent stmt) (fun _ _ => none)) → True))
    let v ← elabTermEnsuringType (← `(fun _ => True.intro)) ty
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let v ← instantiateMVars v
    match ← checkSealed `AgShapedB.probe ty v with
    | some msg => logInfo m!"{label}: refused: {msg}"
    | none => logInfo m!"{label}: accepted"
EOF
shaped_agrees=$(lean_outside "$work/agrees" AgShaped AgA AgShapedB)
if ! echo "$shaped_agrees" | grep -q "forged: refused: .*whose value is a statement about" \
   || ! echo "$shaped_agrees" | grep -q "recorded: accepted"; then
  echo "test-multimodule: a hand-written \`Agrees\` of the exempt type was cited, or the recorded one refused: $shaped_agrees"
  status=1
fi
# `mp def g` refuses a `g.Agrees` declared before it, so the contract registry records only the
# `Agrees` that `mp` itself made; AgPre must report the refusal. The check catches the seeded bug of
# recording a declaration that was already there.
cat >"$work/agrees/AgPre.lean" <<'EOF'
module
public import Millipede.Meta
namespace AgPre
@[expose] public def g.Agrees (m : Millipede.Core.FnMeaning) : Prop := m = m
mp def g (x : UInt64) : UInt64 := x +% 5
end AgPre
EOF
pre_agrees=$(lean_outside "$work/agrees" AgPre)
if ! echo "$pre_agrees" | grep -q "is already declared; the names of"; then
  echo "test-multimodule: a declaration under a function's \`Agrees\` name was taken as mp's: $pre_agrees"
  status=1
fi
# The same for every name `mp def` makes, here `SafeGoal`, `specs` and a private `Contract`, each
# declared before `mp def g` with its refusal swallowed by `#guard_msgs (drop error)`: `g` must not
# then be a Millipede function, so a later `mp def` calling it is refused.
for reserved in "public def g.SafeGoal : Prop := True" \
    "public def g.specs : Millipede.Core.Specs := fun _ => none" \
    "private def g.Contract : Prop := True"; do
  cat >"$work/agrees/AgTaken.lean" <<EOF
module
public import Millipede.Meta
namespace AgTaken
$reserved
#guard_msgs (drop error) in
mp def g (x : UInt64) : UInt64 := x +% 5
mp def h (x : UInt64) : UInt64 := g x
end AgTaken
EOF
  taken=$(lean_outside "$work/agrees" AgTaken)
  if ! echo "$taken" | grep -q "is not a Millipede function"; then
    echo "test-multimodule: '$reserved' before mp def g left g a Millipede function: $taken"
    status=1
  fi
done
same=$(lean_outside "$work/agrees" AgSame)
cross=$(lean_outside "$work/agrees" AgA AgCross)
if echo "$same" | grep -q 'callsG.denote_eq'; then
  echo "test-multimodule: the same-module control left callsG.denote_eq open: $same"
  status=1
fi
if echo "$cross" | grep -qE 'callsG.denote_eq|denote_eq` is refused'; then
  echo "test-multimodule: a call to an import was not proved as a call within the module: $cross"
  status=1
fi
# The same two sides for `g.coreSpec`, the other definition `checkSealed` exempts. A hand-written
# `coreSpec` of exactly the exempt type `Core.Spec`, whose precondition speaks of `h`'s body, is
# refused, both under an extern's name and under a plain Lean function's, while the recorded
# `AgA.g.coreSpec` is accepted; `checkSealed` is called directly as in AgShapedB. The check catches
# the seeded bug of exempting every `coreSpec` of that type whatever the registry says, which
# accepts both forged ones.
cat >"$work/agrees/CsShaped.lean" <<'EOF'
module
public import Millipede.Meta
set_option experimental.vcgen true
namespace CsShaped
mp extern c "ext" e (x : UInt64) : UInt64
public mp def h (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5
@[expose] public def e.coreSpec : Millipede.Core.Spec :=
  { sig := ⟨[.u64], .u64⟩
    contract := { «requires» := fun _ _ => h 2 = pure 7, «ensures» := fun _ _ _ _ => True } }
public def q (x : UInt64) : UInt64 := x
@[expose] public def q.coreSpec : Millipede.Core.Spec :=
  { sig := ⟨[.u64], .u64⟩
    contract := { «requires» := fun _ _ => h 2 = pure 7, «ensures» := fun _ _ _ _ => True } }
end CsShaped
mp unit
EOF
cat >"$work/agrees/CsShapedB.lean" <<'EOF'
module
public import Millipede.Meta
public meta import Millipede.Meta
public import CsShaped
public import AgA
open Lean Elab Command Term Millipede.Meta
run_cmd liftTermElabM do
  for (label, stmt) in [("forged extern", ``CsShaped.e.coreSpec),
      ("forged plain", ``CsShaped.q.coreSpec), ("recorded", ``AgA.g.coreSpec)] do
    let ty ← elabType (← `(($(mkCIdent stmt)).contract.requires .w64 [] → True))
    let v ← elabTermEnsuringType (← `(fun _ => True.intro)) ty
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let v ← instantiateMVars v
    match ← checkSealed `CsShapedB.probe ty v with
    | some msg => logInfo m!"{label}: refused: {msg}"
    | none => logInfo m!"{label}: accepted"
EOF
shaped_spec=$(lean_outside "$work/agrees" AgA CsShaped CsShapedB)
if ! echo "$shaped_spec" | grep -q "forged extern: refused: .*whose value is a statement about" \
   || ! echo "$shaped_spec" | grep -q "forged plain: refused: .*whose value is a statement about" \
   || ! echo "$shaped_spec" | grep -q "recorded: accepted"; then
  echo "test-multimodule: a hand-written \`coreSpec\` of the exempt type was cited, or the recorded one refused: $shaped_spec"
  status=1
fi
# A caller in another module reads its callee's recorded `coreSpec`, so its `safe` and `contract`
# must be proved as they are for a callee in its own module; `#check` of each fails when `mp def`
# left it open. The check catches the seeded bug of judging the imported `g.coreSpec` by its value,
# which refuses both proofs.
cat >"$work/agrees/CsCross.lean" <<'EOF'
module
public import Millipede.Meta
public import AgA
set_option experimental.vcgen true
namespace CsCross
open AgA
mp def callsG (x : UInt64) requires x < 50 ensures result ≥ x : UInt64 := g x
#check (callsG.safe : callsG.SafeGoal)
#check (callsG.contract : callsG.Contract)
end CsCross
mp unit
EOF
cross_spec=$(lean_outside "$work/agrees" AgA CsCross)
if echo "$cross_spec" | grep -q 'error' \
   || ! echo "$cross_spec" | grep -q 'callsG.safe : callsG.SafeGoal' \
   || ! echo "$cross_spec" | grep -q 'callsG.contract : callsG.Contract'; then
  echo "test-multimodule: a caller of an import was not proved safe and correct through the callee's coreSpec: $cross_spec"
  status=1
fi

# A value that must be known before the program runs, a constant used as a literal, a written cost
# bound, the length of an array in a signature and the bound of `min`, is evaluated with every
# definition unfolded, so it must not reach the body of a function: the declaration that holds it
# would then depend on that body. Each of the five is refused, here through a plain definition that
# applies `g` and, for the cost, through the function's own normal form, while the control, whose
# values come from plain definitions, is accepted. The check catches the seeded bug of evaluating
# such a value without `reduceStatic`'s refusal, which accepts all five.
mkdir -p "$work/static"
cat >"$work/static/StaticBody.lean" <<'EOF'
module
public import Millipede.Meta
namespace StaticBody
mp def g (x : UInt64) : UInt64 := x +% 5
noncomputable def k : UInt64 := (g 3).getD 0
noncomputable def n : Nat := ((g 100).getD 0).toNat
def plain : Nat := 4
def plainWord : UInt64 := 4
mp def viaConst ensures result = 8 : UInt64 := k
mp def viaCost cost n : UInt64 := 1
mp def viaArr (a : Millipede.Arr UInt64 n) : UInt64 := 0
mp def viaMin (x : Millipede.usize) : Millipede.usize := min x n
mp def viaOwn (x : UInt64) cost ((viaOwn 0).getD 0).toNat : UInt64 := x
mp def control (a : Millipede.Arr UInt64 plain) cost plain * 64 : UInt64 := plainWord
end StaticBody
EOF
static=$(lean_outside "$work/static" StaticBody)
if [ "$(echo "$static" | grep -c 'error')" != 5 ] \
   || [ "$(echo "$static" | grep -c 'it depends on the body of')" != 5 ]; then
  echo "test-multimodule: a value known before the program runs was computed from a body, or the control was refused: $static"
  status=1
fi
# Lean reserves the names of a definition's equation lemmas, so a theorem declared before `mp def g`
# under one of them, such as `g.Agrees.eq_def`, makes a definition that `mp def` generates fail.
# `g` must then not be a Millipede function. The check catches the seeded bug of `mp def` going on
# after a generated declaration failed, which records `g` with `g.Agrees` missing.
for reserved in "public theorem g.Agrees.eq_def : True := trivial" \
    "public theorem g.coreSpec.eq_def : True := trivial" \
    "private theorem g.Contract.eq_1 : True := trivial" \
    "public theorem g.DenoteEq.eq_unfold : True := trivial" \
    "public theorem g.Agrees.eq_unfold : True := trivial" \
    "public theorem g.coreSpec.eq_1 : True := trivial"; do
  cat >"$work/agrees/EqTaken.lean" <<EOF
module
public import Millipede.Meta
namespace EqTaken
$reserved
#guard_msgs (drop error) in
mp def g (x : UInt64) : UInt64 := x +% 5
mp def h (x : UInt64) : UInt64 := g x
end EqTaken
EOF
  taken=$(lean_outside "$work/agrees" EqTaken)
  if ! echo "$taken" | grep -q "is not a Millipede function"; then
    echo "test-multimodule: '$reserved' before mp def g left g a Millipede function: $taken"
    status=1
  fi
done
# `mp program` and `mp unit` record nothing when a declaration they make fails: an invariant that
# does not elaborate, a name reserved for the equation lemmas of the invariant, and one reserved for
# those of the module's interface. Neither program nor the interface may then be declared. The
# check catches the seeded bug of `mp program` recording the program before its invariant is made,
# and of `mp unit` publishing the unit with a taken equation-lemma name.
cat >"$work/agrees/PgFail.lean" <<'EOF'
module
public import Millipede.Meta
namespace PgFail
public structure R where
  x : UInt64
  deriving Millipede.Data
mp def pInit (r : &mut R) : Unit := do
  r.x := 0
mp def pStep (r : &mut R) : Unit := do
  r.x := r.x +% 1
#guard_msgs (drop error) in
mp program p (root : R) init pInit step pStep invariant fun r => r.nonsense
public theorem q.Invariant.eq_def : True := trivial
#guard_msgs (drop error) in
mp program q (root : R) init pInit step pStep invariant fun _ => True
end PgFail
public theorem PgFail.interface.eq_def : True := trivial
#guard_msgs (drop error) in
mp unit
#check PgFail.p
#check PgFail.q
#check PgFail.interface
EOF
pgfail=$(lean_outside "$work/agrees" PgFail)
for c in PgFail.p PgFail.q PgFail.interface; do
  if ! echo "$pgfail" | grep -q "Unknown identifier \`$c\`"; then
    echo "test-multimodule: a failed mp program or mp unit left \`$c\` declared: $pgfail"
    status=1
  fi
done

# Generic functions. GenericA defines `fill`, generic over a type and a length, and `total`,
# generic over a length. GenericB calls `fill` at UInt64 and 4, and GenericC calls it at UInt8 and
# 16 and again at UInt64 and 4, and calls `total` at 4. `mp build` compiles each of the three
# instances once, in GenericA, from the bodies that GenericA's unit holds, and writes each
# instance's object beside the executable. Both executables must exit with 31.
gen_build() {
  for module in GenericA GenericB GenericC; do
    lake build "Millipede.Examples.$module" >>"$work/build.log" 2>&1 \
      || { grep -E 'error' "$work/build.log" | head; return 1; }
  done
}
# Link the program `generic` into DIR, with Millipede's linker as DIR/generic.run and with gcc as
# DIR/generic.gcc, and print the two exit statuses.
gen_link() {
  local dir=$1
  mkdir -p "$dir"
  cat >"$dir/emit.lean" <<EOF
import Millipede.Examples.GenericC
mp emit Millipede.Examples.GenericA "$dir/a.o"
mp emit Millipede.Examples.GenericB "$dir/b.o"
mp emit Millipede.Examples.GenericC "$dir/c.o"
mp build Millipede.Examples.Generic.generic "$dir/generic.run" unproved
EOF
  lake env lean "$dir/emit.lean" || return 1
  gcc -nostdlib -static -o "$dir/generic.gcc" "$dir/a.o" "$dir"/generic.run.inst*.o "$dir/b.o" \
    "$dir/c.o" "$dir/generic.run.entry.o" || return 1
  timeout 10 "$dir/generic.run"; echo -n "$? "
  timeout 10 "$dir/generic.gcc"; echo "$?"
}
gen_build || { echo "test-multimodule: the generic modules do not build"; exit 1; }
# The specifications of `fill` and `total` are proved once for every type and length, and that of
# `genInit` by citing `fill`'s at its instance; Lake replays the warnings of a module it built.
if grep -qE '(fill|total|genInit)\.spec` is not proved' "$work/build.log"; then
  echo "test-multimodule: a specification of the generic program is not proved:"
  grep -E '\.spec` is not proved' "$work/build.log" | head -3; status=1
fi
# The Core theorems of `fill` and `total` are proved once for every instance, and those of
# `genInit` by citing `fill`'s at its instance; a `denote_eq` that is not proved fails the build.
if grep -qE '(fill|total|genInit)\.(safe|contract)` is not proved|are not stated' "$work/build.log"; then
  echo "test-multimodule: a Core theorem of the generic program is not proved:"
  grep -E '(safe|contract)` is not proved|are not stated' "$work/build.log" | head -3; status=1
fi
ran=$(gen_link "$work/gen")
if [ "$ran" != "31 31" ]; then
  echo "test-multimodule: the program of generic instances exited with $ran, not 31 31"; status=1
fi
instances=$(for o in "$work"/gen/generic.run.inst*.o; do nm "$o" | sed -n 's/^[0-9a-f]* T //p'; done \
  | sort | tr '\n' ' ')
expected_instances='Millipede.Examples.Generic.fill$b$16 Millipede.Examples.Generic.fill$w$4 Millipede.Examples.Generic.total$4 '
if [ "$instances" != "$expected_instances" ]; then
  echo "test-multimodule: the instances compiled are '$instances', not '$expected_instances'"
  status=1
fi
# An edit of the body of `total` that keeps its declaration, `+%` to `-%` on the line marked
# GENERIC-A-BODY, rebuilds GenericA alone. GenericA's public olean stays as it was, because its
# unit holds the bodies of generic functions beside its object, which only a file that links
# sees; Lake rebuilds neither GenericB nor GenericC; and the link recompiles the instance of
# `total` from the new body, so the program now exits with (3 - 28) mod 256 = 231.
cp $(module_files GenericA GenericB GenericC) "$work/"
grep -qF -- 's +% a[i] -- GENERIC-A-BODY' "$source_generic" \
  || { echo "test-multimodule: no line marked GENERIC-A-BODY"; exit 1; }
sed -i 's/s +% a\[i\] -- GENERIC-A-BODY/s -% a[i] -- GENERIC-A-BODY/' "$source_generic"
: >"$work/build.log"
gen_build || { echo "test-multimodule: the generic modules do not build after the edit"; exit 1; }
gen_changed() { ! cmp -s "$work/$1" "$olean/$1"; }
gen_changed GenericA.olean.private \
  || { echo "test-multimodule: the edit of a generic body did not change GenericA's private olean"; status=1; }
if gen_changed GenericA.olean; then
  echo "test-multimodule: the edit of a generic body changed the public olean of GenericA"; status=1
fi
for file in GenericB.olean GenericB.trace GenericC.olean GenericC.trace; do
  if gen_changed "$file"; then
    echo "test-multimodule: the edit of a generic body changed $file"; status=1
  fi
done
rebuilt=$(grep -oE 'Built Millipede\.Examples\.(GenericB|GenericC)\b' "$work/build.log" | sort -u)
if [ -n "$rebuilt" ]; then
  echo "test-multimodule: the edit of a generic body rebuilt importers: $(echo $rebuilt)"; status=1
fi
ran=$(gen_link "$work/gen-edited")
if [ "$ran" != "231 231" ]; then
  echo "test-multimodule: after the edit of a generic body the program exited with $ran, not 231 231"
  status=1
fi
if ! cmp -s "$work/gen/c.o" "$work/gen-edited/c.o" || ! cmp -s "$work/gen/b.o" "$work/gen-edited/b.o"; then
  echo "test-multimodule: the edit of a generic body changed the object of a caller"; status=1
fi
cp "$work/GenericA.lean.orig" "$source_generic"
gen_build || { echo "test-multimodule: the restored generic modules do not build"; exit 1; }
# A module that imports GenericA sees the declarations of its generic functions but not their
# bodies, which its unit publishes only to a file that sees its private part, so an importer's
# compile, and an instance compiled anywhere but at the link, cannot reach them. The file that
# links sees them. The check catches the seeded bug of the unit's exported entries keeping the
# bodies of generic functions.
mkdir -p "$work/genprobe"
cat >"$work/genprobe/GenProbe.lean" <<'EOF'
module
public import Millipede.Meta
public meta import Millipede.Meta
public import Millipede.Examples.GenericA
open Lean Elab Command Millipede.Meta
run_cmd do
  let some u := findUnit? (← getEnv) `Millipede.Examples.GenericA | throwError "no unit"
  logInfo m!"importer: bodies {u.generics.length}, declarations {u.interface.exports.length}"
EOF
cat >"$work/genprobe/linker.lean" <<'EOF'
import Millipede.Examples.GenericA
open Lean Elab Command Millipede.Meta
run_cmd do
  let some u := findUnit? (← getEnv) `Millipede.Examples.GenericA | throwError "no unit"
  logInfo m!"linker: bodies {u.generics.length}"
EOF
probed=$(lean_outside "$work/genprobe" GenProbe; lake env lean "$work/genprobe/linker.lean" 2>&1)
if ! echo "$probed" | grep -q 'importer: bodies 0, declarations 2' \
   || ! echo "$probed" | grep -q 'linker: bodies 2'; then
  echo "test-multimodule: an importer of GenericA saw a generic body, or the link did not: $probed"
  status=1
fi

# Generic structures and generic functions that call generic functions. StackA defines `put`,
# generic over a type and a length; StackB defines `Stack T n` and the generic `push`, `pop`,
# `peek`, `size` and `tryPush`, where `push` calls `put` and `tryPush` calls `size` and `push`, each
# at its own type and length; StackC evaluates a postfix expression on a `Stack UInt64 32` and
# calls only StackB's functions. The driver finds the instances of `push` and `put` at the link,
# from the lists StackB's and StackA's units record, and compiles each in the unit of its generic
# function. Both executables must exit with 37, and every theorem of the three modules is proved.
for module in StackA StackB StackC; do
  lake build "Millipede.Examples.$module" >>"$work/stack.log" 2>&1 \
    || { echo "test-multimodule: the stack modules do not build"; grep -E 'error' "$work/stack.log" | head; exit 1; }
done
if grep -qE 'is not proved|are not stated|are not all proved' "$work/stack.log"; then
  echo "test-multimodule: a theorem of the stack program is not proved:"
  grep -E 'is not proved|are not stated|are not all proved' "$work/stack.log" | head -3; status=1
fi
mkdir -p "$work/stack"
cat >"$work/stack/emit.lean" <<EOF
import Millipede.Examples.StackC
mp emit Millipede.Examples.StackA "$work/stack/a.o"
mp emit Millipede.Examples.StackB "$work/stack/b.o"
mp emit Millipede.Examples.StackC "$work/stack/c.o"
mp build Millipede.Examples.Stack.stack "$work/stack/stack.run"
EOF
if lake env lean "$work/stack/emit.lean" >"$work/stack/emit.log" 2>&1 \
   && gcc -nostdlib -static -o "$work/stack/stack.gcc" "$work/stack/a.o" \
     "$work"/stack/stack.run.inst*.o "$work/stack/b.o" "$work/stack/c.o" \
     "$work/stack/stack.run.entry.o"; then
  ran="$(timeout 10 "$work/stack/stack.run"; echo -n "$? ")$(timeout 10 "$work/stack/stack.gcc"; echo "$?")"
  if [ "$ran" != "37 37" ]; then
    echo "test-multimodule: the stack program exited with $ran, not 37 37"; status=1
  fi
  instances=$(for o in "$work"/stack/stack.run.inst*.o; do nm "$o" | sed -n 's/^[0-9a-f]* T //p'; done \
    | sort | tr '\n' ' ')
  expected_instances='Millipede.Examples.Stack.peek$w$32 Millipede.Examples.Stack.pop$w$32 Millipede.Examples.Stack.push$w$32 Millipede.Examples.Stack.put$w$32 Millipede.Examples.Stack.size$w$32 Millipede.Examples.Stack.tryPush$w$32 '
  if [ "$instances" != "$expected_instances" ]; then
    echo "test-multimodule: the stack instances compiled are '$instances', not '$expected_instances'"
    status=1
  fi
else
  echo "test-multimodule: the stack program does not link:"; head "$work/stack/emit.log"; status=1
fi

# Views lent to instances. CodecA defines `putAll`, `putArr`, `getAll` and `getArr`, generic over
# the element type, which take writers, cursors and slices; `putArr` and `getArr` lend a slice of
# their array to the other two. CodecB's program `codec` packs four samples of two words twice
# through a writer, and a tag of three bytes, reads the second batch back through a cursor, and
# exits with the sum of the values and the bytes, 88. Both executables must exit with 88, the
# driver must compile the five instances at a sample and at bytes, and every theorem of the two
# modules is proved.
for module in CodecA CodecB; do
  lake build "Millipede.Examples.$module" >>"$work/codec.log" 2>&1 \
    || { echo "test-multimodule: the codec modules do not build"; grep -E 'error' "$work/codec.log" | head; exit 1; }
done
if grep -qE 'are not stated|are not all proved' "$work/codec.log"; then
  echo "test-multimodule: a theorem of the codec program is not proved:"
  grep -E 'are not stated|are not all proved' "$work/codec.log" | head -3; status=1
fi
mkdir -p "$work/codec"
cat >"$work/codec/emit.lean" <<EOF
import Millipede.Examples.CodecB
mp emit Millipede.Examples.CodecA "$work/codec/a.o"
mp emit Millipede.Examples.CodecB "$work/codec/b.o"
mp build Millipede.Examples.Codec.codec "$work/codec/codec.run"
EOF
if lake env lean "$work/codec/emit.lean" >"$work/codec/emit.log" 2>&1 \
   && gcc -nostdlib -static -o "$work/codec/codec.gcc" "$work/codec/a.o" \
     "$work"/codec/codec.run.inst*.o "$work/codec/b.o" "$work/codec/codec.run.entry.o"; then
  ran="$(timeout 10 "$work/codec/codec.run"; echo -n "$? ")$(timeout 10 "$work/codec/codec.gcc"; echo "$?")"
  if [ "$ran" != "88 88" ]; then
    echo "test-multimodule: the codec program exited with $ran, not 88 88"; status=1
  fi
  instances=$(for o in "$work"/codec/codec.run.inst*.o; do nm "$o" | sed -n 's/^[0-9a-f]* T //p'; done \
    | sort | tr '\n' ' ')
  expected_instances='Millipede.Examples.Codec.getArr$S02_ww$4 Millipede.Examples.Codec.putAll$b Millipede.Examples.Codec.putAll$S02_ww Millipede.Examples.Codec.putArr$S02_ww$4 _private.Millipede.Examples.CodecA.0.Millipede.Examples.Codec.getAll$S02_ww '
  if [ "$instances" != "$expected_instances" ]; then
    echo "test-multimodule: the codec instances compiled are '$instances', not '$expected_instances'"
    status=1
  fi
else
  echo "test-multimodule: the codec program does not link:"; head "$work/codec/emit.log"; status=1
fi

# The containers of Millipede/Lib in a program: LruCache joins a `Map UInt64 16` and a `Links 16`
# in an LRU cache, and LruDemo runs it on a fixed sequence of puts and gets that evicts keys and
# exits with 120, the sum of four values its model gives. The program links the instances of the
# two containers' functions at 16, and every theorem of the modules is proved.
for module in LruCache LruDemo LruServer; do
  lake build "Millipede.Examples.$module" >>"$work/lru.log" 2>&1 \
    || { echo "test-multimodule: the LRU modules do not build"; grep -E 'error' "$work/lru.log" | head; exit 1; }
done
if grep -qE 'is not proved|are not stated|are not all proved' "$work/lru.log"; then
  echo "test-multimodule: a theorem of the LRU modules is not proved:"
  grep -E 'is not proved|are not stated|are not all proved' "$work/lru.log" | head -3; status=1
fi
mkdir -p "$work/lru"
cat >"$work/lru/emit.lean" <<EOF
import Millipede.Examples.LruDemo
mp emit Millipede.Lib.Map "$work/lru/map.o"
mp emit Millipede.Lib.Links "$work/lru/links.o"
mp emit Millipede.Examples.LruCache "$work/lru/cache.o"
mp emit Millipede.Examples.LruDemo "$work/lru/demo.o"
mp build Millipede.Examples.Lru.lruDemo "$work/lru/demo.run"
EOF
if lake env lean "$work/lru/emit.lean" >"$work/lru/emit.log" 2>&1; then
  ran="$(timeout 10 "$work/lru/demo.run"; echo "$?")"
  if [ "$ran" != "120" ]; then
    echo "test-multimodule: the LRU program exited with $ran, not 120"; status=1
  fi
else
  echo "test-multimodule: the LRU program does not link:"; head "$work/lru/emit.log"; status=1
fi

# The premises of the headline for the programs `generic`, `stack` and `codec` that a computation decides:
# their units are separate compiles of modules and of instances, in link order, and they link and
# load, as `Tests/Programs/GenericHeadline.lean` pins.
# The link reads the units only in a file that is not a module, so the check runs from one.
lake build Millipede.Tests.Programs.GenericHeadline >>"$work/headline.log" 2>&1 \
  || { echo "test-multimodule: the headline test of the generic programs does not build"; status=1; }
mkdir -p "$work/headline"
cat >"$work/headline/check.lean" <<'EOF'
import Millipede.Tests.Programs.GenericHeadline
open Lean Elab Command Millipede Millipede.Meta Millipede.Tests.Programs.GenericHeadline
run_cmd do
  let some toolchain := toolchainNamed? defaultTarget | throwError "no target"
  for (name, lines) in expected do
    let some declared := (programExt.getState (← getEnv)).find? name.toName
      | throwError "{name} is not a program"
    let units ← declared.units.mapM fun m => return (← linkedUnit .missing toolchain m).1
    let got := report toolchain units declared.entry
    unless got == lines do throwError "the report of {name} is {got}, not {lines}"
EOF
if ! lake env lean "$work/headline/check.lean" >"$work/headline/check.log" 2>&1; then
  echo "test-multimodule: the premises of the headline for the generic programs do not hold:"
  head "$work/headline/check.log"; status=1
fi

# The containers of Millipede/Lib across modules. TimerA keeps a `Ring` of ready work and a
# `SortedVec` of timers, and TimerB's reactor arms four timers, two of them at the same deadline,
# and runs the work due at each step. The program `timerRun` folds each piece of work into a
# checksum in the order it ran and exits with the checksum's low byte, 224, once the clock reaches
# 100, so a ring that gave its work back out of order, or a sorted insert that put an equal key
# first, would change it. Every theorem of the two modules is proved.
lake build Millipede.Examples.TimerB >"$work/timer.log" 2>&1 \
  || { echo "test-multimodule: the timer modules do not build"; grep -E 'error' "$work/timer.log" | head; exit 1; }
if grep -E 'is not proved|are not stated|are not all proved' "$work/timer.log" | grep -qE 'Timer|Lib/(Vec|Ring|SortedVec)'; then
  echo "test-multimodule: a theorem of the timer program is not proved:"
  grep -E 'is not proved|are not stated|are not all proved' "$work/timer.log" | head -3; status=1
fi
mkdir -p "$work/timer"
cat >"$work/timer/emit.lean" <<EOF
import Millipede.Examples.TimerB
mp build Millipede.Examples.Timer.timerRun "$work/timer/timer.run"
EOF
if lake env lean "$work/timer/emit.lean" >"$work/timer/emit.log" 2>&1; then
  ran=$(timeout 10 "$work/timer/timer.run"; echo "$?")
  if [ "$ran" != "224" ]; then
    echo "test-multimodule: the timer program exited with $ran, not 224"; status=1
  fi
else
  echo "test-multimodule: the timer program does not link:"; head "$work/timer/emit.log"; status=1
fi

# Indices, units and linearity across modules. MultiIdxA defines a door whose state is a type
# index, units of time and a linear token; MultiIdxB and MultiIdxC call its functions at those
# types, and their `#guard_msgs` hold the refusals of a door in the wrong state, a time in the
# wrong unit, a dropped token and a token used twice, each a type of MultiIdxA used in another
# module. The check catches the seeded bug of reading linearity only from the current module's
# types, which accepts the dropped and the doubly used token.
lake build Millipede.Examples.MultiIdxC >>"$work/build.log" 2>&1 \
  || { echo "test-multimodule: the modules of indices, units and linearity do not build"; grep -E 'error' "$work/build.log" | head; status=1; }

# A tactic block run while a declaration is elaborated could unfold the body of an earlier function
# and leave only a numeral, so that a parameter's type, an array's length, a written cost or a
# contract would be chosen by that body and the term left would name no function. Each tactic
# block, `‹t›` and `show … by` in an `mp def`, `mp extern` or `mp program` is refused, here in a
# type index, an array length, a cost, a `requires` and an extern's and a program's root type. The
# check catches the seeded bug of elaborating the declaration's terms as Lean terms without the
# refusal, under which `g`'s index, `k`'s length and `c`'s cost are chosen by the body of `f`.
mkdir -p "$work/decltac"
cat >"$work/decltac/DeclTac.lean" <<'EOF'
module
public import Millipede.Meta
open Millipede
namespace DeclTac
public structure Door (n : Nat) where
  v : UInt64
  deriving Data
mp def f (x : UInt64) : UInt64 := x +% 2
mp def g (d : Door (by first
    | (fail_if_success (have : f 3 ≠ some 5 := by with_unfolding_all decide)); exact 2
    | exact 1)) : UInt64 := d.v
mp def k (a : Arr UInt64 (by first
    | (fail_if_success (have : f 3 ≠ some 5 := by with_unfolding_all decide)); exact 2
    | exact 1)) : UInt64 := 0
mp def c (x : UInt64) cost (by first
    | (fail_if_success (have : f 3 ≠ some 5 := by with_unfolding_all decide)); exact 100
    | exact 200) : UInt64 := x
mp def r (x : UInt64) requires (by first
    | (fail_if_success (have : f 3 ≠ some 5 := by with_unfolding_all decide)); exact x < 5
    | exact True) : UInt64 := x
mp def s (d : Door (show Nat by exact 2)) : UInt64 := d.v
public def two : Nat := 2
mp def t (d : Door ‹Nat›) : UInt64 := d.v
mp extern c "seed_ext" e (x : UInt64) : Door (by exact two)
mp program p (root : Door (by exact 2)) init f step f invariant fun _ => True
end DeclTac
EOF
decltac=$(lean_outside "$work/decltac" DeclTac)
if [ "$(echo "$decltac" | grep -c 'a tactic block is not part of')" != 8 ]; then
  echo "test-multimodule: a tactic block in a declaration was not refused: $decltac"; status=1
fi

# Linearity and the layout of a type are its own module's: a type is linear when the module that
# defines it declares `T.instLinear`, and the `Data` instance of a type must be that module's. LinA
# defines a linear token and a plain structure. LinB declares the plain one linear by an orphan
# instance, one of them under the owner's name, and LinC, which imports both, must still pass a
# plain value on and drop one. LinE erases the token's instance and must still be refused when it
# drops a token. LinY derives `Linear` and `Data` for LinA's `W`, and LinD gives `Plain` a `Data`
# instance of its own; both are refused. The check catches the seeded bug of deciding linearity and
# the layout by instance search in the importer, which accepts LinE, LinY and LinD and refuses
# LinC.
mkdir -p "$work/lin"
cat >"$work/lin/LinA.lean" <<'EOF'
module
public import Millipede.Meta
open Millipede
namespace LinA
public structure Tok where
  serial : UInt64
  deriving Linear, Data
public structure Plain where
  v : UInt64
  deriving Data
public structure W where
  v : UInt64
mp def spend (t : Tok) : UInt64 := do
  let ⟨serial⟩ := t
  serial
public mp def usePlain (p : Plain) : UInt64 := p.v
end LinA
mp unit
EOF
cat >"$work/lin/LinB.lean" <<'EOF'
module
public import LinA
namespace LinB
public instance : Millipede.Linear LinA.Plain := ⟨⟩
end LinB
public instance LinA.Plain.instLinear : Millipede.Linear LinA.Plain := ⟨⟩
EOF
cat >"$work/lin/LinC.lean" <<'EOF'
module
public import LinA
import LinB
open Millipede
namespace LinC
open LinA
mp def callUse (p : Plain) : UInt64 := usePlain p
mp def dropPlain (p : Plain) : UInt64 := 7
#check (Tok.instLinear : Millipede.Linear Tok)
#check (Tok.instData : Millipede.Data Tok)
end LinC
mp unit
EOF
cat >"$work/lin/LinE.lean" <<'EOF'
module
public import LinA
open Millipede
namespace LinA
attribute [-instance] LinA.Tok.instLinear
mp def drop (t : Tok) : UInt64 := 7
end LinA
EOF
cat >"$work/lin/LinY.lean" <<'EOF'
module
public import LinA
open Millipede
deriving instance Millipede.Linear, Millipede.Data for LinA.W
EOF
cat >"$work/lin/LinD.lean" <<'EOF'
module
public import LinA
open Millipede
namespace LinD
public instance (priority := high) orphanData : Millipede.Data LinA.Plain :=
  ⟨.scalar .u64, fun _ => .u64 0⟩
mp def k (p : LinA.Plain) : UInt64 := p.v
end LinD
EOF
linpos=$(lean_outside "$work/lin" LinA LinB LinC) \
  || { echo "test-multimodule: a type's linearity was changed by a module that does not define it: $linpos"; status=1; }
if ! lean_outside "$work/lin" LinE | grep -q 'the linear value of `t`, of type LinA.Tok, is never used'; then
  echo "test-multimodule: erasing a token's instance made it ordinary"; status=1
fi
if ! lean_outside "$work/lin" LinY | grep -q 'is derived in the module that defines'; then
  echo "test-multimodule: a module derived an instance for a type it does not define"; status=1
fi
if ! lean_outside "$work/lin" LinD | grep -q 'is not the one of the module that defines'; then
  echo "test-multimodule: a module's own Data instance changed another module's type"; status=1
fi

# A type's indices are reduced as every module sees them, in the public view, so that its owner
# and an importer compute the same: UnA's `ms` is not exposed, so `wait`'s index stays `ms`, and
# UnB's call of `wait` at `Q ms` is accepted; the scale of `ms` is then unknown to UnA too, so UnO's
# conversion from `ms` in the module that defines it is refused, as it is in an importer. The check
# catches the seeded bug of reducing indices with the owner's private view, which publishes `ms`'s
# value, refuses UnB's call and accepts UnO's conversion.
mkdir -p "$work/units"
cat >"$work/units/UnA.lean" <<'EOF'
module
public import Millipede.Meta
open Millipede
namespace UnA
public inductive Dim where
  | time
  | bytes
public def ms : Measure Dim := ⟨.time, 1000000⟩
public mp def wait (t : Q ms) : Q ms := t
end UnA
mp unit
EOF
cat >"$work/units/UnB.lean" <<'EOF'
module
public import UnA
open Millipede
namespace UnB
open UnA
mp def callWait (t : Q ms) : Q ms := wait t
end UnB
mp unit
EOF
cat >"$work/units/UnO.lean" <<'EOF'
module
public import Millipede.Meta
open Millipede
namespace UnO
public inductive Dim where
  | time
public def ms : Measure Dim := ⟨.time, 1000000⟩
public abbrev ns : Measure Dim := ⟨.time, 1⟩
mp def toNs (t : Q ms) requires t.val.toNat ≤ 18446744073709 : Q ns := Q.conv t
end UnO
EOF
unpos=$(lean_outside "$work/units" UnA UnB) \
  || { echo "test-multimodule: an owner and an importer reduced an index differently: $unpos"; status=1; }
if ! lean_outside "$work/units" UnO | grep -q 'the unit of Q ms does not reduce to a `Measure` as every module sees it'; then
  echo "test-multimodule: the owner of a unit converted with a scale that importers cannot see"; status=1
fi

# The constants that hold a function's bodies are named after the module that defines it. A file
# that imports MultiCiteA with `import all`, which sees the private part, must find all four for
# `g`. The check catches the seeded bug of naming them after the current module, which finds `g`
# alone.
mkdir -p "$work/bodies"
printf 'module\npublic import Millipede.Meta\npublic meta import Millipede.Meta\nimport all Millipede.Examples.MultiCiteA\n' \
  >"$work/bodies/Bodies.lean"
cat >>"$work/bodies/Bodies.lean" <<'EOF'
open Lean Elab Command Millipede.Meta
run_cmd do
  let env ← getEnv
  let some g := findFn? env `Millipede.Examples.MultiCite.g | throwError "no g"
  logInfo m!"bodies of g: {(bodyConsts env g).length}"
EOF
if ! lean_outside "$work/bodies" Bodies | grep -q 'bodies of g: 4'; then
  echo "test-multimodule: the constants of an imported function's bodies were not found"; status=1
fi

# A private function stays in its module. MultiPrivA keeps `digitVal` and `isSep` private and
# exports `twice` and `countDigits`, and MultiPrivB, whose `#guard_msgs` check that it can neither
# call nor name the private ones, links the program `privDigits`, which exits with
# `twice (countDigits 0x3735)`, 24, computed through `digitVal`. Both linkers must give it.
lake build Millipede.Examples.MultiPrivB >>"$work/build.log" 2>&1 \
  || { echo "test-multimodule: MultiPrivB does not build"; grep -E 'error' "$work/build.log" | head; exit 1; }
priv_prefix=_private.Millipede.Examples.MultiPrivA.0.Millipede.Examples.MultiPriv
mkdir -p "$work/priv"
cat >"$work/priv/emit.lean" <<EOF
import Millipede.Examples.MultiPrivB
mp emit Millipede.Examples.MultiPrivA "$work/priv/a.o"
mp emit Millipede.Examples.MultiPrivB "$work/priv/b.o"
mp build Millipede.Examples.MultiPrivB.privDigits "$work/priv/p.run" c ["$work/sys.o"]
EOF
if lake env lean "$work/priv/emit.lean" \
    && gcc -nostdlib -static -o "$work/priv/p.gcc" "$work/sys.o" "$work/priv/a.o" \
      "$work/priv/b.o" "$work/priv/p.run.entry.o"; then
  for linker in run gcc; do
    timeout 10 "$work/priv/p.$linker" </dev/null
    got=$?
    if [ "$got" != 24 ]; then
      echo "test-multimodule: privDigits linked by $linker exited with $got, not 24"; status=1
    fi
  done
else
  echo "test-multimodule: privDigits does not emit or link"; status=1
fi

# Print the binding of each symbol of the object $1 whose name ends with one of the rest, as
# NAME=BINDING.
bindings() {
  local obj=$1; shift
  for name in "$@"; do
    echo "$name=$(readelf -sW "$obj" | awk -v n="$name" '$8 ~ ("\\." n "$") { print $5 }')"
  done
}
# The object file holds the private functions' symbols as local ones, which no other object links
# to, and the public ones as global.
expected='digitVal=LOCAL isSep=LOCAL twice=GLOBAL countDigits=GLOBAL'
got=$(bindings "$work/priv/a.o" digitVal isSep twice countDigits | tr '\n' ' ' | sed 's/ $//')
if [ "$got" != "$expected" ]; then
  echo "test-multimodule: the symbols of MultiPrivA are bound as $got, not $expected"; status=1
fi
# A C object that calls a private function by its symbol does not link.
cat >"$work/priv/peek.c" <<EOF
extern unsigned long digit_val(unsigned long) __asm__("$priv_prefix.digitVal");
unsigned long peek(unsigned long c) { return digit_val(c); }
EOF
gcc -O1 -ffreestanding -fno-stack-protector -c -o "$work/priv/peek.o" "$work/priv/peek.c"
if gcc -nostdlib -static -o "$work/priv/peek" "$work/sys.o" "$work/priv/a.o" "$work/priv/b.o" \
    "$work/priv/p.run.entry.o" "$work/priv/peek.o" 2>/dev/null; then
  echo "test-multimodule: a C object linked to the private digitVal"; status=1
fi
# The seeded bug of writing the unit's object as the link reads it, with every symbol global,
# makes the check fail.
cat >"$work/priv/seeded.lean" <<EOF
import Millipede.Examples.MultiPrivB
open Lean Elab Command Millipede.Meta
run_cmd do
  let some { object := some o, .. } := findUnit? (← getEnv) \`Millipede.Examples.MultiPrivA
    | throwError "no object of MultiPrivA"
  Millipede.Emit.writeObjectFile "$work/priv/seeded.o" o
EOF
lake env lean "$work/priv/seeded.lean"
got=$(bindings "$work/priv/seeded.o" digitVal isSep twice countDigits | tr '\n' ' ' | sed 's/ $//')
if [ "$got" = "$expected" ]; then
  echo "test-multimodule: the check of local symbols missed the seeded global digitVal"; status=1
fi

# An edit of a private function's contract leaves the public part of its module byte for byte as
# it was, so Lake rebuilds no importer, while the same kind of edit of a public function's contract
# changes it and rebuilds MultiPrivB, the control that keeps the check from passing vacuously.
# Replace OLD by NEW on the line of MultiPrivA marked MARK, rebuild MultiPrivB, and print `same` or
# `changed` for MultiPrivA's public olean, then `rebuilt` when Lake rebuilt MultiPrivB.
edit_priv() {
  local mark=$1 old=$2 new=$3 o=$olean
  grep -qF -- "$old -- $mark" "$source_priv" || { echo "no line marked $mark"; return; }
  cp "$o/MultiPrivA.olean" "$o/MultiPrivB.olean" "$o/MultiPrivB.trace" "$work/priv/"
  sed -i "s/$old -- $mark/$new -- $mark/" "$source_priv"
  lake build Millipede.Examples.MultiPrivB >"$work/priv/build.log" 2>&1 || { echo "fails"; return; }
  cmp -s "$work/priv/MultiPrivA.olean" "$o/MultiPrivA.olean" && echo same || echo changed
  if grep -q 'Built Millipede\.Examples\.MultiPrivB\b' "$work/priv/build.log" \
      || ! cmp -s "$work/priv/MultiPrivB.trace" "$o/MultiPrivB.trace"; then
    echo rebuilt
  fi
  cp "$work/MultiPrivA.lean.orig" "$source_priv"
}
private_edit=$(edit_priv PRIV-A-CONTRACT 'ensures result ≤ 9 : UInt64 :=' 'ensures result < 10 : UInt64 :=' | tr '\n' ' ')
if [ "$private_edit" != "same " ]; then
  echo "test-multimodule: an edit of a private contract gave: $private_edit, not same"; status=1
fi
public_edit=$(edit_priv PRIV-A-PUBLIC 'requires x < 1000' 'requires x < 999' | tr '\n' ' ')
if [ "$public_edit" != "changed rebuilt " ]; then
  echo "test-multimodule: an edit of a public contract gave: $public_edit, not changed rebuilt"; status=1
fi
lake build Millipede.Examples.MultiPrivB >>"$work/build.log" 2>&1

# A function written without `public` or `private` is private, and one inside a `public section`
# is refused, so no section makes a module's functions public wholesale. The file is planted here
# because scripts/lib/lean-code.pl refuses a `public section` in a module of the repository that
# declares an `mp def`. Its marked functions, the control, elaborate inside the section.
mkdir -p "$work/sec"
cat >"$work/sec/Sec.lean" <<'EOF'
module
public import Millipede.Meta
namespace Sec
public section
public mp def marked (x : UInt64) : UInt64 := x
private mp def hidden (x : UInt64) : UInt64 := x
mp def unmarked (x : UInt64) : UInt64 := x
end
end Sec
EOF
sec=$(lean_outside "$work/sec" Sec)
if ! printf '%s\n' "$sec" | grep -qF '`unmarked` is inside a `public section`' \
    || [ "$(printf '%s\n' "$sec" | grep -c 'error')" != 1 ]; then
  echo "test-multimodule: an unmarked mp def in a public section was not refused alone: $sec"
  status=1
fi

if [ "$status" = 0 ]; then echo "test-multimodule: green"; else echo "test-multimodule: red"; exit 1; fi
