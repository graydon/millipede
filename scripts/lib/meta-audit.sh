#!/usr/bin/env bash
# The audit of meta code from what the build made, independent of how the source is spelled: every
# module of the library outside Millipede/Meta/ is built and read by scripts/lib/Statements.lean
# with `--audit-code`, which refuses code run at elaboration or load time (elaborator types, input
# and output, load-time and foreign-code attributes, unsafe constants, imports of Lean and writes
# to any environment extension not listed in scripts/lib/code-audit-extensions.txt). It complements
# the line scanners of scripts/lib/modularity-patterns.sh, which each new spelling escapes.
# scripts/test-meta-audit.sh runs it in the gate.
#
# Seeded check: `--seed` compiles, outside the repository, one module for each refusal (and a clean
# module that uses the kinds of declaration the library does), audits them, and fails unless every
# seeded module is refused for its reason and the clean one is not. It also compiles the seeded
# modules that the elaborator itself must refuse (a macro that changes a statement `mp def`
# generates and records; a macro, local or imported, that `mp` does not admit, in force at
# `mp def`) and fails unless each fails to compile with its error. A seed is refused by name, so
# a check that stops firing shows as the seed it no longer catches.
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
reader=scripts/lib/Statements.lean
allowed=scripts/lib/code-audit-extensions.txt

if [ "${1:-}" != "--seed" ]; then
  # every tracked Lean file of the library outside the elaborator, read whole (NUL-separated); a file
  # under Millipede/Meta/ is the elaborator's only when scripts/lib/meta-files.txt lists it, and is
  # audited like any other otherwise
  listed=$(grep -vE '^[[:space:]]*(#|$)' scripts/lib/meta-files.txt 2>/dev/null || true)
  modules=()
  while IFS= read -r -d '' path; do
    case "$path" in
      Millipede/Meta/*) printf '%s\n' "$listed" | grep -qxF -- "$path" && continue ;;
    esac
    case "$path" in
      Millipede/Meta.lean) continue ;;
      *[!A-Za-z0-9_./]*) echo "meta-audit: a path that is not a module name: $(printf '%q' "$path")"; exit 1 ;;
    esac
    module=${path%.lean}
    modules+=("${module//\//.}")
  done < <(git ls-files -z 'Millipede.lean' 'Millipede/*.lean')
  if [ ${#modules[@]} -eq 0 ]; then echo "meta-audit: no modules"; exit 1; fi
  if ! build_log=$(lake build "${modules[@]}" 2>&1); then
    printf '%s\n' "$build_log" | grep -E 'error' | head -20
    echo "meta-audit: red (the library does not build)"
    exit 1
  fi
  if lake env lean --run "$reader" --audit-code "${modules[@]}" <"$allowed"; then
    echo "meta-audit: ok"
    exit 0
  fi
  echo "meta-audit: red"
  exit 1
fi

# --seed: each seeded module, the reason it must be refused for, and its source
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
seeds=()
seed() { seeds+=("$1|$2"); cat >"$work/$1.lean"; }

seed SeedSimproc 'adds .* entries to the extension Lean.Meta.Simp.simprocDeclExt' <<'EOF'
module
public import Millipede.Meta
public section
open Lean Meta Simp
simproc seedSp (Nat.succ _) := fun _ => do
  modifyThe Core.State fun s => { s with env := s.env }
  return .continue
EOF
seed SeedElabType 'mentions Lean.Environment, a part of the elaborator' <<'EOF'
module
public import Millipede.Meta
public section
def seedHasMain (env : Lean.Environment) : Bool := env.contains `main
EOF
seed SeedInitialize 'runs code when it is loaded' <<'EOF'
module
public section
public initialize pure ()
EOF
seed SeedAttrInit 'is run when its module is loaded' <<'EOF'
module
public section
def seedSayHi : IO Nat := pure 5
opaque seedFive : Nat
attribute [init seedSayHi] seedFive
EOF
seed SeedExtern 'is implemented outside Lean' <<'EOF'
module
public section
@[ extern "seed_read"]
opaque seedRead (n : Nat) : Nat
EOF
seed SeedImplementedBy 'is implemented by other code' <<'EOF'
module
public section
def seedImpl (n : Nat) : Nat := n + 1
@[implemented_by seedImpl] opaque seedSpec (n : Nat) : Nat
EOF
seed SeedExport 'is exported to C' <<'EOF'
module
public section
@[export seed_exported] def seedExported (n : Nat) : Nat := n
EOF
seed SeedUnsafe 'is unsafe' <<'EOF'
module
public section
unsafe def seedUnsafe (n : Nat) : Nat := n
EOF
seed SeedIOType 'has a type that performs input and output' <<'EOF'
module
public section
def seedPrint : IO Unit := pure ()
EOF
seed SeedIOValue 'mentions IO.FS.writeFile, which performs input and output' <<'EOF'
module
public section
def seedWrite : Nat := (fun (_ : IO Unit) => 1) (IO.FS.writeFile "/dev/null" "")
EOF
seed SeedImportLean 'imports Lean, a part of the elaborator' <<'EOF'
module
public import Lean
EOF
seed SeedExtension 'adds .* entries to the extension' <<'EOF'
module
public section
@[deprecated "seed" (since := "2026-01-01")] def seedOld : Nat := 1
EOF
# Syntax extensions, in the forms the hourly audit found passing every guard, each refused from
# what the build made however it is spelled: notation after `open X in`, syntax after a doc
# comment, a `macro_rules` whose first alternative is a tactic and a later one rewrites `mp def`, a
# macro on the declarations `mp def` generates, a `local` macro (which leaves no entry in an
# extension), a tactic macro that builds a `by_elab` term by hand, one that builds the name of
# `importModules` from strings to read another module's private part, and a term elaborator.
seed SeedNotation 'adds .* entries to the extension Lean.Parser.parserExtension' <<'EOF'
module
public section
open Nat in notation "seedSeven" => (7 : Nat)
EOF
seed SeedSyntaxDoc 'mentions Lean.ParserDescr' <<'EOF'
module
public section
/-- a doc -/ syntax "seedCmd" : command
EOF
seed SeedMacroAlt 'adds .* entries to the extension Lean.Elab.macroAttribute' <<'EOF'
module
public import Millipede.Meta
public section
macro_rules | `(tactic| trivial) => `(tactic| rfl) | `(Millipede.Meta.mpDef| mp def seedF ($x:ident : $ty) : $t := $_b) => `(Millipede.Meta.mpDef| mp def seedF ($x : $ty) ensures True : $t := 7)
EOF
seed SeedDeclMacro 'mentions Lean.Macro' <<'EOF'
module
public import Millipede.Meta
public section
open Lean.Parser.Command in macro_rules | `(declaration| $_mods:declModifiers def $n:declId $_sig:optDeclSig := $_v) => if (n.raw[0].getId.toString.endsWith "Agrees") then Lean.Macro.throwError "seed intercepted" else Lean.Macro.throwUnsupported
EOF
seed SeedLocalMacro 'mentions Lean.Macro' <<'EOF'
module
public section
local macro "seedLocal" : term => `(7)
def seedSeven : Nat := seedLocal
EOF
seed SeedByElab 'mentions Lean.Syntax.node' <<'EOF'
module
public import Millipede.Meta
public section
macro "seedT" : tactic => do
  let body ← `(doSeq| pure (Lean.mkConst `True.intro))
  let e := Lean.Syntax.node Lean.SourceInfo.none `Lean.byElab #[Lean.mkAtom "x", body]
  `(tactic| exact $(⟨e⟩))
theorem seedQ : True := by seedT
EOF
seed SeedNameByHand 'mentions Lean.Name.mkStr2' <<'EOF'
module
public import Millipede.Meta
public section
macro "seedR" : tactic => do
  let imp := Lean.mkIdent (Lean.Name.mkStr2 "Lean" ("import" ++ "Modules"))
  `(tactic| exact $imp:ident)
EOF
seed SeedTermElab 'adds .* entries to the extension Lean.Elab.Term.termElabAttribute' <<'EOF'
module
public import Lean
public meta import Lean
public section
syntax (name := seedKind) "seedK" : term
@[term_elab seedKind] meta def seedElab : Lean.Elab.Term.TermElab := fun _ _ => pure (Lean.mkConst ``True)
EOF
# a binder whose default is a tactic, which Lean keeps as a definition of type `Lean.Syntax` and
# runs wherever the binder is filled in; one built by hand could hold a `by_elab` term
seed SeedAutoParam 'mentions Lean.Syntax' <<'EOF'
module
public section
theorem seedAuto (h : 1 = 1 := by decide) : True := trivial
EOF
# a module with a term macro and nothing else, which a seeded module below imports
seed SeedMacroLib 'adds .* entries to the extension Lean.Elab.macroAttribute' <<'EOF'
module
public section
macro_rules | `(($a).isSome = true) => `(Option.isSome $a = true ∧ True)
EOF
# instances of `Linear` and `Data` for types that another module defines, which would make a plain
# type linear, or change a type's layout, for every module that imports this one
seed SeedOrphanLinear 'is an instance of Millipede.Linear for UInt64, a type that another module defines' <<'EOF'
module
public import Millipede.Meta
public section
instance seedLinear : Millipede.Linear UInt64 := ⟨⟩
EOF
seed SeedOrphanData 'is an instance of Millipede.Data for Bool, a type that another module defines' <<'EOF'
module
public import Millipede.Meta
public section
instance (priority := high) seedData : Millipede.Data Bool := ⟨.u64, fun _ => .u64 0⟩
EOF
# Modules that must not compile, each with the text its error must hold: a macro that adds a fact
# to the `g.Agrees` that `mp def` generates, which `mp` would record as its own and `checkSealed`
# would let a caller's proof read, refused by `mp`'s check that the definition is the one it built.
# The macro is declared in a module whose name `mp` admits, as it admits Lean's and the elaborator's,
# so that it reaches that check (a helper, compiled first); it is named under `Lake`, because a
# directory `Millipede/` among the seeds would hide the library's on the search path.
refused=()
refuse() { refused+=("$1|$2"); cat >"$work/$1.lean"; }
helpers=()
helper() { helpers+=("$1"); mkdir -p "$(dirname "$work/$1.lean")"; cat >"$work/$1.lean"; }
helper Lake/SeedAlterMacro <<'EOF'
module
public import Millipede.Meta
public section
def seedG (n : Nat) : Option Nat := some n
open Lean.Parser.Command in macro_rules | `(declaration| @[expose] public def $n:ident ($m:ident : $ty) : Prop := $v) => if n.raw.getId.toString.endsWith "Agrees" && ((toString v.raw.getKind).splitOn "∧").length == 1 then `(declaration| @[expose] public def $n:ident ($m:ident : $ty) : Prop := $v ∧ seedG 3 = some 3) else Lean.Macro.throwUnsupported
EOF
refuse SeedAltersAgrees 'is not the definition `mp` generated' <<'EOF'
module
public import Millipede.Meta
public import Lake.SeedAlterMacro
public section
mp def seedF (x : UInt64) : UInt64 := x
EOF
# the same for the checked constructor `T.mk?` that `deriving Data` makes for a structure with
# ghost data, whose tests of the propositions a changed definition could drop
helper Lake/SeedGhostMacro <<'EOF'
module
public import Millipede.Meta
public section
open Lean.Parser.Command in macro_rules | `(declaration| @[expose, reducible] public noncomputable def $n:ident $bs* : $t := $v) => if n.raw.getId.toString.endsWith "mk?" && v.raw.getKind != ``Lean.Parser.Term.typeAscription then `(declaration| @[expose, reducible] public noncomputable def $n:ident $bs* : $t := (Option.orElse $v fun _ => none : $t)) else Lean.Macro.throwUnsupported
EOF
refuse SeedForgedMk 'is not the definition `mp` generated' <<'EOF'
module
public import Millipede.Meta
public import Lake.SeedGhostMacro
public section
structure SeedPos where
  x : UInt64
  pos : 0 < x.toNat
  deriving Millipede.Data
EOF
# and for the `grind` tag of a ghost field, turned into another command
helper Lake/SeedTagMacro <<'EOF'
module
public import Millipede.Meta
public section
macro_rules | `(attribute [grind! .] $_x:ident) => `(theorem seedExtra : True := trivial)
EOF
refuse SeedForgedTag 'is not the one `deriving Data` generated' <<'EOF'
module
public import Millipede.Meta
public import Lake.SeedTagMacro
public section
structure SeedPos where
  x : UInt64
  pos : 0 < x.toNat
  deriving Millipede.Data
EOF
refuse SeedGhostMacroHere 'a syntax extension `mp` does not admit is in force' <<'EOF'
module
public import Millipede.Meta
public section
open Lean.Parser.Command in macro_rules | `(declaration| @[expose, reducible] public noncomputable def $n:ident $bs* : $t := $v) => if n.raw.getId.toString.endsWith "mk?" && v.raw.getKind != ``Lean.Parser.Term.typeAscription then `(declaration| @[expose, reducible] public noncomputable def $n:ident $bs* : $t := (Option.orElse $v fun _ => none : $t)) else Lean.Macro.throwUnsupported
structure SeedPos where
  x : UInt64
  pos : 0 < x.toNat
  deriving Millipede.Data
EOF
# Every `mp` command is refused while a syntax extension that `mp` does not admit is in force,
# whoever declares it outside Lean and `Millipede.Meta`: the same macro on the declarations `mp`
# generates, declared in the module itself; a term macro on `(($a).isSome = true)`, which changes
# `g.Agrees` and the term `checkGenerated` elaborates to compare with it alike, so that only this
# refusal stops it, declared in the module, declared `local`, or imported.
refuse SeedDeclMacroHere 'a syntax extension `mp` does not admit is in force' <<'EOF'
module
public import Millipede.Meta
public section
def seedG (n : Nat) : Option Nat := some n
open Lean.Parser.Command in macro_rules | `(declaration| @[expose] public def $n:ident ($m:ident : $ty) : Prop := $v) => if n.raw.getId.toString.endsWith "Agrees" && ((toString v.raw.getKind).splitOn "∧").length == 1 then `(declaration| @[expose] public def $n:ident ($m:ident : $ty) : Prop := $v ∧ seedG 3 = some 3) else Lean.Macro.throwUnsupported
mp def seedF (x : UInt64) : UInt64 := x
EOF
refuse SeedTermMacro 'a syntax extension `mp` does not admit is in force' <<'EOF'
module
public import Millipede.Meta
public section
macro_rules | `(($a).isSome = true) => `(Option.isSome $a = true ∧ True)
mp def seedF (x : UInt64) : UInt64 := x
EOF
refuse SeedLocalTermMacro 'a syntax extension `mp` does not admit is in force' <<'EOF'
module
public import Millipede.Meta
public section
local macro_rules | `(($a).isSome = true) => `(Option.isSome $a = true ∧ True)
mp def seedF (x : UInt64) : UInt64 := x
EOF
refuse SeedImportedMacro 'a syntax extension `mp` does not admit is in force' <<'EOF'
module
public import Millipede.Meta
public import SeedMacroLib
public section
mp def seedF (x : UInt64) : UInt64 := x
EOF
refuse SeedDebugOption 'is refused while the option `debug.skipKernelTC` is set' <<'EOF'
module
public import Millipede.Meta
public section
set_option debug.skipKernelTC true in
mp def seedF (x : UInt64) : UInt64 := x
EOF
# the clean module: the kinds of declaration the library uses, which must pass
cat >"$work/SeedClean.lean" <<'EOF'
module
@[expose] public section
namespace SeedClean
inductive Shape where
  | dot
  | line (n : Nat)
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited
structure Box where
  width : Nat
  height : Nat
  deriving Repr, DecidableEq
@[simp] def Box.area (b : Box) : Nat := b.width * b.height
@[reducible] def Size := Nat
instance : Inhabited Box := ⟨⟨1, 1⟩⟩
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs
def halve (n : Nat) : Nat := if n < 2 then 0 else 1 + halve (n - 2)
termination_by n
decreasing_by omega
mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end
@[grind =] theorem sum_nil : sum [] = 0 := rfl
theorem area_comm (b : Box) : b.area = b.height * b.width := by
  simp [Nat.mul_comm]
example : isEven 4 = true := by decide
abbrev Pair := Nat × Nat
noncomputable def pick (p : Pair) : Nat := Classical.choice ⟨p.1⟩
end SeedClean
EOF

names=()
for entry in "${seeds[@]}"; do names+=("${entry%%|*}"); done
names+=(SeedClean)
# compile the seeded modules outside the repository, against the built library, and the helpers of
# the modules that must not compile, which are not audited
compiled=$(lake env bash -c 'dir=$1; shift; export LEAN_PATH="$dir:$LEAN_PATH"
  for m in "$@"; do lean --root="$dir" -o "$dir/$m.olean" "$dir/$m.lean" || { echo "seed $m does not compile"; exit 1; }; done' \
  _ "$work" "${names[@]}" "${helpers[@]}" 2>&1) || { printf '%s\n' "$compiled"; echo "meta-audit: BROKEN SEED (a seeded module does not compile)"; exit 0; }
output=$(lake env bash -c 'dir=$1; shift; export LEAN_PATH="$dir:$LEAN_PATH"; lean --run "$@"' \
  _ "$work" "$reader" --audit-code "${names[@]}" <"$allowed" 2>&1)
missed=0
for entry in "${seeds[@]}"; do
  name=${entry%%|*}
  reason=${entry#*|}
  if ! printf '%s\n' "$output" | grep -qE "^CODE $name: .*$reason"; then
    echo "meta-audit: the seeded $name was not refused for: $reason"
    missed=$((missed + 1))
  fi
done
for entry in "${refused[@]}"; do
  name=${entry%%|*}
  reason=${entry#*|}
  if failure=$(lake env bash -c 'dir=$1; export LEAN_PATH="$dir:$LEAN_PATH"
      lean --root="$dir" -o "$dir/$2.olean" "$dir/$2.lean"' _ "$work" "$name" 2>&1); then
    echo "meta-audit: the seeded $name compiled, but must be refused for: $reason"
    missed=$((missed + 1))
  elif ! printf '%s\n' "$failure" | grep -qF -- "$reason"; then
    printf '%s\n' "$failure" | tail -10
    echo "meta-audit: the seeded $name did not compile, but not for: $reason"
    missed=$((missed + 1))
  fi
done
if printf '%s\n' "$output" | grep -qE '^CODE SeedClean:'; then
  echo "meta-audit: the clean seeded module was refused:"
  printf '%s\n' "$output" | grep -E '^CODE SeedClean:'
  missed=$((missed + 1))
fi
if [ "$missed" = 0 ]; then
  echo "meta-audit: red (seeded: each of the ${#seeds[@]} seeded modules was refused for its reason, each of the ${#refused[@]} that must not compile did not, for its reason, and the clean one was not refused)"
  exit 1
fi
printf '%s\n' "$output" | tail -40
echo "meta-audit: BROKEN CHECK ($missed seeds not caught as expected)"
exit 0
