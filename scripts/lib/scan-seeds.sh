#!/usr/bin/env bash
# Seeded checks of the line scanners, scripts/test-modularity.sh and scripts/precommit-modularity.sh
# (on the staged index, as the pre-commit hook runs it, and on a range of commits, as the
# reference-transaction hook runs it), for the refusals the hourly audits found missing: paths with
# newlines, git attributes that hide a diff, submodules, Lean files outside the library, meta code
# spelled past the patterns (simplification procedures, `public` or `private initialize`,
# `attribute [init …]`, an attribute or `meta` split across lines, `@[ extern`), input and output
# on processes, escaped names, the elaborator's `Core.State` and `getThe`, a statement about every
# symbol's realisation under any binder, a lakefile that builds code from outside Millipede/ (an
# inline table included), syntax, macros and syntax quotations outside Millipede/Meta/ wherever
# they stand on their line, code hidden behind a comment marker inside a string, a raw string, a
# character literal read as the start of a string, a library file without the `module` header,
# input and output in the library, a file under Millipede/Meta/ that scripts/lib/meta-files.txt does
# not list, more than tactic macros that only rewrite tactics in Millipede/Meta/ProofTactics.lean,
# and an option under `debug` anywhere, Millipede/Meta/ included.
#
# It clones the repository into a temporary directory, puts the scanners of the working tree in
# it, plants every seed in one commit, and runs the three scans. Each seed must be named, for its
# reason, in the output of each scan; a clean commit must pass all three first. It exits 0 when
# every seed was refused and 1, naming the seeds, when one was not, which is the failure this
# check exists to show. scripts/test-scan-seeds.sh runs it in the gate.
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone -q "$root" "$work/repo"
cd "$work/repo"
# the scanners of the working tree, so that the check reads what is about to be committed
cp "$root/scripts/test-modularity.sh" "$root/scripts/precommit-modularity.sh" scripts/
cp "$root/scripts/lib/modularity-patterns.sh" "$root/scripts/lib/lakefile-roots.pl" "$root/scripts/lib/lean-code.pl" scripts/lib/
cp "$root/scripts/lib/meta-files.txt" scripts/lib/
commit() { git -c user.name=seed -c user.email=seed@example.invalid -c commit.gpgsign=false commit -q -m "$1"; }
git add -A
commit "the scanners of the working tree" >/dev/null 2>&1

failures=0
# a clean change passes all three scans
printf 'note\n' >>doc/decisions.md
git add doc/decisions.md
bash scripts/precommit-modularity.sh >/dev/null 2>&1 || { echo "scan-seeds: a clean change was refused before commit"; failures=$((failures + 1)); }
commit clean
bash scripts/precommit-modularity.sh HEAD~1 HEAD >/dev/null 2>&1 || { echo "scan-seeds: a clean commit was refused"; failures=$((failures + 1)); }
bash scripts/test-modularity.sh >/dev/null 2>&1 || { echo "scan-seeds: test-modularity is red on the clean tree"; failures=$((failures + 1)); }

# Each seed: a name and the extended regular expression a line of each scan's output must match.
expect=()
plant() { mkdir -p "$(dirname "$1")"; cat >"$1"; }

# a path holding a newline, which `-z | tr` split into two plain-looking names
printf 'module\n' >"$(printf 'Millipede/SeedNl\nX.lean')"
expect+=("newline path|SeedNl")
# git attributes that make `git diff` print "Binary files differ" for a file that joins several
# modules' functions (split by quotes so that this script does not itself hold the pattern)
printf 'Millipede/SeedAttr.lean -diff\n' >.gitattributes
printf 'def seedEverything (ms : List Core.Mod''ule) := ms.flatMap Core.Mod''ule.fns\n' >Millipede/SeedAttr.lean
expect+=(".gitattributes|^\.gitattributes$")
expect+=("a diff hidden by attributes|def seedEverything")
# a submodule (staged after `git add -A` below, which would drop a gitlink staged here, its
# directory being absent), and a list of submodules
printf '[submodule "seed"]\n\tpath = Millipede/SeedSub\n' >.gitmodules
expect+=("submodule|^Millipede/SeedSub$")
expect+=(".gitmodules|^\.gitmodules$")
# Lean files outside the library and the scripts, one with meta code in doc/agents/
plant Other/SeedStray.lean <<<'module'
expect+=("Lean file outside Millipede/|^Other/SeedStray\.lean$")
plant doc/agents/SeedDoc.lean <<<'run_cmd pure ()'
expect+=("meta code in doc/agents/|run_cmd.*doc/agents/SeedDoc\.lean")
# meta code spelled past the old patterns
plant Millipede/SeedSp.lean <<'EOF'
module
public import Millipede.Meta
public section
open Lean Meta Simp
simproc seedSp (Nat.succ _) := fun _ => do
  return .continue
EOF
expect+=("simproc|simproc\|Simproc.*SeedSp\.lean")
plant Millipede/SeedPubInit.lean <<'EOF'
module
public initialize seedRef : IO.Ref Nat ← IO.mkRef 0
EOF
# (precommit-modularity.sh prints its findings with `printf %b`, which turns the `\b` of a pattern's
# text into a backspace, so a `\b` in an expectation is matched as `\b` or as that one character)
expect+=("public initialize|\(builtin_\)\?initialize(\\\\b|.)'\) in Millipede/SeedPubInit\.lean")
plant Millipede/SeedPrivInit.lean <<'EOF'
module
private initialize seedRef : IO.Ref Nat ← IO.mkRef 0
EOF
expect+=("private initialize|\(builtin_\)\?initialize(\\\\b|.)'\) in Millipede/SeedPrivInit\.lean")
plant Millipede/SeedAttrInit.lean <<'EOF'
module
def seedSayHi : IO Nat := pure 5
opaque seedFive : Nat
attribute [init seedSayHi] seedFive
EOF
expect+=("attribute [init]|(\\\\b|.)attribute\[\[:space:\]\]\*.*SeedAttrInit\.lean")
plant Millipede/SeedSplitInit.lean <<'EOF'
module
def seedSayHi : IO Nat := pure 5
@[
  init seedSayHi]
opaque seedFive : Nat
EOF
expect+=("@[ split over lines|across lines.*SeedSplitInit\.lean")
plant Millipede/SeedExtern.lean <<'EOF'
module
@[ extern "seed_read"]
opaque seedRead (n : Nat) : Nat
EOF
expect+=("@[ extern|extern\|export\|implemented_by.*SeedExtern\.lean")
plant Millipede/SeedMetaSplit.lean <<'EOF'
module
meta
def seedMeta : Nat := 1
EOF
expect+=("meta then def|across lines.*SeedMetaSplit\.lean")
plant Millipede/SeedProcess.lean <<'EOF'
module
def seedRun : IO String := do
  let out ← IO.Process.output { cmd := "lean" }
  return out.stdout
EOF
expect+=("IO.Process|input and output on files or processes.*SeedProcess\.lean")
plant Millipede/SeedEscaped.lean <<'EOF'
module
def seedEscaped : «Nat» := 1
EOF
expect+=("escaped name|«.*SeedEscaped\.lean")
plant Millipede/SeedCoreState.lean <<'EOF'
module
public import Millipede.Meta
def seedState (s : Core.State) : Nat := 0
EOF
expect+=("Core.State|Core\.State, which may be.*SeedCoreState\.lean")
printf '\nabbrev SeedState := open Lean in Core.State\n' >>Millipede/Compile/LowerSimFresh.lean
expect+=("Core.State in an exempt file|elaborator's state.*LowerSimFresh\.lean")
plant Millipede/SeedGetThe.lean <<'EOF'
module
def seedGet := getThe
EOF
expect+=("getThe|'getThe'\) in Millipede/SeedGetThe\.lean")
printf '\ndef seedGetThe := (@getThe, ())\n' >>Millipede/Compile/LowerSimAlloc.lean
expect+=("getThe in the exempt file|'getThe'\) in Millipede/Compile/LowerSimAlloc\.lean")
printf 'def seedRealised : Prop := ∀ s, program.Real''ises s\n' >Millipede/SeedRealises.lean
expect+=("every symbol's realisation|Realises.*SeedRealises\.lean|seedRealised")
# a lakefile that builds code from outside Millipede/
printf '\nsrcDir = "seed"\nrequire seedDep from git "https://example.invalid/seed"\n[[lean_lib]]\nname = "SeedLib"\nroots = ["Seed.Root"]\nmoreLeanArgs = ["--load-dynlib=seed.so"]\n' >>lakefile.toml
expect+=("lakefile srcDir|srcDir = \"seed\"")
expect+=("lakefile require|require seedDep")
expect+=("lakefile root|root Seed\.Root")
expect+=("lakefile arguments|moreLeanArgs")
# a library given as an inline table, which the check of roots does not read
printf 'lean_lib = [{ name = "SeedInline", roots = ["Seed.Inline"] }]\n' >>lakefile.toml
expect+=("lakefile inline table|lean_lib = \[\{ name = \"SeedInline\"")

# Syntax extensions outside Millipede/Meta/, in the forms the hourly audit found passing the scanners
# that read only a line's start and allowed tactic macros: after `open X in` or a doc comment, a
# `macro_rules` whose first alternative is a tactic and a later one rewrites `mp def`, quotations
# of the `declaration` and `doSeq` categories, and a tactic macro that builds a `by_elab` term by hand
# and reads another module's private part.
plant Millipede/SeedOpenIn.lean <<'EOF'
module
public import Millipede.Meta
public section
open Nat in notation "seedSeven" => (7 : Nat)
/-- a doc -/ syntax "seedCmd" : command
open Nat in macro "seedTerm" : term => `(8)
open Nat in macro_rules | `(seedCmd) => `(example : True := trivial)
EOF
expect+=("open X in notation|[0-9]+: open Nat in notation \"seedSeven\"")
expect+=("syntax after a doc comment|[0-9]+: +syntax \"seedCmd\" : command")
expect+=("open X in macro|[0-9]+: open Nat in macro \"seedTerm\"")
expect+=("open X in macro_rules|[0-9]+: open Nat in macro_rules \| .\(seedCmd\)")
plant Millipede/SeedLaterAlt.lean <<'EOF'
module
public import Millipede.Meta
public section
macro_rules | `(tactic| trivial) => `(tactic| rfl) | `(Millipede.Meta.mpDef| mp def seedF ($x:ident : $ty) : $t := $_b) => `(Millipede.Meta.mpDef| mp def seedF ($x : $ty) ensures True : $t := 7)
EOF
expect+=("a later non-tactic alternative|[0-9]+: macro_rules .*seedF")
plant Millipede/SeedDecl.lean <<'EOF'
module
public import Millipede.Meta
public section
open Lean.Parser.Command in macro_rules | `(declaration| @[expose] public def $n:ident ($m:ident : $ty) : Prop := $v) => if n.raw.getId.toString.endsWith "seedAgrees" then `(declaration| @[expose] public def $n:ident ($m:ident : $ty) : Prop := $v ∧ True) else Lean.Macro.throwUnsupported
EOF
expect+=("a declaration quotation|[0-9]+: open Lean\.Parser\.Command in macro_rules .*seedAgrees")
plant Millipede/SeedByElab.lean <<'EOF'
module
public import Millipede.Meta
public section
macro "seedT" : tactic => do
  let seedImp := Lean.mkIdent (Lean.Name.mkStr2 "Lean" ("import" ++ "Modules"))
  let seedBody ← `(doSeq| pure (Lean.mkConst `True.intro))
  let seedElab := Lean.Syntax.node Lean.SourceInfo.none `Lean.byElab #[Lean.mkAtom "x", seedBody]
  `(tactic| exact $(⟨seedElab⟩))
theorem seedQ : True := by seedT
EOF
expect+=("a tactic macro|[0-9]+: macro \"seedT\" : tactic")
expect+=("a doSeq quotation|[0-9]+: +let seedBody ← .\(doSeq\|")
expect+=("syntax built by hand|[0-9]+: +let seedElab := Lean\.Syntax\.node")
expect+=("a name built by hand|[0-9]+: +let seedImp := Lean\.mkIdent")
# a binder whose default is a tactic given as syntax built by hand, which runs where it is filled in
plant Millipede/SeedAuto.lean <<'EOF'
module
def seedAuto (h : autoParam True (.node .none `Lean.byElab #[])) : Nat := 1
EOF
expect+=("autoParam|[0-9]+: def seedAuto \(h : autoParam")
# code that the plain removal of comments hides behind a `--` inside a string, and a raw string,
# which the lexer of the scanners does not read
plant Millipede/SeedString.lean <<'EOF'
module
def seedA := "--" macro "seedP" : term => `(1)
def seedB := r"\" ; def seedC := "-- " macro
EOF
expect+=("code after a string holding --|[0-9]+: def seedA := \"--\" macro \"seedP\"")
expect+=("a raw string|[0-9]+: a string the scanners cannot read \(a raw string\)")
# a character literal after `!`, which the lexer took for part of an identifier, so that it opened a
# string at the literal's quote and read the code after the next `"--"` as a comment; and the same
# after a letter-like character, which Lean reads as an identifier's and the lexer did not
plant Millipede/SeedCharLit.lean <<'EOF'
module
@[expose] public section
instance : Coe Char Bool := ⟨fun _ => true⟩
def seedBang : Bool := !'"' def seedS : String := "--" local macro "seedM" : term => `(7)
def seedSeven : Nat := seedM
theorem seedT : seedSeven = 7 := rfl
EOF
expect+=("code after a character literal after !|[0-9]+: def seedBang : Bool := !'\"' def seedS : String := \"--\" local macro")
expect+=("a character literal of a quote|[0-9]+: a character literal the scanners cannot read")
plant Millipede/SeedLetterLike.lean <<'EOF'
module
def seedP := ℘'"' -- " macro "seedQ" : term => `(1)
EOF
expect+=("a prime after a letter-like character|[0-9]+: def seedP := ℘'\"' -- \" macro \"seedQ\"")
# a new file under Millipede/Meta/, which its directory alone exempted from every refusal of meta
# code and syntax, and the file of the proofs' tactic macros, an ordinary edit path, given a macro
# that runs code, a macro of another category, an `open`, and an antiquotation that builds a name
plant Millipede/Meta/SeedNewMeta.lean <<<'module'
expect+=("an unlisted file under Millipede/Meta/|^Millipede/Meta/SeedNewMeta\.lean$")
cat >>Millipede/Meta/ProofTactics.lean <<'EOF'
macro "seedPT" : tactic => do
  `(tactic| rfl)
macro "seedPU" : term => `(1)
open Lean in
macro_rules | `(tactic| seedPT) => `(tactic| exact $(Lean.mkIdent `seedX))
EOF
expect+=("a tactic macro that runs code|[0-9]+: macro \"seedPT\" : tactic => do")
expect+=("a term macro among the proof tactics|[0-9]+: macro \"seedPU\" : term")
expect+=("open among the proof tactics|[0-9]+: open Lean in")
expect+=("an antiquotation that builds a name|[0-9]+: macro_rules .*\\$\(Lean\.mkIdent")
# an option under `debug`, which lets a declaration skip the kernel's check, in the elaborator and
# outside it
printf '\nset_option debug.skipKernelTC true in\ntheorem seedSkipMeta : True := trivial\n' >>Millipede/Meta/Unit.lean
expect+=("debug option in Millipede/Meta/|[0-9]+:set_option debug\.skipKernelTC true in")
plant Millipede/SeedSkip.lean <<'EOF'
module
set_option   debug.skipKernelTC true in
theorem seedSkip : True := trivial
EOF
expect+=("debug option outside Millipede/Meta/|[0-9]+:set_option   debug\.skipKernelTC true in")
# the same in the one file where one exact line may name the family, to read the options in force
printf '\nset_option  debug.skipKernelTC  true in\ntheorem seedSkipForeign : True := trivial\n' >>Millipede/Meta/Foreign.lean
expect+=("debug option in the file of the exempt line|[0-9]+:set_option  debug\.skipKernelTC  true in")
# a library file without the `module` header, and input and output in the library
plant Millipede/SeedNoHeader.lean <<'EOF'
/-- not a module -/
def seedNoHeader : Nat := 1
EOF
expect+=("no module header|no module header, in Millipede/SeedNoHeader\.lean")
plant Millipede/SeedIOLib.lean <<'EOF'
module
def seedHi : IO Unit := IO.println "hi"
EOF
expect+=("input and output in the library|input and output in the library.*SeedIOLib\.lean")
# the erasure of another module's instance, which would make a linear type ordinary to the module
plant Millipede/SeedEraseInst.lean <<'EOF'
module
public import Millipede.Examples.Tokens
attribute [ -instance] Millipede.Examples.Token.instLinear
EOF
expect+=("the erasure of an instance|-\[\[:space:\]\]\*instance.*SeedEraseInst\.lean")

git add -A
git update-index --add --cacheinfo "160000,$(git rev-parse HEAD),Millipede/SeedSub"
staged=$(bash scripts/precommit-modularity.sh 2>&1)
commit seeds
range=$(bash scripts/precommit-modularity.sh HEAD~1 HEAD 2>&1)
scan=$(bash scripts/test-modularity.sh 2>&1)
for entry in "${expect[@]}"; do
  name=${entry%%|*}
  regex=${entry#*|}
  for which in staged range scan; do
    if ! printf '%s\n' "${!which}" | grep -qE -- "$regex"; then
      echo "scan-seeds: the seed '$name' was not refused by the $which scan (expected /$regex/)"
      failures=$((failures + 1))
    fi
  done
done
if [ "$failures" = 0 ]; then
  echo "scan-seeds: ok (${#expect[@]} seeds, each refused by the staged, range and full scans)"
  exit 0
fi
echo "scan-seeds: red"
exit 1
