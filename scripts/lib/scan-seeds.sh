#!/usr/bin/env bash
# Seeded checks of the line scanners, scripts/test-modularity.sh and scripts/precommit-modularity.sh
# (on the staged index, as the pre-commit hook runs it, and on a range of commits, as the
# reference-transaction hook runs it), for the refusals the hourly audits found missing: paths with
# newlines, git attributes that hide a diff, submodules, Lean files outside the library, meta code
# spelled past the patterns (simplification procedures, `public` or `private initialize`,
# `attribute [init …]`, an attribute or `meta` split across lines, `@[ extern`), input and output
# on processes, escaped names, the elaborator's `Core.State` and `getThe`, a statement about every
# symbol's realisation under any binder, and a lakefile that builds code from outside Millipede/.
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
cp "$root/scripts/lib/modularity-patterns.sh" "$root/scripts/lib/lakefile-roots.pl" scripts/lib/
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
