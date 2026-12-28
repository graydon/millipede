#!/usr/bin/env bash
# Seeded checks of the line scanners, scripts/test-modularity.sh and scripts/precommit-modularity.sh
# (on the staged index, as the pre-commit hook runs it, and on a range of commits, as the
# reference-transaction hook runs it): one seed for each kind of refusal. It clones the repository
# into a temporary directory, puts the scanners of the working tree in it, checks that a clean
# commit passes all three scans, plants every seed in one commit, and checks that each seed is
# named in the output of each scan. It exits 0 when every seed was refused and 1, naming the seeds,
# when one was not. scripts/test-scan-seeds.sh runs it in the gate.
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone -q "$root" "$work/repo"
cd "$work/repo"
cp "$root/scripts/test-modularity.sh" "$root/scripts/precommit-modularity.sh" scripts/
cp "$root/scripts/lib/modularity-patterns.sh" "$root/scripts/lib/lean-code.pl" scripts/lib/
commit() { git -c user.name=seed -c user.email=seed@example.invalid -c commit.gpgsign=false commit -q -m "$1"; }
git add -A
commit "the scanners of the working tree" >/dev/null 2>&1

failures=0
printf 'note\n' >>doc/decisions.md
git add doc/decisions.md
bash scripts/precommit-modularity.sh >/dev/null 2>&1 || { echo "scan-seeds: a clean change was refused before commit"; failures=$((failures + 1)); }
commit clean
bash scripts/precommit-modularity.sh HEAD~1 HEAD >/dev/null 2>&1 || { echo "scan-seeds: a clean commit was refused"; failures=$((failures + 1)); }
bash scripts/test-modularity.sh >/dev/null 2>&1 || { echo "scan-seeds: test-modularity is red on the clean tree"; failures=$((failures + 1)); }

# Each seed: a name and the extended regular expression a line of each scan's output must match.
# The whole-program patterns are split by quotes so that this script does not itself hold them.
expect=()
plant() { mkdir -p "$(dirname "$1")"; cat >"$1"; }
printf 'module\ndef seedJoin (ms : List Core.Mod''ule) := ms.flatMap Core.Mod''ule.fns\n' >Millipede/SeedJoin.lean
expect+=("several modules' functions joined|def seedJoin")
printf 'def compileAll := Driver.compile''Module\n' >scripts/seed-driver.sh
expect+=("the removed driver in a script|Driver\.compile")
printf 'module\nim''port all Millipede.Core.Syntax\n' >Millipede/SeedImportAll.lean
expect+=("import all|SeedImportAll\.lean.*import all")
plant Millipede/SeedMacro.lean <<'EOF'
module
open Nat in macro "seedSeven" : term => `(7)
EOF
expect+=("a macro|SeedMacro\.lean:2:")
plant Millipede/SeedMeta.lean <<'EOF'
module
run_cmd pure ()
@[extern "seed_read"] opaque seedRead (n : Nat) : Nat
EOF
expect+=("run_cmd|SeedMeta\.lean:2:")
expect+=("extern|SeedMeta\.lean:3:")
plant Millipede/SeedNoHeader.lean <<'EOF'
/-- not a module -/
def seedNoHeader : Nat := 1
EOF
expect+=("no module header|SeedNoHeader\.lean:0: the first line of code is not")
printf '\nrequire seedDep from git "https://example.invalid/seed"\n' >>lakefile.toml
expect+=("a lakefile dependency|require seedDep")
# the erasure of another module's instance, which would make a linear type ordinary to the module
plant Millipede/SeedEraseInst.lean <<'EOF'
module
public import Millipede.Examples.Features.MultiIdxA
attribute [-instance] Millipede.Examples.MultiIdx.Tok.instLinear
EOF
expect+=("the erasure of an instance|SeedEraseInst\.lean:3: the erasure of an instance")
# a public section around Millipede functions, which would export them all
plant Millipede/SeedSection.lean <<'EOF'
module
@[expose] public section
mp def seedSection (x : UInt64) : UInt64 := x
end
EOF
expect+=("a public section|SeedSection\.lean:2: a public section in a module of Millipede functions")

git add -A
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
