#!/usr/bin/env bash
# The regression net of the elaborator: print, for every module of the Millipede library of arenas,
# the examples and the tests that holds an `mp def` or `mp prove`, the statement of each constant
# `mp` generates for each of its functions and the value of each such definition, with
# `scripts/lib/Statements.lean --generated`, and compare the output with the stored copy
# scripts/meta/generated.txt. A refactor of the elaborator leaves the output as it was; a change
# that is meant to change it stores the new output with `--update`, and the commit says why.
#
# Seeded check: `--seed` changes the stored copy of one hash in a scratch file and fails unless
# the comparison then reports it.
set -u
cd "$(dirname "$0")/.."
stored=scripts/meta/generated.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
modules=$(git grep -l -E '^ *(public |private )?mp (def|prove) ' -- 'Millipede/Lib/*.lean' 'Millipede/Examples/*/*.lean' \
  'Millipede/Tests/*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
lake build $modules >"$work/build.log" 2>&1 || { grep -E 'error' "$work/build.log" | head; exit 1; }
# Run `lake env` once around xargs. Each worker loads `Millipede` once and processes a batch of
# modules through `Statements.Generated` (compiled once in $work without `Millipede.Lib` or
# `Millipede.Examples`, reducing RSS from ~4.8 GB to ~1.7 GB per worker), falling back cleanly to
# full imports or per-module invocation if needed.
avail_gb=$(awk '/MemAvailable:/ { printf "%d", $2 / 1048576 }' /proc/meminfo 2>/dev/null || echo 48)
max_jobs=${MILLIPEDE_GENERATED_JOBS:-16}
compiled_ok=0
per_worker_gb=3
sed -e 's/^def main /def statementsMain /' \
  -e '/^import Millipede\.Lib$/d' \
  -e '/^import Millipede\.Examples$/d' \
  scripts/lib/Statements.lean >"$work/Statements.lean"
if ! lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/Statements.olean" "$1/Statements.lean"' \
    _ "$work" >"$work/compile.log" 2>&1; then
  per_worker_gb=6
  sed 's/^def main /def statementsMain /' scripts/lib/Statements.lean >"$work/Statements.lean"
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/Statements.olean" "$1/Statements.lean"' \
    _ "$work" >>"$work/compile.log" 2>&1 && compiled_ok=1 || compiled_ok=0
else
  compiled_ok=1
fi
jobs=$((avail_gb / per_worker_gb))
[ "$jobs" -lt 4 ] && jobs=4
[ "$jobs" -gt "$max_jobs" ] && jobs=$max_jobs

ran_batch=0
if [ "$compiled_ok" = 1 ]; then
  cat >"$work/Batch.lean" <<'EOF'
import Statements
def runBatch (outDir : System.FilePath) (mods : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Millipede }] {}
  for m in mods do
    let mod := m.toName
    let outFile := outDir / s!"{m}.txt"
    try
      let file ← Lean.findOLean mod
      let parts ← Lean.readModuleDataParts #[file, Lean.OLeanLevel.server.adjustFileName file,
        Lean.OLeanLevel.private.adjustFileName file]
      let some (data, _) := parts[2]? | do
        IO.FS.writeFile outFile s!"## {m} failed\n"
        continue
      let names := data.constants.map (·.name)
      let fns := names.filterMap fun c => match c with
        | .str f "sig" => if names.contains (f.str "Pre") then some f else none
        | _ => none
      let mut lines : Array String := #[]
      for f in fns.qsort (·.toString < ·.toString) do
        lines := lines.push s!"## {mod} {f}"
        for info in (data.constants.filter (Generated.isPart f ·.name)).qsort (·.name.toString < ·.name.toString) do
          lines := lines.push (← Generated.line env info)
      IO.FS.writeFile outFile (String.intercalate "\n" lines.toList ++ (if lines.isEmpty then "" else "\n"))
    catch _ =>
      IO.FS.writeFile outFile s!"## {m} failed\n"
  return 0

def main (args : List String) : IO UInt32 :=
  match args with
  | outDir :: mods => runBatch outDir mods
  | _ => return 2
EOF
  mod_count=$(printf '%s\n' $modules | wc -l)
  batch_size=$(( (mod_count + jobs - 1) / jobs ))
  [ "$batch_size" -lt 1 ] && batch_size=1
  if printf '%s\n' $modules | lake env bash -c \
      'export LEAN_PATH="$1:$LEAN_PATH"; xargs -P "$2" -n "$3" lean --root="$1" --run "$1/Batch.lean" "$1"' \
      _ "$work" "$jobs" "$batch_size" >"$work/batch.log" 2>&1; then
    ran_batch=1
  fi
fi

if [ "$ran_batch" = 0 ]; then
  printf '%s\n' $modules | lake env xargs -P "$jobs" -I{} sh -c \
    'lean --run scripts/lib/Statements.lean --generated {} >"$0/{}.txt" 2>&1 || echo "## {} failed" >>"$0/{}.txt"' \
    "$work"
fi
for module in $modules; do
  if [ -e "$work/$module.txt" ]; then
    cat "$work/$module.txt"
  else
    echo "## $module failed"
  fi
done >"$work/generated.txt"
if [ "${1:-}" = "--update" ]; then
  mkdir -p "$(dirname "$stored")"
  cp "$work/generated.txt" "$stored"
  echo "generated: stored $(grep -c '^## ' "$stored") functions"
  exit 0
fi
compare() {
  if diff -u "$1" "$work/generated.txt" >"$work/diff.txt"; then return 0; fi
  head -60 "$work/diff.txt"
  return 1
}
if [ "${1:-}" = "--seed" ]; then
  sed '0,/#[0-9]\+/s//#0/' "$stored" >"$work/seeded.txt"
  if compare "$work/seeded.txt" >/dev/null; then echo "generated: the seeded change was not reported"; exit 1; fi
  echo "generated: the seeded change was reported"
  exit 0
fi
if compare "$stored"; then
  echo "generated: $(grep -c '^## ' "$stored") functions as stored"
  exit 0
fi
echo "generated: red (a generated statement changed; store it with --update if that is intended)"
exit 1
