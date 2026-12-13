#!/usr/bin/env bash
# The gate, which stays green on the main branch. It builds the library, its executables, the Lean
# tests and those of Millipede.Tests.Programs, runs every scripts/test-*.sh, runs the audit, and
# records the line counts of scripts/loc.sh in build/loc.txt. It prints each check's result and
# ends with `gate: green` or `gate: red`.
set -u
cd "$(dirname "$0")/.."
mkdir -p build
failed=()
log=build/gate.log
: >"$log"

run() {
  local name="$1"; shift
  local start=$SECONDS
  if "$@" >>"$log" 2>&1; then
    printf 'pass  %-28s %4ds\n' "$name" $((SECONDS - start))
  else
    printf 'FAIL  %-28s %4ds\n' "$name" $((SECONDS - start))
    failed+=("$name")
  fi
}

run "build library" lake build Millipede Millipede.Lib Millipede.Examples
run "build tests" lake build Millipede.Tests
run "build program tests" lake build Millipede.Tests.Programs
for test in scripts/test-*.sh; do
  [ -e "$test" ] || continue
  run "$(basename "$test" .sh)" bash "$test"
done
run "audit" bash scripts/audit.sh
scripts/loc.sh | tee build/loc.txt

if [ ${#failed[@]} -eq 0 ]; then
  echo "gate: green"
else
  echo "gate: red (${failed[*]}); the output is in $log"
  exit 1
fi
