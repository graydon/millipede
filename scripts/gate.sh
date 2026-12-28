#!/usr/bin/env bash
# The gate, which stays green on the main branch. It builds the library, its executables, the Lean
# tests and those of Millipede.Tests.Programs, runs every scripts/test-*.sh, runs the audit, and
# records the line counts of scripts/loc.sh in build/loc.txt. It prints each check's result and
# ends with `gate: green` or `gate: red`.
set -u
cd "$(dirname "$0")/.."
if [ -x scripts/agent/cg-run ] && [ -w /run/agent-cgroup/agents ] \
   && ! grep -qE '^0::/agents\.slice/([^/]+/)?agents/' /proc/self/cgroup 2>/dev/null; then
  exec scripts/agent/cg-run --name gate --mem "${MILLIPEDE_GATE_MEM:-72G}" -- bash "$0" "$@"
fi
mkdir -p build
failed=()
log=build/gate.log
: >"$log"

gate_work=$(mktemp -d)
cleanup() { rm -rf "$gate_work"; }
trap cleanup EXIT

run() {
  local name="$1"; shift
  local start
  start=$(date +%s)
  if "$@" >>"$log" 2>&1; then
    printf 'pass  %-28s %4ds\n' "$name" $(($(date +%s) - start))
  else
    printf 'FAIL  %-28s %4ds\n' "$name" $(($(date +%s) - start))
    failed+=("$name")
  fi
}

run_logged() {
  local name="$1"; shift
  local start rc=0
  start=$(date +%s)
  if "$@" >"$gate_work/$name.log" 2>&1; then
    rc=0
  else
    rc=$?
  fi
  printf '%s %s\n' "$rc" $(($(date +%s) - start)) >"$gate_work/$name.meta"
}

report_logged() {
  local name="$1" rc=1 elapsed=0
  if [ -f "$gate_work/$name.meta" ]; then
    read -r rc elapsed <"$gate_work/$name.meta"
  fi
  if [ -f "$gate_work/$name.log" ]; then
    cat "$gate_work/$name.log" >>"$log"
  fi
  if [ "$rc" = 0 ]; then
    printf 'pass  %-28s %4ds\n' "$name" "$elapsed"
  else
    printf 'FAIL  %-28s %4ds\n' "$name" "$elapsed"
    failed+=("$name")
  fi
}

# Build the library, executables, Lean tests, and program tests in one Lake invocation so
# independent targets (`Millipede.Tests`, `Millipede.Tests.Programs`) overlap with the
# example library's critical path instead of waiting sequentially behind it.
run "build" lake build Millipede Millipede.Lib Millipede.Examples \
  MillipedeMulti millipede-e2e millipede-link \
  Millipede.Tests Millipede.Tests.AbiCases \
  Millipede.Tests.A64Samples Millipede.Tests.RV64Samples Millipede.Tests.ObjectSamples \
  Millipede.Tests.MachOSamples Millipede.Tests.PeSamples Millipede.Tests.SelectSamples \
  Millipede.Tests.X64Samples Millipede.Tests.Axioms \
  Millipede.Tests.Programs

# Run test-elab-time alone so parallel gate work does not perturb its timing bound.
if [ -e scripts/test-elab-time.sh ]; then
  run "test-elab-time" bash scripts/test-elab-time.sh
fi

# Run independent read-only test scripts and the audit in parallel; test-multimodule temporarily
# edits module sources and rebuilds, so it runs isolated afterwards.
fast_tests=()
slow_fast_tests=()
parallel_names=()
has_examples=0
gen_pid=""
for test in scripts/test-*.sh; do
  [ -e "$test" ] || continue
  name=$(basename "$test" .sh)
  case "$name" in
    test-elab-time|test-multimodule) continue ;;
    test-examples)
      has_examples=1
      parallel_names+=("$name")
      ;;
    test-meta-audit)
      parallel_names+=("$name")
      run_logged "$name" bash "$test" &
      ;;
    test-generated)
      parallel_names+=("$name")
      run_logged "$name" env MILLIPEDE_GENERATED_JOBS="${MILLIPEDE_GENERATED_JOBS:-16}" bash "$test" &
      gen_pid=$!
      ;;
    test-abi|test-pe|test-a64-exec|test-x64-exec|test-scan-seeds)
      parallel_names+=("$name")
      slow_fast_tests+=("$test")
      ;;
    *)
      parallel_names+=("$name")
      fast_tests+=("$test")
      ;;
  esac
done

run_logged "audit" bash scripts/audit.sh &

(
  cpus=$(nproc 2>/dev/null || echo 12)
  fast_jobs=$((cpus / 6))
  [ "$fast_jobs" -lt 6 ] && fast_jobs=6
  [ "$fast_jobs" -gt 12 ] && fast_jobs=12
  fast_jobs=${MILLIPEDE_FAST_JOBS:-$fast_jobs}
  for test in "${slow_fast_tests[@]}" "${fast_tests[@]}"; do
    while [ "$(jobs -pr | wc -l)" -ge "$fast_jobs" ]; do
      wait -n 2>/dev/null || true
    done
    run_logged "$(basename "$test" .sh)" bash "$test" &
  done
  wait
) &

if [ "$has_examples" = 1 ]; then
  # Wait for test-generated (~19s) before starting test-examples (~67s) so gunzip's 20s timeout
  # on `large` is not starved by peak Lean startup contention while overlapping with test-meta-audit.
  [ -n "$gen_pid" ] && wait "$gen_pid" || true
  run_logged "test-examples" bash scripts/test-examples.sh &
fi
wait

for name in "${parallel_names[@]}"; do
  report_logged "$name"
done

if [ -e scripts/test-multimodule.sh ]; then
  run "test-multimodule" bash scripts/test-multimodule.sh
fi
report_logged "audit"
scripts/loc.sh | tee build/loc.txt

if [ ${#failed[@]} -eq 0 ]; then
  echo "gate: green"
else
  echo "gate: red (${failed[*]}); the output is in $log"
  exit 1
fi
