#!/usr/bin/env bash
# The script-level tests that scripts/check.sh runs. Each subsystem appends its line to `stages`.
# The stages check x64 Linux.
# The stages are independent. What they build is built first by one lake process, which also
# writes the registry images of scripts/check/units.sh and the images of scripts/check/gen-images.sh, and MP_BUILT
# tells the stages that this is done, so no stage runs lake. Then the stages run concurrently, each
# into its own log. The logs are printed in order with each stage's wall time, and the script fails
# if any stage failed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
stages=(
  "scripts/targets/elf-check.sh"
  "scripts/targets/x64-encode-check.sh"
  "scripts/check/registry-check.sh"
  "scripts/check/registry-check.sh --selftest"
  "scripts/check/differential.sh"
  "scripts/check/differential.sh --selftest"
  "scripts/targets/cosim.sh"
  "scripts/targets/cosim.sh --selftest"
  "scripts/check/layout-check.sh"
  "scripts/check/layout-check.sh --selftest"
  "scripts/check/opt-compare.sh --sample"   # Core passes on versus off, x64
  "scripts/check/bound-check.sh"   # proved instruction and stack bounds against runs under qemu, both targets
  "scripts/check/bound-check.sh --selftest"
  "scripts/agent/leanq selftest"   # a seeded error must be reported by `leanq diag`
  "scripts/check/doc-check.sh"   # documentation findings; warn-only, always exits 0
  "scripts/measure/bench-elab.sh"   # every bench/mp source elaborates
  "scripts/check/format-check.sh"   # the key-value server over format descriptions, both targets
  "scripts/check/format-check.sh --selftest"
  "scripts/targets/elfrel-check.sh --selftest"   # ELF relocatable objects: tools, system linkers, C (doc/phases/p5-elfrel.md)
  "scripts/check/modsrci-check.sh"   # Tests.Sep.C's modules emitted by #mp_emit_mod, compiled by Mod.build, linked and run
  "scripts/check/modsrci-check.sh --selftest"
  "scripts/check/modsrcl-check.sh"   # modules compiled by Mod.build, every call by signature, linked and run
  "scripts/check/modsrcl-check.sh --selftest"
  "scripts/check/cinterop-check.sh"   # module objects linked with C by the system tools, in both directions
  "scripts/check/cinterop-check.sh --selftest"
  "scripts/check/httpd-check.sh"   # the HTTP server, its modules compiled by Mod.build and linked, against a reference
  "scripts/check/httpd-check.sh --selftest"
  "scripts/check/build-check.sh"   # build units of three modules written by ModUnit.writeAll, compiled and linked by mpc --build
  "scripts/check/build-check.sh --selftest"
  "scripts/check/scale-check.sh"   # 12,000 functions compiled by mpc --build within a bound on CPU time
  "scripts/check/scale-check.sh --selftest"
)
lake build Millipede differential cosim mpc Tests.Elf Tests.X64 \
  Tests.Layout Tests.FormatKVSrv Tests.KVRefine \
  Tests.FormatGenProg Tests.FormatPtSrv Tests.ElfRelEmit Tests.Scale Tests.Sep.C \
  >/dev/null
scripts/check/units.sh >/dev/null
scripts/check/gen-images.sh format
export MP_BUILT=1
logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT
pids=()
for k in "${!stages[@]}"; do
  ( s=$(date +%s)
    rc=0; ${stages[$k]} > "$logs/$k.log" 2>&1 || rc=$?
    echo "$rc $(( $(date +%s) - s ))" > "$logs/$k.rc" ) &
  pids+=($!)
done
wait "${pids[@]}"
fail=0
for k in "${!stages[@]}"; do
  read -r rc secs < "$logs/$k.rc"
  echo "== ${stages[$k]} (${secs}s, exit $rc)"
  cat "$logs/$k.log"
  [ "$rc" = 0 ] || fail=1
done
if [ "$fail" != 0 ]; then echo "run-tests: a stage failed"; exit 1; fi
