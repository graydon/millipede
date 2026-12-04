#!/usr/bin/env bash
# The script-level tests that scripts/check.sh runs. Each subsystem appends its line to `stages`.
# The stages check x64 Linux and the instruction-set models of the other targets; with
# MP_ALL_TARGETS=1 (scripts/check-all.sh) they also run the stages of the arm64, RV64, Windows and
# macOS backends in `other`, which are frozen with the library MillipedeOther.
# The stages are independent. What they build is built first by one lake process, which also
# writes the unit files of scripts/check/units.sh and the images of scripts/check/gen-images.sh, and MP_BUILT
# tells the stages that this is done, so no stage runs lake. Then the stages run concurrently, each
# into its own log. The logs are printed in order with each stage's wall time, and the script fails
# if any stage failed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
stages=(
  "scripts/targets/elf-check.sh"
  "scripts/targets/x64-encode-check.sh"
  "scripts/targets/a64-encode-check.sh"
  "scripts/targets/a64-encode-check.sh --selftest"
  "scripts/targets/rv64-encode-check.sh"
  "scripts/targets/rv64-encode-check.sh --selftest"
  "scripts/targets/rv64-cosim.sh"
  "scripts/targets/rv64-cosim.sh --selftest"
  "scripts/targets/rv32-encode-check.sh"
  "scripts/targets/rv32-encode-check.sh --selftest"
  "scripts/targets/rv32-cosim.sh"
  "scripts/targets/rv32-cosim.sh --selftest"
  "scripts/targets/thumb-encode-check.sh"
  "scripts/targets/thumb-encode-check.sh --selftest"
  "scripts/targets/thumb-cosim.sh"
  "scripts/targets/thumb-cosim.sh --selftest"
  "scripts/targets/x86-encode-check.sh"
  "scripts/targets/x86-encode-check.sh --selftest"
  "scripts/targets/x86-cosim.sh"
  "scripts/targets/x86-cosim.sh --selftest"
  "scripts/targets/m68k-encode-check.sh"
  "scripts/targets/m68k-encode-check.sh --selftest"
  "scripts/targets/m68k-cosim.sh"
  "scripts/targets/m68k-cosim.sh --selftest"
  "scripts/check/mpc-check.sh"
  "scripts/check/mpc-check.sh --selftest"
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
  "scripts/check/cext-check.sh"   # calls of C functions: the object of Compile.objectC linked with C code by GNU ld and ld.lld
  "scripts/check/refexport-check.sh"   # reference exports of a module compiled alone by Mod.build, called by C and by the root
  "scripts/check/modbuild-check.sh"   # programs of modules compiled alone by Mod.build (Tests.Sep.C, three server modules with C), linked and run
  "scripts/check/modbuild-check.sh --selftest"
  "scripts/check/modsrci-check.sh"   # Tests.Sep.C's modules compiled by Mod.buildI from their imports' interfaces, linked and run
  "scripts/check/modsrci-check.sh --selftest"
  "scripts/check/genmod-check.sh"   # instances of generic functions emitted in the defining module, called from other modules and from C
  "scripts/check/genmod-check.sh --selftest"
  "scripts/check/debug-check.sh"   # DWARF of a module object: llvm-dwarfdump --verify, gdb breaks at a source line and prints a struct field
  "scripts/check/debug-check.sh"   # DWARF of a module object: llvm-dwarfdump --verify, gdb breaks at a source line, prints a struct field and steps through statements
  "scripts/check/debug-check.sh --selftest"
  "scripts/check/fp-check.sh"   # the x64 frame-pointer chain across three modules and C: an in-process walk and gdb's backtrace
  "scripts/check/fp-check.sh --selftest"
  "scripts/check/contract-check.sh"   # C calls compiled code with read-only and writable lent memory placed as the draft lent-memory contract allows
  "scripts/check/contract-check.sh --selftest"
  "scripts/check/build-check.sh"   # build units of three modules written by #mp_emit_mods, compiled and linked by mpc --build
  "scripts/check/build-check.sh --selftest"
  "scripts/check/unit-check.sh"   # unit files compiled by mpc against compile in process, both targets
  "scripts/check/unit-check.sh --selftest"
  "scripts/check/scale-check.sh"   # 12,000 functions compiled by mpc within a bound on CPU time, both targets
  "scripts/check/scale-check.sh --selftest"
  "scripts/check/modules-check.sh"   # a program of three modules compiled one at a time, rebuilt after edits, both targets
  "scripts/check/modules-check.sh --selftest"
  "scripts/check/a64-modules.sh"   # arm64 Linux module by module under qemu-aarch64 against x64: four programs as one module, Tests/Sep as three
  "scripts/check/a64-modules.sh --selftest"
  "scripts/check/httpd-check.sh"   # the HTTP server of Examples/Httpd against a reference, both targets
  "scripts/check/httpd-check.sh --selftest"
)
other=(
  "scripts/targets/a64-cosim.sh"
  "scripts/targets/a64-cosim.sh --selftest"
  "scripts/check/tier2-smoke.sh"   # arm64 and RV64 Linux images against the x64 image of the same program; PE and Mach-O files written
  "scripts/check/tier2-smoke.sh --selftest"
  "scripts/targets/a64-elf-check.sh"
  "scripts/check/differential-a64.sh"
  "scripts/check/differential-a64.sh --selftest"
  "env MP_TARGET=arm64-linux scripts/check/mpc-check.sh"
  "env MP_TARGET=arm64-linux scripts/check/mpc-check.sh --selftest"
  "env MP_TARGET=rv64-linux scripts/check/mpc-check.sh"
  "env MP_TARGET=rv64-linux scripts/check/mpc-check.sh --selftest"
  "scripts/check/differential-rv64.sh"
  "scripts/check/differential-rv64.sh --selftest"
  "scripts/targets/loader-a64.sh"
  "scripts/targets/loader-a64.sh --selftest"
  "scripts/targets/pe-check.sh --selftest"
  "scripts/targets/macho-check.sh --selftest"
  "scripts/targets/win-check.sh"
  "scripts/targets/win-check.sh --selftest"
  "scripts/targets/macos-check.sh"
  "scripts/targets/macos-check.sh --selftest"
)
extra=()
if [ "${MP_ALL_TARGETS:-0}" = 1 ]; then
  stages+=("${other[@]}")
  extra=(MillipedeOther a64cosim)
fi
lake build Millipede differential cosim mpc Examples.Httpd.Image Tests.Elf Tests.X64 Tests.A64 \
  Tests.RV64 Tests.RV64CoSim Tests.RV32 Tests.RV32CoSim Tests.Thumb Tests.ThumbCoSim Tests.X86 \
  Tests.X86CoSim Tests.M68k Tests.M68kCoSim Tests.Layout Tests.FormatKVSrv Tests.KVRefine \
  Tests.FormatGenProg Tests.FormatPtSrv Tests.ElfRelEmit Tests.UnitFile Tests.Scale Tests.Sep.C Tests.FramePtr \
  "${extra[@]}" >/dev/null
scripts/check/units.sh >/dev/null
scripts/check/gen-images.sh format httpd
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
