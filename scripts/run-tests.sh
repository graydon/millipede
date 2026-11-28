#!/usr/bin/env bash
# The script-level tests that scripts/check.sh runs. Each subsystem appends its line to `stages`.
# The stages are independent. What they build is built first by one lake process, which also
# writes the unit files of scripts/units.sh and the images of scripts/gen-images.sh, and MP_BUILT
# tells the stages that this is done, so no stage runs lake. Then the stages run concurrently, each
# into its own log. The logs are printed in order with each stage's wall time, and the script fails
# if any stage failed.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/host.sh
stages=(
  "scripts/elf-check.sh"
  "scripts/x64-encode-check.sh"
  "scripts/a64-encode-check.sh"
  "scripts/a64-encode-check.sh --selftest"
  "scripts/a64-cosim.sh"
  "scripts/a64-cosim.sh --selftest"
  "scripts/rv64-encode-check.sh"
  "scripts/rv64-encode-check.sh --selftest"
  "scripts/rv64-cosim.sh"
  "scripts/rv64-cosim.sh --selftest"
  "scripts/rv32-encode-check.sh"
  "scripts/rv32-encode-check.sh --selftest"
  "scripts/rv32-cosim.sh"
  "scripts/rv32-cosim.sh --selftest"
  "scripts/thumb-encode-check.sh"
  "scripts/thumb-encode-check.sh --selftest"
  "scripts/thumb-cosim.sh"
  "scripts/thumb-cosim.sh --selftest"
  "scripts/x86-encode-check.sh"
  "scripts/x86-encode-check.sh --selftest"
  "scripts/x86-cosim.sh"
  "scripts/x86-cosim.sh --selftest"
  "scripts/m68k-encode-check.sh"
  "scripts/m68k-encode-check.sh --selftest"
  "scripts/m68k-cosim.sh"
  "scripts/m68k-cosim.sh --selftest"
  "scripts/mpc-check.sh"
  "scripts/mpc-check.sh --selftest"
  "scripts/differential.sh"
  "scripts/differential.sh --selftest"
  "scripts/cosim.sh"
  "scripts/cosim.sh --selftest"
  "scripts/layout-check.sh"
  "scripts/layout-check.sh --selftest"
  "scripts/a64-elf-check.sh"
  "scripts/differential-a64.sh"
  "scripts/differential-a64.sh --selftest"
  "env MP_REGALLOC=0 scripts/differential.sh"            # register allocation off: same results
  "env MP_REGALLOC=0 scripts/differential.sh --selftest"
  "env MP_REGALLOC=0 scripts/differential-a64.sh"
  "env MP_REGALLOC=0 scripts/differential-a64.sh --selftest"
  "env MP_REGALLOC=slots scripts/differential.sh"         # x64 slot locations only (no registers)
  "env MP_MEMBASE=0 scripts/differential.sh"              # x64 with every data access computing its full address
  "env MP_REGALLOC=slots scripts/differential-a64.sh"     # arm64 slot locations only (no registers)
  "env MP_TARGET=arm64-linux scripts/mpc-check.sh"
  "env MP_TARGET=arm64-linux scripts/mpc-check.sh --selftest"
  "env MP_TARGET=rv64-linux scripts/mpc-check.sh"         # RV64 images under qemu-riscv64
  "env MP_TARGET=rv64-linux scripts/mpc-check.sh --selftest"
  "scripts/differential-rv64.sh"            # RV64 under qemu-riscv64
  "scripts/differential-rv64.sh --selftest"
  "env MP_REGALLOC=0 scripts/differential-rv64.sh"
  "env MP_REGALLOC=0 scripts/differential-rv64.sh --selftest"
  "env MP_REGALLOC=slots scripts/differential-rv64.sh"
  "scripts/loader-a64.sh"
  "scripts/loader-a64.sh --selftest"
  "scripts/opt-compare.sh --sample"   # Core passes on versus off, x64 (doc/phases/phase-4b-core.md)
  "env MP_TARGET=arm64-linux scripts/opt-compare.sh --sample"
  "scripts/bound-check.sh"   # proved instruction and stack bounds against runs under qemu, both targets
  "scripts/bound-check.sh --selftest"
  "scripts/leanq selftest"   # a seeded error must be reported by `leanq diag`
  "scripts/doc-check.sh"   # documentation findings; warn-only, always exits 0
  "scripts/bench-elab.sh"   # every bench/mp source elaborates
  "scripts/format-check.sh"   # the key-value server over format descriptions, both targets
  "scripts/format-check.sh --selftest"
  "scripts/pe-check.sh --selftest"   # PE32+ writer and loader model: llvm tools, lld-link, wine
  "scripts/macho-check.sh --selftest"   # Mach-O writer and loader model against LLVM tools (doc/phases/p5-macho.md)
  "scripts/win-check.sh"   # x64 Windows images: llvm tools, runs under wine against the Linux images, the model
  "scripts/win-check.sh --selftest"
  "scripts/macos-check.sh"   # arm64 macOS images: llvm tools, scripts/macho.py, the model
  "scripts/macos-check.sh --selftest"
  "scripts/elfrel-check.sh --selftest"   # ELF relocatable objects: tools, system linkers, C (doc/phases/p5-elfrel.md)
  "scripts/unit-check.sh"   # unit files compiled by mpc against compile in process, both targets
  "scripts/unit-check.sh --selftest"
  "scripts/scale-check.sh"   # 12,000 functions compiled by mpc within a bound on CPU time, both targets
  "scripts/scale-check.sh --selftest"
  "scripts/modules-check.sh"   # a program of three modules compiled one at a time, rebuilt after edits, both targets
  "scripts/modules-check.sh --selftest"
  "scripts/httpd-check.sh"   # the HTTP server of Examples/Httpd against a reference, both targets
  "scripts/httpd-check.sh --selftest"
)
lake build Millipede differential cosim a64cosim mpc Examples.Httpd.Image Tests.Elf Tests.X64 Tests.A64 \
  Tests.RV64 Tests.RV64CoSim Tests.RV32 Tests.RV32CoSim Tests.Thumb Tests.ThumbCoSim Tests.X86 \
  Tests.X86CoSim Tests.M68k Tests.M68kCoSim Tests.Layout Tests.A64Obj Tests.Pe Tests.MachO \
  Tests.Platforms Tests.FormatKVSrv Tests.KVRefine Tests.FormatGenProg Tests.FormatPtSrv \
  Tests.ElfRelEmit Tests.UnitFile Tests.Scale Tests.Sep.C >/dev/null
scripts/units.sh >/dev/null
scripts/gen-images.sh format httpd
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
