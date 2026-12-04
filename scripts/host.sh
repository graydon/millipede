# shellcheck shell=bash
# How this host runs and builds the images of each target, sourced by the scripts under scripts/
# (and read from the environment by the Python scripts). An image of the host's architecture runs
# directly and an image of the other one runs under qemu-user, so RUN_X64, RUN_A64 and RUN_RV64 are a command
# prefix, empty when native, to be expanded unquoted: `$RUN_A64 "$img"`. Counting executed
# instructions always uses qemu, also for the host's own architecture, because QEMU_X64 or QEMU_A64
# run with `-one-insn-per-tb -d exec,nochain` logs one `Trace` line per executed instruction. The tool
# names are those of the GNU toolchain for each target, else the native one under its plain name or
# a foreign one as `x64-objdump`, say. A variable set before sourcing is kept.
export PATH="$HOME/tools/bin:$PATH"
# Many test images crash on purpose; neither the kernel nor qemu is to write a core file for them.
ulimit -c 0
case "$(uname -m)" in
  x86_64|amd64) HOST_ARCH=x64 ;;
  aarch64|arm64) HOST_ARCH=arm64 ;;
  *) HOST_ARCH="$(uname -m)" ;;
esac
# Lean code run by a script calls the precompiled Millipede library natively; without --load-dynlib every library function is interpreted, which is 10 to 20 times slower.
mp_lean() {
  local so; so="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/.lake/build/lib/libmillipede_Millipede.so"
  if [ -f "$so" ]; then lake env lean --load-dynlib="$so" "$@"; else lake env lean "$@"; fi
}
# mp_build TARGET... builds the lake targets a script needs. scripts/check/run-tests.sh builds every
# stage's targets once before it starts the stages and sets MP_BUILT, so the stages do not each run lake.
mp_build() {
  if [ -z "${MP_BUILT:-}" ]; then lake build "$@"; fi
}
# host_pick NAME... -> the first NAME on PATH, else the first NAME (so that a failure names it)
host_pick() {
  local t
  for t in "$@"; do command -v "$t" >/dev/null 2>&1 && { echo "$t"; return; }; done
  echo "$1"
}
# host_tool ARCH TOOL -> the GNU TOOL for target ARCH (x64 or arm64)
host_tool() {
  local triple
  case "$1" in x64) triple=x86_64-linux-gnu ;; arm64) triple=aarch64-linux-gnu ;; esac
  if [ "$1" = "$HOST_ARCH" ]; then host_pick "$triple-$2" "$2"; else host_pick "$triple-$2" "$1-$2"; fi
}
: "${QEMU_X64:=$(host_pick qemu-x86_64)}"
: "${QEMU_A64:=$(host_pick qemu-aarch64)}"
# RV64 images hold no compressed instructions, so the CPU has the C extension off to refuse any
: "${QEMU_RV64:=$(host_pick qemu-riscv64) -cpu rv64,c=false}"
if [ "$HOST_ARCH" = x64 ]; then : "${RUN_X64=}"; else : "${RUN_X64=$QEMU_X64}"; fi
if [ "$HOST_ARCH" = arm64 ]; then : "${RUN_A64=}"; else : "${RUN_A64=$QEMU_A64}"; fi
if [ "$HOST_ARCH" = riscv64 ]; then : "${RUN_RV64=}"; else : "${RUN_RV64=$QEMU_RV64}"; fi
: "${CC_X64:=$(host_tool x64 gcc)}"
: "${AS_X64:=$(host_tool x64 as)}"
: "${LD_X64:=$(host_tool x64 ld)}"
: "${OBJDUMP_X64:=$(host_tool x64 objdump)}"
: "${OBJCOPY_X64:=$(host_tool x64 objcopy)}"
: "${CC_A64:=$(host_tool arm64 gcc)}"
: "${AS_A64:=$(host_tool arm64 as)}"
: "${LD_A64:=$(host_tool arm64 ld)}"
: "${OBJDUMP_A64:=$(host_tool arm64 objdump)}"
: "${OBJCOPY_A64:=$(host_tool arm64 objcopy)}"
: "${OBJDUMP_RV64:=$(host_pick riscv64-linux-gnu-objdump)}"
# gdb for arm64 images, which debugs a native process or connects to qemu-aarch64's gdb stub
if [ "$HOST_ARCH" = arm64 ]; then : "${GDB_A64:=$(host_pick gdb gdb-multiarch)}"
else : "${GDB_A64:=$(host_pick gdb-multiarch)}"; fi
# A PE32+ image for x64 Windows runs under wine, which needs box64 on a host that is not x64.
WINE64=/usr/lib/wine/wine64
if [ "$HOST_ARCH" = x64 ]; then : "${RUN_WIN64=$WINE64}"; else : "${RUN_WIN64=box64 $WINE64}"; fi
# The Linux targets the gate checks. The gate checks x64 only; MP_ALL_TARGETS=1 adds arm64, as
# scripts/check-all.sh does. MP_IMGS names the same targets as the suffixes of image files.
if [ "${MP_ALL_TARGETS:-0}" = 1 ]; then MP_TARGETS="x64-linux arm64-linux"; MP_IMGS="x64 a64"
else MP_TARGETS="x64-linux"; MP_IMGS="x64"; fi
export MP_TARGETS MP_IMGS
export HOST_ARCH QEMU_X64 QEMU_A64 QEMU_RV64 RUN_X64 RUN_A64 RUN_RV64 OBJDUMP_RV64 RUN_WIN64 WINE64 GDB_A64 \
  CC_X64 AS_X64 LD_X64 OBJDUMP_X64 OBJCOPY_X64 CC_A64 AS_A64 LD_A64 OBJDUMP_A64 OBJCOPY_A64

# `mp_one TARGET` prints `--one`, which makes `mpc` compile a unit as one module linked alone, when
# TARGET is x64-linux, the one target the module path supports, and nothing for another target.
mp_one() { if [ "${1:-x64-linux}" = x64-linux ]; then echo --one; fi; }
