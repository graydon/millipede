# shellcheck shell=bash
# How this host runs and builds the images of each target, sourced by the scripts under scripts/
# (and read from the environment by the Python scripts). An image of the host's architecture runs
# directly and an image of another one runs under qemu-user, so RUN_X64 is a command
# prefix, empty when native, to be expanded unquoted: `$RUN_X64 "$img"`. Counting executed
# instructions always uses qemu, also for the host's own architecture, because QEMU_X64
# run with `-one-insn-per-tb -d exec,nochain` logs one `Trace` line per executed instruction. The tool
# names are those of the GNU toolchain for each target, else the native one under its plain name or
# a foreign one as `x64-objdump`, say. A variable set before sourcing is kept.
export PATH="$HOME/tools/bin:$PATH"
# Many test images crash on purpose; neither the kernel nor qemu is to write a core file for them.
ulimit -c 0
case "$(uname -m)" in
  x86_64|amd64) HOST_ARCH=x64 ;;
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
# host_tool ARCH TOOL -> the GNU TOOL for target ARCH (x64)
host_tool() {
  local triple
  case "$1" in x64) triple=x86_64-linux-gnu ; ;; esac
  if [ "$1" = "$HOST_ARCH" ]; then host_pick "$triple-$2" "$2"; else host_pick "$triple-$2" "$1-$2"; fi
}
: "${QEMU_X64:=$(host_pick qemu-x86_64)}"
if [ "$HOST_ARCH" = x64 ]; then : "${RUN_X64=}"; else : "${RUN_X64=$QEMU_X64}"; fi
: "${CC_X64:=$(host_tool x64 gcc)}"
: "${AS_X64:=$(host_tool x64 as)}"
: "${LD_X64:=$(host_tool x64 ld)}"
: "${OBJDUMP_X64:=$(host_tool x64 objdump)}"
: "${OBJCOPY_X64:=$(host_tool x64 objcopy)}"
MP_TARGETS="x64-linux"; MP_IMGS="x64"
export MP_TARGETS MP_IMGS
export HOST_ARCH QEMU_X64 RUN_X64 CC_X64 AS_X64 LD_X64 OBJDUMP_X64 OBJCOPY_X64
