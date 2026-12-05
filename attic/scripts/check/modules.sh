#!/usr/bin/env bash
# Compiles a program module by module and links it.
#
#   scripts/check/modules.sh [--target T] UNITDIR BUILDDIR OUT
#
# UNITDIR holds a directory for each target, named by the target, because the Core passes run at
# each target's cost model. The directory of target T holds the module units that
# `#mp_emit_modules` wrote for T and their list `modules.txt`, one unit per line in the order of
# compilation, followed by the units it calls into. A unit named
# M/N is an instance N of a generic function of module M, kept in M's directory. For each
# module the script hashes the module's unit, the signatures it imports (`mpc --imports`, which
# reads them from the signature files of the modules it calls into), the target, the options in
# MPC_FLAGS and the `mpc` executable. It compiles the module with
# `mpc --module` into BUILDDIR/T/NAME.mpo, which also writes NAME.sig, only when the hash differs
# from the one it recorded for the object; otherwise it keeps the object. It then links every
# object into the ELF file OUT with `mpc --link`. It prints one line per module, `compiled` or
# `unchanged`. The target is x64-linux by default, or the value of MP_TARGET.
set -euo pipefail
cd "$(dirname "$0")/../.."
target="${MP_TARGET:-x64-linux}"
if [ "${1:-}" = "--target" ]; then target="$2"; shift 2; fi
if [ "$#" -ne 3 ]; then
  echo "usage: scripts/check/modules.sh [--target T] UNITDIR BUILDDIR OUT" >&2; exit 2
fi
units="$1/$target"; build="$2/$target"; out="$3"
mpc="${MPC:-.lake/build/bin/mpc}"
flags="${MPC_FLAGS:-}"
[ -x "$mpc" ] || { echo "modules: no $mpc (lake build mpc)" >&2; exit 2; }
mkdir -p "$build"
stamp="$(stat -c '%s %Y' "$mpc")"
objs=()
while read -r name deps; do
  [ -n "$name" ] || continue
  h="$( { cat "$units/$name.mpm"
          [ -z "$deps" ] || "$mpc" --imports "$units/$name.mpm" --sigs "$build"
          echo "$target $flags $stamp"; } | sha256sum | cut -d' ' -f1)"
  mkdir -p "$(dirname "$build/$name.mpo")"
  if [ -f "$build/$name.mpo" ] && [ "$(cat "$build/$name.hash" 2>/dev/null)" = "$h" ]; then
    echo "modules: $name unchanged"
  else
    # shellcheck disable=SC2086
    "$mpc" $flags --target "$target" --module "$units/$name.mpm" --sigs "$build" \
      -o "$build/$name.mpo" >/dev/null
    echo "$h" > "$build/$name.hash"
    echo "modules: $name compiled"
  fi
  objs+=("$build/$name.mpo")
done < "$units/modules.txt"
# shellcheck disable=SC2086
"$mpc" $flags --target "$target" --link "${objs[@]}" -o "$out" >/dev/null
echo "modules: linked $out"
