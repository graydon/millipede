#!/usr/bin/env bash
# Checks the module-by-module driver: `#mp_emit_mods` writes build units and `mpc --build` compiles
# and links them. Tests/ModBuild.lean writes the three units of its program to .lake/test-modbuild,
# the image that `Mod.buildAll` and the link give in process to .lake/test-modbuild.ref and the
# exit status the program must give to .lake/test-modbuild.expect. `mpc --build` must write the
# bytes of the reference image from the unit directory and from the unit files named in order, and
# the image must exit with that status.
# `--selftest` requires `mpc --build` to refuse, with a message, the units named in the reverse
# order, a unit file that is truncated, has a byte after the unit, or has another header or version,
# and requires a unit whose exported function `Tests.Sep.A.mix` is renamed in the file to give no
# image or other bytes.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mode="${1:-}"
mp_build mpc Tests.ModBuild >/dev/null
dir=.lake/test-modbuild
if [ ! -s "$dir/modules.txt" ] || [ ! -s .lake/test-modbuild.ref ]; then
  mp_lean Tests/ModBuild.lean >/dev/null
fi
MPC=.lake/build/bin/mpc
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mapfile -t units < <(sed "s|^|$dir/|" "$dir/modules.txt")
fail=0

if [ "$mode" = --selftest ]; then
  refused() {  # the units $2... must be refused with a message matching $1
    local pat="$1" rc=0; shift
    "$MPC" --build "$@" -o "$tmp/img" > /dev/null 2> "$tmp/err" || rc=$?
    if [ "$rc" = 0 ]; then echo "build-check selftest: accepted: $*"; fail=1
    elif ! grep -q "$pat" "$tmp/err"; then
      echo "build-check selftest: refused without a message: $(cat "$tmp/err")"; fail=1; fi
  }
  refused "mpc: " "${units[2]}" "${units[1]}" "${units[0]}"
  u="${units[0]}"
  head -c -1 "$u" > "$tmp/trunc.mpb";                   refused "unit file: " "$tmp/trunc.mpb"
  { cat "$u"; printf '\0'; } > "$tmp/trail.mpb";         refused "bytes after" "$tmp/trail.mpb"
  { printf 'X'; tail -c +2 "$u"; } > "$tmp/magic.mpb";  refused "not a build unit" "$tmp/magic.mpb"
  { head -c 4 "$u"; printf '\177'; tail -c +6 "$u"; } > "$tmp/version.mpb"
  refused "version" "$tmp/version.mpb"
  # the seeded unit: `mix` renamed to `miy` throughout module A's unit
  sed 's/Sep\.A\.mix/Sep.A.miy/g' "$u" > "$tmp/seeded.mpb"
  rc=0; "$MPC" --build "$tmp/seeded.mpb" "${units[1]}" "${units[2]}" -o "$tmp/seeded" > /dev/null 2>&1 || rc=$?
  if [ "$rc" = 0 ] && cmp -s "$tmp/seeded" .lake/test-modbuild.ref; then
    echo "build-check selftest: the seeded unit gives the reference bytes"; fail=1; fi
  [ "$fail" = 0 ] && echo "build-check selftest: OK (wrong order, 4 malformed files and a renamed export caught)"
  exit "$fail"
fi

"$MPC" --build "$dir" -o "$tmp/img" > /dev/null
"$MPC" --build "${units[@]}" -o "$tmp/img2" > /dev/null
for f in img img2; do
  cmp -s "$tmp/$f" .lake/test-modbuild.ref || { echo "build-check: $f differs from the reference image"; fail=1; }
done
grep -q "mbProg.modSrcs_resolved" "$tmp/img.ledger.txt" ||
  { echo "build-check: the ledger does not name the modules' theorem"; fail=1; }
rc=0; $RUN_X64 "$tmp/img" || rc=$?
want="$(cat .lake/test-modbuild.expect)"
[ "$rc" = "$want" ] || { echo "build-check: the image exits $rc, expected $want"; fail=1; }
[ "$fail" = 0 ] && echo "build-check: OK (3 build units, the in-process bytes, exit $want)"
exit "$fail"
