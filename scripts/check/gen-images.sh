#!/usr/bin/env bash
# Writes the images that scripts/check/format-check.sh (argument `format`) and scripts/check/httpd-check.sh
# (argument `httpd`) run, each only when it is missing or older than what it is made from.
# Building Tests.FormatKVSrv, Tests.FormatGenProg and Tests.FormatPtSrv writes .lake/kvsrv-*,
# .lake/batch-* and .lake/ptsrv-* with `#mp_compile`, so an image is missing only when its module
# was built in another tree, and then this script runs the module again; the three run
# concurrently. Building Examples.Httpd.Image writes the build units .lake/httpd-units and the unit
# file .lake/httpd.mpu in the same way, and `mpc --build` compiles the units into .lake/httpd-x64
# and `mpc` the unit file into .lake/httpd-a64, each when the image is older than its input or than
# `mpc`. A lock makes a concurrent call wait until the first one is done, so no two calls
# write the same image.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mkdir -p .lake
exec 9>.lake/gen-images.lock
flock 9
pids=()
for m in FormatKVSrv:kvsrv FormatGenProg:batch FormatPtSrv:ptsrv; do
  [[ " $* " == *" format "* ]] || break
  if [ ! -x ".lake/${m#*:}-x64" ] || { [ "$MP_IMGS" != x64 ] && [ ! -x ".lake/${m#*:}-a64" ]; }; then
    mp_lean "Tests/${m%%:*}.lean" >/dev/null & pids+=($!)
  fi
done
if [[ " $* " == *" httpd "* ]]; then
  if [ ! -f .lake/httpd.mpu ] || [ ! -f .lake/httpd-units/modules.txt ]; then
    mp_lean Examples/Httpd/Image.lean >/dev/null
  fi
  MPC=.lake/build/bin/mpc
  img=.lake/httpd-x64
  if [ ! -x "$img" ] || [ "$img" -ot .lake/httpd-units/modules.txt ] || [ "$img" -ot "$MPC" ]; then
    "$MPC" --build .lake/httpd-units -o "$img" >/dev/null & pids+=($!)
  fi
  img=.lake/httpd-a64
  if [ "$MP_IMGS" != x64 ] && { [ ! -x "$img" ] || [ "$img" -ot .lake/httpd.mpu ] || [ "$img" -ot "$MPC" ]; }; then
    "$MPC" --target arm64-linux .lake/httpd.mpu -o "$img" >/dev/null & pids+=($!)
  fi
fi
for p in "${pids[@]}"; do wait "$p"; done
