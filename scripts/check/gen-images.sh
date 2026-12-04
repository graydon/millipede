#!/usr/bin/env bash
# Writes the images that scripts/check/format-check.sh (argument `format`) and scripts/check/httpd-check.sh
# (argument `httpd`) run, each only when it is missing or older than what it is made from.
# Building Tests.FormatKVSrv, Tests.FormatGenProg and Tests.FormatPtSrv writes .lake/kvsrv-*,
# .lake/batch-* and .lake/ptsrv-* with `#mp_compile`, so an image is missing only when its module
# was built in another tree, and then this script runs the module again; the three run
# concurrently. Building Examples.Httpd.Image writes .lake/httpd.mpu in the same way, and `mpc`
# compiles it into .lake/httpd-x64 and .lake/httpd-a64 when an image is older than the unit file
# or than `mpc`. A lock makes a concurrent call wait until the first one is done, so no two calls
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
  if [ ! -f .lake/httpd.mpu ]; then mp_lean Examples/Httpd/Image.lean >/dev/null; fi
  MPC=.lake/build/bin/mpc
  for t in x64:x64-linux $([ "$MP_IMGS" = x64 ] || echo a64:arm64-linux); do
    img=".lake/httpd-${t%%:*}"
    if [ ! -x "$img" ] || [ "$img" -ot .lake/httpd.mpu ] || [ "$img" -ot "$MPC" ]; then
      "$MPC" --target "${t#*:}" $(mp_one "${t#*:}") .lake/httpd.mpu -o "$img" >/dev/null & pids+=($!)
    fi
  done
fi
for p in "${pids[@]}"; do wait "$p"; done
