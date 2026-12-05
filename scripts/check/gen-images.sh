#!/usr/bin/env bash
# Writes the images that scripts/check/format-check.sh (argument `format`) runs, each only when it is
# missing.
# Building Tests.FormatKVSrv, Tests.FormatGenProg and Tests.FormatPtSrv writes .lake/kvsrv-*,
# .lake/batch-* and .lake/ptsrv-* with `Mod.writeOne`, so an image is missing only when its module
# was built in another tree, and then this script runs the module again; the three run
# concurrently. A lock makes a concurrent call wait until the first one is done, so no two calls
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
for p in "${pids[@]}"; do wait "$p"; done
