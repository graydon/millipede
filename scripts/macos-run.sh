#!/usr/bin/env bash
# Runs the arm64 macOS images that scripts/macos-check.sh copies to a directory and compares each
# run with the expected output, which is that of the program's arm64 Linux image on the same input.
# Run it on an arm64 Mac (Apple silicon), in the directory the images were copied to:
#   on the Linux machine:  MACOS_OUT=/some/dir scripts/macos-check.sh
#   on the Mac:            cd /some/dir && bash macos-run.sh
# For every NAME.macho with a NAME.expect, it runs `./NAME.macho < input` and compares the exit
# status and the bytes written to standard output with NAME.expect, which holds `status|hex`. An
# image that macOS refuses to start is reported with the status the shell gives. The files carry
# an ad-hoc code signature, so no `codesign` step is needed; a quarantine attribute from a
# download can be removed with `xattr -d com.apple.quarantine *.macho`.
# Exit status 0 means every image behaved as expected.
set -uo pipefail
cd "$(dirname "$0")"
if [ "$(uname -s)" != Darwin ] || [ "$(uname -m)" != arm64 ]; then
  echo "macos-run: this is $(uname -s) $(uname -m); run it on an arm64 Mac"
  exit 2
fi
fail=0
n=0
for e in *.expect; do
  p=${e%.expect}
  [ -f "$p.macho" ] || continue
  chmod +x "$p.macho"
  rc=0
  ./"$p.macho" < input > "$p.out" 2> "$p.err" || rc=$?
  got="$rc|$(od -An -tx1 "$p.out" | tr -d ' \n')"
  want=$(cat "$e")
  n=$((n + 1))
  if [ "$got" = "$want" ]; then echo "ok   $p (exit $rc)"
  else echo "FAIL $p: got '$got', expected '$want'"; fail=1; fi
done
echo "macos-run: $n images, $([ "$fail" = 0 ] && echo "all as expected" || echo "some FAILED")"
exit "$fail"
