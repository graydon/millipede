#!/usr/bin/env bash
# Runs the arm64 macOS images that scripts/macos-check.sh copies to a directory and compares each
# run with the expected output, which is that of the program's arm64 Linux image on the same input.
# Run it on an arm64 Mac (Apple silicon), in the directory the images were copied to:
#   on the Linux machine:  MACOS_OUT=/some/dir scripts/macos-check.sh
#   on the Mac:            cd /some/dir && bash macos-run.sh
# For every NAME.expect it runs `./NAME.macho < input`, the image that makes system calls with
# `svc #0x80`, and `./NAME.lib.macho < input`, the image that calls libSystem through the GOT, and
# compares the exit status and the bytes written to standard output with NAME.expect, which holds
# `status|hex`. badfd writes to descriptor 9, which is not open, and exits with the result, so it
# must exit with status 247 on macOS as on Linux, which tests that the routine returns the negated
# `errno`. An image that macOS refuses to start is reported with the status the shell gives.
# Then it runs bad-bind-text.lib.macho, whose bind opcodes write into `__TEXT`, and
# bad-symbol.lib.macho, which imports a symbol libSystem does not have; dyld must refuse both, so
# each must write nothing to standard output and exit with a status other than 0. The files carry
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
  for f in "$p.macho" "$p.lib.macho"; do
    [ -f "$f" ] || continue
    chmod +x "$f"
    rc=0
    ./"$f" < input > "$f.out" 2> "$f.err" || rc=$?
    got="$rc|$(od -An -tx1 "$f.out" | tr -d ' \n')"
    want=$(cat "$e")
    n=$((n + 1))
    if [ "$got" = "$want" ]; then echo "ok   $f (exit $rc)"
    else echo "FAIL $f: got '$got', expected '$want'; stderr: $(head -c 300 "$f.err")"; fail=1; fi
  done
done
for f in bad-*.lib.macho; do
  [ -f "$f" ] || continue
  chmod +x "$f"
  rc=0
  ./"$f" < input > "$f.out" 2> "$f.err" || rc=$?
  n=$((n + 1))
  if [ "$rc" != 0 ] && [ ! -s "$f.out" ]; then echo "ok   $f refused (exit $rc: $(head -n 1 "$f.err"))"
  else echo "FAIL $f ran (exit $rc, $(wc -c < "$f.out") bytes of output); dyld should refuse it"; fail=1; fi
done
echo "macos-run: $n images, $([ "$fail" = 0 ] && echo "all as expected" || echo "some FAILED")"
exit "$fail"
