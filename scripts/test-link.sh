#!/usr/bin/env bash
# The link's check of C functions across modules. `MultiB` calls the C function `mp_writebyte`,
# which `MultiA` declares with `mp extern c`, and `MultiMain` imports both. A file that only links
# reads each module's published unit; linking `multi` without the C object that defines
# `mp_writebyte` must be refused by `Link.linkUnits` with the message that names the C function,
# which shows that the C functions `MultiB`'s published unit calls are read back from the
# registry. Seeding the bug the check guards against, dropping `cImports` from the units the
# registry publishes, makes the object linker refuse with a different message, and this script
# fails.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake build Millipede.Examples.Features.MultiMain >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; echo "test-link: red"; exit 1; }
cat >"$work/link.lean" <<EOF
import Millipede.Examples.Features.MultiMain
mp build Millipede.Examples.Multi.multi "$work/multi.run" unproved
EOF
message=$(lake env lean "$work/link.lean" 2>&1)
if printf %s "$message" | grep -q 'no object defines the C function mp_'; then
  echo "test-link: green"
else
  printf '%s\n' "$message" | head -5
  echo "test-link: red (the C functions of an imported unit were not seen)"
  exit 1
fi
