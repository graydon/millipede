#!/usr/bin/env bash
# Compare the claims the library defines with the claims doc/claims lists.
# Usage: claims.sh DEFINED CLAIMS_DIR, where DEFINED holds one full Lean name per line. A claim
# file names each claim in backquotes, with or without the leading `Millipede.`. Exits 1 and
# prints the differences when the two sets differ.
set -u
defined_file="$1"
claims_dir="$2"
defined=$(sed 's/^Millipede\.//' "$defined_file" | sed '/^$/d' | sort -u)
listed=$(find "$claims_dir" -name '*.md' ! -name README.md -print0 2>/dev/null \
  | xargs -0 -r grep -ohE '`[A-Za-z0-9_.'"'"']*Statement`' | tr -d '`' | sed 's/^Millipede\.//' \
  | sed '/^$/d' | sort -u)
missing=$(comm -23 <(echo "$defined") <(echo "$listed") | sed '/^$/d')
stale=$(comm -13 <(echo "$defined") <(echo "$listed") | sed '/^$/d')
status=0
if [ -n "$missing" ]; then
  echo "claims defined in the library but not listed in $claims_dir:"
  echo "$missing" | sed 's/^/  Millipede./'
  status=1
fi
if [ -n "$stale" ]; then
  echo "claims listed in $claims_dir but not defined in the library:"
  echo "$stale" | sed 's/^/  Millipede./'
  status=1
fi
echo "$(echo "$defined" | sed '/^$/d' | wc -l) open claims"
exit "$status"
