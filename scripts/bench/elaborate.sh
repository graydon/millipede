#!/usr/bin/env bash
# elaborate.sh WORKTREE FILE.lean MODNAME : elaborate FILE as module MODNAME with the plugin loaded, as
# lake builds Millipede.Examples.Small.Basic, and print the wall time.
W="$1"; f="$2"; mod="$3"
d=$(dirname "$f")
sed -e "s#/workspaces/millipede/.lake#$W/.lake#g" -e "s#\"Millipede.Examples.Small.Basic\"#\"$mod\"#" \
  "$W/.lake/build/ir/Millipede/Examples/Small/Basic.setup.json" >"$d/$mod.setup.json"
s=$(date +%s.%N)
LEAN_PATH=$W/.lake/build/lib/lean LD_LIBRARY_PATH=$W/.lake/build/lib lean "$f" \
  --setup "$d/$mod.setup.json" ${LEANARGS:-} >"$d/$mod.log" 2>&1
rc=$?
e=$(date +%s.%N)
printf '%7.1f %s rc=%d errors=%d\n' "$(echo "$e - $s" | bc)" "$f" "$rc" "$(grep -c 'error' "$d/$mod.log")"
