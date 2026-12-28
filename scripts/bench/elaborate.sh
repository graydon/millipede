#!/usr/bin/env bash
# elaborate.sh WORKTREE FILE.lean MODNAME : elaborate FILE as module MODNAME with the plugin loaded, as
# lake builds Millipede.Examples.Small.Basic, and print the wall time.
W="$1"; f="$2"; mod="$3"
d=$(dirname "$f")
setup_src="$W/.lake/build/ir/Millipede/Lib/Bytes.setup.json"
if [ ! -f "$setup_src" ] || ! grep -q "$W/.lake" "$setup_src" 2>/dev/null; then
  mkdir -p "$(dirname "$setup_src")"
  (cd "$W" && lake setup-file Millipede/Lib/Bytes.lean) >"$setup_src"
fi
sed -e "s#/workspaces/millipede/.lake#$W/.lake#g" -e "s#\"Millipede.Lib.Bytes\"#\"$mod\"#" \
  "$setup_src" >"$d/$mod.setup.json"
s=$(date +%s.%N)
LEAN_PATH=$W/.lake/build/lib/lean LD_LIBRARY_PATH=$W/.lake/build/lib lean "$f" \
  --setup "$d/$mod.setup.json" ${LEANARGS:-} >"$d/$mod.log" 2>&1
rc=$?
e=$(date +%s.%N)
printf '%7.1f %s rc=%d errors=%d\n' "$(echo "$e - $s" | bc)" "$f" "$rc" "$(grep -c 'error' "$d/$mod.log")"
