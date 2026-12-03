#!/usr/bin/env bash
# The full gate: builds the library, the link library MillipedeLink and the tests, runs scripts/check/run-tests.sh and the audit. Exit status 0 means all passed.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/host.sh
echo "== build ==";  lake build Millipede MillipedeLink
echo "== tests ==";  lake build Tests
if [ -x scripts/check/run-tests.sh ]; then scripts/check/run-tests.sh; fi
echo "== audit =="
# Forbids sorry, axiom and native_decide outside scratch/ with a textual check; `#audit` does the
# semantic one. An axiom declaration may carry attributes, a doc comment and modifiers before the
# keyword, for example `@[simp] private axiom`, `/-- doc -/ protected axiom` or `noncomputable axiom`.
mods='((private|protected|public|noncomputable|unsafe|partial|nonrec|meta)[[:space:]]+)*'
axiom_re="(^|-/|;)[[:space:]]*(@\\[[^]]*\\][[:space:]]*)*${mods}axiom\\b"
if grep -rnE "\\bsorry\\b|${axiom_re}|native_decide" --include='*.lean' Millipede Tests Examples Mpc.lean 2>/dev/null \
     | grep -vE '^\S+:[0-9]+:\s*--' ; then
  echo "audit: forbidden sorry/axiom/native_decide found"; exit 1
fi
if [ -x scripts/check/audit.sh ]; then scripts/check/audit.sh; fi
echo "== elab selftest =="; timeout 60 scripts/agent/elab --selftest
echo "== OK =="
