#!/usr/bin/env bash
# Writes the unit files of the programs of `Examples.registry` with the frontend, one per program
# holding both targets, to the directory `MP_UNITS` names (`.lake/units` by default), where
# `lake exe mpc NAME` reads them. Every script that compiles a registry program with `mpc` runs
# this first. The files are written to a fresh directory and renamed into place one by one, so a
# concurrent `mpc` reads either the old file or the new one.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/host.sh
dir="${MP_UNITS:-.lake/units}"
lake build Millipede >/dev/null
mkdir -p "$dir"
new="$(mktemp -d "$dir.new.XXXXXX")"
trap 'rm -rf "$new"' EXIT
MP_UNITS="$new" mp_lean scripts/units.lean
for f in "$new"/*.mpu; do mv -f "$f" "$dir/"; done
