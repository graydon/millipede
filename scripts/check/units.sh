#!/usr/bin/env bash
# Writes the executable files of the programs of `Examples.registry`, each built as one module by
# `Mod.buildOne`, to the directory `MP_IMAGES` names (`.lake/images` by default): `NAME` for x64
# Linux and `NAME.arm64-linux` for arm64 Linux. Every script that runs a registry program runs this
# first. The files are written to a fresh directory and renamed into place one by one, so a
# concurrent reader sees either the old file or the new one.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
dir="${MP_IMAGES:-.lake/images}"
# Under scripts/check/run-tests.sh the images are written once, before the stages start.
if [ -n "${MP_BUILT:-}" ] && [ -d "$dir" ]; then exit 0; fi
mp_build Millipede >/dev/null
mkdir -p "$dir"
new="$(mktemp -d "$dir.new.XXXXXX")"
trap 'rm -rf "$new"' EXIT
MP_IMAGES="$new" mp_lean scripts/check/units.lean
for f in "$new"/*; do mv -f "$f" "$dir/"; done
