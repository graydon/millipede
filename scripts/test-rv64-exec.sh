#!/usr/bin/env bash
# Differential test of the RISC-V 64 machine model against qemu-riscv64.
#
# Usage: scripts/test-rv64-exec.sh [--seed-bug] [SEED] [COUNT]
set -euo pipefail
exec bash "$(cd "$(dirname "$0")" && pwd)/rv64/run_exec.sh" 64 "$@"
