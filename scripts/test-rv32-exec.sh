#!/usr/bin/env bash
# Differential test of the RISC-V 32 machine model against qemu-riscv32.
#
# Usage: scripts/test-rv32-exec.sh [--seed-bug] [SEED] [COUNT]
set -euo pipefail
exec bash "$(cd "$(dirname "$0")" && pwd)/rv64/run_exec.sh" 32 "$@"
