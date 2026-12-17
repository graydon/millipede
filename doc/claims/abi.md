# Open claims of the calling-convention conformance test

The calling-convention conformance test has no open claims. `scripts/test-abi.sh` compiles each
case of `Millipede/Tests/AbiCases.lean` with `Driver.compileUnit` and runs Millipede functions
against gcc-compiled and clang-compiled C in both directions on x86-64, `qemu-aarch64` and
`qemu-riscv64`.

The harnesses `scripts/abi/harness.c` and `scripts/abi/harness-fixed.c` check argument and return
values, written memory, stack alignment, callee-saved registers and hidden result pointers, and
`scripts/abi/seed.py` verifies that seeded calling-convention bugs are caught.
