# Open claims of the calling-convention conformance test

The conformance test is evidence from running Millipede's compiled code against gcc-compiled C,
so its open claims are the failures of that run, and it has none today. It checks the System V x86-64 convention, in
which a result wider than two words is written through a hidden result pointer that the caller
passes as the first argument and the callee returns in `rax`, on the host and under `qemu-x86_64`,
and for AArch64 and RISC-V 64 the calls of C.

`scripts/test-abi.sh` compiles each case of `Millipede/Tests/AbiCases.lean` on its own with
`Driver.compileUnit`, against the declarations of the C functions it imports, links them with `scripts/abi/harness.c`, and runs the result on the host
and under `qemu-x86_64`. C calls Millipede functions whose arguments are up to eight words, bytes,
`Bool`s, sizes, references and slices, or a two-byte structure passed by value. Their results are
zero to two words or go through the hidden result pointer. Millipede functions call C through
`Callee.externC` with words, bytes, `Bool`s, sizes and byte slices. They also call imported
symbols that the harness defines in C, with words, bytes, references, slices and small structures,
receiving up to two words or a hidden result. The harness checks values, written memory, the
hidden result pointer, the callee-saved registers and the alignment of the stack at each call into
C, and on the host the script shows that it catches five bugs seeded into the compiled bytes.

The AArch64 and RISC-V 64 targets run the direction in which a Millipede function calls C. The
cases are those of `Millipede/Tests/AbiCases.lean` named `mp_x_*`, `mp_y_*` and `mp_z`, up to ten
words, so the ninth and the tenth go on the stack, bytes, `Bool`s, references, byte slices, two
words and structures of one and two words, linked with `scripts/abi/harness-fixed.c` and run under
`qemu-aarch64` and `qemu-riscv64`. The C callees check the stack alignment and every argument, a
trampoline fills the caller-saved registers with garbage on return, and canaries in the
callee-saved registers show that a Millipede function keeps them. On each target the script shows
that the harness catches three bugs seeded into the compiled bytes with `scripts/abi/seed.py`.

These targets leave out the two cases in which a C function returns a result through a hidden
pointer, `mp_y_triple` and `mp_y_hidden8`, and the direction in which C calls Millipede. AAPCS64
passes the pointer in `x8` and the psABI in `a0`, and neither returns it, while Millipede's word
convention passes it as the first argument word and returns it, so such a call is not a call of the
standard convention on these targets.
