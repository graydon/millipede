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
words, structures of one and two words, and structures of three words that C returns through a
hidden pointer, linked with `scripts/abi/harness-fixed.c` and run under `qemu-aarch64` and
`qemu-riscv64`. The C callees check the stack alignment and every argument, a trampoline fills the
caller-saved registers with garbage on return, and canaries in the callee-saved registers show that
a Millipede function keeps them. On each target the script shows that the harness catches four bugs
seeded into the compiled bytes with `scripts/abi/seed.py`.

A call of a C function through `extern c` whose result goes through a hidden pointer follows each
target's convention. AAPCS64 passes the pointer in `x8` and the other words from `x0`, and the
psABI passes it in `a0` as the first word, and neither gives it back. Selection moves the words
there, and the caller reads the result from its own frame, never from a result register. The
cases `mp_x_triple` and `mp_x_hidden7` call such functions, the second with the pointer and seven
words filling the argument registers. The C callee checks that the pointer points into the caller's
frame, the trampoline garbles the result registers on return, and the seeded bug `hidden-pointer`,
which moves the pointer to another register, is caught on both targets.

These targets leave out two kinds of case. In `mp_y_triple` and `mp_y_hidden8`, Millipede calls an
imported function at such a signature, a call that keeps Millipede's word convention. The other is
the direction in which C calls Millipede. A call of more argument words than the argument registers
to a C function with a hidden result is refused.
