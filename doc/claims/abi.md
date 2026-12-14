# Open claims of the calling-convention conformance test

The conformance test is evidence from running Millipede's compiled code against gcc-compiled C,
so its open claims are the failures of that run. It checks the System V x86-64 convention, in
which a result wider than two words is written through a hidden result pointer that the caller
passes as the first argument and the callee returns in `rax`, on the host and under `qemu-x86_64`,
and AAPCS64 and the RISC-V convention under `qemu-aarch64` and `qemu-riscv64`.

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

The AArch64 and RISC-V 64 targets run the cases of both directions, linked with
`scripts/abi/harness-fixed.c` and run under `qemu-aarch64` and `qemu-riscv64`. A Millipede function
calls C with up to ten words, so the ninth and the tenth go on the stack, and C calls Millipede
functions with up to nine, the ninth on the stack. The C callees check the stack alignment and every
argument, a trampoline fills the caller-saved registers with garbage on return, and canaries in the
callee-saved registers show that a Millipede function keeps them. The script shows that the harness
catches six bugs seeded into the compiled bytes with `scripts/abi/seed.py` on each target: the
first two argument registers exchanged in a callee and in a caller, a callee-saved register not
restored, the stack pointer off by 8 at a call of C, and the hidden result pointer moved to another
register in a call through `extern c` and in a call of an imported function.

A call of a C function through `extern c` whose result goes through a hidden pointer follows each
target's convention. AAPCS64 passes the pointer in `x8` and the other words from `x0`, and the
psABI passes it in `a0` as the first word, and neither gives it back. Selection moves the words
there, and the caller reads the result from its own frame, never from a result register. The
cases `mp_x_triple` and `mp_x_hidden7` call such functions, the second with the pointer and seven
words filling the argument registers. The C callee checks that the pointer points into the caller's
frame, the trampoline garbles the result registers on return, and the seeded bug `hidden-pointer`,
which moves the pointer to another register, is caught on both targets.

A Millipede function whose result goes through a hidden pointer, and a call of an imported function
at such a signature, follow the same convention: the pointer in `x8` on AArch64 and as the first
word on RISC-V. Such a function gives the pointer back in the first result register, which both
conventions leave undefined after the call, and a Millipede caller reads no result word of such a
call. The cases `mp_ret_triple`, `mp_ret_hidden8`, `mp_ret_arr`, `mp_y_triple` and `mp_y_hidden8`
run on both targets. Words past the argument registers of a call with a hidden result go on the
stack, as in any other call.
