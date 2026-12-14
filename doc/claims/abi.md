# Open claims of the calling-convention conformance test

The conformance test is evidence from running Millipede's compiled code against gcc-compiled C,
so its open claims are the failures of that run. It checks the System V x86-64 convention, in
which a result wider than two words is written through a hidden result pointer that the caller
passes as the first argument and the callee returns in `rax`, on the host and under `qemu-x86_64`,
and AAPCS64 and the RISC-V convention under `qemu-aarch64` and `qemu-riscv64`. A Millipede function
on AArch64 deviates from AAPCS64, because it takes and passes a hidden result pointer as the first
word where AAPCS64 passes it in `x8`, so the cases that do so are left out on that target.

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
catches five bugs seeded into the compiled bytes with `scripts/abi/seed.py` on AArch64 and six on
RISC-V: the first two argument registers exchanged in a callee and in a caller, a callee-saved
register not restored, the stack pointer off by 8 at a call of C, and the hidden result pointer
moved to another register in a call through `extern c`, and on RISC-V also in a call of an
imported function.

A call of a C function through `extern c` whose result goes through a hidden pointer follows each
target's convention. AAPCS64 passes the pointer in `x8` and the other words from `x0`, and the
psABI passes it in `a0` as the first word, and neither gives it back. Selection moves the words
there, and the caller reads the result from its own frame, never from a result register. The
cases `mp_x_triple` and `mp_x_hidden7` call such functions, the second with the pointer and seven
words filling the argument registers. The C callee checks that the pointer points into the caller's
frame, the trampoline garbles the result registers on return, and the seeded bug `hidden-pointer`,
which moves the pointer to another register, is caught on both targets.

A Millipede function whose result goes through a hidden pointer, and a call of an imported function
at such a signature, keep Millipede's word convention, which passes the pointer as the first word
and gives it back. The RISC-V convention also passes the pointer as the first word, and it leaves
the result registers undefined after the call, which allows the pointer there. A Millipede caller
reads no result word of such a call. The cases `mp_ret_triple`, `mp_ret_hidden8`, `mp_ret_arr`,
`mp_y_triple` and `mp_y_hidden8` therefore run on RISC-V, while on AArch64 they show the deviation
above and `scripts/abi/Gen.lean` does not compile them. A call of more argument
words than the argument registers to a C function with a hidden result is refused.
