# Open claims of the calling-convention conformance test

The conformance test is evidence from running Millipede's compiled code against gcc-compiled C,
so its open claims are the failures of that run. It checks the System V x86-64 convention, in
which a result wider than two words is written through a hidden result pointer that the caller
passes as the first argument and the callee returns in `rax`.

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

The test fails today for the following reasons.

- A Millipede function uses a byte or `Bool` argument as if the bits above the byte were zero,
  which the C convention leaves undefined, so `mp_mixed` called with garbage in the upper half
  of those words returns a wrong fold.
- The checks refuse an assignment through an exclusive slice parameter and refuse taking an
  exclusive slice of one, so `mp_slice_fill` and `mp_slice_fill2` do not compile.
- The checks refuse a call through `Callee.externC` with a reference parameter or a result wider
  than a scalar, so `mp_x_ref` and `mp_x_pair` do not compile.
