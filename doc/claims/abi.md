# Open claims of the calling-convention conformance test

The conformance test states no Lean claim, because its evidence is a run against gcc-compiled C.
`scripts/test-abi.sh` compiles the cases of `Millipede/Tests/AbiCases.lean` with the driver, links
them with `scripts/abi/harness.c`, and runs the result on the host and under `qemu-x86_64`. C calls
Millipede functions with up to eight words, bytes, `Bool`s, sizes, references, slices and a small
structure by value, and with results of zero to two words or through the hidden result pointer.
Millipede functions call C through `Callee.externC` and call C functions that stand in for
imports with every one of those shapes. The harness checks values, written memory, the hidden
result pointer, the callee-saved registers and the alignment of the stack at each call into C,
and the script shows that it catches five bugs seeded into the compiled bytes.

The test fails today for the following reasons.

- A Millipede function uses a byte or `Bool` argument as if the bits above the byte were zero,
  which the C convention leaves undefined, so `mp_mixed` called with garbage in the upper half
  of those words returns a wrong fold.
- The checks refuse an assignment through an exclusive slice parameter, both directly and through
  an exclusive slice taken of it, so `mp_slice_fill` and `mp_slice_fill2` do not compile.
- The checks refuse a call through `Callee.externC` with a reference parameter or a result wider
  than a scalar, so `mp_x_ref` and `mp_x_pair` do not compile.
