# Vector types: findings and a recommendation

Millipede could have fixed-width vector types and SIMD operations. Nothing in the design rules
them out, and lane-wise semantics are among the easiest things the compiler could verify. The
cost lies in the instruction models of each target, in register allocation and in calling
conventions. A portable fallback to scalar code is easy to prove and slow to run. This note is
not yet a plan of work; the owner will decide when to return to it.

## The design it would take

- **Vector types.** A vector is an array of lanes, `Vector UInt32 4` or `Vector UInt8 16`.
  - A lane-wise operation is `map` or `zipWith` of the scalar operation the language already has.
  - Shuffles are the only operations whose semantics are not lane-wise.
  - Proofs stay per lane: one `simp` lemma per operation says that lane `i` of `a + b` is
    `a[i] + b[i]`.
  - A vectorised ChaCha20 would be proved equal to four scalar blocks, lane by lane, which is the
    refinement that E2 already proved against RFC 8439, inside a `map`.
- **The model in C.** GCC's and Clang's vector extensions (`vector_size(16)`, lane-wise operators,
  `__builtin_shuffle`) are the same design. The compiler lowers them to scalar code on a target
  without SIMD.
- **Fixed widths.** The widths are 128 and 256 bits. Scalable vectors, as in SVE and RVV, would
  put the target's width into every proof and every cost bound.
- **Memory.** Loads and stores of 16 or 32 bytes go to and from slices, always unaligned, so
  alignment is never an obligation.
- **Labels.** Integer SIMD operations are constant-time on mainstream cores.
  - A byte shuffle with secret indices (`pshufb`, `tbl`) gives a constant-time table of 16
    entries, which the label checker could allow where it refuses secret indexing.
  - Gathers with secret indices stay forbidden.

## Costs by layer

`mulHi`, one scalar operation taken through every layer, cost 128 library lines. A vector type is a
new kind of value, so it costs much more.

| layer | cost | why |
|---|---|---|
| Core values, typing, translation | moderate | a new kind of value; the operations reuse the scalar semantics |
| intervals, costs, labels | low | each is per lane, with a short list of exceptions |
| x86-64 instruction model and encoder | high | SSE2 is regular; AVX2 needs the VEX encoding and AVX-512 the EVEX one; each instruction needs semantics, an encoder proof and differential tests |
| AArch64 NEON | moderate | 128 bits only, and regular |
| RV64 V | high | length-agnostic, with `vl` and `vtype` state |
| register allocation | the precondition | `Backend/RegAlloc.lean` colours one class of registers; SIMD pays only if vectors stay in registers |
| calling conventions | moderate | vector arguments in `xmm` and `v` registers; SysV saves no `xmm`, and AArch64 saves the low 64 bits of `v8` to `v15` |
| frames | low | spill slots of 16, 32 or 64 bytes, aligned |

A rough guess, not a measurement: 3,000 to 6,000 library lines, proofs included. That covers
integer vectors of 128 bits with about 30 operations on x86-64 (SSE2 to SSSE3) and AArch64 NEON.
AVX2 adds 1,000 to 2,000 more. RVV, AVX-512 and floating point are each a project of their own.

## Fallback on targets without SIMD

**Correctness is cheap.** A lane-wise semantics makes lowering to scalar operations mechanical,
and its proof follows from the definition. One generic lowering also splits a vector of 256 bits
into two of 128 on NEON. It is the same problem as splitting a `UInt64` into two registers on a
target with 32-bit words, which DESIGN already provides for (`Word.max = 2^32 - 1`), so the two
should be designed together.

**Speed is not.** Code written for vectors keeps more state live than scalar code: four-way
ChaCha20 holds 64 words where scalar ChaCha20 holds 16. On a 32-bit target with six or seven free
registers, the lowered code spills all the time. On such a target it works but is slower than
scalar code, so hot code keeps a scalar version too.

**Lane order.** Lanes sit in memory in little-endian order on every current target. A big-endian
target would need the order fixed in the semantics from the start.

## Benefits

- **ChaCha20.** OpenSSL runs ChaCha20 at about 1,234 MB/s with SIMD and about 400 MB/s without, so
  SIMD gains about three times over the best scalar code.
- **The other primitives.** Poly1305 gains less, and BLAKE2s 1.5 to 2 times. X25519 gains little,
  since `mulx` and `adx` matter more on x86-64.
- **Bulk copies.** Loads and stores of 16 bytes for copying, zeroing and comparing help every
  example, and are trivial to verify.
- **CRC-32.** Carry-less multiplication (`pclmulqdq`, `pmull`) makes CRC-32 about ten times faster.
  It is one scalar-like operation, added as `mulHi` was, with no vector type.
- **Parsing.** Classifying bytes in bulk, as simdjson does, would help a future parser.

## Recommendation

Later, not next. The examples are 20 to 50 times slower than native code in places, and SIMD's
factor of three is smaller than the cheaper gains before it:

1. register allocation and bulk byte operations, which O2 is measuring;
2. carry-less multiplication as a scalar operation;
3. a fixed 128-bit integer vector type with lane-wise semantics, a generic lowering to scalar code,
   and backends for x86-64 SSE and AArch64 NEON;
4. AVX2 at 256 bits, lowered to two halves on NEON;
5. RVV, AVX-512 and floating point, only when a workload needs them.
