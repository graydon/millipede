# Fixed-size SIMD vectors

> **Status: Deferred** per `doc/agents/DECISIONS.md` item 39 ("later, not next": register allocation, bulk byte operations, and scalar carry-less multiplication come before a vector type).

Fixed-size SIMD vectors add 128-bit and 256-bit packed data types to Millipede for ChaCha20, AES, SHA, and ML-KEM/ML-DSA. Adopting this design updates `DECISIONS.md` item 39, which currently places SIMD outside the compiler's scope.

## Source and Core representation

`Ty` in `Millipede/Core/Ty.lean` gains a `vec128 (elem : Scalar)` constructor for 128-bit vectors of `u8`, `u32`, or `u64`, and later `vec256 (elem : Scalar)` for 256-bit vectors. A vector is plain non-linear data, so `Ty.isLinear` returns `false`, and `Ty.shape` in `Millipede/Core/Layout.lean` assigns 16 bytes with 16-byte alignment for `vec128` and 32 bytes with 32-byte alignment for `vec256`. Adding `u16` to `Scalar` is deferred until ML-KEM and ML-DSA require 16-bit NTT lanes.

`Val` in `Millipede/Core/Value.lean` gains `Val.vec128 (elem : Scalar) (bits : BitVec 128)` so that `Val.decEq` remains structurally recursive without dependent `BitVec` widths. Keeping a fixed `BitVec 128` payload allows Lean's kernel to evaluate small vector programs with `rfl` and `decide`.

`Exp.eval` in `Millipede/Core/Sem.lean` defines pure, total lane-wise semantics for vector `xor`, `addW`, `shl`, `shr`, and `rotl` by extracting and reassembling each lane's bits with `BitVec` operations. Shift and rotation counts are taken modulo the lane bit width, so vector arithmetic never gets stuck. Aligned 128-bit memory operations `load128` and `store128` read and write 16 little-endian bytes through `Memory` and `Ty.encode`/`Ty.decode`.

`ParamClass` and `ResultClass` in `Millipede/Compile/Abi.lean` initially classify `vec128` as passed by `ref` or returned through a `hidden` pointer at call boundaries. Passing vectors by reference avoids changing `CCall` and the existing ABI conformance harnesses until register-passed vector ABIs are needed.

## Constant-time and label checking

`Cell` in `Millipede/Compile/LabelCheck.lean` already carries a single `secret : Bool` bit per store cell. A vector cell keeps one uniform `secret` label across all of its lanes, so lane-wise vector operations join the `secret` bits of their operands and the program counter `pc`.

Lane extraction and insertion require compile-time constant lane indices, and `LabelCheck` refuses any dynamic lane index or shuffle mask that depends on a secret. Vector loads and stores require public base addresses and public offsets, matching the existing rule for slice indexing.

## Register allocation and target lowering

`FlatSyntax.lean`, `LinSyntax.lean`, and `Lower.lean` currently represent all values in untyped 64-bit frame slots. Extending `Lower.Alloc` with a separate vector slot counter and adding `vmov`, `vbin`, `vload`, and `vstore` instructions to `Flat.Stmt` and `Lin.Instr` keeps scalar and vector slots disjoint without altering scalar code generation.

`RegConv` in `Millipede/Backend/Regs.lean` and `allocate` in `Millipede/Backend/RegAlloc.lean` run a second colouring pass over vector slots using a vector `RegConv` with `vecAllocatable`, `vecCallerSaved`, `vecCalleeSaved`, and `vecScratch`. `AllocCheck.lean` validates the vector slot colouring independently, so the allocator remains unproved. `SelTarget` in `Millipede/Backend/SelTarget.lean` adds a vector register map `vregs : State → VReg → Option (BitVec 128)` alongside `regs`.

Each target lowers 128-bit vector instructions according to its register file and baseline ISA:

- On x86-64 in `Millipede/Target/X64/`, add `XMMReg` for `xmm0` through `xmm15`, reserving `xmm14` and `xmm15` as scratch, with baseline SSE2 encodings for `movdqu`, `pxor`, `paddd`, `pslld`, `psrld`, and `por`. All XMM registers are caller-saved under Linux System V, whereas Windows x64 requires preserving `xmm6` through `xmm15`. A 32-bit lane `rotl` lowers to `pslld`, `psrld`, and `por`, with `pshufb` for 8-bit and 16-bit byte-aligned rotations in ChaCha20.
- On AArch64 in `Millipede/Target/A64/`, add NEON `VReg` for `v0` through `v31`, reserving `v30` and `v31` as scratch, with encodings for `ldr q`, `str q`, `eor .16b`, `add .4s`, `shl .4s`, `ushr .4s`, and `orr .16b`. Treating `v8` through `v15` as caller-saved for full 128-bit values avoids partial 64-bit save/restore sequences under AAPCS64.
- On RISC-V 64 in `Millipede/Target/RV64/`, lower each 128-bit vector slot into two 64-bit general-purpose slots as a scalarized fallback, keeping the base RV64IM machine model unchanged. Targeting RVV 1.0 with fixed `vsetivli` vector lengths and `v0` through `v31` is deferred to a dedicated vector backend.

## Minimal milestone sequence

The implementation proceeds in five small stages, starting with the 128-bit operations needed for ChaCha20:

1. Add `Ty.vec128`, `Val.vec128`, pure lane-wise `xor`, `addW`, `shl`, `shr`, `rotl`, and `load128`/`store128` to `Core`, with `rfl` and `decide` tests on the ChaCha20 quarter-round.
2. Extend `LabelCheck` with uniform vector cell labels and constant lane-index checks, and extend `Flat`, `Lin`, and `Lower` with 128-bit vector slots and a scalarized two-word fallback.
3. Add `XMMReg`, SSE2 encodings, dual-class `RegAlloc`/`AllocCheck`, and `SelTarget` vector state to `Target/X64/`, and benchmark a ChaCha20 block against `gcc`.
4. Add NEON `VReg` and 128-bit encodings to `Target/A64/`, and verify the RV64 scalarized fallback on ChaCha20.
5. Add `u16` lanes, 128-bit AES/carryless-multiply intrinsics, and 256-bit `vec256` support for AES, SHA, and ML-KEM/ML-DSA.

## Cost, fallback, and benefit summary

- **Estimated size:** Roughly 3,000 to 6,000 library lines (proofs included) for 128-bit integer vectors (~30 operations) on x86-64 SSE2–SSSE3 and AArch64 NEON, plus ~1,000–2,000 lines for AVX2; RVV, AVX-512, and floating point are each separate projects.
- **Scalar fallback:** Correctness is cheap because lane-wise semantics lower mechanically to scalar ops and share multi-register splitting with 64-bit scalars on 32-bit targets, but 4-way vector code holds more live state and spills heavily on low-register targets, so hot code should keep a scalar path.
- **Expected benefits:** ~3x throughput on ChaCha20, ~1.5–2x on BLAKE2s, ~10x on CRC-32 via scalar carry-less multiplication (`pclmulqdq` / `pmull` without needing full vector types), and cheap 16-byte bulk copy, zero, and compare operations.
