# 32-bit target feasibility and design

Millipede compiles only 64-bit targets today because lowering, selection, ELF encoding, and the link composition fix the machine word width at 64 bits. The upper layers of the compiler already accept a word width as a parameter, so supporting a 32-bit target is a bounded refactor across lowering, the backend, ELF32 object support, and the link theorem.

## Width parameterization today

`Core.Width` in `Millipede/Core/Value.lean` defines `Width.w32` and `Width.w64`, which parameterize `Core.Layout`, `Core.Sem`, `Core.Contract`, `Core.Cost`, and `Core.Decl`. `Flat` and `Lin` parameterize their states, frames, settings, and semantics over `width : Nat` as `BitVec width`. `Backend.passes` and `Backend.run` in `Millipede/Backend/Pipeline.lean` accept `width : Nat`, and `Lower.ParamClass.ofTy` and `Lower.Convention.ofSig` in `Millipede/Compile/Abi.lean` classify a `UInt64` or `Int64` argument on a 32-bit target as `ParamClass.wide`, a two-word scalar passed low word first.

Several Core and front-end definitions still assume 64-bit words. `Scalar.word` in `Millipede/Core/Value.lean` sign-extends `Int32` to 64 bits by adding `18446744069414584320`, and `Interval` in `Millipede/Core/Interval.lean` hardcodes `2 ^ 64 - 1` as the upper bound of `usize`. `Driver.maxWords` in `Millipede/Compile/Driver.lean` divides type sizes by eight instead of `width.bytes`.

## Modules that assume 64-bit words

The following list names the modules and structures that fix a 64-bit word or pointer width and must parameterize over `Core.Width` or `Nat`.

- `Millipede/Core/Value.lean` and `Millipede/Core/Interval.lean` must take `Core.Width` in `Scalar.word` and in the `usize` interval bounds.
- `Millipede/Compile/Lower.lean` and `Millipede/Compile/LowerScalar.lean` must drop the `width.bits ≠ 64` guard, split `UInt64` and `Int64` values across two 32-bit slots using `ParamClass.wide` and `ResultClass.words 2 8`, and parameterize slice layout, literal bounds, and `pieces` over `width.bytes`.
- `Millipede/Compile/CCall.lean` must parameterize `cResults`, `cCallMeaning`, and `Lower.Convention.ofSig` calls over `width` instead of `BitVec 64` and `.w64`.
- `Millipede/Backend/Frame.lean` must parameterize slot size, saved-register stride, and frame-record size over `wordBytes : Nat`, because `Frame.saveOffset`, `Frame.spillOffset`, `Frame.dataOffset`, `Frame.bodyBytes`, `Frame.rbpOffset`, `Frame.incomingOffset`, and `Frame.stackBytes` hardcode `8` and `16`.
- `Millipede/Backend/SelectKit.lean` must parameterize `wordOf` and `SelKit.stackArgCode` over `width` instead of `2 ^ 64` and `8 * i`.
- `Millipede/Backend/SelTarget.lean`, `SelStep.lean`, `SelMem.lean`, `SelCall.lean`, `SelCompose.lean`, `SelRuns.lean`, `SelEntry.lean`, `SelReturn.lean`, `SelSyscall.lean`, `Realise.lean`, and `LinuxSyscall.lean` must add a `wordBits : Nat` field to `SelTarget` and replace `BitVec 64`, `CallOutcome 64`, `Lin.State (Loc t.Reg) 64`, `load8`, and `2 ^ 64` with `BitVec t.wordBits` and `t.wordBytes`.
- `Millipede/Object/Obj.lean`, `Elf.lean`, `ElfRead.lean`, `ElfLoad.lean`, `ElfReadProofs.lean`, `ElfLoadProofs.lean`, and `Link.lean` must add a 32-bit machine variant and ELF32 class-1 header, program-header, section-header, symbol, and relocation codecs, together with 32-bit absolute relocations and a `2 ^ 32` address bound in `Elf.load` and `Elf.imageFits`.
- `Millipede/Link/Target.lean`, `Headline.lean`, `CoreChain.lean`, `Canonical.lean`, `CanonicalRealise.lean`, `Fits.lean`, `Realise.lean`, `Compose.lean`, `Reactor.lean`, `ReactorCode.lean`, and `UnitBuilt.lean` must derive `width` from `L.width` instead of hardcoding `Core.Width.w64`, `BitVec 64`, and `2 ^ 64`.

## Choice of first 32-bit target

`riscv32-linux` is the recommended first 32-bit target over `i386-linux`. RV32I matches `Millipede/Target/RV64` closely in instruction encoding, register structure, `ra`-based calls, and 16-byte stack alignment, and `riscv32` Linux uses the same `genericNumber` syscall table in `Millipede/Backend/LinuxSyscall.lean` for `read`, `write`, `close`, `socket`, `connect`, `sendto`, `bind`, `exit`, and `exit_group`. By contrast, `i386-linux` requires 4-byte alignment for `UInt64` in C structs while `Ty.shape` aligns 8-byte scalars to eight bytes, uses legacy `socketcall` multiplexing for sockets, and has only eight general-purpose registers for 64-bit register pairs.

Supporting `UInt64` and `Int64` on a 32-bit target requires lowering 64-bit arithmetic, shifts, comparisons, and divisions into 32-bit `Flat` operations or helper calls. Lowering 64-bit operations in `Millipede/Compile/Lower.lean` keeps `Flat`, `Lin`, and `SelTarget` single-word, so the backend and target selectors require no 64-bit pseudo-instructions.

## Minimal milestone sequence

The work splits into five sequential stages so that existing 64-bit targets stay green at every step.

1. Parameterize `SelTarget`, `Frame`, `SelectKit`, `LinuxSyscall`, `CCall`, and `Link` over `width`, keeping `RV64`, `A64`, and `X64` instantiated at `64`.
2. Add `Obj.Machine.riscv32`, ELF32 encoding, decoding, and loader proofs in `Millipede/Object/`, and add `RelocKind.abs32` in `Millipede/Object/Link.lean`.
3. Generalize `Millipede/Compile/Lower.lean` and `LowerScalar.lean` to `Core.Width.w32`, implementing two-word `UInt64` and `Int64` lowering and simulation proofs.
4. Add `Millipede/Target/RV32` with the RV32IM machine model, assembler, round-trip proofs, selector, and `SelProof`.
5. Wire `RV32.linuxToolchain` into `Millipede/Target/Target.lean` and verify conformance against GCC and QEMU user-mode emulation.
