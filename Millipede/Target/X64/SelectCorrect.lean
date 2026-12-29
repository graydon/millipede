module

public import Millipede.Target.X64.Emit
public import Millipede.Target.X64.SelRun
public import Millipede.Compile.LinSem
public import Millipede.Backend.Realise

/-!
# What x86-64's placed code is

The definitions the x86-64 machine's proofs share about code placed in memory: `stepN` runs the
machine, `patchedBytes` patches the calls of an assembled function, `CodePlaced` says that its
bytes lie in executable, read-only memory, and `cEntryAt` finds the C entry at an address. What
selection achieves is `Backend.SelTarget.SelectCorrect` for `X64.target`, which
`X64.select_correct` proves.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Lin (Loc)

/-! ## Machine runs -/

/-- Run `steps` machine steps, or `none` when a step is stuck. -/
@[expose]
public def stepN (env : MachEnv) : Nat → MachState → Option MachState
  | 0, state => some state
  | steps + 1, state => (step env state).bind (stepN env steps)

/-! ## Placing code -/

/-- One patch of `patchedBytes`. -/
@[expose]
public def patchStep (placement : Placement) (bytes : List UInt8) (reloc : AsmReloc) :
    Option (List UInt8) := do
  let target ← placement.symbolAddr reloc.symbol
  let field : Int := target + reloc.addend - (placement.codeBase + reloc.offset)
  if fitsSigned 32 field then
    some
        (bytes.take reloc.offset ++ Memory.natBytes (field % 2 ^ 32).toNat 4 ++
          bytes.drop (reloc.offset + 4))
  else
    none

/-- The bytes of an assembled function with each call's field patched to reach its symbol: the
symbol's address plus the addend, less the address of the field, as a signed 32-bit number, or
`none` when a symbol has no address or the field does not fit, as a linker refuses it. -/
@[expose]
public def patchedBytes (placement : Placement) (asm : AsmOut) : Option (List UInt8) :=
  asm.relocs.foldlM (patchStep placement) asm.bytes

/-- The patched bytes of a function lie in executable memory at its address. -/
public structure CodePlaced (env : MachEnv) (mem : Memory) (placement : Placement)
    (bytes : List UInt8) : Prop where
  /-- the bytes are in memory at the function's address -/
  bytesAt : mem.readBytes placement.codeBase bytes.length = bytes
  /-- the machine may fetch them -/
  fetchable : executable env placement.codeBase bytes.length = true
  /-- no address the machine may write holds them -/
  readOnly : ∀ i, i < bytes.length → mem.writable (placement.codeBase + i) 1 = false
  /-- the bytes end below the end of the address space -/
  noWrap : placement.codeBase + bytes.length < 2 ^ 64

/-! ## Calls of C -/

/-- The C entry the machine finds at the target of a call of `addr`, if any. A call of such an
address is one step of the machine, `callC`, rather than a run of code. -/
@[expose]
public def cEntryAt (env : MachEnv) (addr : Nat) : Option CEntry :=
  env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat)

end Millipede.X64
