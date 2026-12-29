module

public import Millipede.Target.RV.Instr
public import Millipede.Compile.FlatSyntax

/-!
# RISC-V 32 instructions

The subset of RV32IM instructions that the selector emits, with symbolic branch targets and call
symbols, on 32-bit registers and 1-, 2-, or 4-byte loads and stores.
-/

namespace Millipede.RV32

public abbrev Reg :=
  RV.Reg

public abbrev Reg.num (r : Reg) : Nat :=
  RV.Reg.num r

public abbrev Reg.ofNum :=
  RV.Reg.ofNum

public abbrev Cond :=
  RV.Cond

public abbrev Cond.invert (c : Cond) : Cond :=
  RV.Cond.invert c

public abbrev RegOp :=
  RV.RegOp

public abbrev ImmOp :=
  RV.ImmOp

/-- `MemWidth` enumerates the RV32 memory-access widths of 1, 2, or 4 bytes. -/
public inductive MemWidth where
  | w1
  | w2
  | w4
  deriving DecidableEq, Repr, Inhabited

/-- The number of bytes of a 32-bit memory access width. -/
@[expose]
public def MemWidth.bytes : MemWidth → Nat
  | .w1 => 1
  | .w2 => 2
  | .w4 => 4

/-- `MemWidth.ofFlat?` converts a `Flat.Width` to an RV32 memory width, refusing 8-byte accesses. -/
@[expose]
public def MemWidth.ofFlat? : Flat.Width → Option MemWidth
  | .w1 => some .w1
  | .w2 => some .w2
  | .w4 => some .w4
  | .w8 => none

/-- `MemWidth.ofFlat?` agrees with `Flat.Width.bytes` whenever it succeeds. -/
public theorem MemWidth.ofFlat?_bytes {fw : Flat.Width} {mw : MemWidth}
    (h : MemWidth.ofFlat? fw = some mw) : mw.bytes = fw.bytes := by cases fw <;> cases h <;> rfl

public abbrev Instr :=
  RV.Instr MemWidth

end Millipede.RV32
