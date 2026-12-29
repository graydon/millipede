module

public import Millipede.Target.RV32.Target
public import Millipede.Target.RV.SelPatterns

/-!
# RISC-V 32 target specification

Defines `RV32.spec` to instantiate `Millipede.RV.SelPatterns`.
-/

namespace Millipede.RV32

/-- The `RV.TargetSpec` for RV32. -/
@[expose]
public def spec : RV.TargetSpec where
  W := MemWidth
  xlen := 32
  nDigits := 3
  wordWidth := .w4
  byteWidth := .w1
  wordBytes := 4
  wBytes := MemWidth.bytes
  decodeBytes := decode
  assemble := assemble
  toWidth ctx w :=
    match MemWidth.ofFlat? w with
    | some mw => .ok mw
    | none => ctx.refuse "an 8-byte memory access on RV32"
  rol32Code := rol32Code
  xlen_eq := Or.inl rfl
  nDigits_eq := rfl
  wordBytes_eq := rfl
  wBytes_word := rfl
  wBytes_byte := rfl
  wBytes_le w := by cases w <;> decide
  wBytes_pos w := by cases w <;> decide
  toWidth_bytes h := by
    split at h <;> cases h
    exact MemWidth.ofFlat?_bytes ‹_›

end Millipede.RV32
