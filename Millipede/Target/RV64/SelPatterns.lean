module

public import Millipede.Target.RV64.Target
public import Millipede.Target.RV.SelPatterns

/-!
# RISC-V 64 target specification

Defines `RV64.spec` to instantiate `Millipede.RV.SelPatterns`.
-/

namespace Millipede.RV64

/-- The `RV.TargetSpec` for RV64. -/
@[expose]
public def spec : RV.TargetSpec where
  W := Flat.Width
  xlen := 64
  nDigits := 6
  wordWidth := .w8
  byteWidth := .w1
  wordBytes := 8
  wBytes := Flat.Width.bytes
  decodeBytes := decode
  assemble := assemble
  toWidth _ w := .ok w
  rol32Code := rol32Code
  xlen_eq := Or.inr rfl
  nDigits_eq := rfl
  wordBytes_eq := rfl
  wBytes_word := rfl
  wBytes_byte := rfl
  wBytes_le w := by cases w <;> decide
  wBytes_pos w := by cases w <;> decide
  toWidth_bytes h := by
    cases h
    rfl

end Millipede.RV64
