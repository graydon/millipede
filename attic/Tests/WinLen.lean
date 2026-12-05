module

public import Millipede.Target.X64.Windows
meta import Millipede.Target.X64.Windows

@[expose] public section

namespace Millipede.Tests.WinLen

open X64

/-! # Lengths on Windows

`WriteFile` and `ReadFile` take a 32-bit length, so on the Windows platform the selector refuses a
constant `write` buffer of `2^31` bytes or more and a `write` or `read` of a data-region buffer
when the data region has `2^31` bytes or more. Linux accepts both. `noLenCheck` is the Windows
platform with the refusal removed, a seeded bug that each check below tells apart from the
Windows platform. -/

/-- The Windows platform without the length refusal. -/
def noLenCheck : Plat :=
  { X64.Win.plat with
    lenOk := fun _ => True
    lenChk := fun _ => true
    lenChk_ok := fun _ _ => trivial }

/-- Whether the selector on platform `pl` refuses a `write` of the constant bytes `bs`. -/
def refusesConst (pl : Plat) (bs : List UInt8) : Bool :=
  (selInstr 0 0 {} none ⟨[], 0, 0⟩ 0 0 ⟨"m", 1, [], []⟩
    (.ext "write" false 0 [.word (.imm 1), .bytes bs]) pl).toOption.isNone

example (bs : List UInt8) (h : bs.length = 2 ^ 31) : refusesConst X64.Win.plat bs = true := by
  simp [refusesConst, selInstr, X64.Win.plat, h]; rfl
example (bs : List UInt8) (h : bs.length = 2 ^ 31 - 1) : refusesConst X64.Win.plat bs = false := by
  simp [refusesConst, selInstr, X64.Win.plat, h]; rfl
example (bs : List UInt8) (h : bs.length = 2 ^ 31) : refusesConst {} bs = false := by
  simp [refusesConst, selInstr, h]; rfl
example (bs : List UInt8) (h : bs.length = 2 ^ 31) : refusesConst noLenCheck bs = false := by
  simp [refusesConst, selInstr, noLenCheck, h]; rfl

/-- Whether the selector on platform `pl` refuses a `write` of 4 bytes from the data region of a
program whose data region has `M` bytes. -/
def refusesMem (pl : Plat) (M : Nat) : Bool :=
  (selInstr 0 0 {} none ⟨[], 0, M⟩ 0 0 ⟨"m", 1, [], []⟩
    (.ext "write" false 0 [.word (.imm 1), .mem (.imm 0) (.imm 4)]) pl).toOption.isNone

example : refusesMem X64.Win.plat (2 ^ 31) = true := by decide +kernel
example : refusesMem X64.Win.plat (2 ^ 31 - 1) = false := by decide +kernel
example : refusesMem {} (2 ^ 31) = false := by decide +kernel
example : refusesMem noLenCheck (2 ^ 31) = false := by decide +kernel

end Millipede.Tests.WinLen
