module

public import Millipede.Target.RV64.Select

@[expose] public section

/-!
# The selection and budget check of the RV64 backend

`compile` selects RV64 code with `selectFb`, which tries `k` preserved and `c` caller-saved register
locations, then `k` preserved ones only, and then slot locations only, and it checks the selected
code against the cost model `κ` with `budgetOk` at the locations actually used.

The weights of `κ` are provisional: each is twice the arm64 weight of the same construct, which
covers RV64's longer constants (up to twelve instructions where arm64 needs four), its division
guard of three instructions and its data-region addresses of two. The budget check proves every
accepted program within them, so the weights decide only which programs are accepted and how
loose the stated bound is.
-/

namespace Millipede.RV64

/-- The provisional RV64 cost model, twice `A64.κ` in every weight but `match_`. -/
def κ : CostModel where
  atom := 10
  let_ := 6
  ite := 20
  prim := 72
  div := 74
  loop := 26
  iter := 118
  call := 36
  ctor := 18
  match_ := 0
  ext := 38
  word := 58
  place := 10
  mem := 54
  ref := 78

namespace Select

/-- The number of preserved register locations `compile` uses on RV64 by default. -/
def kDefault : Nat := 6

/-- The number of caller-saved register locations `compile` uses on RV64 by default, all 10. -/
def cDefault : Nat := 10

/-- The numbers of preserved and caller-saved register locations used for `P`, with the fallbacks
of `Sel.kcUsed`. -/
abbrev kcUsed (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) : Nat × Nat :=
  Sel.kcUsed (fun k c P mb => select k c P mb) k c P mb

/-- The RV64 selection that `compile` runs, which is `select` at `kcUsed k c P`. -/
abbrev selectFb (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) :
    Except String (Asm.Prog arch) :=
  Sel.selectFb (fun k c P mb => select k c P mb) k c P mb

/-- The budget check at the counts of `kcUsed k c P` and the cost model `κ`. -/
def budgetOk (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) : Bool :=
  let C := counts (kcUsed k c P mb).1 (kcUsed k c P mb).2 mb (RegAlloc.Live.of P)
  Sel.budgetOk C κ P (Sel.potential C κ P).get

theorem kcUsed_le (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags) :
    (kcUsed k c P mb).1 ≤ k ∧ (kcUsed k c P mb).2 ≤ c :=
  Sel.kcUsed_le (fun k c P mb => select k c P mb) k c P mb

theorem kcUsed_of_ok {k c : Nat} {P : Lin.Prog} {mb : Sel.Flags}
    (h : (select k c P mb).isOk = true) : kcUsed k c P mb = (k, c) :=
  Sel.kcUsed_of_ok (fun k c P mb => select k c P mb) h

end Select

end Millipede.RV64
