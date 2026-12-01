module

public import Millipede.Target.RV64.Select

@[expose] public section

/-!
# The selection and budget check of the RV64 backend

`compile` selects RV64 code with `selectFb`, which tries `k` preserved and `c` caller-saved register
locations, then `k` preserved ones only, and then slot locations only, and it checks the selected
code against the cost model `costModel` with `budgetOk` at the locations actually used.

The weights of `costModel` are those of `A64.costModel` but for `word` and `div`: each weight is the
most instructions that the selected code of its construct takes in any register-allocation setting,
fitted with scripts/agent/kappa.lean over the test programs, the examples and the key-value server in each
setting and every Core pass configuration, and rounded up after a margin of 10%. RV64 takes the
arm64 counts for every construct but two, because a data-region access, a frame slot access and a
comparison with its branch take the same instructions on both. A word of a copy loop takes 27
instructions, where arm64's takes 29, and a division with operands read through references takes 35
where arm64's takes 33, because of the division guard of three instructions and the mask. `word` and
`iter` carry no margin. The budget check proves every accepted program within the weights, so they
decide which programs are accepted and how loose the stated bound is.
-/

namespace Millipede.RV64

/-- The RV64 cost model. `word` 27: element address 4, load 7, store 7, counter step 3, back jump 1,
test 3 and branch 2. `iter` 59, `loop` 13 (11), `prim` 36 (32: two operands through references),
`div` 39 (35: the same with the guarded `divu`), `mem` 27 (24), `place` 5 (4 per selector), `ref` 39
(35), `call` 18 (16), `ext` 19 (17), `ite` 10 (9), `ctor` 9 (8), `atom` 5 (4), `let_` 3 (2) and
`match_` 0, which the scrutinee's words pay; in brackets the count before the margin. -/
def costModel : CostModel where
  atom := 5
  let_ := 3
  ite := 10
  prim := 36
  div := 39
  loop := 13
  iter := 59
  call := 18
  ctor := 9
  match_ := 0
  ext := 19
  word := 27
  place := 5
  mem := 27
  ref := 39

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

/-- The budget check at the counts of `kcUsed k c P` and the cost model `costModel`. -/
def budgetOk (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) : Bool :=
  let kc := kcUsed k c P mb
  let C := counts kc.1 kc.2 mb (RegAlloc.Live.of P) (farOf kc.1 kc.2 P mb)
  Sel.budgetOk C costModel P (Sel.potential C costModel P).get

theorem kcUsed_le (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags) :
    (kcUsed k c P mb).1 ≤ k ∧ (kcUsed k c P mb).2 ≤ c :=
  Sel.kcUsed_le (fun k c P mb => select k c P mb) k c P mb

theorem kcUsed_of_ok {k c : Nat} {P : Lin.Prog} {mb : Sel.Flags}
    (h : (select k c P mb).isOk = true) : kcUsed k c P mb = (k, c) :=
  Sel.kcUsed_of_ok (fun k c P mb => select k c P mb) h

end Select

end Millipede.RV64
