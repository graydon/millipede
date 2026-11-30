module

public import Millipede.Format.Model
public import Millipede.Meta.Sem

@[expose] public section

/-!
# Format descriptions: step bounds

A bound on the steps of the code that `mp format` generates for a description, computed from the
description alone. The steps are counted by the static cost `Exp.cost` under the cost model that
charges one for each construct (`CostModel.ones`), which bounds the steps of every run of the
code. `Fmt.parseSteps`, `Fmt.writeSteps` and `Fmt.checkSteps` bound the generated parser, writer
and validator. Each leaf is charged the cost of its code with its call, a record the sum of its
fields, a union its tag, one test for each arm and its largest arm, and a repetition or a byte
string as many iterations as its bound.

The bounds hold when each byte string and repetition of the structure has as many cells as its
bound in the description, because the loops of the code run over the cells. The command
`mp format steps T` checks the bounds of the code of `T` in the kernel and states them as
theorems.

A bound under `CostModel.ones` gives one under every cost model, scaled by the model's largest
constant, by `Exp.cost_le_ones`.
-/

namespace Millipede.Format

namespace Fmt

/-- A bound on the steps of the generated parser of a description. -/
def parseSteps : Fmt → Nat
  | uint _ _ => 288
  | bytes n => 40 + 20 * n
  | const l => 40 + 34 * l.length
  | skip _ => 32
  | unit => 0
  | pair a b => parseSteps a + parseSteps b + 16
  | lbytes _ _ m => 272 + 20 * m
  | array _ _ m f => 248 + m * (parseSteps f + 24)
  | sized _ _ _ f => 272 + parseSteps f
  | union _ _ arms => 240 + parseSteps arms
  | arm _ f rest => 8 + max (parseSteps f) (parseSteps rest)
  | noArm => 8

/-- A bound on the steps of the generated writer of a description. -/
def writeSteps : Fmt → Nat
  | uint _ _ => 272
  | bytes n => 32 + 20 * n
  | const l => 32 + 22 * l.length
  | skip n => 24 + 18 * n
  | unit => 0
  | pair a b => writeSteps a + writeSteps b + 16
  | lbytes _ _ m => 256 + 20 * m
  | array _ _ m f => 224 + m * (writeSteps f + 24)
  | sized _ _ _ f => 240 + writeSteps f
  | union _ _ arms => 224 + writeSteps arms
  | arm _ f rest => 8 + max (writeSteps f) (writeSteps rest)
  | noArm => 8

/-- A bound on the steps of the generated validator of a description. -/
def checkSteps : Fmt → Nat
  | uint _ _ => 32
  | bytes _ => 32
  | const l => 40 + 34 * l.length
  | skip _ => 32
  | unit => 0
  | pair a b => checkSteps a + checkSteps b + 16
  | lbytes _ _ _ => 280
  | array _ _ m f => 272 + m * (checkSteps f + 20)
  | sized _ _ _ f => 296 + checkSteps f
  | union _ _ arms => 280 + checkSteps arms
  | arm _ f rest => 8 + max (checkSteps f) (checkSteps rest)
  | noArm => 8

end Fmt

end Millipede.Format

namespace Millipede

/-- Every constant of the cost model `costModel` is at most `M`. -/
def CostModel.AtMost (costModel : CostModel) (M : Nat) : Prop :=
  costModel.atom ≤ M ∧ costModel.let_ ≤ M ∧ costModel.ite ≤ M ∧ costModel.prim ≤ M ∧ costModel.div ≤ M ∧ costModel.loop ≤ M ∧ costModel.iter ≤ M ∧
    costModel.call ≤ M ∧ costModel.ctor ≤ M ∧ costModel.match_ ≤ M ∧ costModel.ext ≤ M ∧ costModel.word ≤ M ∧ costModel.place ≤ M ∧ costModel.mem ≤ M ∧
    costModel.ref ≤ M

/-- The cost model whose constants are all `M`. -/
def CostModel.const (M : Nat) : CostModel :=
  ⟨M, M, M, M, M, M, M, M, M, M, M, M, M, M, M, .std⟩

theorem Prim.cost_le_const {ps : List Ty} {r : Ty} (costModel : CostModel) (M : Nat) (h : costModel.AtMost M)
    (p : Prim ps r) : p.cost costModel ≤ p.cost (CostModel.const M) := by
  obtain ⟨_, _, _, h4, h5, _⟩ := h
  cases p <;> simp [Prim.cost, CostModel.const] <;> omega

theorem RArgs.cost_le_const {varTypes : List Ty} {ps os : List Ty} (costModel : CostModel) (M : Nat)
    (h : costModel.AtMost M) (as : RArgs varTypes ps os) : as.cost costModel ≤ as.cost (CostModel.const M) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, h13, _, h15⟩ := h
  unfold RArgs.cost
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h13) (Nat.mul_le_mul_left _ h15))
    (Nat.mul_le_mul_left _ h12)

theorem EArgs.cost_le_const {varTypes : List Ty} {ps : List ExtParam} (costModel : CostModel) (M : Nat)
    (h : costModel.AtMost M) (as : EArgs varTypes ps) : as.cost costModel ≤ as.cost (CostModel.const M) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _, h15⟩ := h
  unfold EArgs.cost
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h13) (Nat.mul_le_mul_right _ h15)

/-- The static cost is monotone in the constants of the cost model. -/
theorem Exp.cost_le_const (costModel : CostModel) (M : Nat) (hcostModel : costModel.AtMost M) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : ∀ hb : Hb, e.cost costModel .nil hb ≤ e.cost (CostModel.const M) .nil hb := by
  have hp : ∀ {ps : List Ty} {r : Ty} (p : Prim ps r), p.cost costModel ≤ p.cost (CostModel.const M) :=
    fun p => Prim.cost_le_const costModel M hcostModel p
  have ha : ∀ {varTypes : List Ty} {ps os : List Ty} (as : RArgs varTypes ps os),
      as.cost costModel ≤ as.cost (CostModel.const M) := fun as => RArgs.cost_le_const costModel M hcostModel as
  have he : ∀ {varTypes : List Ty} {ps : List ExtParam} (as : EArgs varTypes ps),
      as.cost costModel ≤ as.cost (CostModel.const M) := fun as => EArgs.cost_le_const costModel M hcostModel as
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hcostModel
  induction e <;> intro hb <;> simp only [Exp.cost]
  fmem_nil
  all_goals repeat' first
    | apply Nat.add_le_add | apply Nat.mul_le_mul | (refine Nat.max_le.2 ⟨Nat.le_trans ?_ (Nat.le_max_left _ _), Nat.le_trans ?_ (Nat.le_max_right _ _)⟩)
    | apply Nat.le_refl | assumption | apply hp | apply ha | apply he
    | apply_assumption

theorem Prim.cost_const {ps : List Ty} {r : Ty} (M : Nat) (p : Prim ps r) :
    p.cost (CostModel.const M) = p.cost CostModel.ones * M := by
  cases p <;> simp [Prim.cost, CostModel.const, CostModel.ones]

theorem RArgs.cost_const {varTypes : List Ty} {ps os : List Ty} (M : Nat) (as : RArgs varTypes ps os) :
    as.cost (CostModel.const M) = as.cost CostModel.ones * M := by
  simp only [RArgs.cost, CostModel.const, CostModel.ones]; grind

theorem EArgs.cost_const {varTypes : List Ty} {ps : List ExtParam} (M : Nat) (as : EArgs varTypes ps) :
    as.cost (CostModel.const M) = as.cost CostModel.ones * M := by
  simp only [EArgs.cost, CostModel.const, CostModel.ones]; grind

/-- The static cost under the model whose constants are all `M` is `M` times the cost under
`CostModel.ones`. -/
theorem Exp.cost_const (M : Nat) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ hb : Hb, e.cost (CostModel.const M) .nil hb = e.cost CostModel.ones .nil hb * M := by
  induction e <;> intro hb
  fmem_nil
  all_goals
    simp only [Exp.cost, Prim.cost_const, RArgs.cost_const, EArgs.cost_const, *] <;>
    simp only [CostModel.const, CostModel.ones] <;> grind [Nat.mul_max_mul_right]

/-- The static cost under a cost model whose constants are at most `M` is at most `M` times the
cost under `CostModel.ones`, since the cost is a sum of constants with counts that do not depend
on the model. -/
theorem Exp.cost_le_ones (costModel : CostModel) (M : Nat) (hcostModel : costModel.AtMost M) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) (hb : Hb) : e.cost costModel .nil hb ≤ e.cost CostModel.ones .nil hb * M :=
  (e.cost_const M hb) ▸ e.cost_le_const costModel M hcostModel hb

/-- A bound `B` on the static cost under `CostModel.ones` bounds the cost under every cost model
whose constants are at most `M` by `B * M`. -/
theorem Exp.cost_le_of_ones (costModel : CostModel) (M : Nat) (hcostModel : costModel.AtMost M) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) (hb : Hb) {B : Nat} (h : e.cost CostModel.ones .nil hb ≤ B) :
    e.cost costModel .nil hb ≤ B * M :=
  Nat.le_trans (e.cost_le_ones costModel M hcostModel hb) (Nat.mul_le_mul_right M h)

end Millipede
