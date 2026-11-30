module

public import Millipede.Core.Place

@[expose] public section

/-!
# Well-formed values

A value is well formed when `Data.wf` holds of it. Every value of a scalar type other than a size
is well formed, a size under `Data.word` is well formed when it is at most `Word.max`, and a
struct, sum, array, `Slots` value or `Result` is well formed when each of its components is. An
environment is well formed when each of its values is, which is `Env.wf`.

The lemmas here say that reading a variable, an atom whose literal is well formed, or a loop's
carried variables gives a well-formed value, and that storing well-formed values keeps an
environment well formed.

## Theorem map

`Env.wf_get` and `Env.wf_set` say that reading a variable and storing a well-formed value keep an
environment well formed. The per-type lemmas such as `Data.wf_u64`, `Data.wf_pair`,
`Data.wf_slots` and `Data.wf_vector_set` unfold `Data.wf` for one type each. `DenoteWf.lean`
cites them in the proof of `Exp.denote_wf`.
-/

namespace Millipede

/-! ## Scalars and composites -/

@[simp] theorem Data.wf_u64 (x : UInt64) : Data.wf x := trivial
@[simp] theorem Data.wf_u8 (x : UInt8) : Data.wf x := trivial
@[simp] theorem Data.wf_bool (x : Bool) : Data.wf x := trivial
@[simp] theorem Data.wf_unit (x : Unit) : Data.wf x := trivial

@[simp] theorem Data.wf_pair {α β : Type} [Data α] [Data β] (x : α) (y : β) :
    Data.wf (x, y) ↔ Data.wf x ∧ Data.wf y := by
  show Data.wf x ∧ Data.wf y ∧ True ↔ _; simp

@[simp] theorem Data.wf_none {α : Type} [Data α] : Data.wf (none : Option α) := by
  show (∀ _, _ → _) ∧ (∀ _, _ → _) ∧ True; simp [Data.wf_unit]

@[simp] theorem Data.wf_some {α : Type} [Data α] (x : α) : Data.wf (some x) ↔ Data.wf x := by
  show (∀ _, _ → _) ∧ (∀ _, _ → _) ∧ True ↔ _; simp

@[simp] theorem Data.wf_ok {ε α : Type} [Data ε] [Data α] (a : α) :
    Data.wf (Except.ok a : Except ε α) ↔ Data.wf a := Iff.rfl

@[simp] theorem Data.wf_error {ε α : Type} [Data ε] [Data α] (e : ε) :
    Data.wf (Except.error e : Except ε α) ↔ Data.wf e := Iff.rfl

theorem Data.wf_vector {α : Type} [Data α] {n : Nat} (v : Vector α n) :
    Data.wf v ↔ ∀ i (h : i < n), Data.wf v[i] := Iff.rfl

theorem Data.wf_slots {α : Type} [Data α] {n : Nat} (s : Slots α n) :
    Data.wf s ↔ ∀ i (h : i < n), ∀ x, s.cells[i] = some x → Data.wf x := Iff.rfl

/-- Writing a well-formed element into a well-formed array keeps it well formed. -/
theorem Data.wf_vector_set {α : Type} [Data α] {n : Nat} {v : Vector α n} (hv : Data.wf v)
    (i : Nat) (h : i < n) {x : α} (hx : Data.wf x) : Data.wf (v.set i x h) := by
  intro j hj
  rw [Vector.getElem_set]
  split
  · exact hx
  · exact hv j hj

/-! ## Environments -/

/-- Every value of the environment is well formed. -/
def Env.wf : {varTypes : List Ty} → Env varTypes → Prop
  | _, .nil => True
  | _, .cons v env => Data.wf v ∧ env.wf

@[simp] theorem Env.wf_nil : (Env.nil).wf := trivial
@[simp] theorem Env.wf_cons {t : Ty} {varTypes : List Ty} (v : t.carrier) (env : Env varTypes) :
    (Env.cons v env).wf ↔ Data.wf v ∧ env.wf := Iff.rfl

/-- A variable of a well-formed environment is well formed. -/
theorem Env.wf_get {t : Ty} : {varTypes : List Ty} → {env : Env varTypes} → env.wf → (m : Mem t varTypes) →
    Data.wf (env.get m)
  | _, .cons _ _, h, .here => h.1
  | _, .cons _ _, h, .there m => Env.wf_get h.2 m

/-- Storing a well-formed value keeps an environment well formed. -/
theorem Env.wf_set {t : Ty} : {varTypes : List Ty} → {env : Env varTypes} → env.wf → (m : Mem t varTypes) →
    {v : t.carrier} → Data.wf v → (env.set m v).wf
  | _, .cons _ _, h, .here, _, hv => ⟨hv, h.2⟩
  | _, .cons _ _, h, .there m, _, hv => ⟨h.1, Env.wf_set h.2 m hv⟩

/-! ## Atoms -/

/-- The atom's literal, if it has one, is well formed. -/
def Atom.litWf {varTypes : List Ty} {t : Ty} : Atom varTypes t → Prop
  | .var _ => True
  | .lit v => Data.wf v

/-- Every literal among the arguments is well formed. -/
def Args.litWf {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → Prop
  | _, .nil => True
  | _, .cons a as => a.litWf ∧ as.litWf

theorem Atom.wf_denote {varTypes : List Ty} {t : Ty} {env : Env varTypes} (h : env.wf) :
    (a : Atom varTypes t) → a.litWf → Data.wf (a.denote env)
  | .var m, _ => Env.wf_get h m
  | .lit _, hl => hl

theorem Args.wf_denote {varTypes : List Ty} {env : Env varTypes} (h : env.wf) :
    {ps : List Ty} → (as : Args varTypes ps) → as.litWf → (as.denote env).wf
  | _, .nil, _ => trivial
  | _, .cons a as, hl => ⟨a.wf_denote h hl.1, Args.wf_denote h as hl.2⟩

/-! ## Loop-carried variables -/

theorem Carry.wf_get {varTypes : List Ty} {env : Env varTypes} (h : env.wf) :
    {ts : List Ty} → (cs : Carry varTypes ts) → Data.wf (cs.get env)
  | _, .nil => trivial
  | _, .cons m cs => (Data.wf_pair _ _).2 ⟨Env.wf_get h m, Carry.wf_get h cs⟩

theorem Carry.wf_set {varTypes : List Ty} :
    {ts : List Ty} → (cs : Carry varTypes ts) → {env : Env varTypes} → env.wf → {vs : (Ty.tup ts).carrier} →
    Data.wf vs → (cs.set env vs).wf
  | _, .nil, _, h, _, _ => h
  | _, .cons m cs, _, h, _, hv =>
    Carry.wf_set cs (Env.wf_set h m ((Data.wf_pair _ _).1 hv).1) ((Data.wf_pair _ _).1 hv).2

end Millipede
