module

public import Millipede.Compile.LowerInv
public import Millipede.Compile.Certified
public import Millipede.Meta.Sem

@[expose] public section

/-!
# Lawfulness of derived building blocks

`Exp.Lawful` asks every lens, constructor and split of a term to agree with the byte layout. Each
building block that `deriving Data` and `mp def` produce carries its law as a certificate, so a
certified block is lawful (`Lens.lawful_of_law` and its siblings). `Exp.lawful_of_certified` turns the check
`Exp.certified`, which the compiler runs, into `Exp.Lawful`.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig}

/-! ## Certified building blocks are lawful -/

theorem _root_.Millipede.Lens.lawful_of_law {s t : Ty} (l : Lens s t) (h : l.law.isSome = true)
    (ha : l.aligned = true) : l.Lawful := by
  match hl : l.law, h with
  | some ⟨h⟩, _ => exact ⟨h.1, l.aligned_spec ha⟩

theorem _root_.Millipede.Ctor.lawful_of_law {ps : List Ty} {t : Ty} (c : Ctor ps t)
    (h : c.law.isSome = true) : c.Lawful := by
  match hl : c.law, h with
  | some ⟨h⟩, _ => exact h

theorem _root_.Millipede.Split.lawful_of_law {t p q : Ty} (sp : Split t p q)
    (h : sp.law.isSome = true) : sp.Lawful := by
  match hl : sp.law, h with
  | some ⟨h⟩, _ => exact h

theorem _root_.Millipede.Place.lawful_of_certified {varTypes : List Ty} :
    {t : Ty} → (p : Place varTypes t) → p.certified = true → p.Lawful
  | _, .var _, _ => trivial
  | _, .field p l, h => by
    simp only [Place.certified, Bool.and_eq_true] at h
    exact ⟨p.lawful_of_certified h.1.1, l.lawful_of_law h.1.2 h.2⟩
  | _, .index (dflt := _) p _, h => p.lawful_of_certified h
  | _, .slot (dflt := _) p _, h => p.lawful_of_certified h
  | _, .range p _ _, h => p.lawful_of_certified h
  | _, .pair2 (dflt := _) p _ _, h => p.lawful_of_certified h
  | _, .rangeS _ _ _, _ => trivial
  | _, .pair2S (dflt := _) _ _ _, _ => trivial

theorem _root_.Millipede.RArgs.lawful_of_certified {varTypes : List Ty} :
    {ps os : List Ty} → (as : RArgs varTypes ps os) → as.certified = true → as.Lawful
  | _, _, .nil, _ => trivial
  | _, _, .own _ as, h => as.lawful_of_certified h
  | _, _, .shr p as, h => by
    simp only [RArgs.certified, Bool.and_eq_true] at h
    exact ⟨p.lawful_of_certified h.1, as.lawful_of_certified h.2⟩
  | _, _, .mut p as, h => by
    simp only [RArgs.certified, Bool.and_eq_true] at h
    exact ⟨p.lawful_of_certified h.1, as.lawful_of_certified h.2⟩

theorem _root_.Millipede.EArgs.lawful_of_certified {varTypes : List Ty} {ps : List ExtParam}
    (as : EArgs varTypes ps) (h : as.certified = true) : as.Lawful := by
  induction as with
  | nil => trivial
  | word _ _ ih | bufOut _ ih => exact ih h
  | bufIn b _ ih =>
    cases b with
    | const => exact ih h
    | slice a _ _ =>
      simp only [EArgs.certified, Bool.and_eq_true] at h
      exact ⟨a.lawful_of_certified h.1, ih h.2⟩
  | sliceOut a _ _ _ ih =>
    simp only [EArgs.certified, Bool.and_eq_true] at h
    exact ⟨a.lawful_of_certified h.1, ih h.2⟩
  | wordOut p _ ih =>
    simp only [EArgs.certified, Bool.and_eq_true] at h
    exact ⟨p.lawful_of_certified h.1, ih h.2⟩

/-- A certified term is lawful. -/
theorem _root_.Millipede.Exp.lawful_of_certified {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (h : e.certified = true) : e.Lawful := by
  induction e with
  | call => trivial
  | callRef _ args _ ih =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨args.lawful_of_certified h.1, ih h.2⟩
  | atom => trivial
  | prim => trivial
  | ok => trivial
  | err => trivial
  | ext _ args => exact args.lawful_of_certified h
  | extMut _ args _ ih =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨args.lawful_of_certified h.1, ih h.2⟩
  | callB _ body _ ih => exact ih h
  | mk c _ => exact c.lawful_of_law h
  | read p => exact p.lawful_of_certified h
  | guard g =>
    cases g with
    | valid p _ => exact p.lawful_of_certified h
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | assign p _ _ ih | put p _ _ _ ih | take p _ _ ih =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨p.lawful_of_certified h.1, ih h.2⟩
  | case _ sp _ _ ihP ihQ =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨sp.lawful_of_law h.1.1, ihP h.1.2, ihQ h.2⟩
  | borrowShr p _ _ ihb ihk | borrowMut p _ _ ihb ihk | borrowMut2 p _ _ ihb ihk =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨p.lawful_of_certified h.1.1, ihb h.1.2, ihk h.2⟩
  | callRefB _ _ _ args _ ihb ihk =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨args.lawful_of_certified h.1.1, ihb h.1.2, ihk h.2⟩
  | loop _ _ _ _ _ _ ihc ihb ihk =>
    simp only [Exp.certified, Bool.and_eq_true] at h
    exact ⟨ihc h.1.1, ihb h.1.2, ihk h.2⟩

end Millipede.Flat
