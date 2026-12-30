module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Shared code-slice, label-table, tick, and masked-agreement algebra

This module factors the common list-slice, label-lookup, tick-preservation, and masked state
agreement lemmas shared by loop-invariant code motion (`LicmSound`) and loop unrolling
(`UnrollStep`).

`getElem?_mid` and `isSome_getElem?_iff` index into spliced instruction lists. `labelsOf_*` and
`findLabel_*` compute label tables across appends and label renamings. `ticksOf_*` shows that
dropping non-tick instructions leaves nonzero tick traces unchanged. `MaskAgree` captures state
agreement outside a scratch slot mask, with monotonicity, transitivity, and symmetry.
-/

namespace Millipede.Backend.Opt.CodeSlice

open Millipede.Lin Millipede.Backend

/-! ## Slice indexing -/

/-- Indexing a list returns `some` exactly when the index is in bounds. -/
public theorem isSome_getElem?_iff {α : Type} {xs : List α} {i : Nat} :
    (xs[i]?).isSome = true ↔ i < xs.length :=
  ⟨fun h => by
    obtain ⟨_, hx⟩ := Option.isSome_iff_exists.mp h
    exact (List.getElem?_eq_some_iff.mp hx).1, fun h => by
    simp [List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩]⟩

/-- Indexing into the middle segment of a three-way append reads directly from `ys`. -/
public theorem getElem?_mid {α : Type} (xs ys zs : List α) {i : Nat} (h : i < ys.length) :
    (xs ++ ys ++ zs)[xs.length + i]? = ys[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

/-- In a duplicate-free concatenation `a ++ b ++ c`, no element of `b` occurs in `a`. -/
public theorem not_mem_prefix_of_nodup {α : Type} {a b c : List α} {x : α}
    (hnd : (a ++ b ++ c).Nodup) (hx : x ∈ b) : x ∉ a := by
  simp only [List.nodup_append] at hnd
  exact fun ha => hnd.1.2.2 _ ha _ hx rfl

/-! ## Label-table algebra -/

/-- The labels defined in an instruction list, in order. -/
@[expose]
public def labelsOf {L : Type} (code : List (Instr L)) : List Nat :=
  code.filterMap Backend.labelOf

/-- The empty instruction list defines no labels. -/
public theorem labelsOf_nil {L : Type} : labelsOf ([] : List (Instr L)) = [] :=
  rfl

/-- Prepending an instruction adds its label, if any, to `labelsOf`. -/
public theorem labelsOf_cons {L : Type} (i : Instr L) (xs : List (Instr L)) :
    labelsOf (i :: xs) =
      match Backend.labelOf i with
      | some l => l :: labelsOf xs
      | none => labelsOf xs := by
  cases h : Backend.labelOf i <;> simp [labelsOf, h]

/-- `labelsOf` distributes over list concatenation. -/
public theorem labelsOf_append {L : Type} (xs ys : List (Instr L)) :
    labelsOf (xs ++ ys) = labelsOf xs ++ labelsOf ys :=
  List.filterMap_append

/-- Label renaming commutes with `Backend.labelOf`. -/
public theorem labelOf_mapInstrLabels {L : Type} (f : Nat → Nat) (i : Instr L) :
    Backend.labelOf (mapInstrLabels f i) = (Backend.labelOf i).map f := by cases i <;> rfl

/-- Renaming every instruction maps `f` across `labelsOf`. -/
public theorem labelsOf_map_rename {L : Type} (f : Nat → Nat) (xs : List (Instr L)) :
    labelsOf (xs.map (mapInstrLabels f)) = (labelsOf xs).map f := by
  induction xs with
  | nil => rfl
  | cons i rest
    ih =>
    rw [List.map_cons, labelsOf_cons, labelsOf_cons, labelOf_mapInstrLabels]
    cases Backend.labelOf i <;> simp [ih]

/-- Label lookup across an appended instruction list checks `xs` before offsetting a match in
`ys`. -/
public theorem findLabel_append {L : Type} (xs ys : List (Instr L)) (l : Nat) :
    findLabel (xs ++ ys) l =
      match findLabel xs l with
      | some p => some p
      | none => (findLabel ys l).map (xs.length + ·) := by
  induction xs with
  | nil => simp [findLabel]
  | cons x xs ih =>
    rw [List.cons_append, findLabel_cons, findLabel_cons, ih]
    split
    · rfl
    · cases findLabel xs l <;>
        simp [Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- `findLabel` returns `none` on any slice containing no labels. -/
public theorem findLabel_none_of_noLabel {L : Type} {xs : List (Instr L)}
    (h : ∀ instr ∈ xs, labelOf instr = none) (l : Nat) : findLabel xs l = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [findLabel_cons, h x (.head _), ih fun y hy => h y (.tail _ hy)]

/-- `findLabel` succeeds if and only if `l` appears in `labelsOf xs`. -/
public theorem findLabel_isSome_iff {L : Type} (xs : List (Instr L)) (l : Nat) :
    (findLabel xs l).isSome ↔ l ∈ labelsOf xs := by
  induction xs with
  | nil => simp [findLabel, labelsOf]
  | cons x xs ih =>
    rw [findLabel_cons, labelsOf_cons]
    cases hx : labelOf x with
    | none => simp [← ih]
    | some l' => by_cases eq : l' = l <;> simp_all [Ne.symm]

/-- Any label found by `findLabel xs` appears in `labelsOf xs` at a valid index. -/
public theorem findLabel_mem_labelsOf {L : Type} {xs : List (Instr L)} {l pc : Nat}
    (h : findLabel xs l = some pc) : l ∈ labelsOf xs ∧ pc < xs.length :=
  let hg := Backend.findLabel_get h
  ⟨List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hg, rfl⟩,
    (List.getElem?_eq_some_iff.mp hg).1⟩

/-- Looking up a label present in `xs` within `xs ++ ys` returns the result from `xs`. -/
public theorem findLabel_append_mem {L : Type} {xs ys : List (Instr L)} {l : Nat}
    (h : l ∈ labelsOf xs) : findLabel (xs ++ ys) l = findLabel xs l := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((findLabel_isSome_iff xs l).mpr h)
  rw [findLabel_append, hp]

/-- Looking up a label absent from `xs` within `xs ++ ys` offsets the result from `ys`. -/
public theorem findLabel_append_notin {L : Type} {xs ys : List (Instr L)} {l : Nat}
    (h : l ∉ labelsOf xs) : findLabel (xs ++ ys) l = (findLabel ys l).map (xs.length + ·) := by
  have hn : findLabel xs l = none := by
    cases hf : findLabel xs l with
    | none => rfl
    | some _ => exact False.elim (h (findLabel_mem_labelsOf hf).1)
  rw [findLabel_append, hn]

/-- An injective label renaming preserves the position of every label in `body`. -/
public theorem findLabel_rename_mem {L : Type} {f : Nat → Nat} {body : List (Instr L)}
    (hInj : ((labelsOf body).map f).Nodup) {l : Nat} (hl : l ∈ labelsOf body) :
    findLabel (body.map (mapInstrLabels f)) (f l) = findLabel body l := by
  induction body with
  | nil => simp [labelsOf] at hl
  | cons i rest
    ih =>
    rw [List.map_cons, Backend.findLabel_cons, Backend.findLabel_cons, labelOf_mapInstrLabels]
    cases hi : Backend.labelOf i with
    | none =>
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
      rw [ih (by simpa [labelsOf_cons, hi] using hInj) (by simpa [labelsOf_cons, hi] using hl)]
    | some
      a =>
      simp only [labelsOf_cons, hi, List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons,
        Option.map_some, Option.some.injEq] at hInj hl ⊢
      rcases hl with rfl | hl
      · simp
      · have hne1 : f a ≠ f l := fun eq => hInj.1 ⟨l, hl, eq.symm⟩
        have hne2 : a ≠ l := fun eq => hne1 (congrArg f eq)
        simp [hne1, hne2, ih hInj.2 hl]

/-! ## Nonzero tick preservation -/

/-- `Opt.ticksOf` distributes over list `cons`. -/
public theorem ticksOf_cons (x : Instr Nat) (xs : List (Instr Nat)) :
    Opt.ticksOf (x :: xs) = Opt.ticksOf [x] ++ Opt.ticksOf xs := by
  rw [← List.singleton_append, Opt.ticksOf, List.filterMap_append]
  rfl

/-- `Opt.ticksOf` distributes over list append. -/
public theorem ticksOf_append (xs ys : List (Instr Nat)) :
    Opt.ticksOf (xs ++ ys) = Opt.ticksOf xs ++ Opt.ticksOf ys :=
  List.filterMap_append

/-- Prepending a non-`tick` instruction leaves `Opt.ticksOf` unchanged. -/
public theorem ticksOf_cons_nonTick {x : Instr Nat} (h : ∀ n, x ≠ .tick n) (xs : List (Instr Nat)) :
    Opt.ticksOf (x :: xs) = Opt.ticksOf xs := by
  cases x with
  | tick n => exact absurd rfl (h n)
  | _ => rfl

/-- A list containing no `tick` instructions has empty `Opt.ticksOf`. -/
public theorem ticksOf_eq_nil_of_nonTick {xs : List (Instr Nat)} (h : ∀ i ∈ xs, ∀ n, i ≠ .tick n) :
    Opt.ticksOf xs = [] := by
  induction xs with
  | nil => rfl
  | cons x _ ih => rw [ticksOf_cons_nonTick (h x (.head _)), ih fun y hy => h y (.tail _ hy)]

/-! ## Masked state agreement and non-jump stepping -/

/-- Two states agree on memory, world, cost, call count, and all slots outside `mask`. All fields
are proofs. -/
public structure MaskAgree (width : Nat) (mask : List Nat) (s₁ s₂ : State Nat width) : Prop where
  /-- valuations match on every slot outside `mask` -/
  vals : ∀ x, x ∉ mask → s₁.vals x = s₂.vals x
  /-- memory contents match -/
  mem : s₁.mem = s₂.mem
  /-- external world state matches -/
  world : s₁.world = s₂.world
  /-- accumulated tick cost matches -/
  cost : s₁.cost = s₂.cost
  /-- recorded call count matches -/
  calls : s₁.calls = s₂.calls

/-- Enlarging the ignored slot mask preserves `MaskAgree`. -/
public theorem MaskAgree.mono {width : Nat} {m₁ m₂ : List Nat} {s₁ s₂ : State Nat width}
    (sub : ∀ x, x ∈ m₁ → x ∈ m₂) (h : MaskAgree width m₁ s₁ s₂) : MaskAgree width m₂ s₁ s₂ :=
  ⟨fun x hx => h.vals x fun hx1 => hx (sub x hx1), h.mem, h.world, h.cost, h.calls⟩

/-- `MaskAgree` is transitive for a fixed mask. -/
public theorem MaskAgree.trans {width : Nat} {mask : List Nat} {a b c : State Nat width}
    (h1 : MaskAgree width mask a b) (h2 : MaskAgree width mask b c) : MaskAgree width mask a c :=
  ⟨fun x hx => (h1.vals x hx).trans (h2.vals x hx), h1.mem.trans h2.mem, h1.world.trans h2.world,
    h1.cost.trans h2.cost, h1.calls.trans h2.calls⟩

/-- `MaskAgree` is symmetric for a fixed mask. -/
public theorem MaskAgree.symm {width : Nat} {mask : List Nat} {a b : State Nat width}
    (h : MaskAgree width mask a b) : MaskAgree width mask b a :=
  ⟨fun x hx => (h.vals x hx).symm, h.mem.symm, h.world.symm, h.cost.symm, h.calls.symm⟩

/-- Stepping any instruction with no `jumpTarget` advances `pc` by one. -/
public theorem step_nonJump_of {width : Nat} (run : Opt.StepRun width)
    (hnj : Opt.jumpTarget run.instr = none) : run.next.pc = run.state.pc + 1 := by
  cases Opt.step_pc_branch run with
  | fall hpc _ => exact hpc
  | jump _ ht _ _ =>
    rw [hnj] at ht
    cases ht

end Millipede.Backend.Opt.CodeSlice
