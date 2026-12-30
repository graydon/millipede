module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt
public import Millipede.Compile.LinTicks

/-!
# Shared code-slice, label-table, region-relocation, tick, and masked-agreement algebra

This module factors the common list-slice, label-lookup, three-region CFG relocation,
tick-preservation, successor, and masked state agreement lemmas shared by loop-invariant code
motion in `LicmSound` and loop unrolling in `Unroll` and `UnrollStep`.

`getElem?_mid` and `isSome_getElem?_iff` index into spliced instruction lists. `labelsOf_*` and
`findLabel_*` compute label tables across appends and label renamings. `RegionLayout` packages a
three-region replacement `pre ++ mid ++ post` → `pre ++ mid' ++ post` with shared slice indexing,
outer-label relocation (`findLabel_outer`), full three-region label classification
(`findLabel_cases`), and `nodup_splice`. `ticksOf_*` shows that dropping non-tick instructions
leaves nonzero tick traces unchanged. `MaskAgree` captures state agreement outside a scratch slot
mask, with reflexivity, monotonicity, transitivity, and symmetry.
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
private theorem labelOf_mapInstrLabels {L : Type} (f : Nat → Nat) (i : Instr L) :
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

/-! ## Masked state agreement -/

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

/-- `MaskAgree` is reflexive for any mask. -/
public theorem MaskAgree.refl (width : Nat) (mask : List Nat) (s : State Nat width) :
    MaskAgree width mask s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- `MaskAgree` is symmetric for a fixed mask. -/
public theorem MaskAgree.symm {width : Nat} {mask : List Nat} {a b : State Nat width}
    (h : MaskAgree width mask a b) : MaskAgree width mask b a :=
  ⟨fun x hx => (h.vals x hx).symm, h.mem.symm, h.world.symm, h.cost.symm, h.calls.symm⟩

/-! ## Three-region CFG relocation algebra -/

/-- A three-region code replacement splicing `mid'` in place of `mid` between unchanged `pre` and
`post`. This is data. -/
public structure RegionLayout where
  /-- unchanged prefix before the transformed region -/
  pre : List (Instr Nat)
  /-- original middle region -/
  mid : List (Instr Nat)
  /-- replacement middle region -/
  mid' : List (Instr Nat)
  /-- unchanged suffix after the transformed region -/
  post : List (Instr Nat)

/-- The original code `r.pre ++ r.mid ++ r.post`. -/
@[expose]
public def RegionLayout.oldCode (r : RegionLayout) : List (Instr Nat) :=
  r.pre ++ r.mid ++ r.post

/-- The transformed code `r.pre ++ r.mid' ++ r.post`. -/
@[expose]
public def RegionLayout.newCode (r : RegionLayout) : List (Instr Nat) :=
  r.pre ++ r.mid' ++ r.post

/-- Indexing inside `r.pre` reads from `r.pre` in `r.oldCode`. -/
public theorem RegionLayout.get_pre_old (r : RegionLayout) {pc : Nat} (h : pc < r.pre.length) :
    r.oldCode[pc]? = r.pre[pc]? := by
  rw [RegionLayout.oldCode, List.append_assoc, List.getElem?_append_left h]

/-- Indexing inside `r.pre` reads from `r.pre` in `r.newCode`. -/
public theorem RegionLayout.get_pre_new (r : RegionLayout) {pc : Nat} (h : pc < r.pre.length) :
    r.newCode[pc]? = r.pre[pc]? := by
  rw [RegionLayout.newCode, List.append_assoc, List.getElem?_append_left h]

/-- `r.newCode` and `r.oldCode` agree at every index in `r.pre`. -/
public theorem RegionLayout.get_pre_eq (r : RegionLayout) {pc : Nat} (h : pc < r.pre.length) :
    r.newCode[pc]? = r.oldCode[pc]? :=
  (r.get_pre_new h).trans (r.get_pre_old h).symm

/-- Indexing inside `r.mid` reads directly from `r.mid` in `r.oldCode`. -/
public theorem RegionLayout.get_mid (r : RegionLayout) {i : Nat} (h : i < r.mid.length) :
    r.oldCode[r.pre.length + i]? = r.mid[i]? :=
  getElem?_mid r.pre r.mid r.post h

/-- Indexing inside `r.mid'` reads directly from `r.mid'` in `r.newCode`. -/
public theorem RegionLayout.get_mid' (r : RegionLayout) {i : Nat} (h : i < r.mid'.length) :
    r.newCode[r.pre.length + i]? = r.mid'[i]? :=
  getElem?_mid r.pre r.mid' r.post h

/-- Indexing at offset `d` in `r.post` reads directly from `r.post` in `r.oldCode`. -/
public theorem RegionLayout.get_post_old (r : RegionLayout) (d : Nat) :
    r.oldCode[r.pre.length + r.mid.length + d]? = r.post[d]? := by
  rw [RegionLayout.oldCode, List.getElem?_append_right (by simp [List.length_append])]
  simp [List.length_append]

/-- Indexing at offset `d` in `r.post` reads directly from `r.post` in `r.newCode`. -/
public theorem RegionLayout.get_post_new (r : RegionLayout) (d : Nat) :
    r.newCode[r.pre.length + r.mid'.length + d]? = r.post[d]? := by
  rw [RegionLayout.newCode, List.getElem?_append_right (by simp [List.length_append])]
  simp [List.length_append]

/-- When `r.mid'` and `r.mid` have equal length, `r.newCode` and `r.oldCode` agree at every index
in `r.post`. -/
public theorem RegionLayout.get_post_sameLen (r : RegionLayout)
    (hLen : r.mid'.length = r.mid.length) {pc : Nat} (h : r.pre.length + r.mid.length ≤ pc) :
    r.newCode[pc]? = r.oldCode[pc]? := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [r.get_post_old d, ← hLen, r.get_post_new d]

/-- Any instruction fetched from `r.oldCode` outside `r.mid` belongs to `r.pre ++ r.post`. -/
public theorem RegionLayout.mem_outer_of_outside (r : RegionLayout) {pc : Nat} {instr : Instr Nat}
    (h : r.oldCode[pc]? = some instr)
    (hOut : ¬(r.pre.length ≤ pc ∧ pc < r.pre.length + r.mid.length)) : instr ∈ r.pre ++ r.post := by
  rcases Nat.lt_or_ge pc r.pre.length with hlt | hge
  · rw [r.get_pre_old hlt] at h
    exact List.mem_append_left _ (List.mem_of_getElem? h)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r.pre.length + r.mid.length ≤ pc by omega)
    rw [r.get_post_old d] at h
    exact List.mem_append_right _ (List.mem_of_getElem? h)

/-- Splicing a duplicate-free fresh list `d` in place of `b` preserves `Nodup`. -/
public theorem nodup_splice {α : Type} {a b c d : List α} (hOld : (a ++ b ++ c).Nodup)
    (hD : d.Nodup) (hFresh : ∀ x ∈ d, x ∉ a ++ b ++ c) : (a ++ d ++ c).Nodup := by
  simp only [List.nodup_append] at hOld ⊢
  refine
    ⟨⟨hOld.1.1, hD, fun x hxa y hxd heq => hFresh y hxd (by simp [← heq, hxa])⟩, hOld.2.1,
      fun x hxad y hxc heq => ?_⟩
  subst heq
  rcases List.mem_append.mp hxad with hxa | hxd
  · exact hOld.2.2 x (List.mem_append_left b hxa) x hxc rfl
  · exact hFresh x hxd (by simp [hxc])

/-- Classification of an outer label occurring outside `r.mid` and `r.mid'`. This is proof-only
evidence. -/
public inductive OuterLabelLoc (r : RegionLayout) (l oldPc : Nat) : Prop where
  /-- `l` occurs in `r.pre` at index `oldPc` in both codes -/
  | inPre (lt : oldPc < r.pre.length) (newFind : findLabel r.newCode l = some oldPc)
  /-- `l` occurs in `r.post` at offset `d`, shifted by `r.mid'.length` in `r.newCode` -/
  |
  inPost (d : Nat) (oldEq : oldPc = r.pre.length + r.mid.length + d)
    (newFind : findLabel r.newCode l = some (r.pre.length + r.mid'.length + d))

/-- Any label resolved in `r.oldCode` that occurs in neither `r.mid` nor `r.mid'` lies either in
`r.pre` at the same index or in `r.post` shifted by `r.mid'.length`. -/
public theorem RegionLayout.findLabel_outer (r : RegionLayout) {l oldPc : Nat}
    (hOld : findLabel r.oldCode l = some oldPc) (hNotMid : l ∉ labelsOf r.mid)
    (hNotMid' : l ∉ labelsOf r.mid') : OuterLabelLoc r l oldPc := by
  by_cases hpre : l ∈ labelsOf r.pre
  · rw [RegionLayout.oldCode, List.append_assoc, findLabel_append_mem hpre] at hOld
    exact
      .inPre (findLabel_mem_labelsOf hOld).2
        (by rw [RegionLayout.newCode, List.append_assoc, findLabel_append_mem hpre, hOld])
  · have hNot1 : l ∉ labelsOf (r.pre ++ r.mid) := by simp [labelsOf_append, hpre, hNotMid]
    rw [RegionLayout.oldCode, findLabel_append_notin hNot1] at hOld
    obtain ⟨d, hd, hpcEq⟩ := Option.map_eq_some_iff.mp hOld
    exact
      .inPost d (by simpa [List.length_append] using hpcEq.symm)
        (by
          rw [RegionLayout.newCode,
            findLabel_append_notin (by simp [labelsOf_append, hpre, hNotMid']), hd]
          simp [List.length_append])

/-- Full three-region classification of label `l` when `r.mid'` relocates `r.mid`'s labels by
`reloc`. This is proof-only evidence. -/
public inductive RegionLabelLoc (r : RegionLayout) (reloc : Nat → Nat) (l : Nat) : Prop where
  /-- `l` occurs in `r.pre` at index `p` in both codes -/
  |
  inPre (p : Nat) (lt : p < r.pre.length) (old : findLabel r.oldCode l = some p)
    (new : findLabel r.newCode l = some p)
  /-- `l` occurs in `r.mid` at offset `j`, mapped to `reloc j` in `r.mid'` -/
  |
  inMid (j : Nat) (lt : j < r.mid.length) (old : findLabel r.oldCode l = some (r.pre.length + j))
    (new : findLabel r.newCode l = some (r.pre.length + reloc j))
  /-- `l` occurs in `r.post` at offset `d`, shifted by `r.mid'.length` in `r.newCode` -/
  |
  inPost (d : Nat) (old : findLabel r.oldCode l = some (r.pre.length + r.mid.length + d))
    (new : findLabel r.newCode l = some (r.pre.length + r.mid'.length + d))
  /-- `l` does not occur in either code -/
  | absent (old : findLabel r.oldCode l = none) (new : findLabel r.newCode l = none)

/-- Classify where label `l` sits in `r.oldCode` and `r.newCode` when `r.mid'` relocates `r.mid`'s
labels by `reloc`. -/
public theorem RegionLayout.findLabel_cases (r : RegionLayout) {reloc : Nat → Nat}
    (hMid : ∀ l, findLabel r.mid' l = (findLabel r.mid l).map reloc) (l : Nat) :
    RegionLabelLoc r reloc l := by
  have h1 :
    findLabel r.oldCode l =
      match findLabel r.pre l with
      | some p => some p
      | none => (findLabel (r.mid ++ r.post) l).map (r.pre.length + ·) := by
    rw [RegionLayout.oldCode, List.append_assoc, findLabel_append]
  have h2 :
    findLabel r.newCode l =
      match findLabel r.pre l with
      | some p => some p
      | none => (findLabel (r.mid' ++ r.post) l).map (r.pre.length + ·) := by
    rw [RegionLayout.newCode, List.append_assoc, findLabel_append]
  cases hPre : findLabel r.pre l with
  | some p =>
    rw [hPre] at h1 h2
    exact .inPre p (findLabel_mem_labelsOf hPre).2 h1 h2
  | none =>
    rw [hPre, findLabel_append] at h1
    rw [hPre, findLabel_append, hMid l] at h2
    cases hM : findLabel r.mid l with
    | some j =>
      rw [hM] at h1 h2
      exact .inMid j (findLabel_mem_labelsOf hM).2 (by simpa using h1) (by simpa using h2)
    | none =>
      rw [hM] at h1 h2
      cases hPost : findLabel r.post l with
      | none =>
        simp [hPost] at h1 h2
        exact .absent h1 h2
      | some d =>
        simp only [hPost, Option.map_none, Option.map_some] at h1 h2
        exact .inPost d (by rw [h1, Nat.add_assoc]) (by rw [h2, Nat.add_assoc])

/-! ## Successor helpers for `Lin.Ranked` -/

/-- A successor edge that is not a non-`jmp` fallthrough must be a jump to a label. -/
public theorem succ_jump_of_not_fall {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {q : Nat} (hq : q ∈ instr.succs code pc) (hnf : ¬(q = pc + 1 ∧ ∀ l, instr ≠ .jmp l)) :
    ∃ l, Opt.jumpTarget instr = some l ∧ findLabel code l = some q := by
  cases instr <;> simp only [Instr.succs, Option.mem_toList, List.mem_cons, List.not_mem_nil] at hq
  case jmp l => exact ⟨l, rfl, hq⟩
  case jnz _ l | jcmp _ _ _ l =>
    exact hq.elim (fun e => absurd ⟨e, by simp⟩ hnf) fun hf => ⟨l, rfl, hf⟩
  all_goals exact hq.elim (fun e => absurd ⟨e, by simp⟩ hnf) False.elim

/-- Fallthrough succession does not depend on the code list or index when `instr` is not `jmp`. -/
public theorem succ_fall_through {code code' : List (Instr Nat)} {pc pc' : Nat} {instr : Instr Nat}
    (h : pc' + 1 ∈ instr.succs code' pc') (hnotJmp : ∀ l, instr ≠ .jmp l) :
    pc + 1 ∈ instr.succs code pc := by
  cases instr with
  | jmp l => exact absurd rfl (hnotJmp l)
  | ret => simp [Instr.succs] at h
  | _ => simp [Instr.succs]

/-- A resolved `Opt.jumpTarget` belongs to `instr.succs`. -/
public theorem succs_of_jumpTarget {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {l q : Nat} (hl : Opt.jumpTarget instr = some l) (hf : findLabel code l = some q) :
    q ∈ instr.succs code pc := by cases instr <;> cases hl <;> simp [Instr.succs, hf]

end Millipede.Backend.Opt.CodeSlice
