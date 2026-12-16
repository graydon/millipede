module

public import Millipede.Compile.Lower
public import Millipede.Core.LayoutProofs
import Millipede.Meta.ProofTactics

/-!
# Lowering only allocates

`lowerExp_grows` says that lowering a term never takes back a slot or data-block bytes that were
in use before it: the first free slot, the top of the data block and its size only grow. A
term's code therefore writes only slots and bytes that no variable bound before it occupies.
Each helper of `lower` is shown to grow the allocation, `Grows`, and the combinators of the
monad keep it.
-/

@[expose] public section

namespace Millipede.Lower

/-- The allocation state `after` has given back nothing that `before` had in use. -/
structure Alloc.Grows (before after : Alloc) : Prop where
  /-- the first free slot only grows -/
  slots : before.nextSlot ≤ after.nextSlot
  /-- the top of the data block only grows -/
  top : before.dataTop ≤ after.dataTop
  /-- the size of the data block only grows -/
  size : before.dataMax ≤ after.dataMax
  /-- the top of the data block stays within its size -/
  fit : before.dataTop ≤ before.dataMax → after.dataTop ≤ after.dataMax
  /-- the alignment of the data block only grows -/
  align : before.dataAlign ≤ after.dataAlign
  /-- the iterations of the word loops only grow -/
  work : before.work ≤ after.work

/-- A lowering step grows the allocation state whenever it succeeds. -/
def Grows {α : Type} (m : M α) : Prop :=
  ∀ before result after, m before = .ok (result, after) → Alloc.Grows before after

theorem Alloc.Grows.refl (a : Alloc) : Alloc.Grows a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩

/-- Taking `k` more slots grows the allocation state. -/
theorem Alloc.Grows.bump (a : Alloc) (k : Nat) : Alloc.Grows a { a with nextSlot := a.nextSlot + k } :=
  ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩

theorem Alloc.Grows.trans {a b c : Alloc} (h : Alloc.Grows a b) (h' : Alloc.Grows b c) :
    Alloc.Grows a c :=
  ⟨Nat.le_trans h.slots h'.slots, Nat.le_trans h.top h'.top, Nat.le_trans h.size h'.size,
    fun fit => h'.fit (h.fit fit), Nat.le_trans h.align h'.align, Nat.le_trans h.work h'.work⟩

theorem grows_pure {α : Type} (x : α) : Grows (pure x : M α) := by
  intro _ _ _ h; simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ Alloc.Grows.refl _

theorem grows_bind {α β : Type} {m : M α} {f : α → M β} (hm : Grows m) (hf : ∀ x, Grows (f x)) :
    Grows (m >>= f) := fun before result after h => by
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next x mid heq => exact (hm _ _ _ heq).trans (hf _ _ _ _ h)

theorem grows_refuse {α : Type} (msg : String) : Grows (refuse msg : M α) := fun _ _ _ h => by
  simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

theorem grows_freshSlot : Grows freshSlot := fun _ _ _ h => by
  simp only [freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ Alloc.Grows.bump _ 1

/-- Counting more iterations of word loops changes only that count. -/
theorem addWork_ok {n : Nat} {a a' : Alloc} {u : Unit} :
    addWork n a = .ok (u, a') ↔ a' = { a with work := a.work + n } := by
  simp [addWork, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    eq_comm]

theorem grows_addWork (n : Nat) : Grows (addWork n) := fun _ _ _ h => by
  rw [addWork_ok.1 h]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_add_right _ _⟩

theorem grows_allocData (width : Core.Width) (ty : Core.Ty) : Grows (allocData width ty) := by
  intro before result after h
  simp only [allocData, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨Nat.le_refl _, ?_, Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _,
    Nat.le_max_left _ _, Nat.le_refl _⟩
  have := Core.Layout.roundUp_ge before.dataTop (max 1 (Core.Ty.align width ty)) (by omega)
  show before.dataTop ≤ _ + _
  omega

/-- `withinScope` runs a step and gives back the data-block bytes it allocated. -/
theorem withinScope_ok {α : Type} {m : M α} {a a' : Alloc} {r : α}
    (h : withinScope m a = .ok (r, a')) :
    ∃ a₁, m a = .ok (r, a₁) ∧ a' = { a₁ with dataTop := a.dataTop } := by
  simp only [withinScope, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet] at h
  split at h <;> cases h
  exact ⟨_, ‹_›, rfl⟩

theorem grows_withinScope {α : Type} {m : M α} (hm : Grows m) : Grows (withinScope m) := by
  intro before result after h
  obtain ⟨a₁, ok, rfl⟩ := withinScope_ok h
  have g := hm _ _ _ ok
  exact ⟨g.1, Nat.le_refl _, g.3, fun fit => Nat.le_trans fit g.3, g.align, g.work⟩

theorem grows_mapM {α β : Type} {f : α → M β} (hf : ∀ x, Grows (f x)) :
    (xs : List α) → Grows (xs.mapM f)
  | [] => by simpa [List.mapM_nil] using grows_pure ([] : List β)
  | x :: xs => by
    rw [List.mapM_cons]
    exact grows_bind (hf x) fun _ => grows_bind (grows_mapM hf xs) fun _ => grows_pure _

-- `grows`, which takes a goal `Grows m` apart with the lemmas above and below, is defined with
-- the other tactics of the proofs in Millipede/Meta/ProofTactics.lean
theorem grows_copy (width : Core.Width) (ty : Core.Ty) (src : Src) (dest : Dest) :
    Grows (copy width ty src dest) := by unfold copy; grows
theorem grows_atomSrc (scope : Scope) (a : Core.Atom) : Grows (atomSrc scope a) := by
  unfold atomSrc; grows
theorem grows_homeFor (width : Core.Width) (ty : Core.Ty) (borrowed : Bool) :
    Grows (homeFor width ty borrowed) := by unfold homeFor; grows
theorem grows_homeDest (ty : Core.Ty) (home : Home) : Grows (homeDest ty home) := by
  unfold homeDest; grows
theorem grows_atomOperand (scope : Scope) (a : Core.Atom) : Grows (atomOperand scope a) := by
  unfold atomOperand; grows
theorem grows_toDest (width : Core.Width) (ty : Core.Ty) (dest : Dest) (make : Nat → Flat.Stmt) :
    Grows (toDest width ty dest make) := by unfold toDest; grows
theorem grows_resolvePlace (scope : Scope) : (p : Core.Place) → Grows (resolvePlace scope p)
  | .var idx => by simp only [resolvePlace]; grows
  | .field base _ | .index base _ | .deref base => by
    simp only [resolvePlace]; have := grows_resolvePlace scope base; grows
theorem grows_argsWords (scope : Scope) (cCall : Bool) :
    (classes : List ParamClass) → (args : List Core.Atom) → Grows (argsWords scope cCall classes args)
  | c :: cs, a :: as => by
    simp only [argsWords]; have := grows_argsWords scope cCall cs as; grows
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [argsWords]; grows
mutual
/-- Lowering a term grows the allocation state. The proof follows `lowerExp`'s recursion and
takes each case apart with `grows`, with the induction hypotheses for the parts. -/
theorem lowerExp_grows : (e : Core.Exp) → (scope : Scope) → (dest : Dest) →
    Grows (lowerExp scope e dest)
  | .atom _, _, _ | .bin .., _, _ | .checked .., _, _ | .un .., _, _ | .read _, _, _
  | .borrow .., _, _ | .borrow2 .., _, _ | .slice .., _, _ | .len _, _, _ | .mk .., _, _
  | .ctor .., _, _ | .call .., _, _ | .brk, _, _ | .cont, _, _ | .ret _, _, _ => by
    dsimp only [lowerExp]; grows
  | .letIn _ a b, _, _ | .seq a b, _, _ | .ite _ a b, _, _ => by
    have := lowerExp_grows a; have := lowerExp_grows b; dsimp only [lowerExp]; grows
  | .assign _ e, _, _ | .loop _ _ _ _ e, _, _ => by
    have := lowerExp_grows e; dsimp only [lowerExp]; grows
  | .matchEnum _ arms, _, _ => by
    have := lowerArms_grows arms; dsimp only [lowerExp]; grows
  | .switch _ _ arms dflt, _, _ => by
    have := lowerCases_grows arms; have := lowerExp_grows dflt; dsimp only [lowerExp]; grows
/-- Lowering the arms of an enum `match` grows the allocation state. -/
theorem lowerArms_grows : (arms : Core.ExpList) → (scope : Scope) → (payloads : Core.TyList) →
    (k : Nat) → (tag : Flat.Operand) → (payload : Src) → (dest : Dest) →
    Grows (lowerArms scope payloads arms k tag payload dest)
  | .nil, _, _, _, _, _, _ => by dsimp only [lowerArms]; grows
  | .cons arm rest, _, _, _, _, _, _ => by
    have := lowerArms_grows rest; have := lowerExp_grows arm; dsimp only [lowerArms]; grows
/-- Lowering the arms of a `match` on numerals grows the allocation state. -/
theorem lowerCases_grows : (arms : Core.ExpList) → (scope : Scope) → (cases : List Nat) →
    (dflt : Flat.Stmt) → (op : Flat.Operand) → (dest : Dest) →
    Grows (lowerCases scope cases arms dflt op dest)
  | .nil, _, cases, _, _, _ => by cases cases <;> dsimp only [lowerCases] <;> grows
  | .cons arm rest, _, cases, _, _, _ => by
    have := lowerCases_grows rest; have := lowerExp_grows arm
    cases cases <;> dsimp only [lowerCases] <;> grows
end

end Millipede.Lower
