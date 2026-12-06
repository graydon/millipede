module

public import Millipede.Compile.Lower
public import Millipede.Core.LayoutProofs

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

/-- A lowering step grows the allocation state whenever it succeeds. -/
def Grows {α : Type} (m : M α) : Prop :=
  ∀ before result after, m before = .ok (result, after) → Alloc.Grows before after

theorem Alloc.Grows.refl (a : Alloc) : Alloc.Grows a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩

theorem Alloc.Grows.trans {a b c : Alloc} (h : Alloc.Grows a b) (h' : Alloc.Grows b c) :
    Alloc.Grows a c :=
  ⟨Nat.le_trans h.slots h'.slots, Nat.le_trans h.top h'.top, Nat.le_trans h.size h'.size,
    fun fit => h'.fit (h.fit fit)⟩

theorem grows_pure {α : Type} (x : α) : Grows (pure x : M α) := by
  intro before result after h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ Alloc.Grows.refl _

theorem grows_bind {α β : Type} {m : M α} {f : α → M β} (hm : Grows m) (hf : ∀ x, Grows (f x)) :
    Grows (m >>= f) := by
  intro before result after h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next x mid heq => exact (hm _ _ _ heq).trans (hf _ _ _ _ h)

theorem grows_refuse {α : Type} (msg : String) : Grows (refuse msg : M α) := by
  intro before result after h
  simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

theorem grows_freshSlot : Grows freshSlot := by
  intro before result after h
  simp only [freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, id⟩

theorem grows_allocData (width : Core.Width) (ty : Core.Ty) : Grows (allocData width ty) := by
  intro before result after h
  simp only [allocData, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨Nat.le_refl _, ?_, Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _⟩
  have := Core.Layout.roundUp_ge before.dataTop (max 1 (Core.Ty.align width ty)) (by omega)
  show before.dataTop ≤ _ + _
  omega

theorem grows_withinScope {α : Type} {m : M α} (hm : Grows m) : Grows (withinScope m) := by
  intro before result after h
  unfold withinScope at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet] at h
  split at h
  · cases h
  · next x mid heq =>
    cases h
    have g := hm _ _ _ heq
    exact ⟨g.1, Nat.le_refl _, g.3, fun fit => Nat.le_trans fit g.3⟩

theorem grows_mapM {α β : Type} {f : α → M β} (hf : ∀ x, Grows (f x)) :
    (xs : List α) → Grows (xs.mapM f)
  | [] => by simpa [List.mapM_nil] using grows_pure ([] : List β)
  | x :: xs => by
    rw [List.mapM_cons]
    exact grows_bind (hf x) fun _ => grows_bind (grows_mapM hf xs) fun _ => grows_pure _

/-- One step of `grows`. The rules are tried from the last, so each helper of `lower` shown to
grow the allocation adds a rule that is tried before the steps of the monad. -/
syntax "grows_step" : tactic
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible apply_assumption)
macro_rules | `(tactic| grows_step) => `(tactic| dsimp only)
macro_rules | `(tactic| grows_step) => `(tactic| split)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible apply grows_mapM)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible apply grows_withinScope)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible apply grows_bind)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_allocData _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_freshSlot)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_refuse _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_pure _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible intro _)

/-- Close a goal `Grows m` by taking `m` apart into the steps that grow the allocation and the
helpers of `lower` already shown to grow it. -/
macro "grows" : tactic => `(tactic| repeat' grows_step)

theorem grows_wordLoop (words : Nat) (addrs : List Nat) (piece : Flat.Stmt) :
    Grows (wordLoop words addrs piece) := by unfold wordLoop; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_wordLoop ..)
theorem grows_copyBytes (size src srcOff dst dstOff : Nat) :
    Grows (copyBytes size src srcOff dst dstOff) := by
  unfold copyBytes; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_copyBytes ..)
theorem grows_zeroBytes (size dst offset : Nat) : Grows (zeroBytes size dst offset) := by
  unfold zeroBytes; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_zeroBytes ..)
theorem grows_bytesToWord (size src offset dst : Nat) : Grows (bytesToWord size src offset dst) := by
  unfold bytesToWord; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_bytesToWord ..)
theorem grows_wordToBytes (size : Nat) (word : Flat.Operand) (dst offset : Nat) :
    Grows (wordToBytes size word dst offset) := by unfold wordToBytes; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_wordToBytes ..)
theorem grows_accessOf (n : Nat) : Grows (accessOf n) := by unfold accessOf; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_accessOf ..)
theorem grows_wordBytes (width : Core.Width) (ty : Core.Ty) : Grows (wordBytes width ty) := by
  unfold wordBytes; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_wordBytes ..)
theorem grows_copy (width : Core.Width) (ty : Core.Ty) (src : Src) (dest : Dest) :
    Grows (copy width ty src dest) := by
  unfold copy; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_copy ..)
theorem grows_varSrc (scope : Scope) (idx : Nat) : Grows (varSrc scope idx) := by
  unfold varSrc; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_varSrc ..)
theorem grows_atomSrc (scope : Scope) (a : Core.Atom) : Grows (atomSrc scope a) := by
  unfold atomSrc; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_atomSrc ..)
theorem grows_indexAddr (base index : Flat.Operand) (elemSize : Nat) :
    Grows (indexAddr base index elemSize) := by unfold indexAddr; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_indexAddr ..)
theorem grows_homeFor (width : Core.Width) (ty : Core.Ty) (borrowed : Bool) :
    Grows (homeFor width ty borrowed) := by unfold homeFor; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_homeFor ..)
theorem grows_homeDest (ty : Core.Ty) (home : Home) : Grows (homeDest ty home) := by
  unfold homeDest; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_homeDest ..)
theorem grows_memDest (dest : Dest) (what : String) : Grows (memDest dest what) := by
  unfold memDest; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_memDest ..)
theorem grows_tempFor (width : Core.Width) (ty : Core.Ty) : Grows (tempFor width ty) := by
  unfold tempFor; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_tempFor ..)
theorem grows_testEq (op : Flat.Operand) (n : Nat) : Grows (testEq op n) := by
  unfold testEq; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_testEq ..)
theorem grows_atomOperand (scope : Scope) (a : Core.Atom) : Grows (atomOperand scope a) := by
  unfold atomOperand; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_atomOperand ..)
theorem grows_toDest (width : Core.Width) (ty : Core.Ty) (dest : Dest) (make : Nat → Flat.Stmt) :
    Grows (toDest width ty dest make) := by
  unfold toDest; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_toDest ..)
theorem grows_resolvePlace (scope : Scope) : (p : Core.Place) → Grows (resolvePlace scope p)
  | .var idx => by simp only [resolvePlace]; grows
  | .field base k => by
    simp only [resolvePlace]; have := grows_resolvePlace scope base; grows
  | .index base i => by
    simp only [resolvePlace]; have := grows_resolvePlace scope base; grows <;>
      first | exact grows_atomOperand _ _ | exact grows_indexAddr _ _ _
  | .deref base => by
    simp only [resolvePlace]; have := grows_resolvePlace scope base; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_resolvePlace ..)
theorem grows_argWords (scope : Scope) (cls : ParamClass) (a : Core.Atom) :
    Grows (argWords scope cls a) := by
  unfold argWords; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_argWords ..)
theorem grows_argsWords (scope : Scope) :
    (classes : List ParamClass) → (args : List Core.Atom) → Grows (argsWords scope classes args)
  | [], [] => by simp only [argsWords]; grows
  | c :: cs, a :: as => by
    simp only [argsWords]; have := grows_argsWords scope cs as; have := grows_argWords scope c a
    grows
  | [], _ :: _ | _ :: _, [] => by simp only [argsWords]; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_argsWords ..)
theorem grows_emitReturn (scope : Scope) (src : Src) : Grows (emitReturn scope src) := by
  unfold emitReturn; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_emitReturn ..)
theorem grows_hiddenOf (scope : Scope) (sig : Core.Sig) (result : ResultClass) (dest : Dest) :
    Grows (hiddenOf scope sig result dest) := by unfold hiddenOf; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_hiddenOf ..)
theorem grows_callStmtOf (scope : Scope) (callee : Core.Callee) (hiddenWords words : List Flat.Operand)
    (dsts : List Nat) : Grows (callStmtOf scope callee hiddenWords words dsts) := by
  unfold callStmtOf; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_callStmtOf ..)
theorem grows_resultCodeOf (width : Core.Width) (ty : Core.Ty) (result : ResultClass)
    (dsts : List Nat) (dest : Dest) : Grows (resultCodeOf width ty result dsts dest) := by
  unfold resultCodeOf; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_resultCodeOf ..)
theorem grows_lowerCall (scope : Scope) (callee : Core.Callee) (sig : Core.Sig)
    (args : List Core.Atom) (dest : Dest) : Grows (lowerCall scope callee sig args dest) := by
  unfold lowerCall; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_lowerCall ..)
mutual
/-- Lowering a term grows the allocation state. The proof follows `lowerExp`'s recursion and
takes each case apart with `grows`, with the induction hypotheses for the parts. -/
theorem lowerExp_grows : (e : Core.Exp) → (scope : Scope) → (dest : Dest) →
    Grows (lowerExp scope e dest)
  | .atom _, _, _ | .bin .., _, _ | .checked .., _, _ | .un .., _, _ | .read _, _, _
  | .borrow .., _, _ | .borrow2 .., _, _ | .slice .., _, _ | .len _, _, _ | .mk .., _, _
  | .ctor .., _, _ | .call .., _, _ | .brk, _, _ | .cont, _, _ | .ret _, _, _ => by
    simp only [lowerExp]; grows
  | .letIn _ bound body, _, _ => by
    have := lowerExp_grows bound; have := lowerExp_grows body; simp only [lowerExp]; grows
  | .assign _ rhs, _, _ => by
    have := lowerExp_grows rhs; simp only [lowerExp]; grows
  | .seq a b, _, _ => by
    have := lowerExp_grows a; have := lowerExp_grows b; simp only [lowerExp]; grows
  | .ite _ a b, _, _ => by
    have := lowerExp_grows a; have := lowerExp_grows b; simp only [lowerExp]; grows
  | .matchEnum _ arms, _, _ => by
    have := lowerArms_grows arms; simp only [lowerExp]; grows
  | .switch _ _ arms dflt, _, _ => by
    have := lowerCases_grows arms; have := lowerExp_grows dflt; simp only [lowerExp]; grows
  | .loop _ _ _ _ body, _, _ => by
    have := lowerExp_grows body; simp only [lowerExp]; grows
/-- Lowering the arms of an enum `match` grows the allocation state. -/
theorem lowerArms_grows : (arms : Core.ExpList) → (scope : Scope) → (payloads : Core.TyList) →
    (k : Nat) → (tag : Flat.Operand) → (payload : Src) → (dest : Dest) →
    Grows (lowerArms scope payloads arms k tag payload dest)
  | .nil, _, _, _, _, _, _ => by simp only [lowerArms]; grows
  | .cons arm rest, _, _, _, _, _, _ => by
    have := lowerArms_grows rest; have := lowerExp_grows arm; simp only [lowerArms]; grows
/-- Lowering the arms of a `match` on numerals grows the allocation state. -/
theorem lowerCases_grows : (arms : Core.ExpList) → (scope : Scope) → (cases : List Nat) →
    (dflt : Flat.Stmt) → (op : Flat.Operand) → (dest : Dest) →
    Grows (lowerCases scope cases arms dflt op dest)
  | .nil, _, cases, _, _, _ => by cases cases <;> simp only [lowerCases] <;> grows
  | .cons arm rest, _, cases, _, _, _ => by
    have := lowerCases_grows rest; have := lowerExp_grows arm
    cases cases <;> simp only [lowerCases] <;> grows
end

end Millipede.Lower
