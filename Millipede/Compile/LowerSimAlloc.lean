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

namespace Millipede.Lower

/-- The allocation state `after` has given back nothing that `before` had in use. This is
proof-only evidence. -/
public structure Alloc.Grows (before after : Alloc) : Prop where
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
@[expose]
public def Grows {α : Type} (m : M α) : Prop :=
  ∀ before result after, m before = .ok (result, after) → Alloc.Grows before after

/-- Every allocation state grows to itself. -/
public theorem Alloc.Grows.refl (a : Alloc) : Alloc.Grows a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩

/-- Taking `k` more slots grows the allocation state. -/
public theorem Alloc.Grows.bump (a : Alloc) (k : Nat) :
    Alloc.Grows a { a with nextSlot := a.nextSlot + k } :=
  ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩

/-- Growth of allocation states is transitive. -/
public theorem Alloc.Grows.trans {a b c : Alloc} (h : Alloc.Grows a b) (h' : Alloc.Grows b c) :
    Alloc.Grows a c :=
  ⟨Nat.le_trans h.slots h'.slots, Nat.le_trans h.top h'.top, Nat.le_trans h.size h'.size, fun fit =>
    h'.fit (h.fit fit), Nat.le_trans h.align h'.align, Nat.le_trans h.work h'.work⟩

/-- Returning a pure value leaves the allocation state unchanged and therefore growing. -/
public theorem grows_pure {α : Type} (x : α) : Grows (pure x : M α) := by
  intro _ _ _ h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact Alloc.Grows.refl _

/-- Sequencing two growing lowering steps grows the allocation state. -/
public theorem grows_bind {α β : Type} {m : M α} {f : α → M β} (hm : Grows m)
    (hf : ∀ x, Grows (f x)) : Grows (m >>= f) := fun before result after h => by
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next _ mid heq => exact (hm before mid.1 mid.2 heq).trans (hf mid.1 mid.2 result after h)

/-- Refusing vacuously satisfies `Grows` because it never returns `.ok`. -/
public theorem grows_refuse {α : Type} (msg : String) : Grows (refuse msg : M α) := fun _ _ _ h =>
  by simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

/-- Allocating one fresh slot grows the allocation state. -/
public theorem grows_freshSlot : Grows freshSlot := fun _ _ _ h => by
  simp only [freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact Alloc.Grows.bump _ 1

/-- Counting more iterations of word loops changes only that count. -/
public theorem addWork_ok {n : Nat} {a a' : Alloc} {u : Unit} :
    addWork n a = .ok (u, a') ↔ a' = { a with work := a.work + n } := by
  simp [addWork, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    eq_comm]

/-- Recording `n` additional loop iterations grows the allocation state. -/
public theorem grows_addWork (n : Nat) : Grows (addWork n) := fun _ _ _ h => by
  rw [addWork_ok.1 h]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_add_right _ _⟩

/-- Allocating data-block storage for a type grows the allocation state. -/
public theorem grows_allocData (width : Core.Width) (ty : Core.Ty) :
    Grows (allocData width ty) := by
  intro before result after h
  simp only [allocData, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine
    ⟨Nat.le_refl _, ?_, Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _, Nat.le_max_left _ _,
      Nat.le_refl _⟩
  have := Core.Layout.roundUp_ge before.dataTop (max 1 (Core.Ty.align width ty)) (by omega)
  show before.dataTop ≤ _ + _
  omega

/-- `withinScope` runs a step and gives back the data-block bytes it allocated. -/
public theorem withinScope_ok {α : Type} {m : M α} {a a' : Alloc} {r : α}
    (h : withinScope m a = .ok (r, a')) :
    ∃ a₁, m a = .ok (r, a₁) ∧ a' = { a₁ with dataTop := a.dataTop } := by
  simp only [withinScope, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at h
  split at h <;> cases h
  exact ⟨_, ‹_›, rfl⟩

/-- Running a growing step inside `withinScope` still grows the allocation state. -/
public theorem grows_withinScope {α : Type} {m : M α} (hm : Grows m) : Grows (withinScope m) := by
  intro before result after h
  obtain ⟨a₁, ok, rfl⟩ := withinScope_ok h
  have g := hm _ _ _ ok
  exact ⟨g.1, Nat.le_refl _, g.3, fun fit => Nat.le_trans fit g.3, g.align, g.work⟩

/-- Mapping a growing lowering step over a list grows the allocation state. -/
public theorem grows_mapM {α β : Type} {f : α → M β} (hf : ∀ x, Grows (f x)) :
    (xs : List α) → Grows (xs.mapM f)
  | [] => by simpa [List.mapM_nil] using grows_pure ([] : List β)
  | x :: xs => by
    rw [List.mapM_cons]
    exact grows_bind (hf x) fun _ => grows_bind (grows_mapM hf xs) fun _ => grows_pure _

-- `grows`, which takes a goal `Grows m` apart with the lemmas above and below, is defined with
-- the other tactics of the proofs in Millipede/Meta/ProofTactics.lean

/-- Lowering a value copy grows the allocation state. -/
public theorem grows_copy (w : Core.Width) (ty : Core.Ty) (s : Src) (d : Dest) :
    Grows (copy w ty s d) := by
  unfold copy
  grows

/-- Lowering an atom source grows the allocation state. -/
public theorem grows_atomSrc (sc : Scope) (a : Core.Atom) : Grows (atomSrc sc a) := by
  unfold atomSrc
  grows

/-- Lowering a wide scalar atom grows the allocation state. -/
public theorem grows_atomWide (sc : Scope) (a : Core.Atom) : Grows (atomWide sc a) := by
  unfold atomWide
  grows

/-- Choosing a home for a new variable grows the allocation state. -/
public theorem grows_homeFor (w : Core.Width) (ty : Core.Ty) (b : Bool) :
    Grows (homeFor w ty b) := by
  unfold homeFor
  grows

/-- Computing the destination of a variable home grows the allocation state. -/
public theorem grows_homeDest (w : Core.Width) (ty : Core.Ty) (h : Home) :
    Grows (homeDest w ty h) := by
  unfold homeDest
  grows

/-- Lowering a scalar atom operand grows the allocation state. -/
public theorem grows_atomOperand (sc : Scope) (a : Core.Atom) : Grows (atomOperand sc a) := by
  unfold atomOperand
  grows

/-- Lowering a single-word computation into a destination grows the allocation state. -/
public theorem grows_toDest (w : Core.Width) (ty : Core.Ty) (d : Dest) (mk : Nat → Flat.Stmt) :
    Grows (toDest w ty d mk) := by
  unfold toDest
  grows

/-- Lowering a wide two-word computation into a destination grows the allocation state. -/
-- readability-allow: binders (public LowerSimAlloc API called by LowerSimValueProofs)
public theorem grows_toDestWide (w : Core.Width) (ty : Core.Ty) (d : Dest)
    (mk : Nat → Nat → M Flat.Stmt) (hmk : ∀ t1 t2, Grows (mk t1 t2)) :
    Grows (toDestWide w ty d mk) := by
  unfold toDestWide
  grows

/-- Lowering 64-bit two's-complement negation grows the allocation state. -/
private theorem grows_neg64Code (s1 s2 : Flat.Operand) (t1 t2 : Nat) :
    Grows (neg64Code s1 s2 t1 t2) := by
  unfold neg64Code
  grows

/-- Lowering 64-bit unsigned division grows the allocation state. -/
private theorem grows_udiv64Code (alo ahi blo bhi : Flat.Operand) (qlo qhi rlo rhi : Nat) :
    Grows (udiv64Code alo ahi blo bhi qlo qhi rlo rhi) := by
  unfold udiv64Code
  grows

/-- Lowering a wide 64-bit binary operation grows the allocation state. -/
public theorem grows_binWideCode (op : Core.BinOp) (ty : Core.Scalar) (rlo rhi : Nat)
    (alo ahi blo bhi : Flat.Operand) : Grows (binWideCode op ty rlo rhi alo ahi blo bhi) := by
  unfold binWideCode
  have := grows_neg64Code
  have := grows_udiv64Code
  grows

/-- Lowering a wide 64-bit comparison grows the allocation state. -/
public theorem grows_binWideCmpCode (op : Core.BinOp) (ty : Core.Scalar) (t : Nat)
    (alo ahi blo bhi : Flat.Operand) : Grows (binWideCmpCode op ty t alo ahi blo bhi) := by
  unfold binWideCmpCode
  grows

/-- Resolving a Core place grows the allocation state. -/
public theorem grows_resolvePlace (sc : Scope) : (p : Core.Place) → Grows (resolvePlace sc p)
  | .var _ => by
    simp only [resolvePlace]
    grows
  | .field b _ | .index b _ | .deref b => by
    simp only [resolvePlace]
    have := grows_resolvePlace sc b
    grows

/-- Lowering one call argument into ABI words grows the allocation state. -/
public theorem grows_argWords (sc : Scope) (c : Bool) (cls : ParamClass) (a : Core.Atom) :
    Grows (argWords sc c cls a) := by
  have := grows_atomWide
  unfold argWords
  grows

/-- Lowering a list of call arguments into ABI words grows the allocation state. -/
public theorem grows_argsWords (sc : Scope) (c : Bool) :
    (cs : List ParamClass) → (as : List Core.Atom) → Grows (argsWords sc c cs as)
  | x :: cs, a :: as => by
    have := grows_argsWords sc c cs as
    have := grows_atomWide
    simp only [argsWords]
    grows
  | [], [] | [], _ :: _ | _ :: _, [] => by
    simp only [argsWords]
    grows

/-- Allocating temporary storage for a type grows the allocation state. -/
public theorem grows_tempFor (w : Core.Width) (ty : Core.Ty) : Grows (tempFor w ty) := by
  unfold tempFor
  grows

/-- Emitting a function return sequence grows the allocation state. -/
public theorem grows_emitReturn (sc : Scope) (s : Src) : Grows (emitReturn sc s) := by
  unfold emitReturn
  grows

/-- Lowering byte zeroing grows the allocation state. -/
public theorem grows_zeroBytes (wb sz dst off : Nat) : Grows (zeroBytes wb sz dst off) := by
  unfold zeroBytes
  grows

/-- Lowering word-to-bytes stores grows the allocation state. -/
public theorem grows_wordToBytes (wb sz : Nat) (word : Flat.Operand) (dst off : Nat) :
    Grows (wordToBytes wb sz word dst off) := by
  unfold wordToBytes
  grows

/-- Lowering indexed address arithmetic grows the allocation state. -/
public theorem grows_indexAddr (base idx : Flat.Operand) (esz : Nat) :
    Grows (indexAddr base idx esz) := by
  unfold indexAddr
  grows

/-- Lowering hidden result buffer preparation grows the allocation state. -/
public theorem grows_hiddenOf (sc : Scope) (sig : Core.Sig) (res : ResultClass) (d : Dest) :
    Grows (hiddenOf sc sig res d) := by
  unfold hiddenOf
  grows

/-- Lowering a call statement grows the allocation state. -/
public theorem grows_callStmtOf (sc : Scope) (ce : Core.Callee) (hw ws : List Flat.Operand)
    (ds : List Nat) : Grows (callStmtOf sc ce hw ws ds) := by
  unfold callStmtOf
  grows

/-- Lowering result-copying code after a call grows the allocation state. -/
-- readability-allow: binders (public LowerSimAlloc API called by LowerSimCall)
public theorem grows_resultCodeOf (w : Core.Width) (ty : Core.Ty) (res : ResultClass)
    (ds : List Nat) (d : Dest) : Grows (resultCodeOf w ty res ds d) := by
  unfold resultCodeOf
  grows

/-- Lowering function parameter bindings grows the allocation state. -/
public theorem grows_lowerParams (w : Core.Width) (body : Core.Exp) :
    (tys : List Core.Ty) →
      (classes : List ParamClass) →
      (slot count : Nat) → Grows (lowerParams w body tys classes slot count)
  | _ :: tys, cls :: clss, slot, count => by
    have := grows_lowerParams w body tys clss (slot + cls.wordCount) count
    unfold lowerParams
    grows
  | [], [], _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => by
    simp only [lowerParams]
    grows

/-- Lowering a binary operation grows the allocation state. -/
private theorem grows_lowerBin {scope : Scope} {dest : Dest} (op : Core.BinOp) (ty : Core.Scalar)
    (lhs rhs : Core.Atom) : Grows (lowerBin scope op ty lhs rhs dest) := by
  unfold lowerBin
  have := grows_atomWide
  have := grows_toDestWide
  have := grows_binWideCode
  have := grows_binWideCmpCode
  grows

/-- Lowering a checked arithmetic operation grows the allocation state. -/
private theorem grows_lowerChecked {scope : Scope} {dest : Dest} (op : Core.CheckedOp)
    (ty : Core.Scalar) (lhs rhs : Core.Atom) : Grows (lowerChecked scope op ty lhs rhs dest) := by
  unfold lowerChecked
  have := grows_atomWide
  have := grows_toDestWide
  grows

/-- Lowering a unary operation grows the allocation state. -/
private theorem grows_lowerUn {scope : Scope} {dest : Dest} (op : Core.UnOp) (ty : Core.Scalar)
    (arg : Core.Atom) : Grows (lowerUn scope op ty arg dest) := by
  unfold lowerUn
  have := grows_atomWide
  have := grows_toDestWide
  have := grows_neg64Code
  grows

/-- Lowering any non-recursive leaf expression grows the allocation state. -/
private theorem lowerExp_grows_leaf (scope : Scope) (dest : Dest) :
    (e : Core.Exp) →
      match e with
      | .letIn .. | .seq .. | .ite .. | .assign .. | .loop .. | .matchEnum .. | .switch .. => True
      | _ => Grows (lowerExp scope e dest)
  | .atom _ => by
    rw [lowerExp_atom]
    grows
  | .bin op ty lhs rhs => by
    rw [lowerExp_bin]
    exact grows_lowerBin op ty lhs rhs
  | .checked op ty lhs rhs => by
    rw [lowerExp_checked]
    exact grows_lowerChecked op ty lhs rhs
  | .un op ty arg => by
    rw [lowerExp_un]
    exact grows_lowerUn op ty arg
  | .read _ => by
    rw [lowerExp_read]
    grows
  | .borrow .. => by
    rw [lowerExp_borrow]
    unfold lowerBorrow
    grows
  | .borrow2 .. => by
    rw [lowerExp_borrow2]
    unfold lowerBorrow2
    grows
  | .slice .. => by
    rw [lowerExp_slice]
    unfold lowerSlice
    grows
  | .len _ => by
    rw [lowerExp_len]
    unfold lowerLen
    grows
  | .mk .. => by
    rw [lowerExp_mk]
    unfold lowerMk
    grows
  | .ctor .. => by
    rw [lowerExp_ctor]
    unfold lowerCtor
    grows
  | .call .. => by
    rw [lowerExp_call]
    unfold lowerCall
    exact grows_bind (by grows) fun _ => grows_pure _
  | .brk => by
    rw [lowerExp_brk]
    grows
  | .cont => by
    rw [lowerExp_cont]
    grows
  | .ret _ => by
    rw [lowerExp_ret]
    grows
  | .letIn .. | .seq .. | .ite .. | .assign .. | .loop .. | .matchEnum .. | .switch .. => trivial

mutual
/-- Lowering a term grows the allocation state. The proof follows `lowerExp`'s recursion and
takes each case apart with `grows`, with the induction hypotheses for the parts. -/
public theorem lowerExp_grows :
    (e : Core.Exp) → (scope : Scope) → (dest : Dest) → Grows (lowerExp scope e dest)
  | .atom a, scope, dest => lowerExp_grows_leaf scope dest (.atom a)
  | .bin op ty lhs rhs, scope, dest => lowerExp_grows_leaf scope dest (.bin op ty lhs rhs)
  | .checked op ty lhs rhs, scope, dest => lowerExp_grows_leaf scope dest (.checked op ty lhs rhs)
  | .un op ty arg, scope, dest => lowerExp_grows_leaf scope dest (.un op ty arg)
  | .read p, scope, dest => lowerExp_grows_leaf scope dest (.read p)
  | .borrow ex p, scope, dest => lowerExp_grows_leaf scope dest (.borrow ex p)
  | .borrow2 ex p, scope, dest => lowerExp_grows_leaf scope dest (.borrow2 ex p)
  | .slice ex p s l, scope, dest => lowerExp_grows_leaf scope dest (.slice ex p s l)
  | .len p, scope, dest => lowerExp_grows_leaf scope dest (.len p)
  | .mk ty args, scope, dest => lowerExp_grows_leaf scope dest (.mk ty args)
  | .ctor ty tag payload, scope, dest => lowerExp_grows_leaf scope dest (.ctor ty tag payload)
  | .call callee sig args, scope, dest => lowerExp_grows_leaf scope dest (.call callee sig args)
  | .brk, scope, dest => lowerExp_grows_leaf scope dest .brk
  | .cont, scope, dest => lowerExp_grows_leaf scope dest .cont
  | .ret a, scope, dest => lowerExp_grows_leaf scope dest (.ret a)
  | .letIn _ a b, _, _ => by
    have := lowerExp_grows a
    have := lowerExp_grows b
    rw [lowerExp_letIn]
    grows
  | .seq a b, _, _ => by
    have := lowerExp_grows a
    have := lowerExp_grows b
    rw [lowerExp_seq]
    grows
  | .ite _ a b, _, _ => by
    have := lowerExp_grows a
    have := lowerExp_grows b
    rw [lowerExp_ite]
    grows
  | .assign _ e, _, _ => by
    have := lowerExp_grows e
    rw [lowerExp_assign]
    grows
  | .loop _ty _lo _hi _step body, _, _ => by
    have := lowerExp_grows body
    have := grows_atomWide
    rw [lowerExp_loop]
    grows
  | .matchEnum _ arms, _, _ => by
    have := lowerArms_grows arms
    rw [lowerExp_matchEnum]
    grows
  | .switch _ _ arms dflt, _, _ => by
    have := lowerCases_grows arms
    have := lowerCasesWide_grows arms
    have := lowerExp_grows dflt
    have := grows_atomWide
    rw [lowerExp_switch]
    grows
/-- Lowering the arms of an enum `match` grows the allocation state. -/
public theorem lowerArms_grows :
    (arms : Core.ExpList) →
      (scope : Scope) →
      (payloads : Core.TyList) →
      (k : Nat) →
      (tag : Flat.Operand) →
      (payload : Src) → (dest : Dest) → Grows (lowerArms scope payloads arms k tag payload dest)
  | .nil, _, _, _, _, _, _ => by
    rw [lowerArms_nil]
    grows
  | .cons arm rest, _, _, _, _, _, _ => by
    have := lowerArms_grows rest
    have := lowerExp_grows arm
    rw [lowerArms_cons]
    grows
/-- Lowering the arms of a `match` on numerals grows the allocation state. -/
public theorem lowerCases_grows :
    (arms : Core.ExpList) →
      (scope : Scope) →
      (cases : List Nat) →
      (dflt : Flat.Stmt) →
      (op : Flat.Operand) → (dest : Dest) → Grows (lowerCases scope cases arms dflt op dest)
  | .nil, _, [], _, _, _ => by
    rw [lowerCases_nil_nil]
    grows
  | .nil, _, _ :: _, _, _, _ => by
    rw [lowerCases_cons_nil]
    grows
  | .cons arm rest, _, [], _, _, _ => by
    rw [lowerCases_nil_cons]
    grows
  | .cons arm rest, _, _ :: _, _, _, _ => by
    have := lowerCases_grows rest
    have := lowerExp_grows arm
    rw [lowerCases_cons_cons]
    grows
/-- Lowering the arms of a `match` on two-word numerals grows the allocation state. -/
public theorem lowerCasesWide_grows :
    (arms : Core.ExpList) →
      (scope : Scope) →
      (cases : List Nat) →
      (dflt : Flat.Stmt) →
      (lo hi : Flat.Operand) →
      (dest : Dest) → Grows (lowerCasesWide scope cases arms dflt lo hi dest)
  | .nil, _, [], _, _, _, _ => by
    simp only [lowerCasesWide]
    grows
  | .nil, _, _ :: _, _, _, _, _ => by
    simp only [lowerCasesWide]
    grows
  | .cons arm rest, _, [], _, _, _, _ => by
    simp only [lowerCasesWide]
    grows
  | .cons arm rest, _, _ :: _, _, _, _, _ => by
    have := lowerCasesWide_grows rest
    have := lowerExp_grows arm
    simp only [lowerCasesWide]
    grows
end

end Millipede.Lower
