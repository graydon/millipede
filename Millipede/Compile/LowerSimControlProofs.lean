module

public import Millipede.Compile.LowerSimControl
public import Millipede.Compile.LowerSimFresh
public import Millipede.Compile.LowerSimScope

/-!
# Proofs of the simulation of control

`brk_sim` and `cont_sim` prove that `break` and `continue` simulate: they change nothing but
the step count and the cost, which `Inv` does not mention, so `Inv.tick` carries the relation
across them. `seq_sim` proves that a sequence simulates when its terms do: the first term runs
with no destination, so `Finish.stop` gives the sequence's finish when it does not finish
normally, and otherwise `DestOk.keep` and `Finish.after` carry the destination and the second
term's finish back across it. `ite_sim` proves the same of a conditional, whose condition's
code `atomOperand_word` runs.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The code of `break` or `continue` that `lower` accepts: one unit of cost and a branch. -/
theorem lowered_jump {scope : Scope} {before after : Alloc} {code : Flat.Stmt}
    {depth : Nat} {msg : String}
    (h : (if scope.inLoop = true then
            (pure ((Flat.Stmt.tick 1).seq (Flat.Stmt.br depth)) : M Flat.Stmt)
          else refuse msg) before = .ok (code, after)) :
    code = (Flat.Stmt.tick 1).seq (Flat.Stmt.br depth) ∧ scope.inLoop = true := by
  split at h
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, by assumption⟩
  · simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

/-- `break` simulates: its code charges one unit and branches by `br 2`. -/
theorem brk_sim (width : Width) : ExpSim width .brk := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  obtain ⟨code, -⟩ := lowered_jump lowered
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  refine ⟨2, ?_⟩
  rw [code]
  exact ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, .inl ⟨rfl, rfl⟩, before.inv.tick 1⟩

/-- `continue` simulates: its code charges one unit and branches by `br 0`. -/
theorem cont_sim (width : Width) : ExpSim width .cont := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  obtain ⟨code, -⟩ := lowered_jump lowered
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  refine ⟨2, ?_⟩
  rw [code]
  exact ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, .inr ⟨rfl, rfl⟩, before.inv.tick 1⟩

/-! ## Sequences -/

/-- How `lower` lowers a sequence: its first term nowhere, then its second into the
destination. -/
theorem lowered_seq {first second : Exp} {low : Lowered}
    (h : lowerExp low.scope (.seq first second) low.dest low.before = .ok (low.code, low.after)) :
    ∃ codeFirst mid codeSecond, lowerExp low.scope first .none low.before = .ok (codeFirst, mid) ∧
      lowerExp low.scope second low.dest mid = .ok (codeSecond, low.after) ∧
      low.code = .seq (.tick 1) (.seq codeFirst codeSecond) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨codeFirst, mid, h1, codeSecond, mid', h2, code, rfl⟩ := h
  exact ⟨codeFirst, mid, codeSecond, h1, h2, code.symm⟩

/-- How the type checker sees a sequence: its first term has a type, and when that type is some
type the second term has the sequence's type, and otherwise so does the sequence. -/
theorem typed_seq {ctx : Check.Ctx} {first second : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.seq first second) = .ok ty) :
    ∃ tyFirst, Check.typeOf ctx first = .ok tyFirst ∧ (tyFirst = none → ty = none) ∧
      ∀ t, tyFirst = some t → Check.typeOf ctx second = .ok ty := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨tyFirst, typed, rest⟩ := h
  refine ⟨tyFirst, typed, fun none => ?_, fun t some => ?_⟩
  · subst none
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    exact rest.symm
  · subst some
    simp only at rest
    split at rest
    · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
      nomatch rest
    · exact rest

/-- How the borrow checker sees a sequence: its first term with the levels the second uses live
after it, and its second term with the sequence's live levels. -/
theorem borrowed_seq {chk : Checked} {first second : Exp}
    (h : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter (.seq first second) =
      .ok result) :
    (∃ result, Borrow.borrowExp chk.ctx chk.loans
        (chk.liveAfter ++ Borrow.usedLevels chk.ctx second) first = .ok result) ∧
      ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter second = .ok result := by
  obtain ⟨result, h⟩ := h
  simp only [Borrow.borrowExp, except_bind_ok] at h
  obtain ⟨r, first, second⟩ := h
  exact ⟨⟨r, first⟩, ⟨result, second⟩⟩

/-- A sequence simulates when its two terms do. The first term runs from the state after the
tick with no destination. When it does not finish normally, neither does the sequence, and
otherwise the second term runs from the state it leaves, lowered with the allocation state after
the first, and its finish is the sequence's. -/
theorem seq_sim (width : Width) {first second : Exp} (simFirst : ExpSim width first)
    (simSecond : ExpSim width second) : ExpSim width (.seq first second) := by
  intro run low chk target st fst out before eval
  obtain ⟨codeFirst, mid, codeSecond, lowFirst, lowSecond, code⟩ := lowered_seq before.lowered
  obtain ⟨tyFirst, typedFirst, noneFirst, typedSecond⟩ := typed_seq before.typed
  obtain ⟨borrowFirst, borrowSecond⟩ := borrowed_seq before.borrowed
  have growsFirst := lowerExp_grows first low.scope .none low.before _ _ lowFirst
  have growsSecond := lowerExp_grows second low.scope low.dest mid _ _ lowSecond
  have visitsSeq := Borrow.NoAlias.visits.eq_def run.core (.seq first second) st
  -- the first term, from the state after the tick, with no destination
  have beforeFirst : Before run ⟨low.scope, .none, low.before, mid, codeFirst⟩
      ⟨chk.ctx, tyFirst, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩ first
      .fresh st.tick { fst with cost := fst.cost + 1 } :=
    { lowered := lowFirst
      fits := Nat.le_trans growsSecond.size before.fits
      typed := typedFirst
      borrowed := borrowFirst
      agrees := before.agrees
      callees := before.callees.mono
        ⟨by simp_all [callSites], by simp_all [externSites], by simp_all [syscallSites]⟩
      inv := before.inv.tick 1
      sound := fun visit mem => before.sound visit (by
        rw [visitsSeq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      dest := fun _ _ => DestOk.none }
  simp only [Exp.eval] at eval
  cases evalFirst : first.eval run.core st.tick with
  | none => simp [evalFirst] at eval
  | some outFirst =>
  obtain ⟨fuelFirst, finishFirst⟩ := simFirst run _ _ _ _ _ _ beforeFirst evalFirst
  have fueledFirst := finishFirst.fueled
  rw [evalFirst] at eval
  obtain ⟨signal, stFirst⟩ := outFirst
  cases signal with
  | normal v =>
    -- the first term finished normally, so its Flat code fell through
    simp only at eval
    generalize execFirst : Flat.exec run.flat fuelFirst codeFirst _ = flatFirst at finishFirst
    cases flatFirst with
    | branch _ _ | ret _ _ | stuck | outOfFuel =>
      simp [Finish] at finishFirst
    | normal fstFirst =>
    obtain ⟨keepsFirst, ⟨tFirst, isSome, -⟩, invFirst, -⟩ := finishFirst
    replace keepsFirst := keepsFirst.restart (fst₀ := fst) rfl rfl
    have destSecond := fun t ht => (before.dest t ht).keep keepsFirst growsFirst
    have beforeSecond : Before run ⟨low.scope, low.dest, mid, low.after, codeSecond⟩
        ⟨chk.ctx, chk.ty, chk.loans, chk.liveAfter⟩ second target stFirst fstFirst :=
      { lowered := lowSecond
        fits := before.fits
        typed := typedSecond tFirst isSome
        borrowed := borrowSecond
        agrees := before.agrees
        callees := before.callees.mono
          ⟨by simp_all [callSites], by simp_all [externSites], by simp_all [syscallSites]⟩
        inv := invFirst.realloc (before.inv.allocated.grow growsFirst)
        sound := fun visit mem => before.sound visit (by
          rw [visitsSeq]; refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
          simp only [evalFirst]; exact mem)
        dest := fun t ht => (destSecond t ht).1 }
    obtain ⟨fuelSecond, finishSecond⟩ := simSecond run _ _ _ _ _ _ beforeSecond eval
    refine ⟨max fuelFirst fuelSecond + 2, ?_⟩
    rw [code, exec_tick, exec_seq_normal execFirst rfl finishSecond.fueled]
    exact finishSecond.after ⟨keepsFirst.weaken, growsFirst, before.inv.allocated,
      fun t ht => (destSecond t ht).2⟩
  | brk | cont | ret v =>
    simp only [Option.some.injEq] at eval
    subst eval
    obtain ⟨finish, stops⟩ := finishFirst.stop (by simp)
    exact ⟨fuelFirst + 2, by
      rw [code, exec_tick, exec_seq_stop rfl stops]; exact finish.restart rfl rfl⟩

/-! ## Conditionals -/

/-- How `lower` lowers a conditional: the condition's operand, then each branch into the
destination, the else branch lowered after the then branch. -/
theorem lowered_ite {cond : Atom} {thenBranch elseBranch : Exp} {low : Lowered}
    (h : lowerExp low.scope (.ite cond thenBranch elseBranch) low.dest low.before =
      .ok (low.code, low.after)) :
    ∃ condCode op afterCond thenCode afterThen elseCode,
      atomOperand low.scope cond low.before = .ok ((condCode, op), afterCond) ∧
      lowerExp low.scope thenBranch low.dest afterCond = .ok (thenCode, afterThen) ∧
      lowerExp low.scope elseBranch low.dest afterThen = .ok (elseCode, low.after) ∧
      low.code = .seq (.tick 1) (.seq condCode (.ite op thenCode elseCode)) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨condCode, op⟩, afterCond, h1, thenCode, afterThen, h2, elseCode, afterElse, h3,
    code, rfl⟩ := h
  exact ⟨condCode, op, afterCond, thenCode, afterThen, elseCode, h1, h2, h3, code.symm⟩

/-- The type of a conditional is each branch's type whenever that is some type. -/
theorem typed_ite {ctx : Check.Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    {ty : Option Ty} (h : Check.typeOf ctx (.ite cond thenBranch elseBranch) = .ok ty) :
    ∃ tyThen tyElse, Check.typeOf ctx thenBranch = .ok tyThen ∧
      Check.typeOf ctx elseBranch = .ok tyElse ∧
      (∀ t, tyThen = some t → ty = some t) ∧ ∀ t, tyElse = some t → ty = some t := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨-, -, tyThen, typedThen, tyElse, typedElse, join⟩ := h
  refine ⟨tyThen, tyElse, typedThen, typedElse, fun t ht => ?_, fun t ht => ?_⟩ <;>
    subst ht <;> unfold Check.join at join <;> split at join <;>
    simp_all <;> split at join <;> simp_all

/-- How the borrow checker sees a conditional: each branch with the conditional's loans and
live levels. -/
theorem borrowed_ite {chk : Checked} {cond : Atom} {thenBranch elseBranch : Exp}
    (h : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter
      (.ite cond thenBranch elseBranch) = .ok result) :
    (∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter thenBranch = .ok result) ∧
      ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter elseBranch = .ok result := by
  obtain ⟨result, h⟩ := h
  simp only [Borrow.borrowExp, except_bind_ok] at h
  obtain ⟨-, -, r₁, first, r₂, second, -⟩ := h
  exact ⟨⟨r₁, first⟩, ⟨r₂, second⟩⟩

/-- A branch of a conditional: lowered into the conditional's destination with an allocation
state between the conditional's, checked in its context with a type that is the conditional's
whenever it is some type, and making only the conditional's calls. This is proof-only
evidence. -/
structure IteBranch (low : Lowered) (chk : Checked) (whole branch : Exp) (branchLow : Lowered)
    (ty : Option Ty) : Prop where
  /-- the branch was lowered into the conditional's destination -/
  lowered : lowerExp low.scope branch low.dest branchLow.before =
    .ok (branchLow.code, branchLow.after)
  /-- it was lowered after the conditional's start -/
  growsBefore : Alloc.Grows low.before branchLow.before
  /-- and before the conditional's end -/
  growsAfter : Alloc.Grows branchLow.after low.after
  /-- it has a type -/
  typed : Check.typeOf chk.ctx branch = .ok ty
  /-- which is the conditional's whenever it is some type -/
  same : ∀ t, ty = some t → chk.ty = some t
  /-- it passed the borrow checker -/
  borrowed : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter branch = .ok result
  /-- it makes only the conditional's calls -/
  sites : SitesWithin branch whole

/-- A conditional simulates when its branches do. The condition's code changes only temporaries
and leaves the condition's word in its operand, so the Flat `ite` runs the branch Core runs,
from a state related to the Core state after the tick, and the branch's finish is the
conditional's. -/
theorem ite_sim (width : Width) {cond : Atom} {thenBranch elseBranch : Exp}
    (simThen : ExpSim width thenBranch) (simElse : ExpSim width elseBranch) :
    ExpSim width (.ite cond thenBranch elseBranch) := by
  intro run low chk target st fst out before eval
  obtain ⟨condCode, op, afterCond, thenCode, afterThen, elseCode, condOk, thenOk, elseOk, code⟩ :=
    lowered_ite before.lowered
  obtain ⟨tyThen, tyElse, typedThen, typedElse, sameThen, sameElse⟩ := typed_ite before.typed
  obtain ⟨borrowThen, borrowElse⟩ := borrowed_ite before.borrowed
  have growsCond := grows_atomOperand low.scope cond low.before _ _ condOk
  have growsThen := lowerExp_grows thenBranch low.scope low.dest afterCond _ _ thenOk
  have growsElse := lowerExp_grows elseBranch low.scope low.dest afterThen _ _ elseOk
  have coreWidth := before.inv.runOk.coreWidth
  have visitsIte := Borrow.NoAlias.visits.eq_def run.core (.ite cond thenBranch elseBranch) st
  -- the condition is a Bool, whose word the condition's code leaves in its operand
  simp only [Exp.eval] at eval
  cases condValue : cond.evalScalar run.core.width st.cells .bool with
  | none => simp [condValue] at eval
  | some n =>
  have condEval : cond.eval width st.cells = some (.scalar .bool n) := by
    rw [← coreWidth]; unfold Atom.evalScalar at condValue; split at condValue <;> simp_all
  obtain ⟨fuelCond, fstCond, execCond, fresh, opWord⟩ :=
    atomOperand_word (before.inv.tick 1) condOk condEval
  have keepsCond : Keeps run low.scope low.before none .none fst fstCond :=
    fresh.keeps.restart rfl rfl
  have invCond := (fresh.inv (before.inv.tick 1)).realloc (before.inv.allocated.grow growsCond)
  -- the branch Core runs simulates from the state after the condition's code
  have branch : ∀ (e : Exp) (branchLow : Lowered) (ty : Option Ty),
      ExpSim width e → IteBranch low chk (.ite cond thenBranch elseBranch) e branchLow ty →
      (∀ visit ∈ Borrow.NoAlias.visits run.core e st.tick, visit.sound width) →
      e.eval run.core st.tick = some out →
      ∃ fuel, Finish run low.scope branchLow.before chk.ty low.dest target fstCond out
        (Flat.exec run.flat fuel branchLow.code fstCond) := by
    intro e branchLow ty sim part sound evalBranch
    have dest := fun t ht => (before.dest t (part.same t ht)).keep keepsCond part.growsBefore
    obtain ⟨fuel, finish⟩ := sim run ⟨low.scope, low.dest, branchLow.before, branchLow.after,
        branchLow.code⟩ ⟨chk.ctx, ty, chk.loans, chk.liveAfter⟩ target st.tick fstCond out
      { lowered := part.lowered
        fits := Nat.le_trans part.growsAfter.size before.fits
        typed := part.typed
        borrowed := part.borrowed
        agrees := before.agrees
        callees := before.callees.mono part.sites
        inv := invCond.realloc (before.inv.allocated.grow part.growsBefore)
        sound
        dest := fun t ht => (dest t ht).1 }
      evalBranch
    exact ⟨fuel, finish.retype part.same⟩
  -- the Flat `ite` runs the branch Core runs, and the branch's finish is the conditional's
  have bits := before.inv.runOk.bits
  have soundIte := before.sound
  rw [visitsIte] at soundIte
  simp only [coreWidth] at eval soundIte condValue
  rw [condValue] at eval
  have one : BitVec.ofNat width.bits 1 ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, bits] at this
    simp at this
  have destKept := fun t ht => ((before.dest t ht).keep keepsCond growsCond).2
  match n, eval with
  | 1, eval =>
    obtain ⟨fuel, finish⟩ := branch thenBranch ⟨low.scope, low.dest, afterCond, afterThen,
        thenCode⟩ tyThen simThen
      ⟨thenOk, growsCond, growsElse, typedThen, sameThen, borrowThen,
        ⟨fun x h => by simp [callSites, h], fun x h => by simp [externSites, h],
          fun x h => by simp [syscallSites, h]⟩⟩
      (fun visit mem => soundIte visit (by simp [condValue, mem])) eval
    refine ⟨max fuelCond (fuel + 1) + 2, ?_⟩
    rw [code, exec_tick, exec_seq_normal execCond (by
      simp only [Flat.exec, opWord, one, ite_false]) finish.fueled]
    exact finish.after ⟨keepsCond, growsCond, before.inv.allocated, destKept⟩
  | 0, eval =>
    obtain ⟨fuel, finish⟩ := branch elseBranch ⟨low.scope, low.dest, afterThen, low.after,
        elseCode⟩ tyElse simElse
      ⟨elseOk, growsCond.trans growsThen, Alloc.Grows.refl _, typedElse, sameElse, borrowElse,
        ⟨fun x h => by simp [callSites, h], fun x h => by simp [externSites, h],
          fun x h => by simp [syscallSites, h]⟩⟩
      (fun visit mem => soundIte visit (by simp [condValue, mem])) eval
    refine ⟨max fuelCond (fuel + 1) + 2, ?_⟩
    rw [code, exec_tick, exec_seq_normal execCond (by
      simp only [Flat.exec, opWord, BitVec.ofNat_eq_ofNat, ite_true]) finish.fueled]
    exact finish.after ⟨keepsCond, growsCond.trans growsThen, before.inv.allocated, destKept⟩
  | k + 2, eval => simp at eval

end Millipede.Lower.Sim
