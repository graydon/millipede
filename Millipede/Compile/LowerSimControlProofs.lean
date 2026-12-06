module

public import Millipede.Compile.LowerSimControl
public import Millipede.Compile.LowerSimFresh

/-!
# Proofs of the simulation of control

`brk_sim` and `cont_sim` prove that `break` and `continue` simulate: they change nothing but
the step count and the cost, which `Inv` does not mention, so `Inv.tick` carries the relation
across them. `seq_sim` proves that a sequence simulates when its terms do: the first term runs
with no destination, so `Finish.stop` gives the sequence's finish when it does not finish
normally, and otherwise `DestOk.keep` and `Finish.after` carry the destination and the second
term's finish back across it.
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
      callees := before.callees.mono (by simp_all [callSites]) (by simp_all [externSites])
        (by simp_all [syscallSites])
      inv := before.inv.tick 1
      sound := fun visit mem => before.sound visit (by
        rw [visitsSeq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      dest := fun _ _ => DestOk.none
      placeKept := fun _ h => nomatch h }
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
    obtain ⟨keepsFirst, isSome, invFirst, -⟩ := finishFirst
    replace keepsFirst := keepsFirst.restart (fst₀ := fst) rfl rfl
    have destSecond := fun t ht => (before.dest t ht).keep keepsFirst growsFirst
    have beforeSecond : Before run ⟨low.scope, low.dest, mid, low.after, codeSecond⟩
        ⟨chk.ctx, chk.ty, chk.loans, chk.liveAfter⟩ second target stFirst fstFirst :=
      { lowered := lowSecond
        fits := before.fits
        typed := by
          cases tyFirst with
          | none => simp at isSome
          | some t => exact typedSecond t rfl
        borrowed := borrowSecond
        agrees := before.agrees
        callees := before.callees.mono (by simp_all [callSites]) (by simp_all [externSites])
          (by simp_all [syscallSites])
        inv := invFirst.realloc (before.inv.allocated.grow growsFirst)
        sound := fun visit mem => before.sound visit (by
          rw [visitsSeq]; refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
          simp only [evalFirst]; exact mem)
        dest := fun t ht => (destSecond t ht).1
        placeKept := fun path h => by
          have := before.placeKept path h
          simp only [Check.assignsOutside, Bool.or_eq_false_iff] at this
          exact this.2 }
    obtain ⟨fuelSecond, finishSecond⟩ := simSecond run _ _ _ _ _ _ beforeSecond eval
    refine ⟨max fuelFirst fuelSecond + 2, ?_⟩
    rw [code, exec_tick, exec_seq_normal execFirst rfl finishSecond.fueled]
    exact finishSecond.after keepsFirst growsFirst before.inv.allocated
      fun t ht => (destSecond t ht).2
  | brk | cont | ret v =>
    simp only [Option.some.injEq] at eval
    subst eval
    obtain ⟨finish, stops⟩ := finishFirst.stop (by simp)
    exact ⟨fuelFirst + 2, by
      rw [code, exec_tick, exec_seq_stop rfl stops]; exact finish.restart rfl rfl⟩

end Millipede.Lower.Sim
