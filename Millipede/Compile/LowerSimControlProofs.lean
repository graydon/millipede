module

public import Millipede.Compile.LowerSimScope
import Millipede.Meta.ProofTactics

/-!
# Proofs of the simulation of control

`brk_sim` and `cont_sim` prove that `break` and `continue` simulate, because they change only the
step count and the cost, which `Inv` does not mention. `seq_sim` runs a sequence's first term with
no destination and its second into the sequence's, and `ite_sim` runs the branch Core runs after
the condition's code, which changes only temporaries, by `branch_ends`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The code of `break` or `continue` that `lower` accepts: one unit of cost and a branch. -/
private theorem lowered_jump {scope : Scope} {before after : Alloc} {code : Flat.Stmt} {depth : Nat}
    {msg : String}
    (h :
      (if scope.inLoop = true then
            (pure ((Flat.Stmt.tick 1).seq (Flat.Stmt.br depth)) : M Flat.Stmt)
          else refuse msg)
          before =
        .ok (code, after)) :
    code = (Flat.Stmt.tick 1).seq (Flat.Stmt.br depth) := by
  split at h
  · obtain ⟨rfl, -⟩ := M.pure_ok.1 h; rfl
  · exact (M.refuse_ok.1 h).elim

/-- `break` simulates: its code charges one unit and branches by `br 2`. -/
public theorem brk_sim (width : Width) : ExpSim width .brk := fun _ _ _ _ _ _ before eval => by
  simp only [Exp.eval, Option.some.injEq] at eval; subst eval
  exact
    ⟨2,
      lowered_jump (by simpa [lowerExp_brk] using before.lowered) ▸
        ⟨Keeps.tick, .inl ⟨rfl, rfl⟩, before.inv.tick⟩⟩

/-- `continue` simulates: its code charges one unit and branches by `br 0`. -/
public theorem cont_sim (width : Width) : ExpSim width .cont := fun _ _ _ _ _ _ before eval => by
  simp only [Exp.eval, Option.some.injEq] at eval; subst eval
  exact
    ⟨2,
      lowered_jump (by simpa [lowerExp_cont] using before.lowered) ▸
        ⟨Keeps.tick, .inr ⟨rfl, rfl⟩, before.inv.tick⟩⟩

/-! ## Sequences -/

/-- A sequence simulates when its two terms do. The first term runs with no destination, and
when it finishes normally the second runs from the state it leaves and its finish is the
sequence's. -/
public theorem seq_sim (width : Width) {first second : Exp} (simFirst : ExpSim width first)
    (simSecond : ExpSim width second) : ExpSim width (.seq first second) := by
  intro run low chk st fst out before eval
  obtain ⟨codeFirst, mid, lowFirst, codeSecond, _, lowSecond, code, rfl⟩ := by
    simpa only [lowerExp_seq, M.bind_ok, M.pure_ok, seqs] using before.lowered
  obtain ⟨tyFirst, typedFirst, typedSecond⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨_, borrowFirst, borrowSecond⟩ := borrowed
  have growsFirst := lowerExp_grows first low.scope .none low.before _ _ lowFirst
  have growsSecond := lowerExp_grows second low.scope low.dest mid _ _ lowSecond
  have visitsSeq := Borrow.NoAlias.visits.eq_def run.core (.seq first second) st
  simp only [Exp.eval] at eval
  cases evalFirst : first.eval run.core st.tick with
  | none => simp [evalFirst] at eval
  | some
    outFirst =>
    obtain ⟨fuelFirst, finishFirst⟩ :=
      simFirst run ⟨low.scope, .none, low.before, mid, codeFirst⟩
        ⟨chk.ctx, tyFirst, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩ st.tick
        { fst with cost := fst.cost + 1 } _
        { lowered := lowFirst, fits := Nat.le_trans growsSecond.size before.fits,
          typed := typedFirst
          workFits := Nat.le_trans growsSecond.work before.workFits
          borrowed := ⟨_, borrowFirst⟩, agrees := before.agrees
          callees := before.callees.mono (by sites_within), inv := before.inv.tick
          sound := fun visit mem =>
            before.sound visit
              (by
                rw [visitsSeq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ mem))
          dest := fun _ _ => DestOk.none } evalFirst
    rw [evalFirst] at eval
    obtain ⟨signal, stFirst⟩ := outFirst
    cases signal with
    | normal v =>
      -- the first term finished normally, so its Flat code fell through
      generalize execFirst : Flat.exec run.flat fuelFirst codeFirst _ = flatFirst at finishFirst
      cases flatFirst with
      | branch _ _
      | ret _ _
      | stuck
      | outOfFuel => simp [Finish] at finishFirst
      | normal fstFirst =>
        obtain ⟨keepsFirst, ⟨tFirst, isSome, -⟩, invFirst, -⟩ := finishFirst
        replace keepsFirst := keepsFirst.restart (fst₀ := fst) rfl rfl
        have destSecond := fun t ht => (before.dest t ht).keep keepsFirst growsFirst
        obtain ⟨fuelSecond, finishSecond⟩ :=
          simSecond run ⟨low.scope, low.dest, mid, low.after, codeSecond⟩
            ⟨chk.ctx, chk.ty, chk.loans, chk.liveAfter⟩ stFirst fstFirst _
            { lowered := lowSecond, fits := before.fits, workFits := before.workFits
              typed := by
                subst isSome; dsimp only at typedSecond; split at typedSecond
                · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at typedSecond
                · exact typedSecond
              borrowed := ⟨_, borrowSecond⟩, agrees := before.agrees
              callees := before.callees.mono (by sites_within)
              inv := invFirst.realloc (before.inv.allocated.grow growsFirst)
              sound := fun visit mem =>
                before.sound visit
                  (by
                    rw [visitsSeq]; refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
                    simp only [evalFirst]; exact mem)
              dest := fun t ht => (destSecond t ht).1 } eval
        refine ⟨max fuelFirst fuelSecond + 2, ?_⟩
        rw [← code, exec_tick, exec_seq_normal execFirst rfl finishSecond.fueled]
        exact
          finishSecond.after
            ⟨keepsFirst.weaken, growsFirst, before.inv.allocated, fun t ht => (destSecond t ht).2⟩
    | brk
    | cont
    | ret v =>
      simp only [Option.some.injEq] at eval
      subst eval
      obtain ⟨finish, stops⟩ := finishFirst.stop (by simp)
      exact
        ⟨fuelFirst + 2, by
          rw [← code, exec_tick, exec_seq_stop rfl stops]; exact finish.restart rfl rfl⟩

/-! ## Branches -/

public theorem Ends.ite_true {w : Nat} {ctx : Flat.Ctx w} {cond : Flat.Operand} {a b : Flat.Stmt}
    {st : Flat.State w} {out : Flat.Outcome w} (nonzero : cond.eval st.frame ≠ 0)
    (h : Ends ctx a st out) : Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h
  ⟨fueled, fuel + 1, by
    simp only [Flat.exec, nonzero, ↓reduceIte]; exact e⟩

/-- A branch of a term: lowered into the term's destination with an allocation state between the
term's, checked in its context with a type that is the term's whenever it is some type, and
making only the term's calls. This is proof-only evidence. -/
public structure IteBranch (low : Lowered) (chk : Checked) (whole branch : Exp) (branchLow : Lowered)
    (ty : Option Ty) : Prop where
  /-- the branch was lowered into the term's destination -/
  lowered :
    lowerExp low.scope branch low.dest branchLow.before = .ok (branchLow.code, branchLow.after)
  /-- it was lowered after the term's start -/
  growsBefore : Alloc.Grows low.before branchLow.before
  /-- and before the term's end -/
  growsAfter : Alloc.Grows branchLow.after low.after
  /-- it has a type -/
  typed : Check.typeOf chk.ctx branch = .ok ty
  /-- which is the term's whenever it is some type -/
  same : ∀ t, ty = some t → chk.ty = some t
  /-- it passed the borrow checker -/
  borrowed : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter branch = .ok result
  /-- it makes only the term's calls -/
  sites : SitesWithin branch whole

/-- What two pieces of code that write no destination leave alone, one after the other, both
leave alone. -/
public theorem Keeps.then {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst₀ fst₁ fst₂ : Flat.State width.bits} (first : Keeps run scope alloc none .none fst₀ fst₁)
    (second : Keeps run scope alloc none .none fst₁ fst₂) :
    Keeps run scope alloc none .none fst₀ fst₂ :=
  first.trans second (Alloc.Grows.refl _) (by simp [destReads])

/-- A branch of a term whose code runs it after the tick and code that changes only temporaries
ends as the term finishes, by `Finish.after`. -/
public theorem branch_ends {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {whole e : Exp} {branchLow : Lowered} {ty : Option Ty} {st : State}
    {fst fst' : Flat.State width.bits} {out : Core.Outcome} (sim : ExpSim width e)
    (part : IteBranch low chk whole e branchLow ty) (before : Before run low chk whole st fst)
    (fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst')
    (sound : ∀ visit ∈ Borrow.NoAlias.visits run.core e st.tick, VisitOk width run.core visit)
    (eval : e.eval run.core st.tick = some out) :
    ∃ o,
      Ends run.flat branchLow.code fst' o ∧
        Finish run low.scope low.before chk.ty low.dest fst out o := by
  have keeps : Keeps run low.scope low.before none .none fst fst' := Keeps.tick.then fresh.keeps
  have dest := fun t ht => (before.dest t ht).keep keeps part.growsBefore
  obtain ⟨fuel, finish⟩ :=
    sim run ⟨low.scope, low.dest, branchLow.before, branchLow.after, branchLow.code⟩
      ⟨chk.ctx, ty, chk.loans, chk.liveAfter⟩ st.tick fst' out
      { lowered := part.lowered, fits := Nat.le_trans part.growsAfter.size before.fits
        workFits := Nat.le_trans part.growsAfter.work before.workFits
        typed := part.typed, borrowed := part.borrowed, agrees := before.agrees
        callees := before.callees.mono part.sites
        inv := (fresh.inv (before.inv.tick)).realloc (before.inv.allocated.grow part.growsBefore)
        sound, dest := fun t ht => (dest t (part.same t ht)).1 } eval
  exact
    ⟨_, ⟨finish.fueled, fuel, rfl⟩,
      (finish.retype part.same).after
        ⟨keeps, part.growsBefore, before.inv.allocated, fun t ht => (dest t ht).2⟩⟩

/-! ## Conditionals -/

/-- The common type of two branches is each one's whenever that is some type. -/
public theorem join_some {a b c : Option Ty} {what : String} (h : Check.join a b what = .ok c) :
    (∀ t, a = some t → c = some t) ∧ ∀ t, b = some t → c = some t := by
  unfold Check.join at h
  cases a <;> cases b <;> dsimp only at h
  · exact ⟨nofun, nofun⟩
  · simp only [Except.ok.injEq] at h; exact ⟨nofun, fun _ ht => ht ▸ h.symm⟩
  · simp only [Except.ok.injEq] at h; exact ⟨fun _ ht => ht ▸ h.symm, nofun⟩
  · split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
    exact
      ⟨fun _ ht =>
        (by
          cases ht; exact h.symm),
        fun _ ht =>
        (by
          cases ht; exact (beq_iff_eq.1 ‹_›).symm ▸ h.symm)⟩

/-- A conditional simulates when its branches do. The condition's code changes only temporaries
and leaves the condition's word in its operand, so the Flat `ite` runs the branch Core runs, and
`branch_ends` gives that branch's finish as the conditional's. -/
public theorem ite_sim (width : Width) {cond : Atom} {thenBranch elseBranch : Exp}
    (simThen : ExpSim width thenBranch) (simElse : ExpSim width elseBranch) :
    ExpSim width (.ite cond thenBranch elseBranch) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_ite, M.bind_ok, M.pure_ok, seqs] at lowered
  obtain
    ⟨⟨condCode, op⟩, afterCond, condOk, thenCode, afterThen, thenOk, elseCode, _, elseOk, code,
      rfl⟩ :=
    lowered
  obtain ⟨-, -, tyThen, typedThen, tyElse, typedElse, join⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using before.typed
  obtain ⟨sameThen, sameElse⟩ := join_some join
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨-, -, _, borrowThen, _, borrowElse, -⟩ := borrowed
  have growsCond := grows_atomOperand low.scope cond low.before _ _ condOk
  have growsThen := lowerExp_grows thenBranch low.scope low.dest afterCond _ _ thenOk
  have coreWidth := before.inv.runOk.coreWidth
  have soundIte := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundIte
  simp only [Exp.eval, coreWidth] at eval soundIte
  cases condValue : cond.evalScalar width st.cells .bool with
  | none => simp [condValue] at eval
  | some
    n =>
    have condEval : cond.eval width st.cells = some (.scalar .bool n) := by
      cases hev : cond.eval width st.cells <;>
        simp only [Atom.evalScalar, hev, reduceCtorEq] at condValue
      rename_i v; cases v <;> simp only [reduceCtorEq] at condValue
      split at condValue <;> simp only [Option.some.injEq, reduceCtorEq] at condValue
      next eq => rw [eq, condValue]
    obtain ⟨fuelCond, fstCond, execCond, fresh, opWord⟩ :=
      atomOperand_word (before.inv.tick) condOk condEval
    rw [condValue] at eval
    match n, eval with
    | 1,
      eval =>
      obtain ⟨o, ends, finish⟩ :=
        branch_ends (branchLow := ⟨low.scope, low.dest, afterCond, afterThen, thenCode⟩) simThen
          ⟨thenOk, growsCond, lowerExp_grows _ _ _ _ _ _ elseOk, typedThen, sameThen,
            ⟨_, borrowThen⟩, by sites_within⟩
          before fresh (fun visit mem => soundIte visit (by simp [condValue, mem])) eval
      obtain ⟨-, fuel, ran⟩ :=
        Ends.seq_normal (Reaches.tick fst 1)
          (Ends.seq_normal ⟨fuelCond, execCond⟩
            (Ends.ite_true (cond := op)
              (by simp [opWord]; rcases width.valid with h | h <;> simp [h]) ends))
      exact
        ⟨fuel, by
          rw [← code, ran]; exact finish⟩
    | 0,
      eval =>
      obtain ⟨o, ends, finish⟩ :=
        branch_ends (branchLow := ⟨low.scope, low.dest, afterThen, low.after, elseCode⟩) simElse
          ⟨elseOk, growsCond.trans growsThen, Alloc.Grows.refl _, typedElse, sameElse,
            ⟨_, borrowElse⟩, by sites_within⟩
          before fresh (fun visit mem => soundIte visit (by simp [condValue, mem])) eval
      obtain ⟨-, fuel, ran⟩ :=
        Ends.seq_normal (Reaches.tick fst 1)
          (Ends.seq_normal ⟨fuelCond, execCond⟩
            (Ends.ite_false (cond := op) (by simp [opWord]) ends))
      exact
        ⟨fuel, by
          rw [← code, ran]; exact finish⟩
    | k + 2, eval => simp at eval

end Millipede.Lower.Sim
