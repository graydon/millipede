module

public import Millipede.Compile.LowerSimInv
public import Millipede.Compile.LowerSimFresh
public import Millipede.Compile.LowerSimScope
public import Millipede.Compile.LowerSimBytes

/-!
# Proofs of the simulation of control

`brk_sim` and `cont_sim` prove that `break` and `continue` simulate, because they change only the
step count and the cost, which `Inv` does not mention. `seq_sim` runs a sequence's first term with
no destination and its second into the sequence's, and `ite_sim` runs the branch Core runs after
the condition's code, which changes only temporaries, by `branch_ends`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The parts of a term make only the term's calls, which `simp` sees from the term's sites. -/
macro "sites_within" : tactic => `(tactic| exact ⟨fun _ h => by simp [callSites, h],
  fun _ h => by simp [externSites, h], fun _ h => by simp [syscallSites, h]⟩)

/-- The code of `break` or `continue` that `lower` accepts: one unit of cost and a branch. -/
theorem lowered_jump {scope : Scope} {before after : Alloc} {code : Flat.Stmt} {depth : Nat}
    {msg : String} (h : (if scope.inLoop = true then
      (pure ((Flat.Stmt.tick 1).seq (Flat.Stmt.br depth)) : M Flat.Stmt) else refuse msg) before =
        .ok (code, after)) : code = (Flat.Stmt.tick 1).seq (Flat.Stmt.br depth) := by
  split at h
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.1.symm
  · simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

/-- `break` simulates: its code charges one unit and branches by `br 2`. -/
theorem brk_sim (width : Width) : ExpSim width .brk := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  exact ⟨2, by rw [lowered_jump lowered]; exact ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
    .inl ⟨rfl, rfl⟩, before.inv.tick 1⟩⟩

/-- `continue` simulates: its code charges one unit and branches by `br 0`. -/
theorem cont_sim (width : Width) : ExpSim width .cont := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  exact ⟨2, by rw [lowered_jump lowered]; exact ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
    .inr ⟨rfl, rfl⟩, before.inv.tick 1⟩⟩

/-! ## Sequences -/

/-- How the type checker sees a sequence: its first term has a type, and when that type is some
type the second term has the sequence's type, and otherwise so does the sequence. -/
theorem typed_seq {ctx : Check.Ctx} {first second : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.seq first second) = .ok ty) :
    ∃ tyFirst, Check.typeOf ctx first = .ok tyFirst ∧ (tyFirst = none → ty = none) ∧
      ∀ t, tyFirst = some t → Check.typeOf ctx second = .ok ty := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨tyFirst, typed, rest⟩ := h
  refine ⟨tyFirst, typed, fun none => ?_, fun t some => ?_⟩ <;> subst_vars
  · simp only [pure, Except.pure, Except.ok.injEq] at rest; exact rest.symm
  · simp only at rest; split at rest
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
    · exact rest

/-- A sequence simulates when its two terms do. The first term runs with no destination, and
when it finishes normally the second runs from the state it leaves and its finish is the
sequence's. -/
theorem seq_sim (width : Width) {first second : Exp} (simFirst : ExpSim width first)
    (simSecond : ExpSim width second) : ExpSim width (.seq first second) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok, M.pure_ok, seqs] at lowered
  obtain ⟨codeFirst, mid, lowFirst, codeSecond, _, lowSecond, code, rfl⟩ := lowered
  obtain ⟨tyFirst, typedFirst, -, typedSecond⟩ := typed_seq before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨_, borrowFirst, borrowSecond⟩ := borrowed
  have growsFirst := lowerExp_grows first low.scope .none low.before _ _ lowFirst
  have growsSecond := lowerExp_grows second low.scope low.dest mid _ _ lowSecond
  have visitsSeq := Borrow.NoAlias.visits.eq_def run.core (.seq first second) st
  simp only [Exp.eval] at eval
  cases evalFirst : first.eval run.core st.tick with
  | none => simp [evalFirst] at eval
  | some outFirst =>
  obtain ⟨fuelFirst, finishFirst⟩ := simFirst run ⟨low.scope, .none, low.before, mid, codeFirst⟩
    ⟨chk.ctx, tyFirst, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩ .fresh
    st.tick { fst with cost := fst.cost + 1 } _
    { lowered := lowFirst, fits := Nat.le_trans growsSecond.size before.fits, typed := typedFirst
      borrowed := ⟨_, borrowFirst⟩, agrees := before.agrees
      callees := before.callees.mono (by sites_within), inv := before.inv.tick 1
      sound := fun visit mem => before.sound visit (by
        rw [visitsSeq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      dest := fun _ _ => DestOk.none } evalFirst
  rw [evalFirst] at eval
  obtain ⟨signal, stFirst⟩ := outFirst
  cases signal with
  | normal v =>
    -- the first term finished normally, so its Flat code fell through
    generalize execFirst : Flat.exec run.flat fuelFirst codeFirst _ = flatFirst at finishFirst
    cases flatFirst with
    | branch _ _ | ret _ _ | stuck | outOfFuel => simp [Finish] at finishFirst
    | normal fstFirst =>
    obtain ⟨keepsFirst, ⟨tFirst, isSome, -⟩, invFirst, -⟩ := finishFirst
    replace keepsFirst := keepsFirst.restart (fst₀ := fst) rfl rfl
    have destSecond := fun t ht => (before.dest t ht).keep keepsFirst growsFirst
    obtain ⟨fuelSecond, finishSecond⟩ := simSecond run ⟨low.scope, low.dest, mid, low.after,
      codeSecond⟩ ⟨chk.ctx, chk.ty, chk.loans, chk.liveAfter⟩ target stFirst fstFirst _
      { lowered := lowSecond, fits := before.fits, typed := typedSecond tFirst isSome
        borrowed := ⟨_, borrowSecond⟩, agrees := before.agrees
        callees := before.callees.mono (by sites_within)
        inv := invFirst.realloc (before.inv.allocated.grow growsFirst)
        sound := fun visit mem => before.sound visit (by
          rw [visitsSeq]; refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
          simp only [evalFirst]; exact mem)
        dest := fun t ht => (destSecond t ht).1 } eval
    refine ⟨max fuelFirst fuelSecond + 2, ?_⟩
    rw [← code, exec_tick, exec_seq_normal execFirst rfl finishSecond.fueled]
    exact finishSecond.after ⟨keepsFirst.weaken, growsFirst, before.inv.allocated,
      fun t ht => (destSecond t ht).2⟩
  | brk | cont | ret v =>
    simp only [Option.some.injEq] at eval
    subst eval
    obtain ⟨finish, stops⟩ := finishFirst.stop (by simp)
    exact ⟨fuelFirst + 2, by
      rw [← code, exec_tick, exec_seq_stop rfl stops]; exact finish.restart rfl rfl⟩

/-! ## Branches -/

theorem Ends.ite_true {w : Nat} {ctx : Flat.Ctx w} {cond : Flat.Operand} {a b : Flat.Stmt}
    {st : Flat.State w} {out : Flat.Outcome w} (nonzero : cond.eval st.frame ≠ 0)
    (h : Ends ctx a st out) : Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h
  ⟨fueled, fuel + 1, by simp only [Flat.exec, nonzero, ↓reduceIte]; exact e⟩

/-- A branch of a term: lowered into the term's destination with an allocation state between the
term's, checked in its context with a type that is the term's whenever it is some type, and
making only the term's calls. This is proof-only evidence. -/
structure IteBranch (low : Lowered) (chk : Checked) (whole branch : Exp) (branchLow : Lowered)
    (ty : Option Ty) : Prop where
  /-- the branch was lowered into the term's destination -/
  lowered : lowerExp low.scope branch low.dest branchLow.before =
    .ok (branchLow.code, branchLow.after)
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

/-- What a branch of a term starts from: the term's lowering, checker's view and destination,
the Core state after the term's tick and the Flat state `fst₀` after its tick, related by `Inv`,
and a later Flat state `fst'` that differs from it only in temporaries. This is proof-only
evidence. -/
structure BranchStart {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (target : Target) (st : Core.State) (fst₀ fst' : Flat.State width.bits) : Prop where
  /-- the states are related -/
  inv : Inv run low.scope low.before st fst₀
  /-- the checker's context describes the scope -/
  agrees : Agrees low.scope chk.ctx
  /-- the destination may receive the term's value -/
  dest : ∀ t, chk.ty = some t → DestOk run low.scope low.before fst₀ t low.dest target
  /-- the data block holds what the term allocates -/
  fits : low.after.dataMax ≤ run.dataBytes
  /-- the later state differs only in temporaries -/
  fresh : OnlyFresh low.before fst₀ fst'

/-- A branch of a term that its code runs after code that changes only temporaries ends as the
term finishes, by `Finish.after`. -/
theorem branch_ends {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {whole e : Exp} {branchLow : Lowered} {ty : Option Ty} {target : Target} {st : Core.State}
    {fst₀ fst' : Flat.State width.bits} {out : Core.Outcome} (sim : ExpSim width e)
    (part : IteBranch low chk whole e branchLow ty)
    (start : BranchStart run low chk target st fst₀ fst') (callees : Callees run whole)
    (sound : ∀ visit ∈ Borrow.NoAlias.visits run.core e st, visit.sound width)
    (eval : e.eval run.core st = some out) :
    ∃ o, Ends run.flat branchLow.code fst' o ∧
      Finish run low.scope low.before chk.ty low.dest target fst₀ out o := by
  have keeps := start.fresh.keeps (run := run) (scope := low.scope) (ty := none)
  have dest := fun t ht => (start.dest t ht).keep keeps part.growsBefore
  obtain ⟨fuel, finish⟩ := sim run ⟨low.scope, low.dest, branchLow.before, branchLow.after,
      branchLow.code⟩ ⟨chk.ctx, ty, chk.loans, chk.liveAfter⟩ target st fst' out
    { lowered := part.lowered, fits := Nat.le_trans part.growsAfter.size start.fits
      typed := part.typed, borrowed := part.borrowed, agrees := start.agrees
      callees := callees.mono part.sites
      inv := (start.fresh.inv start.inv).realloc (start.inv.allocated.grow part.growsBefore)
      sound, dest := fun t ht => (dest t (part.same t ht)).1 } eval
  exact ⟨_, ⟨finish.fueled, fuel, rfl⟩, (finish.retype part.same).after
    ⟨keeps, part.growsBefore, start.inv.allocated, fun t ht => (dest t ht).2⟩⟩

/-- A destination stays one after the tick, which changes only the cost. -/
theorem Before.destTick {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {e : Exp} {target : Target} {st : Core.State} {fst : Flat.State width.bits}
    (before : Before run low chk e target st fst) :
    ∀ t, chk.ty = some t →
      DestOk run low.scope low.before { fst with cost := fst.cost + 1 } t low.dest target :=
  fun t ht => ((before.dest t ht).keep (ty' := none) (fst' := { fst with cost := fst.cost + 1 })
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (Alloc.Grows.refl _)).1

/-! ## Conditionals -/

/-- The common type of two branches is each one's whenever that is some type. -/
theorem join_some {a b c : Option Ty} {what : String} (h : Check.join a b what = .ok c) :
    (∀ t, a = some t → c = some t) ∧ ∀ t, b = some t → c = some t := by
  unfold Check.join at h; split at h <;> (try split at h) <;> simp_all

/-- A conditional simulates when its branches do. The condition's code changes only temporaries
and leaves the condition's word in its operand, so the Flat `ite` runs the branch Core runs, and
`branch_ends` gives that branch's finish as the conditional's. -/
theorem ite_sim (width : Width) {cond : Atom} {thenBranch elseBranch : Exp}
    (simThen : ExpSim width thenBranch) (simElse : ExpSim width elseBranch) :
    ExpSim width (.ite cond thenBranch elseBranch) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok, M.pure_ok, seqs] at lowered
  obtain ⟨⟨condCode, op⟩, afterCond, condOk, thenCode, afterThen, thenOk, elseCode, _, elseOk,
    code, rfl⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok] at typed
  obtain ⟨-, -, tyThen, typedThen, tyElse, typedElse, join⟩ := typed
  obtain ⟨sameThen, sameElse⟩ := join_some join
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨-, -, _, borrowThen, _, borrowElse, -⟩ := borrowed
  have growsCond := grows_atomOperand low.scope cond low.before _ _ condOk
  have growsThen := lowerExp_grows thenBranch low.scope low.dest afterCond _ _ thenOk
  have coreWidth := before.inv.runOk.coreWidth
  have bits := before.inv.runOk.bits
  have soundIte := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundIte
  simp only [Exp.eval, coreWidth] at eval soundIte
  cases condValue : cond.evalScalar width st.cells .bool with
  | none => simp [condValue] at eval
  | some n =>
  have condEval : cond.eval width st.cells = some (.scalar .bool n) := by
    unfold Atom.evalScalar at condValue; split at condValue <;> simp_all
  obtain ⟨fuelCond, fstCond, execCond, fresh, opWord⟩ :=
    atomOperand_word (before.inv.tick 1) condOk condEval
  have start : BranchStart run low chk target st.tick _ fstCond :=
    ⟨before.inv.tick 1, before.agrees, before.destTick, before.fits, fresh⟩
  rw [condValue] at eval
  match n, eval with
  | 1, eval =>
    obtain ⟨o, ends, finish⟩ := branch_ends
      (branchLow := ⟨low.scope, low.dest, afterCond, afterThen, thenCode⟩)
      simThen ⟨thenOk, growsCond, lowerExp_grows _ _ _ _ _ _ elseOk, typedThen, sameThen,
        ⟨_, borrowThen⟩, by sites_within⟩ start before.callees
      (fun visit mem => soundIte visit (by simp [condValue, mem])) eval
    obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal
      ⟨fuelCond, execCond⟩ (Ends.ite_true (cond := op) (by simp [opWord, bits]) ends))
    exact ⟨fuel, by rw [← code, ran]; exact finish.restart rfl rfl⟩
  | 0, eval =>
    obtain ⟨o, ends, finish⟩ := branch_ends
      (branchLow := ⟨low.scope, low.dest, afterThen, low.after, elseCode⟩)
      simElse ⟨elseOk, growsCond.trans growsThen, Alloc.Grows.refl _, typedElse, sameElse,
        ⟨_, borrowElse⟩, by sites_within⟩ start before.callees
      (fun visit mem => soundIte visit (by simp [condValue, mem])) eval
    obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal
      ⟨fuelCond, execCond⟩ (Ends.ite_false (cond := op) (by simp [opWord]) ends))
    exact ⟨fuel, by rw [← code, ran]; exact finish.restart rfl rfl⟩
  | k + 2, eval => simp at eval

end Millipede.Lower.Sim
