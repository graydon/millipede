module

public import Millipede.Compile.LowerSimScope
import Millipede.Compile.LowerSimCopy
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

/-- A successful monadic bind in `M` yields an intermediate value, allocator state, and proofs for
both steps. -/
public theorem simBind_ok {α β : Type} {step : M α} {cont : α → M β} {before after : Alloc}
    {result : β} (h : (step >>= cont) before = .ok (result, after)) :
    ∃ value mid, step before = .ok (value, mid) ∧ cont value mid = .ok (result, after) :=
  M.bind_ok.1 h

/-- A successful `Except.bind` yields an intermediate value and proofs for both steps. -/
public theorem simExBind_ok {ε α β : Type} {step : Except ε α} {cont : α → Except ε β} {result : β}
    (h : (step >>= cont) = .ok result) : ∃ value, step = .ok value ∧ cont value = .ok result :=
  except_bind_ok.1 h

/-- Binding `freshSlot` before a continuation passes `before.nextSlot` and bumps `nextSlot` by one. -/
public theorem simFresh_bind_ok {α : Type} {cont : Nat → M α} {before after : Alloc} {result : α}
    (h : (freshSlot >>= cont) before = .ok (result, after)) :
    cont before.nextSlot { before with nextSlot := before.nextSlot + 1 } = .ok (result, after) := by
  obtain ⟨slot, mid, hBind⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind.1
  exact hBind.2

/-- Lowering an atom operand grows the allocator monotonically. -/
public theorem simGrows_atomOperand {scope : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand} (h : atomOperand scope atom before = .ok (res, after)) :
    Alloc.Grows before after :=
  grows_atomOperand scope atom before res after h

/-- Lowering a wide atom pair grows the allocator monotonically. -/
public theorem simGrows_atomWide {scope : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand × Flat.Operand}
    (h : atomWide scope atom before = .ok (res, after)) : Alloc.Grows before after :=
  grows_atomWide scope atom before res after h

/-- Lowering an expression grows the allocator monotonically. -/
public theorem simGrows_lowerExp {scope : Scope} {exp : Exp} {dest : Dest} {before after : Alloc}
    {code : Flat.Stmt} (h : lowerExp scope exp dest before = .ok (code, after)) :
    Alloc.Grows before after :=
  lowerExp_grows exp scope dest before code after h

/-- Lowering an atom source grows the allocator monotonically. -/
public theorem simGrows_atomSrc {scope : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Src × Ty} (h : atomSrc scope atom before = .ok (res, after)) :
    Alloc.Grows before after :=
  grows_atomSrc scope atom before res after h

/-- Allocating data bytes in the frame grows the allocator monotonically. -/
public theorem simGrows_allocData {width : Width} {ty : Ty} {before after : Alloc} {off : Nat}
    (h : allocData width ty before = .ok (off, after)) : Alloc.Grows before after :=
  grows_allocData width ty before off after h

/-- Lowering `break` or `continue` succeeds only inside a loop and emits one tick plus a branch. -/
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
  · obtain ⟨rfl, -⟩ := M.pure_ok.1 h
    rfl
  · exact (M.refuse_ok.1 h).elim

/-- A `break` expression simulates by charging one unit of cost and branching with `br 2`. -/
public theorem brk_sim (width : Width) : ExpSim width .brk := by
  intro run low chk st fst out before eval
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  rw [lowered_jump (code := low.code) (depth := 2) (by simpa [lowerExp_brk] using before.lowered)]
  exact ⟨2, Keeps.tick, .inl ⟨rfl, rfl⟩, before.inv.tick⟩

/-- A `continue` expression simulates by charging one unit of cost and branching with `br 0`. -/
public theorem cont_sim (width : Width) : ExpSim width .cont := by
  intro run low chk st fst out before eval
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  rw [lowered_jump (code := low.code) (depth := 0) (by simpa [lowerExp_cont] using before.lowered)]
  exact ⟨2, Keeps.tick, .inr ⟨rfl, rfl⟩, before.inv.tick⟩

/-! ## Sequences -/

/-- Unpacks type-checking of a sequence into the first term's type and the second term's type
whenever the first finishes normally. -/
private theorem seq_typed {ctx : Check.Ctx} {first second : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.seq first second) = .ok ty) :
    ∃ tyFirst,
      Check.typeOf ctx first = .ok tyFirst ∧
        ∀ t, tyFirst = some t → Check.typeOf ctx second = .ok ty := by
  obtain ⟨tyFirst, hFirst, hSecond⟩ := simExBind_ok (by simpa [Check.typeOf] using h)
  refine ⟨tyFirst, hFirst, fun t ht => ?_⟩
  subst ht
  dsimp only at hSecond
  split at hSecond
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hSecond
  · exact hSecond

/-- Context for an early exit from the first expression of a `seq`. This is data. -/
private structure SeqStopCtx (width : Width) where
  /-- enclosing expression simulation context -/
  base : ExpSimCtx width
  /-- lowered Flat code of the first expression -/
  codeFirst : Flat.Stmt
  /-- lowered Flat code of the second expression -/
  codeSecond : Flat.Stmt
  /-- checked type of the first expression -/
  tyFirst : Option Ty
  /-- Core outcome of the first expression -/
  out : Core.Outcome
  /-- fuel used to run `codeFirst` -/
  fuelFirst : Nat

/-- Unpacks a `seq` whose first expression exits early via `break`, `continue`, or `return`. -/
private theorem seq_stop_finish {width : Width} {s : SeqStopCtx width}
    (codeEq : Flat.Stmt.seq (.tick 1) (.seq s.codeFirst s.codeSecond) = s.base.low.code)
    (finFirst :
      Finish s.base.run s.base.low.scope s.base.low.before s.tyFirst .none
        { s.base.flatState with cost := s.base.flatState.cost + 1 } s.out
        (Flat.exec s.base.run.flat s.fuelFirst s.codeFirst
          { s.base.flatState with cost := s.base.flatState.cost + 1 }))
    (notNorm : ∀ v, s.out.signal ≠ .normal v) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨fin, stops⟩ := finFirst.stop notNorm
  refine ⟨s.fuelFirst + 2, ?_⟩
  rw [← codeEq, exec_tick,
    exec_seq_stop ⟨⟨s.base.run.flat, s.codeFirst, _⟩, s.codeSecond, s.fuelFirst, _⟩ rfl stops]
  exact fin.restart rfl rfl

/-- A sequence simulates when its two terms do. The first term runs with no destination, and
when it finishes normally the second runs from the state it leaves and its finish is the
sequence's. -/
public theorem seq_sim (width : Width) {first second : Exp} (simFirst : ExpSim width first)
    (simSecond : ExpSim width second) : ExpSim width (.seq first second) := by
  intro run low chk st fst out before eval
  obtain ⟨codeFirst, mid, hFirst⟩ := simBind_ok (by simpa only [lowerExp_seq] using before.lowered)
  obtain ⟨codeSecond, _, hSecond⟩ := simBind_ok hFirst.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hSecond.2
  simp only [seqs] at codeEq
  have gFirst := simGrows_lowerExp hFirst.1
  have gSecond := simGrows_lowerExp hSecond.1
  obtain ⟨tyFirst, hTyFirst, hTySecond⟩ := seq_typed before.typed
  obtain ⟨_, hBorrow⟩ := before.borrowed
  obtain ⟨tFirst, hBFirst, hBSecond⟩ :=
    simExBind_ok (by simpa only [Borrow.borrowExp] using hBorrow)
  simp only [Exp.eval] at eval
  cases evalFirst : first.eval run.core st.tick with
  | none => simp [evalFirst] at eval
  | some
    outFirst =>
    obtain ⟨fuelFirst, finFirst⟩ :=
      simFirst run ⟨low.scope, .none, low.before, mid, codeFirst⟩
        ⟨chk.ctx, tyFirst, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩ st.tick
        { fst with cost := fst.cost + 1 } outFirst
        ⟨hFirst.1, Nat.le_trans gSecond.size before.fits, Nat.le_trans gSecond.work before.workFits,
          hTyFirst, ⟨tFirst, hBFirst⟩, before.agrees, before.callees.mono (by sites_within),
          before.inv.tick, fun v m => before.sound v (by simp [Borrow.NoAlias.visits, m]),
          fun _ _ => DestOk.none⟩
        evalFirst
    rw [evalFirst] at eval
    match outFirst, eval with
    | ⟨.normal _, stFirst⟩,
      eval =>
      generalize execFirst : Flat.exec run.flat fuelFirst codeFirst _ = flatFirst at finFirst
      match flatFirst, finFirst with
      | .normal fstFirst,
        ⟨kFirst, ⟨_, ht₁, _⟩, invFirst,
          _⟩ =>
        have keepsFirst := kFirst.restart (fst₀ := fst) rfl rfl
        have destSecond := fun t ht => (before.dest t ht).keep keepsFirst gFirst
        obtain ⟨fuelSecond, finSecond⟩ :=
          simSecond run ⟨low.scope, low.dest, mid, low.after, codeSecond⟩ chk stFirst fstFirst out
            ⟨hSecond.1, before.fits, before.workFits, hTySecond _ ht₁, ⟨_, hBSecond⟩, before.agrees,
              before.callees.mono (by sites_within),
              invFirst.realloc (before.inv.allocated.grow gFirst), fun v m =>
              before.sound v (by simp [Borrow.NoAlias.visits, evalFirst, m]), fun t ht =>
              (destSecond t ht).1⟩
            eval
        obtain ⟨-, fuel, ran⟩ :=
          Ends.seq_normal (Reaches.tick fst 1)
            (Ends.seq_normal ⟨fuelFirst, execFirst⟩ ⟨finSecond.fueled, fuelSecond, rfl⟩)
        exact
          ⟨fuel, by
            simpa only [← codeEq, ran] using
              finSecond.after
                ⟨keepsFirst.weaken, gFirst, before.inv.allocated, fun t ht => (destSecond t ht).2⟩⟩
    | ⟨.brk, _⟩, eval | ⟨.cont, _⟩, eval | ⟨.ret _, _⟩,
      eval =>
      simp only [Option.some.injEq] at eval
      subst eval
      exact
        seq_stop_finish (s :=
          ⟨⟨run, low, chk, st, fst⟩, codeFirst, codeSecond, tyFirst, _, fuelFirst⟩) codeEq finFirst
          (by simp)

/-! ## Branches -/

/-- Context, condition operand, branch statements, starting state, and taken-branch outcome for a
Flat conditional branch step. This is data. -/
public structure FlatIte (bits : Nat) where
  /-- the Flat execution context -/
  ctx : Flat.Ctx bits
  /-- the branch condition operand -/
  cond : Flat.Operand
  /-- the statement run when the condition is nonzero -/
  thenStmt : Flat.Stmt
  /-- the statement run when the condition is zero -/
  elseStmt : Flat.Stmt
  /-- the Flat state before the conditional -/
  state : Flat.State bits
  /-- the Flat outcome produced by the taken branch -/
  outcome : Flat.Outcome bits

/-- A Flat conditional whose condition is nonzero ends with the outcome of its then-branch. -/
public theorem Ends.ite_true {bits : Nat} (ite : FlatIte bits)
    (nonzero : ite.cond.eval ite.state.frame ≠ 0)
    (ends : Ends ite.ctx ite.thenStmt ite.state ite.outcome) :
    Ends ite.ctx (.ite ite.cond ite.thenStmt ite.elseStmt) ite.state ite.outcome := by
  obtain ⟨fueled, fuel, exec⟩ := ends
  refine ⟨fueled, fuel + 1, ?_⟩
  simp only [Flat.exec, nonzero, ↓reduceIte]
  exact exec

/-- What two pieces of code that write no destination leave alone, one after the other, both
leave alone, by `Keeps.trans` with reflexive allocator growth. -/
public theorem Keeps.then {width : Width} {env : SimEnv width}
    {fst₀ fst₁ fst₂ : Flat.State width.bits}
    (first : Keeps env.run env.scope env.alloc none .none fst₀ fst₁)
    (second : Keeps env.run env.scope env.alloc none .none fst₁ fst₂) :
    Keeps env.run env.scope env.alloc none .none fst₀ fst₂ :=
  first.trans second (Alloc.Grows.refl _) (by simp [destReads])

/-- Data identifying one branch execution inside a branching term (`ite` or `switch`). This is
data. -/
public structure BranchState (width : Width) where
  /-- shared expression simulation context for the enclosing term -/
  base : ExpSimCtx width
  /-- the enclosing Core expression -/
  whole : Exp
  /-- the selected branch Core expression -/
  branch : Exp
  /-- the lowered selected branch -/
  branchLow : Lowered
  /-- the checked type of the selected branch -/
  branchTy : Option Ty
  /-- the Flat state after the tick and condition/test code -/
  fstAfter : Flat.State width.bits
  /-- the Core outcome of the selected branch -/
  out : Core.Outcome

/-- Proof premises showing that a selected branch is ready to run after the tick and temporary
condition/test code. This is proof-only evidence. -/
public structure BranchReady {width : Width} (s : BranchState width) : Prop where
  /-- the branch was lowered into the enclosing term's destination -/
  lowered :
    lowerExp s.base.low.scope s.branch s.base.low.dest s.branchLow.before =
      .ok (s.branchLow.code, s.branchLow.after)
  /-- the branch was lowered after the term's start -/
  growsBefore : Alloc.Grows s.base.low.before s.branchLow.before
  /-- and before the term's end -/
  growsAfter : Alloc.Grows s.branchLow.after s.base.low.after
  /-- the branch type-checks to `s.branchTy` -/
  typed : Check.typeOf s.base.chk.ctx s.branch = .ok s.branchTy
  /-- any normal branch type matches the enclosing term's type -/
  same : ∀ t, s.branchTy = some t → s.base.chk.ty = some t
  /-- the branch passes the borrow checker -/
  borrowed :
    ∃ result,
      Borrow.borrowExp s.base.chk.ctx s.base.chk.loans s.base.chk.liveAfter s.branch = .ok result
  /-- the branch makes only calls appearing in `s.whole` -/
  sites : SitesWithin s.branch s.whole
  /-- pre-state invariant for the enclosing term -/
  before : Before s.base.run s.base.low s.base.chk s.whole s.base.state s.base.flatState
  /-- the condition/test code modified only temporaries -/
  fresh :
    OnlyFresh s.base.low.before { s.base.flatState with cost := s.base.flatState.cost + 1 }
      s.fstAfter
  /-- every visit inside the selected branch is sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visits s.base.run.core s.branch s.base.state.tick,
      VisitOk width s.base.run.core visit
  /-- the selected branch evaluates to `s.out` -/
  eval : s.branch.eval s.base.run.core s.base.state.tick = some s.out

/-- A branch of a term whose code runs it after the tick and code that changes only temporaries
ends as the term finishes, by `Finish.after`. -/
public theorem branch_ends {width : Width} (s : BranchState width) (sim : ExpSim width s.branch)
    (ready : BranchReady s) :
    ∃ o,
      Ends s.base.run.flat s.branchLow.code s.fstAfter o ∧
        Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
          s.base.flatState s.out o := by
  have keeps :
    Keeps s.base.run s.base.low.scope s.base.low.before none .none s.base.flatState s.fstAfter :=
    Keeps.then (env := ⟨s.base.run, s.base.low.scope, s.base.low.before⟩) Keeps.tick
      ready.fresh.keeps
  have dest := fun t ht => (ready.before.dest t ht).keep keeps ready.growsBefore
  obtain ⟨fuel, finish⟩ :=
    sim s.base.run
      ⟨s.base.low.scope, s.base.low.dest, s.branchLow.before, s.branchLow.after, s.branchLow.code⟩
      ⟨s.base.chk.ctx, s.branchTy, s.base.chk.loans, s.base.chk.liveAfter⟩ s.base.state.tick
      s.fstAfter s.out
      { lowered := ready.lowered
        fits := Nat.le_trans ready.growsAfter.size ready.before.fits
        workFits := Nat.le_trans ready.growsAfter.work ready.before.workFits
        typed := ready.typed, borrowed := ready.borrowed, agrees := ready.before.agrees
        callees := ready.before.callees.mono ready.sites
        inv :=
          (ready.fresh.inv ready.before.inv.tick).realloc
            (ready.before.inv.allocated.grow ready.growsBefore)
        sound := ready.sound, dest := fun t ht => (dest t (ready.same t ht)).1 } ready.eval
  exact
    ⟨_, ⟨finish.fueled, fuel, rfl⟩,
      (finish.retype ready.same).after
        ⟨keeps, ready.growsBefore, ready.before.inv.allocated, fun t ht => (dest t ht).2⟩⟩

/-! ## Conditionals -/

/-- The common type of two branches is each one's whenever that is some type. -/
public theorem join_some {a b c : Option Ty} {what : String} (h : Check.join a b what = .ok c) :
    (∀ t, a = some t → c = some t) ∧ ∀ t, b = some t → c = some t := by
  unfold Check.join at h
  cases a <;> cases b <;> dsimp only at h
  · exact ⟨nofun, nofun⟩
  · simp only [Except.ok.injEq] at h
    exact ⟨nofun, fun _ ht => h.symm.trans ht⟩
  · simp only [Except.ok.injEq] at h
    exact ⟨fun _ ht => h.symm.trans ht, nofun⟩
  · split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
    next eq =>
      exact
        ⟨fun _ ht => by
          cases ht
          exact h.symm, fun _ ht => by
          cases ht
          rw [← h, beq_iff_eq.1 eq]⟩

/-- Inputs for evaluating a lowered scalar atom operand into a Flat state. This is data. -/
public structure AtomWordQuery (width : Width) where
  /-- state invariant context before lowering the operand -/
  invCtx : InvStateCtx width
  /-- allocator state after lowering the operand -/
  after : Alloc
  /-- scalar atom being lowered -/
  atom : Atom
  /-- lowered Flat code computing the operand -/
  code : Flat.Stmt
  /-- resulting Flat operand -/
  operand : Flat.Operand
  /-- scalar type of the atom -/
  scalar : Core.Scalar
  /-- natural value produced by the atom -/
  val : Nat

/-- Outcome of evaluating a scalar atom operand into a Flat state. This is proof-only evidence. -/
public structure AtomWordOut {width : Width} (query : AtomWordQuery width)
    (fst' : Flat.State width.bits) : Prop where
  /-- operand code reaches `fst'` -/
  reach : Reaches query.invCtx.run.flat query.code query.invCtx.flatState fst'
  /-- only temporaries above `query.invCtx.alloc` changed -/
  fresh : OnlyFresh query.invCtx.alloc query.invCtx.flatState fst'
  /-- operand holds the scalar's word -/
  word : query.operand.eval fst'.frame = BitVec.ofNat width.bits (query.scalar.word width query.val)

/-- The operand produced by `atomOperand` evaluates to the scalar atom's word in `AtomWordOut`. -/
public theorem atomOperand_word_view {width : Width} (query : AtomWordQuery width)
    (inv :
      Inv query.invCtx.run query.invCtx.scope query.invCtx.alloc query.invCtx.state
        query.invCtx.flatState)
    (lowered :
      atomOperand query.invCtx.scope query.atom query.invCtx.alloc =
        .ok ((query.code, query.operand), query.after))
    (value :
      query.atom.eval width query.invCtx.state.cells = some (.scalar query.scalar query.val)) :
    ∃ fst', AtomWordOut query fst' := by
  obtain ⟨fuel, fst', hStep⟩ :=
    atomOperand_word
      ⟨query.invCtx.run, query.invCtx.scope, query.invCtx.alloc, query.invCtx.state,
        query.invCtx.flatState, query.code, query.operand, query.after, query.scalar, query.val⟩
      inv lowered value
  obtain ⟨exec, fresh, word⟩ := hStep
  exact ⟨fst', ⟨fuel, exec⟩, fresh, word⟩

/-- A successful boolean `Atom.evalScalar` implies `Atom.eval` returns `.scalar .bool`. -/
private theorem evalScalar_bool_eval {width : Width} {cells : List Val} {cond : Atom} {n : Nat}
    (h : cond.evalScalar width cells .bool = some n) :
    cond.eval width cells = some (.scalar .bool n) := by
  cases hev : cond.eval width cells <;> simp only [Atom.evalScalar, hev, reduceCtorEq] at h
  rename_i v
  cases v <;> simp only [reduceCtorEq] at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  next eq => rw [eq, h]

/-- Unpacked type and borrow checking evidence for both branches of an `ite`. This is proof-only
evidence. -/
private structure IteChecked (chk : Checked) (thenBranch elseBranch : Exp)
    (tyThen tyElse : Option Ty) : Prop where
  /-- then-branch type-checks to `tyThen` -/
  thenTyped : Check.typeOf chk.ctx thenBranch = .ok tyThen
  /-- any normal then-branch type matches the enclosing conditional's type -/
  thenSame : ∀ t, tyThen = some t → chk.ty = some t
  /-- else-branch type-checks to `tyElse` -/
  elseTyped : Check.typeOf chk.ctx elseBranch = .ok tyElse
  /-- any normal else-branch type matches the enclosing conditional's type -/
  elseSame : ∀ t, tyElse = some t → chk.ty = some t
  /-- then-branch passes borrow checking -/
  thenBorrowed : ∃ r, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter thenBranch = .ok r
  /-- else-branch passes borrow checking -/
  elseBorrowed : ∃ r, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter elseBranch = .ok r

/-- Unpacks type and borrow checking for both branches of an `ite` expression. -/
private theorem ite_checked {chk : Checked} {cond : Atom} {thenBranch elseBranch : Exp}
    (typed : Check.typeOf chk.ctx (.ite cond thenBranch elseBranch) = .ok chk.ty)
    (borrowed :
      ∃ r,
        Borrow.borrowExp chk.ctx chk.loans chk.liveAfter (.ite cond thenBranch elseBranch) =
          .ok r) :
    ∃ tyThen tyElse, IteChecked chk thenBranch elseBranch tyThen tyElse := by
  obtain ⟨_, _, hTy1⟩ := simExBind_ok (by simpa only [Check.typeOf] using typed)
  obtain ⟨tyThen, hTyThen, hTy2⟩ := simExBind_ok hTy1
  obtain ⟨tyElse, hTyElse, hJoin⟩ := simExBind_ok hTy2
  obtain ⟨sameThen, sameElse⟩ := join_some hJoin
  obtain ⟨_, hB0⟩ := borrowed
  obtain ⟨_, _, hB1⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using hB0)
  obtain ⟨tThen, hBThen, hB2⟩ := simExBind_ok hB1
  obtain ⟨tElse, hBElse, _⟩ := simExBind_ok hB2
  exact ⟨tyThen, tyElse, hTyThen, sameThen, hTyElse, sameElse, ⟨tThen, hBThen⟩, ⟨tElse, hBElse⟩⟩

/-- A conditional simulates when its branches do. The condition's code changes only temporaries
and leaves the condition's word in its operand, so the Flat `ite` runs the branch Core runs, and
`branch_ends` gives that branch's finish as the conditional's. -/
public theorem ite_sim (width : Width) {cond : Atom} {thenBranch elseBranch : Exp}
    (simThen : ExpSim width thenBranch) (simElse : ExpSim width elseBranch) :
    ExpSim width (.ite cond thenBranch elseBranch) := by
  intro run low chk st fst out before eval
  obtain ⟨condRes, afterCond, hCond⟩ :=
    simBind_ok (by simpa only [lowerExp_ite] using before.lowered)
  obtain ⟨thenCode, afterThen, hThen⟩ := simBind_ok hCond.2
  obtain ⟨elseCode, _, hElse⟩ := simBind_ok hThen.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hElse.2
  simp only [seqs] at codeEq
  obtain ⟨tyThen, tyElse, hChk⟩ := ite_checked before.typed before.borrowed
  have gCond := simGrows_atomOperand hCond.1
  have soundIte := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundIte
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval soundIte
  cases condValue : cond.evalScalar width st.cells .bool with
  | none => simp [condValue] at eval
  | some
    n =>
    have hCondPh :=
      FreshPhase.of_atomOperand before.inv.tick hCond.1 (evalScalar_bool_eval condValue)
    rw [condValue] at eval
    obtain ⟨o, ends, finish⟩ :=
      hCondPh.then_ends (goal := Finish run low.scope low.before chk.ty low.dest fst out)
        (tailCode := .ite condRes.2 thenCode elseCode) fun fstCond freshCond opWord => by
        match n, eval with
        | 1,
          eval =>
          obtain ⟨o, ends, finish⟩ :=
            branch_ends
              ⟨⟨run, low, chk, st, fst⟩, .ite cond thenBranch elseBranch, thenBranch,
                ⟨low.scope, low.dest, afterCond, afterThen, thenCode⟩, tyThen, fstCond, out⟩
              simThen
              ⟨hThen.1, gCond, simGrows_lowerExp hElse.1, hChk.thenTyped, hChk.thenSame,
                hChk.thenBorrowed, by sites_within, before, freshCond, fun v m =>
                soundIte v (by simp [condValue, m]), eval⟩
          have nonzero : condRes.2.eval fstCond.frame ≠ 0 := by
            simp only [opWord]
            rcases width.valid with h | h <;> simp [h]
          exact
            ⟨o, Ends.ite_true ⟨run.flat, condRes.2, thenCode, elseCode, fstCond, o⟩ nonzero ends,
              finish⟩
        | 0,
          eval =>
          obtain ⟨o, ends, finish⟩ :=
            branch_ends
              ⟨⟨run, low, chk, st, fst⟩, .ite cond thenBranch elseBranch, elseBranch,
                ⟨low.scope, low.dest, afterThen, low.after, elseCode⟩, tyElse, fstCond, out⟩
              simElse
              ⟨hElse.1, gCond.trans (simGrows_lowerExp hThen.1), Alloc.Grows.refl _, hChk.elseTyped,
                hChk.elseSame, hChk.elseBorrowed, by sites_within, before, freshCond, fun v m =>
                soundIte v (by simp [condValue, m]), eval⟩
          exact
            ⟨o, Ends.ite_false (a := thenCode) (cond := condRes.2) (by simp [opWord]) ends, finish⟩
        | _ + 2, eval => simp at eval
    obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) ends
    exact ⟨fuel, by simpa only [← codeEq, ran] using finish⟩

end Millipede.Lower.Sim
