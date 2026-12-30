module

public import Millipede.Compile.LowerSimCopy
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

/-- Shared state tuple for lemmas parameterized by a single `Inv` relation. This is data. -/
public structure InvStateCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc
  /-- Core state -/
  state : State
  /-- Flat state -/
  flatState : Flat.State width.bits

/-- Shared context for expression simulation lemmas starting from `Before`. This is data. -/
public structure ExpSimCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered expression bundle -/
  low : Lowered
  /-- type- and borrow-checked expression bundle -/
  chk : Checked
  /-- Core state before the expression -/
  state : State
  /-- Flat state before the expression -/
  flatState : Flat.State width.bits

/-- Named projection of a normal `Finish` proof into its four components. This is proof-only
evidence. -/
public structure NormalFinish {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (ty : Option Ty) (dest : Dest) (fst₀ fst : Flat.State width.bits) (val : Val)
    (st : Core.State) : Prop where
  /-- untouched cells, slots, and memory stay as before -/
  keeps : Keeps run scope alloc ty dest fst₀ fst
  /-- the checked type is `some t` and unit type implies unit value -/
  hasTy : ∃ t, ty = some t ∧ (t = .unit → val = .unit)
  /-- the simulation invariant holds after execution -/
  inv : Inv run scope alloc st fst
  /-- the destination cell holds the produced value -/
  holds :
    ∀ t cell,
      ty = some t → destCell fst t dest = some cell → Holds width (homeIn run scope) fst cell val

/-- Shared header parameters for unpacking `Finish` into `NormalFinish` or `ReturnFinishView`.
This is data. -/
public structure FinishQuery (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator state at term entry -/
  alloc : Alloc
  /-- checked expression type -/
  ty : Option Ty
  /-- destination descriptor -/
  dest : Dest
  /-- Flat state before the term -/
  fstBefore : Flat.State width.bits

/-- A normal `Finish` decomposes into its four named `NormalFinish` fields. -/
public theorem NormalFinish.of_finish {width : Width} {q : FinishQuery width}
    {fst : Flat.State width.bits} {val : Val} {st : Core.State}
    (h : Finish q.run q.scope q.alloc q.ty q.dest q.fstBefore ⟨.normal val, st⟩ (.normal fst)) :
    NormalFinish q.run q.scope q.alloc q.ty q.dest q.fstBefore fst val st := by
  dsimp only [Finish] at h
  obtain ⟨keeps, hNorm⟩ := h
  obtain ⟨hasTy, inv, holds⟩ := hNorm
  exact ⟨keeps, hasTy, inv, holds⟩

/-- Named projection of a returning `Finish` proof. This is proof-only evidence. -/
public structure ReturnFinishView {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (out : Core.Outcome) (val : Val) (vals : List (Word width.bits)) (fst : Flat.State width.bits) :
    Prop where
  /-- the Core outcome is a return of `val` -/
  sigEq : out.signal = .ret val
  /-- `vals` represent `val` in the return state -/
  returns : Returns run scope val vals fst.mem
  /-- the simulation invariant holds at the return state -/
  inv : Inv run scope alloc out.state fst

/-- A returning `Finish` exposes the returned Core value and `ReturnFinishView`. -/
public theorem ReturnFinishView.of_finish {width : Width} {q : FinishQuery width}
    {fst : Flat.State width.bits} {out : Core.Outcome} {vals : List (Word width.bits)}
    (h : Finish q.run q.scope q.alloc q.ty q.dest q.fstBefore out (.ret vals fst)) :
    ∃ val, ReturnFinishView q.run q.scope q.alloc out val vals fst := by
  dsimp only [Finish] at h
  obtain ⟨val, hRet⟩ := h
  obtain ⟨sigEq, returns, inv⟩ := hRet
  exact ⟨val, sigEq, returns, inv⟩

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
  have codeEq : low.code = (Flat.Stmt.tick 1).seq (Flat.Stmt.br 2) :=
    lowered_jump (by simpa [lowerExp_brk] using before.lowered)
  refine ⟨2, ?_⟩
  rw [codeEq]
  exact ⟨Keeps.tick, .inl ⟨rfl, rfl⟩, before.inv.tick⟩

/-- A `continue` expression simulates by charging one unit of cost and branching with `br 0`. -/
public theorem cont_sim (width : Width) : ExpSim width .cont := by
  intro run low chk st fst out before eval
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  have codeEq : low.code = (Flat.Stmt.tick 1).seq (Flat.Stmt.br 0) :=
    lowered_jump (by simpa [lowerExp_cont] using before.lowered)
  refine ⟨2, ?_⟩
  rw [codeEq]
  exact ⟨Keeps.tick, .inr ⟨rfl, rfl⟩, before.inv.tick⟩

/-! ## Sequences -/

/-- Extracts the second expression's typing from `Check.typeOf` of a sequence when the first
finishes with some type. -/
private theorem seq_typed_second {ctx : Check.Ctx} {first second : Exp} {ty₁ ty : Option Ty}
    (h : Check.typeOf ctx (.seq first second) = .ok ty) (h₁ : Check.typeOf ctx first = .ok ty₁) :
    ∀ t, ty₁ = some t → Check.typeOf ctx second = .ok ty := by
  intro t hSome
  obtain ⟨ty', h', hRest⟩ := simExBind_ok (by simpa only [Check.typeOf] using h)
  rw [h₁, Except.ok.injEq] at h'
  subst h'
  subst hSome
  dsimp only at hRest
  split at hRest
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  · exact hRest

/-- Continuation of `seq_sim` when the first term finishes normally. -/
private theorem seq_sim_normal {width : Width} {first second : Exp}
    (simSecond : ExpSim width second) :
    ∀ {run : Run width} {low : Lowered} {chk : Checked} {st st₁ : State}
      {fst : Flat.State width.bits} {out : Outcome} {mid : Alloc} {c₁ c₂ : Flat.Stmt}
      {ty₁ : Option Ty} {v₁ : Val} {f₁ : Nat},
      Before run low chk (.seq first second) st fst →
        Flat.Stmt.seq (.tick 1) (c₁.seq c₂) = low.code →
        low.before.Grows mid →
        Check.typeOf chk.ctx first = .ok ty₁ →
        lowerExp low.scope second low.dest mid = .ok (c₂, low.after) →
        (∃ r, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter second = .ok r) →
        first.eval run.core st.tick = some ⟨.normal v₁, st₁⟩ →
        second.eval run.core st₁ = some out →
        Finish run low.scope low.before ty₁ .none { fst with cost := fst.cost + 1 }
          ⟨.normal v₁, st₁⟩ (Flat.exec run.flat f₁ c₁ { fst with cost := fst.cost + 1 }) →
        ∃ fuel,
          Finish run low.scope low.before chk.ty low.dest fst out
            (Flat.exec run.flat fuel low.code fst) := by
  intro run low chk st st₁ fst out mid c₁ c₂ ty₁ v₁ f₁ before codeEq g₁ hTy₁ h₂ hBor₂ eval₁ eval
    fin₁
  have soundSeq := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundSeq
  generalize ex₁ : Flat.exec run.flat f₁ c₁ _ = flat₁ at fin₁
  cases flat₁ with
  | branch _ _
  | ret _ _
  | stuck
  | outOfFuel => simp [Finish] at fin₁
  | normal
    fst₁ =>
    have norm₁ := NormalFinish.of_finish (q := ⟨run, low.scope, low.before, ty₁, .none, _⟩) fin₁
    have keeps₁ := norm₁.keeps.restart (fst₀ := fst) rfl rfl
    obtain ⟨t₁, hSome, _⟩ := norm₁.hasTy
    have dest₂ := fun t ht => (before.dest t ht).keep keeps₁ g₁
    obtain ⟨f₂, fin₂⟩ :=
      simSecond run ⟨low.scope, low.dest, mid, low.after, c₂⟩ chk st₁ fst₁ out
        ⟨h₂, before.fits, before.workFits, seq_typed_second before.typed hTy₁ t₁ hSome, hBor₂,
          before.agrees, before.callees.mono (by sites_within),
          norm₁.inv.realloc (before.inv.allocated.grow g₁), fun v m =>
          soundSeq v (List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa [eval₁] using m))),
          fun t ht => (dest₂ t ht).1⟩
        eval
    refine ⟨max f₁ f₂ + 2, ?_⟩
    rw [← codeEq, exec_tick,
      exec_seq_normal ⟨⟨run.flat, c₁, { fst with cost := fst.cost + 1 }⟩, c₂, f₁, f₂, fst₁, _⟩ ex₁
        rfl fin₂.fueled]
    exact fin₂.after ⟨keeps₁.weaken, g₁, before.inv.allocated, fun t ht => (dest₂ t ht).2⟩

/-- A sequence simulates when its two terms do. The first term runs with no destination, and
when it finishes normally the second runs from the state it leaves and its finish is the
sequence's. -/
public theorem seq_sim (width : Width) {first second : Exp} (simFirst : ExpSim width first)
    (simSecond : ExpSim width second) : ExpSim width (.seq first second) := by
  intro run low chk st fst out before eval
  obtain ⟨c₁, mid, h₁⟩ := simBind_ok (by simpa only [lowerExp_seq] using before.lowered)
  obtain ⟨c₂, _, h₂⟩ := simBind_ok h₁.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 h₂.2
  simp only [seqs] at codeEq
  obtain ⟨ty₁, hTy₁, _⟩ := simExBind_ok (by simpa only [Check.typeOf] using before.typed)
  obtain ⟨_, hBor⟩ := before.borrowed
  obtain ⟨_, hBor₁, hBor₂⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using hBor)
  have g₁ := simGrows_lowerExp h₁.1
  have g₂ := simGrows_lowerExp h₂.1
  have soundSeq := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundSeq
  simp only [Exp.eval] at eval
  cases eval₁ : first.eval run.core st.tick with
  | none => simp [eval₁] at eval
  | some
    out₁ =>
    obtain ⟨f₁, fin₁⟩ :=
      simFirst run ⟨low.scope, .none, low.before, mid, c₁⟩
        ⟨chk.ctx, ty₁, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩ st.tick
        { fst with cost := fst.cost + 1 } out₁
        ⟨h₁.1, Nat.le_trans g₂.size before.fits, Nat.le_trans g₂.work before.workFits, hTy₁,
          ⟨_, hBor₁⟩, before.agrees, before.callees.mono (by sites_within), before.inv.tick,
          fun v m => soundSeq v (List.mem_cons_of_mem _ (List.mem_append_left _ m)), fun _ _ =>
          DestOk.none⟩
        eval₁
    rw [eval₁] at eval
    obtain ⟨sig, st₁⟩ := out₁
    cases sig with
    | brk
    | cont
    | ret v =>
      simp only [Option.some.injEq] at eval
      subst eval
      obtain ⟨fin, stops⟩ := fin₁.stop (by simp)
      refine ⟨f₁ + 2, ?_⟩
      rw [← codeEq, exec_tick,
        exec_seq_stop ⟨⟨run.flat, c₁, { fst with cost := fst.cost + 1 }⟩, c₂, f₁, _⟩ rfl stops]
      exact fin.restart rfl rfl
    | normal v₁ =>
      exact seq_sim_normal simSecond before codeEq g₁ hTy₁ h₂.1 ⟨_, hBor₂⟩ eval₁ eval fin₁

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

/-- Lowering, typing, borrowing, and call-site evidence for one branch of a conditional or switch
expression. This is proof-only evidence. -/
public structure IteBranch (low : Lowered) (chk : Checked) (whole branch : Exp)
    (branchLow : Lowered) (ty : Option Ty) : Prop where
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
-- readability-allow: binders (public LowerSimControlProofs API called by LowerCtExpr)
public theorem Keeps.then {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst₀ fst₁ fst₂ : Flat.State width.bits} (first : Keeps run scope alloc none .none fst₀ fst₁)
    (second : Keeps run scope alloc none .none fst₁ fst₂) :
    Keeps run scope alloc none .none fst₀ fst₂ :=
  first.trans second (Alloc.Grows.refl _) (by simp [destReads])

/-- Data identifying one branch execution inside a branching term. This is data. -/
public structure BranchState (width : Width) where
  /-- the enclosing function run -/
  run : Run width
  /-- the lowered enclosing term -/
  low : Lowered
  /-- the type- and borrow-checked enclosing term -/
  chk : Checked
  /-- the enclosing Core expression -/
  whole : Exp
  /-- the selected branch Core expression -/
  branch : Exp
  /-- the lowered selected branch -/
  branchLow : Lowered
  /-- the checked type of the selected branch -/
  branchTy : Option Ty
  /-- the Core state before the enclosing term -/
  st : State
  /-- the Flat state before the enclosing term -/
  fst : Flat.State width.bits
  /-- the Flat state after the tick and condition code -/
  fstAfter : Flat.State width.bits
  /-- the Core outcome of the selected branch -/
  out : Core.Outcome

/-- Proof premises showing that a selected branch is ready to run after the tick and temporary
condition code. This is proof-only evidence. -/
public structure BranchReady {width : Width} (state : BranchState width) : Prop where
  /-- lowering, typing, borrowing, and call-site evidence for the branch -/
  part : IteBranch state.low state.chk state.whole state.branch state.branchLow state.branchTy
  /-- pre-state invariant for the enclosing term -/
  before : Before state.run state.low state.chk state.whole state.st state.fst
  /-- the condition code modified only temporaries -/
  fresh : OnlyFresh state.low.before { state.fst with cost := state.fst.cost + 1 } state.fstAfter
  /-- every visit inside the selected branch is sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visits state.run.core state.branch state.st.tick,
      VisitOk width state.run.core visit
  /-- the selected branch evaluates to `state.out` -/
  eval : state.branch.eval state.run.core state.st.tick = some state.out

/-- A branch of a term whose code runs it after the tick and code that changes only temporaries
ends as the term finishes, by `Finish.after`. -/
public theorem branch_ends {width : Width} (state : BranchState width)
    (sim : ExpSim width state.branch) (ready : BranchReady state) :
    ∃ o,
      Ends state.run.flat state.branchLow.code state.fstAfter o ∧
        Finish state.run state.low.scope state.low.before state.chk.ty state.low.dest state.fst
          state.out o := by
  have keeps :
    Keeps state.run state.low.scope state.low.before none .none state.fst state.fstAfter :=
    Keeps.tick.then ready.fresh.keeps
  have dest := fun t ht => (ready.before.dest t ht).keep keeps ready.part.growsBefore
  obtain ⟨fuel, finish⟩ :=
    sim state.run
      ⟨state.low.scope, state.low.dest, state.branchLow.before, state.branchLow.after,
        state.branchLow.code⟩
      ⟨state.chk.ctx, state.branchTy, state.chk.loans, state.chk.liveAfter⟩ state.st.tick
      state.fstAfter state.out
      { lowered := ready.part.lowered
        fits := Nat.le_trans ready.part.growsAfter.size ready.before.fits
        workFits := Nat.le_trans ready.part.growsAfter.work ready.before.workFits
        typed := ready.part.typed, borrowed := ready.part.borrowed, agrees := ready.before.agrees
        callees := ready.before.callees.mono ready.part.sites
        inv :=
          (ready.fresh.inv ready.before.inv.tick).realloc
            (ready.before.inv.allocated.grow ready.part.growsBefore)
        sound := ready.sound, dest := fun t ht => (dest t (ready.part.same t ht)).1 } ready.eval
  exact
    ⟨_, ⟨finish.fueled, fuel, rfl⟩,
      (finish.retype ready.part.same).after
        ⟨keeps, ready.part.growsBefore, ready.before.inv.allocated, fun t ht => (dest t ht).2⟩⟩

/-! ## Conditionals -/

/-- The common type of two branches is each one's whenever that is some type. -/
public theorem join_some {a b c : Option Ty} {what : String} (h : Check.join a b what = .ok c) :
    (∀ t, a = some t → c = some t) ∧ ∀ t, b = some t → c = some t := by
  unfold Check.join at h
  cases a <;> cases b <;> dsimp only at h
  · exact ⟨nofun, nofun⟩
  · simp only [Except.ok.injEq] at h
    refine ⟨nofun, fun _ ht => ?_⟩
    rw [← h, ht]
  · simp only [Except.ok.injEq] at h
    refine ⟨fun _ ht => ?_, nofun⟩
    rw [← h, ht]
  · split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
    next eq =>
      refine ⟨fun _ ht => ?_, fun _ ht => ?_⟩
      · cases ht
        exact h.symm
      · cases ht
        rw [← h, beq_iff_eq.1 eq]

/-- A successful boolean `Atom.evalScalar` implies `Atom.eval` returns `.scalar .bool`. -/
private theorem evalScalar_bool_eval {width : Width} {cells : List Val} {cond : Atom} {n : Nat}
    (h : cond.evalScalar width cells .bool = some n) :
    cond.eval width cells = some (.scalar .bool n) := by
  cases hev : cond.eval width cells <;> simp only [Atom.evalScalar, hev, reduceCtorEq] at h
  rename_i v
  cases v <;> simp only [reduceCtorEq] at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  next eq => rw [eq, h]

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

/-- A conditional simulates when its branches do. The condition's code changes only temporaries
and leaves the condition's word in its operand, so the Flat `ite` runs the branch Core runs, and
`branch_ends` gives that branch's finish as the conditional's. -/
public theorem ite_sim (width : Width) {cond : Atom} {thenBranch elseBranch : Exp}
    (simThen : ExpSim width thenBranch) (simElse : ExpSim width elseBranch) :
    ExpSim width (.ite cond thenBranch elseBranch) := by
  intro run low chk st fst out before eval
  obtain ⟨cRes, a₁, hCond⟩ := simBind_ok (by simpa only [lowerExp_ite] using before.lowered)
  obtain ⟨tCode, a₂, hThen⟩ := simBind_ok hCond.2
  obtain ⟨eCode, a₃, hElse⟩ := simBind_ok hThen.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hElse.2
  simp only [seqs] at codeEq
  obtain ⟨_, _, hAfterC⟩ := simExBind_ok (by simpa only [Check.typeOf] using before.typed)
  obtain ⟨tyT, hTyT, hAfterT⟩ := simExBind_ok hAfterC
  obtain ⟨tyE, hTyE, hJoin⟩ := simExBind_ok hAfterT
  obtain ⟨sameT, sameE⟩ := join_some hJoin
  obtain ⟨_, hBor⟩ := before.borrowed
  obtain ⟨_, _, hBorC⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using hBor)
  obtain ⟨_, hBorT, hBorT'⟩ := simExBind_ok hBorC
  obtain ⟨_, hBorE, _⟩ := simExBind_ok hBorT'
  have soundIte := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundIte
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval soundIte
  cases condVal : cond.evalScalar width st.cells .bool with
  | none => simp [condVal] at eval
  | some
    n =>
    have hPhase := FreshPhase.of_atomOperand before.inv.tick hCond.1 (evalScalar_bool_eval condVal)
    rw [condVal] at eval
    obtain ⟨o, ends, fin⟩ :=
      hPhase.then_ends (goal := Finish run low.scope low.before chk.ty low.dest fst out)
        (tailCode := .ite cRes.2 tCode eCode) fun fstC freshC opWord => by
        match n, eval with
        | 1,
          eval =>
          obtain ⟨o, ends, fin⟩ :=
            branch_ends
              ⟨run, low, chk, _, thenBranch, ⟨low.scope, low.dest, a₁, a₂, tCode⟩, tyT, st, fst,
                fstC, out⟩
              simThen
              ⟨⟨hThen.1, simGrows_atomOperand hCond.1, simGrows_lowerExp hElse.1, hTyT, sameT,
                  ⟨_, hBorT⟩, by sites_within⟩,
                before, freshC, fun v m => soundIte v (by simp [condVal, m]), eval⟩
          have nz : cRes.2.eval fstC.frame ≠ 0 := by
            rw [opWord]
            rcases width.valid with h | h <;> simp [h]
          exact ⟨o, Ends.ite_true ⟨run.flat, cRes.2, tCode, eCode, fstC, o⟩ nz ends, fin⟩
        | 0,
          eval =>
          obtain ⟨o, ends, fin⟩ :=
            branch_ends
              ⟨run, low, chk, _, elseBranch, ⟨low.scope, low.dest, a₂, low.after, eCode⟩, tyE, st,
                fst, fstC, out⟩
              simElse
              ⟨⟨hElse.1, (simGrows_atomOperand hCond.1).trans (simGrows_lowerExp hThen.1),
                  Alloc.Grows.refl _, hTyE, sameE, ⟨_, hBorE⟩, by sites_within⟩,
                before, freshC, fun v m => soundIte v (by simp [condVal, m]), eval⟩
          exact ⟨o, Ends.ite_false (by simp [opWord]) ends, fin⟩
        | _ + 2, eval => simp at eval
    obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) ends
    exact ⟨fuel, by simpa only [← codeEq, ran] using fin⟩

end Millipede.Lower.Sim
