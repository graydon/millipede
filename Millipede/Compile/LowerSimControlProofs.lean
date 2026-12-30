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

/-- Lowered and checked context of one compound expression. This is data. -/
private structure ExprContext where
  /-- the lowered expression record -/
  low : Lowered
  /-- the type- and borrow-checked expression record -/
  chk : Checked

/-- Lowered pieces and intermediate type unpacked from a sequence term. This is data. -/
private structure SeqParts where
  /-- lowered Flat code of the first expression -/
  codeFirst : Flat.Stmt
  /-- lowered Flat code of the second expression -/
  codeSecond : Flat.Stmt
  /-- allocator state between the two expressions -/
  mid : Alloc
  /-- checked type of the first expression -/
  tyFirst : Option Ty

/-- Lowering, typing, borrowing, and allocator-growth evidence for both parts of a sequence. This
is proof-only evidence. -/
private structure SeqPartsOk (ctx : ExprContext) (first second : Exp) (parts : SeqParts) :
    Prop where
  /-- first expression lowers into `.none` -/
  lowFirst : lowerExp ctx.low.scope first .none ctx.low.before = .ok (parts.codeFirst, parts.mid)
  /-- second expression lowers into the sequence's destination -/
  lowSecond :
    lowerExp ctx.low.scope second ctx.low.dest parts.mid = .ok (parts.codeSecond, ctx.low.after)
  /-- the sequence's lowered code ticks then runs both parts -/
  codeEq : ctx.low.code = (Flat.Stmt.tick 1).seq (parts.codeFirst.seq parts.codeSecond)
  /-- first expression type-checks to `parts.tyFirst` -/
  typedFirst : Check.typeOf ctx.chk.ctx first = .ok parts.tyFirst
  /-- second expression type-checks when the first finishes normally -/
  typedSecond : ∀ t, parts.tyFirst = some t → Check.typeOf ctx.chk.ctx second = .ok ctx.chk.ty
  /-- first expression passes the borrow checker -/
  borrowFirst :
    ∃ targets,
      Borrow.borrowExp ctx.chk.ctx ctx.chk.loans
          (ctx.chk.liveAfter ++ Borrow.usedLevels ctx.chk.ctx second) first =
        .ok targets
  /-- second expression passes the borrow checker -/
  borrowSecond :
    ∃ targets, Borrow.borrowExp ctx.chk.ctx ctx.chk.loans ctx.chk.liveAfter second = .ok targets
  /-- lowering the first expression grows the allocator -/
  growsFirst : Alloc.Grows ctx.low.before parts.mid
  /-- lowering the second expression grows the allocator -/
  growsSecond : Alloc.Grows parts.mid ctx.low.after

/-- Lowering, typing, and borrowing of a sequence decompose into `SeqParts` and `SeqPartsOk`. -/
private theorem seq_parts {ctx : ExprContext} {first second : Exp}
    (lowered :
      lowerExp ctx.low.scope (.seq first second) ctx.low.dest ctx.low.before =
        .ok (ctx.low.code, ctx.low.after))
    (typed : Check.typeOf ctx.chk.ctx (.seq first second) = .ok ctx.chk.ty)
    (borrowed :
      ∃ targets,
        Borrow.borrowExp ctx.chk.ctx ctx.chk.loans ctx.chk.liveAfter (.seq first second) =
          .ok targets) :
    ∃ parts : SeqParts, SeqPartsOk ctx first second parts := by
  simp only [lowerExp_seq] at lowered
  obtain ⟨codeFirst, mid, hFirst⟩ := simBind_ok lowered
  obtain ⟨codeSecond, afterSecond, hSecond⟩ := simBind_ok hFirst.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hSecond.2
  subst afterEq
  simp only [seqs] at codeEq
  simp only [Check.typeOf] at typed
  obtain ⟨tyFirst, hTypedFirst, hTypedSecond⟩ := simExBind_ok typed
  have typedSecond : ∀ t, tyFirst = some t → Check.typeOf ctx.chk.ctx second = .ok ctx.chk.ty := by
    intro t ht
    subst ht
    dsimp only at hTypedSecond
    split at hTypedSecond
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hTypedSecond
    · exact hTypedSecond
  obtain ⟨_, hBorrow⟩ := borrowed
  simp only [Borrow.borrowExp] at hBorrow
  obtain ⟨targetsFirst, hBorrowFirst, hBorrowSecond⟩ := simExBind_ok hBorrow
  exact
    ⟨⟨codeFirst, codeSecond, mid, tyFirst⟩,
      { lowFirst := hFirst.1
        lowSecond := hSecond.1
        codeEq := codeEq.symm
        typedFirst := hTypedFirst
        typedSecond
        borrowFirst := ⟨targetsFirst, hBorrowFirst⟩
        borrowSecond := ⟨_, hBorrowSecond⟩
        growsFirst := simGrows_lowerExp hFirst.1
        growsSecond := simGrows_lowerExp hSecond.1 }⟩

/-- Inputs for running the second expression of a sequence after the first finishes normally. This
is data. -/
private structure SeqSecondState (width : Width) where
  /-- the enclosing function run -/
  run : Run width
  /-- the lowered and checked sequence context -/
  ctx : ExprContext
  /-- the unpacked parts of the sequence -/
  parts : SeqParts
  /-- the first expression of the sequence -/
  first : Exp
  /-- the second expression of the sequence -/
  second : Exp
  /-- the Core state before the sequence -/
  st : State
  /-- the Core value produced by the first expression -/
  valFirst : Val
  /-- the Core state after the first expression -/
  stFirst : State
  /-- the Flat state before the sequence -/
  fst : Flat.State width.bits
  /-- the Flat state after the first expression -/
  fstFirst : Flat.State width.bits
  /-- fuel used by the first expression -/
  fuelFirst : Nat
  /-- final Core outcome of the sequence -/
  out : Core.Outcome

/-- Proof obligations connecting the first expression's normal finish to the second expression of a
sequence. This is proof-only evidence. -/
private structure SeqSecondReady {width : Width} (s : SeqSecondState width) : Prop where
  /-- unpacked lowering, typing, and borrowing of the sequence -/
  partsOk : SeqPartsOk s.ctx s.first s.second s.parts
  /-- pre-state invariant for the sequence -/
  before : Before s.run s.ctx.low s.ctx.chk (.seq s.first s.second) s.st s.fst
  /-- the first expression evaluates normally to `s.stFirst` -/
  evalFirst : s.first.eval s.run.core s.st.tick = some ⟨.normal s.valFirst, s.stFirst⟩
  /-- the first expression's Flat code executes to `s.fstFirst` -/
  execFirst :
    Flat.exec s.run.flat s.fuelFirst s.parts.codeFirst { s.fst with cost := s.fst.cost + 1 } =
      .normal s.fstFirst
  /-- the first expression's normal finish satisfies `Finish` -/
  finishFirst :
    Finish s.run s.ctx.low.scope s.ctx.low.before s.parts.tyFirst .none
      { s.fst with cost := s.fst.cost + 1 } ⟨.normal s.valFirst, s.stFirst⟩ (.normal s.fstFirst)
  /-- the second expression evaluates to `s.out` -/
  evalSecond : s.second.eval s.run.core s.stFirst = some s.out

/-- The first expression's normal finish decomposes into a `NormalFinish` bundle. -/
private theorem SeqSecondReady.normalFirst {width : Width} {s : SeqSecondState width}
    (ready : SeqSecondReady s) :
    NormalFinish s.run s.ctx.low.scope s.ctx.low.before s.parts.tyFirst .none
      { s.fst with cost := s.fst.cost + 1 } s.fstFirst s.valFirst s.stFirst :=
  NormalFinish.of_finish (q :=
    ⟨s.run, s.ctx.low.scope, s.ctx.low.before, s.parts.tyFirst, .none,
      { s.fst with cost := s.fst.cost + 1 }⟩)
    ready.finishFirst

/-- When the first expression of a sequence finishes normally, running the second expression
completes the sequence simulation. -/
private theorem seq_second_step {width : Width} (s : SeqSecondState width)
    (simSecond : ExpSim width s.second) (ready : SeqSecondReady s) :
    ∃ fuel,
      Finish s.run s.ctx.low.scope s.ctx.low.before s.ctx.chk.ty s.ctx.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.ctx.low.code s.fst) := by
  have normalFirst := ready.normalFirst
  have keepsFirst := normalFirst.keeps.restart (fst₀ := s.fst) rfl rfl
  obtain ⟨_, isSome, _⟩ := normalFirst.hasTy
  have destSecond := fun t ht => (ready.before.dest t ht).keep keepsFirst ready.partsOk.growsFirst
  have typedSecond : Check.typeOf s.ctx.chk.ctx s.second = .ok s.ctx.chk.ty :=
    ready.partsOk.typedSecond _ isSome
  have visitsSeq := Borrow.NoAlias.visits.eq_def s.run.core (.seq s.first s.second) s.st
  obtain ⟨fuelSecond, finishSecond⟩ :=
    simSecond s.run
      ⟨s.ctx.low.scope, s.ctx.low.dest, s.parts.mid, s.ctx.low.after, s.parts.codeSecond⟩
      ⟨s.ctx.chk.ctx, s.ctx.chk.ty, s.ctx.chk.loans, s.ctx.chk.liveAfter⟩ s.stFirst s.fstFirst s.out
      { lowered := ready.partsOk.lowSecond, fits := ready.before.fits
        workFits := ready.before.workFits, typed := typedSecond
        borrowed := ready.partsOk.borrowSecond, agrees := ready.before.agrees
        callees := ready.before.callees.mono (by sites_within)
        inv := normalFirst.inv.realloc (ready.before.inv.allocated.grow ready.partsOk.growsFirst)
        sound := fun visit mem =>
          ready.before.sound visit
            (by
              rw [visitsSeq]
              refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
              simp only [ready.evalFirst]
              exact mem)
        dest := fun t ht => (destSecond t ht).1 } ready.evalSecond
  refine ⟨max s.fuelFirst fuelSecond + 2, ?_⟩
  rw [ready.partsOk.codeEq, exec_tick,
    exec_seq_normal
      ⟨⟨s.run.flat, s.parts.codeFirst, { s.fst with cost := s.fst.cost + 1 }⟩, s.parts.codeSecond,
        s.fuelFirst, fuelSecond, s.fstFirst,
        Flat.exec s.run.flat fuelSecond s.parts.codeSecond s.fstFirst⟩
      ready.execFirst rfl finishSecond.fueled]
  exact
    finishSecond.after
      ⟨keepsFirst.weaken, ready.partsOk.growsFirst, ready.before.inv.allocated, fun t ht =>
        (destSecond t ht).2⟩

/-- A sequence simulates when its two terms do. The first term runs with no destination, and
when it finishes normally the second runs from the state it leaves and its finish is the
sequence's. -/
public theorem seq_sim (width : Width) {first second : Exp} (simFirst : ExpSim width first)
    (simSecond : ExpSim width second) : ExpSim width (.seq first second) := by
  intro run low chk st fst out before eval
  let ctx : ExprContext := ⟨low, chk⟩
  obtain ⟨parts, partsOk⟩ := seq_parts (ctx := ctx) before.lowered before.typed before.borrowed
  have visitsSeq := Borrow.NoAlias.visits.eq_def run.core (.seq first second) st
  simp only [Exp.eval] at eval
  cases evalFirst : first.eval run.core st.tick with
  | none => simp [evalFirst] at eval
  | some outFirst =>
    -- run the first expression with no destination after the sequence's tick
    obtain ⟨fuelFirst, finishFirst⟩ :=
      simFirst run ⟨low.scope, .none, low.before, parts.mid, parts.codeFirst⟩
        ⟨chk.ctx, parts.tyFirst, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩
        st.tick { fst with cost := fst.cost + 1 } outFirst
        { lowered := partsOk.lowFirst, fits := Nat.le_trans partsOk.growsSecond.size before.fits
          typed := partsOk.typedFirst
          workFits := Nat.le_trans partsOk.growsSecond.work before.workFits
          borrowed := partsOk.borrowFirst, agrees := before.agrees
          callees := before.callees.mono (by sites_within), inv := before.inv.tick
          sound := fun visit mem =>
            before.sound visit
              (by
                rw [visitsSeq]
                exact List.mem_cons_of_mem _ (List.mem_append_left _ mem))
          dest := fun _ _ => DestOk.none } evalFirst
    rw [evalFirst] at eval
    obtain ⟨signal, stFirst⟩ := outFirst
    cases signal with
    | normal valFirst =>
      -- the first term finished normally, so its Flat code fell through
      generalize execFirst : Flat.exec run.flat fuelFirst parts.codeFirst _ =
        flatFirst at finishFirst
      cases flatFirst with
      | branch _ _
      | ret _ _
      | stuck
      | outOfFuel => simp [Finish] at finishFirst
      | normal fstFirst =>
        exact
          seq_second_step
            ⟨run, ctx, parts, first, second, st, valFirst, stFirst, fst, fstFirst, fuelFirst, out⟩
            simSecond ⟨partsOk, before, evalFirst, execFirst, finishFirst, eval⟩
    | brk
    | cont
    | ret v =>
      -- early exit from the first expression becomes the sequence's exit
      simp only [Option.some.injEq] at eval
      subst eval
      obtain ⟨finish, stops⟩ := finishFirst.stop (by simp)
      refine ⟨fuelFirst + 2, ?_⟩
      rw [partsOk.codeEq, exec_tick,
        exec_seq_stop
          ⟨⟨run.flat, parts.codeFirst, { fst with cost := fst.cost + 1 }⟩, parts.codeSecond,
            fuelFirst,
            Flat.exec run.flat fuelFirst parts.codeFirst { fst with cost := fst.cost + 1 }⟩
          rfl stops]
      exact finish.restart rfl rfl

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

/-- Lowered pieces and branch types unpacked from a conditional term. This is data. -/
private structure IteParts where
  /-- lowered Flat code evaluating the condition operand -/
  condCode : Flat.Stmt
  /-- operand holding the evaluated condition -/
  condOp : Flat.Operand
  /-- allocator state after lowering the condition -/
  afterCond : Alloc
  /-- lowered Flat code of the then-branch -/
  thenCode : Flat.Stmt
  /-- allocator state after lowering the then-branch -/
  afterThen : Alloc
  /-- lowered Flat code of the else-branch -/
  elseCode : Flat.Stmt
  /-- checked type of the then-branch -/
  tyThen : Option Ty
  /-- checked type of the else-branch -/
  tyElse : Option Ty

/-- Lowering, typing, borrowing, and allocator-growth evidence for a conditional term. This is
proof-only evidence. -/
private structure ItePartsOk (ctx : ExprContext) (cond : Atom) (thenBranch elseBranch : Exp)
    (parts : IteParts) : Prop where
  /-- condition operand lowers cleanly -/
  condOk :
    atomOperand ctx.low.scope cond ctx.low.before =
      .ok ((parts.condCode, parts.condOp), parts.afterCond)
  /-- then-branch lowers cleanly -/
  thenOk :
    lowerExp ctx.low.scope thenBranch ctx.low.dest parts.afterCond =
      .ok (parts.thenCode, parts.afterThen)
  /-- else-branch lowers cleanly -/
  elseOk :
    lowerExp ctx.low.scope elseBranch ctx.low.dest parts.afterThen =
      .ok (parts.elseCode, ctx.low.after)
  /-- overall conditional code ticks, computes the condition, and branches -/
  codeEq :
    ctx.low.code =
      (Flat.Stmt.tick 1).seq (parts.condCode.seq (.ite parts.condOp parts.thenCode parts.elseCode))
  /-- then-branch type-checks to `parts.tyThen` -/
  typedThen : Check.typeOf ctx.chk.ctx thenBranch = .ok parts.tyThen
  /-- else-branch type-checks to `parts.tyElse` -/
  typedElse : Check.typeOf ctx.chk.ctx elseBranch = .ok parts.tyElse
  /-- then-branch type agrees with the conditional's type when normal -/
  sameThen : ∀ t, parts.tyThen = some t → ctx.chk.ty = some t
  /-- else-branch type agrees with the conditional's type when normal -/
  sameElse : ∀ t, parts.tyElse = some t → ctx.chk.ty = some t
  /-- then-branch passes the borrow checker -/
  borrowThen :
    ∃ targets, Borrow.borrowExp ctx.chk.ctx ctx.chk.loans ctx.chk.liveAfter thenBranch = .ok targets
  /-- else-branch passes the borrow checker -/
  borrowElse :
    ∃ targets, Borrow.borrowExp ctx.chk.ctx ctx.chk.loans ctx.chk.liveAfter elseBranch = .ok targets
  /-- lowering the condition grows the allocator -/
  growsCond : Alloc.Grows ctx.low.before parts.afterCond
  /-- lowering the then-branch grows the allocator -/
  growsThen : Alloc.Grows parts.afterCond parts.afterThen
  /-- lowering the else-branch grows the allocator -/
  growsElse : Alloc.Grows parts.afterThen ctx.low.after

/-- Lowering, typing, and borrowing of a conditional decompose into `IteParts` and
`ItePartsOk`. -/
private theorem ite_parts {ctx : ExprContext} {cond : Atom} {thenBranch elseBranch : Exp}
    (lowered :
      lowerExp ctx.low.scope (.ite cond thenBranch elseBranch) ctx.low.dest ctx.low.before =
        .ok (ctx.low.code, ctx.low.after))
    (typed : Check.typeOf ctx.chk.ctx (.ite cond thenBranch elseBranch) = .ok ctx.chk.ty)
    (borrowed :
      ∃ targets,
        Borrow.borrowExp ctx.chk.ctx ctx.chk.loans ctx.chk.liveAfter
            (.ite cond thenBranch elseBranch) =
          .ok targets) :
    ∃ parts : IteParts, ItePartsOk ctx cond thenBranch elseBranch parts := by
  simp only [lowerExp_ite] at lowered
  obtain ⟨condRes, afterCond, hCond⟩ := simBind_ok lowered
  obtain ⟨thenCode, afterThen, hThen⟩ := simBind_ok hCond.2
  obtain ⟨elseCode, afterElse, hElse⟩ := simBind_ok hThen.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hElse.2
  subst afterEq
  simp only [seqs] at codeEq
  simp only [Check.typeOf] at typed
  obtain ⟨_, _, hAfterCond⟩ := simExBind_ok typed
  obtain ⟨tyThen, hTypedThen, hAfterThen⟩ := simExBind_ok hAfterCond
  obtain ⟨tyElse, hTypedElse, hJoin⟩ := simExBind_ok hAfterThen
  obtain ⟨sameThen, sameElse⟩ := join_some hJoin
  obtain ⟨_, hBorrow⟩ := borrowed
  simp only [Borrow.borrowExp] at hBorrow
  obtain ⟨_, _, hBorrowAfterCond⟩ := simExBind_ok hBorrow
  obtain ⟨targetsThen, hBorrowThen, hBorrowAfterThen⟩ := simExBind_ok hBorrowAfterCond
  obtain ⟨targetsElse, hBorrowElse, _⟩ := simExBind_ok hBorrowAfterThen
  exact
    ⟨⟨condRes.1, condRes.2, afterCond, thenCode, afterThen, elseCode, tyThen, tyElse⟩,
      { condOk := hCond.1
        thenOk := hThen.1
        elseOk := hElse.1
        codeEq := codeEq.symm
        typedThen := hTypedThen
        typedElse := hTypedElse
        sameThen, sameElse
        borrowThen := ⟨targetsThen, hBorrowThen⟩
        borrowElse := ⟨targetsElse, hBorrowElse⟩
        growsCond := grows_atomOperand ctx.low.scope cond ctx.low.before _ _ hCond.1
        growsThen := simGrows_lowerExp hThen.1
        growsElse := simGrows_lowerExp hElse.1 }⟩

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

/-- Sequencing the tick, condition evaluation, and conditional branch outcome gives the final
`Finish` for a conditional expression. -/
private theorem ite_compose {width : Width} {s : BranchState width} {parts : IteParts}
    (codeEq :
      s.low.code =
        (Flat.Stmt.tick 1).seq
          (parts.condCode.seq (.ite parts.condOp parts.thenCode parts.elseCode)))
    (reachCond : Reaches s.run.flat parts.condCode { s.fst with cost := s.fst.cost + 1 } s.fstAfter)
    (iteEnds :
      ∃ o,
        Ends s.run.flat (.ite parts.condOp parts.thenCode parts.elseCode) s.fstAfter o ∧
          Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out o) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  obtain ⟨o, ends, finish⟩ := iteEnds
  obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick s.fst 1) (Ends.seq_normal reachCond ends)
  refine ⟨fuel, ?_⟩
  rw [codeEq, ran]
  exact finish

/-- The then-branch of a lowered conditional satisfies `IteBranch`. -/
private theorem ItePartsOk.thenPart {ctx : ExprContext} {cond : Atom} {thenBranch elseBranch : Exp}
    {parts : IteParts} (ok : ItePartsOk ctx cond thenBranch elseBranch parts) :
    IteBranch ctx.low ctx.chk (.ite cond thenBranch elseBranch) thenBranch
      ⟨ctx.low.scope, ctx.low.dest, parts.afterCond, parts.afterThen, parts.thenCode⟩
      parts.tyThen :=
  ⟨ok.thenOk, ok.growsCond, ok.growsElse, ok.typedThen, ok.sameThen, ok.borrowThen, by sites_within⟩

/-- The else-branch of a lowered conditional satisfies `IteBranch`. -/
private theorem ItePartsOk.elsePart {ctx : ExprContext} {cond : Atom} {thenBranch elseBranch : Exp}
    {parts : IteParts} (ok : ItePartsOk ctx cond thenBranch elseBranch parts) :
    IteBranch ctx.low ctx.chk (.ite cond thenBranch elseBranch) elseBranch
      ⟨ctx.low.scope, ctx.low.dest, parts.afterThen, ctx.low.after, parts.elseCode⟩ parts.tyElse :=
  ⟨ok.elseOk, ok.growsCond.trans ok.growsThen, Alloc.Grows.refl _, ok.typedElse, ok.sameElse,
    ok.borrowElse, by sites_within⟩

/-- A conditional simulates when its branches do. The condition's code changes only temporaries
and leaves the condition's word in its operand, so the Flat `ite` runs the branch Core runs, and
`branch_ends` gives that branch's finish as the conditional's. -/
public theorem ite_sim (width : Width) {cond : Atom} {thenBranch elseBranch : Exp}
    (simThen : ExpSim width thenBranch) (simElse : ExpSim width elseBranch) :
    ExpSim width (.ite cond thenBranch elseBranch) := by
  intro run low chk st fst out before eval
  let ctx : ExprContext := ⟨low, chk⟩
  obtain ⟨parts, partsOk⟩ := ite_parts (ctx := ctx) before.lowered before.typed before.borrowed
  have coreWidth := before.inv.runOk.coreWidth
  have soundIte := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundIte
  simp only [Exp.eval, coreWidth] at eval soundIte
  cases condValue : cond.evalScalar width st.cells .bool with
  | none => simp [condValue] at eval
  | some
    n =>
    obtain ⟨fstCond, condRun⟩ :=
      atomOperand_word_view
        ⟨⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩, parts.afterCond,
          cond, parts.condCode, parts.condOp, .bool, n⟩
        before.inv.tick partsOk.condOk (evalScalar_bool_eval condValue)
    have opWord :
      parts.condOp.eval fstCond.frame = BitVec.ofNat width.bits (Core.Scalar.bool.word width n) :=
      condRun.word
    rw [condValue] at eval
    match n, eval with
    | 1, eval =>
      -- condition is true, so run the then-branch
      obtain ⟨o, ends, finish⟩ :=
        branch_ends
          ⟨run, low, chk, .ite cond thenBranch elseBranch, thenBranch,
            ⟨low.scope, low.dest, parts.afterCond, parts.afterThen, parts.thenCode⟩, parts.tyThen,
            st, fst, fstCond, out⟩
          simThen
          ⟨partsOk.thenPart, before, condRun.fresh, fun visit mem =>
            soundIte visit (by simp [condValue, mem]), eval⟩
      have nonzero : parts.condOp.eval fstCond.frame ≠ 0 := by
        simp only [opWord]
        rcases width.valid with h | h <;> simp [h]
      exact
        ite_compose partsOk.codeEq condRun.reach
          ⟨o,
            Ends.ite_true ⟨run.flat, parts.condOp, parts.thenCode, parts.elseCode, fstCond, o⟩
              nonzero ends,
            finish⟩
    | 0, eval =>
      -- condition is false, so run the else-branch
      obtain ⟨o, ends, finish⟩ :=
        branch_ends
          ⟨run, low, chk, .ite cond thenBranch elseBranch, elseBranch,
            ⟨low.scope, low.dest, parts.afterThen, low.after, parts.elseCode⟩, parts.tyElse, st,
            fst, fstCond, out⟩
          simElse
          ⟨partsOk.elsePart, before, condRun.fresh, fun visit mem =>
            soundIte visit (by simp [condValue, mem]), eval⟩
      have iteEnds :=
        Ends.ite_false (a := parts.thenCode) (cond := parts.condOp) (by simp [opWord]) ends
      exact ite_compose partsOk.codeEq condRun.reach ⟨o, iteEnds, finish⟩
    | _ + 2, eval => simp at eval

end Millipede.Lower.Sim
