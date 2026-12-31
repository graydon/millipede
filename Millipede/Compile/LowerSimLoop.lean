module

public import Millipede.Compile.LowerSimControlProofs
public import Millipede.Compile.LowerSimLoopCheck
public import Millipede.Compile.LowerSimValueProofs
import Millipede.Compile.LowerSimLimb64

/-!
# The simulation of a loop

`loop_sim` proves that a loop simulates when its body does. `lower` computes the bounds into
header slots and runs a Flat `loop` whose body tests the counter against the bound, stores the
counter into the data block when the body borrows it, runs the body inside a `block`, and
increments the counter. Core runs the loop by `Exp.iterate`.

The simulation tower is proved once over a parametric `CounterRep width ty` across
`ParamLoop.Head.exit`, `enter`, `leave`, `prefix`, `step_continue`, `next`, and `loop`, using
`ScopeBracket.keepsPop`, `ScopeBracket.freshSpan`, `Inv.withLoop`, and `FreshPhase.of_isPure`. It
is instantiated for single-word counters via `LoopCode` and `LoopRun`, re-exporting
`LoopRun.Head.enter`, `LoopRun.Entered.leave`, and `LoopRun.Head.prefix` for `LowerCtExpr`, and
for split 64-bit counters on 32-bit targets via `LoopCodeWide`.
-/

namespace Millipede.Lower

/-- `allocData` gives an offset at or above the data-block top, and moves the top past the
type's bytes from there, leaving the slots alone. -/
public theorem allocData_ok {width : Core.Width} {ty : Core.Ty} {a a' : Alloc} {off : Nat}
    (h : allocData width ty a = .ok (off, a')) :
    a.dataTop ≤ off ∧ a'.dataTop = off + ty.size width ∧ a'.nextSlot = a.nextSlot := by
  simp only [allocData, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Core.Layout.roundUp_ge _ _ (by omega), rfl, rfl⟩

end Millipede.Lower

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Shared loop term, typing, and scope lemmas -/

/-- A Core loop term's components for unpacking its lowering. This is data. -/
public structure LoopTerm where
  /-- counter scalar type -/
  ty : Scalar
  /-- lower bound atom -/
  lo : Atom
  /-- upper bound atom -/
  hi : Atom
  /-- static iteration limit -/
  limit : Nat
  /-- loop body expression -/
  body : Exp

/-- A well-typed loop has type `Unit`, a `usize` or `u64` counter, and a well-typed body in the
extended context with `inLoop` set. -/
public theorem typed_loop {ctx : Check.Ctx} (term : LoopTerm) {t : Option Ty}
    (h : Check.typeOf ctx (.loop term.ty term.lo term.hi term.limit term.body) = .ok t) :
    t = some .unit ∧
      (term.ty = .usize ∨ term.ty = .u64) ∧
      ∃ tyBody,
        Check.typeOf ((ctx.push (.scalar term.ty) .counter).withLoop true) term.body =
          .ok tyBody := by
  obtain ⟨_, hLo⟩ := simExBind_ok (by simpa only [Check.typeOf] using h)
  obtain ⟨_, hHi⟩ := simExBind_ok hLo.2
  have rest := hHi.2
  split at rest
  · next counter =>
      obtain ⟨tyBody, hBody⟩ := simExBind_ok rest
      refine ⟨?_, by simpa only [Bool.or_eq_true, beq_iff_eq] using counter, tyBody, hBody.1⟩
      have hRet := hBody.2
      cases tyBody with
      | none => exact (by simpa [pure, Except.pure] using hRet.symm)
      | some _ =>
        dsimp only at hRet
        split at hRet
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRet
        · exact (by simpa [pure, Except.pure] using hRet.symm)
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-- Context for finishing a `Unit`-typed term whose destination needs no writes. This is data. -/
public structure UnitFinishCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowering scope -/
  scope : Scope
  /-- allocator state before the term -/
  alloc : Alloc
  /-- Core state after the term -/
  st : State
  /-- Flat state before the term -/
  fstBefore : Flat.State width.bits
  /-- Flat state after the term -/
  fstAfter : Flat.State width.bits
  /-- destination for the `Unit` result -/
  dest : Dest

/-- A destination of type `Unit` finishes with `()` once the code before kept what every term
keeps, because nothing needs writing. -/
public theorem finish_unit {width : Width} {c : UnitFinishCtx width}
    (inv : Inv c.run c.scope c.alloc c.st c.fstAfter)
    (keeps : Keeps c.run c.scope c.alloc none .none c.fstBefore c.fstAfter)
    (destOk : DestOk c.run c.scope c.alloc c.fstBefore .unit c.dest) :
    Finish c.run c.scope c.alloc (some .unit) c.dest c.fstBefore ⟨.normal .unit, c.st⟩
      (.normal c.fstAfter) := by
  refine ⟨keeps.weaken, ⟨.unit, rfl, fun _ => rfl⟩, inv, fun t cell ht hc => ?_⟩
  have fits := destOk.fits
  cases ht
  cases hd : c.dest <;> rw [hd] at hc fits <;>
    simp [destCell, destFits, Ty.isWord, Ty.isWide] at hc fits
  subst hc
  exact ⟨[], rfl, rfl⟩

/-- The checker's context with one more variable describes the scope with it. -/
public theorem Agrees.push {scope : Scope} {ctx : Check.Ctx} (h : Agrees scope ctx) (v : Var)
    {binder : Check.Binder} (local_ : (binder == .local) = v.writable) :
    Agrees (scope.push v) (ctx.push v.ty binder)
    where
  width := h.width
  vars := by simp [Scope.push, Check.Ctx.push, h.vars]
  inLoop := h.inLoop
  result := h.result
  resultClass := h.resultClass
  writable := by simp [Scope.push, Check.Ctx.push, h.writable, local_]

/-- Unpacked data for a counter stored in the data block when borrowed by the loop body. This is
data. -/
private structure BorrowedCounterData where
  /-- byte offset inside the data block -/
  off : Nat
  /-- allocator state after `allocData` -/
  afterAlloc : Alloc
  /-- temporary address slot -/
  addrSlot : Nat
  /-- memory access width for the store -/
  memWidth : Flat.Width

/-- Flat state after `.frameAddr b.afterAlloc.nextSlot b.off` writes the data-block address. -/
private abbrev frameAddrState {width : Width} (fstT : Flat.State width.bits)
    (b : BorrowedCounterData) : Flat.State width.bits :=
  { fstT with
    frame :=
      fstT.frame.set b.afterAlloc.nextSlot (BitVec.ofNat width.bits (fstT.frame.dataAddr + b.off)) }

/-- Specification parameters for a borrowed loop counter stored in the data block. This is data. -/
private structure BorrowedHomeSpec (width : Width) where
  /-- counter scalar type -/
  ty : Scalar
  /-- allocator state after reserving header slots -/
  afterSlots : Alloc
  /-- allocator state at loop body entry -/
  inBody : Alloc
  /-- counter variable's home -/
  home : Home
  /-- full counter store statement -/
  store : Flat.Stmt
  /-- store instructions following `.frameAddr` -/
  storeOps : List Flat.Stmt
  /-- byte width of each store instruction -/
  memBytes : Nat
  /-- unpacked borrowed counter data -/
  b : BorrowedCounterData

/-- Proof obligations connecting `s.b` to a borrowed loop counter's frame home and store sequence.
This is proof-only evidence. -/
private structure BorrowedHomeOk {width : Width} (s : BorrowedHomeSpec width) : Prop where
  /-- `allocData` allocates the counter in the data block -/
  alloc : allocData width (.scalar s.ty) s.afterSlots = .ok (s.b.off, s.b.afterAlloc)
  /-- address slot is `s.b.afterAlloc.nextSlot` -/
  slotEq : s.b.addrSlot = s.b.afterAlloc.nextSlot
  /-- body allocator bumps past the address slot -/
  inBodyEq : s.inBody = { s.b.afterAlloc with nextSlot := s.b.addrSlot + 1 }
  /-- store access width matches `s.memBytes` -/
  widthEq : s.b.memWidth.bytes = s.memBytes
  /-- counter home is `.frame s.b.off` -/
  homeEq : s.home = .frame s.b.off
  /-- store code computes the frame address and then runs `s.storeOps` -/
  storeEq : s.store = seqs (.frameAddr s.b.addrSlot s.b.off :: s.storeOps)

/-- A borrowed counter's allocator grows from `s.afterSlots` to `s.inBody`. -/
private theorem BorrowedHomeOk.grows {width : Width} {s : BorrowedHomeSpec width}
    (h : BorrowedHomeOk s) : Alloc.Grows s.afterSlots s.inBody := by
  rw [h.inBodyEq, h.slotEq]
  exact (simGrows_allocData h.alloc).trans (Alloc.Grows.bump _ 1)

/-- Unpacks three consecutive `freshSlot` binds in `M`. -/
private theorem simFresh3_bind_ok {α : Type} {before after : Alloc} {cont : Nat → Nat → Nat → M α}
    {result : α}
    (h :
      (freshSlot >>= fun s0 => freshSlot >>= fun s1 => freshSlot >>= cont s0 s1) before =
        .ok (result, after)) :
    cont before.nextSlot (before.nextSlot + 1) (before.nextSlot + 2)
        { before with nextSlot := before.nextSlot + 3 } =
      .ok (result, after) := by
  have h1 := simFresh_bind_ok h
  have h2 := simFresh_bind_ok h1
  simpa only [Nat.add_assoc] using simFresh_bind_ok h2

/-- Unpacks the shared `(pure x >>= fun p => f p >>= fun inner => pure (mkCode p inner))` tail of
loop lowering. -/
private theorem lowered_loop_tail {x : Home × Flat.Stmt} {f : Home × Flat.Stmt → M Flat.Stmt}
    {mkCode : Home × Flat.Stmt → Flat.Stmt → Flat.Stmt} {before after : Alloc} {code : Flat.Stmt}
    (h :
      ((pure x : M (Home × Flat.Stmt)) >>= fun p => f p >>= fun inner => pure (mkCode p inner))
          before =
        .ok (code, after)) :
    ∃ inner, f x before = .ok (inner, after) ∧ mkCode x inner = code := by
  obtain ⟨_, _, hPair⟩ := simBind_ok h
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
  obtain ⟨inner, afterBody, hInner⟩ := simBind_ok hPair.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
  exact ⟨inner, hInner.1, codeEq⟩

/-- Borrow checking a loop implies borrow checking its body with the counter bound and `inLoop`
set. -/
private theorem loop_borrowed_body {chk : Checked} {term : LoopTerm}
    (h :
      ∃ result,
        Borrow.borrowExp chk.ctx chk.loans chk.liveAfter
            (.loop term.ty term.lo term.hi term.limit term.body) =
          .ok result) :
    ∃ result,
      Borrow.borrowExp ((chk.ctx.push (.scalar term.ty) .counter).withLoop true) chk.loans
          (chk.liveAfter ++
            Borrow.usedLevels chk.ctx (.loop term.ty term.lo term.hi term.limit term.body))
          term.body =
        .ok result := by
  obtain ⟨_, h'⟩ := h
  obtain ⟨_, h1⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using h')
  obtain ⟨_, h2⟩ := simExBind_ok h1.2
  obtain ⟨r', h3⟩ := simExBind_ok h2.2
  exact ⟨r', (Borrow.borrowExp_inLoop ⟨true, chk.ctx.callable⟩ term.body).trans h3.1⟩

/-! ## Parametric counter representation and generic loop simulation -/

/-- Counter and upper-bound representation parameterising the shared loop simulation over
single-word and split 64-bit counters. This is a mix of data and specifications. -/
private structure CounterRep (width : Width) (ty : Scalar) where
  /-- allocator state after evaluating both bounds -/
  afterHi : Alloc
  /-- number of header slots reserved from `afterHi.nextSlot` -/
  slotCount : Nat
  /-- slot holding the boolean continuation flag -/
  testSlot : Nat
  /-- statements computing `counter < bound` into `testSlot` -/
  testStmts : List Flat.Stmt
  /-- statements incrementing the counter by one -/
  incStmts : List Flat.Stmt
  /-- counter variable's home in the body scope -/
  home : Home
  /-- statements storing the counter into its home before the body, or `skip` -/
  store : Flat.Stmt
  /-- allocator state at body entry -/
  inBody : Alloc
  /-- predicate stating that a Flat frame holds counter `i` and upper bound `upper` -/
  holdsSlots : Nat → Nat → Flat.Frame width.bits → Prop

/-- Allocator state after reserving the header slots of `rep`. -/
private abbrev CounterRep.afterSlots {width : Width} {ty : Scalar} (rep : CounterRep width ty) :
    Alloc :=
  { rep.afterHi with nextSlot := rep.afterHi.nextSlot + rep.slotCount }

/-- Counter variable bound inside the loop body for `rep`. -/
private abbrev CounterRep.counterVar {width : Width} {ty : Scalar} (rep : CounterRep width ty) :
    Var :=
  ⟨.scalar ty, rep.home, false⟩

/-- Lowering scope inside the loop body for `rep`. -/
private abbrev CounterRep.bodyScope {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (scope : Scope) : Scope :=
  { scope.push rep.counterVar with inLoop := true }

/-- Flat `loop` body generated for `rep` around `inner`. -/
private abbrev CounterRep.iteration {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (inner : Flat.Stmt) : Flat.Stmt :=
  seqs
    (rep.testStmts ++
      .ite (.slot rep.testSlot) .skip (.br 1) ::
        rep.store :: .block inner :: (rep.incStmts ++ [.br 0]))

/-- Postcondition established by running `rep.testStmts` for counter `i` and bound `upper`. -/
private abbrev CounterRep.testPost {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (i upper : Nat) (fstT : Flat.State width.bits) : Prop :=
  fstT.frame.slots rep.testSlot = (if i < upper then 1 else 0) ∧ rep.holdsSlots i upper fstT.frame

/-- Outcome of running `rep.store` before entering the loop body. This is proof-only evidence. -/
private structure EnterStoreOut {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (run : Run width) (scope : Scope) (before : Alloc) (i upper : Nat) (st : State)
    (fst₀ fstT fstS : Flat.State width.bits) : Prop where
  /-- counter store reaches `fstS` -/
  reach : Reaches run.flat rep.store fstT fstS
  /-- state invariant holds in `fstS` at `rep.afterHi` -/
  inv : Inv run scope rep.afterHi st fstS
  /-- counter cell holds `.scalar ty i` -/
  holdsCell :
    Holds width (homeIn run scope) fstS (varCell width run.dataAddr rep.counterVar) (.scalar ty i)
  /-- outer state from `fst₀` is preserved -/
  keeps : Keeps run scope before none .none fst₀ fstS
  /-- counter and bound slots still hold `(i, upper)` -/
  holds : rep.holdsSlots i upper fstS.frame

/-- Behavioural obligations a `CounterRep` must satisfy to drive the generic loop simulation. This
is proof-only evidence. -/
private structure CounterRep.Ok {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (run : Run width) (scope : Scope) (before : Alloc) (upper : Nat) : Prop where
  /-- upper bound fits in the counter type -/
  upperSmall : upper < ty.size width
  /-- allocator grows from `before` to `rep.afterHi` -/
  growsHi : Alloc.Grows before rep.afterHi
  /-- allocator grows from `rep.afterSlots` to `rep.inBody` -/
  growsHome : Alloc.Grows rep.afterSlots rep.inBody
  /-- counter variable occupies fresh storage between `rep.afterHi` and `rep.inBody` -/
  freshHome : FreshHome run rep.afterHi rep.inBody rep.counterVar
  /-- `holdsSlots` depends only on the reserved header slots -/
  holdsCongr :
    ∀ {i : Nat} {f₁ f₂ : Flat.Frame width.bits},
      (∀ n,
          rep.afterHi.nextSlot ≤ n →
            n < rep.afterHi.nextSlot + rep.slotCount → f₂.slots n = f₁.slots n) →
        rep.holdsSlots i upper f₁ → rep.holdsSlots i upper f₂
  /-- executing `rep.testStmts` writes `i < upper` into `rep.testSlot` -/
  testRun :
    ∀ {i : Nat} {fst : Flat.State width.bits},
      i < ty.size width →
        rep.holdsSlots i upper fst.frame →
        FreshPhase run.flat before before (seqs rep.testStmts) fst (rep.testPost i upper)
  /-- executing `rep.incStmts` advances the counter from `i` to `i + 1` -/
  incRun :
    ∀ {i : Nat} {fstB : Flat.State width.bits},
      i < upper →
        rep.holdsSlots i upper fstB.frame →
        FreshPhase run.flat before before (seqs rep.incStmts) fstB fun fstNext =>
          rep.holdsSlots (i + 1) upper fstNext.frame
  /-- executing `rep.store` populates the counter cell while keeping `Inv`, `Keeps`, and slots -/
  enterStore :
    ∀ {i : Nat} {st : State} {fst₀ fstT : Flat.State width.bits},
      i < ty.size width →
        Inv run scope rep.afterHi st fstT →
        Keeps run scope before none .none fst₀ fstT →
        rep.holdsSlots i upper fstT.frame →
        ∃ fstS, EnterStoreOut rep run scope before i upper st fst₀ fstT fstS

/-- Inputs for `CounterRep.freshHome_frame`. This is data. -/
private structure FreshFrameReq (width : Width) where
  /-- counter scalar type -/
  ty : Scalar
  /-- counter representation -/
  rep : CounterRep width ty
  /-- enclosing function run -/
  run : Run width
  /-- store instructions following `.frameAddr` -/
  storeOps : List Flat.Stmt
  /-- byte width of each store instruction -/
  memBytes : Nat
  /-- unpacked borrowed counter data -/
  b : BorrowedCounterData

/-- Borrowed home specification associated with a `FreshFrameReq`. -/
private abbrev FreshFrameReq.homeSpec {width : Width} (q : FreshFrameReq width) :
    BorrowedHomeSpec width :=
  ⟨q.ty, q.rep.afterSlots, q.rep.inBody, q.rep.home, q.rep.store, q.storeOps, q.memBytes, q.b⟩

/-- Shared fresh-home proof for a borrowed loop counter allocated in the data block. -/
private theorem CounterRep.freshHome_frame {width : Width} {q : FreshFrameReq width}
    (grows : Alloc.Grows q.rep.afterHi q.rep.inBody)
    (dataFits : q.rep.inBody.dataMax ≤ q.run.dataBytes) (bOk : BorrowedHomeOk q.homeSpec) :
    FreshHome q.run q.rep.afterHi q.rep.inBody q.rep.counterVar := by
  obtain ⟨le, top, -⟩ := allocData_ok bOk.alloc
  have hHome : q.rep.home = .frame q.b.off := bOk.homeEq
  have hInBody : q.rep.inBody = { q.b.afterAlloc with nextSlot := q.b.addrSlot + 1 } := bOk.inBodyEq
  have hSlot : q.b.addrSlot = q.b.afterAlloc.nextSlot := bOk.slotEq
  rw [CounterRep.counterVar, hHome]
  refine ⟨grows, dataFits, fun _ hn => by simp [varCell, Cell.slots] at hn, fun off' h => ?_⟩
  simp only [Home.frame.injEq] at h
  subst h
  rw [hInBody, hSlot]
  exact ⟨le, Nat.le_of_eq top.symm⟩

/-- Operands and target address for a single-word frame store. This is data. -/
private structure FrameStoreOp (bits : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx bits
  /-- Flat state before the store -/
  fst : Flat.State bits
  /-- memory access width -/
  w : Flat.Width
  /-- slot holding the base frame address -/
  addrSlot : Nat
  /-- slot holding the stored word -/
  srcSlot : Nat
  /-- base address in memory -/
  base : Nat
  /-- byte offset added to `base` -/
  off : Nat
  /-- natural value stored -/
  val : Nat

/-- Proof obligations for executing a single-word frame store. This is proof-only evidence. -/
private structure FrameStoreReady {bits : Nat} (op : FrameStoreOp bits) : Prop where
  /-- `op.addrSlot` evaluates to `op.base` -/
  addrEq : (op.fst.frame.slots op.addrSlot).toNat = op.base
  /-- effective address does not overflow `2 ^ bits` -/
  addrNoWrap : op.base + op.off < 2 ^ bits
  /-- `op.srcSlot` holds `BitVec.ofNat bits op.val` -/
  srcEq : op.fst.frame.slots op.srcSlot = BitVec.ofNat bits op.val
  /-- `op.val` fits in `bits` bits -/
  valSmall : op.val < 2 ^ bits
  /-- destination bytes are writable in `op.fst.mem` -/
  writable : op.fst.mem.writable (op.base + op.off) op.w.bytes = true

/-- Single-word store from a header slot into an allocated data-block frame address. -/
private theorem reaches_frame_store {bits : Nat} (op : FrameStoreOp bits) (h : FrameStoreReady op) :
    Reaches op.ctx (.store op.w (.slot op.addrSlot) op.off (.slot op.srcSlot)) op.fst
      { op.fst with
        mem := op.fst.mem.writeBytes (op.base + op.off) (Memory.natBytes op.val op.w.bytes) } := by
  simpa only [Memory.writeNat, Flat.Operand.eval, h.srcEq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.valSmall] using
    Reaches.store (ctx := op.ctx) (st := op.fst) (width := op.w) (base := .slot op.addrSlot)
      (offset := op.off) (addr := op.base + op.off) (src := .slot op.srcSlot)
      (effectiveAddr_ofNat (base := op.base) h.addrNoWrap h.addrEq) h.writable

/-- Context for storing a borrowed counter into the data block via `enterFrame_shared`. This is
data. -/
private structure BorrowedStoreCtx (width : Width) where
  /-- counter scalar type -/
  ty : Scalar
  /-- counter representation -/
  rep : CounterRep width ty
  /-- enclosing function run -/
  run : Run width
  /-- enclosing lowering scope -/
  scope : Scope
  /-- allocator state before the loop -/
  before : Alloc
  /-- current counter value -/
  idx : Nat
  /-- loop upper bound -/
  upper : Nat
  /-- Core state before the body -/
  st : State
  /-- Flat state before the loop -/
  fst₀ : Flat.State width.bits
  /-- Flat state after the loop test -/
  fstT : Flat.State width.bits
  /-- store instructions following `.frameAddr` -/
  storeOps : List Flat.Stmt
  /-- byte width of each store instruction -/
  memBytes : Nat
  /-- unpacked borrowed counter data -/
  b : BorrowedCounterData

/-- Borrowed home specification associated with a `BorrowedStoreCtx`. -/
private abbrev BorrowedStoreCtx.homeSpec {width : Width} (ctx : BorrowedStoreCtx width) :
    BorrowedHomeSpec width :=
  ⟨ctx.ty, ctx.rep.afterSlots, ctx.rep.inBody, ctx.rep.home, ctx.rep.store, ctx.storeOps,
    ctx.memBytes, ctx.b⟩

/-- Proof obligations for storing a borrowed counter into the data block via `enterFrame_shared`.
This is proof-only evidence. -/
private structure BorrowedStoreReq {width : Width} (ctx : BorrowedStoreCtx width) : Prop where
  /-- counter fits in `ctx.ty` -/
  small : ctx.idx < ctx.ty.size width
  /-- allocator grows from `ctx.before` to `ctx.rep.afterHi` -/
  growsHi : Alloc.Grows ctx.before ctx.rep.afterHi
  /-- counter home is fresh between `ctx.rep.afterHi` and `ctx.rep.inBody` -/
  freshHome : FreshHome ctx.run ctx.rep.afterHi ctx.rep.inBody ctx.rep.counterVar
  /-- `holdsSlots` depends only on the reserved header slots -/
  holdsCongr :
    ∀ {f₁ f₂ : Flat.Frame width.bits},
      (∀ n,
          ctx.rep.afterHi.nextSlot ≤ n →
            n < ctx.rep.afterHi.nextSlot + ctx.rep.slotCount → f₂.slots n = f₁.slots n) →
        ctx.rep.holdsSlots ctx.idx ctx.upper f₁ → ctx.rep.holdsSlots ctx.idx ctx.upper f₂
  /-- state invariant holds in `ctx.fstT` at `ctx.rep.afterHi` -/
  invT : Inv ctx.run ctx.scope ctx.rep.afterHi ctx.st ctx.fstT
  /-- outer state from `ctx.fst₀` is kept in `ctx.fstT` -/
  keepsT : Keeps ctx.run ctx.scope ctx.before none .none ctx.fst₀ ctx.fstT
  /-- counter and bound slots hold `(ctx.idx, ctx.upper)` in `ctx.fstT` -/
  holdsT : ctx.rep.holdsSlots ctx.idx ctx.upper ctx.fstT.frame

/-- Writing `bytes` to a `FreshSpan` of length `bytes.length` preserves `Inv`. -/
private theorem inv_write_freshSpan {width : Width} {c : InvStateCtx width} {addr : Nat}
    {bytes : List UInt8} (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (span : FreshSpan c.run c.scope c.flatState.mem ⟨addr, bytes.length, false⟩) :
    Inv c.run c.scope c.alloc c.state
      { c.flatState with mem := c.flatState.mem.writeBytes addr bytes } :=
  Inv.writeApart (c := c) (w := ⟨addr, bytes⟩) inv
    (fun cell hc sp hsp => by
      rw [Span.disjoint_comm]
      exact span.apartCells cell hc sp hsp)
    fun x lo hi =>
    .inl
      (span.inFree x
        (by
          simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨lo, hi⟩))

/-- Shared borrowed-counter store lemma running `.frameAddr` followed by `ctx.storeOps` and proving
`Inv.writeOnly` and `Keeps.writeOnly` via `ScopeBracket.freshSpan`. -/
private theorem enterFrame_shared {width : Width} {ctx : BorrowedStoreCtx width}
    (bOk : BorrowedHomeOk ctx.homeSpec) (req : BorrowedStoreReq ctx)
    (reach :
      FreshSpan ctx.run ctx.scope ctx.fstT.mem
          ⟨ctx.run.dataAddr + ctx.b.off, (Ty.scalar ctx.ty).size width, false⟩ →
        ((frameAddrState ctx.fstT ctx.b).frame.slots ctx.b.afterAlloc.nextSlot).toNat =
          ctx.run.dataAddr + ctx.b.off →
        Reaches ctx.run.flat (seqs ctx.storeOps) (frameAddrState ctx.fstT ctx.b)
          { frameAddrState ctx.fstT ctx.b with
            mem :=
              ctx.fstT.mem.writeBytes (ctx.run.dataAddr + ctx.b.off)
                (Memory.natBytes ctx.idx (ctx.ty.bytes width)) }) :
    ∃ fstS,
      EnterStoreOut ctx.rep ctx.run ctx.scope ctx.before ctx.idx ctx.upper ctx.st ctx.fst₀ ctx.fstT
        fstS := by
  have hSlots := req.growsHi.slots
  have hTop := req.growsHi.top
  obtain ⟨offLe, -, tSlot⟩ := allocData_ok bOk.alloc
  dsimp only [BorrowedStoreCtx.homeSpec, CounterRep.afterSlots] at offLe tSlot
  have hHome : ctx.rep.home = .frame ctx.b.off := bOk.homeEq
  have hStore : ctx.rep.store = seqs (.frameAddr ctx.b.addrSlot ctx.b.off :: ctx.storeOps) :=
    bOk.storeEq
  have hSlot : ctx.b.addrSlot = ctx.b.afterAlloc.nextSlot := bOk.slotEq
  have vc :
    varCell width ctx.run.dataAddr ctx.rep.counterVar =
      ⟨.scalar ctx.ty, .mem (ctx.run.dataAddr + ctx.b.off), false⟩ := by
    simp [varCell, hHome]
  let br : ScopeBracket width :=
    ⟨⟨ctx.run, ctx.scope, ctx.rep.afterHi, ctx.st, ctx.fstT⟩, ctx.rep.inBody, ctx.rep.counterVar,
      .none, .scalar ctx.ty ctx.idx, ctx.fstT⟩
  have span :
    FreshSpan ctx.run ctx.scope ctx.fstT.mem
      ⟨ctx.run.dataAddr + ctx.b.off, (Ty.scalar ctx.ty).size width, false⟩ :=
    br.freshSpan req.invT req.freshHome (by simp [br, vc, Cell.span])
  have pos : 0 < ctx.ty.bytes width := by
    rcases width.valid with hw | hw <;> cases hty : ctx.ty <;> simp [Scalar.bytes, Width.bytes, hw]
  have hEnd : ctx.run.dataAddr + ctx.b.off + ctx.ty.bytes width ≤ 2 ^ width.bits := by
    simpa [Ty.size, Ty.shape] using span.endBound
  let bytes := Memory.natBytes ctx.idx (ctx.ty.bytes width)
  let fstF := frameAddrState ctx.fstT ctx.b
  let fstS : Flat.State width.bits :=
    { fstF with mem := ctx.fstT.mem.writeBytes (ctx.run.dataAddr + ctx.b.off) bytes }
  have hAddr :
    (fstF.frame.slots ctx.b.afterAlloc.nextSlot).toNat = ctx.run.dataAddr + ctx.b.off := by
    simp [fstF, req.invT.dataAddr,
      Nat.mod_eq_of_lt (show ctx.run.dataAddr + ctx.b.off < 2 ^ width.bits by omega)]
  have invF : Inv ctx.run ctx.scope ctx.rep.afterHi ctx.st fstF :=
    (OnlyFresh.set (show ctx.rep.afterHi.nextSlot ≤ ctx.b.afterAlloc.nextSlot by omega) _).inv
      req.invT
  have invS : Inv ctx.run ctx.scope ctx.rep.afterHi ctx.st fstS :=
    inv_write_freshSpan (c := ⟨ctx.run, ctx.scope, ctx.rep.afterHi, ctx.st, fstF⟩) invF
      (by simpa [fstF, frameAddrState, bytes, Memory.natBytes_length, Ty.size, Ty.shape] using span)
  have keepsF : Keeps ctx.run ctx.scope ctx.before none .none ctx.fst₀ fstF :=
    Keeps.then (env := ⟨ctx.run, ctx.scope, ctx.before⟩) req.keepsT
      (OnlyFresh.set (show ctx.before.nextSlot ≤ ctx.b.afterAlloc.nextSlot by omega) _).keeps
  have keepsS :=
    Keeps.then (env := ⟨ctx.run, ctx.scope, ctx.before⟩) keepsF
      (Keeps.writeOnly (Memory.WritesOnly.writeBytes fstF.mem (ctx.run.dataAddr + ctx.b.off) bytes)
        (Nat.add_le_add_left (Nat.le_trans hTop offLe) ctx.run.dataAddr))
  refine
    ⟨fstS, ?_, invS, ?_, keepsS,
      req.holdsCongr
        (fun n _ lt => by
          simp [fstS, fstF, Frame.set_slots, show n ≠ ctx.b.afterAlloc.nextSlot by omega])
        req.holdsT⟩
  · rw [hStore, hSlot]
    exact (Reaches.frameAddr _ ctx.b.afterAlloc.nextSlot ctx.b.off).seqs_cons (reach span hAddr)
  · rw [vc]
    exact
      ⟨bytes, by simp [bytes, Ty.encodeIn, Ty.encode, req.small],
        readBytes_writeBytes_self ctx.fstT.mem _ bytes⟩

/-- Fixed data for one run of a parametric loop. This is data. -/
private structure ParamLoop (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- loop term components -/
  term : LoopTerm
  /-- counter representation -/
  rep : CounterRep width term.ty
  /-- lowered loop body statement -/
  inner : Flat.Stmt
  /-- allocator state after lowering the body -/
  afterBody : Alloc
  /-- Core outcome of the loop -/
  out : Core.Outcome
  /-- upper bound value -/
  upper : Nat

/-- Core loop expression of a `ParamLoop`. -/
private abbrev ParamLoop.exp {width : Width} (p : ParamLoop width) : Exp :=
  .loop p.term.ty p.term.lo p.term.hi p.term.limit p.term.body

/-- One Core iteration step of a `ParamLoop`. -/
private def ParamLoop.step {width : Width} (p : ParamLoop width) (i : Nat) (s : State) :
    Option Core.Outcome :=
  (p.term.body.eval p.base.run.core (s.push (.scalar p.term.ty i))).map Outcome.pop

/-- Borrow-alias visits of one iteration of a `ParamLoop`. -/
private def ParamLoop.visitStep {width : Width} (p : ParamLoop width) (i : Nat) (s : State) :
    List Borrow.NoAlias.Visit :=
  Borrow.NoAlias.visits p.base.run.core p.term.body (s.push (.scalar p.term.ty i))

/-- Checker context for the loop body of a `ParamLoop`. -/
private def ParamLoop.bodyCtx {width : Width} (p : ParamLoop width) : Check.Ctx :=
  (p.base.chk.ctx.push (.scalar p.term.ty) .counter).withLoop true

/-- Checked bundle for the loop body of a `ParamLoop`. -/
private def ParamLoop.bodyChk {width : Width} (p : ParamLoop width) (tyBody : Option Ty) :
    Checked :=
  ⟨p.bodyCtx, tyBody, p.base.chk.loans,
    p.base.chk.liveAfter ++ Borrow.usedLevels p.base.chk.ctx p.exp⟩

/-- Lowering scope for the loop body of a `ParamLoop`. -/
private abbrev ParamLoop.bodyScope {width : Width} (p : ParamLoop width) : Scope :=
  p.rep.bodyScope p.base.low.scope

/-- Lowered bundle for the loop body of a `ParamLoop`. -/
private def ParamLoop.bodyLow {width : Width} (p : ParamLoop width) : Lowered :=
  ⟨p.bodyScope, .none, p.rep.inBody, p.afterBody, p.inner⟩

/-- Flat `loop` body statement of a `ParamLoop`. -/
private abbrev ParamLoop.iteration {width : Width} (p : ParamLoop width) : Flat.Stmt :=
  p.rep.iteration p.inner

/-- Static invariants fixed across every iteration of a `ParamLoop`. This is proof-only evidence. -/
private structure ParamLoop.Ok {width : Width} (p : ParamLoop width) : Prop where
  /-- counter representation laws hold -/
  repOk : p.rep.Ok p.base.run p.base.low.scope p.base.low.before p.upper
  /-- body lowered in `p.bodyScope` -/
  bodyLowered : lowerExp p.bodyScope p.term.body .none p.rep.inBody = .ok (p.inner, p.afterBody)
  /-- post-loop allocator restores `dataTop` -/
  afterEq : p.base.low.after = { p.afterBody with dataTop := p.rep.afterHi.dataTop }
  /-- loop body simulates -/
  sim : ExpSim width p.term.body
  /-- data block holds all allocations -/
  fits : p.base.low.after.dataMax ≤ p.base.run.dataBytes
  /-- work budget accounts for loop word loops -/
  workFits : p.base.low.after.work ≤ p.base.run.work
  /-- loop body type-checks -/
  typed : ∃ tyBody, Check.typeOf p.bodyCtx p.term.body = .ok tyBody
  /-- loop body borrow-checks -/
  borrowed :
    ∃ result,
      Borrow.borrowExp p.bodyCtx p.base.chk.loans
          (p.base.chk.liveAfter ++ Borrow.usedLevels p.base.chk.ctx p.exp) p.term.body =
        .ok result
  /-- scope agrees with checker context -/
  agrees : Agrees p.base.low.scope p.base.chk.ctx
  /-- body callees realise their meanings -/
  callees : Callees p.base.run p.term.body
  /-- destination accepts `Unit` -/
  dest : DestOk p.base.run p.base.low.scope p.base.low.before p.base.flatState .unit p.base.low.dest

/-- Per-iteration state invariant for a `ParamLoop`. This is proof-only evidence. -/
private structure ParamLoop.At {width : Width} (p : ParamLoop width) (scope : Scope) (alloc : Alloc)
    (i : Nat) (st : State) (fst : Flat.State width.bits) : Prop where
  /-- Core and Flat states satisfy `Inv` -/
  inv : Inv p.base.run scope alloc st fst
  /-- loop execution kept outer state from `p.base.flatState` -/
  keeps : Keeps p.base.run p.base.low.scope p.base.low.before none .none p.base.flatState fst
  /-- counter and bound slots hold `(i, p.upper)` -/
  holds : p.rep.holdsSlots i p.upper fst.frame

/-- Head invariant at the start of iteration `i` of a `ParamLoop`. This is proof-only evidence. -/
private structure ParamLoop.Head {width : Width} (p : ParamLoop width) (i : Nat) (st : State)
    (fst : Flat.State width.bits) : Prop extends
    p.At p.base.low.scope p.base.low.before i st fst where
  /-- counter fits in `p.term.ty` -/
  small : i < p.term.ty.size width
  /-- remaining Core iterations produce `p.out` -/
  iterate : Exp.iterate p.step (p.upper - i) i st = some p.out
  /-- remaining Core visits are sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visitIterate p.visitStep p.step (p.upper - i) i st,
      VisitOk width p.base.run.core visit

/-- Body-entry invariant for a `ParamLoop` after storing the counter. -/
private abbrev ParamLoop.Entered {width : Width} (p : ParamLoop width) (i : Nat) (st : State)
    (fstS : Flat.State width.bits) : Prop :=
  p.At p.bodyScope p.rep.inBody i (st.push (.scalar p.term.ty i)) fstS

/-- Whole-loop finish predicate for a `ParamLoop` body outcome. -/
private def ParamLoop.done {width : Width} (p : ParamLoop width) (o : Flat.Outcome width.bits) :
    Prop :=
  Finish p.base.run p.base.low.scope p.base.low.before (some .unit) p.base.low.dest p.base.flatState
    p.out (blockExit (loopExit o))

/-- Non-continue stopping condition for a `ParamLoop` body outcome. -/
private def ParamLoop.stopped {width : Width} (p : ParamLoop width) (o : Flat.Outcome width.bits) :
    Prop :=
  (∀ s, o ≠ .branch 0 s) ∧ p.done o

/-- Post-body evidence for popping the counter back into the outer scope of a `ParamLoop`. This is
a mix of data and proof obligations. -/
private structure ParamBodyKeep {width : Width} (p : ParamLoop width) (st' : State)
    (fstS fstB : Flat.State width.bits) where
  /-- checked type of the loop body -/
  tyBody : Option Ty
  /-- body kept untouched slots and memory -/
  keeps : Keeps p.base.run p.bodyScope p.rep.inBody tyBody .none fstS fstB
  /-- body preserved the simulation invariant -/
  inv : Inv p.base.run p.bodyScope p.rep.inBody st' fstB

section paramLoop

-- the target word width
variable {width : Width}
-- the parametric loop specification
variable {p : ParamLoop width}
-- the current counter value
variable {i : Nat}
-- Core states before and after the loop body
variable {st stB : State}
-- Flat states at head, post-test, body entry, and body exit
variable {fst fstT fstS fstB : Flat.State width.bits}
-- returned Flat words and Core value on early return
variable {vals : List (Word width.bits)} {v : Val}

/-- The checker's context of a `ParamLoop` body agrees with its scope. -/
private theorem ParamLoop.Ok.bodyAgrees (ok : p.Ok) : Agrees p.bodyScope p.bodyCtx :=
  let h := ok.agrees.push p.rep.counterVar (binder := .counter) rfl
  { h with inLoop := rfl }

/-- A `ParamLoop` iteration whose counter has reached the bound exits by `br 1` and finishes with
`()`. -/
private theorem ParamLoop.Head.exit (ok : p.Ok) (head : p.Head i st fst) (reached : p.upper ≤ i) :
    ∃ o, Ends p.base.run.flat p.iteration fst o ∧ p.stopped o := by
  have out := head.iterate
  rw [show p.upper - i = 0 by omega] at out
  simp only [Exp.iterate, Option.some.injEq] at out
  obtain ⟨fstT', testOut⟩ := ok.repOk.testRun head.small head.holds
  have htest := testOut.post.1
  simp only [show ¬i < p.upper by omega, ↓reduceIte] at htest
  refine
    ⟨.branch 1 fstT',
      Ends.seqs_append testOut.reaches
        (Ends.seqs_stop (Ends.ite_false (by simp [Flat.Operand.eval, htest]) (Ends.br _ 1))
          (by simp))
        (by simp),
      by simp, ?_⟩
  simpa [ParamLoop.done, blockExit, loopExit, ← out] using
    finish_unit (c :=
      ⟨p.base.run, p.base.low.scope, p.base.low.before, st, p.base.flatState, fstT',
        p.base.low.dest⟩)
      (testOut.fresh.inv head.inv)
      (Keeps.then (env := ⟨p.base.run, p.base.low.scope, p.base.low.before⟩) head.keeps
        testOut.fresh.keeps)
      ok.dest

/-- After the head test passes, storing the counter establishes `ParamLoop.Entered`. -/
private theorem ParamLoop.Head.enter (ok : p.Ok) (head : p.Head i st fst) (below : i < p.upper)
    (testOut :
      FreshPhaseRun p.base.run.flat p.base.low.before p.base.low.before (seqs p.rep.testStmts)
        (p.rep.testPost i p.upper) fst fstT) :
    ∃ fstS', Reaches p.base.run.flat p.rep.store fstT fstS' ∧ p.Entered i st fstS' := by
  obtain ⟨n, hn⟩ : ∃ n, p.upper - i = n + 1 := ⟨p.upper - i - 1, by omega⟩
  have down : Borrow.NoAlias.pointsDown (st.push (.scalar p.term.ty i)) = true :=
    ((Bool.and_eq_true _ _).mp
        (head.sound ⟨p.term.body, st.push (.scalar p.term.ty i)⟩
            (by
              simp only [hn, Borrow.NoAlias.visitIterate, List.mem_append]
              exact .inl (visits_self _ _ _))).1).1
  have invT := (testOut.fresh.inv head.inv).realloc (head.inv.allocated.grow ok.repOk.growsHi)
  obtain ⟨fstS', out⟩ :=
    ok.repOk.enterStore head.small invT
      (Keeps.then (env := ⟨p.base.run, p.base.low.scope, p.base.low.before⟩) head.keeps
        testOut.fresh.keeps)
      testOut.post.2
  exact
    ⟨fstS', out.reach,
      Inv.withLoop (c :=
        ⟨p.base.run, p.base.low.scope.push p.rep.counterVar, p.rep.inBody,
          st.push (.scalar p.term.ty i), fstS'⟩)
        (Inv.push (c := ⟨p.base.run, p.base.low.scope, p.rep.afterHi, st, fstS'⟩) (p :=
          ⟨p.rep.inBody, p.rep.counterVar, .scalar p.term.ty i⟩) out.inv
          ⟨ok.repOk.freshHome, out.holdsCell, down⟩)
        true,
      out.keeps, out.holds⟩

/-- Popping the counter variable after a `ParamLoop` body restores `ParamLoop.At` in the outer
scope using `ScopeBracket.keepsPop` and `Inv.withLoop`. -/
private theorem ParamLoop.Entered.leave {st' : State} (ok : p.Ok) (head : p.Head i st fst)
    (ent : p.Entered i st fstS) (body : ParamBodyKeep p st' fstS fstB) :
    p.At p.base.low.scope p.base.low.before i st'.pop fstB := by
  have growsHi := ok.repOk.growsHi
  have keeps :
    Keeps p.base.run (p.base.low.scope.push p.rep.counterVar) p.rep.inBody body.tyBody .none fstS
      fstB :=
    ⟨body.keeps.slots, body.keeps.bytes⟩
  have inv :=
    Inv.withLoop (c := ⟨p.base.run, p.bodyScope, p.rep.inBody, st', fstB⟩) body.inv
      (p.base.low.scope.push p.rep.counterVar).inLoop
  have slotsHi : p.rep.afterHi.nextSlot + p.rep.slotCount ≤ p.rep.inBody.nextSlot :=
    ok.repOk.growsHome.slots
  let br : ScopeBracket width :=
    ⟨⟨p.base.run, p.base.low.scope, p.base.low.before, st, p.base.flatState⟩, p.rep.inBody,
      p.rep.counterVar, .none, .scalar p.term.ty i, fstS⟩
  exact
    ⟨(Inv.pop (c := ⟨p.base.run, p.base.low.scope, p.rep.inBody, st', fstB⟩) (nv :=
            p.rep.counterVar) inv).realloc
        head.inv.allocated,
      Keeps.then (env := ⟨p.base.run, p.base.low.scope, p.base.low.before⟩) ent.keeps
        (br.keepsPop (ok.repOk.freshHome.mono growsHi) keeps).weaken,
      ok.repOk.holdsCongr
        (fun n le lt =>
          keeps.slots n (by omega)
            (fun cell hc hn => by
              rw [cellsOf_push] at hc
              rcases List.mem_cons.1 hc with rfl | hc
              · exact
                  .inr
                    (by
                      dsimp only [varCell, CounterRep.counterVar]
                      split <;> (try split) <;> rfl)
              · have := (head.inv.allocated.slots n (List.mem_flatMap.2 ⟨cell, hc, hn⟩)).1
                have := growsHi.slots
                omega)
            (by simp [destWrites]))
        ent.holds⟩

/-- Prefixing a continuation after `fstS` with the head test, branch, and counter store. -/
private theorem ParamLoop.Head.prefix {rest : List Flat.Stmt} {out : Flat.Outcome width.bits}
    (below : i < p.upper)
    (testOut :
      FreshPhaseRun p.base.run.flat p.base.low.before p.base.low.before (seqs p.rep.testStmts)
        (p.rep.testPost i p.upper) fst fstT)
    (rStore : Reaches p.base.run.flat p.rep.store fstT fstS)
    (ends : Ends p.base.run.flat (seqs (.block p.inner :: rest)) fstS out) :
    Ends p.base.run.flat
      (seqs
        (p.rep.testStmts ++
          .ite (.slot p.rep.testSlot) .skip (.br 1) :: p.rep.store :: .block p.inner :: rest))
      fst out := by
  have htest := testOut.post.1
  simp only [below, ↓reduceIte] at htest
  exact
    Ends.seqs_append testOut.reaches
      (Ends.seqs_cons
        (Reaches.ite_true
          (by
            simp [Flat.Operand.eval, htest, ← BitVec.toNat_inj]
            rcases width.valid with h | h <;> simp [h])
          (Reaches.skip _))
        (Ends.seqs_cons rStore ends))
      (by simp)

/-- After the body block reaches `fstB`, increments the counter and branches back to the loop
head with `ParamLoop.At (i + 1)`. -/
private theorem ParamLoop.step_continue (ok : p.Ok) (below : i < p.upper)
    (left : p.At p.base.low.scope p.base.low.before i stB fstB)
    (br : Reaches p.base.run.flat (.block p.inner) fstS fstB) :
    ∃ fstNext,
      Ends p.base.run.flat (seqs (.block p.inner :: (p.rep.incStmts ++ [.br 0]))) fstS
          (.branch 0 fstNext) ∧
        p.At p.base.low.scope p.base.low.before (i + 1) stB fstNext := by
  obtain ⟨fstNext, inc⟩ := ok.repOk.incRun below left.holds
  exact
    ⟨fstNext,
      Ends.seqs_append (xs := [.block p.inner]) (ys := p.rep.incStmts ++ [.br 0]) br
        (Ends.seqs_append (ys := [.br 0]) inc.reaches (Ends.br _ 0) (by simp)) (by simp),
      inc.fresh.inv left.inv,
      Keeps.then (env := ⟨p.base.run, p.base.low.scope, p.base.low.before⟩) left.keeps
        inc.fresh.keeps,
      inc.post⟩

/-- When a `ParamLoop` body returns early, popping the counter finishes the whole loop with
`p.stopped`. -/
private theorem ParamLoop.step_ret (head : p.Head i st fst)
    (hRet : Returns p.base.run p.bodyScope v vals fstB.mem)
    (inv : Inv p.base.run p.bodyScope p.rep.inBody stB fstB)
    (hIter : some (Outcome.mk (.ret v) stB.pop) = some p.out) : p.stopped (.ret vals fstB) := by
  simp only [Option.some.injEq] at hIter
  refine ⟨by simp, ?_⟩
  simpa [ParamLoop.done, blockExit, loopExit, ← hIter] using
    ⟨v, rfl, hRet,
      (Inv.pop (c := ⟨p.base.run, p.base.low.scope, p.rep.inBody, stB, fstB⟩) (nv :=
            p.rep.counterVar)
            (Inv.withLoop (c := ⟨p.base.run, p.bodyScope, p.rep.inBody, stB, fstB⟩) inv
              (p.base.low.scope.push p.rep.counterVar).inLoop)).realloc
        head.inv.allocated⟩

/-- When a `ParamLoop` body breaks out of the loop, popping the counter finishes the whole loop
with `p.stopped (.branch 1 fstB)`. -/
private theorem ParamLoop.step_break (ok : p.Ok)
    (left : p.At p.base.low.scope p.base.low.before i stB.pop fstB)
    (hIter : some (Outcome.mk (.normal .unit) stB.pop) = some p.out) :
    p.stopped (.branch 1 fstB) := by
  simp only [Option.some.injEq] at hIter
  refine ⟨by simp, ?_⟩
  simpa [ParamLoop.done, blockExit, loopExit, ← hIter] using
    finish_unit (c :=
      ⟨p.base.run, p.base.low.scope, p.base.low.before, stB.pop, p.base.flatState, fstB,
        p.base.low.dest⟩)
      left.inv left.keeps ok.dest

/-- One iteration of a `ParamLoop` either advances to `i + 1` or stops with `p.stopped`. -/
private theorem ParamLoop.Head.next (ok : p.Ok) (head : p.Head i st fst) (below : i < p.upper) :
    (∃ st' fst', Ends p.base.run.flat p.iteration fst (.branch 0 fst') ∧ p.Head (i + 1) st' fst') ∨
      ∃ o, Ends p.base.run.flat p.iteration fst o ∧ p.stopped o := by
  obtain ⟨fstT', testOut⟩ := ok.repOk.testRun head.small head.holds
  obtain ⟨fstS', rStore, ent⟩ := head.enter ok below testOut
  have count : p.upper - i = p.upper - (i + 1) + 1 := by omega
  have iterate := head.iterate
  have sound := head.sound
  simp only [count, Exp.iterate, ParamLoop.step, Borrow.NoAlias.visitIterate,
    List.mem_append] at iterate sound
  cases evalBody : p.term.body.eval p.base.run.core (st.push (.scalar p.term.ty i)) with
  | none => simp [evalBody] at iterate
  | some outB =>
    obtain ⟨tyBody, typed⟩ := ok.typed
    obtain ⟨fuel, finish⟩ :=
      ok.sim p.base.run p.bodyLow (p.bodyChk tyBody) _ fstS' outB
        ⟨ok.bodyLowered, by simpa [ok.afterEq, ParamLoop.bodyLow] using ok.fits, by
          simpa [ok.afterEq, ParamLoop.bodyLow] using ok.workFits, typed, ok.borrowed,
          ok.bodyAgrees, ok.callees, ent.inv, fun v m => sound v (.inl m), fun _ _ => DestOk.none⟩
        evalBody
    simp only [evalBody, Option.map_some, Outcome.pop] at iterate sound
    dsimp only [ParamLoop.bodyLow] at finish
    generalize exec : Flat.exec p.base.run.flat fuel p.inner fstS' = flatOut at finish
    obtain ⟨signal, stB⟩ := outB
    have hSmall := Nat.lt_of_le_of_lt below ok.repOk.upperSmall
    have hStop {o : Flat.Outcome width.bits} (hE : Ends p.base.run.flat (.block p.inner) fstS' o)
      (hNN : ∀ mid, o ≠ .normal mid) (hSt : p.stopped o) :
      ∃ o', Ends p.base.run.flat p.iteration fst o' ∧ p.stopped o' :=
      ⟨o, ParamLoop.Head.prefix below testOut rStore (Ends.seqs_stop hE hNN), hSt⟩
    match flatOut, signal with
    | .normal fstB, .normal _ =>
      obtain ⟨keeps, rest⟩ := finish
      obtain ⟨fstNext, hCont, atNext⟩ :=
        ParamLoop.step_continue ok below (ent.leave ok head ⟨tyBody, keeps, rest.2.1⟩)
          (Ends.block ⟨by simp, fuel, exec⟩).2
      exact
        .inl
          ⟨stB.pop, fstNext, ParamLoop.Head.prefix below testOut rStore hCont, atNext, hSmall,
            iterate, fun v m => sound v (.inr m)⟩
    | .normal _, .brk | .normal _, .cont | .normal _, .ret _ => exact finish.2.elim
    | .branch depth fstB, _ =>
      obtain ⟨keeps, signalEq, inv⟩ := finish
      have left := ent.leave ok head ⟨tyBody, keeps, inv⟩
      rcases signalEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact
          .inr
            (hStop (Ends.block ⟨by simp, fuel, exec⟩) (by simp [blockExit])
              (ParamLoop.step_break ok left iterate))
      · obtain ⟨fstNext, hCont, atNext⟩ :=
          ParamLoop.step_continue ok below left (Ends.block ⟨by simp, fuel, exec⟩).2
        exact
          .inl
            ⟨stB.pop, fstNext, ParamLoop.Head.prefix below testOut rStore hCont, atNext, hSmall,
              iterate, fun v m => sound v (.inr m)⟩
    | .ret vals fstB, _ =>
      obtain ⟨v, hSig, hRet⟩ := finish
      rw [hSig] at iterate
      exact
        .inr
          (hStop (Ends.block ⟨by simp, fuel, exec⟩) (by simp [blockExit])
            (ParamLoop.step_ret head hRet.1 hRet.2 iterate))
    | .stuck, _ | .outOfFuel, _ => exact finish.elim

/-- From the head of an iteration, the Flat `loop` ends as the whole loop finishes. The proof is
`Ends.loop` over the iterations left, each run by `Head.next` or `Head.exit`. -/
private theorem ParamLoop.Head.loop (ok : p.Ok) (head : p.Head i st fst) :
    ∃ o, Ends p.base.run.flat (.loop p.iteration) fst (loopExit o) ∧ p.done o :=
  Ends.loop (fun k f => ∃ st', p.Head (i + k) st' f) p.done (p.upper - i)
    (fun k f _ ⟨st', head'⟩ => by
      by_cases below : i + k < p.upper
      · rcases ParamLoop.Head.next ok head' below with ⟨st'', f', ends, headNext⟩ | ⟨o, he, hs⟩
        · exact
            .inl
              ⟨by omega, f', ends, st'', by
                rw [← Nat.add_assoc]
                exact headNext⟩
        · exact .inr ⟨o, he, hs.1, hs.2⟩
      · obtain ⟨o, he, hs⟩ := ParamLoop.Head.exit ok head' (by omega)
        exact .inr ⟨o, he, hs.1, hs.2⟩)
    0 fst (Nat.zero_le _) ⟨st, head⟩

end paramLoop

/-- Inputs for simulating a loop after evaluating its bounds. This is data. -/
private structure LoopSimCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- loop term components -/
  term : LoopTerm
  /-- Core outcome of the loop -/
  out : Core.Outcome
  /-- lower bound value -/
  loVal : Nat
  /-- upper bound value -/
  hiVal : Nat

/-- Proof obligations shared by wide and narrow loop simulation after bound evaluation. This is
proof-only evidence. -/
private structure LoopSimReady {width : Width} (s : LoopSimCtx width) : Prop where
  /-- body simulation hypothesis -/
  sim : ExpSim width s.term.body
  /-- pre-state invariant for the loop -/
  before :
    Before s.base.run s.base.low s.base.chk
      (.loop s.term.ty s.term.lo s.term.hi s.term.limit s.term.body) s.base.state s.base.flatState
  /-- checked type of the loop is `some .unit` -/
  tyUnit : s.base.chk.ty = some .unit
  /-- body typechecks in the loop body context -/
  typedBody :
    ∃ tyBody,
      Check.typeOf ((s.base.chk.ctx.push (.scalar s.term.ty) .counter).withLoop true) s.term.body =
        .ok tyBody
  /-- lower bound evaluates to `s.loVal` -/
  loEval : s.term.lo.evalScalar width s.base.state.cells s.term.ty = some s.loVal
  /-- upper bound evaluates to `s.hiVal` -/
  hiEval : s.term.hi.evalScalar width s.base.state.cells s.term.ty = some s.hiVal
  /-- iteration count fits within `s.term.limit` -/
  within : s.hiVal - s.loVal ≤ s.term.limit
  /-- Core loop iteration yields `s.out` -/
  iterate :
    Exp.iterate
        (fun i st =>
          Option.map Outcome.pop (s.term.body.eval s.base.run.core (st.push (.scalar s.term.ty i))))
        (s.hiVal - s.loVal) s.loVal s.base.state.tick =
      some s.out

/-- Bundled lowering pieces for instantiating `ParamLoop` from `LoopSimCtx`. This is data. -/
private structure LoopPlan (width : Width) where
  /-- loop simulation context -/
  s : LoopSimCtx width
  /-- counter representation for `s.term.ty` -/
  rep : CounterRep width s.term.ty
  /-- lowered loop body statement -/
  inner : Flat.Stmt
  /-- allocator state after lowering the body -/
  afterBody : Alloc
  /-- initialization statements executed before the Flat loop -/
  initStmts : List Flat.Stmt

/-- Builds `ParamLoop.Ok` from `LoopSimReady` plus representation and body lowering evidence. -/
private theorem LoopPlan.paramOk {width : Width} {pl : LoopPlan width} (ready : LoopSimReady pl.s)
    (repOk : pl.rep.Ok pl.s.base.run pl.s.base.low.scope pl.s.base.low.before pl.s.hiVal)
    (bodyLowered :
      lowerExp (pl.rep.bodyScope pl.s.base.low.scope) pl.s.term.body .none pl.rep.inBody =
        .ok (pl.inner, pl.afterBody))
    (afterEq : pl.s.base.low.after = { pl.afterBody with dataTop := pl.rep.afterHi.dataTop }) :
    (ParamLoop.mk pl.s.base pl.s.term pl.rep pl.inner pl.afterBody pl.s.out pl.s.hiVal).Ok :=
  { repOk, bodyLowered, afterEq, sim := ready.sim, fits := ready.before.fits
    workFits := ready.before.workFits, typed := ready.typedBody
    borrowed := loop_borrowed_body ready.before.borrowed, agrees := ready.before.agrees
    dest := ready.before.dest .unit ready.tyUnit
    callees :=
      ready.before.callees.mono
        ⟨fun _ h => by simpa [callSites] using h, fun _ h => by simpa [externSites] using h,
          fun _ h => by simpa [syscallSites] using h⟩ }

/-- Shared simulation runner that executes `ParamLoop.Head.loop` after a verified loop
initialization prefix. -/
private theorem loop_sim_run {width : Width} {pl : LoopPlan width} (ready : LoopSimReady pl.s)
    (ok : (ParamLoop.mk pl.s.base pl.s.term pl.rep pl.inner pl.afterBody pl.s.out pl.s.hiVal).Ok)
    (codeEq :
      pl.s.base.low.code =
        .seq (.tick 1) (seqs (pl.initStmts ++ [.block (.loop (pl.rep.iteration pl.inner))])))
    (initPhase :
      FreshPhase pl.s.base.run.flat pl.s.base.low.before pl.s.base.low.before (seqs pl.initStmts)
        { pl.s.base.flatState with cost := pl.s.base.flatState.cost + 1 } fun fstInit =>
        pl.rep.holdsSlots pl.s.loVal pl.s.hiVal fstInit.frame) :
    ∃ fuel,
      Finish pl.s.base.run pl.s.base.low.scope pl.s.base.low.before pl.s.base.chk.ty
        pl.s.base.low.dest pl.s.base.flatState pl.s.out
        (Flat.exec pl.s.base.run.flat fuel pl.s.base.low.code pl.s.base.flatState) := by
  obtain ⟨fstInit, hInit⟩ := initPhase
  obtain ⟨o, ends, done⟩ :=
    ParamLoop.Head.loop (i := pl.s.loVal) (st := pl.s.base.state.tick) (fst := fstInit) ok
      { inv := hInit.fresh.inv ready.before.inv.tick
        keeps :=
          Keeps.then (env := ⟨pl.s.base.run, pl.s.base.low.scope, pl.s.base.low.before⟩) Keeps.tick
            hInit.fresh.keeps
        holds := hInit.post
        small :=
          Inv.atom_lt (c :=
            ⟨pl.s.base.run, pl.s.base.low.scope, pl.s.base.low.before, pl.s.base.state,
              pl.s.base.flatState⟩)
            (q := ⟨pl.s.term.lo, pl.s.term.ty, pl.s.loVal⟩) ready.before.inv
            (Atom.evalScalar_eval ready.loEval)
        iterate := ready.iterate
        sound := fun visit mem =>
          ready.before.sound visit
            (by
              rw [Borrow.NoAlias.visits.eq_def]
              simp only [ready.before.inv.runOk.coreWidth, ready.loEval, ready.hiEval, ready.within,
                ite_true]
              exact List.mem_cons_of_mem _ mem) }
  obtain ⟨_, fuel, exec⟩ :=
    Ends.seq_normal (Reaches.tick pl.s.base.flatState 1)
      (Ends.seqs_append hInit.reaches (ys := [.block (.loop (pl.rep.iteration pl.inner))])
        (Ends.block ends) (by simp))
  exact ⟨fuel, by simpa only [ParamLoop.done, codeEq, exec, ready.tyUnit] using done⟩

/-! ## Single-word loops and public `LoopRun` API -/

/-- The pieces of a loop's lowered code. This is data. -/
public structure LoopCode where
  /-- the code of the lower bound's operand -/
  loCode : Flat.Stmt
  /-- the lower bound's operand -/
  loOp : Flat.Operand
  /-- the allocation state after the lower bound -/
  afterLo : Alloc
  /-- the code of the upper bound's operand -/
  hiCode : Flat.Stmt
  /-- the upper bound's operand -/
  hiOp : Flat.Operand
  /-- the allocation state after the upper bound, whose first free slot is the counter's -/
  afterHi : Alloc
  /-- the counter variable's home -/
  home : Home
  /-- the code that stores the counter into its home in the data block, or nothing -/
  store : Flat.Stmt
  /-- the allocation state the body is lowered from -/
  inBody : Alloc
  /-- the body's code -/
  inner : Flat.Stmt
  /-- the allocation state after the body -/
  afterBody : Alloc

/-- The slot of the loop's counter. -/
public abbrev LoopCode.counter (c : LoopCode) : Nat :=
  c.afterHi.nextSlot

/-- The slot of the loop's upper bound. -/
public abbrev LoopCode.bound (c : LoopCode) : Nat :=
  c.afterHi.nextSlot + 1

/-- The slot of the loop's test. -/
public abbrev LoopCode.test (c : LoopCode) : Nat :=
  c.afterHi.nextSlot + 2

/-- The allocation state after the three slots of the counter, the bound and the test. -/
@[expose]
public def LoopCode.afterSlots (c : LoopCode) : Alloc :=
  { c.afterHi with nextSlot := c.afterHi.nextSlot + 3 }

/-- The body of the Flat `loop` of a lowered loop. -/
@[expose]
public def LoopCode.iteration (c : LoopCode) : Flat.Stmt :=
  seqs
    [.bin c.test .ult (.slot c.counter) (.slot c.bound), .ite (.slot c.test) .skip (.br 1), c.store,
      .block c.inner, .bin c.counter .add (.slot c.counter) (.imm 1), .br 0]

/-- The counter variable of the body's scope. -/
@[expose]
public def LoopCode.counterVar (c : LoopCode) (ty : Scalar) : Var :=
  ⟨.scalar ty, c.home, false⟩

/-- The scope the body is lowered in. -/
@[expose]
public def LoopCode.bodyScope (c : LoopCode) (scope : Scope) (ty : Scalar) : Scope :=
  { scope.push (c.counterVar ty) with inLoop := true }

/-- The counter lives in its slot, or in the data block when the body borrows it, where `store`
writes it. This is proof-only evidence. -/
@[expose]
public def CounterHome (width : Width) (ty : Scalar) (borrowed : Bool) (c : LoopCode) : Prop :=
  if borrowed then
    ∃ off a t w,
      allocData width (.scalar ty) c.afterSlots = .ok (off, a) ∧
        t = a.nextSlot ∧
        c.inBody = { a with nextSlot := t + 1 } ∧
        w.bytes = ty.bytes width ∧
        c.home = .frame off ∧
        c.store = seqs [.frameAddr t off, .store w (.slot t) 0 (.slot c.counter)]
  else c.home = .slot c.counter ∧ c.store = .skip ∧ c.inBody = c.afterSlots

/-- The pieces of a lowered loop and their sequential allocation states. This is proof-only
evidence. -/
public structure LoopCode.Ok (scope : Scope) (ty : Scalar) (lo hi : Atom) (body : Exp)
    (low : Lowered) (c : LoopCode) : Prop where
  /-- the counter fits in one word -/
  notWide : ¬(scope.width.bytes < ty.bytes scope.width)
  /-- the lower bound's operand -/
  lo : atomOperand scope lo low.before = .ok ((c.loCode, c.loOp), c.afterLo)
  /-- the upper bound's operand -/
  hi : atomOperand scope hi c.afterLo = .ok ((c.hiCode, c.hiOp), c.afterHi)
  /-- the counter's home -/
  home : CounterHome scope.width ty (borrowsAt 0 body) c
  /-- the body -/
  body : lowerExp (c.bodyScope scope ty) body .none c.inBody = .ok (c.inner, c.afterBody)
  /-- the allocation state after the loop gives back the counter's bytes -/
  after : low.after = { c.afterBody with dataTop := c.afterHi.dataTop }
  /-- the loop's code -/
  code :
    low.code =
      seqs
        [.tick 1, c.loCode, c.hiCode, .mov c.bound c.hiOp, .mov c.counter c.loOp,
          .block (.loop c.iteration)]

/-- A borrowed `CounterHome` yields `BorrowedCounterData` and `BorrowedHomeOk`. -/
private theorem CounterHome.unpackBorrowed {width : Width} {ty : Scalar} {c : LoopCode}
    (h : CounterHome width ty true c) :
    ∃ b : BorrowedCounterData,
      BorrowedHomeOk (width := width)
        ⟨ty, c.afterSlots, c.inBody, c.home, c.store,
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot c.counter)], ty.bytes width, b⟩ := by
  simp only [CounterHome, ↓reduceIte] at h
  obtain ⟨off, a, hInner⟩ := h
  obtain ⟨t, w, hSpec⟩ := hInner
  exact ⟨⟨off, a, t, w⟩, by constructor <;> grind⟩

/-- The body is lowered from an allocation state at or after the loop's three slots. -/
private theorem CounterHome.grows {width : Width} {ty : Scalar} {borrowed : Bool} {c : LoopCode}
    (h : CounterHome width ty borrowed c) : Alloc.Grows c.afterSlots c.inBody := by
  cases borrowed with
  | true =>
    obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed h
    exact bOk.grows
  | false =>
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at h
    rw [h.2.2]
    exact Alloc.Grows.refl _

/-- How `lower` lowers a loop whose counter fits in one word. -/
private theorem lowered_loop {term : LoopTerm} {low : Lowered}
    (hnw : ¬low.scope.width.bytes < term.ty.bytes low.scope.width)
    (h :
      lowerExp low.scope (.loop term.ty term.lo term.hi term.limit term.body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCode, c.Ok low.scope term.ty term.lo term.hi term.body low := by
  rw [lowerExp_loop] at h
  simp only [hnw, ↓reduceIte] at h
  obtain ⟨loRes, afterLo, hLoStep⟩ := simBind_ok h
  obtain ⟨hiRes, afterHi, hHiStep⟩ := simBind_ok hLoStep.2
  obtain ⟨_, inner, after⟩ := withinScope_ok (simFresh3_bind_ok hHiStep.2)
  cases hb : borrowsAt 0 term.body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨innerCode, hInner, codeEq⟩ := lowered_loop_tail inner
    exact
      ⟨⟨loRes.1, loRes.2, afterLo, hiRes.1, hiRes.2, afterHi, _, _, _, innerCode, _⟩, hnw,
        hLoStep.1, hHiStep.1, by simp [CounterHome, LoopCode.afterSlots, hb], hInner, after,
        codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, aOff, hOffStep⟩ := simBind_ok inner
    obtain ⟨w, _, hWStep⟩ := simBind_ok (simFresh_bind_ok hOffStep.2)
    obtain ⟨wBytes, rfl⟩ := accessOf_ok hWStep.1
    obtain ⟨innerCode, hInner, codeEq⟩ := lowered_loop_tail hWStep.2
    exact
      ⟨⟨loRes.1, loRes.2, afterLo, hiRes.1, hiRes.2, afterHi, _, _, _, innerCode, _⟩, hnw,
        hLoStep.1, hHiStep.1, by
        simp only [CounterHome, hb, ↓reduceIte]
        exact ⟨off, aOff, aOff.nextSlot, w, hOffStep.1, rfl, rfl, wBytes, rfl, rfl⟩, hInner, after,
        codeEq.symm⟩

/-- What is fixed while one loop runs. This is data. -/
public structure LoopRun (width : Width) where
  /-- the run of the function -/
  run : Run width
  /-- how the loop was lowered -/
  low : Lowered
  /-- how the loop was checked -/
  chk : Checked
  /-- the pieces of the loop's code -/
  code : LoopCode
  /-- the counter's type -/
  ty : Scalar
  /-- the lower bound -/
  lo : Atom
  /-- the upper bound -/
  hi : Atom
  /-- the loop's static bound on its iterations -/
  limit : Nat
  /-- the body -/
  body : Exp
  /-- the Flat state before the loop's code -/
  fst : Flat.State width.bits
  /-- how Core finishes the loop -/
  out : Core.Outcome
  /-- the upper bound's value -/
  upper : Nat

/-- The loop term. -/
public abbrev LoopRun.exp {width : Width} (r : LoopRun width) : Exp :=
  .loop r.ty r.lo r.hi r.limit r.body

/-- One iteration of the loop in Core, as `Exp.eval` gives it to `Exp.iterate`. -/
@[expose]
public def LoopRun.step {width : Width} (r : LoopRun width) (i : Nat) (s : State) :
    Option Core.Outcome :=
  (r.body.eval r.run.core (s.push (.scalar r.ty i))).map Outcome.pop

/-- The visits of one iteration of the loop, as `Borrow.NoAlias.visits` gives them. -/
@[expose]
public def LoopRun.visitStep {width : Width} (r : LoopRun width) (i : Nat) (s : State) :
    List Borrow.NoAlias.Visit :=
  Borrow.NoAlias.visits r.run.core r.body (s.push (.scalar r.ty i))

/-- The checker's context of the body. -/
@[expose]
public def LoopRun.bodyCtx {width : Width} (r : LoopRun width) : Check.Ctx :=
  (r.chk.ctx.push (.scalar r.ty) .counter).withLoop true

/-- How the body was checked. -/
@[expose]
public def LoopRun.bodyChk {width : Width} (r : LoopRun width) (tyBody : Option Ty) : Checked :=
  ⟨r.bodyCtx, tyBody, r.chk.loans, r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx r.exp⟩

/-- The scope of the body. -/
public abbrev LoopRun.bodyScope {width : Width} (r : LoopRun width) : Scope :=
  r.code.bodyScope r.low.scope r.ty

/-- How the body was lowered. -/
@[expose]
public def LoopRun.bodyLow {width : Width} (r : LoopRun width) : Lowered :=
  ⟨r.bodyScope, .none, r.code.inBody, r.code.afterBody, r.code.inner⟩

/-- What a run of a loop assumes besides the states at an iteration's head. This is proof-only
evidence. -/
public structure LoopRun.Ok {width : Width} (r : LoopRun width) : Prop where
  /-- the loop's code -/
  code : r.code.Ok r.low.scope r.ty r.lo r.hi r.body r.low
  /-- the body simulates -/
  sim : ExpSim width r.body
  /-- the data block holds everything the loop allocates -/
  fits : r.low.after.dataMax ≤ r.run.dataBytes
  /-- the function's `work` counts the word loops of the loop -/
  workFits : r.low.after.work ≤ r.run.work
  /-- the body's type -/
  typed : ∃ tyBody, Check.typeOf r.bodyCtx r.body = .ok tyBody
  /-- the body passed the borrow checker -/
  borrowed :
    ∃ result,
      Borrow.borrowExp r.bodyCtx r.chk.loans (r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx r.exp)
          r.body =
        .ok result
  /-- the checker's context describes the loop's scope -/
  agrees : Agrees r.low.scope r.chk.ctx
  /-- the body's callees realise their meanings -/
  callees : Callees r.run r.body
  /-- the destination may receive `()` -/
  dest : DestOk r.run r.low.scope r.low.before r.fst .unit r.low.dest
  /-- the scope has the target's width -/
  scopeWidth : r.low.scope.width = width
  /-- the counter is not `i32` -/
  notI32 : r.ty ≠ .i32
  /-- the counter is a `usize` or a word, whose numbers are those below `2 ^ width.bits` -/
  counterSize : r.ty.size width = 2 ^ width.bits
  /-- the upper bound is below `2 ^ width.bits` -/
  upper : r.upper < 2 ^ width.bits

/-- What holds in a state `fst` of an iteration whose counter is `i`, in a scope with an
allocation state and a Core state. This is proof-only evidence. -/
public structure LoopRun.At {width : Width} (r : LoopRun width) (scope : Scope) (alloc : Alloc)
    (i : Nat) (st : State) (fst : Flat.State width.bits) : Prop where
  /-- the states are related -/
  inv : Inv r.run scope alloc st fst
  /-- the loop's code so far kept what every term keeps -/
  keeps : Keeps r.run r.low.scope r.low.before none .none r.fst fst
  /-- the counter's slot holds the counter -/
  counter : fst.frame.slots r.code.counter = BitVec.ofNat width.bits i
  /-- the bound's slot holds the upper bound -/
  bound : fst.frame.slots r.code.bound = BitVec.ofNat width.bits r.upper

/-- The states at the head of an iteration whose counter is `i`. This is proof-only evidence. -/
public structure LoopRun.Head {width : Width} (r : LoopRun width) (i : Nat) (st : State)
    (fst : Flat.State width.bits) : Prop extends r.At r.low.scope r.low.before i st fst where
  /-- the counter is below `2 ^ width.bits` -/
  small : i < 2 ^ width.bits
  /-- the iterations from here give the loop's outcome -/
  iterate : Exp.iterate r.step (r.upper - i) i st = some r.out
  /-- every visit of them is sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep r.step (r.upper - i) i st,
      VisitOk width r.run.core visit

/-- Post-body invariant required to pop a loop counter back into the enclosing scope. This is
proof-only evidence. -/
public structure LoopBodyOut {width : Width} (r : LoopRun width) (tyBody : Option Ty) (st' : State)
    (fstS fstB : Flat.State width.bits) : Prop where
  /-- body kept untouched slots and memory -/
  keeps : Keeps r.run r.bodyScope r.code.inBody tyBody .none fstS fstB
  /-- body preserved the simulation invariant -/
  inv : Inv r.run r.bodyScope r.code.inBody st' fstB

/-- What holds once an iteration has bound its counter, in the state `fstS` before the body's
code, in the body's scope. -/
public abbrev LoopRun.Entered {width : Width} (r : LoopRun width) (i : Nat) (st : State)
    (fstS : Flat.State width.bits) : Prop :=
  r.At r.bodyScope r.code.inBody i (st.push (.scalar r.ty i)) fstS

/-- The three slots after the bounds' code are new, and the counter's home is allocated after
them. -/
public theorem LoopRun.Ok.grows {width : Width} {r : LoopRun width} (ok : r.Ok) :
    Alloc.Grows r.low.before r.code.afterHi ∧
      Alloc.Grows r.code.afterHi r.code.inBody ∧ Alloc.Grows r.code.inBody r.code.afterBody :=
  ⟨(simGrows_atomOperand ok.code.lo).trans (simGrows_atomOperand ok.code.hi),
    (Alloc.Grows.bump r.code.afterHi 3 : Alloc.Grows r.code.afterHi r.code.afterSlots).trans
      ok.code.home.grows,
    simGrows_lowerExp ok.code.body⟩

/-- Single-word counter representation built from a `LoopCode`. -/
private abbrev LoopCode.toRep (width : Width) (ty : Scalar) (c : LoopCode) :
    CounterRep width ty where
  afterHi := c.afterHi
  slotCount := 3
  testSlot := c.test
  testStmts := [.bin c.test .ult (.slot c.counter) (.slot c.bound)]
  incStmts := [.bin c.counter .add (.slot c.counter) (.imm 1)]
  home := c.home
  store := c.store
  inBody := c.inBody
  holdsSlots i upper frame :=
    frame.slots c.counter = BitVec.ofNat width.bits i ∧
      frame.slots c.bound = BitVec.ofNat width.bits upper

/-- Parametric loop view of a single-word `LoopRun`. -/
private abbrev LoopRun.toParam {width : Width} (r : LoopRun width) (st : State) : ParamLoop width :=
  ⟨⟨r.run, r.low, r.chk, st, r.fst⟩, ⟨r.ty, r.lo, r.hi, r.limit, r.body⟩, r.code.toRep width r.ty,
    r.code.inner, r.code.afterBody, r.out, r.upper⟩

section narrowRep

-- the target word width
variable {width : Width}
-- the single-word loop run
variable {r : LoopRun width}
-- the current counter value
variable {idx : Nat}
-- the Core state
variable {st : State}
-- the post-test Flat state
variable {fstT : Flat.State width.bits}

/-- Fresh-home proof for a single-word loop counter. -/
private theorem narrow_freshHome (ok : r.Ok) :
    FreshHome r.run r.code.afterHi r.code.inBody (r.code.counterVar r.ty) := by
  obtain ⟨-, grows, body⟩ := ok.grows
  have fits := ok.fits
  rw [ok.code.after] at fits
  have home := ok.code.home
  cases hb : borrowsAt 0 r.body with
  | true =>
    rw [hb] at home
    obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed home
    rw [ok.scopeWidth] at bOk
    exact
      CounterRep.freshHome_frame (q :=
        ⟨r.ty, r.code.toRep width r.ty, r.run,
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot r.code.counter)], r.ty.bytes width, b⟩)
        grows (Nat.le_trans body.size fits) bOk
  | false =>
    rw [hb] at home
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at home
    obtain ⟨homeEq, -, inBody⟩ := home
    have hnw : Ty.isWide width (.scalar r.ty) = false := by
      have := ok.code.notWide
      rw [ok.scopeWidth] at this
      simp [Ty.isWide, this]
    refine
      ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun _ h => by
        simp [LoopCode.counterVar, homeEq] at h⟩
    simp only [varCell, LoopCode.counterVar, homeEq, hnw, Bool.false_eq_true, ↓reduceIte,
      Cell.slots, List.mem_singleton] at hn
    subst hn
    rw [inBody]
    exact ⟨Nat.le_refl _, by simp [LoopCode.afterSlots]⟩

/-- Single-word test `FreshPhaseRun` at `{ fst with frame := fst.frame.set r.code.test ... }`. -/
private theorem narrow_testRunOut {i : Nat} {fst : Flat.State width.bits} (ok : r.Ok)
    (small : i < r.ty.size width)
    (holds : (r.code.toRep width r.ty).holdsSlots i r.upper fst.frame) :
    FreshPhaseRun r.run.flat r.low.before r.low.before (seqs (r.code.toRep width r.ty).testStmts)
      ((r.code.toRep width r.ty).testPost i r.upper) fst
      { fst with frame := fst.frame.set r.code.test (if i < r.upper then 1 else 0) } := by
  have hSlots := ok.grows.1.slots
  have hSmall : i < 2 ^ width.bits := by
    rw [← ok.counterSize]
    exact small
  have reach :
    Reaches r.run.flat (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)) fst
      { fst with frame := fst.frame.set r.code.test (if i < r.upper then 1 else 0) } := by
    simpa only [Flat.BinOp.eval, Flat.Operand.eval, holds.1, holds.2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSmall, Nat.mod_eq_of_lt ok.upper] using
      Reaches.bin (ctx := r.run.flat) fst r.code.test .ult (.slot r.code.counter)
        (.slot r.code.bound)
  exact
    ⟨reach, OnlyFresh.set (show r.low.before.nextSlot ≤ r.code.afterHi.nextSlot + 2 by omega) _,
      Alloc.Grows.refl _, by simp [Frame.set_slots], by simp [holds.1, holds.2]⟩

/-- Executing the single-word borrowed counter store writes `Memory.natBytes idx (r.ty.bytes width)`. -/
private theorem narrow_store_reach {b : BorrowedCounterData} (ok : r.Ok)
    (bOk :
      BorrowedHomeOk (width := width)
        ⟨r.ty, r.code.afterSlots, r.code.inBody, r.code.home, r.code.store,
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot r.code.counter)], r.ty.bytes width, b⟩)
    (small : idx < r.ty.size width)
    (holdsT : (r.code.toRep width r.ty).holdsSlots idx r.upper fstT.frame) :
    FreshSpan r.run r.low.scope fstT.mem
        ⟨r.run.dataAddr + b.off, (Ty.scalar r.ty).size width, false⟩ →
      ((frameAddrState fstT b).frame.slots b.afterAlloc.nextSlot).toNat = r.run.dataAddr + b.off →
      Reaches r.run.flat (seqs [.store b.memWidth (.slot b.addrSlot) 0 (.slot r.code.counter)])
        (frameAddrState fstT b)
        { frameAddrState fstT b with
          mem :=
            fstT.mem.writeBytes (r.run.dataAddr + b.off)
              (Memory.natBytes idx (r.ty.bytes width)) } := by
  intro span hAddr
  obtain ⟨-, -, tSlot⟩ := allocData_ok bOk.alloc
  dsimp only at tSlot
  have hEnd : r.run.dataAddr + b.off + r.ty.bytes width ≤ 2 ^ width.bits := span.endBound
  have pos : 0 < r.ty.bytes width := by
    rcases width.valid with hw | hw <;> cases h : r.ty <;> simp [Scalar.bytes, Width.bytes, hw]
  have hSmall : idx < 2 ^ width.bits := by
    rw [← ok.counterSize]
    exact small
  have hWr : fstT.mem.writable (r.run.dataAddr + b.off + 0) b.memWidth.bytes = true := by
    rw [Nat.add_zero, bOk.widthEq]
    simpa [Ty.size, Ty.shape] using span.writable
  rw [bOk.slotEq]
  simpa only [seqs, Nat.add_zero, bOk.widthEq] using
    reaches_frame_store
      ⟨r.run.flat, frameAddrState fstT b, b.memWidth, b.afterAlloc.nextSlot, r.code.counter,
        r.run.dataAddr + b.off, 0, idx⟩
      ⟨hAddr, by
        dsimp only
        omega, by
        dsimp only
        simp [Frame.set_slots, tSlot, LoopCode.counter, LoopCode.afterSlots, holdsT.1], hSmall, hWr⟩

/-- Establishes `CounterRep.Ok` for a single-word loop counter. -/
private theorem narrow_repOk (ok : r.Ok) :
    (r.code.toRep width r.ty).Ok r.run r.low.scope r.low.before r.upper := by
  have growsHi := ok.grows.1
  have freshH := narrow_freshHome ok
  have hCongr :
    ∀ {i : Nat} {f₁ f₂ : Flat.Frame width.bits},
      (∀ n,
          r.code.afterHi.nextSlot ≤ n → n < r.code.afterHi.nextSlot + 3 → f₂.slots n = f₁.slots n) →
        (r.code.toRep width r.ty).holdsSlots i r.upper f₁ →
        (r.code.toRep width r.ty).holdsSlots i r.upper f₂ :=
    fun hEq h =>
    ⟨(hEq _ (Nat.le_refl _) (by omega)).trans h.1,
      (hEq _ (by simp [LoopCode.bound]) (by simp [LoopCode.bound])).trans h.2⟩
  refine
    ⟨by
      rw [ok.counterSize]
      exact ok.upper, growsHi, ok.code.home.grows, freshH, hCongr, fun small holds =>
      ⟨_, narrow_testRunOut ok small holds⟩, fun {i fstB} _ holds =>
      ⟨_, Reaches.bin fstB r.code.counter .add (.slot r.code.counter) (.imm 1),
        OnlyFresh.set growsHi.slots _, Alloc.Grows.refl _, by
        simp [Flat.BinOp.eval, holds.1, holds.2, BitVec.ofNat_add_ofNat]⟩,
      fun {i st fst₀ fstT} small invT keepsT holdsT => ?_⟩
  have home := ok.code.home
  cases hb : borrowsAt 0 r.body with
  | true =>
    rw [hb] at home
    obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed home
    rw [ok.scopeWidth] at bOk
    exact
      enterFrame_shared (ctx :=
        ⟨r.ty, r.code.toRep width r.ty, r.run, r.low.scope, r.low.before, i, r.upper, st, fst₀,
          fstT, [.store b.memWidth (.slot b.addrSlot) 0 (.slot r.code.counter)], r.ty.bytes width,
          b⟩)
        bOk ⟨small, growsHi, freshH, hCongr, invT, keepsT, holdsT⟩
        (narrow_store_reach ok bOk small holdsT)
  | false =>
    rw [hb] at home
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at home
    obtain ⟨homeEq, storeEq, -⟩ := home
    have hle : r.ty.bytes width ≤ width.bytes := by
      have := ok.code.notWide
      rw [ok.scopeWidth] at this
      omega
    have hnw : Ty.isWide width (.scalar r.ty) = false := by simp [Ty.isWide, Nat.not_lt.2 hle]
    refine ⟨fstT, ?_, invT, ?_, keepsT, holdsT⟩
    · dsimp only [LoopCode.toRep]
      rw [storeEq]
      exact Reaches.skip _
    · simp only [varCell, homeEq, hnw, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [Ty.admits, small], i, by simp [wordOf, hle, Scalar.word_of_ne width ok.notI32], by
          simp [holdsT.1]⟩

/-- Converts `LoopRun.Ok` into `ParamLoop.Ok`. -/
private theorem LoopRun.Ok.toParamOk (ok : r.Ok) : (r.toParam st).Ok :=
  ⟨narrow_repOk ok, ok.code.body, ok.code.after, ok.sim, ok.fits, ok.workFits, ok.typed,
    ok.borrowed, ok.agrees, ok.callees, ok.dest⟩

/-- Converts `LoopRun.Head` into `ParamLoop.Head`. -/
private theorem LoopRun.Head.toParamHead {i : Nat} {fst : Flat.State width.bits} (ok : r.Ok)
    (head : r.Head i st fst) : (r.toParam st).Head i st fst :=
  ⟨⟨head.inv, head.keeps, head.counter, head.bound⟩, by
    rw [ok.counterSize]
    exact head.small, head.iterate, head.sound⟩

end narrowRep

/-- Iteration state for public `LoopRun.Head` and `LoopRun.Entered` transition lemmas. This is
data. -/
public structure LoopIterState (width : Width) where
  /-- loop execution bundle -/
  r : LoopRun width
  /-- current iteration counter -/
  idx : Nat
  /-- Core state at the loop head -/
  st : State
  /-- Flat state at the loop head -/
  fst : Flat.State width.bits

/-- Body-exit state for `LoopRun.Entered.leave`. This is data. -/
public structure LoopLeaveState (width : Width) where
  /-- loop-head iteration state -/
  iter : LoopIterState width
  /-- Core state after the loop body -/
  st' : State
  /-- Flat state after storing the loop counter -/
  fstS : Flat.State width.bits
  /-- Flat state after the loop body -/
  fstB : Flat.State width.bits
  /-- checked type of the loop body -/
  tyBody : Option Ty

/-- Prefix execution suffix and outcome for `LoopRun.Head.prefix`. This is data. -/
public structure LoopPrefixStep (width : Width) where
  /-- Flat state after storing the counter -/
  fstS : Flat.State width.bits
  /-- remaining statements after the inner body block -/
  rest : List Flat.Stmt
  /-- Flat outcome of the iteration -/
  out : Flat.Outcome width.bits

/-- Proof obligations for executing one loop iteration prefix in `LoopRun.Head.prefix`. This is
proof-only evidence. -/
public structure LoopPrefixReq {width : Width} (s : LoopIterState width)
    (step : LoopPrefixStep width) : Prop where
  /-- counter lies strictly below the upper bound -/
  below : s.idx < s.r.upper
  /-- counter store reaches `step.fstS` -/
  store :
    Reaches s.r.run.flat s.r.code.store { s.fst with frame := s.fst.frame.set s.r.code.test 1 }
      step.fstS
  /-- body block and trailing statements end in `step.out` -/
  ends : Ends s.r.run.flat (seqs (.block s.r.code.inner :: step.rest)) step.fstS step.out

/-- After the test of a head whose counter is below the bound, the code that stores the counter
binds the counter's cell, by delegating to `ParamLoop.Head.enter`. -/
public theorem LoopRun.Head.enter {width : Width} {s : LoopIterState width} (ok : s.r.Ok)
    (head : s.r.Head s.idx s.st s.fst) (below : s.idx < s.r.upper) :
    ∃ fstS,
      Reaches s.r.run.flat s.r.code.store { s.fst with frame := s.fst.frame.set s.r.code.test 1 }
          fstS ∧
        s.r.Entered s.idx s.st fstS := by
  have hSmall : s.idx < s.r.ty.size width := by
    rw [ok.counterSize]
    exact head.small
  have tOut := narrow_testRunOut ok hSmall ⟨head.counter, head.bound⟩
  simp only [below, ↓reduceIte] at tOut
  obtain ⟨fstS, reach, ent⟩ :=
    ParamLoop.Head.enter (ok.toParamOk (st := s.st)) (head.toParamHead ok) below tOut
  exact ⟨fstS, reach, ent.inv, ent.keeps, ent.holds.1, ent.holds.2⟩

/-- The body keeps the counter's slot, which is not writable, and the bound's, which no cell
occupies, and dropping the counter's cell after it gives `Inv` of the loop's scope, by
`ParamLoop.Entered.leave`. -/
public theorem LoopRun.Entered.leave {width : Width} {l : LoopLeaveState width} (ok : l.iter.r.Ok)
    (head : l.iter.r.Head l.iter.idx l.iter.st l.iter.fst)
    (ent : l.iter.r.Entered l.iter.idx l.iter.st l.fstS)
    (body : LoopBodyOut l.iter.r l.tyBody l.st' l.fstS l.fstB) :
    l.iter.r.At l.iter.r.low.scope l.iter.r.low.before l.iter.idx l.st'.pop l.fstB := by
  have left :=
    ParamLoop.Entered.leave (ok.toParamOk (st := l.iter.st)) (head.toParamHead ok)
      ⟨ent.inv, ent.keeps, ent.counter, ent.bound⟩ ⟨l.tyBody, body.keeps, body.inv⟩
  exact ⟨left.inv, left.keeps, left.holds.1, left.holds.2⟩

/-- Executing one iteration's prefix runs the bound test, skips the exit branch, and stores the
counter before entering the body block, via `ParamLoop.Head.prefix`. -/
public theorem LoopRun.Head.prefix {width : Width} {s : LoopIterState width}
    {step : LoopPrefixStep width} (ok : s.r.Ok) (head : s.r.Head s.idx s.st s.fst)
    (req : LoopPrefixReq s step) :
    Ends s.r.run.flat
      (seqs
        (.bin s.r.code.test .ult (.slot s.r.code.counter) (.slot s.r.code.bound) ::
          .ite (.slot s.r.code.test) .skip (.br 1) ::
          s.r.code.store :: .block s.r.code.inner :: step.rest))
      s.fst step.out := by
  have hSmall : s.idx < s.r.ty.size width := by
    rw [ok.counterSize]
    exact head.small
  have tOut := narrow_testRunOut ok hSmall ⟨head.counter, head.bound⟩
  simp only [req.below, ↓reduceIte] at tOut
  exact ParamLoop.Head.prefix (p := s.r.toParam s.st) req.below tOut req.store req.ends

/-- Evaluates the single-word loop bounds and moves them into `(bound, counter)`, returning a
`FreshPhase` from the ticked state. -/
private theorem narrow_init_run {width : Width} {s : LoopSimCtx width} {c : LoopCode}
    (ready : LoopSimReady s) (notI32 : s.term.ty ≠ .i32)
    (codeOk : c.Ok s.base.low.scope s.term.ty s.term.lo s.term.hi s.term.body s.base.low) :
    FreshPhase s.base.run.flat s.base.low.before s.base.low.before
      (seqs [c.loCode, c.hiCode, .mov c.bound c.hiOp, .mov c.counter c.loOp])
      { s.base.flatState with cost := s.base.flatState.cost + 1 } fun fst₄ =>
      (c.toRep width s.term.ty).holdsSlots s.loVal s.hiVal fst₄.frame := by
  have growsLo := simGrows_atomOperand codeOk.lo
  have growsHi := simGrows_atomOperand codeOk.hi
  obtain ⟨fst₁, wLo⟩ :=
    FreshPhase.of_atomOperand ready.before.inv.tick codeOk.lo (Atom.evalScalar_eval ready.loEval)
  obtain ⟨fst₂, wHi⟩ :=
    FreshPhase.of_atomOperand
      ((wLo.fresh.inv ready.before.inv.tick).realloc (ready.before.inv.allocated.grow growsLo))
      codeOk.hi (Atom.evalScalar_eval ready.hiEval)
  have loWord := wLo.post
  have hiWord := wHi.post
  rw [Scalar.word_of_ne width notI32] at loWord hiWord
  have loBel : ∀ k, c.loOp = .slot k → k < c.afterLo.nextSlot := fun k hk =>
    atomOperand_below (c :=
      ⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state, s.base.flatState⟩)
      ready.before.inv ⟨s.term.lo, c.loCode, k, c.afterLo⟩
      (by
        rw [← hk]
        exact codeOk.lo)
  have hSlots := (growsLo.trans growsHi).slots
  have hGrowsHi := growsHi.slots
  let fst₃ : Flat.State width.bits :=
    { fst₂ with frame := fst₂.frame.set c.bound (c.hiOp.eval fst₂.frame) }
  let fst₄ : Flat.State width.bits :=
    { fst₃ with frame := fst₃.frame.set c.counter (c.loOp.eval fst₃.frame) }
  have loKept : c.loOp.eval fst₃.frame = BitVec.ofNat width.bits s.loVal :=
    ((wHi.fresh.trans
              (OnlyFresh.set (n := c.bound)
                (by
                  simp only [LoopCode.bound]
                  omega)
                _)).operand
          loBel).trans
      loWord
  exact
    ⟨fst₄,
      Reaches.seqs_cons wLo.reaches
        (Reaches.seqs_cons wHi.reaches
          ((Reaches.mov fst₂ c.bound c.hiOp).seqs_cons (Reaches.mov fst₃ c.counter c.loOp))),
      (wLo.fresh.trans (wHi.fresh.mono growsLo.slots)).trans
        ((OnlyFresh.set (show s.base.low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
          (OnlyFresh.set hSlots _)),
      Alloc.Grows.refl _, by simp [fst₄, fst₃, loKept], by
      simp [fst₄, fst₃, LoopCode.bound, LoopCode.counter, hiWord]⟩

/-- A word-sized loop whose counter fits in a single machine word simulates when its body does. -/
private theorem loop_sim_narrow {width : Width} {s : LoopSimCtx width} (ready : LoopSimReady s)
    (counterTy : s.term.ty = .usize ∨ s.term.ty = .u64)
    (hwide : ¬width.bytes < s.term.ty.bytes width) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  have hnw : ¬s.base.low.scope.width.bytes < s.term.ty.bytes s.base.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hwide
  obtain ⟨c, codeOk⟩ := lowered_loop hnw ready.before.lowered
  have notI32 : s.term.ty ≠ .i32 := by rcases counterTy with h | h <;> simp [h]
  have counterSize : s.term.ty.size width = 2 ^ width.bits := by
    have hnb : s.term.ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hwide
    rcases width.valid with hw | hw <;> rcases counterTy with h | h <;>
      simp [h, Scalar.bytes, Scalar.size, Width.bytes, hw] at hnb ⊢
  let r : LoopRun width :=
    ⟨s.base.run, s.base.low, s.base.chk, c, s.term.ty, s.term.lo, s.term.hi, s.term.limit,
      s.term.body, s.base.flatState, s.out, s.hiVal⟩
  have ok : r.Ok :=
    ⟨codeOk, ready.sim, ready.before.fits, ready.before.workFits, ready.typedBody,
      loop_borrowed_body ready.before.borrowed, ready.before.agrees,
      ready.before.callees.mono
        ⟨fun _ h => by simpa [callSites] using h, fun _ h => by simpa [externSites] using h,
          fun _ h => by simpa [syscallSites] using h⟩,
      ready.before.dest .unit ready.tyUnit, ready.before.inv.scopeWidth, notI32, counterSize,
      Nat.lt_of_lt_of_le
        (Inv.atom_lt (c :=
          ⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state, s.base.flatState⟩) (q :=
          ⟨s.term.hi, s.term.ty, s.hiVal⟩) ready.before.inv (Atom.evalScalar_eval ready.hiEval))
        (Nat.le_of_eq counterSize)⟩
  exact
    loop_sim_run (pl :=
      ⟨s, c.toRep width s.term.ty, c.inner, c.afterBody,
        [c.loCode, c.hiCode, .mov c.bound c.hiOp, .mov c.counter c.loOp]⟩)
      ready (ok.toParamOk (st := s.base.state))
      (by simpa [seqs, LoopCode.iteration, CounterRep.iteration] using codeOk.code)
      (narrow_init_run ready notI32 codeOk)

/-! ## Wide (`u64` on 32-bit) loops -/

/-- The pieces of a wide `u64` loop's lowered code on 32-bit targets. This is data. -/
private structure LoopCodeWide where
  /-- code of the lower bound's operand -/
  loCode : Flat.Stmt
  /-- low 32-bit operand of the lower bound -/
  loLo : Flat.Operand
  /-- high 32-bit operand of the lower bound -/
  loHi : Flat.Operand
  /-- allocation state after the lower bound -/
  afterLo : Alloc
  /-- code of the upper bound's operand -/
  hiCode : Flat.Stmt
  /-- low 32-bit operand of the upper bound -/
  hiLo : Flat.Operand
  /-- high 32-bit operand of the upper bound -/
  hiHi : Flat.Operand
  /-- allocation state after the upper bound -/
  afterHi : Alloc
  /-- counter variable's home -/
  home : Home
  /-- code storing the counter into the data block when borrowed -/
  store : Flat.Stmt
  /-- allocation state the body is lowered from -/
  inBody : Alloc
  /-- body's code -/
  inner : Flat.Stmt
  /-- allocation state after the body -/
  afterBody : Alloc

/-- Low 32-bit slot of the wide loop counter. -/
private abbrev LoopCodeWide.cLo (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot

/-- High 32-bit slot of the wide loop counter. -/
private abbrev LoopCodeWide.cHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 1

/-- Low 32-bit slot of the wide loop upper bound. -/
private abbrev LoopCodeWide.bLo (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 2

/-- High 32-bit slot of the wide loop upper bound. -/
private abbrev LoopCodeWide.bHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 3

/-- Temporary slot holding the combined 64-bit comparison result. -/
private abbrev LoopCodeWide.test (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 7

/-- Frame invariant stating that a wide loop's four header slots hold the 32-bit limbs of the
counter `i` and upper bound `upper`. This is proof-only evidence. -/
private structure WideSlots (c : LoopCodeWide) (i upper : Nat) (frame : Flat.Frame Width.w32.bits) :
    Prop where
  /-- low 32-bit counter slot holds `i % 2 ^ 32` -/
  counterLo : frame.slots c.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32)
  /-- high 32-bit counter slot holds `i / 2 ^ 32` -/
  counterHi : frame.slots c.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)
  /-- low 32-bit bound slot holds `upper % 2 ^ 32` -/
  boundLo : frame.slots c.bLo = BitVec.ofNat Width.w32.bits (upper % 2 ^ 32)
  /-- high 32-bit bound slot holds `upper / 2 ^ 32` -/
  boundHi : frame.slots c.bHi = BitVec.ofNat Width.w32.bits (upper / 2 ^ 32)

/-- Wide 64-bit counter representation built from a `LoopCodeWide`. -/
private abbrev LoopCodeWide.toRep (c : LoopCodeWide) : CounterRep .w32 .u64 where
  afterHi := c.afterHi
  slotCount := 9
  testSlot := c.test
  testStmts :=
    [.bin (c.afterHi.nextSlot + 4) .ult (.slot c.cHi) (.slot c.bHi),
      .bin (c.afterHi.nextSlot + 5) .eq (.slot c.cHi) (.slot c.bHi),
      .bin (c.afterHi.nextSlot + 6) .ult (.slot c.cLo) (.slot c.bLo),
      .bin c.test .band (.slot (c.afterHi.nextSlot + 5)) (.slot (c.afterHi.nextSlot + 6)),
      .bin c.test .bor (.slot (c.afterHi.nextSlot + 4)) (.slot c.test)]
  incStmts :=
    [.bin c.cLo .add (.slot c.cLo) (.imm 1),
      .bin (c.afterHi.nextSlot + 8) .eq (.slot c.cLo) (.imm 0),
      .bin c.cHi .add (.slot c.cHi) (.slot (c.afterHi.nextSlot + 8))]
  home := c.home
  store := c.store
  inBody := c.inBody
  holdsSlots := WideSlots c

/-- The wide `u64` counter lives in its slot pair, or in the data block when borrowed by the body. -/
private abbrev CounterHomeWide (borrowed : Bool) (c : LoopCodeWide) : Prop :=
  if borrowed then
    ∃ b : BorrowedCounterData,
      BorrowedHomeOk (width := .w32)
        ⟨.u64, c.toRep.afterSlots, c.inBody, c.home, c.store,
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot c.cLo),
            .store b.memWidth (.slot b.addrSlot) 4 (.slot c.cHi)],
          4, b⟩
  else c.home = .slot c.cLo ∧ c.store = .skip ∧ c.inBody = c.toRep.afterSlots

/-- The body of a wide loop is lowered from an allocation state at or after its nine slots. -/
private theorem CounterHomeWide.grows {borrowed : Bool} {c : LoopCodeWide}
    (h : CounterHomeWide borrowed c) : Alloc.Grows c.toRep.afterSlots c.inBody := by
  cases borrowed with
  | true =>
    simp only [CounterHomeWide, ↓reduceIte] at h
    obtain ⟨_, bOk⟩ := h
    exact bOk.grows
  | false =>
    simp only [CounterHomeWide, Bool.false_eq_true, ↓reduceIte] at h
    rw [h.2.2]
    exact Alloc.Grows.refl _

/-- What `lower` produces for a wide `u64` loop on 32-bit targets. This is proof-only evidence. -/
private structure LoopCodeWide.Ok (scope : Scope) (lo hi : Atom) (body : Exp) (low : Lowered)
    (c : LoopCodeWide) : Prop where
  /-- target scope width is 32-bit -/
  w32 : scope.width = .w32
  /-- lower bound lowers via `atomWide` -/
  lo : atomWide scope lo low.before = .ok ((c.loCode, c.loLo, c.loHi), c.afterLo)
  /-- upper bound lowers via `atomWide` -/
  hi : atomWide scope hi c.afterLo = .ok ((c.hiCode, c.hiLo, c.hiHi), c.afterHi)
  /-- counter home matches whether the body borrows it -/
  home : CounterHomeWide (borrowsAt 0 body) c
  /-- body lowers in `c.toRep.bodyScope scope` -/
  body : lowerExp (c.toRep.bodyScope scope) body .none c.inBody = .ok (c.inner, c.afterBody)
  /-- post-loop allocator restores `dataTop` -/
  after : low.after = { c.afterBody with dataTop := c.afterHi.dataTop }
  /-- full lowered statement matches the wide loop layout -/
  code :
    low.code =
      seqs
        [.tick 1, c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo,
          .mov c.cHi c.loHi, .block (.loop (c.toRep.iteration c.inner))]

/-- How `lower` lowers a wide `u64` loop on a 32-bit target. -/
private theorem lowered_loop_wide {term : LoopTerm} {low : Lowered} (hw : low.scope.width = .w32)
    (hty : term.ty = .u64)
    (h :
      lowerExp low.scope (.loop term.ty term.lo term.hi term.limit term.body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCodeWide, c.Ok low.scope term.lo term.hi term.body low := by
  rw [hty, lowerExp_loop] at h
  have hlt : low.scope.width.bytes < Scalar.bytes low.scope.width .u64 := by
    simp [hw, Width.bytes, Width.w32, Scalar.bytes]
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨loRes, afterLo, hLoStep⟩ := simBind_ok h
  obtain ⟨hiRes, afterHi, hHiStep⟩ := simBind_ok hLoStep.2
  have s3 := simFresh3_bind_ok hHiStep.2
  have s6 := simFresh3_bind_ok s3
  have rest := simFresh3_bind_ok s6
  simp only [Nat.add_assoc, Nat.reduceAdd] at rest
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  cases hb : borrowsAt 0 term.body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨innerCode, hInner, codeEq⟩ := lowered_loop_tail inner
    exact
      ⟨⟨loRes.1, loRes.2.1, loRes.2.2, afterLo, hiRes.1, hiRes.2.1, hiRes.2.2, afterHi, _, _, _,
          innerCode, _⟩,
        hw, hLoStep.1, hHiStep.1, by simp [CounterHomeWide, hb], hInner, after, codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, aOff, hOffStep⟩ := simBind_ok inner
    obtain ⟨w, _, hWStep⟩ := simBind_ok (simFresh_bind_ok hOffStep.2)
    obtain ⟨wBytes, rfl⟩ := accessOf_ok hWStep.1
    obtain ⟨innerCode, hInner, codeEq⟩ := lowered_loop_tail hWStep.2
    rw [hw] at hOffStep wBytes codeEq
    simp only [Width.bytes, Width.w32] at wBytes codeEq
    exact
      ⟨⟨loRes.1, loRes.2.1, loRes.2.2, afterLo, hiRes.1, hiRes.2.1, hiRes.2.2, afterHi, .frame off,
          seqs
            [.frameAddr aOff.nextSlot off,
              .store w (.slot aOff.nextSlot) 0 (.slot afterHi.nextSlot),
              .store w (.slot aOff.nextSlot) 4 (.slot (afterHi.nextSlot + 1))],
          _, innerCode, _⟩,
        hw, hLoStep.1, hHiStep.1, by
        simp only [CounterHomeWide, hb, ↓reduceIte]
        exact ⟨⟨off, aOff, aOff.nextSlot, w⟩, hOffStep.1, rfl, rfl, wBytes, rfl, rfl⟩, hInner,
        after, codeEq.symm⟩

/-- Writing the low 4 bytes and then high 4 bytes of a 64-bit counter equals writing all 8 bytes,
proved via `LowerSimLimb64.natBytes8_eq_lo_hi`. -/
private theorem writeBytes_split_u64 (mem : Memory) (addr i : Nat) (small : i < 2 ^ 64) :
    (mem.writeBytes addr (Memory.natBytes (i % 2 ^ 32) 4)).writeBytes (addr + 4)
        (Memory.natBytes (i / 2 ^ 32) 4) =
      mem.writeBytes addr (Memory.natBytes i 8) := by
  have hSplit := natBytes8_eq_lo_hi (BitVec.ofNat 64 i)
  have hLo : (lo32 (BitVec.ofNat 64 i)).toNat = i % 2 ^ 32 := by
    rw [lo32_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hHi : (hi32 (BitVec.ofNat 64 i)).toNat = i / 2 ^ 32 := by
    rw [hi32_ofNat small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, hLo, hHi] at hSplit
  rw [hSplit, ← writeBytes_append]
  simp [Memory.natBytes_length]

/-- Incrementing the `(lo, hi)` 32-bit limbs of `i` via `+ 1` and wrap-to-zero carry gives the
32-bit limbs of `i + 1`. -/
private theorem wide_inc_limbs {i : Nat} {lo hi : Word Width.w32.bits} (hIncLt : i + 1 < 2 ^ 64)
    (hLoEq : lo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32))
    (hHiEq : hi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)) :
    Flat.BinOp.add.eval lo (BitVec.ofNat Width.w32.bits 1) =
        BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) ∧
      Flat.BinOp.add.eval hi
          (Flat.BinOp.eq.eval (Flat.BinOp.add.eval lo (BitVec.ofNat Width.w32.bits 1))
            (BitVec.ofNat Width.w32.bits 0)) =
        BitVec.ofNat Width.w32.bits ((i + 1) / 2 ^ 32) := by
  have hLo :
    Flat.BinOp.add.eval lo (BitVec.ofNat Width.w32.bits 1) =
      BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, hLoEq, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Width.w32]
    omega
  refine ⟨hLo, ?_⟩
  rw [hLo]
  apply BitVec.eq_of_toNat_eq
  have hEqIff :
    (BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) = BitVec.ofNat Width.w32.bits 0) ↔
      (i + 1) % 2 ^ 32 = 0 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, Width.w32]
    omega
  simp only [Flat.BinOp.eval, hHiEq, hEqIff]
  split
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Width.w32]
    change (i / 2 ^ 32 % 2 ^ 32 + 1) % 2 ^ 32 = (i + 1) / 2 ^ 32 % 2 ^ 32
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Width.w32]
    change (i / 2 ^ 32 % 2 ^ 32 + 0) % 2 ^ 32 = (i + 1) / 2 ^ 32 % 2 ^ 32
    omega

section wideRep

-- the 32-bit function run
variable {run : Run .w32}
-- the lowering scope
variable {scope : Scope}
-- the lower and upper bound atoms
variable {lo hi : Atom}
-- the loop body expression
variable {body : Exp}
-- the lowered loop bundle
variable {low : Lowered}
-- the lowered wide loop pieces
variable {c : LoopCodeWide}
-- the current counter and upper bound
variable {i upper : Nat}
-- the post-test Flat state
variable {fstT : Flat.State Width.w32.bits}

/-- Five-instruction 64-bit unsigned `<` comparison establishes `c.toRep.testPost` via
`FreshPhase.of_isPure` and `LowerSimLimb64.pair64_cmp_ult`. -/
private theorem wide_test_run {fst : Flat.State Width.w32.bits}
    (hb : low.before.nextSlot ≤ c.afterHi.nextSlot) (iLt : i < 2 ^ 64) (uLt : upper < 2 ^ 64)
    (holds : c.toRep.holdsSlots i upper fst.frame) :
    FreshPhase run.flat low.before low.before (seqs c.toRep.testStmts) fst
      (c.toRep.testPost i upper) := by
  refine
    FreshPhase.of_isPure (by simp [seqs, isPure])
      (fun d hd => by
        simp only [seqs, pureWrites, List.mem_append, List.mem_singleton, LoopCodeWide.test] at hd
        omega)
      (Alloc.Grows.refl _) ?_
  have hCmp := pair64_cmp_ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 upper)
  simp only [lo32_ofNat, hi32_ofNat iLt, hi32_ofNat uLt] at hCmp
  have hRhs :
    lo32 (Flat.BinOp.ult.eval (BitVec.ofNat 64 i) (BitVec.ofNat 64 upper)) =
      if i < upper then 1 else 0 := by
    simp only [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iLt, Nat.mod_eq_of_lt uLt]
    split <;> rfl
  have hPres :
    ∀ k < c.afterHi.nextSlot + 4,
      (runPure fst.frame (seqs c.toRep.testStmts)).slots k = fst.frame.slots k :=
    fun k hk => by
    simp [seqs, runPure, Frame.set_slots, LoopCodeWide.test,
      show k ≠ c.afterHi.nextSlot + 4 by omega, show k ≠ c.afterHi.nextSlot + 5 by omega,
      show k ≠ c.afterHi.nextSlot + 6 by omega, show k ≠ c.afterHi.nextSlot + 7 by omega]
  refine
    ⟨?_, (hPres _ (by simp [LoopCodeWide.cLo])).trans holds.counterLo,
      (hPres _ (by simp [LoopCodeWide.cHi])).trans holds.counterHi,
      (hPres _ (by simp [LoopCodeWide.bLo])).trans holds.boundLo,
      (hPres _ (by simp [LoopCodeWide.bHi])).trans holds.boundHi⟩
  have hVal :
    (runPure fst.frame (seqs c.toRep.testStmts)).slots c.test =
      (Flat.BinOp.ult.eval (BitVec.ofNat 32 (i / 2 ^ 32)) (BitVec.ofNat 32 (upper / 2 ^ 32)) |||
        (Flat.BinOp.eq.eval (BitVec.ofNat 32 (i / 2 ^ 32)) (BitVec.ofNat 32 (upper / 2 ^ 32)) &&&
          Flat.BinOp.ult.eval (BitVec.ofNat 32 (i % 2 ^ 32))
            (BitVec.ofNat 32 (upper % 2 ^ 32)))) := by
    simp only [seqs, runPure, Frame.set_slots, Operand.eval_slot, LoopCodeWide.test,
      LoopCodeWide.cHi, LoopCodeWide.bHi, LoopCodeWide.cLo, LoopCodeWide.bLo,
      Nat.add_left_cancel_iff, show (1 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 4 by decide,
      show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 6 by decide,
      show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide,
      show c.afterHi.nextSlot ≠ c.afterHi.nextSlot + 5 by omega,
      show c.afterHi.nextSlot ≠ c.afterHi.nextSlot + 4 by omega, ↓reduceIte]
    rw [holds.counterLo, holds.counterHi, holds.boundLo, holds.boundHi]
    rfl
  exact hVal.trans (hCmp.trans hRhs)

/-- Three-instruction wide counter increment establishes `c.toRep.holdsSlots (i + 1) upper` via
`FreshPhase.of_isPure` and `wide_inc_limbs`. -/
private theorem wide_inc_run {fstB : Flat.State Width.w32.bits}
    (hb : low.before.nextSlot ≤ c.afterHi.nextSlot) (hIncLt : i + 1 < 2 ^ 64)
    (holds : c.toRep.holdsSlots i upper fstB.frame) :
    FreshPhase run.flat low.before low.before (seqs c.toRep.incStmts) fstB fun fstNext =>
      c.toRep.holdsSlots (i + 1) upper fstNext.frame := by
  have hLimbs := wide_inc_limbs hIncLt holds.counterLo holds.counterHi
  exact
    FreshPhase.of_isPure (by simp [seqs, isPure])
      (fun d hd => by
        simp only [seqs, pureWrites, List.mem_append, List.mem_singleton, LoopCodeWide.cLo,
          LoopCodeWide.cHi] at hd
        omega)
      (Alloc.Grows.refl _)
      ⟨by simpa [seqs, runPure, Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi] using hLimbs.1,
        by
        simpa [seqs, runPure, Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi] using hLimbs.2,
        by
        simp [seqs, runPure, Frame.set_slots, LoopCodeWide.bLo, LoopCodeWide.cHi, LoopCodeWide.cLo,
          holds.boundLo],
        by
        simp [seqs, runPure, Frame.set_slots, LoopCodeWide.bHi, LoopCodeWide.cHi, LoopCodeWide.cLo,
          holds.boundHi]⟩

/-- Fresh-home proof for a wide `u64` loop counter. -/
private theorem wide_freshHome (codeOk : c.Ok scope lo hi body low)
    (fits : low.after.dataMax ≤ run.dataBytes) :
    FreshHome run c.afterHi c.inBody c.toRep.counterVar := by
  have grows :=
    (Alloc.Grows.bump c.afterHi 9 : Alloc.Grows c.afterHi c.toRep.afterSlots).trans
      codeOk.home.grows
  have bodyG := simGrows_lowerExp codeOk.body
  rw [codeOk.after] at fits
  have hHome := codeOk.home
  cases hb : borrowsAt 0 body with
  | true =>
    simp only [hb, CounterHomeWide, ↓reduceIte] at hHome
    obtain ⟨b, bOk⟩ := hHome
    exact
      CounterRep.freshHome_frame (q :=
        ⟨.u64, c.toRep, run,
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot c.cLo),
            .store b.memWidth (.slot b.addrSlot) 4 (.slot c.cHi)],
          4, b⟩)
        grows (Nat.le_trans bodyG.size fits) bOk
  | false =>
    simp only [hb, CounterHomeWide, Bool.false_eq_true, ↓reduceIte] at hHome
    obtain ⟨homeEq, -, inBody⟩ := hHome
    refine ⟨grows, Nat.le_trans bodyG.size fits, fun n hn => ?_, fun _ h => by simp [homeEq] at h⟩
    simp only [varCell, homeEq, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32, Cell.slots] at hn
    rw [inBody]
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨by simp [LoopCodeWide.cLo], by simp [LoopCodeWide.cLo]⟩
    · rcases List.mem_singleton.1 hn with rfl
      exact ⟨by simp [LoopCodeWide.cLo], by simp [LoopCodeWide.cLo]⟩

/-- Executing the two 32-bit word stores for a borrowed wide `u64` counter writes
`Memory.natBytes i 8`. -/
private theorem wide_store_reach {b : BorrowedCounterData}
    (bOk :
      BorrowedHomeOk (width := .w32)
        ⟨.u64, c.toRep.afterSlots, c.inBody, c.home, c.store,
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot c.cLo),
            .store b.memWidth (.slot b.addrSlot) 4 (.slot c.cHi)],
          4, b⟩)
    (hSmall : i < 2 ^ 64) (holdsT : WideSlots c i upper fstT.frame)
    (span :
      FreshSpan run scope fstT.mem ⟨run.dataAddr + b.off, (Ty.scalar .u64).size .w32, false⟩) :
    ((frameAddrState fstT b).frame.slots b.afterAlloc.nextSlot).toNat = run.dataAddr + b.off →
      Reaches run.flat
        (seqs
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot c.cLo),
            .store b.memWidth (.slot b.addrSlot) 4 (.slot c.cHi)])
        (frameAddrState fstT b)
        { frameAddrState fstT b with
          mem := fstT.mem.writeBytes (run.dataAddr + b.off) (Memory.natBytes i 8) } := by
  intro hAddr
  obtain ⟨-, -, tSlot⟩ := allocData_ok bOk.alloc
  dsimp only at tSlot
  have hEnd : run.dataAddr + b.off + 8 ≤ 2 ^ 32 := by
    simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, Width.bits, Width.w32] using span.endBound
  have hWr : fstT.mem.writable (run.dataAddr + b.off) 8 = true := by
    simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes] using span.writable
  have storeLimb (mem : Memory) (srcSlot off val : Nat) (hOff : off + 4 ≤ 8) (hVal : val < 2 ^ 32)
    (hSlot : (frameAddrState fstT b).frame.slots srcSlot = BitVec.ofNat Width.w32.bits val)
    (hM : mem.writable (run.dataAddr + b.off) 8 = true) :
    Reaches run.flat (.store b.memWidth (.slot b.afterAlloc.nextSlot) off (.slot srcSlot))
      { frameAddrState fstT b with mem }
      { frameAddrState fstT b with
        mem := mem.writeBytes (run.dataAddr + b.off + off) (Memory.natBytes val 4) } := by
    simpa only [bOk.widthEq] using
      reaches_frame_store
        ⟨run.flat, { frameAddrState fstT b with mem }, b.memWidth, b.afterAlloc.nextSlot, srcSlot,
          run.dataAddr + b.off, off, val⟩
        ⟨hAddr, by simpa [Width.w32] using (show run.dataAddr + b.off + off < 2 ^ 32 by omega),
          hSlot, by simpa [Width.w32] using hVal, by
          rw [bOk.widthEq]
          simpa using writable_within hM (start := off) (len := 4) hOff⟩
  rw [bOk.slotEq]
  have r1 :=
    storeLimb fstT.mem c.cLo 0 (i % 2 ^ 32) (by omega) (Nat.mod_lt i (by decide))
      (by simp [Frame.set_slots, tSlot, LoopCodeWide.cLo, holdsT.counterLo]) hWr
  simp only [Nat.add_zero] at r1
  have r2 :=
    storeLimb (fstT.mem.writeBytes (run.dataAddr + b.off) (Memory.natBytes (i % 2 ^ 32) 4)) c.cHi 4
      (i / 2 ^ 32) (by omega) (by omega)
      (by simp [Frame.set_slots, tSlot, LoopCodeWide.cHi, holdsT.counterHi])
      (by simpa [writable_writeBytes] using hWr)
  rw [writeBytes_split_u64 fstT.mem (run.dataAddr + b.off) i hSmall] at r2
  exact r1.seqs_cons r2

/-- Establishes `CounterRep.Ok` for a wide `u64` loop counter. -/
private theorem wide_repOk {upper : Nat} (codeOk : c.Ok scope lo hi body low)
    (fits : low.after.dataMax ≤ run.dataBytes) (upperLt : upper < 2 ^ 64) :
    c.toRep.Ok run scope low.before upper := by
  have growsHi := (simGrows_atomWide codeOk.lo).trans (simGrows_atomWide codeOk.hi)
  have freshH := wide_freshHome codeOk fits
  have hCongr :
    ∀ {i : Nat} {f₁ f₂ : Flat.Frame Width.w32.bits},
      (∀ n, c.afterHi.nextSlot ≤ n → n < c.afterHi.nextSlot + 9 → f₂.slots n = f₁.slots n) →
        c.toRep.holdsSlots i upper f₁ → c.toRep.holdsSlots i upper f₂ :=
    fun hEq h =>
    ⟨(hEq _ (Nat.le_refl _) (by omega)).trans h.counterLo,
      (hEq _ (by simp [LoopCodeWide.cHi]) (by simp [LoopCodeWide.cHi])).trans h.counterHi,
      (hEq _ (by simp [LoopCodeWide.bLo]) (by simp [LoopCodeWide.bLo])).trans h.boundLo,
      (hEq _ (by simp [LoopCodeWide.bHi]) (by simp [LoopCodeWide.bHi])).trans h.boundHi⟩
  refine
    ⟨upperLt, growsHi, codeOk.home.grows, freshH, hCongr, fun small holds =>
      wide_test_run growsHi.slots small upperLt holds, fun below holds =>
      wide_inc_run growsHi.slots (by omega) holds, fun {i st fst₀ fstT} small invT keepsT holdsT =>
      ?_⟩
  have hHome := codeOk.home
  cases hb : borrowsAt 0 body with
  | true =>
    simp only [hb, CounterHomeWide, ↓reduceIte] at hHome
    obtain ⟨b, bOk⟩ := hHome
    exact
      enterFrame_shared (ctx :=
        ⟨.u64, c.toRep, run, scope, low.before, i, upper, st, fst₀, fstT,
          [.store b.memWidth (.slot b.addrSlot) 0 (.slot c.cLo),
            .store b.memWidth (.slot b.addrSlot) 4 (.slot c.cHi)],
          4, b⟩)
        bOk ⟨small, growsHi, freshH, hCongr, invT, keepsT, holdsT⟩ fun span hAddr =>
        wide_store_reach bOk small holdsT span hAddr
  | false =>
    simp only [hb, CounterHomeWide, Bool.false_eq_true, ↓reduceIte] at hHome
    obtain ⟨homeEq, storeEq, -⟩ := hHome
    have vc :
      varCell .w32 run.dataAddr c.toRep.counterVar = ⟨.scalar .u64, .pair c.cLo, false⟩ := by
      simp [varCell, homeEq, LoopCodeWide.cLo]
      decide
    refine ⟨fstT, ?_, invT, ?_, keepsT, holdsT⟩
    · dsimp only [LoopCodeWide.toRep]
      rw [storeEq]
      exact Reaches.skip _
    · rw [vc]
      have hSmall64 : i < 18446744073709551616 := by simpa [Scalar.size] using small
      simp [Holds, Ty.admits, Scalar.size, hSmall64, holdsT.counterLo, holdsT.counterHi,
        Scalar.bytes, Width.bytes, Width.w32]

/-- Postcondition of `wide_mov_limbs`: the four wide-loop header slots hold the four bound
operands from `f₀`. This is proof-only evidence. -/
private structure WideMovedLimbs (c : LoopCodeWide) (f₀ f₁ : Flat.Frame Width.w32.bits) : Prop where
  /-- low counter slot holds `c.loLo` -/
  cLoEq : f₁.slots c.cLo = c.loLo.eval f₀
  /-- high counter slot holds `c.loHi` -/
  cHiEq : f₁.slots c.cHi = c.loHi.eval f₀
  /-- low bound slot holds `c.hiLo` -/
  bLoEq : f₁.slots c.bLo = c.hiLo.eval f₀
  /-- high bound slot holds `c.hiHi` -/
  bHiEq : f₁.slots c.bHi = c.hiHi.eval f₀

/-- Pure four-move phase copying `(hiLo, hiHi, loLo, loHi)` into `(bLo, bHi, cLo, cHi)`. -/
private theorem wide_mov_limbs {fst₂ : Flat.State Width.w32.bits}
    (hSlotsGe : low.before.nextSlot ≤ c.afterHi.nextSlot)
    (hGe :
      ∀ {f : Flat.Frame Width.w32.bits} {op : Flat.Operand} {k : Nat} {v : Word Width.w32.bits},
        (op = c.loLo ∨ op = c.loHi ∨ op = c.hiHi) →
          c.afterHi.nextSlot ≤ k → op.eval (f.set k v) = op.eval f) :
    FreshPhase run.flat low.before low.before
      (seqs [.mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo, .mov c.cHi c.loHi]) fst₂
      fun f => WideMovedLimbs c fst₂.frame f.frame :=
  FreshPhase.of_isPure (by simp [seqs, isPure])
    (fun d hd => by
      simp only [seqs, pureWrites, List.mem_append, List.mem_singleton, LoopCodeWide.bLo,
        LoopCodeWide.bHi, LoopCodeWide.cLo, LoopCodeWide.cHi] at hd
      omega)
    (Alloc.Grows.refl _)
    ⟨by
      simp [seqs, runPure, Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi]
      rw [hGe (.inl rfl) (by simp [LoopCodeWide.bHi]), hGe (.inl rfl) (by simp [LoopCodeWide.bLo])],
      by
      simp [seqs, runPure, Frame.set_slots, LoopCodeWide.cHi]
      rw [hGe (.inr (.inl rfl)) (by simp [LoopCodeWide.cLo]),
        hGe (.inr (.inl rfl)) (by simp [LoopCodeWide.bHi]),
        hGe (.inr (.inl rfl)) (by simp [LoopCodeWide.bLo])],
      by
      simp [seqs, runPure, Frame.set_slots, LoopCodeWide.bLo, LoopCodeWide.bHi, LoopCodeWide.cLo,
        LoopCodeWide.cHi],
      by
      simp [seqs, runPure, Frame.set_slots, LoopCodeWide.bHi, LoopCodeWide.cLo, LoopCodeWide.cHi]
      rw [hGe (.inr (.inr rfl)) (by simp [LoopCodeWide.bLo])]⟩

end wideRep

/-- Evaluates the wide `u64` bounds and moves their four 32-bit limbs into `(bLo, bHi, cLo, cHi)`,
returning a `FreshPhase` from the ticked state. -/
private theorem wide_init_run {s : LoopSimCtx .w32} {c : LoopCodeWide} (ready : LoopSimReady s)
    (hty : s.term.ty = .u64)
    (codeOk : c.Ok s.base.low.scope s.term.lo s.term.hi s.term.body s.base.low) :
    FreshPhase s.base.run.flat s.base.low.before s.base.low.before
      (seqs
        [c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo,
          .mov c.cHi c.loHi])
      { s.base.flatState with cost := s.base.flatState.cost + 1 } fun fst₆ =>
      c.toRep.holdsSlots s.loVal s.hiVal fst₆.frame := by
  have hLo : Atom.eval .w32 s.base.state.cells s.term.lo = some (.scalar .u64 s.loVal) := by
    simpa only [hty] using Atom.evalScalar_eval ready.loEval
  have hHi : Atom.eval .w32 s.base.state.cells s.term.hi = some (.scalar .u64 s.hiVal) := by
    simpa only [hty] using Atom.evalScalar_eval ready.hiEval
  have growsLo := simGrows_atomWide codeOk.lo
  have growsHi := simGrows_atomWide codeOk.hi
  have hWideU64 : Width.w32.bytes < Scalar.bytes .w32 .u64 := by decide
  obtain ⟨fst₁, wLo⟩ :=
    FreshPhase.of_atomWide (call := ⟨s.term.lo, .u64, s.loVal, c.loCode, c.loLo, c.loHi, c.afterLo⟩)
      ready.before.inv.tick ⟨codeOk.lo, hLo, hWideU64⟩
  have invLo :=
    (wLo.fresh.inv ready.before.inv.tick).realloc (ready.before.inv.allocated.grow growsLo)
  obtain ⟨fst₂, wHi⟩ :=
    FreshPhase.of_atomWide (call := ⟨s.term.hi, .u64, s.hiVal, c.hiCode, c.hiLo, c.hiHi, c.afterHi⟩)
      invLo ⟨codeOk.hi, hHi, hWideU64⟩
  have hLoBel := atomWide_below ready.before.inv hLo codeOk.lo
  have hHiBel := atomWide_below invLo hHi codeOk.hi
  let fst₂W : Flat.State Width.w32.bits := fst₂
  obtain ⟨fst₆, hMov⟩ :=
    wide_mov_limbs (run := s.base.run) (low := s.base.low) (c := c) (fst₂ := fst₂W)
      (growsLo.trans growsHi).slots
      (fun hMem hLe =>
        operand_eval_set_ge
          (fun m hm => by
            rcases hMem with rfl | rfl | rfl
            · exact Nat.lt_of_lt_of_le (hLoBel m (by simp [hm])) growsHi.slots
            · exact Nat.lt_of_lt_of_le (hLoBel m (by simp [hm])) growsHi.slots
            · exact hHiBel m (by simp [hm]))
          hLe)
  exact
    ⟨fst₆, Reaches.seqs_cons wLo.reaches (Reaches.seqs_cons wHi.reaches hMov.reaches),
      (wLo.fresh.trans (wHi.fresh.mono growsLo.slots)).trans hMov.fresh, Alloc.Grows.refl _,
      ⟨hMov.post.cLoEq.trans
          ((wHi.fresh.operand fun k hk => hLoBel k (by simp [hk, operandSlots])).trans wLo.post.1),
        hMov.post.cHiEq.trans
          ((wHi.fresh.operand fun k hk => hLoBel k (by simp [hk, operandSlots])).trans wLo.post.2),
        hMov.post.bLoEq.trans wHi.post.1, hMov.post.bHiEq.trans wHi.post.2⟩⟩

/-- A wide `u64` loop on a 32-bit target simulates when its body does. -/
private theorem loop_sim_wide {s : LoopSimCtx .w32} (ready : LoopSimReady s)
    (hty : s.term.ty = .u64) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨c, codeOk⟩ := lowered_loop_wide ready.before.inv.scopeWidth hty ready.before.lowered
  have hHi : Atom.eval .w32 s.base.state.cells s.term.hi = some (.scalar .u64 s.hiVal) := by
    rw [← hty]
    exact Atom.evalScalar_eval ready.hiEval
  have upperLt : s.hiVal < 2 ^ 64 := by
    simpa [Scalar.size] using
      Inv.atom_lt (c :=
        ⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state, s.base.flatState⟩) (q :=
        ⟨s.term.hi, .u64, s.hiVal⟩) ready.before.inv hHi
  cases s with
  | mk base term out loVal hiVal =>
    cases term with
    | mk ty lo hi limit body =>
      dsimp only at hty
      subst hty
      let pl : LoopPlan .w32 :=
        ⟨⟨base, ⟨.u64, lo, hi, limit, body⟩, out, loVal, hiVal⟩, c.toRep, c.inner, c.afterBody,
          [c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo,
            .mov c.cHi c.loHi]⟩
      exact
        loop_sim_run (pl := pl) ready
          (LoopPlan.paramOk (pl := pl) ready (wide_repOk codeOk ready.before.fits upperLt)
            codeOk.body codeOk.after)
          (by simpa [pl, seqs] using codeOk.code) (wide_init_run ready rfl codeOk)

/-! ## Top-level loop simulation -/

/-- A loop simulates when its body does, running the Flat `loop` against `Exp.iterate` after
evaluating the bounds. -/
public theorem loop_sim (width : Width) {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (sim : ExpSim width body) : ExpSim width (.loop ty lo hi limit body) := by
  intro run low chk st fst out before eval
  obtain ⟨tyUnit, counterTy, typedBody⟩ := typed_loop ⟨ty, lo, hi, limit, body⟩ before.typed
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  cases loEval : lo.evalScalar width st.cells ty with
  | none => simp [loEval] at eval
  | some l =>
    cases hiEval : hi.evalScalar width st.cells ty with
    | none => simp [loEval, hiEval] at eval
    | some h =>
      simp only [loEval, hiEval] at eval
      split at eval
      · next
          within =>
          let ctx : LoopSimCtx width :=
            ⟨⟨run, low, chk, st, fst⟩, ⟨ty, lo, hi, limit, body⟩, out, l, h⟩
          have ready : LoopSimReady ctx :=
            ⟨sim, before, tyUnit, typedBody, loEval, hiEval, within, eval⟩
          by_cases hwide : width.bytes < ty.bytes width
          · have hw32 : width = .w32 ∧ ty = .u64 := by
              rcases width.valid with hw | hw
              · have w32 : width = .w32 := by
                  cases width
                  simp at hw
                  subst hw
                  rfl
                rcases counterTy with rfl | rfl
                · simp [Scalar.bytes, w32] at hwide
                · exact ⟨w32, rfl⟩
              · exfalso
                rcases counterTy with rfl | rfl <;> simp [Scalar.bytes, Width.bytes, hw] at hwide
            obtain ⟨rfl, rfl⟩ := hw32
            exact loop_sim_wide ready rfl
          · exact loop_sim_narrow ready counterTy hwide
      · simp at eval

end Millipede.Lower.Sim
