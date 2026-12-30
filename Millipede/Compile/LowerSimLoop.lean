module

public import Millipede.Compile.LowerSimControlProofs
public import Millipede.Compile.LowerSimLoopCheck
public import Millipede.Compile.LowerSimValueProofs

/-!
# The simulation of a loop

`loop_sim` proves that a loop simulates when its body does. `lower` computes the bounds into the
slots `counter` and `bound` and runs a Flat `loop` whose body tests the counter against the bound,
stores the counter into the data block when the body borrows it, runs the body inside a `block`
and increments the counter. Core runs the loop by `Exp.iterate`, and the proof follows both runs
one iteration at a time from a `LoopRun.Head`, which `Inv.push` and `Inv.pop` carry across the
body, until `LoopRun.Head.exit` ends the loop as Core's does.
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

/-! ## The lowered loop -/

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

/-- What `lower` did with a loop: the pieces of its code, each lowered from the allocation state
the one before left. This is proof-only evidence. -/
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

/-! ## Monadic unpacking and allocator growth -/

/-- A successful monadic bind in `M` yields an intermediate value, allocator state, and proofs for
both steps. -/
private theorem loopBind_ok {α β : Type} {step : M α} {cont : α → M β} {before after : Alloc}
    {result : β} (h : (step >>= cont) before = .ok (result, after)) :
    ∃ value mid, step before = .ok (value, mid) ∧ cont value mid = .ok (result, after) :=
  M.bind_ok.1 h

/-- A successful `freshSlot` bind passes `before.nextSlot` and the incremented allocator to the
continuation. -/
private theorem loopFresh_bind_ok {α : Type} {cont : Nat → M α} {before after : Alloc} {result : α}
    (h : (freshSlot >>= cont) before = .ok (result, after)) :
    cont before.nextSlot { before with nextSlot := before.nextSlot + 1 } = .ok (result, after) := by
  obtain ⟨slot, mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hstep.1
  exact hstep.2

/-- A successful `Except.bind` yields an intermediate value and proofs for both steps. -/
private theorem loopExBind_ok {ε α β : Type} {step : Except ε α} {cont : α → Except ε β}
    {result : β} (h : (step >>= cont) = .ok result) :
    ∃ value, step = .ok value ∧ cont value = .ok result :=
  except_bind_ok.1 h

/-- Lowering `allocData` grows the allocator monotonically. -/
private theorem loopGrows_allocData {w : Width} {ty : Ty} {before after : Alloc} {off : Nat}
    (h : allocData w ty before = .ok (off, after)) : Alloc.Grows before after :=
  grows_allocData w ty before off after h

/-- Lowering `atomOperand` grows the allocator monotonically. -/
private theorem loopGrows_atomOperand {sc : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand} (h : atomOperand sc atom before = .ok (res, after)) :
    Alloc.Grows before after :=
  grows_atomOperand sc atom before res after h

/-- Lowering `atomWide` grows the allocator monotonically. -/
private theorem loopGrows_atomWide {sc : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand × Flat.Operand}
    (h : atomWide sc atom before = .ok (res, after)) : Alloc.Grows before after :=
  grows_atomWide sc atom before res after h

/-- Lowering `lowerExp` grows the allocator monotonically. -/
private theorem loopGrows_lowerExp {sc : Scope} {e : Exp} {dest : Dest} {before after : Alloc}
    {code : Flat.Stmt} (h : lowerExp sc e dest before = .ok (code, after)) :
    Alloc.Grows before after :=
  lowerExp_grows e sc dest before code after h

/-- Named bundle unpacking `FreshHome.span`. This is proof-only evidence. -/
private structure FreshSpanOut {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (s : Span) : Prop where
  /-- the new span is disjoint from every existing cell's span -/
  apart : ∀ c ∈ cellsOf run scope, ∀ t, c.span width = some t → s.disjoint t = true
  /-- the new span is disjoint from any hidden result buffer -/
  hiddenApart : ∀ bytes, scope.result = .hidden bytes → s.disjoint ⟨run.hidden, bytes, true⟩ = true
  /-- the new span ends within the address space -/
  ends : s.addr + s.len ≤ 2 ^ width.bits
  /-- the new span is readable in memory -/
  readable : fst.mem.readable s.addr s.len = true
  /-- the new span is writable in memory -/
  writable : fst.mem.writable s.addr s.len = true
  /-- every byte in the new span lies in `run.free` -/
  free : ∀ a, s.contains a = true → run.free a = true

/-- Query parameters for unpacking `FreshHome.span`. This is data. -/
private structure FreshSpanQuery (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator state before the fresh variable -/
  before : Alloc
  /-- allocator state after the fresh variable -/
  after : Alloc
  /-- fresh variable -/
  var : Var
  /-- Core state -/
  st : State
  /-- Flat state -/
  fst : Flat.State width.bits
  /-- memory span of the fresh variable -/
  span : Span

/-- Unpack `FreshHome.span` into `FreshSpanOut`. -/
private theorem freshHome_span_out {width : Width} {q : FreshSpanQuery width}
    (home : FreshHome q.run q.before q.after q.var) (inv : Inv q.run q.scope q.before q.st q.fst)
    (hs : (varCell width q.run.dataAddr q.var).span width = some q.span) :
    FreshSpanOut q.run q.scope q.fst q.span := by
  have h := home.span inv hs
  revert h
  simp only [and_imp]
  intro apart hiddenApart ends readable writable free
  exact ⟨apart, hiddenApart, ends, readable, writable, free⟩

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

/-- Proof obligations connecting `BorrowedCounterData` to a single-word `LoopCode`. This is
proof-only evidence. -/
private structure BorrowedCounterOk (width : Width) (ty : Scalar) (c : LoopCode)
    (b : BorrowedCounterData) : Prop where
  /-- `allocData` allocates the counter in the data block -/
  alloc : allocData width (.scalar ty) c.afterSlots = .ok (b.off, b.afterAlloc)
  /-- address slot is `b.afterAlloc.nextSlot` -/
  slotEq : b.addrSlot = b.afterAlloc.nextSlot
  /-- body allocator bumps past the address slot -/
  inBodyEq : c.inBody = { b.afterAlloc with nextSlot := b.addrSlot + 1 }
  /-- store access width matches `ty.bytes width` -/
  widthEq : b.memWidth.bytes = ty.bytes width
  /-- counter home is `.frame b.off` -/
  homeEq : c.home = .frame b.off
  /-- store code computes the frame address and writes the counter slot -/
  storeEq :
    c.store =
      seqs [.frameAddr b.addrSlot b.off, .store b.memWidth (.slot b.addrSlot) 0 (.slot c.counter)]

/-- Unpack a borrowed `CounterHome` into `BorrowedCounterData` and `BorrowedCounterOk`. -/
private theorem CounterHome.unpackBorrowed {width : Width} {ty : Scalar} {c : LoopCode}
    (h : CounterHome width ty true c) :
    ∃ b : BorrowedCounterData, BorrowedCounterOk width ty c b := by
  simp only [CounterHome, ↓reduceIte] at h
  obtain ⟨off, a, hInner⟩ := h
  obtain ⟨t, w, hOk⟩ := hInner
  refine ⟨⟨off, a, t, w⟩, ?_⟩
  revert hOk
  simp only [and_imp]
  intro alloc tEq inBody wEq homeEq storeEq
  exact ⟨alloc, tEq, inBody, wEq, homeEq, storeEq⟩

/-- A Core loop term's components for unpacking its lowering. This is data. -/
private structure LoopTerm where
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

/-- How `lower` lowers a loop whose counter fits in one word. -/
private theorem lowered_loop {term : LoopTerm} {low : Lowered}
    (hnw : ¬low.scope.width.bytes < term.ty.bytes low.scope.width)
    (h :
      lowerExp low.scope (.loop term.ty term.lo term.hi term.limit term.body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCode, c.Ok low.scope term.ty term.lo term.hi term.body low := by
  rw [lowerExp_loop] at h
  simp only [hnw, ↓reduceIte] at h
  obtain ⟨loRes, afterLo, hLoStep⟩ := loopBind_ok h
  obtain ⟨hiRes, afterHi, hHiStep⟩ := loopBind_ok hLoStep.2
  have rest := loopFresh_bind_ok (loopFresh_bind_ok (loopFresh_bind_ok hHiStep.2))
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  cases hb : borrowsAt 0 term.body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨pair, mPair, hPair⟩ := loopBind_ok inner
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := loopBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2, afterLo, hiRes.1, hiRes.2, afterHi, _, _, _, innerCode, afterBody⟩, hnw,
        hLoStep.1, hHiStep.1, by simp [CounterHome, LoopCode.afterSlots, hb], hInner.1, after,
        codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, aOff, hOffStep⟩ := loopBind_ok inner
    have hAfterT := loopFresh_bind_ok hOffStep.2
    obtain ⟨w, aW, hWStep⟩ := loopBind_ok hAfterT
    obtain ⟨wBytes, rfl⟩ := accessOf_ok hWStep.1
    obtain ⟨pair, mPair, hPair⟩ := loopBind_ok hWStep.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := loopBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2, afterLo, hiRes.1, hiRes.2, afterHi, _, _, _, innerCode, afterBody⟩, hnw,
        hLoStep.1, hHiStep.1, by
        simp only [CounterHome, hb, ↓reduceIte]
        exact ⟨off, aOff, aOff.nextSlot, w, hOffStep.1, rfl, rfl, wBytes, rfl, rfl⟩, hInner.1,
        after, codeEq.symm⟩

/-! ## The loop's checks -/

/-- How the type checker sees a loop: its type is `Unit`, its counter is a `usize` or a word, and
its body has a type in the context with the counter bound and `inLoop` set. -/
-- readability-allow: binders (public LowerSimLoop API called by LowerCtExpr, TypeSoundExp)
public theorem typed_loop {ctx : Check.Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    {t : Option Ty} (h : Check.typeOf ctx (.loop ty lo hi limit body) = .ok t) :
    t = some .unit ∧
      (ty = .usize ∨ ty = .u64) ∧
      ∃ tyBody,
        Check.typeOf ((ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody := by
  simp only [Check.typeOf] at h
  obtain ⟨_, hLo⟩ := loopExBind_ok h
  obtain ⟨_, hHi⟩ := loopExBind_ok hLo.2
  have rest := hHi.2
  split at rest
  · next counter =>
      obtain ⟨tyBody, hBody⟩ := loopExBind_ok rest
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

/-! ## The body's scope -/

/-- State context for changing a scope's `inLoop` flag without altering `Inv`. This is data. -/
private structure LoopInvCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc
  /-- Core state -/
  st : State
  /-- Flat state -/
  fst : Flat.State width.bits

/-- `Inv` does not read whether the code is inside a loop. -/
private theorem inv_withLoop {width : Width} {c : LoopInvCtx width}
    (inv : Inv c.run c.scope c.alloc c.st c.fst) (b : Bool) :
    Inv c.run { c.scope with inLoop := b } c.alloc c.st c.fst :=
  { inv with
    allocated :=
      ⟨inv.allocated.slots, inv.allocated.hidden, inv.allocated.data, inv.allocated.top⟩ }

/-- New storage from a later allocation state is new from an earlier one. -/
public theorem FreshHome.mono {width : Width} {run : Run width} {a b c : Alloc} {nv : Var}
    (h : FreshHome run b c nv) (grows : Alloc.Grows a b) : FreshHome run a c nv :=
  ⟨grows.trans h.grows, h.fits, fun n hn =>
    ⟨Nat.le_trans grows.slots (h.slots n hn).1, (h.slots n hn).2⟩, fun off hh =>
    ⟨Nat.le_trans grows.top (h.bytes off hh).1, (h.bytes off hh).2⟩⟩

/-- Enclosing scope and allocator transition for popping a bound variable from `Keeps`. This is
data. -/
public structure PopScope (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- outer lowering scope -/
  scope : Scope
  /-- outer allocator state before the bound variable's home -/
  before : Alloc
  /-- inner allocator state after the bound variable's home -/
  after : Alloc
  /-- variable being popped -/
  var : Var
  /-- optional checked type of the inner term -/
  ty : Option Ty
  /-- destination of the inner term -/
  dest : Dest

/-- What a term in the scope of one more variable leaves alone it leaves alone in the outer scope,
from an earlier allocation state below the variable's new storage. -/
public theorem keeps_pop {width : Width} {p : PopScope width} {fst₀ fst : Flat.State width.bits}
    (h : Keeps p.run (p.scope.push p.var) p.after p.ty p.dest fst₀ fst)
    (home : FreshHome p.run p.before p.after p.var) :
    Keeps p.run p.scope p.before p.ty p.dest fst₀ fst
    where
  slots n below cells notDest :=
    h.slots n (Nat.lt_of_lt_of_le below home.grows.slots)
      (fun c hc hn => by
        rw [cellsOf_push] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · have := (home.slots n hn).1
          omega
        · exact cells c hc hn)
      notDest
  bytes addr lo hi cells _ :=
    h.bytes addr lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left home.grows.top _))
      (fun c hc t ht => by
        rw [cellsOf_push] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · obtain ⟨off, hh, rfl⟩ := varCell_span ht
          have := (home.bytes _ hh).1
          simp [Span.contains]
          omega
        · exact cells c hc t ht)
      ‹_›

/-! ## A loop's value -/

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

/-! ## One run of a loop -/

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

/-- How the whole loop finishes when the Flat `loop`'s body ends with `o`. -/
private def LoopRun.done {width : Width} (r : LoopRun width) (o : Flat.Outcome width.bits) : Prop :=
  Finish r.run r.low.scope r.low.before (some .unit) r.low.dest r.fst r.out (blockExit (loopExit o))

/-- A loop iteration ending without continuing back to the loop head. This is proof-only
evidence. -/
private structure LoopStop {bits : Nat} (ctx : Flat.Ctx bits) (iter : Flat.Stmt)
    (done : Flat.Outcome bits → Prop) (fst : Flat.State bits) (o : Flat.Outcome bits) : Prop where
  /-- the iteration body ends with `o` -/
  ends : Ends ctx iter fst o
  /-- `o` is not a `.branch 0` continue outcome -/
  notContinue : ∀ s, o ≠ .branch 0 s
  /-- the whole loop finishes with `o` -/
  doneOk : done o

variable {width : Width} {r : LoopRun width} {i : Nat} {st : State}
  {fst fstS fstB : Flat.State width.bits}

/-- The body is lowered from an allocation state at or after the loop's three slots. -/
private theorem CounterHome.grows {width : Width} {ty : Scalar} {borrowed : Bool} {c : LoopCode}
    (h : CounterHome width ty borrowed c) : Alloc.Grows c.afterSlots c.inBody := by
  cases borrowed with
  | true =>
    obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed h
    rw [bOk.inBodyEq, bOk.slotEq]
    exact (loopGrows_allocData bOk.alloc).trans (Alloc.Grows.bump _ 1)
  | false =>
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at h
    rw [h.2.2]
    exact Alloc.Grows.refl _

/-- The three slots after the bounds' code are new, and the counter's home is allocated after
them. -/
public theorem LoopRun.Ok.grows (ok : r.Ok) :
    Alloc.Grows r.low.before r.code.afterHi ∧
      Alloc.Grows r.code.afterHi r.code.inBody ∧ Alloc.Grows r.code.inBody r.code.afterBody :=
  ⟨(loopGrows_atomOperand ok.code.lo).trans (loopGrows_atomOperand ok.code.hi),
    (Alloc.Grows.bump r.code.afterHi 3 : Alloc.Grows r.code.afterHi r.code.afterSlots).trans
      ok.code.home.grows,
    loopGrows_lowerExp ok.code.body⟩

/-- The test of an iteration's head puts whether the counter is below the bound in the test's
slot, changing only that fresh slot. -/
private theorem LoopRun.Head.test (ok : r.Ok) (head : r.Head i st fst) :
    Reaches r.run.flat (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)) fst
      { fst with frame := (fst.frame.set r.code.test (if i < r.upper then 1 else 0)) } := by
  simpa only [Flat.BinOp.eval, Flat.Operand.eval, head.counter, head.bound, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt head.small, Nat.mod_eq_of_lt ok.upper] using
    Reaches.bin (ctx := r.run.flat) fst r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)

/-- An iteration whose counter has reached the bound leaves the loop by `br 1`, and the loop
finishes with `()` as Core's does. -/
private theorem LoopRun.Head.exit (ok : r.Ok) (head : r.Head i st fst) (reached : r.upper ≤ i) :
    ∃ o, LoopStop r.run.flat r.code.iteration r.done fst o := by
  have out := head.iterate
  rw [show r.upper - i = 0 by omega] at out
  simp only [Exp.iterate, Option.some.injEq] at out
  have test := head.test ok
  simp only [show ¬i < r.upper by omega, ite_false] at test
  have fresh : r.low.before.nextSlot ≤ r.code.test :=
    show _ ≤ r.code.afterHi.nextSlot + 2
      by
      have := ok.grows.1.slots
      omega
  refine
    ⟨.branch 1 _,
      Ends.seqs_cons test
        (Ends.seqs_stop (Ends.ite_false (by simp [Flat.Operand.eval]) (Ends.br _ 1)) (by simp)),
      by simp, ?_⟩
  simpa [LoopRun.done, blockExit, loopExit, ← out] using
    finish_unit (c :=
      ⟨r.run, r.low.scope, r.low.before, st, r.fst,
        { fst with frame := fst.frame.set r.code.test 0 }, r.low.dest⟩)
      ((OnlyFresh.set fresh _).inv head.inv) (head.keeps.then (OnlyFresh.set fresh _).keeps) ok.dest

/-! ## Entering an iteration -/

/-- A run's first visit is the term's own. -/
public theorem visits_self (ctx : Core.Ctx) (e : Exp) (st : State) :
    (⟨e, st⟩ : Borrow.NoAlias.Visit) ∈ Borrow.NoAlias.visits ctx e st := by
  cases e <;> simp [Borrow.NoAlias.visits]

/-- What holds once an iteration has bound its counter, in the state `fstS` before the body's
code, in the body's scope. -/
public abbrev LoopRun.Entered (r : LoopRun width) (i : Nat) (st : State)
    (fstS : Flat.State width.bits) : Prop :=
  r.At r.bodyScope r.code.inBody i (st.push (.scalar r.ty i)) fstS

/-- The counter's home is a `FreshHome` between the allocation state after the bounds and the
one the body is lowered from. -/
private theorem LoopRun.Ok.freshHome (ok : r.Ok) :
    FreshHome r.run r.code.afterHi r.code.inBody (r.code.counterVar r.ty) := by
  obtain ⟨-, grows, body⟩ := ok.grows
  have fits := ok.fits
  rw [ok.code.after] at fits
  have home := ok.code.home
  cases hb : borrowsAt 0 r.body with
  | true =>
    rw [hb] at home
    obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed home
    obtain ⟨le, top, -⟩ := allocData_ok bOk.alloc
    refine ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => ?_⟩
    · simp [varCell, LoopCode.counterVar, bOk.homeEq, Cell.slots] at hn
    · simp only [LoopCode.counterVar, bOk.homeEq, Home.frame.injEq, LoopCode.afterSlots] at h le top
      subst h
      rw [bOk.inBodyEq]
      refine ⟨le, ?_⟩
      rw [top, ok.scopeWidth]
      exact Nat.le_refl _
  | false =>
    rw [hb] at home
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at home
    obtain ⟨homeEq, -, inBody⟩ := home
    refine ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => ?_⟩
    · have hnw : Ty.isWide width (.scalar r.ty) = false := by
        have := ok.code.notWide
        rw [ok.scopeWidth] at this
        simp [Ty.isWide]
        omega
      simp only [varCell, LoopCode.counterVar, homeEq, hnw, Bool.false_eq_true, ↓reduceIte,
        Cell.slots, List.mem_singleton] at hn
      subst hn
      rw [inBody]
      exact ⟨Nat.le_refl _, by simp [LoopCode.afterSlots]⟩
    · simp only [LoopCode.counterVar, homeEq] at h
      cases h

/-- The checker's context with one more variable describes the scope with it. -/
-- readability-allow: binders (public LowerSimLoop API called by LowerCtExpr)
public theorem Agrees.push {scope : Scope} {ctx : Check.Ctx} (h : Agrees scope ctx) (ty : Ty)
    (home : Home) {writable : Bool} {binder : Check.Binder}
    (local_ : (binder == .local) = writable) :
    Agrees (scope.push ⟨ty, home, writable⟩) (ctx.push ty binder)
    where
  width := h.width
  vars := by simp [Scope.push, Check.Ctx.push, h.vars]
  inLoop := h.inLoop
  result := h.result
  resultClass := h.resultClass
  writable := by simp [Scope.push, Check.Ctx.push, h.writable, local_]

/-- Context for writing bytes above the allocator's `dataTop`. This is data. -/
private structure WriteAboveCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowering scope -/
  scope : Scope
  /-- allocator state whose `dataTop` bounds the write -/
  alloc : Alloc
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- target memory address -/
  addr : Nat
  /-- bytes written -/
  data : List UInt8

/-- Writing bytes from the top of the data block on keeps what every term keeps. -/
private theorem keeps_writeAbove {c : WriteAboveCtx width}
    (above : c.run.dataAddr + c.alloc.dataTop ≤ c.addr) :
    Keeps c.run c.scope c.alloc none .none c.fst
      { c.fst with mem := c.fst.mem.writeBytes c.addr c.data }
    where
  slots _ _ _ _ := rfl
  bytes a _ hi _ _ := by
    simp only [Memory.writeBytes]
    split <;>
      first
      | omega
      | rfl

/-- Outcome of storing a borrowed single-word counter into the data block. This is proof-only
evidence. -/
private structure EnterFrameStoreOut {width : Width} (r : LoopRun width) (b : BorrowedCounterData)
    (i : Nat) (st : State) (fst fstS : Flat.State width.bits) : Prop where
  /-- counter store statement reaches `fstS` -/
  reach : Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS
  /-- state invariant holds in `fstS` after the write -/
  inv : Inv r.run r.low.scope r.code.afterHi st fstS
  /-- counter variable cell holds `.scalar r.ty i` -/
  holds :
    Holds width (homeIn r.run r.low.scope) fstS
      (varCell width r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i)
  /-- `fstS` keeps what every outer term keeps from `r.fst` -/
  keeps : Keeps r.run r.low.scope r.low.before none .none r.fst fstS
  /-- counter slot holds `i` -/
  counter : fstS.frame.slots r.code.counter = BitVec.ofNat width.bits i
  /-- bound slot holds `r.upper` -/
  bound : fstS.frame.slots r.code.bound = BitVec.ofNat width.bits r.upper

/-- State invariant after writing a borrowed single-word loop counter into the data block. -/
private theorem LoopRun.Head.enterFrame_store_inv {b : BorrowedCounterData}
    (invT :
      Inv r.run r.low.scope r.code.afterHi st { fst with frame := fst.frame.set r.code.test 1 })
    (span :
      FreshSpanOut r.run r.low.scope { fst with frame := fst.frame.set r.code.test 1 }
        ⟨r.run.dataAddr + b.off, (Ty.scalar r.ty).size width, false⟩)
    (tEq : b.afterAlloc.nextSlot = r.code.afterHi.nextSlot + 3) :
    Inv r.run r.low.scope r.code.afterHi st
      { fst with
        frame :=
          (fst.frame.set r.code.test 1).set b.afterAlloc.nextSlot
            (BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + b.off))
        mem :=
          fst.mem.writeBytes (r.run.dataAddr + b.off) (Memory.natBytes i (r.ty.bytes width)) } := by
  let bytes := Memory.natBytes i (r.ty.bytes width)
  let addr := BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + b.off)
  exact
    ((OnlyFresh.set (fst := { fst with frame := fst.frame.set r.code.test 1 }) (alloc :=
              r.code.afterHi) (show r.code.afterHi.nextSlot ≤ b.afterAlloc.nextSlot by omega)
              addr).inv
          invT).writeApart
      (data := bytes) (addr := r.run.dataAddr + b.off)
      (fun c hc s hs => by
        rw [Span.disjoint_comm]
        simp only [bytes, Memory.natBytes_length]
        exact span.apart c hc s hs)
      (fun x lo hi =>
        .inl
          (span.free x
            (by
              simp only [bytes, Memory.natBytes_length] at hi
              simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨lo, hi⟩)))

/-- Proof obligations for executing the single-word borrowed counter store. This is proof-only
evidence. -/
private structure EnterFrameReachIn {width : Width} (r : LoopRun width) (b : BorrowedCounterData)
    (i : Nat) (st : State) (fst : Flat.State width.bits) : Prop where
  /-- loop run invariants hold -/
  ok : r.Ok
  /-- loop head invariant holds -/
  head : r.Head i st fst
  /-- borrowed counter layout matches `r.code` -/
  bOk : BorrowedCounterOk r.low.scope.width r.ty r.code b
  /-- fresh span facts for the counter cell -/
  span :
    FreshSpanOut r.run r.low.scope { fst with frame := fst.frame.set r.code.test 1 }
      ⟨r.run.dataAddr + b.off, (Ty.scalar r.ty).size width, false⟩
  /-- allocated address slot equals `afterHi.nextSlot + 3` -/
  tEq : b.afterAlloc.nextSlot = r.code.afterHi.nextSlot + 3

/-- Reaching the post-store state for a single-word borrowed loop counter. -/
private theorem LoopRun.Head.enterFrame_store_reach {b : BorrowedCounterData}
    (inp : EnterFrameReachIn r b i st fst) :
    Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 }
      { fst with
        frame :=
          (fst.frame.set r.code.test 1).set b.afterAlloc.nextSlot
            (BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + b.off))
        mem :=
          fst.mem.writeBytes (r.run.dataAddr + b.off) (Memory.natBytes i (r.ty.bytes width)) } := by
  have ends : r.run.dataAddr + b.off + r.ty.bytes width ≤ 2 ^ width.bits := inp.span.ends
  have pos : 0 < r.ty.bytes width := by
    rcases width.valid with hbits | hbits <;> cases h : r.ty <;>
      simp [Scalar.bytes, Width.bytes, hbits]
  have wBytes := inp.bOk.widthEq
  rw [inp.ok.scopeWidth] at wBytes
  let addr := BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + b.off)
  let fstF : Flat.State width.bits :=
    { fst with frame := (fst.frame.set r.code.test 1).set b.afterAlloc.nextSlot addr }
  have counterF : fstF.frame.slots r.code.counter = BitVec.ofNat width.bits i := by
    simp [fstF, inp.tEq, inp.head.counter]
  have reachStore :=
    Reaches.store (ctx := r.run.flat) (st := fstF) (width := b.memWidth) (base :=
      .slot b.afterAlloc.nextSlot) (offset := 0) (addr := r.run.dataAddr + b.off) (src :=
      .slot r.code.counter)
      (effectiveAddr_ofNat (base := r.run.dataAddr + b.off) (by omega)
        (by
          simp [fstF, addr, Flat.Operand.eval, inp.head.inv.dataAddr,
            Nat.mod_eq_of_lt (show r.run.dataAddr + b.off < 2 ^ width.bits by omega)]))
      (by
        rw [wBytes]
        exact inp.span.writable)
  simp only [Memory.writeNat, Flat.Operand.eval, counterF, BitVec.toNat_ofNat, wBytes,
    Nat.mod_eq_of_lt inp.head.small] at reachStore
  rw [inp.bOk.storeEq, inp.bOk.slotEq]
  exact
    (Reaches.frameAddr _ b.afterAlloc.nextSlot b.off).seqs_cons
      (Reaches.seqs_cons reachStore (Reaches.skip _))

/-- Execute the borrowed-counter store code for a single-word loop and prove its post-store state
facts. -/
private theorem LoopRun.Head.enterFrame_store {b : BorrowedCounterData} (ok : r.Ok)
    (head : r.Head i st fst) (bOk : BorrowedCounterOk r.low.scope.width r.ty r.code b) :
    ∃ fstS, EnterFrameStoreOut r b i st fst fstS := by
  have growsHi := ok.grows.1
  have hSlots := growsHi.slots
  have hTop := growsHi.top
  have fresh : r.low.before.nextSlot ≤ r.code.test := show _ ≤ r.code.afterHi.nextSlot + 2 by omega
  have invT :=
    ((OnlyFresh.set fresh (1 : Word width.bits)).inv head.inv).realloc
      (head.inv.allocated.grow growsHi)
  obtain ⟨offLe, -, tSlot⟩ := allocData_ok bOk.alloc
  simp only [LoopCode.afterSlots] at offLe
  have vc :
    varCell width r.run.dataAddr (r.code.counterVar r.ty) =
      ⟨.scalar r.ty, .mem (r.run.dataAddr + b.off), false⟩ := by
    simp [varCell, LoopCode.counterVar, bOk.homeEq]
  have span :=
    freshHome_span_out (q :=
      ⟨r.run, r.low.scope, r.code.afterHi, r.code.inBody, r.code.counterVar r.ty, st,
        { fst with frame := fst.frame.set r.code.test 1 },
        ⟨r.run.dataAddr + b.off, (Ty.scalar r.ty).size width, false⟩⟩)
      ok.freshHome invT (by simp [vc, Cell.span])
  have tEq : b.afterAlloc.nextSlot = r.code.afterHi.nextSlot + 3 := by
    rw [tSlot]
    rfl
  let bytes := Memory.natBytes i (r.ty.bytes width)
  let addr := BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + b.off)
  let fstF : Flat.State width.bits :=
    { fst with frame := (fst.frame.set r.code.test 1).set b.afterAlloc.nextSlot addr }
  have counterF : fstF.frame.slots r.code.counter = BitVec.ofNat width.bits i := by
    simp [fstF, tEq, head.counter]
  refine
    ⟨{ fstF with mem := fst.mem.writeBytes (r.run.dataAddr + b.off) bytes },
      LoopRun.Head.enterFrame_store_reach ⟨ok, head, bOk, span, tEq⟩,
      LoopRun.Head.enterFrame_store_inv invT span tEq, ?_, ?_, counterF, ?_⟩
  · rw [vc]
    exact
      ⟨bytes, by simp [bytes, Ty.encodeIn, Ty.encode, ok.counterSize, head.small],
        readBytes_writeBytes_self fst.mem _ bytes⟩
  · exact
      ((head.keeps.then (OnlyFresh.set fresh (1 : Word width.bits)).keeps).then
            (OnlyFresh.set (show r.low.before.nextSlot ≤ b.afterAlloc.nextSlot by omega)
                addr).keeps).then
        (keeps_writeAbove (c :=
          ⟨r.run, r.low.scope, r.low.before, fstF, r.run.dataAddr + b.off, bytes⟩)
          (show r.run.dataAddr + r.low.before.dataTop ≤ r.run.dataAddr + b.off by omega))
  · simp only [fstF, Frame.set_slots, tEq, LoopCode.bound, LoopCode.test,
      show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 3 by omega,
      show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 2 by omega, ↓reduceIte]
    exact head.bound

/-- Entering a loop iteration when the counter is borrowed and stored into the data block. -/
private theorem LoopRun.Head.enterFrame {b : BorrowedCounterData} (ok : r.Ok)
    (head : r.Head i st fst) (bOk : BorrowedCounterOk r.low.scope.width r.ty r.code b)
    (down : Borrow.NoAlias.pointsDown (st.push (.scalar r.ty i)) = true) :
    ∃ fstS,
      Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS ∧
        r.Entered i st fstS := by
  obtain ⟨fstS, out⟩ := head.enterFrame_store ok bOk
  exact
    ⟨fstS, out.reach,
      inv_withLoop (c :=
        ⟨r.run, r.low.scope.push (r.code.counterVar r.ty), r.code.inBody, st.push (.scalar r.ty i),
          fstS⟩)
        (out.inv.push ok.freshHome out.holds down) true,
      out.keeps, out.counter, out.bound⟩

/-- After the test of a head whose counter is below the bound, the code that stores the counter
binds the counter's cell. -/
public theorem LoopRun.Head.enter (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    ∃ fstS,
      Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS ∧
        r.Entered i st fstS := by
  obtain ⟨n, hn⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
  have down :=
    ((Bool.and_eq_true _ _).mp
        (head.sound ⟨r.body, st.push (.scalar r.ty i)⟩
            (by
              simp only [hn, Borrow.NoAlias.visitIterate, List.mem_append]
              exact .inl (visits_self _ _ _))).1).1
  have home := ok.code.home
  cases hb : borrowsAt 0 r.body with
  | true =>
    rw [hb] at home
    obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed home
    exact head.enterFrame ok bOk down
  | false =>
    rw [hb] at home
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at home
    obtain ⟨homeEq, storeEq, -⟩ := home
    have growsHi := ok.grows.1
    have fresh : r.low.before.nextSlot ≤ r.code.test :=
      show _ ≤ r.code.afterHi.nextSlot + 2 by
        have := growsHi.slots
        omega
    have invT :=
      ((OnlyFresh.set fresh (1 : Word width.bits)).inv head.inv).realloc
        (head.inv.allocated.grow growsHi)
    have keepsT := head.keeps.then (OnlyFresh.set fresh (1 : Word width.bits)).keeps
    have hle : r.ty.bytes width ≤ width.bytes := by
      have := ok.code.notWide
      rw [ok.scopeWidth] at this
      omega
    have hnw : Ty.isWide width (.scalar r.ty) = false := by
      simp [Ty.isWide]
      omega
    have holds :
      Holds width (homeIn r.run r.low.scope) { fst with frame := fst.frame.set r.code.test 1 }
        (varCell width r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      simp only [varCell, LoopCode.counterVar, homeEq, hnw, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [Ty.admits, ok.counterSize, head.small], i, by
          simp [wordOf, hle, Scalar.word_of_ne width ok.notI32], by simp [head.counter]⟩
    refine
      ⟨_, ?_,
        inv_withLoop (c :=
          ⟨r.run, r.low.scope.push (r.code.counterVar r.ty), r.code.inBody,
            st.push (.scalar r.ty i), _⟩)
          (invT.push ok.freshHome holds down) true,
        keepsT, by simp [head.counter], by simp [head.bound]⟩
    rw [storeEq]
    exact Reaches.skip _

/-! ## Leaving an iteration -/

/-- The body keeps the counter's slot, which is not writable, and the bound's, which no cell
occupies, and dropping the counter's cell after it gives `Inv` of the loop's scope. -/
public theorem LoopRun.Entered.leave {st' : State} {tyBody : Option Ty} (ok : r.Ok)
    (head : r.Head i st fst) (ent : r.Entered i st fstS)
    (body :
      Keeps r.run r.bodyScope r.code.inBody tyBody .none fstS fstB ∧
        Inv r.run r.bodyScope r.code.inBody st' fstB) :
    r.At r.low.scope r.low.before i st'.pop fstB := by
  have growsHi := ok.grows.1
  have keeps :
    Keeps r.run (r.low.scope.push (r.code.counterVar r.ty)) r.code.inBody tyBody .none fstS fstB :=
    ⟨body.1.slots, body.1.bytes⟩
  have inv : Inv r.run (r.low.scope.push (r.code.counterVar r.ty)) r.code.inBody st' fstB :=
    inv_withLoop (c := ⟨r.run, r.bodyScope, r.code.inBody, st', fstB⟩) body.2
      (r.low.scope.push (r.code.counterVar r.ty)).inLoop
  have kept :
    ∀ n,
      r.code.afterHi.nextSlot ≤ n →
        n < r.code.inBody.nextSlot → fstB.frame.slots n = fstS.frame.slots n :=
    fun n le lt =>
    keeps.slots n lt
      (fun c hc hn => by
        rw [cellsOf_push] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact
            .inr
              (by
                dsimp only [varCell, LoopCode.counterVar]
                split <;> (try split) <;> rfl)
        · have := (head.inv.allocated.slots n (List.mem_flatMap.2 ⟨c, hc, hn⟩)).1
          have := growsHi.slots
          omega)
      (by simp [destWrites])
  have slotsHi : r.code.afterHi.nextSlot + 3 ≤ r.code.inBody.nextSlot := ok.code.home.grows.slots
  refine
    ⟨inv.pop.realloc head.inv.allocated,
      ent.keeps.then
        (keeps_pop (p :=
            ⟨r.run, r.low.scope, r.low.before, r.code.inBody, r.code.counterVar r.ty, tyBody,
              .none⟩)
            keeps (ok.freshHome.mono growsHi)).weaken,
      by
      rw [kept _ (Nat.le_refl _) (by omega)]
      exact ent.counter, by
      rw [kept _ (Nat.le_succ _) (show r.code.afterHi.nextSlot + 1 < _ by omega)]
      exact ent.bound⟩

/-! ## One iteration -/

/-- The checker's context of the body describes the body's scope. -/
private theorem LoopRun.Ok.bodyAgrees (ok : r.Ok) : Agrees r.bodyScope r.bodyCtx :=
  let h := ok.agrees.push (.scalar r.ty) r.code.home (binder := .counter) (writable := false) rfl
  { h with inLoop := rfl }

/-- An iteration's prefix, from its head to the body's code: the test, the branch that does not
leave, and the store of the counter. -/
-- readability-allow: binders (public LowerSimLoop API called by LowerCtExpr)
public theorem LoopRun.Head.prefix (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper)
    (store : Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS)
    {rest : List Flat.Stmt} {out : Flat.Outcome width.bits}
    (ends : Ends r.run.flat (seqs (.block r.code.inner :: rest)) fstS out) :
    Ends r.run.flat
      (seqs
        (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound) ::
          .ite (.slot r.code.test) .skip (.br 1) :: r.code.store :: .block r.code.inner :: rest))
      fst out := by
  have test := head.test ok
  simp only [below, ite_true] at test
  exact
    Ends.seqs_cons test
      (Ends.seqs_cons
        (Reaches.ite_true
          (by
            simp [Flat.Operand.eval, ← BitVec.toNat_inj]
            rcases width.valid with h | h <;> simp [h])
          (Reaches.skip _))
        (Ends.seqs_cons store ends))

/-- Proof obligations for advancing a single-word loop to the next iteration after its body falls
through or continues. This is proof-only evidence. -/
private structure LoopAdvanceIn {width : Width} (r : LoopRun width) (i n : Nat) (st stB : State)
    (fst fstS fstB : Flat.State width.bits) (tyBody : Option Ty) : Prop where
  /-- counter is below the upper bound -/
  below : i < r.upper
  /-- remaining iterations equal `n + 1` -/
  count : r.upper - i = n + 1
  /-- counter store reached `fstS` -/
  store : Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS
  /-- body entry invariant holds at `fstS` -/
  entered : r.Entered i st fstS
  /-- `.block r.code.inner` reaches `fstB` -/
  blockReach : Reaches r.run.flat (.block r.code.inner) fstS fstB
  /-- body kept outer cells -/
  keeps : Keeps r.run r.bodyScope r.code.inBody tyBody .none fstS fstB
  /-- body preserved `Inv` -/
  inv : Inv r.run r.bodyScope r.code.inBody stB fstB
  /-- remaining Core iterations evaluate to `r.out` -/
  iterate : Exp.iterate r.step n (i + 1) stB.pop = some r.out
  /-- remaining visits are sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep r.step n (i + 1) stB.pop,
      VisitOk width r.run.core visit

/-- When a single-word loop body falls through or continues, incrementing the counter and branching
back establishes `LoopRun.Head (i + 1)`. -/
private theorem LoopRun.Head.advance {n : Nat} {stB : State} {tyBody : Option Ty} (ok : r.Ok)
    (head : r.Head i st fst) (adv : LoopAdvanceIn r i n st stB fst fstS fstB tyBody) :
    ∃ st' fst',
      Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧ r.Head (i + 1) st' fst' := by
  have left := adv.entered.leave ok head ⟨adv.keeps, adv.inv⟩
  let next : Word width.bits := fstB.frame.slots r.code.counter + BitVec.ofNat width.bits 1
  have hn : r.upper - (i + 1) = n := by
    have := adv.count
    omega
  exact
    ⟨stB.pop, { fstB with frame := fstB.frame.set r.code.counter next },
      head.prefix ok adv.below adv.store
        (Ends.seq_normal adv.blockReach
          (Ends.seqs_cons (Reaches.bin fstB r.code.counter .add (.slot r.code.counter) (.imm 1))
            (Ends.br _ 0))),
      ⟨(OnlyFresh.set ok.grows.1.slots next).inv left.inv,
        left.keeps.then (OnlyFresh.set ok.grows.1.slots next).keeps, by
        simp [next, left.counter, BitVec.ofNat_add_ofNat], by simp [left.bound]⟩,
      by
      have := ok.upper
      have := adv.below
      omega, by
      rw [hn]
      exact adv.iterate, fun v m => adv.sound v (by rwa [hn] at m)⟩

/-- Context for dispatching a finished single-word loop body execution. This is data. -/
private structure LoopBodyFinishCtx (width : Width) where
  /-- fixed loop run -/
  run : LoopRun width
  /-- current counter value -/
  idx : Nat
  /-- remaining iterations after this one -/
  rem : Nat
  /-- Core state before the iteration -/
  stBefore : State
  /-- Flat state at iteration head -/
  fstHead : Flat.State width.bits
  /-- Flat state at body entry -/
  fstBody : Flat.State width.bits
  /-- checked type of the body -/
  tyBody : Option Ty
  /-- Core outcome of the body -/
  outBody : Core.Outcome
  /-- fuel used to run the body -/
  fuel : Nat

/-- Proof obligations for dispatching a finished single-word loop body execution. This is
proof-only evidence. -/
private structure LoopBodyFinishIn {width : Width} (c : LoopBodyFinishCtx width) : Prop where
  /-- loop run invariants hold -/
  ok : c.run.Ok
  /-- loop head invariant holds -/
  head : c.run.Head c.idx c.stBefore c.fstHead
  /-- counter is below the upper bound -/
  below : c.idx < c.run.upper
  /-- remaining iterations equal `c.rem + 1` -/
  count : c.run.upper - c.idx = c.rem + 1
  /-- counter store reached `c.fstBody` -/
  store :
    Reaches c.run.run.flat c.run.code.store
      { c.fstHead with frame := c.fstHead.frame.set c.run.code.test 1 } c.fstBody
  /-- body entry invariant holds at `c.fstBody` -/
  entered : c.run.Entered c.idx c.stBefore c.fstBody
  /-- body simulation finished -/
  finish :
    Finish c.run.run c.run.bodyScope c.run.code.inBody c.tyBody .none c.fstBody c.outBody
      (Flat.exec c.run.run.flat c.fuel c.run.code.inner c.fstBody)
  /-- Core iteration continues from `c.outBody.pop` -/
  iterate :
    (match some c.outBody.pop with
      | some { signal := .normal _, state := st' } => Exp.iterate c.run.step c.rem (c.idx + 1) st'
      | some { signal := .cont, state := st' } => Exp.iterate c.run.step c.rem (c.idx + 1) st'
      | some { signal := .brk, state := st' } => some { signal := .normal .unit, state := st' }
      | some { signal := .ret v, state := st' } => some { signal := .ret v, state := st' }
      | none => none) =
      some c.run.out
  /-- remaining visits after this body are sound -/
  sound :
    ∀ visit,
      visit ∈
          (match some c.outBody.pop with
          | some { signal := .normal _, state := st' } =>
            Borrow.NoAlias.visitIterate c.run.visitStep c.run.step c.rem (c.idx + 1) st'
          | some { signal := .cont, state := st' } =>
            Borrow.NoAlias.visitIterate c.run.visitStep c.run.step c.rem (c.idx + 1) st'
          | _ => []) →
        VisitOk width c.run.run.core visit

/-- Return branch of `LoopRun.Head.dispatchBody`. -/
private theorem LoopRun.Head.dispatchBody_ret {width : Width} {c : LoopBodyFinishCtx width}
    {vals : List (Word width.bits)} {fstB : Flat.State width.bits} (inp : LoopBodyFinishIn c)
    (exec : Flat.exec c.run.run.flat c.fuel c.run.code.inner c.fstBody = .ret vals fstB) :
    ∃ o, LoopStop c.run.run.flat c.run.code.iteration c.run.done c.fstHead o := by
  have finish := inp.finish
  have iterate := inp.iterate
  rw [exec] at finish
  cases hOut : c.outBody with
  | mk signal stB =>
    rw [hOut] at finish iterate
    simp only [Outcome.pop] at iterate
    obtain ⟨v, rRet⟩ := finish
    have hSig : signal = .ret v := rRet.1
    rw [hSig] at iterate
    simp at iterate
    refine
      ⟨.ret vals fstB,
        inp.head.prefix inp.ok inp.below inp.store
          (Ends.seqs_stop (Ends.block ⟨by simp, c.fuel, exec⟩) (by simp)),
        by simp, ?_⟩
    simp only [LoopRun.done, blockExit, loopExit, ← iterate]
    exact
      ⟨v, rfl, rRet.2.1,
        (Inv.pop (nv := c.run.code.counterVar c.run.ty)
              (inv_withLoop (c := ⟨c.run.run, c.run.bodyScope, c.run.code.inBody, stB, fstB⟩)
                rRet.2.2 (c.run.low.scope.push (c.run.code.counterVar c.run.ty)).inLoop)).realloc
          inp.head.inv.allocated⟩

/-- Dispatch a finished single-word loop body into either the next iteration or a `LoopStop`. -/
private theorem LoopRun.Head.dispatchBody {width : Width} {c : LoopBodyFinishCtx width}
    (inp : LoopBodyFinishIn c) :
    (∃ st' fst',
        Ends c.run.run.flat c.run.code.iteration c.fstHead (.branch 0 fst') ∧
          c.run.Head (c.idx + 1) st' fst') ∨
      ∃ o, LoopStop c.run.run.flat c.run.code.iteration c.run.done c.fstHead o := by
  have finish := inp.finish
  have iterate := inp.iterate
  have sound := inp.sound
  generalize exec : Flat.exec c.run.run.flat c.fuel c.run.code.inner c.fstBody = flatOut at finish
  cases hOut : c.outBody with
  | mk signal stB =>
    rw [hOut] at finish iterate sound
    simp only [Outcome.pop] at iterate sound
    cases flatOut with
    | normal fstB =>
      obtain ⟨keeps, rest⟩ := finish
      cases signal with
      | normal
        v =>
        have blk : Reaches c.run.run.flat (.block c.run.code.inner) c.fstBody fstB :=
          (Ends.block ⟨by simp, c.fuel, exec⟩).2
        exact
          .inl
            (inp.head.advance inp.ok
              ⟨inp.below, inp.count, inp.store, inp.entered, blk, keeps, rest.2.1, iterate, sound⟩)
      | _ => exact rest.elim
    | branch depth fstB =>
      obtain ⟨keeps, signalEq, inv⟩ := finish
      rcases signalEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp at iterate
        have left := inp.entered.leave inp.ok inp.head ⟨keeps, inv⟩
        refine
          .inr
            ⟨.branch 1 fstB,
              inp.head.prefix inp.ok inp.below inp.store
                (Ends.seqs_stop (Ends.block ⟨by simp, c.fuel, exec⟩) (by simp)),
              by simp, ?_⟩
        simp [LoopRun.done, blockExit, loopExit, ← iterate]
        exact
          finish_unit (c :=
            ⟨c.run.run, c.run.low.scope, c.run.low.before, stB.pop, c.run.fst, fstB,
              c.run.low.dest⟩)
            left.inv left.keeps inp.ok.dest
      · have blk : Reaches c.run.run.flat (.block c.run.code.inner) c.fstBody fstB :=
          (Ends.block ⟨by simp, c.fuel, exec⟩).2
        exact
          .inl
            (inp.head.advance inp.ok
              ⟨inp.below, inp.count, inp.store, inp.entered, blk, keeps, inv, iterate, sound⟩)
    | ret vals fstB => exact .inr (LoopRun.Head.dispatchBody_ret inp exec)
    | stuck
    | outOfFuel => exact finish.elim

/-- An iteration from a head whose counter is below the bound goes on to the next head when the
body falls through or continues, and ends the loop as Core's does on `break` or `return`. -/
private theorem LoopRun.Head.next (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    (∃ st' fst', Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧ r.Head (i + 1) st' fst') ∨
      ∃ o, LoopStop r.run.flat r.code.iteration r.done fst o := by
  obtain ⟨fstS, store, ent⟩ := head.enter ok below
  obtain ⟨n, count⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
  have iterate := head.iterate
  have sound := head.sound
  simp only [count, Exp.iterate, LoopRun.step] at iterate
  simp only [count, Borrow.NoAlias.visitIterate, List.mem_append] at sound
  cases evalBody : r.body.eval r.run.core (st.push (.scalar r.ty i)) with
  | none => simp [evalBody] at iterate
  | some outB =>
    obtain ⟨tyBody, typed⟩ := ok.typed
    obtain ⟨fuel, finish⟩ :=
      ok.sim r.run r.bodyLow (r.bodyChk tyBody) _ fstS outB
        ⟨ok.code.body, by simpa [ok.code.after, LoopRun.bodyLow] using ok.fits, by
          simpa [ok.code.after, LoopRun.bodyLow] using ok.workFits, typed, ok.borrowed,
          ok.bodyAgrees, ok.callees, ent.inv, fun v m => sound v (.inl m), fun _ _ => DestOk.none⟩
        evalBody
    simp only [evalBody, Option.map_some] at iterate
    simp only [LoopRun.step, evalBody, Option.map_some] at sound
    exact
      LoopRun.Head.dispatchBody (c := ⟨r, i, n, st, fst, fstS, tyBody, outB, fuel⟩)
        ⟨ok, head, below, count, store, ent, finish, iterate, fun v m => sound v (.inr m)⟩

/-! ## The loop -/

/-- From the head of an iteration, the Flat `loop` ends as the whole loop finishes. The proof is
`Ends.loop` over the iterations left, each run by `Head.next` or `Head.exit`. -/
private theorem LoopRun.Head.loop {l : Nat} (ok : r.Ok) (head : r.Head l st fst) :
    ∃ o, Ends r.run.flat (.loop r.code.iteration) fst (loopExit o) ∧ r.done o :=
  Ends.loop (fun k f => ∃ s, r.Head (l + k) s f) r.done (r.upper - l)
    (fun k f _ ⟨s, head⟩ => by
      by_cases below : l + k < r.upper
      · rcases head.next ok below with ⟨s', f', ends, head'⟩ | ⟨o, stop⟩
        · exact
            .inl
              ⟨by omega, f', ends, s', by
                rw [← Nat.add_assoc]
                exact head'⟩
        · exact .inr ⟨o, stop.ends, stop.notContinue, stop.doneOk⟩
      · obtain ⟨o, stop⟩ := head.exit ok (by omega)
        exact .inr ⟨o, stop.ends, stop.notContinue, stop.doneOk⟩)
    0 fst (Nat.zero_le _) ⟨st, head⟩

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

private abbrev LoopCodeWide.cLo (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot

private abbrev LoopCodeWide.cHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 1

private abbrev LoopCodeWide.bLo (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 2

private abbrev LoopCodeWide.bHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 3

private abbrev LoopCodeWide.ltHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 4

private abbrev LoopCodeWide.eqHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 5

private abbrev LoopCodeWide.ltLo (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 6

private abbrev LoopCodeWide.test (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 7

private abbrev LoopCodeWide.carry (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 8

private def LoopCodeWide.afterSlots (c : LoopCodeWide) : Alloc :=
  { c.afterHi with nextSlot := c.afterHi.nextSlot + 9 }

private def LoopCodeWide.iteration (c : LoopCodeWide) : Flat.Stmt :=
  seqs
    [.bin c.ltHi .ult (.slot c.cHi) (.slot c.bHi), .bin c.eqHi .eq (.slot c.cHi) (.slot c.bHi),
      .bin c.ltLo .ult (.slot c.cLo) (.slot c.bLo), .bin c.test .band (.slot c.eqHi) (.slot c.ltLo),
      .bin c.test .bor (.slot c.ltHi) (.slot c.test), .ite (.slot c.test) .skip (.br 1), c.store,
      .block c.inner, .bin c.cLo .add (.slot c.cLo) (.imm 1),
      .bin c.carry .eq (.slot c.cLo) (.imm 0), .bin c.cHi .add (.slot c.cHi) (.slot c.carry), .br 0]

private def LoopCodeWide.counterVar (c : LoopCodeWide) : Var :=
  ⟨.scalar .u64, c.home, false⟩

private def LoopCodeWide.bodyScope (c : LoopCodeWide) (scope : Scope) : Scope :=
  { scope.push c.counterVar with inLoop := true }

private def CounterHomeWide (borrowed : Bool) (c : LoopCodeWide) : Prop :=
  if borrowed then
    ∃ off a t w,
      allocData .w32 (.scalar .u64) c.afterSlots = .ok (off, a) ∧
        t = a.nextSlot ∧
        c.inBody = { a with nextSlot := t + 1 } ∧
        w.bytes = 4 ∧
        c.home = .frame off ∧
        c.store =
          seqs
            [.frameAddr t off, .store w (.slot t) 0 (.slot c.cLo),
              .store w (.slot t) 4 (.slot c.cHi)]
  else c.home = .slot c.cLo ∧ c.store = .skip ∧ c.inBody = c.afterSlots

/-- Proof obligations connecting `BorrowedCounterData` to a wide `LoopCodeWide`. This is
proof-only evidence. -/
private structure BorrowedWideOk (c : LoopCodeWide) (b : BorrowedCounterData) : Prop where
  /-- `allocData` allocates 8 bytes for the `u64` counter -/
  alloc : allocData .w32 (.scalar .u64) c.afterSlots = .ok (b.off, b.afterAlloc)
  /-- address slot is `b.afterAlloc.nextSlot` -/
  slotEq : b.addrSlot = b.afterAlloc.nextSlot
  /-- body allocator bumps past the address slot -/
  inBodyEq : c.inBody = { b.afterAlloc with nextSlot := b.addrSlot + 1 }
  /-- store access width is 4 bytes -/
  widthEq : b.memWidth.bytes = 4
  /-- counter home is `.frame b.off` -/
  homeEq : c.home = .frame b.off
  /-- store code writes both 32-bit halves of the counter into the data block -/
  storeEq :
    c.store =
      seqs
        [.frameAddr b.addrSlot b.off, .store b.memWidth (.slot b.addrSlot) 0 (.slot c.cLo),
          .store b.memWidth (.slot b.addrSlot) 4 (.slot c.cHi)]

/-- Unpack a borrowed `CounterHomeWide` into `BorrowedCounterData` and `BorrowedWideOk`. -/
private theorem CounterHomeWide.unpackBorrowed {c : LoopCodeWide} (h : CounterHomeWide true c) :
    ∃ b : BorrowedCounterData, BorrowedWideOk c b := by
  simp only [CounterHomeWide, ↓reduceIte] at h
  rcases h with ⟨off, a, t, w, alloc, tEq, inBody, wEq, homeEq, storeEq⟩
  exact ⟨⟨off, a, t, w⟩, alloc, tEq, inBody, wEq, homeEq, storeEq⟩

/-- The body of a wide loop is lowered from an allocation state at or after its nine slots. -/
private theorem CounterHomeWide.grows {borrowed : Bool} {c : LoopCodeWide}
    (h : CounterHomeWide borrowed c) : Alloc.Grows c.afterSlots c.inBody := by
  cases borrowed with
  | true =>
    obtain ⟨b, bOk⟩ := CounterHomeWide.unpackBorrowed h
    rw [bOk.inBodyEq, bOk.slotEq]
    exact (loopGrows_allocData bOk.alloc).trans (Alloc.Grows.bump _ 1)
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
  /-- body lowers in `c.bodyScope scope` -/
  body : lowerExp (c.bodyScope scope) body .none c.inBody = .ok (c.inner, c.afterBody)
  /-- post-loop allocator restores `dataTop` -/
  after : low.after = { c.afterBody with dataTop := c.afterHi.dataTop }
  /-- full lowered statement matches the wide loop layout -/
  code :
    low.code =
      seqs
        [.tick 1, c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo,
          .mov c.cHi c.loHi, .block (.loop c.iteration)]

/-- Unpack nine consecutive `freshSlot` binds without expanding nested record updates in `whnf`. -/
private theorem loopFresh9_bind_ok {α : Type}
    {cont : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → M α} {before after : Alloc}
    {result : α}
    (h :
      (do
            let s0 ← freshSlot
            let s1 ← freshSlot
            let s2 ← freshSlot
            let s3 ← freshSlot
            let s4 ← freshSlot
            let s5 ← freshSlot
            let s6 ← freshSlot
            let s7 ← freshSlot
            let s8 ← freshSlot
            cont s0 s1 s2 s3 s4 s5 s6 s7 s8)
          before =
        .ok (result, after)) :
    cont before.nextSlot (before.nextSlot + 1) (before.nextSlot + 2) (before.nextSlot + 3)
        (before.nextSlot + 4) (before.nextSlot + 5) (before.nextSlot + 6) (before.nextSlot + 7)
        (before.nextSlot + 8) { before with nextSlot := before.nextSlot + 9 } =
      .ok (result, after) := by
  have h1 := loopFresh_bind_ok h
  have h2 := loopFresh_bind_ok h1
  have h3 := loopFresh_bind_ok h2
  have h4 := loopFresh_bind_ok h3
  have h5 := loopFresh_bind_ok h4
  have h6 := loopFresh_bind_ok h5
  have h7 := loopFresh_bind_ok h6
  have h8 := loopFresh_bind_ok h7
  have h9 := loopFresh_bind_ok h8
  simpa only [Nat.add_assoc] using h9

/-- How `lower` lowers a wide `u64` loop on a 32-bit target. -/
private theorem lowered_loop_wide {term : LoopTerm} {low : Lowered} (hw : low.scope.width = .w32)
    (hty : term.ty = .u64)
    (h :
      lowerExp low.scope (.loop term.ty term.lo term.hi term.limit term.body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCodeWide, c.Ok low.scope term.lo term.hi term.body low := by
  rw [hty] at h
  have hlt : low.scope.width.bytes < Scalar.bytes low.scope.width .u64 := by
    simp [hw, Width.bytes, Width.w32, Scalar.bytes]
  rw [lowerExp_loop] at h
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨loRes, afterLo, hLoStep⟩ := loopBind_ok h
  obtain ⟨hiRes, afterHi, hHiStep⟩ := loopBind_ok hLoStep.2
  have rest := loopFresh9_bind_ok hHiStep.2
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  rw [hw] at inner
  simp only [Width.bytes, Width.w32] at inner
  cases hb : borrowsAt 0 term.body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨pair, mPair, hPair⟩ := loopBind_ok inner
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := loopBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2.1, loRes.2.2, afterLo, hiRes.1, hiRes.2.1, hiRes.2.2, afterHi, _, _, _,
          innerCode, afterBody⟩,
        hw, hLoStep.1, hHiStep.1, by simp [CounterHomeWide, LoopCodeWide.afterSlots, hb], hInner.1,
        after, codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, aOff, hOffStep⟩ := loopBind_ok inner
    have hAfterT := loopFresh_bind_ok hOffStep.2
    obtain ⟨w, aW, hWStep⟩ := loopBind_ok hAfterT
    obtain ⟨wBytes, rfl⟩ := accessOf_ok hWStep.1
    obtain ⟨pair, mPair, hPair⟩ := loopBind_ok hWStep.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := loopBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2.1, loRes.2.2, afterLo, hiRes.1, hiRes.2.1, hiRes.2.2, afterHi, .frame off,
          seqs
            [.frameAddr aOff.nextSlot off,
              .store w (.slot aOff.nextSlot) 0 (.slot afterHi.nextSlot),
              .store w (.slot aOff.nextSlot) 4 (.slot (afterHi.nextSlot + 1))],
          _, innerCode, afterBody⟩,
        hw, hLoStep.1, hHiStep.1, by
        simp only [CounterHomeWide, hb, ↓reduceIte]
        exact ⟨off, aOff, aOff.nextSlot, w, hOffStep.1, rfl, rfl, wBytes, rfl, rfl⟩, hInner.1,
        after, by simpa [LoopCodeWide.iteration, hw] using codeEq.symm⟩

/-- Fixed data for a wide `u64` loop run on a 32-bit target. This is data. -/
private structure LoopRunWide where
  /-- enclosing function run -/
  run : Run .w32
  /-- lowered loop expression -/
  low : Lowered
  /-- checked loop expression -/
  chk : Checked
  /-- unpacked wide loop code -/
  code : LoopCodeWide
  /-- lower bound atom -/
  lo : Atom
  /-- upper bound atom -/
  hi : Atom
  /-- static iteration limit -/
  limit : Nat
  /-- loop body expression -/
  body : Exp
  /-- Flat state before the loop -/
  fst : Flat.State Width.w32.bits
  /-- Core outcome of the loop -/
  out : Outcome
  /-- upper bound value -/
  upper : Nat

private abbrev LoopRunWide.step (r : LoopRunWide) (i : Nat) (st : State) : Option Core.Outcome :=
  Option.map Outcome.pop (r.body.eval r.run.core (st.push (.scalar .u64 i)))

private abbrev LoopRunWide.visitStep (r : LoopRunWide) (i : Nat) (st : State) :
    List Borrow.NoAlias.Visit :=
  Borrow.NoAlias.visits r.run.core r.body (st.push (.scalar .u64 i))

private abbrev LoopRunWide.bodyLow (r : LoopRunWide) : Lowered :=
  ⟨r.code.bodyScope r.low.scope, .none, r.code.inBody, r.code.afterBody, r.code.inner⟩

private abbrev LoopRunWide.bodyCtx (r : LoopRunWide) : Check.Ctx :=
  (r.chk.ctx.push (.scalar .u64) .counter).withLoop true

private abbrev LoopRunWide.bodyChk (r : LoopRunWide) (tyBody : Option Ty) : Checked :=
  ⟨r.bodyCtx, tyBody, r.chk.loans,
    r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx (.loop .u64 r.lo r.hi r.limit r.body)⟩

/-- Static invariants fixed across every iteration of a wide `u64` loop. This is proof-only
evidence. -/
private structure LoopRunWide.Ok (r : LoopRunWide) : Prop where
  /-- wide loop code matches lowering -/
  code : r.code.Ok r.low.scope r.lo r.hi r.body r.low
  /-- loop body simulates -/
  sim : ExpSim .w32 r.body
  /-- data block fits the loop's allocations -/
  fits : r.low.after.dataMax ≤ r.run.dataBytes
  /-- work budget fits the loop's word loops -/
  workFits : r.low.after.work ≤ r.run.work
  /-- body typechecks in `r.bodyCtx` -/
  typed : ∃ tyBody, Check.typeOf r.bodyCtx r.body = .ok tyBody
  /-- body passes borrow checking -/
  borrowed :
    ∃ result,
      Borrow.borrowExp r.bodyCtx r.chk.loans
          (r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx (.loop .u64 r.lo r.hi r.limit r.body))
          r.body =
        .ok result
  /-- scope agrees with checker context -/
  agrees : Agrees r.low.scope r.chk.ctx
  /-- body callees realise their meanings -/
  callees : Callees r.run r.body
  /-- destination accepts `Unit` -/
  dest : DestOk r.run r.low.scope r.low.before r.fst .unit r.low.dest
  /-- upper bound fits in 64 bits -/
  upper : r.upper < 2 ^ 64

/-- Per-iteration state invariant for a wide `u64` loop. This is proof-only evidence. -/
private structure LoopRunWide.At (r : LoopRunWide) (scope : Scope) (alloc : Alloc) (i : Nat)
    (st : State) (fst : Flat.State Width.w32.bits) : Prop where
  /-- Core and Flat states satisfy `Inv` -/
  inv : Inv r.run scope alloc st fst
  /-- loop execution kept outer cells -/
  keeps : Keeps r.run r.low.scope r.low.before none .none r.fst fst
  /-- counter low slot holds `i % 2 ^ 32` -/
  cLo : fst.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32)
  /-- counter high slot holds `i / 2 ^ 32` -/
  cHi : fst.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)
  /-- bound low slot holds `r.upper % 2 ^ 32` -/
  bLo : fst.frame.slots r.code.bLo = BitVec.ofNat Width.w32.bits (r.upper % 2 ^ 32)
  /-- bound high slot holds `r.upper / 2 ^ 32` -/
  bHi : fst.frame.slots r.code.bHi = BitVec.ofNat Width.w32.bits (r.upper / 2 ^ 32)

/-- Head invariant at the start of iteration `i` of a wide `u64` loop. This is proof-only
evidence. -/
private structure LoopRunWide.Head (r : LoopRunWide) (i : Nat) (st : State)
    (fst : Flat.State Width.w32.bits) : Prop extends r.At r.low.scope r.low.before i st fst where
  /-- counter fits in 64 bits -/
  small : i < 2 ^ 64
  /-- remaining Core iterations evaluate to `r.out` -/
  iterate : Exp.iterate r.step (r.upper - i) i st = some r.out
  /-- remaining Core visits are sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep r.step (r.upper - i) i st,
      VisitOk .w32 r.run.core visit

private def LoopRunWide.done (r : LoopRunWide) (o : Flat.Outcome Width.w32.bits) : Prop :=
  Finish r.run r.low.scope r.low.before (some .unit) r.low.dest r.fst r.out (blockExit (loopExit o))

/-- Allocator growth across the bounds, wide slots, counter home, and body of a wide loop. -/
private theorem LoopRunWide.Ok.grows {r : LoopRunWide} (ok : r.Ok) :
    Alloc.Grows r.low.before r.code.afterHi ∧
      Alloc.Grows r.code.afterHi r.code.inBody ∧ Alloc.Grows r.code.inBody r.code.afterBody :=
  ⟨(loopGrows_atomWide ok.code.lo).trans (loopGrows_atomWide ok.code.hi),
    (Alloc.Grows.bump r.code.afterHi 9 : Alloc.Grows r.code.afterHi r.code.afterSlots).trans
      ok.code.home.grows,
    loopGrows_lowerExp ok.code.body⟩

/-- The wide counter's home is a `FreshHome` between `afterHi` and `inBody`. -/
private theorem LoopRunWide.Ok.freshHome {r : LoopRunWide} (ok : r.Ok) :
    FreshHome r.run r.code.afterHi r.code.inBody r.code.counterVar := by
  obtain ⟨-, grows, body⟩ := ok.grows
  have fits := ok.fits
  rw [ok.code.after] at fits
  have home := ok.code.home
  cases hb : borrowsAt 0 r.body with
  | true =>
    rw [hb] at home
    obtain ⟨b, bOk⟩ := CounterHomeWide.unpackBorrowed home
    obtain ⟨le, top, -⟩ := allocData_ok bOk.alloc
    refine ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => ?_⟩
    · simp [varCell, LoopCodeWide.counterVar, bOk.homeEq, Cell.slots] at hn
    · simp only [LoopCodeWide.counterVar, bOk.homeEq, Home.frame.injEq,
        LoopCodeWide.afterSlots] at h le top
      subst h
      have := ok.grows.1.top
      rw [bOk.inBodyEq]
      simp only [LoopCodeWide.counterVar, Ty.size, Ty.shape, Scalar.bytes] at le top ⊢
      exact ⟨by omega, by omega⟩
  | false =>
    rw [hb] at home
    simp only [CounterHomeWide, Bool.false_eq_true, ↓reduceIte] at home
    obtain ⟨homeEq, -, inBody⟩ := home
    refine ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => ?_⟩
    · simp only [varCell, LoopCodeWide.counterVar, homeEq, Cell.slots] at hn
      rw [inBody]
      rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨by simp [LoopCodeWide.cLo], by simp [LoopCodeWide.afterSlots]⟩
      · rcases List.mem_singleton.1 hn with rfl
        exact ⟨by simp, by simp [LoopCodeWide.afterSlots]⟩
    · simp only [LoopCodeWide.counterVar, homeEq] at h
      cases h

/-- Combining high-word `<`, high-word `=`, and low-word `<` flags computes 64-bit unsigned `<`. -/
private theorem wide_ult64_combine (i upper : Nat) :
    Flat.BinOp.eval .bor (if i / 2 ^ 32 < upper / 2 ^ 32 then (1 : Word 32) else 0)
        (Flat.BinOp.eval .band (if i / 2 ^ 32 = upper / 2 ^ 32 then (1 : Word 32) else 0)
          (if i % 2 ^ 32 < upper % 2 ^ 32 then (1 : Word 32) else 0)) =
      if i < upper then 1 else 0 := by
  simp only [Flat.BinOp.eval]
  by_cases h1 : i / 2 ^ 32 < upper / 2 ^ 32
  · have hlt : i < upper := by omega
    have hne : ¬i / 2 ^ 32 = upper / 2 ^ 32 := by omega
    by_cases h3 : i % 2 ^ 32 < upper % 2 ^ 32 <;>
      ( simp [h1, hne, h3, hlt]
        try decide)
  · by_cases h2 : i / 2 ^ 32 = upper / 2 ^ 32
    · by_cases h3 : i % 2 ^ 32 < upper % 2 ^ 32
      · have hlt : i < upper := by omega
        simp [h2, h3, hlt]
      · have hge : ¬i < upper := by omega
        simp [h2, h3, hge]
    · have hge : ¬i < upper := by omega
      by_cases h3 : i % 2 ^ 32 < upper % 2 ^ 32 <;> simp [h1, h2, h3, hge]

/-- Outcome of running the five-instruction 64-bit comparison at the head of a wide loop. This is
proof-only evidence. -/
private structure WideTestOut (r : LoopRunWide) (i : Nat) (fst fstT : Flat.State Width.w32.bits) :
    Prop where
  /-- prefixing any continuation after `fstT` with the test sequence preserves `Ends` -/
  prefixEnds :
    ∀ {s : Flat.Stmt} {rest : List Flat.Stmt} {out : Flat.Outcome Width.w32.bits},
      Ends r.run.flat (seqs (s :: rest)) fstT out →
        Ends r.run.flat
          (seqs
            (.bin r.code.ltHi .ult (.slot r.code.cHi) (.slot r.code.bHi) ::
              .bin r.code.eqHi .eq (.slot r.code.cHi) (.slot r.code.bHi) ::
              .bin r.code.ltLo .ult (.slot r.code.cLo) (.slot r.code.bLo) ::
              .bin r.code.test .band (.slot r.code.eqHi) (.slot r.code.ltLo) ::
              .bin r.code.test .bor (.slot r.code.ltHi) (.slot r.code.test) :: s :: rest))
          fst out
  /-- only temporaries above `r.low.before` changed -/
  fresh : OnlyFresh r.low.before fst fstT
  /-- test slot holds `1` iff `i < r.upper` -/
  testEq : fstT.frame.slots r.code.test = if i < r.upper then 1 else 0
  /-- counter low slot is preserved -/
  cLo : fstT.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32)
  /-- counter high slot is preserved -/
  cHi : fstT.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)
  /-- bound low slot is preserved -/
  bLo : fstT.frame.slots r.code.bLo = BitVec.ofNat Width.w32.bits (r.upper % 2 ^ 32)
  /-- bound high slot is preserved -/
  bHi : fstT.frame.slots r.code.bHi = BitVec.ofNat Width.w32.bits (r.upper / 2 ^ 32)

/-- Result of evaluating the five-instruction 64-bit comparison frame updates. This is data. -/
private def wideTestFrame (code : LoopCodeWide) (frame : Flat.Frame Width.w32.bits) :
    Flat.Frame Width.w32.bits :=
  let f₁ := frame.set code.ltHi (Flat.BinOp.ult.eval (frame.slots code.cHi) (frame.slots code.bHi))
  let f₂ := f₁.set code.eqHi (Flat.BinOp.eq.eval (f₁.slots code.cHi) (f₁.slots code.bHi))
  let f₃ := f₂.set code.ltLo (Flat.BinOp.ult.eval (f₂.slots code.cLo) (f₂.slots code.bLo))
  let f₄ := f₃.set code.test (Flat.BinOp.band.eval (f₃.slots code.eqHi) (f₃.slots code.ltLo))
  f₄.set code.test (Flat.BinOp.bor.eval (f₄.slots code.ltHi) (f₄.slots code.test))

/-- The test slot in `wideTestFrame` holds `1` iff `i < r.upper`. -/
private theorem wideTestFrame_test {r : LoopRunWide} {i : Nat} {st : State}
    {fst : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head i st fst) :
    (wideTestFrame r.code fst.frame).slots r.code.test = if i < r.upper then 1 else 0 := by
  let f₁ :=
    fst.frame.set r.code.ltHi
      (Flat.BinOp.ult.eval (fst.frame.slots r.code.cHi) (fst.frame.slots r.code.bHi))
  let f₂ := f₁.set r.code.eqHi (Flat.BinOp.eq.eval (f₁.slots r.code.cHi) (f₁.slots r.code.bHi))
  let f₃ := f₂.set r.code.ltLo (Flat.BinOp.ult.eval (f₂.slots r.code.cLo) (f₂.slots r.code.bLo))
  let f₄ := f₃.set r.code.test (Flat.BinOp.band.eval (f₃.slots r.code.eqHi) (f₃.slots r.code.ltLo))
  have hiDiv : i / 2 ^ 32 < 2 ^ 32 := by
    have := head.small
    omega
  have upDiv : r.upper / 2 ^ 32 < 2 ^ 32 := by
    have := ok.upper
    omega
  have hiMod : i % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have upMod : r.upper % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hf1 : f₁.slots r.code.ltHi = if i / 2 ^ 32 < r.upper / 2 ^ 32 then 1 else 0 := by
    simp [f₁, Frame.set_slots, Flat.BinOp.eval, head.cHi, head.bHi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hiDiv, Nat.mod_eq_of_lt upDiv, Width.w32]
  have hf2 : f₂.slots r.code.eqHi = if i / 2 ^ 32 = r.upper / 2 ^ 32 then 1 else 0 := by
    simp [f₂, f₁, Frame.set_slots, Flat.BinOp.eval, LoopCodeWide.cHi, LoopCodeWide.bHi,
      LoopCodeWide.ltHi, head.cHi, head.bHi, ofNat_eq_iff _ _ hiDiv upDiv, Width.w32]
  have hf3 : f₃.slots r.code.ltLo = if i % 2 ^ 32 < r.upper % 2 ^ 32 then 1 else 0 := by
    simp [f₃, f₂, f₁, Frame.set_slots, Flat.BinOp.eval, LoopCodeWide.cLo, LoopCodeWide.bLo,
      LoopCodeWide.eqHi, LoopCodeWide.ltHi, head.cLo, head.bLo, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hiMod, Nat.mod_eq_of_lt upMod, Width.w32]
  have hltHi : f₄.slots r.code.ltHi = if i / 2 ^ 32 < r.upper / 2 ^ 32 then 1 else 0 := by
    simp [f₄, f₃, f₂, Frame.set_slots, LoopCodeWide.test, LoopCodeWide.ltLo, LoopCodeWide.eqHi,
      LoopCodeWide.ltHi, hf1]
  have htest4 :
    f₄.slots r.code.test =
      Flat.BinOp.eval .band (if i / 2 ^ 32 = r.upper / 2 ^ 32 then 1 else 0)
        (if i % 2 ^ 32 < r.upper % 2 ^ 32 then 1 else 0) := by
    simp only [f₄, Frame.set_slots, ↓reduceIte,
      show f₃.slots r.code.eqHi = if i / 2 ^ 32 = r.upper / 2 ^ 32 then 1 else 0
          by
          simp only [f₃, Frame.set_slots, LoopCodeWide.eqHi, LoopCodeWide.ltLo,
            show r.code.afterHi.nextSlot + 5 ≠ r.code.afterHi.nextSlot + 6 by omega, ite_false]
          exact hf2,
      hf3]
  change
    (f₄.set r.code.test (Flat.BinOp.bor.eval (f₄.slots r.code.ltHi) (f₄.slots r.code.test))).slots
        r.code.test =
      _
  rw [Frame.set_slots]
  simp only [↓reduceIte, hltHi, htest4]
  exact wide_ult64_combine i r.upper

/-- Evaluating the five-instruction 64-bit comparison at a wide loop head produces `WideTestOut`. -/
private theorem LoopRunWide.Head.test {r : LoopRunWide} {i : Nat} {st : State}
    {fst : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head i st fst) :
    ∃ fstT, WideTestOut r i fst fstT := by
  have hb := ok.grows.1.slots
  let stmts : List Flat.Stmt :=
    [.bin r.code.ltHi .ult (.slot r.code.cHi) (.slot r.code.bHi),
      .bin r.code.eqHi .eq (.slot r.code.cHi) (.slot r.code.bHi),
      .bin r.code.ltLo .ult (.slot r.code.cLo) (.slot r.code.bLo),
      .bin r.code.test .band (.slot r.code.eqHi) (.slot r.code.ltLo),
      .bin r.code.test .bor (.slot r.code.ltHi) (.slot r.code.test)]
  have hreach :
    Reaches r.run.flat (seqs stmts) fst { fst with frame := wideTestFrame r.code fst.frame } :=
    Reaches.of_execPure (by rfl)
  have hpres :
    ∀ k < r.code.afterHi.nextSlot + 4,
      (wideTestFrame r.code fst.frame).slots k = fst.frame.slots k := by
    intro k hk
    simp [wideTestFrame, Frame.set_slots, LoopCodeWide.ltHi, LoopCodeWide.eqHi, LoopCodeWide.ltLo,
      LoopCodeWide.test, show k ≠ r.code.afterHi.nextSlot + 4 by omega,
      show k ≠ r.code.afterHi.nextSlot + 5 by omega, show k ≠ r.code.afterHi.nextSlot + 6 by omega,
      show k ≠ r.code.afterHi.nextSlot + 7 by omega]
  refine
    ⟨{ fst with frame := wideTestFrame r.code fst.frame }, fun ends =>
      Ends.seqs_append hreach ends (by simp), ⟨fun k hk => hpres k (by omega), rfl, rfl, rfl, rfl⟩,
      wideTestFrame_test ok head, ?_, ?_, ?_, ?_⟩
  · rw [hpres _ (show r.code.afterHi.nextSlot < r.code.afterHi.nextSlot + 4 by omega)]
    exact head.cLo
  · rw [hpres _ (show r.code.afterHi.nextSlot + 1 < r.code.afterHi.nextSlot + 4 by omega)]
    exact head.cHi
  · rw [hpres _ (show r.code.afterHi.nextSlot + 2 < r.code.afterHi.nextSlot + 4 by omega)]
    exact head.bLo
  · rw [hpres _ (show r.code.afterHi.nextSlot + 3 < r.code.afterHi.nextSlot + 4 by omega)]
    exact head.bHi

/-- State bundle at the head of a wide loop iteration. This is data. -/
private structure WideHeadState where
  /-- fixed wide loop run -/
  run : LoopRunWide
  /-- current counter value -/
  idx : Nat
  /-- Core state at the head -/
  st : State
  /-- Flat state at the head -/
  fst : Flat.State Width.w32.bits

/-- A wide loop iteration whose counter has reached the bound exits by `br 1`. -/
private theorem LoopRunWide.Head.exit {s : WideHeadState} (ok : s.run.Ok)
    (head : s.run.Head s.idx s.st s.fst) (reached : s.run.upper ≤ s.idx) :
    ∃ o, LoopStop s.run.run.flat s.run.code.iteration s.run.done s.fst o := by
  have out := head.iterate
  rw [show s.run.upper - s.idx = 0 by omega] at out
  simp only [Exp.iterate, Option.some.injEq] at out
  obtain ⟨fstT, tOut⟩ := head.test ok
  have htest := tOut.testEq
  simp only [show ¬s.idx < s.run.upper by omega, ite_false] at htest
  refine
    ⟨.branch 1 fstT,
      tOut.prefixEnds
        (Ends.seqs_stop (Ends.ite_false (by simp [Flat.Operand.eval, htest]) (Ends.br _ 1))
          (by simp)),
      by simp, ?_⟩
  simpa [LoopRunWide.done, blockExit, loopExit, ← out] using
    finish_unit (c :=
      ⟨s.run.run, s.run.low.scope, s.run.low.before, s.st, s.run.fst, fstT, s.run.low.dest⟩)
      (tOut.fresh.inv head.inv) (head.keeps.then tOut.fresh.keeps) ok.dest

private abbrev LoopRunWide.Entered (r : LoopRunWide) (i : Nat) (st : State)
    (fstS : Flat.State Width.w32.bits) : Prop :=
  r.At (r.code.bodyScope r.low.scope) r.code.inBody i (st.push (.scalar .u64 i)) fstS

/-- Proof obligations for writing both 32-bit halves of a borrowed `u64` counter into memory. This
is proof-only evidence. -/
private structure WideStoreReady (r : LoopRunWide) (b : BorrowedCounterData) (i : Nat)
    (fstT : Flat.State Width.w32.bits) : Prop where
  /-- borrowed counter layout matches `r.code` -/
  borrowed : BorrowedWideOk r.code b
  /-- counter fits in 64 bits -/
  small : i < 2 ^ 64
  /-- frame data address matches `r.run.dataAddr` -/
  dataAddr : fstT.frame.dataAddr = r.run.dataAddr
  /-- destination 8-byte span fits in 32-bit address space -/
  ends32 : r.run.dataAddr + b.off + 8 ≤ 2 ^ 32
  /-- destination 8-byte span is writable -/
  writable : fstT.mem.writable (r.run.dataAddr + b.off) 8 = true
  /-- counter low slot holds `i % 2 ^ 32` -/
  cLo : fstT.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32)
  /-- counter high slot holds `i / 2 ^ 32` -/
  cHi : fstT.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)

/-- Writing the low 4 bytes and then high 4 bytes of a 64-bit counter equals writing all 8 bytes. -/
private theorem writeBytes_split_u64 (mem : Memory) (addr i : Nat) :
    (mem.writeBytes addr (Memory.natBytes (i % 2 ^ 32) 4)).writeBytes (addr + 4)
        (Memory.natBytes (i / 2 ^ 32) 4) =
      mem.writeBytes addr (Memory.natBytes i 8) := by
  have hcut :
    Memory.natBytes (i % 2 ^ 32) 4 ++ Memory.natBytes (i / 2 ^ 32) 4 = Memory.natBytes i 8 := by
    rw [natBytes_mod 32 (.inl rfl) i 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
      natBytes_add i 4 4]
  rw [← hcut, ← writeBytes_append]
  simp [Memory.natBytes_length]

/-- Executing the borrowed-counter store code writes `Memory.natBytes i 8` to `dataAddr + b.off`. -/
private theorem wide_store_counter {r : LoopRunWide} {b : BorrowedCounterData} {i : Nat}
    {fstT : Flat.State Width.w32.bits} (ready : WideStoreReady r b i fstT) :
    Reaches r.run.flat r.code.store fstT
      { fstT with
        frame :=
          fstT.frame.set b.afterAlloc.nextSlot
            (BitVec.ofNat Width.w32.bits (fstT.frame.dataAddr + b.off))
        mem := fstT.mem.writeBytes (r.run.dataAddr + b.off) (Memory.natBytes i 8) } := by
  obtain ⟨_, -, tSlot⟩ := allocData_ok ready.borrowed.alloc
  have tEq : b.afterAlloc.nextSlot = r.code.afterHi.nextSlot + 9 := by
    rw [tSlot]
    rfl
  let addr := BitVec.ofNat Width.w32.bits (fstT.frame.dataAddr + b.off)
  let fstF : Flat.State Width.w32.bits :=
    { fstT with frame := fstT.frame.set b.afterAlloc.nextSlot addr }
  have hcLoF : fstF.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32) := by
    simp [fstF, tEq, ready.cLo, LoopCodeWide.cLo]
  have hcHiF : fstF.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32) := by
    simp [fstF, tEq, ready.cHi, LoopCodeWide.cHi]
  have hEnds := ready.ends32
  have at0 : effectiveAddr (fstF.frame.slots b.afterAlloc.nextSlot) 0 = r.run.dataAddr + b.off :=
    effectiveAddr_ofNat (base := r.run.dataAddr + b.off)
      (show r.run.dataAddr + b.off < 2 ^ 32 by omega)
      (by
        simp [fstF, addr, ready.dataAddr, Width.w32,
          Nat.mod_eq_of_lt (show r.run.dataAddr + b.off < 2 ^ 32 by omega)])
  have at4 :
    effectiveAddr (fstF.frame.slots b.afterAlloc.nextSlot) 4 = r.run.dataAddr + b.off + 4 :=
    effectiveAddr_ofNat (base := r.run.dataAddr + b.off)
      (show r.run.dataAddr + b.off + 4 < 2 ^ 32 by omega)
      (by
        simp [fstF, addr, ready.dataAddr, Width.w32,
          Nat.mod_eq_of_lt (show r.run.dataAddr + b.off < 2 ^ 32 by omega)])
  let fstF1 : Flat.State Width.w32.bits :=
    { fstF with
      mem := fstF.mem.writeBytes (r.run.dataAddr + b.off) (Memory.natBytes (i % 2 ^ 32) 4) }
  have hmodLo : (i % 2 ^ 32) % 2 ^ 32 = i % 2 ^ 32 := Nat.mod_eq_of_lt (Nat.mod_lt i (by decide))
  have rStore1 :
    Reaches r.run.flat (.store b.memWidth (.slot b.afterAlloc.nextSlot) 0 (.slot r.code.cLo)) fstF
      fstF1 := by
    simpa only [fstF1, Memory.writeNat, Flat.Operand.eval, hcLoF, BitVec.toNat_ofNat,
      ready.borrowed.widthEq, Width.bits, Width.w32, hmodLo] using
      Reaches.store (ctx := r.run.flat) (st := fstF) (width := b.memWidth) (base :=
        .slot b.afterAlloc.nextSlot) (offset := 0) (addr := r.run.dataAddr + b.off) (src :=
        .slot r.code.cLo) at0
        (by
          rw [ready.borrowed.widthEq]
          exact writable_within ready.writable (start := 0) (len := 4) (by omega))
  have hSmall := ready.small
  have hmodHi : (i / 2 ^ 32) % 2 ^ 32 = i / 2 ^ 32 :=
    Nat.mod_eq_of_lt (show i / 2 ^ 32 < 2 ^ 32 by omega)
  have rStore2 :
    Reaches r.run.flat (.store b.memWidth (.slot b.afterAlloc.nextSlot) 4 (.slot r.code.cHi)) fstF1
      { fstF with mem := fstT.mem.writeBytes (r.run.dataAddr + b.off) (Memory.natBytes i 8) } := by
    rw [← writeBytes_split_u64 fstT.mem (r.run.dataAddr + b.off) i]
    simpa only [fstF1, Memory.writeNat, Flat.Operand.eval, hcHiF, BitVec.toNat_ofNat,
      ready.borrowed.widthEq, Width.bits, Width.w32, hmodHi] using
      Reaches.store (ctx := r.run.flat) (st := fstF1) (width := b.memWidth) (base :=
        .slot b.afterAlloc.nextSlot) (offset := 4) (addr := r.run.dataAddr + b.off + 4) (src :=
        .slot r.code.cHi) at4
        (by
          simp only [fstF1, writable_writeBytes, ready.borrowed.widthEq]
          exact writable_within ready.writable (start := 4) (len := 4) (by omega))
  rw [ready.borrowed.storeEq, ready.borrowed.slotEq]
  exact
    (Reaches.frameAddr _ b.afterAlloc.nextSlot b.off).seqs_cons
      (Reaches.seqs_cons rStore1 (Reaches.seqs_cons rStore2 (Reaches.skip _)))

/-- Context for entering a wide loop iteration with a borrowed `u64` counter. This is data. -/
private structure WideEnterFrameCtx where
  /-- wide loop head state -/
  head : WideHeadState
  /-- Flat state after head comparison -/
  fstTest : Flat.State Width.w32.bits
  /-- borrowed counter layout data -/
  borrowed : BorrowedCounterData

/-- Proof obligations for entering a wide loop iteration with a borrowed `u64` counter. This is
proof-only evidence. -/
private structure WideEnterFrameIn (c : WideEnterFrameCtx) : Prop where
  /-- wide loop run invariants hold -/
  ok : c.head.run.Ok
  /-- loop head invariant holds -/
  headOk : c.head.run.Head c.head.idx c.head.st c.head.fst
  /-- head comparison output -/
  testOut : WideTestOut c.head.run c.head.idx c.head.fst c.fstTest
  /-- borrowed counter layout matches `c.head.run.code` -/
  bOk : BorrowedWideOk c.head.run.code c.borrowed
  /-- counter push preserves downward pointers -/
  down : Borrow.NoAlias.pointsDown (c.head.st.push (.scalar .u64 c.head.idx)) = true

/-- State invariant after writing a borrowed `u64` counter into the data block. -/
private theorem wide_enterFrame_inv {c : WideEnterFrameCtx}
    (invT : Inv c.head.run.run c.head.run.low.scope c.head.run.code.afterHi c.head.st c.fstTest)
    (span :
      FreshSpanOut c.head.run.run c.head.run.low.scope c.fstTest
        ⟨c.head.run.run.dataAddr + c.borrowed.off, (Ty.scalar .u64).size .w32, false⟩)
    (tSlot : c.borrowed.afterAlloc.nextSlot = c.head.run.code.afterHi.nextSlot + 9) :
    Inv c.head.run.run c.head.run.low.scope c.head.run.code.afterHi c.head.st
      { c.fstTest with
        frame :=
          c.fstTest.frame.set c.borrowed.afterAlloc.nextSlot
            (BitVec.ofNat Width.w32.bits (c.fstTest.frame.dataAddr + c.borrowed.off))
        mem :=
          c.fstTest.mem.writeBytes (c.head.run.run.dataAddr + c.borrowed.off)
            (Memory.natBytes c.head.idx 8) } := by
  let bytes := Memory.natBytes c.head.idx 8
  let addr := BitVec.ofNat Width.w32.bits (c.fstTest.frame.dataAddr + c.borrowed.off)
  exact
    ((OnlyFresh.set (fst := c.fstTest) (alloc := c.head.run.code.afterHi)
              (show c.head.run.code.afterHi.nextSlot ≤ c.borrowed.afterAlloc.nextSlot by omega)
              addr).inv
          invT).writeApart
      (data := bytes) (addr := c.head.run.run.dataAddr + c.borrowed.off)
      (fun cell hc sp hsp => by
        rw [Span.disjoint_comm]
        simp only [bytes, Memory.natBytes_length]
        exact span.apart cell hc sp hsp)
      (fun x lo hi =>
        .inl
          (span.free x
            (by
              simp only [bytes, Memory.natBytes_length] at hi
              simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨lo, hi⟩)))

/-- Keeping outer slots and bytes across storing a borrowed `u64` counter. -/
private theorem wide_enterFrame_keeps {c : WideEnterFrameCtx} (inp : WideEnterFrameIn c)
    (offLe : c.head.run.code.afterHi.dataTop ≤ c.borrowed.off)
    (tEq : c.borrowed.afterAlloc.nextSlot = c.head.run.code.afterHi.nextSlot + 9) :
    Keeps c.head.run.run c.head.run.low.scope c.head.run.low.before none .none c.head.run.fst
      { c.fstTest with
        frame :=
          c.fstTest.frame.set c.borrowed.afterAlloc.nextSlot
            (BitVec.ofNat Width.w32.bits (c.fstTest.frame.dataAddr + c.borrowed.off))
        mem :=
          c.fstTest.mem.writeBytes (c.head.run.run.dataAddr + c.borrowed.off)
            (Memory.natBytes c.head.idx 8) } := by
  have hTop := inp.ok.grows.1.top
  have hSlots := inp.ok.grows.1.slots
  let addr := BitVec.ofNat Width.w32.bits (c.fstTest.frame.dataAddr + c.borrowed.off)
  let bytes := Memory.natBytes c.head.idx 8
  let fstF : Flat.State Width.w32.bits :=
    { c.fstTest with frame := c.fstTest.frame.set c.borrowed.afterAlloc.nextSlot addr }
  exact
    ((inp.headOk.keeps.then inp.testOut.fresh.keeps).then
          (OnlyFresh.set
              (show c.head.run.low.before.nextSlot ≤ c.borrowed.afterAlloc.nextSlot by omega)
              addr).keeps).then
      (keeps_writeAbove (c :=
        ⟨c.head.run.run, c.head.run.low.scope, c.head.run.low.before, fstF,
          c.head.run.run.dataAddr + c.borrowed.off, bytes⟩)
        (show
          c.head.run.run.dataAddr + c.head.run.low.before.dataTop ≤
            c.head.run.run.dataAddr + c.borrowed.off
          by omega))

/-- Entering a wide loop iteration when the `u64` counter is borrowed in the data block. -/
private theorem LoopRunWide.Head.enterFrame {c : WideEnterFrameCtx} (inp : WideEnterFrameIn c) :
    ∃ fstS,
      Reaches c.head.run.run.flat c.head.run.code.store c.fstTest fstS ∧
        c.head.run.Entered c.head.idx c.head.st fstS := by
  have invT :=
    (inp.testOut.fresh.inv inp.headOk.inv).realloc (inp.headOk.inv.allocated.grow inp.ok.grows.1)
  obtain ⟨offLe, -, tSlot⟩ := allocData_ok inp.bOk.alloc
  simp only [LoopCodeWide.afterSlots] at offLe
  have vc :
    varCell .w32 c.head.run.run.dataAddr c.head.run.code.counterVar =
      ⟨.scalar .u64, .mem (c.head.run.run.dataAddr + c.borrowed.off), false⟩ := by
    simp [varCell, LoopCodeWide.counterVar, inp.bOk.homeEq]
  have span :=
    freshHome_span_out (q :=
      ⟨c.head.run.run, c.head.run.low.scope, c.head.run.code.afterHi, c.head.run.code.inBody,
        c.head.run.code.counterVar, c.head.st, c.fstTest,
        ⟨c.head.run.run.dataAddr + c.borrowed.off, (Ty.scalar .u64).size .w32, false⟩⟩)
      inp.ok.freshHome invT (by simp [vc, Cell.span])
  have tEq : c.borrowed.afterAlloc.nextSlot = c.head.run.code.afterHi.nextSlot + 9 := by
    rw [tSlot]
    rfl
  let addr := BitVec.ofNat Width.w32.bits (c.fstTest.frame.dataAddr + c.borrowed.off)
  let bytes := Memory.natBytes c.head.idx 8
  let fstF : Flat.State Width.w32.bits :=
    { c.fstTest with frame := c.fstTest.frame.set c.borrowed.afterAlloc.nextSlot addr }
  let fstS : Flat.State Width.w32.bits :=
    { fstF with mem := c.fstTest.mem.writeBytes (c.head.run.run.dataAddr + c.borrowed.off) bytes }
  have rStore : Reaches c.head.run.run.flat c.head.run.code.store c.fstTest fstS :=
    wide_store_counter
      ⟨inp.bOk, inp.headOk.small, invT.dataAddr, by
        simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, Width.bits, Width.w32] using span.ends,
        by simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes] using span.writable,
        inp.testOut.cLo, inp.testOut.cHi⟩
  have holds :
    Holds .w32 (homeIn c.head.run.run c.head.run.low.scope) fstS
      (varCell .w32 c.head.run.run.dataAddr c.head.run.code.counterVar)
      (.scalar .u64 c.head.idx) := by
    rw [vc]
    exact
      ⟨bytes, by simp [bytes, Ty.encodeIn, Ty.encode, Scalar.size, Scalar.bytes, inp.headOk.small],
        readBytes_writeBytes_self c.fstTest.mem _ bytes⟩
  exact
    ⟨fstS, rStore,
      inv_withLoop (c :=
        ⟨c.head.run.run, c.head.run.low.scope.push c.head.run.code.counterVar,
          c.head.run.code.inBody, c.head.st.push (.scalar .u64 c.head.idx), fstS⟩)
        ((wide_enterFrame_inv (c := c) invT span tEq).push inp.ok.freshHome holds inp.down) true,
      wide_enterFrame_keeps inp offLe tEq, by
      simp [fstS, fstF, tEq, inp.testOut.cLo, LoopCodeWide.cLo], by
      simp [fstS, fstF, tEq, inp.testOut.cHi, LoopCodeWide.cHi], by
      simp [fstS, fstF, tEq, inp.testOut.bLo, LoopCodeWide.bLo], by
      simp [fstS, fstF, tEq, inp.testOut.bHi, LoopCodeWide.bHi]⟩

/-- Entering a wide loop iteration after the head comparison binds the `u64` counter cell. -/
private theorem LoopRunWide.Head.enter {s : WideHeadState} {fstT : Flat.State Width.w32.bits}
    (ok : s.run.Ok) (head : s.run.Head s.idx s.st s.fst) (below : s.idx < s.run.upper)
    (tOut : WideTestOut s.run s.idx s.fst fstT) :
    ∃ fstS, Reaches s.run.run.flat s.run.code.store fstT fstS ∧ s.run.Entered s.idx s.st fstS := by
  obtain ⟨n, hn⟩ : ∃ n, s.run.upper - s.idx = n + 1 := ⟨s.run.upper - s.idx - 1, by omega⟩
  have down : Borrow.NoAlias.pointsDown (s.st.push (.scalar .u64 s.idx)) = true :=
    ((Bool.and_eq_true _ _).mp
        (head.sound ⟨s.run.body, s.st.push (.scalar .u64 s.idx)⟩
            (by
              simp only [hn, Borrow.NoAlias.visitIterate, List.mem_append]
              exact .inl (visits_self _ _ _))).1).1
  have home := ok.code.home
  cases hb : borrowsAt 0 s.run.body with
  | true =>
    rw [hb] at home
    obtain ⟨b, bOk⟩ := CounterHomeWide.unpackBorrowed home
    exact LoopRunWide.Head.enterFrame (c := ⟨s, fstT, b⟩) ⟨ok, head, tOut, bOk, down⟩
  | false =>
    rw [hb] at home
    simp only [CounterHomeWide, Bool.false_eq_true, ↓reduceIte] at home
    obtain ⟨homeEq, storeEq, -⟩ := home
    have growsHi := ok.grows.1
    have invT := (tOut.fresh.inv head.inv).realloc (head.inv.allocated.grow growsHi)
    have keepsT := head.keeps.then tOut.fresh.keeps
    have vc :
      varCell .w32 s.run.run.dataAddr s.run.code.counterVar =
        ⟨.scalar .u64, .pair s.run.code.cLo, false⟩ := by
      simp [varCell, LoopCodeWide.counterVar, homeEq, LoopCodeWide.cLo]
      decide
    have holds :
      Holds .w32 (homeIn s.run.run s.run.low.scope) fstT
        (varCell .w32 s.run.run.dataAddr s.run.code.counterVar) (.scalar .u64 s.idx) := by
      rw [vc]
      simp [Holds, Ty.admits, Scalar.size, head.small, tOut.cLo, tOut.cHi, Scalar.bytes,
        Width.bytes, Width.w32]
    refine
      ⟨fstT, ?_,
        inv_withLoop (c :=
          ⟨s.run.run, s.run.low.scope.push s.run.code.counterVar, s.run.code.inBody,
            s.st.push (.scalar .u64 s.idx), fstT⟩)
          (invT.push ok.freshHome holds down) true,
        keepsT, tOut.cLo, tOut.cHi, tOut.bLo, tOut.bHi⟩
    rw [storeEq]
    exact Reaches.skip _

/-- Context for leaving a wide loop iteration after its body finishes. This is data. -/
private structure WideLeaveCtx where
  /-- wide loop head state -/
  head : WideHeadState
  /-- Core state after the body -/
  stAfter : State
  /-- Flat state at body entry -/
  fstStore : Flat.State Width.w32.bits
  /-- Flat state after the body -/
  fstBody : Flat.State Width.w32.bits
  /-- checked type of the body -/
  tyBody : Option Ty

/-- Proof obligations for leaving a wide loop iteration. This is proof-only evidence. -/
private structure WideLeaveIn (c : WideLeaveCtx) : Prop where
  /-- wide loop run invariants hold -/
  ok : c.head.run.Ok
  /-- loop head invariant holds -/
  headOk : c.head.run.Head c.head.idx c.head.st c.head.fst
  /-- body entry invariant holds at `c.fstStore` -/
  ent : c.head.run.Entered c.head.idx c.head.st c.fstStore
  /-- body kept outer cells -/
  keeps :
    Keeps c.head.run.run (c.head.run.code.bodyScope c.head.run.low.scope) c.head.run.code.inBody
      c.tyBody .none c.fstStore c.fstBody
  /-- body preserved `Inv` -/
  inv :
    Inv c.head.run.run (c.head.run.code.bodyScope c.head.run.low.scope) c.head.run.code.inBody
      c.stAfter c.fstBody

/-- After a wide loop's body finishes, popping the `u64` counter restores `LoopRunWide.At`. -/
private theorem LoopRunWide.Entered.leave {c : WideLeaveCtx} (inp : WideLeaveIn c) :
    c.head.run.At c.head.run.low.scope c.head.run.low.before c.head.idx c.stAfter.pop
      c.fstBody := by
  have growsHi := inp.ok.grows.1
  have keeps :
    Keeps c.head.run.run (c.head.run.low.scope.push c.head.run.code.counterVar)
      c.head.run.code.inBody c.tyBody .none c.fstStore c.fstBody :=
    ⟨inp.keeps.slots, inp.keeps.bytes⟩
  have inv :
    Inv c.head.run.run (c.head.run.low.scope.push c.head.run.code.counterVar) c.head.run.code.inBody
      c.stAfter c.fstBody :=
    inv_withLoop (c :=
      ⟨c.head.run.run, c.head.run.code.bodyScope c.head.run.low.scope, c.head.run.code.inBody,
        c.stAfter, c.fstBody⟩)
      inp.inv (c.head.run.low.scope.push c.head.run.code.counterVar).inLoop
  have kept :
    ∀ n,
      c.head.run.code.afterHi.nextSlot ≤ n →
        n < c.head.run.code.inBody.nextSlot → c.fstBody.frame.slots n = c.fstStore.frame.slots n :=
    fun n le lt =>
    keeps.slots n lt
      (fun cell hc hn => by
        rw [cellsOf_push] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact
            .inr
              (by
                dsimp only [varCell, LoopCodeWide.counterVar]
                split <;> (try split) <;> rfl)
        · have := (inp.headOk.inv.allocated.slots n (List.mem_flatMap.2 ⟨cell, hc, hn⟩)).1
          have := growsHi.slots
          omega)
      (by simp [destWrites])
  have slotsHi : c.head.run.code.afterHi.nextSlot + 9 ≤ c.head.run.code.inBody.nextSlot :=
    inp.ok.code.home.grows.slots
  refine
    ⟨inv.pop.realloc inp.headOk.inv.allocated,
      inp.ent.keeps.then
        (keeps_pop (p :=
            ⟨c.head.run.run, c.head.run.low.scope, c.head.run.low.before, c.head.run.code.inBody,
              c.head.run.code.counterVar, c.tyBody, .none⟩)
            keeps (inp.ok.freshHome.mono growsHi)).weaken,
      ?_, ?_, ?_, ?_⟩
  · rw [kept _ (Nat.le_refl _) (by omega)]
    exact inp.ent.cLo
  · rw [kept _ (Nat.le_succ _)
        (show c.head.run.code.afterHi.nextSlot + 1 < c.head.run.code.inBody.nextSlot by omega)]
    exact inp.ent.cHi
  · rw [kept _
        (show c.head.run.code.afterHi.nextSlot ≤ c.head.run.code.afterHi.nextSlot + 2 by omega)
        (show c.head.run.code.afterHi.nextSlot + 2 < c.head.run.code.inBody.nextSlot by omega)]
    exact inp.ent.bLo
  · rw [kept _
        (show c.head.run.code.afterHi.nextSlot ≤ c.head.run.code.afterHi.nextSlot + 3 by omega)
        (show c.head.run.code.afterHi.nextSlot + 3 < c.head.run.code.inBody.nextSlot by omega)]
    exact inp.ent.bHi

private theorem LoopRunWide.Ok.bodyAgrees {r : LoopRunWide} (ok : r.Ok) :
    Agrees (r.code.bodyScope r.low.scope) r.bodyCtx :=
  let h := ok.agrees.push (.scalar .u64) r.code.home (binder := .counter) (writable := false) rfl
  { h with inLoop := rfl }

/-- Context for prefixing a wide iteration continuation with its head test and counter store. This
is data. -/
private structure WidePrefixCtx where
  /-- wide loop head state -/
  head : WideHeadState
  /-- Flat state after head comparison -/
  fstTest : Flat.State Width.w32.bits
  /-- Flat state after counter store -/
  fstStore : Flat.State Width.w32.bits
  /-- statements following `.block inner` -/
  rest : List Flat.Stmt
  /-- ending outcome -/
  out : Flat.Outcome Width.w32.bits

/-- Proof obligations for `LoopRunWide.Head.prefix`. This is proof-only evidence. -/
private structure WidePrefixIn (c : WidePrefixCtx) : Prop where
  /-- counter is below the upper bound -/
  below : c.head.idx < c.head.run.upper
  /-- head comparison output -/
  testOut : WideTestOut c.head.run c.head.idx c.head.fst c.fstTest
  /-- counter store reaches `c.fstStore` -/
  rStore : Reaches c.head.run.run.flat c.head.run.code.store c.fstTest c.fstStore
  /-- continuation ends with `c.out` -/
  ends : Ends c.head.run.run.flat (seqs (.block c.head.run.code.inner :: c.rest)) c.fstStore c.out

/-- Prefixing a wide iteration continuation after `c.fstStore` with the head comparison, branch,
and counter store. -/
private theorem LoopRunWide.Head.prefix {c : WidePrefixCtx} (inp : WidePrefixIn c) :
    Ends c.head.run.run.flat
      (seqs
        (.bin c.head.run.code.ltHi .ult (.slot c.head.run.code.cHi) (.slot c.head.run.code.bHi) ::
          .bin c.head.run.code.eqHi .eq (.slot c.head.run.code.cHi) (.slot c.head.run.code.bHi) ::
          .bin c.head.run.code.ltLo .ult (.slot c.head.run.code.cLo) (.slot c.head.run.code.bLo) ::
          .bin c.head.run.code.test .band (.slot c.head.run.code.eqHi)
            (.slot c.head.run.code.ltLo) ::
          .bin c.head.run.code.test .bor (.slot c.head.run.code.ltHi)
            (.slot c.head.run.code.test) ::
          .ite (.slot c.head.run.code.test) .skip (.br 1) ::
          c.head.run.code.store :: .block c.head.run.code.inner :: c.rest))
      c.head.fst c.out := by
  have htest := inp.testOut.testEq
  simp only [inp.below, ↓reduceIte] at htest
  exact
    inp.testOut.prefixEnds
      (Ends.seqs_cons
        (Reaches.ite_true (by simp [Flat.Operand.eval, htest, ← BitVec.toNat_inj, Width.w32])
          (Reaches.skip _))
        (Ends.seqs_cons inp.rStore inp.ends))

/-- High-word carry addition for incrementing a 64-bit counter split across two 32-bit words. -/
private theorem wide_inc_hi (i : Nat) :
    BitVec.ofNat Width.w32.bits (i / 2 ^ 32) +
        (if
            BitVec.ofNat Width.w32.bits (i % 2 ^ 32) + BitVec.ofNat Width.w32.bits 1 =
              BitVec.ofNat Width.w32.bits 0 then
          1
        else 0) =
      BitVec.ofNat Width.w32.bits ((i + 1) / 2 ^ 32) := by
  have h1 :
    BitVec.ofNat Width.w32.bits (i % 2 ^ 32) + BitVec.ofNat Width.w32.bits 1 =
      BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) := by
    rw [BitVec.ofNat_add_ofNat, ← BitVec.toNat_inj]
    simp [BitVec.toNat_ofNat, Width.w32]
  rw [h1]
  have h0 :
    (BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) = BitVec.ofNat Width.w32.bits 0) ↔
      (i + 1) % 2 ^ 32 = 0 := by
    simp only [Width.w32]
    exact ofNat_eq_iff ((i + 1) % 2 ^ 32) 0 (Nat.mod_lt _ (by decide)) (by decide)
  simp only [h0]
  have hdiv : (i + 1) / 2 ^ 32 = i / 2 ^ 32 + if (i + 1) % 2 ^ 32 = 0 then 1 else 0 := by
    have := Nat.div_add_mod i (2 ^ 32)
    have := Nat.div_add_mod (i + 1) (2 ^ 32)
    have : i % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have : (i + 1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    by_cases h : (i + 1) % 2 ^ 32 = 0 <;> simp [h] <;> omega
  by_cases h : (i + 1) % 2 ^ 32 = 0
  · simp only [h, ↓reduceIte, hdiv]
    rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp [Width.w32, Nat.mod_add_mod]
  · simp [hdiv, h]

/-- Context for advancing a wide loop after its body finishes. This is data. -/
private structure WideAdvanceCtx where
  /-- wide loop head state -/
  head : WideHeadState
  /-- remaining iterations after this one -/
  rem : Nat
  /-- Core state after the body -/
  stBody : State
  /-- Flat state after head comparison -/
  fstTest : Flat.State Width.w32.bits
  /-- Flat state after counter store -/
  fstStore : Flat.State Width.w32.bits
  /-- Flat state after the body -/
  fstBody : Flat.State Width.w32.bits
  /-- checked type of the body -/
  tyBody : Option Ty

/-- Proof obligations for advancing a wide loop to the next iteration after its body finishes. This
is proof-only evidence. -/
private structure WideAdvanceIn (c : WideAdvanceCtx) : Prop where
  /-- counter is below the upper bound -/
  below : c.head.idx < c.head.run.upper
  /-- remaining iterations equal `c.rem + 1` -/
  count : c.head.run.upper - c.head.idx = c.rem + 1
  /-- head comparison produced `c.fstTest` -/
  testOut : WideTestOut c.head.run c.head.idx c.head.fst c.fstTest
  /-- counter store reached `c.fstStore` -/
  store : Reaches c.head.run.run.flat c.head.run.code.store c.fstTest c.fstStore
  /-- body entry invariant holds at `c.fstStore` -/
  entered : c.head.run.Entered c.head.idx c.head.st c.fstStore
  /-- `.block inner` reaches `c.fstBody` -/
  blockReach : Reaches c.head.run.run.flat (.block c.head.run.code.inner) c.fstStore c.fstBody
  /-- body kept outer cells -/
  keeps :
    Keeps c.head.run.run (c.head.run.code.bodyScope c.head.run.low.scope) c.head.run.code.inBody
      c.tyBody .none c.fstStore c.fstBody
  /-- body preserved `Inv` -/
  inv :
    Inv c.head.run.run (c.head.run.code.bodyScope c.head.run.low.scope) c.head.run.code.inBody
      c.stBody c.fstBody
  /-- remaining Core iterations evaluate to `c.head.run.out` -/
  iterate : Exp.iterate c.head.run.step c.rem (c.head.idx + 1) c.stBody.pop = some c.head.run.out
  /-- remaining visits are sound -/
  sound :
    ∀
      visit ∈
        Borrow.NoAlias.visitIterate c.head.run.visitStep c.head.run.step c.rem (c.head.idx + 1)
          c.stBody.pop,
      VisitOk .w32 c.head.run.run.core visit

/-- Outcome of incrementing the 64-bit `(cLo, cHi)` counter pair with carry. This is proof-only
evidence. -/
private structure WideIncOut (r : LoopRunWide) (i : Nat)
    (fstB fstNext : Flat.State Width.w32.bits) : Prop where
  /-- three increment instructions end with `br 0` at `fstNext` -/
  ends :
    Ends r.run.flat
      (seqs
        [.bin r.code.cLo .add (.slot r.code.cLo) (.imm 1),
          .bin r.code.carry .eq (.slot r.code.cLo) (.imm 0),
          .bin r.code.cHi .add (.slot r.code.cHi) (.slot r.code.carry), .br 0])
      fstB (.branch 0 fstNext)
  /-- only temporaries above `r.low.before` changed -/
  fresh : OnlyFresh r.low.before fstB fstNext
  /-- counter low slot holds `(i + 1) % 2 ^ 32` -/
  cLo : fstNext.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32)
  /-- counter high slot holds `(i + 1) / 2 ^ 32` -/
  cHi : fstNext.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits ((i + 1) / 2 ^ 32)
  /-- bound low slot is preserved -/
  bLo : fstNext.frame.slots r.code.bLo = fstB.frame.slots r.code.bLo
  /-- bound high slot is preserved -/
  bHi : fstNext.frame.slots r.code.bHi = fstB.frame.slots r.code.bHi

/-- Execute the three-instruction wide counter increment and prove `WideIncOut`. -/
private theorem wide_advance_inc {r : LoopRunWide} {i : Nat} {fstB : Flat.State Width.w32.bits}
    (hb : r.low.before.nextSlot ≤ r.code.afterHi.nextSlot)
    (cLo : fstB.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32))
    (cHi : fstB.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)) :
    ∃ fstNext, WideIncOut r i fstB fstNext := by
  let nextLo : Word Width.w32.bits := fstB.frame.slots r.code.cLo + BitVec.ofNat Width.w32.bits 1
  let carryVal : Word Width.w32.bits := if nextLo = BitVec.ofNat Width.w32.bits 0 then 1 else 0
  let nextHi : Word Width.w32.bits := fstB.frame.slots r.code.cHi + carryVal
  let f₁ : Flat.State Width.w32.bits := { fstB with frame := fstB.frame.set r.code.cLo nextLo }
  let f₂ : Flat.State Width.w32.bits := { f₁ with frame := f₁.frame.set r.code.carry carryVal }
  let f₃ : Flat.State Width.w32.bits := { f₂ with frame := f₂.frame.set r.code.cHi nextHi }
  have r₁ : Reaches r.run.flat (.bin r.code.cLo .add (.slot r.code.cLo) (.imm 1)) fstB f₁ :=
    Reaches.bin fstB r.code.cLo .add (.slot r.code.cLo) (.imm 1)
  have r₂ : Reaches r.run.flat (.bin r.code.carry .eq (.slot r.code.cLo) (.imm 0)) f₁ f₂ := by
    simpa only [f₂, f₁, carryVal, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots,
      ite_true] using Reaches.bin f₁ r.code.carry .eq (.slot r.code.cLo) (.imm 0)
  have hNeCarry : r.code.cHi ≠ r.code.carry :=
    show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 8 by omega
  have hNeLo : r.code.cHi ≠ r.code.cLo :=
    show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot by omega
  have r₃ :
    Reaches r.run.flat (.bin r.code.cHi .add (.slot r.code.cHi) (.slot r.code.carry)) f₂ f₃ := by
    simpa only [f₃, f₂, f₁, nextHi, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots, hNeCarry,
      hNeLo, ite_false, ite_true] using
      Reaches.bin f₂ r.code.cHi .add (.slot r.code.cHi) (.slot r.code.carry)
  have onlyF : OnlyFresh r.low.before fstB f₃ :=
    ((OnlyFresh.set (show r.low.before.nextSlot ≤ r.code.afterHi.nextSlot by omega) nextLo).trans
          (OnlyFresh.set (fst := f₁)
            (show r.low.before.nextSlot ≤ r.code.afterHi.nextSlot + 8 by omega) carryVal)).trans
      (OnlyFresh.set (fst := f₂) (show r.low.before.nextSlot ≤ r.code.afterHi.nextSlot + 1 by omega)
        nextHi)
  have hNextLo : f₃.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) := by
    have h : nextLo = BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) := by
      simp [nextLo, cLo, BitVec.ofNat_add_ofNat]
      rw [← BitVec.toNat_inj]
      simp [BitVec.toNat_ofNat, Width.w32]
    simp [f₃, f₂, f₁, Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi, LoopCodeWide.carry, h]
  have hNextHi : f₃.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits ((i + 1) / 2 ^ 32) := by
    simp only [f₃, Frame.set_slots, ↓reduceIte, nextHi, carryVal, nextLo, cHi, cLo]
    exact wide_inc_hi i
  refine
    ⟨f₃, Ends.seqs_cons r₁ (Ends.seqs_cons r₂ (Ends.seqs_cons r₃ (Ends.br _ 0))), onlyF, hNextLo,
      hNextHi, ?_, ?_⟩
  · simp [f₃, f₂, f₁, Frame.set_slots, LoopCodeWide.bLo, LoopCodeWide.cHi, LoopCodeWide.carry,
      LoopCodeWide.cLo]
  · simp [f₃, f₂, f₁, Frame.set_slots, LoopCodeWide.bHi, LoopCodeWide.cHi, LoopCodeWide.carry,
      LoopCodeWide.cLo]

/-- When a wide loop body falls through or continues, incrementing `(cLo, cHi)` with carry and
branching back establishes `LoopRunWide.Head (c.head.idx + 1)`. -/
private theorem LoopRunWide.Head.advance {c : WideAdvanceCtx} (ok : c.head.run.Ok)
    (head : c.head.run.Head c.head.idx c.head.st c.head.fst) (adv : WideAdvanceIn c) :
    ∃ st' fst',
      Ends c.head.run.run.flat c.head.run.code.iteration c.head.fst (.branch 0 fst') ∧
        c.head.run.Head (c.head.idx + 1) st' fst' := by
  have left :=
    LoopRunWide.Entered.leave (c := ⟨c.head, c.stBody, c.fstStore, c.fstBody, c.tyBody⟩)
      ⟨ok, head, adv.entered, adv.keeps, adv.inv⟩
  obtain ⟨f₃, inc⟩ := wide_advance_inc ok.grows.1.slots left.cLo left.cHi
  have hn : c.head.run.upper - (c.head.idx + 1) = c.rem := by
    have := adv.count
    omega
  refine
    ⟨c.stBody.pop, f₃,
      LoopRunWide.Head.prefix (c := ⟨c.head, c.fstTest, c.fstStore, _, .branch 0 f₃⟩)
        ⟨adv.below, adv.testOut, adv.store, Ends.seq_normal adv.blockReach inc.ends⟩,
      ⟨inc.fresh.inv left.inv, left.keeps.then inc.fresh.keeps, inc.cLo, inc.cHi,
        inc.bLo.trans left.bLo, inc.bHi.trans left.bHi⟩,
      ?_, by
      rw [hn]
      exact adv.iterate, fun v m => adv.sound v (by rwa [hn] at m)⟩
  have := ok.upper
  have := adv.below
  omega

/-- Context for dispatching a finished wide loop body execution. This is data. -/
private structure WideBodyFinishCtx where
  /-- wide loop head state -/
  head : WideHeadState
  /-- remaining iterations after this one -/
  rem : Nat
  /-- Flat state after head comparison -/
  fstTest : Flat.State Width.w32.bits
  /-- Flat state after counter store -/
  fstStore : Flat.State Width.w32.bits
  /-- checked type of the body -/
  tyBody : Option Ty
  /-- Core outcome of the body -/
  outBody : Core.Outcome
  /-- fuel used to run the body -/
  fuel : Nat

/-- Proof obligations for dispatching a finished wide loop body execution. This is proof-only
evidence. -/
private structure WideBodyFinishIn (c : WideBodyFinishCtx) : Prop where
  /-- wide loop run invariants hold -/
  ok : c.head.run.Ok
  /-- loop head invariant holds -/
  headOk : c.head.run.Head c.head.idx c.head.st c.head.fst
  /-- counter is below the upper bound -/
  below : c.head.idx < c.head.run.upper
  /-- remaining iterations equal `c.rem + 1` -/
  count : c.head.run.upper - c.head.idx = c.rem + 1
  /-- head comparison output -/
  testOut : WideTestOut c.head.run c.head.idx c.head.fst c.fstTest
  /-- counter store reaches `c.fstStore` -/
  rStore : Reaches c.head.run.run.flat c.head.run.code.store c.fstTest c.fstStore
  /-- body entry invariant holds at `c.fstStore` -/
  entered : c.head.run.Entered c.head.idx c.head.st c.fstStore
  /-- body simulation finished -/
  finish :
    Finish c.head.run.run (c.head.run.code.bodyScope c.head.run.low.scope) c.head.run.code.inBody
      c.tyBody .none c.fstStore c.outBody
      (Flat.exec c.head.run.run.flat c.fuel c.head.run.code.inner c.fstStore)
  /-- Core iteration continues from `c.outBody.pop` -/
  iterate :
    (match some c.outBody.pop with
      | some { signal := .normal _, state := st' } =>
        Exp.iterate c.head.run.step c.rem (c.head.idx + 1) st'
      | some { signal := .cont, state := st' } =>
        Exp.iterate c.head.run.step c.rem (c.head.idx + 1) st'
      | some { signal := .brk, state := st' } => some { signal := .normal .unit, state := st' }
      | some { signal := .ret v, state := st' } => some { signal := .ret v, state := st' }
      | none => none) =
      some c.head.run.out
  /-- remaining visits after this body are sound -/
  sound :
    ∀ visit,
      visit ∈
          (match some c.outBody.pop with
          | some { signal := .normal _, state := st' } =>
            Borrow.NoAlias.visitIterate c.head.run.visitStep c.head.run.step c.rem (c.head.idx + 1)
              st'
          | some { signal := .cont, state := st' } =>
            Borrow.NoAlias.visitIterate c.head.run.visitStep c.head.run.step c.rem (c.head.idx + 1)
              st'
          | _ => []) →
        VisitOk .w32 c.head.run.run.core visit

/-- Return branch of `LoopRunWide.Head.dispatchBody`. -/
private theorem LoopRunWide.Head.dispatchBody_ret {c : WideBodyFinishCtx}
    {vals : List (Word Width.w32.bits)} {fstB : Flat.State Width.w32.bits}
    (inp : WideBodyFinishIn c)
    (exec :
      Flat.exec c.head.run.run.flat c.fuel c.head.run.code.inner c.fstStore = .ret vals fstB) :
    ∃ o, LoopStop c.head.run.run.flat c.head.run.code.iteration c.head.run.done c.head.fst o := by
  have finish := inp.finish
  have iterate := inp.iterate
  rw [exec] at finish
  cases hOut : c.outBody with
  | mk signal stB =>
    rw [hOut] at finish iterate
    simp only [Outcome.pop] at iterate
    obtain ⟨v, rRet⟩ := finish
    have hSig : signal = .ret v := rRet.1
    rw [hSig] at iterate
    simp at iterate
    refine
      ⟨.ret vals fstB,
        LoopRunWide.Head.prefix (c := ⟨c.head, c.fstTest, c.fstStore, _, .ret vals fstB⟩)
          ⟨inp.below, inp.testOut, inp.rStore,
            Ends.seqs_stop (Ends.block ⟨by simp, c.fuel, exec⟩) (by simp)⟩,
        by simp, ?_⟩
    simp only [LoopRunWide.done, blockExit, loopExit, ← iterate]
    exact
      ⟨v, rfl, rRet.2.1,
        (Inv.pop (nv := c.head.run.code.counterVar)
              (inv_withLoop (c :=
                ⟨c.head.run.run, c.head.run.code.bodyScope c.head.run.low.scope,
                  c.head.run.code.inBody, stB, fstB⟩)
                rRet.2.2 (c.head.run.low.scope.push c.head.run.code.counterVar).inLoop)).realloc
          inp.headOk.inv.allocated⟩

/-- Dispatch a finished wide loop body into either the next iteration or a `LoopStop`. -/
private theorem LoopRunWide.Head.dispatchBody {c : WideBodyFinishCtx} (inp : WideBodyFinishIn c) :
    (∃ st' fst',
        Ends c.head.run.run.flat c.head.run.code.iteration c.head.fst (.branch 0 fst') ∧
          c.head.run.Head (c.head.idx + 1) st' fst') ∨
      ∃ o, LoopStop c.head.run.run.flat c.head.run.code.iteration c.head.run.done c.head.fst o := by
  have finish := inp.finish
  have iterate := inp.iterate
  have sound := inp.sound
  generalize exec : Flat.exec c.head.run.run.flat c.fuel c.head.run.code.inner c.fstStore =
    flatOut at finish
  cases hOut : c.outBody with
  | mk signal stB =>
    rw [hOut] at finish iterate sound
    simp only [Outcome.pop] at iterate sound
    cases flatOut with
    | normal fstB =>
      obtain ⟨keeps, rest⟩ := finish
      cases signal with
      | normal
        v =>
        have blk : Reaches c.head.run.run.flat (.block c.head.run.code.inner) c.fstStore fstB :=
          (Ends.block ⟨by simp, c.fuel, exec⟩).2
        exact
          .inl
            (LoopRunWide.Head.advance (c :=
              ⟨c.head, c.rem, stB, c.fstTest, c.fstStore, fstB, c.tyBody⟩) inp.ok inp.headOk
              ⟨inp.below, inp.count, inp.testOut, inp.rStore, inp.entered, blk, keeps, rest.2.1,
                iterate, sound⟩)
      | _ => exact rest.elim
    | branch depth fstB =>
      obtain ⟨keeps, signalEq, inv⟩ := finish
      rcases signalEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp at iterate
        have left :=
          LoopRunWide.Entered.leave (c := ⟨c.head, stB, c.fstStore, fstB, c.tyBody⟩)
            ⟨inp.ok, inp.headOk, inp.entered, keeps, inv⟩
        refine
          .inr
            ⟨.branch 1 fstB,
              LoopRunWide.Head.prefix (c := ⟨c.head, c.fstTest, c.fstStore, _, .branch 1 fstB⟩)
                ⟨inp.below, inp.testOut, inp.rStore,
                  Ends.seqs_stop (Ends.block ⟨by simp, c.fuel, exec⟩) (by simp)⟩,
              by simp, ?_⟩
        simp only [LoopRunWide.done, blockExit, loopExit, ← iterate]
        exact
          finish_unit (c :=
            ⟨c.head.run.run, c.head.run.low.scope, c.head.run.low.before, stB.pop, c.head.run.fst,
              fstB, c.head.run.low.dest⟩)
            left.inv left.keeps inp.ok.dest
      · have blk : Reaches c.head.run.run.flat (.block c.head.run.code.inner) c.fstStore fstB :=
          (Ends.block ⟨by simp, c.fuel, exec⟩).2
        exact
          .inl
            (LoopRunWide.Head.advance (c :=
              ⟨c.head, c.rem, stB, c.fstTest, c.fstStore, fstB, c.tyBody⟩) inp.ok inp.headOk
              ⟨inp.below, inp.count, inp.testOut, inp.rStore, inp.entered, blk, keeps, inv, iterate,
                sound⟩)
    | ret vals fstB => exact .inr (LoopRunWide.Head.dispatchBody_ret inp exec)
    | stuck
    | outOfFuel => exact finish.elim

/-- One iteration of a wide `u64` loop either advances to `s.idx + 1` or stops with `LoopStop`. -/
private theorem LoopRunWide.Head.next {s : WideHeadState} (ok : s.run.Ok)
    (head : s.run.Head s.idx s.st s.fst) (below : s.idx < s.run.upper) :
    (∃ st' fst',
        Ends s.run.run.flat s.run.code.iteration s.fst (.branch 0 fst') ∧
          s.run.Head (s.idx + 1) st' fst') ∨
      ∃ o, LoopStop s.run.run.flat s.run.code.iteration s.run.done s.fst o := by
  obtain ⟨fstT, tOut⟩ := head.test ok
  obtain ⟨fstS, rStore, ent⟩ := head.enter ok below tOut
  obtain ⟨n, count⟩ : ∃ n, s.run.upper - s.idx = n + 1 := ⟨s.run.upper - s.idx - 1, by omega⟩
  have iterate := head.iterate
  have sound := head.sound
  simp only [count, Exp.iterate, LoopRunWide.step] at iterate
  simp only [count, Borrow.NoAlias.visitIterate, List.mem_append] at sound
  cases evalBody : s.run.body.eval s.run.run.core (s.st.push (.scalar .u64 s.idx)) with
  | none => simp [evalBody] at iterate
  | some outB =>
    obtain ⟨tyBody, typed⟩ := ok.typed
    obtain ⟨fuel, finish⟩ :=
      ok.sim s.run.run s.run.bodyLow (s.run.bodyChk tyBody) _ fstS outB
        ⟨ok.code.body, by simpa [ok.code.after, LoopRunWide.bodyLow] using ok.fits, by
          simpa [ok.code.after, LoopRunWide.bodyLow] using ok.workFits, typed, ok.borrowed,
          ok.bodyAgrees, ok.callees, ent.inv, fun v m => sound v (.inl m), fun _ _ => DestOk.none⟩
        evalBody
    simp only [evalBody, Option.map_some] at iterate
    simp only [LoopRunWide.step, evalBody, Option.map_some] at sound
    exact
      LoopRunWide.Head.dispatchBody (c := ⟨s, n, fstT, fstS, tyBody, outB, fuel⟩)
        ⟨ok, head, below, count, tOut, rStore, ent, finish, iterate, fun v m => sound v (.inr m)⟩

/-- From the head of a wide loop iteration, the Flat `loop` ends as the whole loop finishes. -/
private theorem LoopRunWide.Head.loop {r : LoopRunWide} {l : Nat} {st : State}
    {fst : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head l st fst) :
    ∃ o, Ends r.run.flat (.loop r.code.iteration) fst (loopExit o) ∧ r.done o :=
  Ends.loop (fun k f => ∃ s, r.Head (l + k) s f) r.done (r.upper - l)
    (fun k f _ ⟨s, head⟩ => by
      by_cases below : l + k < r.upper
      · rcases LoopRunWide.Head.next (s := ⟨r, l + k, s, f⟩) ok head below with
          ⟨s', f', ends, head'⟩ | ⟨o, stop⟩
        · exact
            .inl
              ⟨by omega, f', ends, s', by
                rw [← Nat.add_assoc]
                exact head'⟩
        · exact .inr ⟨o, stop.ends, stop.notContinue, stop.doneOk⟩
      · have hle : r.upper ≤ l + k := by omega
        obtain ⟨o, stop⟩ := LoopRunWide.Head.exit (s := ⟨r, l + k, s, f⟩) ok head hle
        exact .inr ⟨o, stop.ends, stop.notContinue, stop.doneOk⟩)
    0 fst (Nat.zero_le _) ⟨st, head⟩

/-! ## Top-level loop simulation -/

/-- Inputs for unpacking `atomOperand_word`. This is data. -/
private structure LoopAtomWordIn (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator state before `atomOperand` -/
  alloc : Alloc
  /-- allocator state after `atomOperand` -/
  after : Alloc
  /-- Core state -/
  st : State
  /-- Flat state before `atomOperand` -/
  fst : Flat.State width.bits
  /-- evaluated atom -/
  atom : Atom
  /-- lowered statement -/
  code : Flat.Stmt
  /-- resulting operand -/
  op : Flat.Operand
  /-- scalar type -/
  scalar : Scalar
  /-- scalar natural value -/
  valNat : Nat

/-- Named outcome of `atomOperand_word`. This is proof-only evidence. -/
private structure LoopAtomWordOut {width : Width} (inp : LoopAtomWordIn width)
    (fst' : Flat.State width.bits) : Prop where
  /-- code reaches `fst'` -/
  reach : Reaches inp.run.flat inp.code inp.fst fst'
  /-- only temporaries above `inp.alloc` changed -/
  fresh : OnlyFresh inp.alloc inp.fst fst'
  /-- operand evaluates to the scalar's machine word -/
  word : inp.op.eval fst'.frame = BitVec.ofNat width.bits (inp.scalar.word width inp.valNat)

/-- Unpack `atomOperand_word` into `LoopAtomWordOut`. -/
private theorem loopAtomOperand_word {width : Width} {inp : LoopAtomWordIn width}
    (inv : Inv inp.run inp.scope inp.alloc inp.st inp.fst)
    (h : atomOperand inp.scope inp.atom inp.alloc = .ok ((inp.code, inp.op), inp.after))
    (ev : inp.atom.eval width inp.st.cells = some (.scalar inp.scalar inp.valNat)) :
    ∃ fst', LoopAtomWordOut inp fst' := by
  obtain ⟨fuel, fst', hAtom⟩ := atomOperand_word inv h ev
  refine ⟨fst', ?_⟩
  revert hAtom
  simp only [and_imp]
  intro exec fresh word
  exact ⟨⟨fuel, exec⟩, fresh, word⟩

/-- Inputs for unpacking `atomWide_word` on 32-bit targets. This is data. -/
private structure LoopAtomWideIn where
  /-- enclosing function run -/
  run : Run .w32
  /-- current lowering scope -/
  scope : Scope
  /-- allocator state before `atomWide` -/
  alloc : Alloc
  /-- allocator state after `atomWide` -/
  after : Alloc
  /-- Core state -/
  st : State
  /-- Flat state before `atomWide` -/
  fst : Flat.State Width.w32.bits
  /-- evaluated atom -/
  atom : Atom
  /-- lowered statement -/
  code : Flat.Stmt
  /-- low 32-bit operand -/
  lo : Flat.Operand
  /-- high 32-bit operand -/
  hi : Flat.Operand
  /-- `u64` natural value -/
  valNat : Nat

/-- Named outcome of `atomWide_word` on 32-bit targets. This is proof-only evidence. -/
private structure LoopAtomWideOut (inp : LoopAtomWideIn) (fst' : Flat.State Width.w32.bits) :
    Prop where
  /-- code reaches `fst'` -/
  reach : Reaches inp.run.flat inp.code inp.fst fst'
  /-- only temporaries above `inp.alloc` changed -/
  fresh : OnlyFresh inp.alloc inp.fst fst'
  /-- low operand holds `inp.valNat % 2 ^ 32` -/
  lo : inp.lo.eval fst'.frame = BitVec.ofNat Width.w32.bits (inp.valNat % 2 ^ 32)
  /-- high operand holds `inp.valNat / 2 ^ 32` -/
  hi : inp.hi.eval fst'.frame = BitVec.ofNat Width.w32.bits (inp.valNat / 2 ^ 32)

/-- Unpack `atomWide_word` on 32-bit targets into `LoopAtomWideOut`. -/
private theorem loopAtomWide_word {inp : LoopAtomWideIn}
    (inv : Inv inp.run inp.scope inp.alloc inp.st inp.fst)
    (h : atomWide inp.scope inp.atom inp.alloc = .ok ((inp.code, inp.lo, inp.hi), inp.after))
    (ev : inp.atom.eval .w32 inp.st.cells = some (.scalar .u64 inp.valNat)) :
    ∃ fst', LoopAtomWideOut inp fst' := by
  have hwide : Width.w32.bytes < Scalar.bytes .w32 .u64 := by
    simp [Width.bytes, Width.w32, Scalar.bytes]
  obtain ⟨fst', hAtom⟩ := atomWide_word inv h ev hwide
  refine ⟨fst', ?_⟩
  revert hAtom
  simp only [and_imp]
  intro reach fresh loW hiW
  exact
    ⟨reach, fresh, by simpa [Width.bits, Width.w32] using loW, by
      simpa [Width.bits, Width.w32] using hiW⟩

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
  simp only [Borrow.borrowExp] at h'
  obtain ⟨_, h1⟩ := loopExBind_ok h'
  obtain ⟨_, h2⟩ := loopExBind_ok h1.2
  obtain ⟨r', h3⟩ := loopExBind_ok h2.2
  exact
    ⟨r',
      (Borrow.borrowExp_inLoop (chk.ctx.push (.scalar term.ty) .counter) true chk.ctx.callable
            chk.loans
            (chk.liveAfter ++
              Borrow.usedLevels chk.ctx (.loop term.ty term.lo term.hi term.limit term.body))
            term.body).trans
        h3.1⟩

/-- Inputs for simulating a loop after evaluating its bounds. This is data. -/
private structure LoopSimCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered loop -/
  low : Lowered
  /-- checked loop -/
  chk : Checked
  /-- loop term components -/
  term : LoopTerm
  /-- Core state before the loop -/
  st : State
  /-- Flat state before the loop -/
  fst : Flat.State width.bits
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
    Before s.run s.low s.chk (.loop s.term.ty s.term.lo s.term.hi s.term.limit s.term.body) s.st
      s.fst
  /-- checked type of the loop is `some .unit` -/
  tyUnit : s.chk.ty = some .unit
  /-- counter type is `usize` or `u64` -/
  counterTy : s.term.ty = .usize ∨ s.term.ty = .u64
  /-- body typechecks in the loop body context -/
  typedBody :
    ∃ tyBody,
      Check.typeOf ((s.chk.ctx.push (.scalar s.term.ty) .counter).withLoop true) s.term.body =
        .ok tyBody
  /-- lower bound evaluates to `s.loVal` -/
  loEval : s.term.lo.evalScalar width s.st.cells s.term.ty = some s.loVal
  /-- upper bound evaluates to `s.hiVal` -/
  hiEval : s.term.hi.evalScalar width s.st.cells s.term.ty = some s.hiVal
  /-- iteration count fits within `s.term.limit` -/
  within : s.hiVal - s.loVal ≤ s.term.limit
  /-- Core loop iteration yields `s.out` -/
  iterate :
    Exp.iterate
        (fun i st =>
          Option.map Outcome.pop (s.term.body.eval s.run.core (st.push (.scalar s.term.ty i))))
        (s.hiVal - s.loVal) s.loVal s.st.tick =
      some s.out

/-- Outcome of evaluating wide loop bounds and moving them into the counter/bound slots. This is
proof-only evidence. -/
private structure WideLoopInitOut (s : LoopSimCtx .w32) (c : LoopCodeWide)
    (fstInit : Flat.State Width.w32.bits) : Prop where
  /-- prefix code reaches `fstInit` from `s.fst` -/
  reach :
    Reaches s.run.flat
      (seqs
        [.tick 1, c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo,
          .mov c.cHi c.loHi])
      s.fst fstInit
  /-- only temporaries above `s.low.before` changed after the tick -/
  only : OnlyFresh s.low.before { s.fst with cost := s.fst.cost + 1 } fstInit
  /-- counter low slot holds `s.loVal % 2 ^ 32` -/
  cLo : fstInit.frame.slots c.cLo = BitVec.ofNat Width.w32.bits (s.loVal % 2 ^ 32)
  /-- counter high slot holds `s.loVal / 2 ^ 32` -/
  cHi : fstInit.frame.slots c.cHi = BitVec.ofNat Width.w32.bits (s.loVal / 2 ^ 32)
  /-- bound low slot holds `s.hiVal % 2 ^ 32` -/
  bLo : fstInit.frame.slots c.bLo = BitVec.ofNat Width.w32.bits (s.hiVal % 2 ^ 32)
  /-- bound high slot holds `s.hiVal / 2 ^ 32` -/
  bHi : fstInit.frame.slots c.bHi = BitVec.ofNat Width.w32.bits (s.hiVal / 2 ^ 32)

/-- Inputs for moving evaluated wide loop bounds into `(bLo, bHi, cLo, cHi)`. This is
proof-only evidence. -/
private structure WideMovesIn (s : LoopSimCtx .w32) (c : LoopCodeWide)
    (fst₁ fst₂ : Flat.State Width.w32.bits) : Prop where
  /-- lower-bound wide atom evaluation output -/
  wLo :
    LoopAtomWideOut
      ⟨s.run, s.low.scope, s.low.before, c.afterLo, s.st.tick,
        { s.fst with cost := s.fst.cost + 1 }, s.term.lo, c.loCode, c.loLo, c.loHi, s.loVal⟩
      fst₁
  /-- upper-bound wide atom evaluation output -/
  wHi :
    LoopAtomWideOut
      ⟨s.run, s.low.scope, c.afterLo, c.afterHi, s.st.tick, fst₁, s.term.hi, c.hiCode, c.hiLo,
        c.hiHi, s.hiVal⟩
      fst₂
  /-- lower-bound slot growth -/
  growsLo : s.low.before.nextSlot ≤ c.afterLo.nextSlot
  /-- upper-bound slot growth -/
  growsHi : c.afterLo.nextSlot ≤ c.afterHi.nextSlot
  /-- lower-bound operands lie below `c.afterLo.nextSlot` -/
  hlBelow : ∀ k ∈ operandSlots c.loLo ++ operandSlots c.loHi, k < c.afterLo.nextSlot
  /-- upper-bound operands lie below `c.afterHi.nextSlot` -/
  hbBelow : ∀ k ∈ operandSlots c.hiLo ++ operandSlots c.hiHi, k < c.afterHi.nextSlot

/-- Move evaluated wide loop bounds from `fst₂` into `(bLo, bHi, cLo, cHi)`. -/
private theorem loop_sim_wide_moves {s : LoopSimCtx .w32} {c : LoopCodeWide}
    {fst₁ fst₂ : Flat.State Width.w32.bits} (inp : WideMovesIn s c fst₁ fst₂) :
    ∃ fstInit, WideLoopInitOut s c fstInit := by
  let fst₃ : Flat.State Width.w32.bits :=
    { fst₂ with frame := fst₂.frame.set c.bLo (c.hiLo.eval fst₂.frame) }
  let fst₄ : Flat.State Width.w32.bits :=
    { fst₃ with frame := fst₃.frame.set c.bHi (c.hiHi.eval fst₃.frame) }
  let fst₅ : Flat.State Width.w32.bits :=
    { fst₄ with frame := fst₄.frame.set c.cLo (c.loLo.eval fst₄.frame) }
  let fst₆ : Flat.State Width.w32.bits :=
    { fst₅ with frame := fst₅.frame.set c.cHi (c.loHi.eval fst₅.frame) }
  have hGrowsLo := inp.growsLo
  have hGrowsHi := inp.growsHi
  have hHiFresh : OnlyFresh c.afterLo fst₁ fst₂ := inp.wHi.fresh
  have hloLo : c.loLo.eval fst₄.frame = BitVec.ofNat Width.w32.bits (s.loVal % 2 ^ 32) := by
    rw [(hHiFresh.trans
            ((OnlyFresh.set (n := c.afterHi.nextSlot + 2) (by omega) _).trans
              (OnlyFresh.set (n := c.afterHi.nextSlot + 3) (by omega) _))).operand
        (fun k hk => inp.hlBelow k (by simp [hk, operandSlots])),
      inp.wLo.lo]
  have hloHi : c.loHi.eval fst₅.frame = BitVec.ofNat Width.w32.bits (s.loVal / 2 ^ 32) := by
    rw [(hHiFresh.trans
            (((OnlyFresh.set (n := c.afterHi.nextSlot + 2) (by omega) _).trans
                  (OnlyFresh.set (n := c.afterHi.nextSlot + 3) (by omega) _)).trans
              (OnlyFresh.set (n := c.afterHi.nextSlot) (by omega) _))).operand
        (fun k hk => inp.hlBelow k (by simp [hk, operandSlots])),
      inp.wLo.hi]
  have only : OnlyFresh s.low.before { s.fst with cost := s.fst.cost + 1 } fst₆ :=
    (inp.wLo.fresh.trans (inp.wHi.fresh.mono hGrowsLo)).trans
      ((((OnlyFresh.set (show s.low.before.nextSlot ≤ c.afterHi.nextSlot + 2 by omega) _).trans
                (OnlyFresh.set (show s.low.before.nextSlot ≤ c.afterHi.nextSlot + 3 by omega)
                  _)).trans
            (OnlyFresh.set (show s.low.before.nextSlot ≤ c.afterHi.nextSlot by omega) _)).trans
        (OnlyFresh.set (show s.low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _))
  refine ⟨fst₆, ?_, only, ?_, ?_, ?_, ?_⟩
  · exact
      (Reaches.tick s.fst 1).seqs_cons
        (inp.wLo.reach.seqs_cons
          (inp.wHi.reach.seqs_cons
            ((Reaches.mov fst₂ c.bLo c.hiLo).seqs_cons
              ((Reaches.mov fst₃ c.bHi c.hiHi).seqs_cons
                ((Reaches.mov fst₄ c.cLo c.loLo).seqs_cons
                  ((Reaches.mov fst₅ c.cHi c.loHi).seqs_cons (Reaches.skip _)))))))
  · simp only [fst₆, fst₅, Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi,
      show c.afterHi.nextSlot ≠ c.afterHi.nextSlot + 1 by omega, ite_false]
    exact hloLo
  · simp only [fst₆, Frame.set_slots, ite_true]
    exact hloHi
  · simp only [fst₆, fst₅, fst₄, fst₃, Frame.set_slots, LoopCodeWide.bLo, LoopCodeWide.cHi,
      LoopCodeWide.cLo, LoopCodeWide.bHi,
      show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot + 1 by omega,
      show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot by omega,
      show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot + 3 by omega, ite_false, ite_true]
    exact inp.wHi.lo
  · simp only [fst₆, fst₅, fst₄, Frame.set_slots, LoopCodeWide.bHi, LoopCodeWide.cHi,
      LoopCodeWide.cLo, show c.afterHi.nextSlot + 3 ≠ c.afterHi.nextSlot + 1 by omega,
      show c.afterHi.nextSlot + 3 ≠ c.afterHi.nextSlot by omega, ite_false, ite_true]
    rw [(OnlyFresh.set (n := c.afterHi.nextSlot + 2) (by omega) _).operand
        (fun k hk => inp.hbBelow k (by simp [hk, operandSlots])),
      inp.wHi.hi]

/-- Evaluate the bounds of a wide `u64` loop and initialize `(cLo, cHi, bLo, bHi)`. -/
private theorem loop_sim_wide_init {s : LoopSimCtx .w32} {c : LoopCodeWide} (ready : LoopSimReady s)
    (codeOk : c.Ok s.low.scope s.term.lo s.term.hi s.term.body s.low) (hty : s.term.ty = .u64) :
    ∃ fstInit, WideLoopInitOut s c fstInit := by
  have loVal := Atom.evalScalar_eval ready.loEval
  have hiVal := Atom.evalScalar_eval ready.hiEval
  rw [hty] at loVal hiVal
  have invT := ready.before.inv.tick
  have growsLo := loopGrows_atomWide codeOk.lo
  have growsHi := loopGrows_atomWide codeOk.hi
  obtain ⟨fst₁, wLo⟩ :=
    loopAtomWide_word (inp :=
      ⟨s.run, s.low.scope, s.low.before, c.afterLo, s.st.tick,
        { s.fst with cost := s.fst.cost + 1 }, s.term.lo, c.loCode, c.loLo, c.loHi, s.loVal⟩)
      invT codeOk.lo loVal
  have invLo := (wLo.fresh.inv invT).realloc (ready.before.inv.allocated.grow growsLo)
  obtain ⟨fst₂, wHi⟩ :=
    loopAtomWide_word (inp :=
      ⟨s.run, s.low.scope, c.afterLo, c.afterHi, s.st.tick, fst₁, s.term.hi, c.hiCode, c.hiLo,
        c.hiHi, s.hiVal⟩)
      invLo codeOk.hi hiVal
  exact
    loop_sim_wide_moves
      ⟨wLo, wHi, growsLo.slots, growsHi.slots, atomWide_below ready.before.inv loVal codeOk.lo,
        atomWide_below invLo hiVal codeOk.hi⟩

/-- Simulate a wide `u64` loop on a 32-bit target. -/
private theorem loop_sim_wide {s : LoopSimCtx .w32} (ready : LoopSimReady s)
    (hty : s.term.ty = .u64) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  have loVal := Atom.evalScalar_eval ready.loEval
  have hiVal := Atom.evalScalar_eval ready.hiEval
  rw [hty] at loVal hiVal
  obtain ⟨c, codeOk⟩ := lowered_loop_wide ready.before.inv.scopeWidth hty ready.before.lowered
  obtain ⟨fst₆, init⟩ := loop_sim_wide_init ready codeOk hty
  have small :
    ∀ {a : Atom} {x : Nat}, a.eval .w32 s.st.cells = some (.scalar .u64 x) → x < 2 ^ 64 := fun ha =>
    by simpa [Scalar.size] using ready.before.inv.atom_lt ha
  let r : LoopRunWide :=
    ⟨s.run, s.low, s.chk, c, s.term.lo, s.term.hi, s.term.limit, s.term.body, s.fst, s.out, s.hiVal⟩
  have ok : r.Ok :=
    { code := codeOk, sim := ready.sim, fits := ready.before.fits, workFits := ready.before.workFits
      typed := by
        have htb := ready.typedBody
        rw [hty] at htb
        exact htb
      borrowed := by
        have hbb := loop_borrowed_body ready.before.borrowed
        rw [hty] at hbb
        exact hbb
      agrees := ready.before.agrees, dest := ready.before.dest .unit ready.tyUnit
      callees :=
        ready.before.callees.mono
          ⟨fun x hx => by simpa [callSites] using hx, fun x hx => by simpa [externSites] using hx,
            fun x hx => by simpa [syscallSites] using hx⟩
      upper := small hiVal }
  obtain ⟨o, ends, done⟩ :=
    LoopRunWide.Head.loop ok
      { inv := init.only.inv ready.before.inv.tick, small := small loVal,
        iterate := by simpa [r, LoopRunWide.step, hty] using ready.iterate,
        keeps := Keeps.tick.then init.only.keeps, cLo := init.cLo, cHi := init.cHi, bLo := init.bLo,
        bHi := init.bHi
        sound := fun visit mem =>
          ready.before.sound visit
            (by
              rw [Borrow.NoAlias.visits.eq_def]
              have hLo := ready.loEval
              have hHi := ready.hiEval
              rw [hty] at hLo hHi
              simp only [hty, ready.before.inv.runOk.coreWidth, hLo, hHi, ready.within, ite_true]
              exact List.mem_cons_of_mem _ mem) }
  obtain ⟨fueled, fuel, exec⟩ :=
    Ends.seqs_append init.reach (ys := [.block (.loop c.iteration)]) (Ends.block ends) (by simp)
  simp only [List.cons_append, List.nil_append] at exec
  refine ⟨fuel, ?_⟩
  rw [codeOk.code, exec, ready.tyUnit]
  exact done

/-- Outcome of evaluating narrow loop bounds and moving them into the counter/bound slots. This is
proof-only evidence. -/
private structure NarrowLoopInitOut {width : Width} (s : LoopSimCtx width) (c : LoopCode)
    (fstInit : Flat.State width.bits) : Prop where
  /-- prefix code reaches `fstInit` from `s.fst` -/
  reach :
    Reaches s.run.flat
      (seqs [.tick 1, c.loCode, c.hiCode, .mov c.bound c.hiOp, .mov c.counter c.loOp]) s.fst fstInit
  /-- only temporaries above `s.low.before` changed after the tick -/
  only : OnlyFresh s.low.before { s.fst with cost := s.fst.cost + 1 } fstInit
  /-- counter slot holds `s.loVal` -/
  counter : fstInit.frame.slots c.counter = BitVec.ofNat width.bits s.loVal
  /-- bound slot holds `s.hiVal` -/
  bound : fstInit.frame.slots c.bound = BitVec.ofNat width.bits s.hiVal

/-- Evaluate the bounds of a single-word loop and initialize `(counter, bound)`. -/
private theorem loop_sim_narrow_init {width : Width} {s : LoopSimCtx width} {c : LoopCode}
    (ready : LoopSimReady s)
    (codeOk : c.Ok s.low.scope s.term.ty s.term.lo s.term.hi s.term.body s.low) :
    ∃ fstInit, NarrowLoopInitOut s c fstInit := by
  have loVal := Atom.evalScalar_eval ready.loEval
  have hiVal := Atom.evalScalar_eval ready.hiEval
  have invT := ready.before.inv.tick
  have growsLo := loopGrows_atomOperand codeOk.lo
  have growsHi := loopGrows_atomOperand codeOk.hi
  have hGrowsHi := growsHi.slots
  obtain ⟨fst₁, wLo⟩ :=
    loopAtomOperand_word (inp :=
      ⟨s.run, s.low.scope, s.low.before, c.afterLo, s.st.tick,
        { s.fst with cost := s.fst.cost + 1 }, s.term.lo, c.loCode, c.loOp, s.term.ty, s.loVal⟩)
      invT codeOk.lo loVal
  obtain ⟨fst₂, wHi⟩ :=
    loopAtomOperand_word (inp :=
      ⟨s.run, s.low.scope, c.afterLo, c.afterHi, s.st.tick, fst₁, s.term.hi, c.hiCode, c.hiOp,
        s.term.ty, s.hiVal⟩)
      ((wLo.fresh.inv invT).realloc (ready.before.inv.allocated.grow growsLo)) codeOk.hi hiVal
  have notI32 : s.term.ty ≠ .i32 := by rcases ready.counterTy with h | h <;> simp [h]
  have loWord := wLo.word
  have hiWord := wHi.word
  rw [Scalar.word_of_ne width notI32] at loWord hiWord
  let fst₃ : Flat.State width.bits :=
    { fst₂ with frame := fst₂.frame.set c.bound (c.hiOp.eval fst₂.frame) }
  let fst₄ : Flat.State width.bits :=
    { fst₃ with frame := fst₃.frame.set c.counter (c.loOp.eval fst₃.frame) }
  have hHiFresh : OnlyFresh c.afterLo fst₁ fst₂ := wHi.fresh
  have loKept : c.loOp.eval fst₃.frame = BitVec.ofNat width.bits s.loVal := by
    rw [← loWord,
      (hHiFresh.trans (OnlyFresh.set (n := c.afterHi.nextSlot + 1) (by omega) _)).operand
        fun k hk => by
        have hLo' :
          atomOperand s.low.scope s.term.lo s.low.before =
            .ok ((c.loCode, .slot k), c.afterLo) := by
          rw [← hk]
          exact codeOk.lo
        exact atomOperand_below ready.before.inv hLo']
  have fresh : s.low.before.nextSlot ≤ c.afterHi.nextSlot := (growsLo.trans growsHi).slots
  have only : OnlyFresh s.low.before { s.fst with cost := s.fst.cost + 1 } fst₄ :=
    (wLo.fresh.trans (wHi.fresh.mono growsLo.slots)).trans
      ((OnlyFresh.set (show s.low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
        (OnlyFresh.set fresh _))
  refine ⟨fst₄, ?_, only, ?_, ?_⟩
  · exact
      (Reaches.tick s.fst 1).seqs_cons
        (wLo.reach.seqs_cons
          (wHi.reach.seqs_cons
            ((Reaches.mov fst₂ c.bound c.hiOp).seqs_cons
              ((Reaches.mov fst₃ c.counter c.loOp).seqs_cons (Reaches.skip _)))))
  · simp [fst₄, loKept]
  · simp [fst₄, fst₃, hiWord]

/-- Simulate a word-sized loop whose counter fits in a single machine word. -/
private theorem loop_sim_narrow {width : Width} {s : LoopSimCtx width} (ready : LoopSimReady s)
    (hwide : ¬width.bytes < s.term.ty.bytes width) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  have loVal := Atom.evalScalar_eval ready.loEval
  have hiVal := Atom.evalScalar_eval ready.hiEval
  have hnw : ¬s.low.scope.width.bytes < s.term.ty.bytes s.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hwide
  obtain ⟨c, codeOk⟩ := lowered_loop hnw ready.before.lowered
  obtain ⟨fst₄, init⟩ := loop_sim_narrow_init ready codeOk
  have notI32 : s.term.ty ≠ .i32 := by rcases ready.counterTy with h | h <;> simp [h]
  have counterSize : s.term.ty.size width = 2 ^ width.bits := by
    have hnb : s.term.ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hwide
    rcases width.valid with hw | hw <;> rcases ready.counterTy with h | h <;>
      simp [h, Scalar.bytes, Scalar.size, Width.bytes, hw] at hnb ⊢
  have small :=
    fun {a : Atom} {x : Nat} (h : a.eval width s.st.cells = some (.scalar s.term.ty x)) =>
    Nat.lt_of_lt_of_le (ready.before.inv.atom_lt h) (Nat.le_of_eq counterSize)
  let r : LoopRun width :=
    ⟨s.run, s.low, s.chk, c, s.term.ty, s.term.lo, s.term.hi, s.term.limit, s.term.body, s.fst,
      s.out, s.hiVal⟩
  have ok : r.Ok :=
    { code := codeOk, sim := ready.sim, fits := ready.before.fits, workFits := ready.before.workFits
      typed := ready.typedBody, borrowed := loop_borrowed_body ready.before.borrowed
      agrees := ready.before.agrees, dest := ready.before.dest .unit ready.tyUnit
      callees :=
        ready.before.callees.mono
          ⟨fun x h => by simpa [callSites] using h, fun x h => by simpa [externSites] using h,
            fun x h => by simpa [syscallSites] using h⟩
      scopeWidth := ready.before.inv.scopeWidth, notI32, upper := small hiVal, counterSize }
  obtain ⟨o, ends, done⟩ :=
    LoopRun.Head.loop (l := s.loVal) ok
      { inv := init.only.inv ready.before.inv.tick, small := small loVal, iterate := ready.iterate,
        keeps := Keeps.tick.then init.only.keeps, counter := init.counter, bound := init.bound
        sound := fun visit mem =>
          ready.before.sound visit
            (by
              rw [Borrow.NoAlias.visits.eq_def]
              simp only [ready.before.inv.runOk.coreWidth, ready.loEval, ready.hiEval, ready.within,
                ite_true]
              exact List.mem_cons_of_mem _ mem) }
  obtain ⟨fueled, fuel, exec⟩ :=
    Ends.seqs_append init.reach (ys := [.block (.loop c.iteration)]) (Ends.block ends) (by simp)
  simp only [List.cons_append, List.nil_append] at exec
  refine ⟨fuel, ?_⟩
  rw [codeOk.code, exec, ready.tyUnit]
  exact done

/-- A loop simulates when its body does: after the bounds' code, `LoopRun.Head.loop` runs the
Flat `loop` against `Exp.iterate`. -/
public theorem loop_sim (width : Width) {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (sim : ExpSim width body) : ExpSim width (.loop ty lo hi limit body) := by
  intro run low chk st fst out before eval
  have hTyped := typed_loop before.typed
  have coreWidth := before.inv.runOk.coreWidth
  simp only [Exp.eval, coreWidth] at eval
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
            ⟨run, low, chk, ⟨ty, lo, hi, limit, body⟩, st, fst, out, l, h⟩
          have ready : LoopSimReady ctx :=
            ⟨sim, before, hTyped.1, hTyped.2.1, hTyped.2.2, loEval, hiEval, within, eval⟩
          by_cases hwide : width.bytes < ty.bytes width
          · have hw32 : width = .w32 ∧ ty = .u64 := by
              rcases width.valid with hw | hw
              · have w32 : width = .w32 := by
                  cases width
                  simp at hw
                  subst hw
                  rfl
                rcases hTyped.2.1 with rfl | rfl
                · simp [Scalar.bytes, w32] at hwide
                · exact ⟨w32, rfl⟩
              · exfalso
                rcases hTyped.2.1 with rfl | rfl <;> simp [Scalar.bytes, Width.bytes, hw] at hwide
            obtain ⟨rfl, rfl⟩ := hw32
            exact loop_sim_wide ready rfl
          · exact loop_sim_narrow ready hwide
      · simp at eval

end Millipede.Lower.Sim
