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
@[expose] public def LoopCode.afterSlots (c : LoopCode) : Alloc :=
  { c.afterHi with nextSlot := c.afterHi.nextSlot + 3 }

/-- The body of the Flat `loop` of a lowered loop. -/
@[expose] public def LoopCode.iteration (c : LoopCode) : Flat.Stmt :=
  seqs
    [.bin c.test .ult (.slot c.counter) (.slot c.bound), .ite (.slot c.test) .skip (.br 1), c.store,
      .block c.inner, .bin c.counter .add (.slot c.counter) (.imm 1), .br 0]

/-- The counter variable of the body's scope. -/
@[expose] public def LoopCode.counterVar (c : LoopCode) (ty : Scalar) : Var :=
  ⟨.scalar ty, c.home, false⟩

/-- The scope the body is lowered in. -/
@[expose] public def LoopCode.bodyScope (c : LoopCode) (scope : Scope) (ty : Scalar) : Scope :=
  { scope.push (c.counterVar ty) with inLoop := true }

/-- The counter lives in its slot, or in the data block when the body borrows it, where `store`
writes it. This is proof-only evidence. -/
@[expose] public def CounterHome (width : Width) (ty : Scalar) (borrowed : Bool) (c : LoopCode) : Prop :=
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
public structure LoopCode.Ok (scope : Scope) (ty : Scalar) (lo hi : Atom) (body : Exp) (low : Lowered)
    (c : LoopCode) : Prop where
  /-- the counter fits in one word -/
  notWide : ¬ (scope.width.bytes < ty.bytes scope.width)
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

/-- How `lower` lowers a loop whose counter fits in one word. -/
private theorem lowered_loop {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {low : Lowered}
    (hnw : ¬ (low.scope.width.bytes < ty.bytes low.scope.width))
    (h :
      lowerExp low.scope (.loop ty lo hi limit body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
  obtain
    ⟨⟨loCode, loOp⟩, afterLo, loOk, ⟨hiCode, hiOp⟩, afterHi, hiOk, _, _, ⟨rfl, rfl⟩, _, _,
      ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rest⟩ :=
    by simpa only [lowerExp_loop, hnw, ↓reduceIte, M.bind_ok, freshSlot_ok] using h
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  cases hb : borrowsAt 0 body <;>
    simp only [hb, Bool.false_eq_true, ite_false, ite_true, M.bind_ok, M.pure_ok,
      freshSlot_ok] at inner
  · obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk, codeEq, rfl⟩ := inner
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk, hiOk, by
        simp [CounterHome, LoopCode.afterSlots, hb], innerOk, after, codeEq.symm⟩
  · obtain
      ⟨off, _, offOk, _, _, ⟨rfl, rfl⟩, w, _, wOk, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk,
        codeEq, rfl⟩ :=
      inner
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk, hiOk, by
        simp only [CounterHome, hb, ite_true];
        exact ⟨off, _, _, w, offOk, rfl, rfl, wBytes, rfl, rfl⟩, innerOk, after, codeEq.symm⟩

/-! ## The loop's checks -/

/-- How the type checker sees a loop: its type is `Unit`, its counter is a `usize` or a word, and
its body has a type in the context with the counter bound and `inLoop` set. -/
public theorem typed_loop {ctx : Check.Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    {t : Option Ty} (h : Check.typeOf ctx (.loop ty lo hi limit body) = .ok t) :
    t = some .unit ∧
      (ty = .usize ∨ ty = .u64) ∧
      ∃ tyBody,
        Check.typeOf ((ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody := by
  obtain ⟨-, -, -, -, rest⟩ := by simpa only [Check.typeOf, except_bind_ok] using h
  split at rest; rotate_left;
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  next counter =>
    obtain ⟨tyBody, typed, rest⟩ := by simpa only [except_bind_ok] using rest
    refine ⟨?_, by simpa only [Bool.or_eq_true, beq_iff_eq] using counter, tyBody, typed⟩
    cases tyBody with
    | none => exact (by simpa [pure, Except.pure] using rest.symm)
    | some _ =>
      dsimp only at rest; split at rest;
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
      · exact (by simpa [pure, Except.pure] using rest.symm)

/-! ## The body's scope -/

/-- `Inv` does not read whether the code is inside a loop. -/
public theorem Inv.withLoop {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) (b : Bool) :
    Inv run { scope with inLoop := b } alloc st fst :=
  { inv with
    allocated :=
      ⟨inv.allocated.slots, inv.allocated.hidden, inv.allocated.data, inv.allocated.top⟩ }

/-- New storage from a later allocation state is new from an earlier one. -/
public theorem FreshHome.mono {width : Width} {run : Run width} {a b c : Alloc} {nv : Var}
    (h : FreshHome run b c nv) (grows : Alloc.Grows a b) : FreshHome run a c nv :=
  ⟨grows.trans h.grows, h.fits, fun n hn =>
    ⟨Nat.le_trans grows.slots (h.slots n hn).1, (h.slots n hn).2⟩, fun off hh =>
    ⟨Nat.le_trans grows.top (h.bytes off hh).1, (h.bytes off hh).2⟩⟩

/-- What a term in the scope of one more variable leaves alone it leaves alone in the outer scope,
from an earlier allocation state below the variable's new storage. -/
public theorem Keeps.pop {width : Width} {run : Run width} {scope : Scope} {a b : Alloc} {nv : Var}
    {ty : Option Ty} {dest : Dest} {fst₀ fst : Flat.State width.bits}
    (h : Keeps run (scope.push nv) b ty dest fst₀ fst) (home : FreshHome run a b nv) :
    Keeps run scope a ty dest fst₀ fst
    where
  slots n below cells notDest :=
    h.slots n (Nat.lt_of_lt_of_le below home.grows.slots)
      (fun c hc hn => by
        rcases List.mem_cons.1 (cellsOf_push .. ▸ hc) with rfl | hc
        · have := (home.slots n hn).1; omega
        · exact cells c hc hn)
      notDest
  bytes addr lo hi cells _ :=
    h.bytes addr lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left home.grows.top _))
      (fun c hc t ht => by
        rcases List.mem_cons.1 (cellsOf_push .. ▸ hc) with rfl | hc
        · -- the variable's bytes lie above the outer top
          obtain ⟨off, hh, rfl⟩ := varCell_span ht
          have := (home.bytes _ hh).1; simp [Span.contains]; omega
        · exact cells c hc t ht)
      ‹_›

/-! ## A loop's value -/

/-- A destination of type `Unit` finishes with `()` once the code before kept what every term
keeps, because nothing needs writing. -/
public theorem finish_unit {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst fst' : Flat.State width.bits} {dest : Dest} (inv : Inv run scope alloc st fst')
    (keeps : Keeps run scope alloc none .none fst fst')
    (destOk : DestOk run scope alloc fst .unit dest) :
    Finish run scope alloc (some .unit) dest fst ⟨.normal .unit, st⟩ (.normal fst') := by
  refine ⟨keeps.weaken, ⟨.unit, rfl, fun _ => rfl⟩, inv, fun t cell ht hc => ?_⟩
  have fits := destOk.fits; cases ht
  cases dest <;> simp [destCell, destFits, Ty.isWord, Ty.isWide] at hc fits
  subst hc; exact ⟨[], rfl, rfl⟩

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
public def LoopRun.step {width : Width} (r : LoopRun width) (i : Nat) (s : State) : Option Core.Outcome :=
  (r.body.eval r.run.core (s.push (.scalar r.ty i))).map Outcome.pop

/-- The visits of one iteration of the loop, as `Borrow.NoAlias.visits` gives them. -/
@[expose] public def LoopRun.visitStep {width : Width} (r : LoopRun width) (i : Nat) (s : State) :
    List Borrow.NoAlias.Visit :=
  Borrow.NoAlias.visits r.run.core r.body (s.push (.scalar r.ty i))

/-- The checker's context of the body. -/
@[expose] public def LoopRun.bodyCtx {width : Width} (r : LoopRun width) : Check.Ctx :=
  (r.chk.ctx.push (.scalar r.ty) .counter).withLoop true

/-- How the body was checked. -/
public def LoopRun.bodyChk {width : Width} (r : LoopRun width) (tyBody : Option Ty) : Checked :=
  ⟨r.bodyCtx, tyBody, r.chk.loans, r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx r.exp⟩

/-- The scope of the body. -/
public abbrev LoopRun.bodyScope {width : Width} (r : LoopRun width) : Scope :=
  r.code.bodyScope r.low.scope r.ty

/-- How the body was lowered. -/
@[expose] public def LoopRun.bodyLow {width : Width} (r : LoopRun width) : Lowered :=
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
public structure LoopRun.At {width : Width} (r : LoopRun width) (scope : Scope) (alloc : Alloc) (i : Nat)
    (st : State) (fst : Flat.State width.bits) : Prop where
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
public def LoopRun.done {width : Width} (r : LoopRun width) (o : Flat.Outcome width.bits) : Prop :=
  Finish r.run r.low.scope r.low.before (some .unit) r.low.dest r.fst r.out (blockExit (loopExit o))

variable {width : Width} {r : LoopRun width} {i : Nat} {st : State}
  {fst fstS fstB : Flat.State width.bits}

/-- The body is lowered from an allocation state at or after the loop's three slots. -/
public theorem CounterHome.grows {width : Width} {ty : Scalar} {borrowed : Bool} {c : LoopCode}
    (h : CounterHome width ty borrowed c) : Alloc.Grows c.afterSlots c.inBody := by
  unfold CounterHome at h
  split at h
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -⟩ := h
    exact inBody ▸ (grows_allocData _ _ _ _ _ alloc).trans (Alloc.Grows.bump _ 1)
  · exact h.2.2 ▸ Alloc.Grows.refl _

/-- The three slots after the bounds' code are new, and the counter's home is allocated after
them. -/
public theorem LoopRun.Ok.grows (ok : r.Ok) :
    Alloc.Grows r.low.before r.code.afterHi ∧
      Alloc.Grows r.code.afterHi r.code.inBody ∧ Alloc.Grows r.code.inBody r.code.afterBody :=
  ⟨(grows_atomOperand _ _ _ _ _ ok.code.lo).trans (grows_atomOperand _ _ _ _ _ ok.code.hi),
    (Alloc.Grows.bump r.code.afterHi 3 : Alloc.Grows r.code.afterHi r.code.afterSlots).trans
      ok.code.home.grows,
    lowerExp_grows _ _ _ _ _ _ ok.code.body⟩

/-- The test of an iteration's head puts whether the counter is below the bound in the test's
slot, changing only that fresh slot. -/
public theorem LoopRun.Head.test (ok : r.Ok) (head : r.Head i st fst) :
    Reaches r.run.flat (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)) fst
      { fst with frame := (fst.frame.set r.code.test (if i < r.upper then 1 else 0)) } := by
  simpa only [Flat.BinOp.eval, Flat.Operand.eval, head.counter, head.bound, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt head.small, Nat.mod_eq_of_lt ok.upper] using
    Reaches.bin (ctx := r.run.flat) fst r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)

/-- An iteration whose counter has reached the bound leaves the loop by `br 1`, and the loop
finishes with `()` as Core's does. -/
public theorem LoopRun.Head.exit (ok : r.Ok) (head : r.Head i st fst) (reached : r.upper ≤ i) :
    ∃ o, Ends r.run.flat r.code.iteration fst o ∧ (∀ s, o ≠ .branch 0 s) ∧ r.done o := by
  have out := head.iterate; rw [show r.upper - i = 0 by omega] at out
  simp only [Exp.iterate, Option.some.injEq] at out
  have test := head.test ok; simp only [show ¬i < r.upper by omega, ite_false] at test
  have fresh : r.low.before.nextSlot ≤ r.code.test :=
    show _ ≤ r.code.afterHi.nextSlot + 2 by
      have := ok.grows.1.slots; omega
  exact
    ⟨.branch 1 _,
      Ends.seqs_cons test
        (Ends.seqs_stop (Ends.ite_false (by simp [Flat.Operand.eval]) (Ends.br _ 1)) (by simp)),
      by simp, by
      simpa [LoopRun.done, blockExit, loopExit, ← out] using
        finish_unit ((OnlyFresh.set fresh _).inv head.inv)
          (head.keeps.then (OnlyFresh.set fresh _).keeps) ok.dest⟩

/-! ## Entering an iteration -/

/-- A run's first visit is the term's own. -/
public theorem visits_self (ctx : Core.Ctx) (e : Exp) (st : State) :
    (⟨e, st⟩ : Borrow.NoAlias.Visit) ∈ Borrow.NoAlias.visits ctx e st := by
  cases e <;> simp [Borrow.NoAlias.visits]

/-- What holds once an iteration has bound its counter, in the state `fstS` before the body's
code, in the body's scope. -/
public abbrev LoopRun.Entered (r : LoopRun width) (i : Nat) (st : State) (fstS : Flat.State width.bits) :
    Prop :=
  r.At r.bodyScope r.code.inBody i (st.push (.scalar r.ty i)) fstS

/-- The counter's home is a `FreshHome` between the allocation state after the bounds and the
one the body is lowered from. -/
private theorem LoopRun.Ok.freshHome (ok : r.Ok) :
    FreshHome r.run r.code.afterHi r.code.inBody (r.code.counterVar r.ty) := by
  obtain ⟨-, grows, body⟩ := ok.grows; have fits := ok.fits; rw [ok.code.after] at fits
  have home := ok.code.home; unfold CounterHome at home
  refine ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => ?_⟩ <;> split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -, homeEq, -⟩ := home
    simp [varCell, LoopCode.counterVar, homeEq, Cell.slots] at hn
  · obtain ⟨homeEq, -, inBody⟩ := home
    have hnw : Ty.isWide width (.scalar r.ty) = false := by
      have := ok.code.notWide; rw [ok.scopeWidth] at this
      simp [Ty.isWide]; omega
    simp only [varCell, LoopCode.counterVar, homeEq] at hn
    rw [hnw] at hn
    simp only [Bool.false_eq_true, ↓reduceIte, Cell.slots, List.mem_singleton] at hn
    subst hn; rw [inBody]; exact ⟨Nat.le_refl _, by simp [LoopCode.afterSlots]⟩
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -, homeEq, -⟩ := home
    obtain ⟨le, top, -⟩ := allocData_ok alloc
    simp only [LoopCode.counterVar, homeEq, Home.frame.injEq, LoopCode.afterSlots] at h le top
    subst h; rw [inBody];
    exact
      ⟨le, by
        rw [top, ok.scopeWidth]; exact Nat.le_refl _⟩
  · obtain ⟨homeEq, -⟩ := home; simp only [LoopCode.counterVar, homeEq] at h; cases h

/-- The checker's context with one more variable describes the scope with it. -/
public theorem Agrees.push {scope : Scope} {ctx : Check.Ctx} (h : Agrees scope ctx) (ty : Ty) (home : Home)
    {writable : Bool} {binder : Check.Binder} (local_ : (binder == .local) = writable) :
    Agrees (scope.push ⟨ty, home, writable⟩) (ctx.push ty binder)
    where
  width := h.width
  vars := by simp [Scope.push, Check.Ctx.push, h.vars]
  inLoop := h.inLoop
  result := h.result
  resultClass := h.resultClass
  writable := by simp [Scope.push, Check.Ctx.push, h.writable, local_]

/-- Writing bytes from the top of the data block on keeps what every term keeps. -/
private theorem Keeps.writeAbove {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {addr : Nat} {data : List UInt8}
    (above : run.dataAddr + alloc.dataTop ≤ addr) :
    Keeps run scope alloc none .none fst { fst with mem := fst.mem.writeBytes addr data }
    where
  slots _ _ _ _ := rfl
  bytes a _ hi _ _ := by
    simp only [Memory.writeBytes];
    split <;>
      first
      | omega
      | rfl

/-- After the test of a head whose counter is below the bound, the code that stores the counter
binds the counter's cell. -/
public theorem LoopRun.Head.enter (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    ∃ fstS,
      Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS ∧
        r.Entered i st fstS := by
  have growsHi := ok.grows.1
  have fresh : r.low.before.nextSlot ≤ r.code.test :=
    show _ ≤ r.code.afterHi.nextSlot + 2 by
      have := growsHi.slots; omega
  have invT :=
    ((OnlyFresh.set fresh (1 : Word width.bits)).inv head.inv).realloc
      (head.inv.allocated.grow growsHi)
  have keepsT := head.keeps.then (OnlyFresh.set fresh (1 : Word width.bits)).keeps
  obtain ⟨n, hn⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
  have down :=
    ((Bool.and_eq_true _ _).mp
        (head.sound ⟨r.body, st.push (.scalar r.ty i)⟩
            (by
              simp only [hn, Borrow.NoAlias.visitIterate, List.mem_append];
              exact .inl (visits_self _ _ _))).1).1
  have home := ok.code.home; unfold CounterHome at home; split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, wBytes, homeEq, storeEq⟩ := home
    obtain ⟨offLe, -, tSlot⟩ := allocData_ok alloc
    have vc :
      varCell width r.run.dataAddr (r.code.counterVar r.ty) =
        ⟨.scalar r.ty, .mem (r.run.dataAddr + off), false⟩ := by
      simp [varCell, LoopCode.counterVar, homeEq]
    obtain ⟨apart, -, ends, -, writable, free⟩ :=
      ok.freshHome.span invT (s := ⟨r.run.dataAddr + off, (Ty.scalar r.ty).size width, false⟩)
        (by
          rw [vc]; rfl)
    have ends : r.run.dataAddr + off + r.ty.bytes width ≤ 2 ^ width.bits := ends
    have pos : 0 < r.ty.bytes width := by
      rcases width.valid with hbits | hbits <;> cases h : r.ty <;>
        simp [Scalar.bytes, Width.bytes, hbits]
    rw [ok.scopeWidth] at wBytes
    have tEq : a.nextSlot = r.code.afterHi.nextSlot + 3 := by
      rw [tSlot]; rfl
    have dataAddr : fst.frame.dataAddr = r.run.dataAddr := head.inv.dataAddr
    let bytes := Memory.natBytes i (r.ty.bytes width)
    let addr := BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + off)
    let fstF : Flat.State width.bits :=
      { fst with frame := (fst.frame.set r.code.test 1).set a.nextSlot addr }
    have counterF : fstF.frame.slots r.code.counter = BitVec.ofNat width.bits i := by
      simp [fstF, tEq, head.counter]
    have reachStore :=
      Reaches.store (ctx := r.run.flat) (st := fstF) (width := w) (base := .slot a.nextSlot)
        (offset := 0) (addr := r.run.dataAddr + off) (src := .slot r.code.counter)
        (effectiveAddr_ofNat (base := r.run.dataAddr + off) (by omega)
          (by
            simp [fstF, addr, Flat.Operand.eval, dataAddr,
              Nat.mod_eq_of_lt (show r.run.dataAddr + off < 2 ^ width.bits by omega)]))
        (wBytes ▸ writable)
    simp only [Memory.writeNat, Flat.Operand.eval, counterF, BitVec.toNat_ofNat, wBytes,
      Nat.mod_eq_of_lt head.small] at reachStore
    have := growsHi.top; have := growsHi.slots; simp only [LoopCode.afterSlots] at offLe
    have invS :=
      ((OnlyFresh.set (fst := { fst with frame := fst.frame.set r.code.test 1 }) (alloc :=
                r.code.afterHi) (show r.code.afterHi.nextSlot ≤ a.nextSlot by omega) addr).inv
            invT).writeApart
        (data := bytes) (addr := r.run.dataAddr + off)
        (fun c hc s hs => by
          rw [Span.disjoint_comm]; simp only [bytes, Memory.natBytes_length]; exact apart c hc s hs)
        (fun x lo hi =>
          .inl
            (free x
              (by
                simp only [bytes, Memory.natBytes_length] at hi;
                simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨lo, hi⟩)))
    have holds :
      Holds width (homeIn r.run r.low.scope)
        { fstF with mem := fst.mem.writeBytes (r.run.dataAddr + off) bytes }
        (varCell width r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      rw [vc];
      exact
        ⟨bytes, by simp [bytes, Ty.encodeIn, Ty.encode, ok.counterSize, head.small],
          readBytes_writeBytes_self fst.mem _ bytes⟩
    exact
      ⟨_,
        storeEq ▸
          (Reaches.frameAddr _ a.nextSlot off).seqs_cons
            (Reaches.seqs_cons reachStore (Reaches.skip _)),
        (invS.push ok.freshHome holds down).withLoop true,
        (keepsT.then
              (OnlyFresh.set (show r.low.before.nextSlot ≤ a.nextSlot by omega) addr).keeps).then
          (Keeps.writeAbove (data := bytes) (by omega)),
        counterF, by simp [tEq, head.bound]⟩
  · obtain ⟨homeEq, storeEq, -⟩ := home
    have hle : r.ty.bytes width ≤ width.bytes := by
      have := ok.code.notWide; rw [ok.scopeWidth] at this; omega
    have hnw : Ty.isWide width (.scalar r.ty) = false := by
      simp [Ty.isWide]; omega
    have holds :
      Holds width (homeIn r.run r.low.scope) { fst with frame := fst.frame.set r.code.test 1 }
        (varCell width r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      simp only [varCell, LoopCode.counterVar, homeEq, hnw, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [Ty.admits, ok.counterSize, head.small], i,
          by simp [wordOf, hle, Scalar.word_of_ne width ok.notI32], by simp [head.counter]⟩
    exact
      ⟨_, storeEq ▸ Reaches.skip _, (invT.push ok.freshHome holds down).withLoop true, keepsT, by
        simp [head.counter], by simp [head.bound]⟩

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
    body.2.withLoop (r.low.scope.push (r.code.counterVar r.ty)).inLoop
  have kept :
    ∀ n,
      r.code.afterHi.nextSlot ≤ n →
        n < r.code.inBody.nextSlot → fstB.frame.slots n = fstS.frame.slots n :=
    fun n le lt =>
    keeps.slots n lt
      (fun c hc hn => by
        rcases List.mem_cons.1 (cellsOf_push .. ▸ hc) with rfl | hc
        · exact
            .inr
              (by
                (dsimp only [varCell, LoopCode.counterVar]; split <;> (try split) <;> rfl))
        · have := (head.inv.allocated.slots n (List.mem_flatMap.2 ⟨c, hc, hn⟩)).1;
          have := growsHi.slots; omega)
      (by simp [destWrites])
  have slotsHi : r.code.afterHi.nextSlot + 3 ≤ r.code.inBody.nextSlot := ok.code.home.grows.slots
  refine
    ⟨inv.pop.realloc head.inv.allocated,
      ent.keeps.then (keeps.pop (ok.freshHome.mono growsHi)).weaken, by
      rw [kept _ (Nat.le_refl _) (by omega)]; exact ent.counter, by
      rw [kept _ (Nat.le_succ _) (show r.code.afterHi.nextSlot + 1 < _ by omega)]; exact ent.bound⟩

/-! ## One iteration -/

/-- The checker's context of the body describes the body's scope. -/
private theorem LoopRun.Ok.bodyAgrees (ok : r.Ok) : Agrees r.bodyScope r.bodyCtx :=
  let h := ok.agrees.push (.scalar r.ty) r.code.home (binder := .counter) (writable := false) rfl
  { h with inLoop := rfl }

/-- An iteration's prefix, from its head to the body's code: the test, the branch that does not
leave, and the store of the counter. -/
public theorem LoopRun.Head.prefix (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper)
    (store : Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS)
    {rest : List Flat.Stmt} {out : Flat.Outcome width.bits}
    (ends : Ends r.run.flat (seqs (.block r.code.inner :: rest)) fstS out) :
    Ends r.run.flat
      (seqs
        (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound) ::
          .ite (.slot r.code.test) .skip (.br 1) :: r.code.store :: .block r.code.inner :: rest))
      fst out := by
  have test := head.test ok; simp only [below, ite_true] at test
  exact
    Ends.seqs_cons test
      (Ends.seqs_cons
        (Reaches.ite_true
          (by simp [Flat.Operand.eval, ← BitVec.toNat_inj]; rcases width.valid with h | h <;> simp [h])
          (Reaches.skip _))
        (Ends.seqs_cons store ends))

/-- An iteration from a head whose counter is below the bound goes on to the next head when the
body falls through or continues, and ends the loop as Core's does on `break` or `return`. -/
public theorem LoopRun.Head.next (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    (∃ st' fst', Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧ r.Head (i + 1) st' fst') ∨
      ∃ o, Ends r.run.flat r.code.iteration fst o ∧ (∀ s, o ≠ .branch 0 s) ∧ r.done o := by
  obtain ⟨fstS, store, ent⟩ := head.enter ok below;
  obtain ⟨n, count⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
  have iterate := head.iterate; have sound := head.sound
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
    simp only [evalBody, Option.map_some, Outcome.pop] at iterate
    simp only [LoopRun.step, evalBody, Option.map_some, Outcome.pop] at sound
    replace finish :
      Finish r.run r.bodyScope r.code.inBody tyBody .none fstS outB
        (Flat.exec r.run.flat fuel r.code.inner fstS) :=
      finish
    generalize exec : Flat.exec r.run.flat fuel r.code.inner fstS = flatOut at finish
    obtain ⟨signal, stB⟩ := outB
    have goOn :
      ∀ fstB,
        Flat.exec r.run.flat fuel r.code.inner fstS ≠ .outOfFuel →
          blockExit (Flat.exec r.run.flat fuel r.code.inner fstS) = .normal fstB →
          Keeps r.run r.bodyScope r.code.inBody tyBody .none fstS fstB ∧
            Inv r.run r.bodyScope r.code.inBody stB fstB →
          Exp.iterate r.step n (i + 1) stB.pop = some r.out →
          (∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep r.step n (i + 1) stB.pop,
            VisitOk width r.run.core visit) →
          ∃ st' fst',
            Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧ r.Head (i + 1) st' fst' :=
      fun fstB fueled ends body iterate' sound' => by
      have left := ent.leave ok head body
      let next : Word width.bits := fstB.frame.slots r.code.counter + BitVec.ofNat width.bits 1
      have hn : r.upper - (i + 1) = n := by omega
      exact
        ⟨stB.pop, { fstB with frame := fstB.frame.set r.code.counter next },
          head.prefix ok below store
            (Ends.seq_normal (ends ▸ Ends.block ⟨fueled, fuel, rfl⟩).2
              (Ends.seqs_cons (Reaches.bin fstB r.code.counter .add (.slot r.code.counter) (.imm 1))
                (Ends.br _ 0))),
          ⟨(OnlyFresh.set ok.grows.1.slots next).inv left.inv,
            left.keeps.then (OnlyFresh.set ok.grows.1.slots next).keeps, by
            simp [next, left.counter, BitVec.ofNat_add_ofNat], by simp [left.bound]⟩,
          by
          have := ok.upper; omega, by rwa [hn], fun v m => sound' v (by rwa [hn] at m)⟩
    cases flatOut with
    | normal fstB =>
      obtain ⟨keeps, rest⟩ := finish
      cases signal with
      | normal v =>
        exact
          .inl
            (goOn fstB (by simp [exec]) (by simp [exec, blockExit]) ⟨keeps, rest.2.1⟩ iterate
              fun visit m => sound visit (.inr m))
      | _ => exact rest.elim
    | branch depth fstB =>
      obtain ⟨keeps, signalEq, inv⟩ := finish
      rcases signalEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Outcome.pop] at iterate; have left := ent.leave ok head ⟨keeps, inv⟩
        exact
          .inr
            ⟨.branch 1 fstB,
              head.prefix ok below store
                (Ends.seqs_stop (Ends.block ⟨by simp, fuel, exec⟩) (by simp)),
              by simp, by
              simp [LoopRun.done, blockExit, loopExit, ← iterate];
              exact finish_unit left.inv left.keeps ok.dest⟩
      · exact
          .inl
            (goOn fstB (by simp [exec]) (by simp [exec, blockExit]) ⟨keeps, inv⟩ iterate
              fun visit m => sound visit (.inr m))
    | ret vals fstB =>
      obtain ⟨v, rfl, returns, inv⟩ := finish; simp [Outcome.pop] at iterate
      exact
        .inr
          ⟨.ret vals fstB,
            head.prefix ok below store
              (Ends.seqs_stop (Ends.block ⟨by simp, fuel, exec⟩) (by simp)),
            by simp, by
            simp only [LoopRun.done, blockExit, loopExit, ← iterate]
            exact
              ⟨v, rfl, returns,
                (Inv.pop (nv := r.code.counterVar r.ty)
                      (inv.withLoop (r.low.scope.push (r.code.counterVar r.ty)).inLoop)).realloc
                  head.inv.allocated⟩⟩
    | stuck
    | outOfFuel => exact finish.elim

/-! ## The loop -/

/-- From the head of an iteration, the Flat `loop` ends as the whole loop finishes. The proof is
`Ends.loop` over the iterations left, each run by `Head.next` or `Head.exit`. -/
public theorem LoopRun.Head.loop {l : Nat} (ok : r.Ok) (head : r.Head l st fst) :
    ∃ o, Ends r.run.flat (.loop r.code.iteration) fst (loopExit o) ∧ r.done o :=
  Ends.loop (fun k f => ∃ s, r.Head (l + k) s f) r.done (r.upper - l)
    (fun k f _ ⟨s, head⟩ => by
      by_cases below : l + k < r.upper
      · rcases head.next ok below with ⟨s', f', ends, head'⟩ | stop
        · exact
            .inl
              ⟨by omega, f', ends, s', by
                rw [← Nat.add_assoc]; exact head'⟩
        · exact .inr stop
      · exact .inr (head.exit ok (by omega)))
    0 fst (Nat.zero_le _) ⟨st, head⟩

/-! ## Wide (`u64` on 32-bit) loops -/

/-- The pieces of a wide (`u64` on 32-bit) loop's lowered code. -/
private structure LoopCodeWide where
  loCode : Flat.Stmt
  loLo : Flat.Operand
  loHi : Flat.Operand
  afterLo : Alloc
  hiCode : Flat.Stmt
  hiLo : Flat.Operand
  hiHi : Flat.Operand
  afterHi : Alloc
  home : Home
  store : Flat.Stmt
  inBody : Alloc
  inner : Flat.Stmt
  afterBody : Alloc

private abbrev LoopCodeWide.cLo (c : LoopCodeWide) : Nat := c.afterHi.nextSlot
private abbrev LoopCodeWide.cHi (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 1
private abbrev LoopCodeWide.bLo (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 2
private abbrev LoopCodeWide.bHi (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 3
private abbrev LoopCodeWide.ltHi (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 4
private abbrev LoopCodeWide.eqHi (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 5
private abbrev LoopCodeWide.ltLo (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 6
private abbrev LoopCodeWide.test (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 7
private abbrev LoopCodeWide.carry (c : LoopCodeWide) : Nat := c.afterHi.nextSlot + 8

private def LoopCodeWide.afterSlots (c : LoopCodeWide) : Alloc :=
  { c.afterHi with nextSlot := c.afterHi.nextSlot + 9 }

private def LoopCodeWide.iteration (c : LoopCodeWide) : Flat.Stmt :=
  seqs
    [.bin c.ltHi .ult (.slot c.cHi) (.slot c.bHi),
      .bin c.eqHi .eq (.slot c.cHi) (.slot c.bHi),
      .bin c.ltLo .ult (.slot c.cLo) (.slot c.bLo),
      .bin c.test .band (.slot c.eqHi) (.slot c.ltLo),
      .bin c.test .bor (.slot c.ltHi) (.slot c.test),
      .ite (.slot c.test) .skip (.br 1),
      c.store,
      .block c.inner,
      .bin c.cLo .add (.slot c.cLo) (.imm 1),
      .bin c.carry .eq (.slot c.cLo) (.imm 0),
      .bin c.cHi .add (.slot c.cHi) (.slot c.carry),
      .br 0]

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

private theorem CounterHomeWide.grows {borrowed : Bool} {c : LoopCodeWide}
    (h : CounterHomeWide borrowed c) : Alloc.Grows c.afterSlots c.inBody := by
  unfold CounterHomeWide at h
  split at h
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -⟩ := h
    exact inBody ▸ (grows_allocData _ _ _ _ _ alloc).trans (Alloc.Grows.bump _ 1)
  · exact h.2.2 ▸ Alloc.Grows.refl _

private structure LoopCodeWide.Ok (scope : Scope) (lo hi : Atom) (body : Exp) (low : Lowered)
    (c : LoopCodeWide) : Prop where
  w32 : scope.width = .w32
  lo : atomWide scope lo low.before = .ok ((c.loCode, c.loLo, c.loHi), c.afterLo)
  hi : atomWide scope hi c.afterLo = .ok ((c.hiCode, c.hiLo, c.hiHi), c.afterHi)
  home : CounterHomeWide (borrowsAt 0 body) c
  body : lowerExp (c.bodyScope scope) body .none c.inBody = .ok (c.inner, c.afterBody)
  after : low.after = { c.afterBody with dataTop := c.afterHi.dataTop }
  code :
    low.code =
      seqs
        [.tick 1, c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi,
          .mov c.cLo c.loLo, .mov c.cHi c.loHi, .block (.loop c.iteration)]

private theorem lowered_loop_wide {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    {low : Lowered} (hw : low.scope.width = .w32) (hty : ty = .u64)
    (h :
      lowerExp low.scope (.loop ty lo hi limit body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCodeWide, c.Ok low.scope lo hi body low := by
  subst hty
  have hlt : low.scope.width.bytes < Scalar.bytes low.scope.width .u64 := by
    simp [hw, Width.bytes, Width.bits, Width.w32, Scalar.bytes]
  obtain
    ⟨⟨loCode, loLo, loHi⟩, afterLo, loOk, ⟨hiCode, hiLo, hiHi⟩, afterHi, hiOk,
      _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
      _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
      _, _, ⟨rfl, rfl⟩, rest⟩ :=
    by simpa only [lowerExp_loop, hlt, ↓reduceIte, M.bind_ok, freshSlot_ok] using h
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  rw [hw] at inner
  simp only [Width.bytes, Width.bits, Width.w32] at inner
  cases hb : borrowsAt 0 body <;>
    simp only [hb, Bool.false_eq_true, ite_false, ite_true, M.bind_ok, M.pure_ok,
      freshSlot_ok] at inner
  · obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk, codeEq, rfl⟩ := inner
    exact
      ⟨⟨loCode, loLo, loHi, afterLo, hiCode, hiLo, hiHi, afterHi, _, _, _, innerCode, _⟩,
        hw, loOk, hiOk, by simp [CounterHomeWide, LoopCodeWide.afterSlots, hb], innerOk, after,
        codeEq.symm⟩
  · obtain
      ⟨off, a, offOk, _, _, ⟨rfl, rfl⟩, w, _, wOk, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk,
        codeEq, rfl⟩ :=
      inner
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk
    exact
      ⟨⟨loCode, loLo, loHi, afterLo, hiCode, hiLo, hiHi, afterHi, .frame off,
          seqs [.frameAddr a.nextSlot off, .store w (.slot a.nextSlot) 0 (.slot afterHi.nextSlot),
            .store w (.slot a.nextSlot) 4 (.slot (afterHi.nextSlot + 1))],
          _, innerCode, _⟩,
        hw, loOk, hiOk, by
          simp only [CounterHomeWide, hb, ite_true]
          exact ⟨off, _, _, w, offOk, rfl, rfl, wBytes, rfl, rfl⟩,
        innerOk, after, by simpa [LoopCodeWide.iteration, hw] using codeEq.symm⟩

private structure LoopRunWide where
  run : Run .w32
  low : Lowered
  chk : Checked
  code : LoopCodeWide
  lo : Atom
  hi : Atom
  limit : Nat
  body : Exp
  fst : Flat.State Width.w32.bits
  out : Outcome
  upper : Nat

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

private structure LoopRunWide.Ok (r : LoopRunWide) : Prop where
  code : r.code.Ok r.low.scope r.lo r.hi r.body r.low
  sim : ExpSim .w32 r.body
  fits : r.low.after.dataMax ≤ r.run.dataBytes
  workFits : r.low.after.work ≤ r.run.work
  typed : ∃ tyBody, Check.typeOf r.bodyCtx r.body = .ok tyBody
  borrowed :
    ∃ result,
      Borrow.borrowExp r.bodyCtx r.chk.loans
          (r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx (.loop .u64 r.lo r.hi r.limit r.body))
          r.body =
        .ok result
  agrees : Agrees r.low.scope r.chk.ctx
  callees : Callees r.run r.body
  dest : DestOk r.run r.low.scope r.low.before r.fst .unit r.low.dest
  upper : r.upper < 2 ^ 64

private structure LoopRunWide.At (r : LoopRunWide) (scope : Scope) (alloc : Alloc) (i : Nat)
    (st : State) (fst : Flat.State Width.w32.bits) : Prop where
  inv : Inv r.run scope alloc st fst
  keeps : Keeps r.run r.low.scope r.low.before none .none r.fst fst
  cLo : fst.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32)
  cHi : fst.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)
  bLo : fst.frame.slots r.code.bLo = BitVec.ofNat Width.w32.bits (r.upper % 2 ^ 32)
  bHi : fst.frame.slots r.code.bHi = BitVec.ofNat Width.w32.bits (r.upper / 2 ^ 32)

private structure LoopRunWide.Head (r : LoopRunWide) (i : Nat) (st : State)
    (fst : Flat.State Width.w32.bits) : Prop extends r.At r.low.scope r.low.before i st fst where
  small : i < 2 ^ 64
  iterate : Exp.iterate (fun i st => Option.map Outcome.pop
    (r.body.eval r.run.core (st.push (.scalar .u64 i)))) (r.upper - i) i st = some r.out
  sound :
    ∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep
      (fun i st => Option.map Outcome.pop (r.body.eval r.run.core (st.push (.scalar .u64 i))))
      (r.upper - i) i st,
      VisitOk .w32 r.run.core visit

private def LoopRunWide.done (r : LoopRunWide) (o : Flat.Outcome Width.w32.bits) : Prop :=
  Finish r.run r.low.scope r.low.before (some .unit) r.low.dest r.fst r.out (blockExit (loopExit o))

private theorem LoopRunWide.Ok.grows {r : LoopRunWide} (ok : r.Ok) :
    Alloc.Grows r.low.before r.code.afterHi ∧
      Alloc.Grows r.code.afterHi r.code.inBody ∧ Alloc.Grows r.code.inBody r.code.afterBody :=
  ⟨(grows_atomWide _ _ _ _ _ ok.code.lo).trans (grows_atomWide _ _ _ _ _ ok.code.hi),
    (Alloc.Grows.bump r.code.afterHi 9 : Alloc.Grows r.code.afterHi r.code.afterSlots).trans
      ok.code.home.grows,
    lowerExp_grows _ _ _ _ _ _ ok.code.body⟩

private theorem LoopRunWide.Ok.freshHome {r : LoopRunWide} (ok : r.Ok) :
    FreshHome r.run r.code.afterHi r.code.inBody r.code.counterVar := by
  obtain ⟨-, grows, body⟩ := ok.grows; have fits := ok.fits; rw [ok.code.after] at fits
  have home := ok.code.home; unfold CounterHomeWide at home
  refine ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => ?_⟩ <;> split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -, homeEq, -⟩ := home
    simp [varCell, LoopCodeWide.counterVar, homeEq, Cell.slots] at hn
  · obtain ⟨homeEq, -, inBody⟩ := home
    have hw : Ty.isWide .w32 r.code.counterVar.ty = true := by
      simp [LoopCodeWide.counterVar, Ty.isWide, Scalar.bytes, Width.bytes, Width.bits, Width.w32]
    simp only [varCell, LoopCodeWide.counterVar, homeEq, hw, ↓reduceIte, Cell.slots] at hn
    rw [inBody]
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨by simp [LoopCodeWide.cLo], by simp [LoopCodeWide.afterSlots]⟩
    · rcases List.mem_singleton.1 hn with rfl
      exact ⟨by simp [LoopCodeWide.cHi], by simp [LoopCodeWide.afterSlots]⟩
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -, homeEq, -⟩ := home
    obtain ⟨le, top, -⟩ := allocData_ok alloc
    simp only [LoopCodeWide.counterVar, homeEq, Home.frame.injEq, LoopCodeWide.afterSlots] at h le top
    subst h; have := ok.grows.1.top; rw [inBody]
    simp only [LoopCodeWide.counterVar, Ty.size, Ty.shape, Scalar.bytes, Width.bytes,
      Width.bits, Width.w32] at le top ⊢
    exact ⟨by omega, by omega⟩
  · obtain ⟨homeEq, -⟩ := home; simp only [LoopCodeWide.counterVar, homeEq] at h; cases h

private theorem LoopRunWide.Head.test {r : LoopRunWide} {i : Nat} {st : State}
    {fst : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head i st fst) :
    ∃ fstT,
      (∀ {s : Flat.Stmt} {rest : List Flat.Stmt} {out : Flat.Outcome Width.w32.bits},
        Ends r.run.flat (seqs (s :: rest)) fstT out →
        Ends r.run.flat
          (seqs
            (.bin r.code.ltHi .ult (.slot r.code.cHi) (.slot r.code.bHi) ::
              .bin r.code.eqHi .eq (.slot r.code.cHi) (.slot r.code.bHi) ::
              .bin r.code.ltLo .ult (.slot r.code.cLo) (.slot r.code.bLo) ::
              .bin r.code.test .band (.slot r.code.eqHi) (.slot r.code.ltLo) ::
              .bin r.code.test .bor (.slot r.code.ltHi) (.slot r.code.test) :: s :: rest)) fst out) ∧
        OnlyFresh r.low.before fst fstT ∧
        fstT.frame.slots r.code.test = (if i < r.upper then 1 else 0) ∧
        fstT.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32) ∧
        fstT.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32) ∧
        fstT.frame.slots r.code.bLo = BitVec.ofNat Width.w32.bits (r.upper % 2 ^ 32) ∧
        fstT.frame.slots r.code.bHi = BitVec.ofNat Width.w32.bits (r.upper / 2 ^ 32) := by
  have growsHi := ok.grows.1
  have hb := growsHi.slots
  let v₁ : Word Width.w32.bits := if i / 2 ^ 32 < r.upper / 2 ^ 32 then 1 else 0
  let v₂ : Word Width.w32.bits := if i / 2 ^ 32 = r.upper / 2 ^ 32 then 1 else 0
  let v₃ : Word Width.w32.bits := if i % 2 ^ 32 < r.upper % 2 ^ 32 then 1 else 0
  let v₄ : Word Width.w32.bits := Flat.BinOp.eval .band v₂ v₃
  let v₅ : Word Width.w32.bits := Flat.BinOp.eval .bor v₁ v₄
  let f₁ : Flat.State Width.w32.bits := { fst with frame := fst.frame.set r.code.ltHi v₁ }
  let f₂ : Flat.State Width.w32.bits := { f₁ with frame := f₁.frame.set r.code.eqHi v₂ }
  let f₃ : Flat.State Width.w32.bits := { f₂ with frame := f₂.frame.set r.code.ltLo v₃ }
  let f₄ : Flat.State Width.w32.bits := { f₃ with frame := f₃.frame.set r.code.test v₄ }
  let f₅ : Flat.State Width.w32.bits := { f₄ with frame := f₄.frame.set r.code.test v₅ }
  have hiDiv : i / 2 ^ 32 < 2 ^ 32 := by have := head.small; omega
  have upDiv : r.upper / 2 ^ 32 < 2 ^ 32 := by have := ok.upper; omega
  have hiMod : i % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have upMod : r.upper % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have r₁ : Reaches r.run.flat (.bin r.code.ltHi .ult (.slot r.code.cHi) (.slot r.code.bHi)) fst f₁ := by
    simpa [f₁, v₁, Flat.BinOp.eval, Flat.Operand.eval, head.cHi, head.bHi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hiDiv, Nat.mod_eq_of_lt upDiv, Width.bits, Width.w32] using
      Reaches.bin (ctx := r.run.flat) fst r.code.ltHi .ult (.slot r.code.cHi) (.slot r.code.bHi)
  have r₂ : Reaches r.run.flat (.bin r.code.eqHi .eq (.slot r.code.cHi) (.slot r.code.bHi)) f₁ f₂ := by
    have hc : f₁.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32) := by
      dsimp only [f₁, LoopCodeWide.cHi, LoopCodeWide.ltHi]
      rw [Frame.set_slots, if_neg (by omega)]; exact head.cHi
    have hb' : f₁.frame.slots r.code.bHi = BitVec.ofNat Width.w32.bits (r.upper / 2 ^ 32) := by
      dsimp only [f₁, LoopCodeWide.bHi, LoopCodeWide.ltHi]
      rw [Frame.set_slots, if_neg (by omega)]; exact head.bHi
    simpa [f₂, v₂, Flat.BinOp.eval, Flat.Operand.eval, hc, hb',
      ofNat_eq_iff _ _ hiDiv upDiv, Width.bits, Width.w32] using
      Reaches.bin (ctx := r.run.flat) f₁ r.code.eqHi .eq (.slot r.code.cHi) (.slot r.code.bHi)
  have r₃ : Reaches r.run.flat (.bin r.code.ltLo .ult (.slot r.code.cLo) (.slot r.code.bLo)) f₂ f₃ := by
    have hc : f₂.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32) := by
      dsimp only [f₂, f₁, LoopCodeWide.cLo, LoopCodeWide.eqHi, LoopCodeWide.ltHi]
      rw [Frame.set_slots, if_neg (by omega), Frame.set_slots, if_neg (by omega)]; exact head.cLo
    have hb' : f₂.frame.slots r.code.bLo = BitVec.ofNat Width.w32.bits (r.upper % 2 ^ 32) := by
      dsimp only [f₂, f₁, LoopCodeWide.bLo, LoopCodeWide.eqHi, LoopCodeWide.ltHi]
      rw [Frame.set_slots, if_neg (by omega), Frame.set_slots, if_neg (by omega)]; exact head.bLo
    simpa [f₃, v₃, Flat.BinOp.eval, Flat.Operand.eval, hc, hb',
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiMod, Nat.mod_eq_of_lt upMod, Width.bits, Width.w32] using
      Reaches.bin (ctx := r.run.flat) f₂ r.code.ltLo .ult (.slot r.code.cLo) (.slot r.code.bLo)
  have r₄ : Reaches r.run.flat (.bin r.code.test .band (.slot r.code.eqHi) (.slot r.code.ltLo)) f₃ f₄ := by
    simpa [f₄, f₃, f₂, Flat.Operand.eval, Frame.set_slots,
      LoopCodeWide.eqHi, LoopCodeWide.ltLo,
      show r.code.afterHi.nextSlot + 5 ≠ r.code.afterHi.nextSlot + 6 by omega, v₄] using
      Reaches.bin (ctx := r.run.flat) f₃ r.code.test .band (.slot r.code.eqHi) (.slot r.code.ltLo)
  have r₅ : Reaches r.run.flat (.bin r.code.test .bor (.slot r.code.ltHi) (.slot r.code.test)) f₄ f₅ := by
    simpa [f₅, f₄, f₃, f₂, f₁, Flat.Operand.eval, Frame.set_slots,
      LoopCodeWide.ltHi, LoopCodeWide.test,
      show r.code.afterHi.nextSlot + 4 ≠ r.code.afterHi.nextSlot + 7 by omega,
      show r.code.afterHi.nextSlot + 4 ≠ r.code.afterHi.nextSlot + 6 by omega,
      show r.code.afterHi.nextSlot + 4 ≠ r.code.afterHi.nextSlot + 5 by omega, v₅] using
      Reaches.bin (ctx := r.run.flat) f₄ r.code.test .bor (.slot r.code.ltHi) (.slot r.code.test)
  have fresh : OnlyFresh r.low.before fst f₅ :=
    ((((OnlyFresh.set (by dsimp [LoopCodeWide.ltHi]; omega) v₁).trans
      (OnlyFresh.set (fst := f₁) (by dsimp [LoopCodeWide.eqHi]; omega) v₂)).trans
      (OnlyFresh.set (fst := f₂) (by dsimp [LoopCodeWide.ltLo]; omega) v₃)).trans
      (OnlyFresh.set (fst := f₃) (by dsimp [LoopCodeWide.test]; omega) v₄)).trans
      (OnlyFresh.set (fst := f₄) (by dsimp [LoopCodeWide.test]; omega) v₅)
  have hv₅ : v₅ = (if i < r.upper then 1 else 0) := by
    dsimp [v₅, v₄, v₁, v₂, v₃, Flat.BinOp.eval]
    simp only [Width.bits, Width.w32]
    by_cases h1 : i / 2 ^ 32 < r.upper / 2 ^ 32
    · have hlt : i < r.upper := by omega
      simp only [h1, ↓reduceIte, hlt]; split <;> split <;> decide
    · by_cases h2 : i / 2 ^ 32 = r.upper / 2 ^ 32
      · by_cases h3 : i % 2 ^ 32 < r.upper % 2 ^ 32
        · have hlt : i < r.upper := by omega
          simp [h1, h2, h3, hlt]
        · have hge : ¬ i < r.upper := by omega
          simp [h1, h2, h3, hge]
      · have hge : ¬ i < r.upper := by omega
        simp only [h1, h2, ↓reduceIte, hge]; split <;> decide
  refine ⟨f₅, fun ends => Ends.seqs_cons r₁ (Ends.seqs_cons r₂ (Ends.seqs_cons r₃
    (Ends.seqs_cons r₄ (Ends.seqs_cons r₅ ends)))), fresh, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f₅, Frame.set_slots, hv₅]
  · simp [f₅, f₄, f₃, f₂, f₁, Frame.set_slots,
      LoopCodeWide.cLo, LoopCodeWide.ltHi, LoopCodeWide.eqHi, LoopCodeWide.ltLo, LoopCodeWide.test,
      show r.code.afterHi.nextSlot ≠ r.code.afterHi.nextSlot + 7 by omega,
      show r.code.afterHi.nextSlot ≠ r.code.afterHi.nextSlot + 6 by omega,
      show r.code.afterHi.nextSlot ≠ r.code.afterHi.nextSlot + 5 by omega,
      show r.code.afterHi.nextSlot ≠ r.code.afterHi.nextSlot + 4 by omega,
      by simpa [LoopCodeWide.cLo] using head.cLo]
  · simp [f₅, f₄, f₃, f₂, f₁, Frame.set_slots,
      LoopCodeWide.cHi, LoopCodeWide.ltHi, LoopCodeWide.eqHi, LoopCodeWide.ltLo, LoopCodeWide.test,
      show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 7 by omega,
      show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 6 by omega,
      show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 5 by omega,
      show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 4 by omega,
      by simpa [LoopCodeWide.cHi] using head.cHi]
  · simp [f₅, f₄, f₃, f₂, f₁, Frame.set_slots,
      LoopCodeWide.bLo, LoopCodeWide.ltHi, LoopCodeWide.eqHi, LoopCodeWide.ltLo, LoopCodeWide.test,
      show r.code.afterHi.nextSlot + 2 ≠ r.code.afterHi.nextSlot + 7 by omega,
      show r.code.afterHi.nextSlot + 2 ≠ r.code.afterHi.nextSlot + 6 by omega,
      show r.code.afterHi.nextSlot + 2 ≠ r.code.afterHi.nextSlot + 5 by omega,
      show r.code.afterHi.nextSlot + 2 ≠ r.code.afterHi.nextSlot + 4 by omega,
      by simpa [LoopCodeWide.bLo] using head.bLo]
  · simp [f₅, f₄, f₃, f₂, f₁, Frame.set_slots,
      LoopCodeWide.bHi, LoopCodeWide.ltHi, LoopCodeWide.eqHi, LoopCodeWide.ltLo, LoopCodeWide.test,
      show r.code.afterHi.nextSlot + 3 ≠ r.code.afterHi.nextSlot + 7 by omega,
      show r.code.afterHi.nextSlot + 3 ≠ r.code.afterHi.nextSlot + 6 by omega,
      show r.code.afterHi.nextSlot + 3 ≠ r.code.afterHi.nextSlot + 5 by omega,
      show r.code.afterHi.nextSlot + 3 ≠ r.code.afterHi.nextSlot + 4 by omega,
      by simpa [LoopCodeWide.bHi] using head.bHi]

private theorem LoopRunWide.Head.exit {r : LoopRunWide} {i : Nat} {st : State}
    {fst : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head i st fst) (reached : r.upper ≤ i) :
    ∃ o, Ends r.run.flat r.code.iteration fst o ∧ (∀ s, o ≠ .branch 0 s) ∧ r.done o := by
  have out := head.iterate; rw [show r.upper - i = 0 by omega] at out
  simp only [Exp.iterate, Option.some.injEq] at out
  obtain ⟨fstT, rTest, freshT, htest, -⟩ := head.test ok
  simp only [show ¬ i < r.upper by omega, ite_false] at htest
  exact
    ⟨.branch 1 fstT,
      rTest (Ends.seqs_stop (Ends.ite_false (by simp [Flat.Operand.eval, htest]) (Ends.br _ 1)) (by simp)),
      by simp, by
      simpa [LoopRunWide.done, blockExit, loopExit, ← out] using
        finish_unit (freshT.inv head.inv) (head.keeps.then freshT.keeps) ok.dest⟩

private abbrev LoopRunWide.Entered (r : LoopRunWide) (i : Nat) (st : State) (fstS : Flat.State Width.w32.bits) :
    Prop :=
  r.At (r.code.bodyScope r.low.scope) r.code.inBody i (st.push (.scalar .u64 i)) fstS

private theorem LoopRunWide.Head.enter {r : LoopRunWide} {i : Nat} {st : State}
    {fst fstT : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper)
    (freshT : OnlyFresh r.low.before fst fstT)
    (hcLo : fstT.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32))
    (hcHi : fstT.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32))
    (hbLo : fstT.frame.slots r.code.bLo = BitVec.ofNat Width.w32.bits (r.upper % 2 ^ 32))
    (hbHi : fstT.frame.slots r.code.bHi = BitVec.ofNat Width.w32.bits (r.upper / 2 ^ 32)) :
    ∃ fstS, Reaches r.run.flat r.code.store fstT fstS ∧ r.Entered i st fstS := by
  have growsHi := ok.grows.1
  dsimp only [LoopCodeWide.cLo, LoopCodeWide.cHi, LoopCodeWide.bLo, LoopCodeWide.bHi,
    LoopCodeWide.afterSlots] at *
  have invT := (freshT.inv head.inv).realloc (head.inv.allocated.grow growsHi)
  have keepsT := head.keeps.then freshT.keeps
  obtain ⟨n, hn⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
  have down :=
    ((Bool.and_eq_true _ _).mp
        (head.sound ⟨r.body, st.push (.scalar .u64 i)⟩
            (by
              simp only [hn, Borrow.NoAlias.visitIterate, List.mem_append]
              exact .inl (visits_self _ _ _))).1).1
  have home := ok.code.home; unfold CounterHomeWide at home; split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, wBytes, homeEq, storeEq⟩ := home
    obtain ⟨offLe, -, tSlot⟩ := allocData_ok alloc
    have vc :
      varCell .w32 r.run.dataAddr r.code.counterVar =
        ⟨.scalar .u64, .mem (r.run.dataAddr + off), false⟩ := by
      simp [varCell, LoopCodeWide.counterVar, homeEq]
    obtain ⟨apart, -, ends, -, writable, free⟩ :=
      ok.freshHome.span invT (s := ⟨r.run.dataAddr + off, (Ty.scalar .u64).size .w32, false⟩)
        (by rw [vc]; rfl)
    have ends32 : r.run.dataAddr + off + 8 ≤ 2 ^ 32 := by
      simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, Width.bits, Width.w32] using ends
    have tEq : a.nextSlot = r.code.afterHi.nextSlot + 9 := by rw [tSlot]; rfl
    have dataAddr : fstT.frame.dataAddr = r.run.dataAddr := invT.dataAddr
    let addr := BitVec.ofNat Width.w32.bits (fstT.frame.dataAddr + off)
    let fstF : Flat.State Width.w32.bits := { fstT with frame := fstT.frame.set a.nextSlot addr }
    have hcLoF : fstF.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32) := by
      simp [fstF, tEq, hcLo, show r.code.afterHi.nextSlot ≠ r.code.afterHi.nextSlot + 9 by omega]
    have hcHiF : fstF.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32) := by
      simp [fstF, tEq, hcHi, show r.code.afterHi.nextSlot + 1 ≠ r.code.afterHi.nextSlot + 9 by omega]
    have lt0 : r.run.dataAddr + off < 2 ^ Width.w32.bits := by
      simp only [Width.bits, Width.w32]; omega
    have lt0_32 : r.run.dataAddr + off < 2 ^ 32 := by simpa [Width.bits, Width.w32] using lt0
    have lt4 : r.run.dataAddr + off + 4 < 2 ^ Width.w32.bits := by
      simp only [Width.bits, Width.w32]; omega
    have at0 : effectiveAddr (fstF.frame.slots a.nextSlot) 0 = r.run.dataAddr + off :=
      effectiveAddr_ofNat (base := r.run.dataAddr + off) lt0
        (by
          simp [fstF, addr, Flat.Operand.eval, dataAddr, Width.bits, Width.w32,
            Nat.mod_eq_of_lt lt0_32])
    have at4 : effectiveAddr (fstF.frame.slots a.nextSlot) 4 = r.run.dataAddr + off + 4 := by
      rw [effectiveAddr_ofNat (base := r.run.dataAddr + off) lt4]
      simp [fstF, addr, Flat.Operand.eval, dataAddr, BitVec.toNat_ofNat, Width.bits, Width.w32,
        Nat.mod_eq_of_lt lt0_32]
    have wr0 : fstF.mem.writable (r.run.dataAddr + off) w.bytes = true := by
      rw [wBytes]
      exact writable_within writable (start := 0) (len := 4)
        (by simp [Ty.size, Ty.shape, Scalar.bytes, Width.bytes])
    let fstF1 : Flat.State Width.w32.bits :=
      { fstF with mem := fstF.mem.writeBytes (r.run.dataAddr + off) (Memory.natBytes (i % 2 ^ 32) 4) }
    have hmodLo : (i % 2 ^ 32) % 2 ^ 32 = i % 2 ^ 32 := Nat.mod_eq_of_lt (Nat.mod_lt i (by decide))
    have rStore1 :
      Reaches r.run.flat (.store w (.slot a.nextSlot) 0 (.slot r.code.cLo)) fstF fstF1 := by
      simpa only [fstF1, Memory.writeNat, Flat.Operand.eval, hcLoF, BitVec.toNat_ofNat, wBytes,
        Width.bits, Width.w32, hmodLo] using
        Reaches.store (ctx := r.run.flat) (st := fstF) (width := w) (base := .slot a.nextSlot)
          (offset := 0) (addr := r.run.dataAddr + off) (src := .slot r.code.cLo) at0 wr0
    have wr4 : fstF1.mem.writable (r.run.dataAddr + off + 4) w.bytes = true := by
      simp only [fstF1, writable_writeBytes, wBytes]
      exact writable_within writable (start := 4) (len := 4)
        (by simp [Ty.size, Ty.shape, Scalar.bytes, Width.bytes])
    have hmodHi : (i / 2 ^ 32) % 2 ^ 32 = i / 2 ^ 32 :=
      Nat.mod_eq_of_lt (show i / 2 ^ 32 < 2 ^ 32 by have := head.small; omega)
    have rStore2 :
      Reaches r.run.flat (.store w (.slot a.nextSlot) 4 (.slot r.code.cHi)) fstF1
        { fstF with mem := fstF1.mem.writeBytes (r.run.dataAddr + off + 4) (Memory.natBytes (i / 2 ^ 32) 4) } := by
      simpa only [fstF1, Memory.writeNat, Flat.Operand.eval, hcHiF, BitVec.toNat_ofNat, wBytes,
        Width.bits, Width.w32, hmodHi] using
        Reaches.store (ctx := r.run.flat) (st := fstF1)
          (width := w) (base := .slot a.nextSlot) (offset := 4)
          (addr := r.run.dataAddr + off + 4) (src := .slot r.code.cHi) at4 wr4
    let bytes := Memory.natBytes i 8
    have hbytes :
        fstF1.mem.writeBytes (r.run.dataAddr + off + 4) (Memory.natBytes (i / 2 ^ 32) 4) =
          fstT.mem.writeBytes (r.run.dataAddr + off) bytes := by
      have hcut : Memory.natBytes (i % 2 ^ 32) 4 ++ Memory.natBytes (i / 2 ^ 32) 4 = bytes := by
        rw [natBytes_mod 32 (.inl rfl) i 4 (Nat.le_refl 4),
          show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add i 4 4]
      rw [← hcut, ← writeBytes_append]; simp [fstF1, fstF, Memory.natBytes_length]
    have := growsHi.top; have := growsHi.slots; simp only [LoopCodeWide.afterSlots] at offLe
    have invS :=
      ((OnlyFresh.set (fst := fstT) (alloc := r.code.afterHi)
        (show r.code.afterHi.nextSlot ≤ a.nextSlot by omega) addr).inv invT).writeApart
        (data := bytes) (addr := r.run.dataAddr + off)
        (fun c hc s hs => by
          rw [Span.disjoint_comm]; simp only [bytes, Memory.natBytes_length]; exact apart c hc s hs)
        (fun x lo hi =>
          .inl
            (free x
              (by
                simp only [bytes, Memory.natBytes_length] at hi
                simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨lo, hi⟩)))
    have holds :
      Holds .w32 (homeIn r.run r.low.scope)
        { fstF with mem := fstT.mem.writeBytes (r.run.dataAddr + off) bytes }
        (varCell .w32 r.run.dataAddr r.code.counterVar) (.scalar .u64 i) := by
      rw [vc]
      exact
        ⟨bytes,
          by
            simp [bytes, Ty.encodeIn, Ty.encode, Scalar.size, Scalar.bytes, Width.bytes,
              Width.bits, Width.w32, head.small],
          readBytes_writeBytes_self fstT.mem _ bytes⟩
    let fstS : Flat.State Width.w32.bits :=
      { fstF with mem := fstT.mem.writeBytes (r.run.dataAddr + off) bytes }
    have rStore : Reaches r.run.flat r.code.store fstT fstS := by
      rw [storeEq]
      refine (Reaches.frameAddr _ a.nextSlot off).seqs_cons
        (Reaches.seqs_cons rStore1 (Reaches.seqs_cons ?_ (Reaches.skip _)))
      simpa only [fstS, ← hbytes] using rStore2
    exact
      ⟨fstS, rStore,
        (invS.push ok.freshHome holds down).withLoop true,
        by
          simpa only [fstS, fstF] using
            (keepsT.then
              (OnlyFresh.set (show r.low.before.nextSlot ≤ a.nextSlot by omega) addr).keeps).then
              (Keeps.writeAbove (data := bytes) (by omega)),
        hcLoF, hcHiF,
        by simp [fstS, fstF, tEq, hbLo, show r.code.afterHi.nextSlot + 2 ≠ r.code.afterHi.nextSlot + 9 by omega],
        by simp [fstS, fstF, tEq, hbHi, show r.code.afterHi.nextSlot + 3 ≠ r.code.afterHi.nextSlot + 9 by omega]⟩
  · obtain ⟨homeEq, storeEq, -⟩ := home
    have hw : Ty.isWide .w32 r.code.counterVar.ty = true := by
      simp [LoopCodeWide.counterVar, Ty.isWide, Scalar.bytes, Width.bytes, Width.bits, Width.w32]
    have vc :
        varCell .w32 r.run.dataAddr r.code.counterVar =
          ⟨.scalar .u64, .pair r.code.cLo, false⟩ := by
      simp [varCell, LoopCodeWide.counterVar, homeEq, hw, LoopCodeWide.cLo]; decide
    have holds :
      Holds .w32 (homeIn r.run r.low.scope) fstT
        (varCell .w32 r.run.dataAddr r.code.counterVar) (.scalar .u64 i) := by
      rw [vc]
      simp [Holds, Ty.admits, Scalar.size, head.small, hcLo, hcHi, Scalar.bytes, Width.bytes,
        Width.bits, Width.w32]
    exact
      ⟨_, storeEq ▸ Reaches.skip _, (invT.push ok.freshHome holds down).withLoop true, keepsT,
        hcLo, hcHi, hbLo, hbHi⟩

private theorem LoopRunWide.Entered.leave {r : LoopRunWide} {i : Nat} {st st' : State}
    {fst fstS fstB : Flat.State Width.w32.bits} {tyBody : Option Ty} (ok : r.Ok)
    (head : r.Head i st fst) (ent : r.Entered i st fstS)
    (body :
      Keeps r.run (r.code.bodyScope r.low.scope) r.code.inBody tyBody .none fstS fstB ∧
        Inv r.run (r.code.bodyScope r.low.scope) r.code.inBody st' fstB) :
    r.At r.low.scope r.low.before i st'.pop fstB := by
  have growsHi := ok.grows.1
  have keeps :
    Keeps r.run (r.low.scope.push r.code.counterVar) r.code.inBody tyBody .none fstS fstB :=
    ⟨body.1.slots, body.1.bytes⟩
  have inv : Inv r.run (r.low.scope.push r.code.counterVar) r.code.inBody st' fstB :=
    body.2.withLoop (r.low.scope.push r.code.counterVar).inLoop
  have kept :
    ∀ n,
      r.code.afterHi.nextSlot ≤ n →
        n < r.code.inBody.nextSlot → fstB.frame.slots n = fstS.frame.slots n :=
    fun n le lt =>
    keeps.slots n lt
      (fun c hc hn => by
        rcases List.mem_cons.1 (cellsOf_push .. ▸ hc) with rfl | hc
        · exact .inr (by dsimp only [varCell, LoopCodeWide.counterVar]; split <;> (try split) <;> rfl)
        · have := (head.inv.allocated.slots n (List.mem_flatMap.2 ⟨c, hc, hn⟩)).1
          have := growsHi.slots; omega)
      (by simp [destWrites])
  have slotsHi : r.code.afterHi.nextSlot + 9 ≤ r.code.inBody.nextSlot := ok.code.home.grows.slots
  refine
    ⟨inv.pop.realloc head.inv.allocated,
      ent.keeps.then (keeps.pop (ok.freshHome.mono growsHi)).weaken,
      by rw [kept _ (Nat.le_refl _) (by omega)]; exact ent.cLo,
      by rw [kept _ (Nat.le_succ _) (by dsimp [LoopCodeWide.cHi]; omega)]; exact ent.cHi,
      by rw [kept _ (by dsimp [LoopCodeWide.bLo]; omega) (by dsimp [LoopCodeWide.bLo]; omega)]; exact ent.bLo,
      by rw [kept _ (by dsimp [LoopCodeWide.bHi]; omega) (by dsimp [LoopCodeWide.bHi]; omega)]; exact ent.bHi⟩

private theorem LoopRunWide.Ok.bodyAgrees {r : LoopRunWide} (ok : r.Ok) :
    Agrees (r.code.bodyScope r.low.scope) r.bodyCtx :=
  let h := ok.agrees.push (.scalar .u64) r.code.home (binder := .counter) (writable := false) rfl
  { h with inLoop := rfl }

private theorem LoopRunWide.Head.next {r : LoopRunWide} {i : Nat} {st : State}
    {fst : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    (∃ st' fst', Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧ r.Head (i + 1) st' fst') ∨
      ∃ o, Ends r.run.flat r.code.iteration fst o ∧ (∀ s, o ≠ .branch 0 s) ∧ r.done o := by
  obtain ⟨fstT, rTest, freshT, htest, hcLo, hcHi, hbLo, hbHi⟩ := head.test ok
  simp only [below, ite_true] at htest
  obtain ⟨fstS, rStore, ent⟩ := head.enter ok below freshT hcLo hcHi hbLo hbHi
  have pre :
      ∀ {rest : List Flat.Stmt} {out : Flat.Outcome Width.w32.bits},
        Ends r.run.flat (seqs (.block r.code.inner :: rest)) fstS out →
        Ends r.run.flat
          (seqs
            (.bin r.code.ltHi .ult (.slot r.code.cHi) (.slot r.code.bHi) ::
              .bin r.code.eqHi .eq (.slot r.code.cHi) (.slot r.code.bHi) ::
              .bin r.code.ltLo .ult (.slot r.code.cLo) (.slot r.code.bLo) ::
              .bin r.code.test .band (.slot r.code.eqHi) (.slot r.code.ltLo) ::
              .bin r.code.test .bor (.slot r.code.ltHi) (.slot r.code.test) ::
              .ite (.slot r.code.test) .skip (.br 1) :: r.code.store :: .block r.code.inner :: rest))
          fst out := fun {rest out} ends =>
    rTest
      (Ends.seqs_cons
        (Reaches.ite_true
          (by simp [Flat.Operand.eval, htest, ← BitVec.toNat_inj, Width.bits, Width.w32])
          (Reaches.skip _))
        (Ends.seqs_cons rStore ends))
  obtain ⟨n, count⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
  have iterate := head.iterate; have sound := head.sound
  simp only [count, Exp.iterate] at iterate
  simp only [count, Borrow.NoAlias.visitIterate, List.mem_append] at sound
  cases evalBody : r.body.eval r.run.core (st.push (.scalar .u64 i)) with
  | none => simp [evalBody] at iterate
  | some outB =>
    obtain ⟨tyBody, typed⟩ := ok.typed
    obtain ⟨fuel, finish⟩ :=
      ok.sim r.run r.bodyLow (r.bodyChk tyBody) _ fstS outB
        ⟨ok.code.body, by simpa [ok.code.after, LoopRunWide.bodyLow] using ok.fits, by
          simpa [ok.code.after, LoopRunWide.bodyLow] using ok.workFits, typed, ok.borrowed,
          ok.bodyAgrees, ok.callees, ent.inv, fun v m => sound v (.inl m), fun _ _ => DestOk.none⟩
        evalBody
    simp only [evalBody, Outcome.pop] at iterate sound
    replace finish :
      Finish r.run (r.code.bodyScope r.low.scope) r.code.inBody tyBody .none fstS outB
        (Flat.exec r.run.flat fuel r.code.inner fstS) := finish
    generalize exec : Flat.exec r.run.flat fuel r.code.inner fstS = flatOut at finish
    obtain ⟨signal, stB⟩ := outB
    have goOn :
      ∀ fstB,
        Flat.exec r.run.flat fuel r.code.inner fstS ≠ .outOfFuel →
          blockExit (Flat.exec r.run.flat fuel r.code.inner fstS) = .normal fstB →
          Keeps r.run (r.code.bodyScope r.low.scope) r.code.inBody tyBody .none fstS fstB ∧
            Inv r.run (r.code.bodyScope r.low.scope) r.code.inBody stB fstB →
          Exp.iterate (fun i st => Option.map Outcome.pop
            (r.body.eval r.run.core (st.push (.scalar .u64 i)))) n (i + 1) stB.pop = some r.out →
          (∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep
            (fun i st => Option.map Outcome.pop (r.body.eval r.run.core (st.push (.scalar .u64 i))))
            n (i + 1) stB.pop,
            VisitOk .w32 r.run.core visit) →
          ∃ st' fst',
            Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧ r.Head (i + 1) st' fst' :=
      fun fstB fueled ends body iterate' sound' => by
      have left := ent.leave ok head body
      have hb := ok.grows.1.slots
      dsimp only [LoopCodeWide.cLo, LoopCodeWide.cHi, LoopCodeWide.bLo, LoopCodeWide.bHi,
        LoopCodeWide.carry] at *
      let nextLo : Word Width.w32.bits := fstB.frame.slots r.code.cLo + BitVec.ofNat Width.w32.bits 1
      let carryVal : Word Width.w32.bits := if nextLo = BitVec.ofNat Width.w32.bits 0 then 1 else 0
      let nextHi : Word Width.w32.bits := fstB.frame.slots r.code.cHi + carryVal
      let f₁ : Flat.State Width.w32.bits := { fstB with frame := fstB.frame.set r.code.cLo nextLo }
      let f₂ : Flat.State Width.w32.bits := { f₁ with frame := f₁.frame.set r.code.carry carryVal }
      let f₃ : Flat.State Width.w32.bits := { f₂ with frame := f₂.frame.set r.code.cHi nextHi }
      have r₁ : Reaches r.run.flat (.bin r.code.cLo .add (.slot r.code.cLo) (.imm 1)) fstB f₁ :=
        Reaches.bin _ _ _ _ _
      have r₂ : Reaches r.run.flat (.bin r.code.carry .eq (.slot r.code.cLo) (.imm 0)) f₁ f₂ := by
        simpa only [f₂, f₁, carryVal, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots,
          ite_true] using Reaches.bin f₁ r.code.carry .eq (.slot r.code.cLo) (.imm 0)
      have r₃ : Reaches r.run.flat (.bin r.code.cHi .add (.slot r.code.cHi) (.slot r.code.carry)) f₂ f₃ := by
        simpa only [f₃, f₂, f₁, nextHi, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots,
          show r.code.cHi ≠ r.code.carry by dsimp [LoopCodeWide.cHi, LoopCodeWide.carry]; omega,
          show r.code.cHi ≠ r.code.cLo by dsimp [LoopCodeWide.cHi, LoopCodeWide.cLo]; omega,
          ite_false, ite_true] using Reaches.bin f₂ r.code.cHi .add (.slot r.code.cHi) (.slot r.code.carry)
      have onlyF : OnlyFresh r.low.before fstB f₃ :=
        ((OnlyFresh.set (by dsimp [LoopCodeWide.cLo]; omega) nextLo).trans
          (OnlyFresh.set (fst := f₁) (by dsimp [LoopCodeWide.carry]; omega) carryVal)).trans
          (OnlyFresh.set (fst := f₂) (by dsimp [LoopCodeWide.cHi]; omega) nextHi)
      have hNextLo : f₃.frame.slots r.code.cLo = BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) := by
        have h : nextLo = BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) := by
          simp [nextLo, left.cLo, BitVec.ofNat_add_ofNat]
          rw [← BitVec.toNat_inj]; simp [BitVec.toNat_ofNat, Width.bits, Width.w32]
        simp [f₃, f₂, f₁, Frame.set_slots,
          show r.code.cLo ≠ r.code.cHi by dsimp [LoopCodeWide.cLo, LoopCodeWide.cHi]; omega,
          show r.code.cLo ≠ r.code.carry by dsimp [LoopCodeWide.cLo, LoopCodeWide.carry]; omega, h]
      have hNextHi : f₃.frame.slots r.code.cHi = BitVec.ofNat Width.w32.bits ((i + 1) / 2 ^ 32) := by
        have hcar : carryVal = if (i + 1) % 2 ^ 32 = 0 then 1 else 0 := by
          have h1 : nextLo = BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) := by
            simp [nextLo, left.cLo, BitVec.ofNat_add_ofNat]
            rw [← BitVec.toNat_inj]; simp [BitVec.toNat_ofNat, Width.bits, Width.w32]
          dsimp only [carryVal]; rw [h1]
          have h0 :
              (BitVec.ofNat Width.w32.bits ((i + 1) % 2 ^ 32) = BitVec.ofNat Width.w32.bits 0) ↔
                ((i + 1) % 2 ^ 32 = 0) := by
            simp only [Width.bits, Width.w32]
            exact ofNat_eq_iff ((i + 1) % 2 ^ 32) 0 (Nat.mod_lt _ (by decide)) (by decide)
          simp only [h0]
        have hdiv : (i + 1) / 2 ^ 32 = i / 2 ^ 32 + if (i + 1) % 2 ^ 32 = 0 then 1 else 0 := by
          have := Nat.div_add_mod i (2 ^ 32)
          have := Nat.div_add_mod (i + 1) (2 ^ 32)
          have : i % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          have : (i + 1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          by_cases h : (i + 1) % 2 ^ 32 = 0 <;> simp [h] <;> omega
        simp only [f₃, Frame.set_slots, ite_true, nextHi, left.cHi, hcar]
        by_cases h : (i + 1) % 2 ^ 32 = 0
        · simp only [h, ↓reduceIte, hdiv]
          rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat]
          simp [Width.bits, Width.w32, Nat.mod_add_mod]
        · simp [hdiv, h]
      have hn : r.upper - (i + 1) = n := by omega
      exact
        ⟨stB.pop, f₃,
          pre
            (Ends.seq_normal (ends ▸ Ends.block ⟨fueled, fuel, rfl⟩).2
              (Ends.seqs_cons r₁ (Ends.seqs_cons r₂ (Ends.seqs_cons r₃ (Ends.br _ 0))))),
          ⟨onlyF.inv left.inv, left.keeps.then onlyF.keeps, hNextLo, hNextHi,
            by simp [f₃, f₂, f₁, Frame.set_slots,
              show r.code.bLo ≠ r.code.cHi by dsimp [LoopCodeWide.bLo, LoopCodeWide.cHi]; omega,
              show r.code.bLo ≠ r.code.carry by dsimp [LoopCodeWide.bLo, LoopCodeWide.carry]; omega,
              show r.code.bLo ≠ r.code.cLo by dsimp [LoopCodeWide.bLo, LoopCodeWide.cLo]; omega, left.bLo],
            by simp [f₃, f₂, f₁, Frame.set_slots,
              show r.code.bHi ≠ r.code.cHi by dsimp [LoopCodeWide.bHi, LoopCodeWide.cHi]; omega,
              show r.code.bHi ≠ r.code.carry by dsimp [LoopCodeWide.bHi, LoopCodeWide.carry]; omega,
              show r.code.bHi ≠ r.code.cLo by dsimp [LoopCodeWide.bHi, LoopCodeWide.cLo]; omega, left.bHi]⟩,
          by have := ok.upper; omega, by rwa [hn], fun v m => sound' v (by rwa [hn] at m)⟩
    cases flatOut with
    | normal fstB =>
      obtain ⟨keeps, rest⟩ := finish
      cases signal with
      | normal v =>
        exact .inl (goOn fstB (by simp [exec]) (by simp [exec, blockExit]) ⟨keeps, rest.2.1⟩
          iterate fun visit m => sound visit (.inr m))
      | _ => exact rest.elim
    | branch depth fstB =>
      obtain ⟨keeps, signalEq, inv⟩ := finish
      rcases signalEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Outcome.pop] at iterate; have left := ent.leave ok head ⟨keeps, inv⟩
        exact .inr
          ⟨.branch 1 fstB,
            pre (Ends.seqs_stop (Ends.block ⟨(by simp [exec]), fuel, exec⟩)
              (by simp)),
            (by simp),
            by
              simp only [LoopRunWide.done, blockExit, loopExit, ← iterate]
              exact finish_unit left.inv left.keeps ok.dest⟩
      · exact .inl (goOn fstB (by simp [exec]) (by simp [exec, blockExit]) ⟨keeps, inv⟩
          iterate fun visit m => sound visit (.inr m))
    | ret vals fstB =>
      obtain ⟨v, rfl, returns, inv⟩ := finish; simp [Outcome.pop] at iterate
      exact .inr
        ⟨.ret vals fstB,
          pre (Ends.seqs_stop (Ends.block ⟨(by simp [exec]), fuel, exec⟩)
            (by simp)),
          (by simp),
          by
            simp only [LoopRunWide.done, blockExit, loopExit, ← iterate]
            exact
              ⟨v, rfl, returns,
                (Inv.pop (nv := r.code.counterVar)
                  (inv.withLoop (r.low.scope.push r.code.counterVar).inLoop)).realloc
                  head.inv.allocated⟩⟩
    | stuck
    | outOfFuel => exact finish.elim

private theorem LoopRunWide.Head.loop {r : LoopRunWide} {l : Nat} {st : State}
    {fst : Flat.State Width.w32.bits} (ok : r.Ok) (head : r.Head l st fst) :
    ∃ o, Ends r.run.flat (.loop r.code.iteration) fst (loopExit o) ∧ r.done o :=
  Ends.loop (fun k f => ∃ s, r.Head (l + k) s f) r.done (r.upper - l)
    (fun k f _ ⟨s, head⟩ => by
      by_cases below : l + k < r.upper
      · rcases head.next ok below with ⟨s', f', ends, head'⟩ | stop
        · exact .inl ⟨by omega, f', ends, s', by rw [← Nat.add_assoc]; exact head'⟩
        · exact .inr stop
      · exact .inr (head.exit ok (by omega)))
    0 fst (Nat.zero_le _) ⟨st, head⟩

/-- A loop simulates when its body does: after the bounds' code, `LoopRun.Head.loop` runs the
Flat `loop` against `Exp.iterate`. -/
public theorem loop_sim (width : Width) {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (sim : ExpSim width body) : ExpSim width (.loop ty lo hi limit body) := by
  intro run low chk st fst out before eval
  obtain ⟨tyUnit, counterTy, tyBody, typed⟩ := typed_loop before.typed
  have coreWidth := before.inv.runOk.coreWidth
  simp only [Exp.eval, coreWidth] at eval
  cases loEval : lo.evalScalar width st.cells ty with
  | none => simp [loEval] at eval
  | some l =>
    cases hiEval : hi.evalScalar width st.cells ty with
    | none => simp [loEval, hiEval] at eval
    | some h =>
      simp only [loEval, hiEval] at eval; split at eval; rotate_left; · simp at eval
      next within =>
        have invT := before.inv.tick; have loVal := Atom.evalScalar_eval loEval
        have hiVal := Atom.evalScalar_eval hiEval
        by_cases hwide : width.bytes < ty.bytes width
        · have hw32 : width = .w32 ∧ ty = .u64 := by
            rcases width.valid with hw | hw
            · have w32 : width = .w32 := by cases width; simp at hw; subst hw; rfl
              rcases counterTy with rfl | rfl
              · simp [Scalar.bytes, w32] at hwide
              · exact ⟨w32, rfl⟩
            · exfalso
              rcases counterTy with rfl | rfl <;> simp [Scalar.bytes, Width.bytes, hw] at hwide
          obtain ⟨rfl, rfl⟩ := hw32
          have sw32 : low.scope.width = .w32 := before.inv.scopeWidth
          obtain ⟨c, codeOk⟩ := lowered_loop_wide sw32 rfl before.lowered
          have growsLo := grows_atomWide _ _ _ _ _ codeOk.lo
          have growsHi := grows_atomWide _ _ _ _ _ codeOk.hi
          obtain ⟨fst₁, execLo, freshLo, loLoW, loHiW⟩ := atomWide_word invT codeOk.lo loVal hwide
          obtain ⟨fst₂, execHi, freshHi, hiLoW, hiHiW⟩ :=
            atomWide_word ((freshLo.inv invT).realloc (before.inv.allocated.grow growsLo))
              codeOk.hi hiVal hwide
          let fst₃ : Flat.State Width.w32.bits := { fst₂ with frame := fst₂.frame.set c.bLo (c.hiLo.eval fst₂.frame) }
          let fst₄ : Flat.State Width.w32.bits := { fst₃ with frame := fst₃.frame.set c.bHi (c.hiHi.eval fst₃.frame) }
          let fst₅ : Flat.State Width.w32.bits := { fst₄ with frame := fst₄.frame.set c.cLo (c.loLo.eval fst₄.frame) }
          let fst₆ : Flat.State Width.w32.bits := { fst₅ with frame := fst₅.frame.set c.cHi (c.loHi.eval fst₅.frame) }
          have fresh : low.before.nextSlot ≤ c.afterHi.nextSlot := (growsLo.trans growsHi).slots
          have hbBelow := atomWide_below ((freshLo.inv invT).realloc (before.inv.allocated.grow growsLo)) hiVal codeOk.hi
          have hlBelow := atomWide_below before.inv loVal codeOk.lo
          have hloLo : c.loLo.eval fst₄.frame = BitVec.ofNat Width.w32.bits (l % 2 ^ 32) := by
            have h1 : c.loLo.eval fst₄.frame = c.loLo.eval fst₁.frame :=
              (freshHi.trans
                ((OnlyFresh.set (n := c.afterHi.nextSlot + 2) (by have := growsHi.slots; omega) _).trans
                  (OnlyFresh.set (n := c.afterHi.nextSlot + 3) (by have := growsHi.slots; omega) _))).operand
                (fun k hk => hlBelow k (by simp [hk, operandSlots]))
            rw [h1]; simpa [Width.bits, Width.w32] using loLoW
          have hloHi : c.loHi.eval fst₅.frame = BitVec.ofNat Width.w32.bits (l / 2 ^ 32) := by
            have h1 : c.loHi.eval fst₅.frame = c.loHi.eval fst₁.frame :=
              (freshHi.trans
                (((OnlyFresh.set (n := c.afterHi.nextSlot + 2) (by have := growsHi.slots; omega) _).trans
                  (OnlyFresh.set (n := c.afterHi.nextSlot + 3) (by have := growsHi.slots; omega) _)).trans
                  (OnlyFresh.set (n := c.afterHi.nextSlot) (by have := growsHi.slots; omega) _))).operand
                (fun k hk => hlBelow k (by simp [hk, operandSlots]))
            rw [h1]; simpa [Width.bits, Width.w32] using loHiW
          have small : ∀ {a : Atom} {x : Nat}, a.eval .w32 st.cells = some (.scalar .u64 x) → x < 2 ^ 64 :=
            fun {a x} ha => by simpa [Scalar.size] using before.inv.atom_lt ha
          let r : LoopRunWide := ⟨run, low, chk, c, lo, hi, limit, body, fst, out, h⟩
          have ok : r.Ok :=
            { code := codeOk, sim, fits := before.fits, workFits := before.workFits,
              typed := ⟨tyBody, typed⟩
              borrowed := by
                obtain ⟨_, h'⟩ := before.borrowed
                obtain ⟨-, -, -, -, r', body', -⟩ := by
                  simpa only [Borrow.borrowExp, except_bind_ok] using h'
                exact ⟨r', (Borrow.borrowExp_inLoop _ _ _ _ _ _).trans body'⟩
              agrees := before.agrees, dest := before.dest .unit tyUnit
              callees :=
                before.callees.mono
                  ⟨fun x hx => by simpa [callSites] using hx,
                    fun x hx => by simpa [externSites] using hx,
                    fun x hx => by simpa [syscallSites] using hx⟩
              upper := small hiVal }
          have only : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₆ :=
            (freshLo.trans (freshHi.mono growsLo.slots)).trans
              ((((OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 2 by omega) _).trans
                (OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 3 by omega) _)).trans
                (OnlyFresh.set fresh _)).trans
                (OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _))
          obtain ⟨o, ends, done⟩ :=
            LoopRunWide.Head.loop ok
              { inv := only.inv invT, small := small loVal, iterate := eval,
                keeps := Keeps.tick.then only.keeps
                cLo := by
                  dsimp only [r]
                  simp only [fst₆, fst₅, Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi,
                    show c.afterHi.nextSlot ≠ c.afterHi.nextSlot + 1 by omega, ite_false]
                  exact hloLo
                cHi := by dsimp only [r]; simp only [fst₆, Frame.set_slots, ite_true]; exact hloHi
                bLo := by
                  dsimp only [r]
                  simp only [fst₆, fst₅, fst₄, fst₃, Frame.set_slots, LoopCodeWide.bLo,
                    LoopCodeWide.cHi, LoopCodeWide.cLo, LoopCodeWide.bHi,
                    show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot + 1 by omega,
                    show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot by omega,
                    show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot + 3 by omega,
                    ite_false, ite_true]
                  simpa [Width.bits, Width.w32] using hiLoW
                bHi := by
                  dsimp only [r]
                  simp only [fst₆, fst₅, fst₄, Frame.set_slots, LoopCodeWide.bHi,
                    LoopCodeWide.cHi, LoopCodeWide.cLo,
                    show c.afterHi.nextSlot + 3 ≠ c.afterHi.nextSlot + 1 by omega,
                    show c.afterHi.nextSlot + 3 ≠ c.afterHi.nextSlot by omega,
                    ite_false, ite_true]
                  have h1 : c.hiHi.eval fst₃.frame = c.hiHi.eval fst₂.frame :=
                    (OnlyFresh.set (n := c.afterHi.nextSlot + 2) (by have := growsHi.slots; omega) _).operand
                      (fun k hk => hbBelow k (by simp [hk, operandSlots]))
                  rw [h1]; simpa [Width.bits, Width.w32] using hiHiW
                sound := fun visit mem =>
                  before.sound visit
                    (by
                      rw [Borrow.NoAlias.visits.eq_def]
                      simp only [coreWidth, loEval, hiEval, within, ite_true]
                      exact List.mem_cons_of_mem _ mem) }
          obtain ⟨fueled, fuel, exec⟩ :=
            Ends.seqs_cons (Reaches.tick fst 1)
              (Ends.seqs_cons execLo
                (Ends.seqs_cons execHi
                  (Ends.seqs_cons (Reaches.mov fst₂ c.bLo c.hiLo)
                    (Ends.seqs_cons (Reaches.mov fst₃ c.bHi c.hiHi)
                      (Ends.seqs_cons (Reaches.mov fst₄ c.cLo c.loLo)
                        (Ends.seqs_cons (ys := []) (Reaches.mov fst₅ c.cHi c.loHi)
                          (Ends.block ends)))))))
          exact ⟨fuel, by rw [codeOk.code, exec, tyUnit]; exact done⟩
        · have hnw : ¬ (low.scope.width.bytes < ty.bytes low.scope.width) := by
            rw [before.inv.scopeWidth]; exact hwide
          obtain ⟨c, codeOk⟩ := lowered_loop hnw before.lowered
          have growsLo := grows_atomOperand _ _ _ _ _ codeOk.lo
          have growsHi := grows_atomOperand _ _ _ _ _ codeOk.hi
          obtain ⟨fuelLo, fst₁, execLo, freshLo, loWord⟩ := atomOperand_word invT codeOk.lo loVal
          obtain ⟨fuelHi, fst₂, execHi, freshHi, hiWord⟩ :=
            atomOperand_word ((freshLo.inv invT).realloc (before.inv.allocated.grow growsLo))
              codeOk.hi hiVal
          have notI32 : ty ≠ .i32 := by rcases counterTy with rfl | rfl <;> decide
          rw [Scalar.word_of_ne width notI32] at loWord hiWord
          let fst₃ : Flat.State width.bits :=
            { fst₂ with frame := fst₂.frame.set c.bound (c.hiOp.eval fst₂.frame) }
          let fst₄ : Flat.State width.bits :=
            { fst₃ with frame := fst₃.frame.set c.counter (c.loOp.eval fst₃.frame) }
          have loKept : c.loOp.eval fst₃.frame = BitVec.ofNat width.bits l := by
            rw [← loWord,
              (freshHi.trans
                    (OnlyFresh.set (n := c.afterHi.nextSlot + 1)
                      (by have := growsHi.slots; omega) _)).operand
                fun k hk => atomOperand_below before.inv (hk ▸ codeOk.lo)]
          have hle : ty.size width ≤ 2 ^ width.bits := by
            have hnb : ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hwide
            rcases width.valid with hw | hw <;> rcases counterTy with rfl | rfl <;>
              simp [Scalar.bytes, Scalar.size, Width.bytes, hw] at hnb ⊢
          have small := fun {a : Atom} {x : Nat} (h : a.eval width st.cells = some (.scalar ty x)) =>
            Nat.lt_of_lt_of_le (before.inv.atom_lt h) hle
          let r : LoopRun width := ⟨run, low, chk, c, ty, lo, hi, limit, body, fst, out, h⟩
          have fresh : low.before.nextSlot ≤ c.afterHi.nextSlot := (growsLo.trans growsHi).slots
          have ok : r.Ok :=
            { code := codeOk, sim, fits := before.fits, workFits := before.workFits,
              typed := ⟨tyBody, typed⟩
              borrowed := by
                obtain ⟨_, h'⟩ := before.borrowed
                obtain ⟨-, -, -, -, r', body', -⟩ := by
                  simpa only [Borrow.borrowExp, except_bind_ok] using h'
                exact ⟨r', (Borrow.borrowExp_inLoop _ _ _ _ _ _).trans body'⟩
              agrees := before.agrees, dest := before.dest .unit tyUnit
              callees :=
                before.callees.mono
                  ⟨fun x h => by simpa [callSites] using h, fun x h => by simpa [externSites] using h,
                    fun x h => by simpa [syscallSites] using h⟩
              scopeWidth := before.inv.scopeWidth, notI32, upper := small hiVal
              counterSize :=
                show ty.size width = _ by
                  have hnb : ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hwide
                  rcases width.valid with hw | hw <;> rcases counterTy with rfl | rfl <;>
                    simp [Scalar.bytes, Scalar.size, Width.bytes, hw] at hnb ⊢ }
          have only : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₄ :=
            (freshLo.trans (freshHi.mono growsLo.slots)).trans
              ((OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
                (OnlyFresh.set fresh _))
          obtain ⟨o, ends, done⟩ :=
            LoopRun.Head.loop (l := l) ok
              { inv := only.inv invT, small := small loVal, iterate := eval,
                keeps := Keeps.tick.then only.keeps
                counter := show fst₄.frame.slots c.counter = _ by simp [fst₄, loKept]
                bound :=
                  show fst₄.frame.slots c.bound = BitVec.ofNat width.bits h by
                    simp [fst₄, fst₃, hiWord]
                sound := fun visit mem =>
                  before.sound visit
                    (by
                      rw [Borrow.NoAlias.visits.eq_def]
                      simp only [coreWidth, loEval, hiEval, within, ite_true]
                      exact List.mem_cons_of_mem _ mem) }
          obtain ⟨fueled, fuel, exec⟩ :=
            Ends.seqs_cons (Reaches.tick fst 1)
              (Ends.seqs_cons ⟨fuelLo, execLo⟩
                (Ends.seqs_cons ⟨fuelHi, execHi⟩
                  (Ends.seqs_cons (Reaches.mov fst₂ c.bound c.hiOp)
                    (Ends.seqs_cons (ys := []) (Reaches.mov fst₃ c.counter c.loOp)
                      (Ends.block ends)))))
          exact
            ⟨fuel, by
              rw [codeOk.code, exec, tyUnit]; exact done⟩

end Millipede.Lower.Sim
