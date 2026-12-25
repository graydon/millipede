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

/-- How `lower` lowers a loop. -/
private theorem lowered_loop {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {low : Lowered}
    (h :
      lowerExp low.scope (.loop ty lo hi limit body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
  obtain
    ⟨⟨loCode, loOp⟩, afterLo, loOk, ⟨hiCode, hiOp⟩, afterHi, hiOk, _, _, ⟨rfl, rfl⟩, _, _,
      ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rest⟩ :=
    by simpa only [lowerExp_loop, M.bind_ok, freshSlot_ok] using h
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  cases hb : borrowsAt 0 body <;>
    simp only [hb, Bool.false_eq_true, ite_false, ite_true, M.bind_ok, M.pure_ok,
      freshSlot_ok] at inner
  · obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk, codeEq, rfl⟩ := inner
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, loOk, hiOk, by
        simp [CounterHome, LoopCode.afterSlots, hb], innerOk, after, codeEq.symm⟩
  · obtain
      ⟨off, _, offOk, _, _, ⟨rfl, rfl⟩, w, _, wOk, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk,
        codeEq, rfl⟩ :=
      inner
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, loOk, hiOk, by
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
  cases dest <;> simp [destCell, destFits, Ty.isWord] at hc fits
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
  /-- words are 64 bits wide -/
  bits : width.bits = 64
  /-- the counter is a `usize` or a word, whose numbers are those below `2 ^ 64` -/
  counterSize : r.ty.size width = 2 ^ 64
  /-- the upper bound is below `2 ^ 64` -/
  upper : r.upper < 2 ^ 64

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
  /-- the counter is below `2 ^ 64` -/
  small : i < 2 ^ 64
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
    ok.bits, Nat.mod_eq_of_lt head.small, Nat.mod_eq_of_lt ok.upper] using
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
    simp only [varCell, LoopCode.counterVar, homeEq, Cell.slots, List.mem_singleton] at hn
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
  have growsHi := ok.grows.1; have bits := ok.bits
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
      varCell r.run.dataAddr (r.code.counterVar r.ty) =
        ⟨.scalar r.ty, .mem (r.run.dataAddr + off), false⟩ := by
      simp [varCell, LoopCode.counterVar, homeEq]
    obtain ⟨apart, -, ends, -, writable, free⟩ :=
      ok.freshHome.span invT (s := ⟨r.run.dataAddr + off, (Ty.scalar r.ty).size width, false⟩)
        (by
          rw [vc]; rfl)
    have ends : r.run.dataAddr + off + r.ty.bytes width ≤ 2 ^ width.bits := ends
    have pos : 0 < r.ty.bytes width := by cases h : r.ty <;> simp [Scalar.bytes, Width.bytes, bits]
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
      Nat.mod_eq_of_lt
          (show i < 2 ^ width.bits by
            rw [bits]; exact head.small)] at reachStore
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
        (varCell r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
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
    have notI32 : r.ty ≠ .i32 := fun h => by
      have := ok.counterSize; simp [h, Scalar.size] at this
    have holds :
      Holds width (homeIn r.run r.low.scope) { fst with frame := fst.frame.set r.code.test 1 }
        (varCell r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      simp only [varCell, LoopCode.counterVar, homeEq]
      exact
        ⟨by simp [Ty.admits, ok.counterSize, head.small], _, rfl, by
          simp [head.counter, Scalar.word_of_ne notI32]⟩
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
                simp [varCell, LoopCode.counterVar]; split <;> rfl)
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
        (Reaches.ite_true (by simp [Flat.Operand.eval, ← BitVec.toNat_inj, ok.bits])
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
      · simp only [Option.some.injEq] at iterate; have left := ent.leave ok head ⟨keeps, inv⟩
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
      obtain ⟨v, rfl, returns, inv⟩ := finish; simp only [Option.some.injEq] at iterate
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

/-- A loop simulates when its body does: after the bounds' code, `LoopRun.Head.loop` runs the
Flat `loop` against `Exp.iterate`. -/
public theorem loop_sim (width : Width) {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (sim : ExpSim width body) : ExpSim width (.loop ty lo hi limit body) := by
  intro run low chk st fst out before eval
  obtain ⟨c, codeOk⟩ := lowered_loop before.lowered;
  obtain ⟨tyUnit, counterTy, tyBody, typed⟩ := typed_loop before.typed
  have coreWidth := before.inv.runOk.coreWidth; have bits := before.inv.runOk.bits
  simp only [Exp.eval, coreWidth] at eval
  cases loEval : lo.evalScalar width st.cells ty with
  | none => simp [loEval] at eval
  | some l =>
    cases hiEval : hi.evalScalar width st.cells ty with
    | none => simp [loEval, hiEval] at eval
    | some h =>
      simp only [loEval, hiEval] at eval; split at eval; rotate_left; · simp at eval
      next within =>
        have invT := before.inv.tick; have loVal := Atom.evalScalar_eval loEval;
        have hiVal := Atom.evalScalar_eval hiEval
        have growsLo := grows_atomOperand _ _ _ _ _ codeOk.lo;
        have growsHi := grows_atomOperand _ _ _ _ _ codeOk.hi
        obtain ⟨fuelLo, fst₁, execLo, freshLo, loWord⟩ := atomOperand_word invT codeOk.lo loVal
        obtain ⟨fuelHi, fst₂, execHi, freshHi, hiWord⟩ :=
          atomOperand_word ((freshLo.inv invT).realloc (before.inv.allocated.grow growsLo))
            codeOk.hi hiVal
        have notI32 : ty ≠ .i32 := by rcases counterTy with rfl | rfl <;> decide
        rw [Scalar.word_of_ne notI32] at loWord hiWord
        let fst₃ : Flat.State width.bits :=
          { fst₂ with frame := fst₂.frame.set c.bound (c.hiOp.eval fst₂.frame) }
        let fst₄ : Flat.State width.bits :=
          { fst₃ with frame := fst₃.frame.set c.counter (c.loOp.eval fst₃.frame) }
        have loKept : c.loOp.eval fst₃.frame = BitVec.ofNat width.bits l := by
          rw [← loWord,
            (freshHi.trans
                  (OnlyFresh.set (n := c.afterHi.nextSlot + 1)
                    (by
                      have := growsHi.slots; omega)
                    _)).operand
              fun k hk => atomOperand_below before.inv (hk ▸ codeOk.lo)]
        have small := fun {a : Atom} {x : Nat} (h : a.eval width st.cells = some (.scalar ty x)) =>
          Nat.lt_of_lt_of_le (before.inv.atom_lt h) (Scalar.size_le_64 bits ty)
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
            scopeWidth := before.inv.scopeWidth, bits, upper := small hiVal
            counterSize :=
              show ty.size width = _ by
                rcases counterTy with rfl | rfl <;> simp [Scalar.size, bits] }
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
                    rw [Borrow.NoAlias.visits.eq_def];
                    simp only [coreWidth, loEval, hiEval, within, ite_true];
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
