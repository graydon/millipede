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

The simulation tower is proved once over a parametric `CounterRep width ty` (`ParamLoop.Head.exit`,
`enter`, `leave`, `prefix`, `advance`, `dispatchBody`, `next`, and `loop`) and instantiated for
single-word counters (`LoopCode` / `LoopRun`, re-exporting `LoopRun.Head.enter`,
`LoopRun.Entered.leave`, and `LoopRun.Head.prefix` for `LowerCtExpr`) and split 64-bit counters on
32-bit targets (`LoopCodeWide`).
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
  simp only [Check.typeOf] at h
  obtain ⟨_, hLo⟩ := simExBind_ok h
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

/-- `Inv` does not read whether the code is inside a loop. -/
private theorem inv_withLoop {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (b : Bool) :
    Inv c.run { c.scope with inLoop := b } c.alloc c.state c.flatState :=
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

/-- A run's first visit is the term's own. -/
public theorem visits_self (ctx : Core.Ctx) (e : Exp) (st : State) :
    (⟨e, st⟩ : Borrow.NoAlias.Visit) ∈ Borrow.NoAlias.visits ctx e st := by
  cases e <;> simp [Borrow.NoAlias.visits]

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

/-- Proof obligations connecting `BorrowedCounterData` to a borrowed loop counter's frame home and
store sequence. This is proof-only evidence. -/
private structure BorrowedHomeOk (width : Width) (ty : Scalar) (afterSlots inBody : Alloc)
    (home : Home) (store expectedStore : Flat.Stmt) (memBytes : Nat) (b : BorrowedCounterData) :
    Prop where
  /-- `allocData` allocates the counter in the data block -/
  alloc : allocData width (.scalar ty) afterSlots = .ok (b.off, b.afterAlloc)
  /-- address slot is `b.afterAlloc.nextSlot` -/
  slotEq : b.addrSlot = b.afterAlloc.nextSlot
  /-- body allocator bumps past the address slot -/
  inBodyEq : inBody = { b.afterAlloc with nextSlot := b.addrSlot + 1 }
  /-- store access width matches `memBytes` -/
  widthEq : b.memWidth.bytes = memBytes
  /-- counter home is `.frame b.off` -/
  homeEq : home = .frame b.off
  /-- store code matches the expected frame-store sequence -/
  storeEq : store = expectedStore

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
  obtain ⟨_, h1⟩ := simExBind_ok h'
  obtain ⟨_, h2⟩ := simExBind_ok h1.2
  obtain ⟨r', h3⟩ := simExBind_ok h2.2
  exact
    ⟨r',
      (Borrow.borrowExp_inLoop (ctx := chk.ctx.push (.scalar term.ty) .counter)
            ⟨true, chk.ctx.callable⟩ term.body).trans
        h3.1⟩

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

/-- Outcome of running `rep.testStmts` from `fst` to `fstT`. This is proof-only evidence. -/
private structure TestRunOut {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (ctx : Flat.Ctx width.bits) (before : Alloc) (i upper : Nat)
    (fst fstT : Flat.State width.bits) : Prop where
  /-- test statements reach `fstT` -/
  reach : Reaches ctx (seqs rep.testStmts) fst fstT
  /-- only temporaries above `before` changed -/
  fresh : OnlyFresh before fst fstT
  /-- test slot holds `1` iff `i < upper` -/
  testVal : fstT.frame.slots rep.testSlot = if i < upper then 1 else 0
  /-- counter and bound slots still hold `(i, upper)` -/
  holds : rep.holdsSlots i upper fstT.frame

/-- Outcome of running `rep.incStmts` from `fstB` to `fstNext`. This is proof-only evidence. -/
private structure IncRunOut {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (ctx : Flat.Ctx width.bits) (before : Alloc) (i upper : Nat)
    (fstB fstNext : Flat.State width.bits) : Prop where
  /-- increment statements reach `fstNext` -/
  reach : Reaches ctx (seqs rep.incStmts) fstB fstNext
  /-- only temporaries above `before` changed -/
  fresh : OnlyFresh before fstB fstNext
  /-- counter and bound slots hold `(i + 1, upper)` -/
  holds : rep.holdsSlots (i + 1) upper fstNext.frame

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
        rep.holdsSlots i upper fst.frame → ∃ fstT, TestRunOut rep run.flat before i upper fst fstT
  /-- executing `rep.incStmts` advances the counter from `i` to `i + 1` -/
  incRun :
    ∀ {i : Nat} {fstB : Flat.State width.bits},
      i < upper →
        rep.holdsSlots i upper fstB.frame →
        ∃ fstNext, IncRunOut rep run.flat before i upper fstB fstNext
  /-- executing `rep.store` populates the counter cell while keeping `Inv`, `Keeps`, and slots -/
  enterStore :
    ∀ {i : Nat} {st : State} {fst₀ fstT : Flat.State width.bits},
      i < ty.size width →
        Inv run scope rep.afterHi st fstT →
        Keeps run scope before none .none fst₀ fstT →
        rep.holdsSlots i upper fstT.frame →
        ∃ fstS, EnterStoreOut rep run scope before i upper st fst₀ fstT fstS

/-- Proof obligations for storing a borrowed counter into the data block via `enterFrame_shared`.
This is proof-only evidence. -/
private structure BorrowedStoreReq {width : Width} {ty : Scalar} (rep : CounterRep width ty)
    (run : Run width) (scope : Scope) (before : Alloc) (idx upper : Nat) (st : State)
    (fst₀ fstT : Flat.State width.bits) (borrowed : BorrowedCounterData) : Prop where
  /-- counter fits in `ty` -/
  small : idx < ty.size width
  /-- allocator grows from `before` to `rep.afterHi` -/
  growsHi : Alloc.Grows before rep.afterHi
  /-- counter home is fresh between `rep.afterHi` and `rep.inBody` -/
  freshHome : FreshHome run rep.afterHi rep.inBody rep.counterVar
  /-- `allocData` allocated the borrowed counter after header slots -/
  alloc : allocData width (.scalar ty) rep.afterSlots = .ok (borrowed.off, borrowed.afterAlloc)
  /-- counter home is `.frame borrowed.off` -/
  homeEq : rep.home = .frame borrowed.off
  /-- `holdsSlots` depends only on the reserved header slots -/
  holdsCongr :
    ∀ {f₁ f₂ : Flat.Frame width.bits},
      (∀ n,
          rep.afterHi.nextSlot ≤ n →
            n < rep.afterHi.nextSlot + rep.slotCount → f₂.slots n = f₁.slots n) →
        rep.holdsSlots idx upper f₁ → rep.holdsSlots idx upper f₂
  /-- state invariant holds in `fstT` at `rep.afterHi` -/
  invT : Inv run scope rep.afterHi st fstT
  /-- outer state from `fst₀` is kept in `fstT` -/
  keepsT : Keeps run scope before none .none fst₀ fstT
  /-- counter and bound slots hold `(idx, upper)` in `fstT` -/
  holdsT : rep.holdsSlots idx upper fstT.frame
  /-- store statements write `Memory.natBytes idx (ty.bytes width)` to `dataAddr + off` -/
  reach :
    FreshSpanOut run scope fstT ⟨run.dataAddr + borrowed.off, (Ty.scalar ty).size width, false⟩ →
      Reaches run.flat rep.store fstT
        { fstT with
          frame :=
            fstT.frame.set borrowed.afterAlloc.nextSlot
              (BitVec.ofNat width.bits (fstT.frame.dataAddr + borrowed.off))
          mem :=
            fstT.mem.writeBytes (run.dataAddr + borrowed.off)
              (Memory.natBytes idx (ty.bytes width)) }

section borrowedStore

-- word width and counter scalar type
variable {width : Width} {ty : Scalar}
-- counter representation, run, scope, and allocator before the loop
variable {rep : CounterRep width ty} {run : Run width} {scope : Scope} {before : Alloc}
-- iteration index, upper bound, Core state, and Flat states
variable {idx upper : Nat} {st : State} {fst₀ fstT : Flat.State width.bits}

/-- Shared borrowed-counter store lemma using `Inv.writeOnly` and `Keeps.writeOnly`, used by both
single-word and split 64-bit counters. -/
private theorem enterFrame_shared {b : BorrowedCounterData}
    (req : BorrowedStoreReq rep run scope before idx upper st fst₀ fstT b) :
    ∃ fstS, EnterStoreOut rep run scope before idx upper st fst₀ fstT fstS := by
  have hSlots := req.growsHi.slots
  have hTop := req.growsHi.top
  obtain ⟨offLe, -, tSlot⟩ := allocData_ok req.alloc
  dsimp only at offLe tSlot
  have vc :
    varCell width run.dataAddr rep.counterVar =
      ⟨.scalar ty, .mem (run.dataAddr + b.off), false⟩ := by
    simp [varCell, req.homeEq]
  have spanRaw :=
    req.freshHome.span req.invT (s := ⟨run.dataAddr + b.off, (Ty.scalar ty).size width, false⟩)
      (by simp [vc, Cell.span])
  have span :
    FreshSpanOut run scope fstT ⟨run.dataAddr + b.off, (Ty.scalar ty).size width, false⟩ := by
    constructor <;> grind
  let addr := BitVec.ofNat width.bits (fstT.frame.dataAddr + b.off)
  let bytes := Memory.natBytes idx (ty.bytes width)
  let fstF : Flat.State width.bits :=
    { fstT with frame := fstT.frame.set b.afterAlloc.nextSlot addr }
  let fstS : Flat.State width.bits :=
    { fstF with mem := fstT.mem.writeBytes (run.dataAddr + b.off) bytes }
  have hWrites := Memory.WritesOnly.writeBytes fstF.mem (run.dataAddr + b.off) bytes
  have invF : Inv run scope rep.afterHi st fstF :=
    (OnlyFresh.set (show rep.afterHi.nextSlot ≤ b.afterAlloc.nextSlot by omega) addr).inv req.invT
  have invS : Inv run scope rep.afterHi st fstS :=
    invF.writeOnly hWrites
      ⟨fun cell hc sp hsp => by
        rw [Span.disjoint_comm]
        have h := span.apart cell hc sp hsp
        simp only [Span.disjoint, bytes, Memory.natBytes_length, Ty.size, Ty.shape] at h ⊢
        exact h, fun x hx =>
        .inl
          (span.free x
            (by
              simp only [Span.contains, bytes, Memory.natBytes_length, Ty.size, Ty.shape] at hx ⊢
              exact hx))⟩
  have keepsS : Keeps run scope before none .none fst₀ fstS :=
    (req.keepsT.then
          (OnlyFresh.set (show before.nextSlot ≤ b.afterAlloc.nextSlot by omega) addr).keeps).then
      (Keeps.writeOnly hWrites
        (by
          simp only
          omega))
  have holdsCell :
    Holds width (homeIn run scope) fstS (varCell width run.dataAddr rep.counterVar)
      (.scalar ty idx) := by
    rw [vc]
    exact
      ⟨bytes, by simp [bytes, Ty.encodeIn, Ty.encode, req.small],
        readBytes_writeBytes_self fstT.mem _ bytes⟩
  have holdsS : rep.holdsSlots idx upper fstS.frame :=
    req.holdsCongr
      (fun n _ lt => by simp [fstS, fstF, Frame.set_slots, show n ≠ b.afterAlloc.nextSlot by omega])
      req.holdsT
  exact ⟨fstS, req.reach span, invS, holdsCell, keepsS, holdsS⟩

end borrowedStore

/-- Fixed data for one run of a parametric loop. This is data. -/
private structure ParamLoop (width : Width) (ty : Scalar) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered loop expression -/
  low : Lowered
  /-- checked loop expression -/
  chk : Checked
  /-- counter representation -/
  rep : CounterRep width ty
  /-- lowered loop body statement -/
  inner : Flat.Stmt
  /-- allocator state after lowering the body -/
  afterBody : Alloc
  /-- lower bound atom -/
  lo : Atom
  /-- upper bound atom -/
  hi : Atom
  /-- static iteration limit -/
  limit : Nat
  /-- loop body expression -/
  body : Exp
  /-- Flat state before the loop -/
  fst : Flat.State width.bits
  /-- Core outcome of the loop -/
  out : Core.Outcome
  /-- upper bound value -/
  upper : Nat

/-- Core loop expression of a `ParamLoop`. -/
private abbrev ParamLoop.exp {width : Width} {ty : Scalar} (p : ParamLoop width ty) : Exp :=
  .loop ty p.lo p.hi p.limit p.body

/-- One Core iteration step of a `ParamLoop`. -/
private def ParamLoop.step {width : Width} {ty : Scalar} (p : ParamLoop width ty) (i : Nat)
    (s : State) : Option Core.Outcome :=
  (p.body.eval p.run.core (s.push (.scalar ty i))).map Outcome.pop

/-- Borrow-alias visits of one iteration of a `ParamLoop`. -/
private def ParamLoop.visitStep {width : Width} {ty : Scalar} (p : ParamLoop width ty) (i : Nat)
    (s : State) : List Borrow.NoAlias.Visit :=
  Borrow.NoAlias.visits p.run.core p.body (s.push (.scalar ty i))

/-- Checker context for the loop body of a `ParamLoop`. -/
private def ParamLoop.bodyCtx {width : Width} {ty : Scalar} (p : ParamLoop width ty) : Check.Ctx :=
  (p.chk.ctx.push (.scalar ty) .counter).withLoop true

/-- Checked bundle for the loop body of a `ParamLoop`. -/
private def ParamLoop.bodyChk {width : Width} {ty : Scalar} (p : ParamLoop width ty)
    (tyBody : Option Ty) : Checked :=
  ⟨p.bodyCtx, tyBody, p.chk.loans, p.chk.liveAfter ++ Borrow.usedLevels p.chk.ctx p.exp⟩

/-- Lowering scope for the loop body of a `ParamLoop`. -/
private abbrev ParamLoop.bodyScope {width : Width} {ty : Scalar} (p : ParamLoop width ty) : Scope :=
  p.rep.bodyScope p.low.scope

/-- Lowered bundle for the loop body of a `ParamLoop`. -/
private def ParamLoop.bodyLow {width : Width} {ty : Scalar} (p : ParamLoop width ty) : Lowered :=
  ⟨p.bodyScope, .none, p.rep.inBody, p.afterBody, p.inner⟩

/-- Flat `loop` body statement of a `ParamLoop`. -/
private abbrev ParamLoop.iteration {width : Width} {ty : Scalar} (p : ParamLoop width ty) :
    Flat.Stmt :=
  p.rep.iteration p.inner

/-- Static invariants fixed across every iteration of a `ParamLoop`. This is proof-only evidence. -/
private structure ParamLoop.Ok {width : Width} {ty : Scalar} (p : ParamLoop width ty) : Prop where
  /-- counter representation laws hold -/
  repOk : p.rep.Ok p.run p.low.scope p.low.before p.upper
  /-- body lowered in `p.bodyScope` -/
  bodyLowered : lowerExp p.bodyScope p.body .none p.rep.inBody = .ok (p.inner, p.afterBody)
  /-- post-loop allocator restores `dataTop` -/
  afterEq : p.low.after = { p.afterBody with dataTop := p.rep.afterHi.dataTop }
  /-- loop body simulates -/
  sim : ExpSim width p.body
  /-- data block holds all allocations -/
  fits : p.low.after.dataMax ≤ p.run.dataBytes
  /-- work budget accounts for loop word loops -/
  workFits : p.low.after.work ≤ p.run.work
  /-- loop body type-checks -/
  typed : ∃ tyBody, Check.typeOf p.bodyCtx p.body = .ok tyBody
  /-- loop body borrow-checks -/
  borrowed :
    ∃ result,
      Borrow.borrowExp p.bodyCtx p.chk.loans (p.chk.liveAfter ++ Borrow.usedLevels p.chk.ctx p.exp)
          p.body =
        .ok result
  /-- scope agrees with checker context -/
  agrees : Agrees p.low.scope p.chk.ctx
  /-- body callees realise their meanings -/
  callees : Callees p.run p.body
  /-- destination accepts `Unit` -/
  dest : DestOk p.run p.low.scope p.low.before p.fst .unit p.low.dest

/-- Per-iteration state invariant for a `ParamLoop`. This is proof-only evidence. -/
private structure ParamLoop.At {width : Width} {ty : Scalar} (p : ParamLoop width ty)
    (scope : Scope) (alloc : Alloc) (i : Nat) (st : State) (fst : Flat.State width.bits) :
    Prop where
  /-- Core and Flat states satisfy `Inv` -/
  inv : Inv p.run scope alloc st fst
  /-- loop execution kept outer state from `p.fst` -/
  keeps : Keeps p.run p.low.scope p.low.before none .none p.fst fst
  /-- counter and bound slots hold `(i, p.upper)` -/
  holds : p.rep.holdsSlots i p.upper fst.frame

/-- Head invariant at the start of iteration `i` of a `ParamLoop`. This is proof-only evidence. -/
private structure ParamLoop.Head {width : Width} {ty : Scalar} (p : ParamLoop width ty) (i : Nat)
    (st : State) (fst : Flat.State width.bits) : Prop extends
    p.At p.low.scope p.low.before i st fst where
  /-- counter fits in `ty` -/
  small : i < ty.size width
  /-- remaining Core iterations produce `p.out` -/
  iterate : Exp.iterate p.step (p.upper - i) i st = some p.out
  /-- remaining Core visits are sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visitIterate p.visitStep p.step (p.upper - i) i st,
      VisitOk width p.run.core visit

/-- Body-entry invariant for a `ParamLoop` after storing the counter. -/
private abbrev ParamLoop.Entered {width : Width} {ty : Scalar} (p : ParamLoop width ty) (i : Nat)
    (st : State) (fstS : Flat.State width.bits) : Prop :=
  p.At p.bodyScope p.rep.inBody i (st.push (.scalar ty i)) fstS

/-- Whole-loop finish predicate for a `ParamLoop` body outcome. -/
private def ParamLoop.done {width : Width} {ty : Scalar} (p : ParamLoop width ty)
    (o : Flat.Outcome width.bits) : Prop :=
  Finish p.run p.low.scope p.low.before (some .unit) p.low.dest p.fst p.out (blockExit (loopExit o))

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

/-- Pre-body evidence shared by `prefix`, `advance`, and `dispatchBody` for one iteration of a
`ParamLoop`. This is proof-only evidence. -/
private structure ParamIterPre {width : Width} {ty : Scalar} (p : ParamLoop width ty) (i : Nat)
    (st : State) (fst fstT fstS : Flat.State width.bits) : Prop where
  /-- counter is below the upper bound -/
  below : i < p.upper
  /-- head test produced `fstT` -/
  testOut : TestRunOut p.rep p.run.flat p.low.before i p.upper fst fstT
  /-- counter store reached `fstS` -/
  rStore : Reaches p.run.flat p.rep.store fstT fstS
  /-- body entry invariant holds at `fstS` -/
  entered : p.Entered i st fstS

/-- Post-body evidence for popping the counter back into the outer scope of a `ParamLoop`. This is
a mix of data and proof obligations. -/
private structure ParamBodyKeep {width : Width} {ty : Scalar} (p : ParamLoop width ty) (st' : State)
    (fstS fstB : Flat.State width.bits) where
  /-- checked type of the loop body -/
  tyBody : Option Ty
  /-- body kept untouched slots and memory -/
  keeps : Keeps p.run p.bodyScope p.rep.inBody tyBody .none fstS fstB
  /-- body preserved the simulation invariant -/
  inv : Inv p.run p.bodyScope p.rep.inBody st' fstB

/-- Post-body Core and Flat evidence for advancing a `ParamLoop` to iteration `i + 1`. This is
a mix of data and proof obligations. -/
private structure ParamAdvStep {width : Width} {ty : Scalar} (p : ParamLoop width ty) (i : Nat)
    (stB : State) (fstS fstB : Flat.State width.bits) where
  /-- remaining iterations after this one -/
  rem : Nat
  /-- remaining iterations equal `rem + 1` -/
  count : p.upper - i = rem + 1
  /-- `.block p.inner` reaches `fstB` -/
  blockReach : Reaches p.run.flat (.block p.inner) fstS fstB
  /-- body preserved outer cells and `Inv` -/
  bodyKeep : ParamBodyKeep p stB fstS fstB
  /-- remaining Core iterations evaluate to `p.out` -/
  iterate : Exp.iterate p.step rem (i + 1) stB.pop = some p.out
  /-- remaining visits are sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visitIterate p.visitStep p.step rem (i + 1) stB.pop,
      VisitOk width p.run.core visit

/-- Continuation of `Exp.iterate` after one body outcome `outBody`. -/
private abbrev ParamLoop.iterAfter {width : Width} {ty : Scalar} (p : ParamLoop width ty)
    (rem i : Nat) (outBody : Core.Outcome) : Option Core.Outcome :=
  match some outBody.pop with
  | some { signal := .normal _, state := st' } => Exp.iterate p.step rem (i + 1) st'
  | some { signal := .cont, state := st' } => Exp.iterate p.step rem (i + 1) st'
  | some { signal := .brk, state := st' } => some { signal := .normal .unit, state := st' }
  | some { signal := .ret v, state := st' } => some { signal := .ret v, state := st' }
  | none => none

/-- Remaining visits of `visitIterate` after one body outcome `outBody`. -/
private abbrev ParamLoop.visitsAfter {width : Width} {ty : Scalar} (p : ParamLoop width ty)
    (rem i : Nat) (outBody : Core.Outcome) : List Borrow.NoAlias.Visit :=
  match some outBody.pop with
  | some { signal := .normal _, state := st' } =>
    Borrow.NoAlias.visitIterate p.visitStep p.step rem (i + 1) st'
  | some { signal := .cont, state := st' } =>
    Borrow.NoAlias.visitIterate p.visitStep p.step rem (i + 1) st'
  | _ => []

/-- Post-body finish evidence for dispatching a `ParamLoop` body execution. This is a mix of data
and proof obligations. -/
private structure ParamBodyFin {width : Width} {ty : Scalar} (p : ParamLoop width ty) (i : Nat)
    (fstS : Flat.State width.bits) where
  /-- remaining iterations after this one -/
  rem : Nat
  /-- fuel used to run the body -/
  fuel : Nat
  /-- checked type of the body -/
  tyBody : Option Ty
  /-- Core outcome of the body -/
  outBody : Core.Outcome
  /-- remaining iterations equal `rem + 1` -/
  count : p.upper - i = rem + 1
  /-- body simulation finished -/
  finish :
    Finish p.run p.bodyScope p.rep.inBody tyBody .none fstS outBody
      (Flat.exec p.run.flat fuel p.inner fstS)
  /-- Core iteration continues from `outBody.pop` -/
  iterate : p.iterAfter rem i outBody = some p.out
  /-- remaining visits after this body are sound -/
  sound : ∀ visit ∈ p.visitsAfter rem i outBody, VisitOk width p.run.core visit

section paramLoop

-- word width and counter scalar type
variable {width : Width} {ty : Scalar}
-- parametric loop, current index, and iteration states
variable {p : ParamLoop width ty} {i : Nat} {st : State} {fst fstT fstS : Flat.State width.bits}

/-- The checker's context of a `ParamLoop` body agrees with its scope. -/
private theorem ParamLoop.Ok.bodyAgrees (ok : p.Ok) : Agrees p.bodyScope p.bodyCtx :=
  let h := ok.agrees.push p.rep.counterVar (binder := .counter) rfl
  { h with inLoop := rfl }

/-- A `ParamLoop` iteration whose counter has reached the bound exits by `br 1` and finishes with
`()`. -/
private theorem ParamLoop.Head.exit (ok : p.Ok) (head : p.Head i st fst) (reached : p.upper ≤ i) :
    ∃ o, LoopStop p.run.flat p.iteration p.done fst o := by
  have out := head.iterate
  rw [show p.upper - i = 0 by omega] at out
  simp only [Exp.iterate, Option.some.injEq] at out
  obtain ⟨fstT', testOut⟩ := ok.repOk.testRun head.small head.holds
  have htest := testOut.testVal
  simp only [show ¬i < p.upper by omega, ↓reduceIte] at htest
  refine
    ⟨.branch 1 fstT',
      Ends.seqs_append testOut.reach
        (Ends.seqs_stop (Ends.ite_false (by simp [Flat.Operand.eval, htest]) (Ends.br _ 1))
          (by simp))
        (by simp),
      by simp, ?_⟩
  simpa [ParamLoop.done, blockExit, loopExit, ← out] using
    finish_unit (c := ⟨p.run, p.low.scope, p.low.before, st, p.fst, fstT', p.low.dest⟩)
      (testOut.fresh.inv head.inv) (head.keeps.then testOut.fresh.keeps) ok.dest

/-- After the head test passes, storing the counter establishes `ParamLoop.Entered`. -/
private theorem ParamLoop.Head.enter (ok : p.Ok) (head : p.Head i st fst) (below : i < p.upper)
    (testOut : TestRunOut p.rep p.run.flat p.low.before i p.upper fst fstT) :
    ∃ fstS', Reaches p.run.flat p.rep.store fstT fstS' ∧ p.Entered i st fstS' := by
  obtain ⟨n, hn⟩ : ∃ n, p.upper - i = n + 1 := ⟨p.upper - i - 1, by omega⟩
  have down : Borrow.NoAlias.pointsDown (st.push (.scalar ty i)) = true :=
    ((Bool.and_eq_true _ _).mp
        (head.sound ⟨p.body, st.push (.scalar ty i)⟩
            (by
              simp only [hn, Borrow.NoAlias.visitIterate, List.mem_append]
              exact .inl (visits_self _ _ _))).1).1
  have invT := (testOut.fresh.inv head.inv).realloc (head.inv.allocated.grow ok.repOk.growsHi)
  have keepsT := head.keeps.then testOut.fresh.keeps
  obtain ⟨fstS', out⟩ := ok.repOk.enterStore head.small invT keepsT testOut.holds
  exact
    ⟨fstS', out.reach,
      inv_withLoop (c :=
        ⟨p.run, p.low.scope.push p.rep.counterVar, p.rep.inBody, st.push (.scalar ty i), fstS'⟩)
        (out.inv.push ok.repOk.freshHome out.holdsCell down) true,
      out.keeps, out.holds⟩

/-- Popping the counter variable after a `ParamLoop` body restores `ParamLoop.At` in the outer
scope. -/
private theorem ParamLoop.Entered.leave {st' : State} {fstB : Flat.State width.bits} (ok : p.Ok)
    (head : p.Head i st fst) (ent : p.Entered i st fstS) (body : ParamBodyKeep p st' fstS fstB) :
    p.At p.low.scope p.low.before i st'.pop fstB := by
  have growsHi := ok.repOk.growsHi
  have keeps :
    Keeps p.run (p.low.scope.push p.rep.counterVar) p.rep.inBody body.tyBody .none fstS fstB :=
    ⟨body.keeps.slots, body.keeps.bytes⟩
  have inv : Inv p.run (p.low.scope.push p.rep.counterVar) p.rep.inBody st' fstB :=
    inv_withLoop (c := ⟨p.run, p.bodyScope, p.rep.inBody, st', fstB⟩) body.inv
      (p.low.scope.push p.rep.counterVar).inLoop
  have kept :
    ∀ n,
      p.rep.afterHi.nextSlot ≤ n →
        n < p.rep.inBody.nextSlot → fstB.frame.slots n = fstS.frame.slots n :=
    fun n le lt =>
    keeps.slots n lt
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
      (by simp [destWrites])
  have slotsHi : p.rep.afterHi.nextSlot + p.rep.slotCount ≤ p.rep.inBody.nextSlot :=
    ok.repOk.growsHome.slots
  refine
    ⟨inv.pop.realloc head.inv.allocated,
      ent.keeps.then
        (keeps_pop (p :=
            ⟨p.run, p.low.scope, p.low.before, p.rep.inBody, p.rep.counterVar, body.tyBody, .none⟩)
            keeps (ok.repOk.freshHome.mono growsHi)).weaken,
      ok.repOk.holdsCongr (fun n le lt => kept n le (by omega)) ent.holds⟩

/-- Prefixing a continuation after `fstS` with the head test, branch, and counter store. -/
private theorem ParamLoop.Head.prefix {rest : List Flat.Stmt} {out : Flat.Outcome width.bits}
    (below : i < p.upper) (testOut : TestRunOut p.rep p.run.flat p.low.before i p.upper fst fstT)
    (rStore : Reaches p.run.flat p.rep.store fstT fstS)
    (ends : Ends p.run.flat (seqs (.block p.inner :: rest)) fstS out) :
    Ends p.run.flat
      (seqs
        (p.rep.testStmts ++
          .ite (.slot p.rep.testSlot) .skip (.br 1) :: p.rep.store :: .block p.inner :: rest))
      fst out := by
  have htest := testOut.testVal
  simp only [below, ↓reduceIte] at htest
  exact
    Ends.seqs_append testOut.reach
      (Ends.seqs_cons
        (Reaches.ite_true
          (by
            simp [Flat.Operand.eval, htest, ← BitVec.toNat_inj]
            rcases width.valid with h | h <;> simp [h])
          (Reaches.skip _))
        (Ends.seqs_cons rStore ends))
      (by simp)

/-- When a `ParamLoop` body falls through or continues, incrementing the counter and branching back
establishes `ParamLoop.Head (i + 1)`. -/
private theorem ParamLoop.Head.advance {stB : State} {fstB : Flat.State width.bits} (ok : p.Ok)
    (head : p.Head i st fst) (pre : ParamIterPre p i st fst fstT fstS)
    (adv : ParamAdvStep p i stB fstS fstB) :
    ∃ st' fst', Ends p.run.flat p.iteration fst (.branch 0 fst') ∧ p.Head (i + 1) st' fst' := by
  have left := pre.entered.leave ok head adv.bodyKeep
  obtain ⟨fstNext, inc⟩ := ok.repOk.incRun pre.below left.holds
  have hn : p.upper - (i + 1) = adv.rem := by
    have := adv.count
    omega
  have hTail :
    Ends p.run.flat (seqs (.block p.inner :: (p.rep.incStmts ++ [.br 0]))) fstS
      (.branch 0 fstNext) :=
    Ends.seqs_append (xs := [.block p.inner]) (ys := p.rep.incStmts ++ [.br 0]) adv.blockReach
      (Ends.seqs_append (ys := [.br 0]) inc.reach (Ends.br _ 0) (by simp)) (by simp)
  refine
    ⟨stB.pop, fstNext, ParamLoop.Head.prefix pre.below pre.testOut pre.rStore hTail,
      ⟨inc.fresh.inv left.inv, left.keeps.then inc.fresh.keeps, inc.holds⟩, ?_, by
      rw [hn]
      exact adv.iterate, fun v m => adv.sound v (by rwa [hn] at m)⟩
  have := ok.repOk.upperSmall
  have := pre.below
  omega

/-- A finished `ParamLoop` body either advances to the next iteration or stops with `LoopStop`. -/
private theorem ParamLoop.Head.dispatchBody (ok : p.Ok) (head : p.Head i st fst)
    (pre : ParamIterPre p i st fst fstT fstS) (fin : ParamBodyFin p i fstS) :
    (∃ st' fst', Ends p.run.flat p.iteration fst (.branch 0 fst') ∧ p.Head (i + 1) st' fst') ∨
      ∃ o, LoopStop p.run.flat p.iteration p.done fst o := by
  have finish := fin.finish
  have iterate := fin.iterate
  have sound := fin.sound
  generalize exec : Flat.exec p.run.flat fin.fuel p.inner fstS = flatOut at finish
  rcases hOut : fin.outBody with ⟨signal, stB⟩
  rw [hOut] at finish iterate sound
  simp only [ParamLoop.iterAfter, ParamLoop.visitsAfter, Outcome.pop] at iterate sound
  have hStop :
    ∀ {o : Flat.Outcome width.bits},
      Ends p.run.flat (.block p.inner) fstS o →
        (∀ s, o ≠ .normal s) → Ends p.run.flat p.iteration fst o :=
    fun he hne => ParamLoop.Head.prefix pre.below pre.testOut pre.rStore (Ends.seqs_stop he hne)
  cases flatOut with
  | normal fstB =>
    obtain ⟨keeps, rest⟩ := finish
    cases signal with
    | normal v =>
      obtain ⟨_, inv, _⟩ := rest
      exact
        .inl
          (ParamLoop.Head.advance ok head pre
            ⟨fin.rem, fin.count, (Ends.block ⟨by simp, fin.fuel, exec⟩).2, ⟨fin.tyBody, keeps, inv⟩,
              iterate, sound⟩)
    | _ => exact rest.elim
  | branch depth fstB =>
    obtain ⟨keeps, signalEq, inv⟩ := finish
    rcases signalEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.some.injEq] at iterate
      have left := pre.entered.leave ok head ⟨fin.tyBody, keeps, inv⟩
      refine
        .inr ⟨.branch 1 fstB, hStop (Ends.block ⟨by simp, fin.fuel, exec⟩) (by simp), by simp, ?_⟩
      simp only [ParamLoop.done, blockExit, loopExit, ← iterate]
      exact
        finish_unit (c := ⟨p.run, p.low.scope, p.low.before, stB.pop, p.fst, fstB, p.low.dest⟩)
          left.inv left.keeps ok.dest
    · exact
        .inl
          (ParamLoop.Head.advance ok head pre
            ⟨fin.rem, fin.count, (Ends.block ⟨by simp, fin.fuel, exec⟩).2, ⟨fin.tyBody, keeps, inv⟩,
              iterate, sound⟩)
  | ret vals
    fstB =>
    obtain ⟨v, rv⟩ :=
      ReturnFinishView.of_finish (q := ⟨p.run, p.bodyScope, p.rep.inBody, fin.tyBody, .none, fstS⟩)
        finish
    rw [show signal = .ret v from rv.sigEq] at iterate
    simp only [Option.some.injEq] at iterate
    refine
      .inr ⟨.ret vals fstB, hStop (Ends.block ⟨by simp, fin.fuel, exec⟩) (by simp), by simp, ?_⟩
    simp only [ParamLoop.done, blockExit, loopExit, ← iterate]
    exact
      ⟨v, rfl, rv.returns,
        (Inv.pop (nv := p.rep.counterVar)
              (inv_withLoop (c := ⟨p.run, p.bodyScope, p.rep.inBody, stB, fstB⟩) rv.inv
                (p.low.scope.push p.rep.counterVar).inLoop)).realloc
          head.inv.allocated⟩
  | stuck
  | outOfFuel => exact finish.elim

/-- One iteration of a `ParamLoop` either advances to `i + 1` or stops with `LoopStop`. -/
private theorem ParamLoop.Head.next (ok : p.Ok) (head : p.Head i st fst) (below : i < p.upper) :
    (∃ st' fst', Ends p.run.flat p.iteration fst (.branch 0 fst') ∧ p.Head (i + 1) st' fst') ∨
      ∃ o, LoopStop p.run.flat p.iteration p.done fst o := by
  obtain ⟨fstT', testOut⟩ := ok.repOk.testRun head.small head.holds
  obtain ⟨fstS', rStore, ent⟩ := head.enter ok below testOut
  obtain ⟨n, count⟩ : ∃ n, p.upper - i = n + 1 := ⟨p.upper - i - 1, by omega⟩
  have iterate := head.iterate
  have sound := head.sound
  simp only [count, Exp.iterate, ParamLoop.step] at iterate
  simp only [count, Borrow.NoAlias.visitIterate, List.mem_append] at sound
  cases evalBody : p.body.eval p.run.core (st.push (.scalar ty i)) with
  | none => simp [evalBody] at iterate
  | some outB =>
    obtain ⟨tyBody, typed⟩ := ok.typed
    obtain ⟨fuel, finish⟩ :=
      ok.sim p.run p.bodyLow (p.bodyChk tyBody) _ fstS' outB
        ⟨ok.bodyLowered, by simpa [ok.afterEq, ParamLoop.bodyLow] using ok.fits, by
          simpa [ok.afterEq, ParamLoop.bodyLow] using ok.workFits, typed, ok.borrowed,
          ok.bodyAgrees, ok.callees, ent.inv, fun v m => sound v (.inl m), fun _ _ => DestOk.none⟩
        evalBody
    simp only [evalBody, Option.map_some] at iterate
    simp only [ParamLoop.step, evalBody, Option.map_some] at sound
    exact
      ParamLoop.Head.dispatchBody ok head ⟨below, testOut, rStore, ent⟩
        ⟨n, fuel, tyBody, outB, count, finish, iterate, fun v m => sound v (.inr m)⟩

/-- From the head of an iteration, the Flat `loop` ends as the whole loop finishes. The proof is
`Ends.loop` over the iterations left, each run by `Head.next` or `Head.exit`. -/
private theorem ParamLoop.Head.loop (ok : p.Ok) (head : p.Head i st fst) :
    ∃ o, Ends p.run.flat (.loop p.iteration) fst (loopExit o) ∧ p.done o :=
  Ends.loop (fun k f => ∃ st', p.Head (i + k) st' f) p.done (p.upper - i)
    (fun k f _ ⟨st', head'⟩ => by
      by_cases below : i + k < p.upper
      · rcases ParamLoop.Head.next ok head' below with ⟨st'', f', ends, headNext⟩ | ⟨o, stop⟩
        · exact
            .inl
              ⟨by omega, f', ends, st'', by
                rw [← Nat.add_assoc]
                exact headNext⟩
        · exact .inr ⟨o, stop.ends, stop.notContinue, stop.doneOk⟩
      · have hle : p.upper ≤ i + k := by omega
        obtain ⟨o, stop⟩ := ParamLoop.Head.exit ok head' hle
        exact .inr ⟨o, stop.ends, stop.notContinue, stop.doneOk⟩)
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
  /-- counter type is `usize` or `u64` -/
  counterTy : s.term.ty = .usize ∨ s.term.ty = .u64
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

/-- Outcome of evaluating loop bounds and initializing the counter/bound slots. This is proof-only
evidence. -/
private structure LoopInitOut {width : Width} (s : LoopSimCtx width)
    (rep : CounterRep width s.term.ty) (initStmts : List Flat.Stmt)
    (fstInit : Flat.State width.bits) : Prop where
  /-- prefix statements reach `fstInit` from `s.base.flatState` -/
  reach : Reaches s.base.run.flat (seqs initStmts) s.base.flatState fstInit
  /-- only temporaries above `s.base.low.before` changed after the tick -/
  only :
    OnlyFresh s.base.low.before { s.base.flatState with cost := s.base.flatState.cost + 1 } fstInit
  /-- counter and bound slots hold `(s.loVal, s.hiVal)` in `fstInit` -/
  holds : rep.holdsSlots s.loVal s.hiVal fstInit.frame

/-- Data and proof bundle for running a verified loop via `loop_sim_run`. This is a mix of data
and proof obligations. -/
private structure LoopRunPlan {width : Width} (s : LoopSimCtx width) where
  /-- counter representation -/
  rep : CounterRep width s.term.ty
  /-- lowered loop body statement -/
  inner : Flat.Stmt
  /-- allocator state after lowering the body -/
  afterBody : Alloc
  /-- initialization prefix statements -/
  initStmts : List Flat.Stmt
  /-- Flat state right after initialization -/
  fstInit : Flat.State width.bits
  /-- counter representation laws hold -/
  repOk : rep.Ok s.base.run s.base.low.scope s.base.low.before s.hiVal
  /-- body lowered in `rep.bodyScope` -/
  bodyLowered :
    lowerExp (rep.bodyScope s.base.low.scope) s.term.body .none rep.inBody = .ok (inner, afterBody)
  /-- post-loop allocator restores `dataTop` -/
  afterEq : s.base.low.after = { afterBody with dataTop := rep.afterHi.dataTop }
  /-- full lowered statement is `initStmts ++ [.block (.loop (rep.iteration inner))]` -/
  codeEq : s.base.low.code = seqs (initStmts ++ [.block (.loop (rep.iteration inner))])
  /-- initialization outcome -/
  init : LoopInitOut s rep initStmts fstInit

/-- Shared simulation runner that executes `ParamLoop.Head.loop` after a verified loop
initialization prefix. -/
private theorem loop_sim_run {width : Width} {s : LoopSimCtx width} (ready : LoopSimReady s)
    (plan : LoopRunPlan s) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  let p : ParamLoop width s.term.ty :=
    ⟨s.base.run, s.base.low, s.base.chk, plan.rep, plan.inner, plan.afterBody, s.term.lo, s.term.hi,
      s.term.limit, s.term.body, s.base.flatState, s.out, s.hiVal⟩
  have ok : p.Ok :=
    { repOk := plan.repOk, bodyLowered := plan.bodyLowered, afterEq := plan.afterEq
      sim := ready.sim, fits := ready.before.fits, workFits := ready.before.workFits
      typed := ready.typedBody, borrowed := loop_borrowed_body ready.before.borrowed
      agrees := ready.before.agrees, dest := ready.before.dest .unit ready.tyUnit
      callees :=
        ready.before.callees.mono
          ⟨fun x h => by simpa [callSites] using h, fun x h => by simpa [externSites] using h,
            fun x h => by simpa [syscallSites] using h⟩ }
  have loSmall : s.loVal < s.term.ty.size width :=
    ready.before.inv.atom_lt (Atom.evalScalar_eval ready.loEval)
  obtain ⟨o, ends, done⟩ :=
    ParamLoop.Head.loop (p := p) (i := s.loVal) (st := s.base.state.tick) (fst := plan.fstInit) ok
      { inv := plan.init.only.inv ready.before.inv.tick
        keeps := Keeps.tick.then plan.init.only.keeps
        holds := plan.init.holds, small := loSmall, iterate := ready.iterate
        sound := fun visit mem =>
          ready.before.sound visit
            (by
              rw [Borrow.NoAlias.visits.eq_def]
              simp only [ready.before.inv.runOk.coreWidth, ready.loEval, ready.hiEval, ready.within,
                ite_true]
              exact List.mem_cons_of_mem _ mem) }
  obtain ⟨_, fuel, exec⟩ :=
    Ends.seqs_append plan.init.reach (ys := [.block (.loop (plan.rep.iteration plan.inner))])
      (Ends.block ends) (by simp)
  refine ⟨fuel, ?_⟩
  rw [plan.codeEq, exec, ready.tyUnit]
  exact done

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

/-- Expected store sequence for a single-word borrowed loop counter. -/
private def narrowCounterStore (c : LoopCode) (b : BorrowedCounterData) : Flat.Stmt :=
  seqs [.frameAddr b.addrSlot b.off, .store b.memWidth (.slot b.addrSlot) 0 (.slot c.counter)]

/-- A borrowed `CounterHome` yields `BorrowedCounterData` and `BorrowedHomeOk`. -/
private theorem CounterHome.unpackBorrowed {width : Width} {ty : Scalar} {c : LoopCode}
    (h : CounterHome width ty true c) :
    ∃ b : BorrowedCounterData,
      BorrowedHomeOk width ty c.afterSlots c.inBody c.home c.store (narrowCounterStore c b)
        (ty.bytes width) b := by
  simp only [CounterHome, ↓reduceIte] at h
  obtain ⟨off, a, hInner⟩ := h
  obtain ⟨t, w, hSpec⟩ := hInner
  refine ⟨⟨off, a, t, w⟩, ?_⟩
  dsimp only [narrowCounterStore]
  constructor <;> grind

/-- The body is lowered from an allocation state at or after the loop's three slots. -/
private theorem CounterHome.grows {width : Width} {ty : Scalar} {borrowed : Bool} {c : LoopCode}
    (h : CounterHome width ty borrowed c) : Alloc.Grows c.afterSlots c.inBody := by
  cases borrowed with
  | true =>
    obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed h
    rw [bOk.inBodyEq, bOk.slotEq]
    exact (simGrows_allocData bOk.alloc).trans (Alloc.Grows.bump _ 1)
  | false =>
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, inBody⟩ := h
    rw [inBody]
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
  have rest := simFresh_bind_ok (simFresh_bind_ok (simFresh_bind_ok hHiStep.2))
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  cases hb : borrowsAt 0 term.body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨pair, mPair, hPair⟩ := simBind_ok inner
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := simBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2, afterLo, hiRes.1, hiRes.2, afterHi, _, _, _, innerCode, afterBody⟩, hnw,
        hLoStep.1, hHiStep.1, by simp [CounterHome, LoopCode.afterSlots, hb], hInner.1, after,
        codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, aOff, hOffStep⟩ := simBind_ok inner
    have hAfterT := simFresh_bind_ok hOffStep.2
    obtain ⟨w, aW, hWStep⟩ := simBind_ok hAfterT
    obtain ⟨wBytes, rfl⟩ := accessOf_ok hWStep.1
    obtain ⟨pair, mPair, hPair⟩ := simBind_ok hWStep.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := simBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2, afterLo, hiRes.1, hiRes.2, afterHi, _, _, _, innerCode, afterBody⟩, hnw,
        hLoStep.1, hHiStep.1, by
        simp only [CounterHome, hb, ↓reduceIte]
        exact ⟨off, aOff, aOff.nextSlot, w, hOffStep.1, rfl, rfl, wBytes, rfl, rfl⟩, hInner.1,
        after, codeEq.symm⟩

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
private abbrev LoopRun.toParam {width : Width} (r : LoopRun width) : ParamLoop width r.ty :=
  ⟨r.run, r.low, r.chk, r.code.toRep width r.ty, r.code.inner, r.code.afterBody, r.lo, r.hi,
    r.limit, r.body, r.fst, r.out, r.upper⟩

section counterHelpers

-- word width, counter scalar type, run, and allocator states for shared counter helpers
variable {width : Width} {ty : Scalar} {run : Run width} {afterHi afterSlots inBody : Alloc}

/-- Borrowed loop counters allocated in the data block via `allocData` satisfy `FreshHome`. -/
private theorem counter_freshHome_frame {b : BorrowedCounterData}
    (hGrows : Alloc.Grows afterHi inBody ∧ inBody.dataMax ≤ run.dataBytes)
    (hAlloc :
      allocData width (.scalar ty) afterSlots = .ok (b.off, b.afterAlloc) ∧
        afterSlots.dataTop = afterHi.dataTop ∧
        inBody = { b.afterAlloc with nextSlot := b.afterAlloc.nextSlot + 1 }) :
    FreshHome run afterHi inBody ⟨.scalar ty, .frame b.off, false⟩ := by
  obtain ⟨le, top, -⟩ := allocData_ok hAlloc.1
  refine ⟨hGrows.1, hGrows.2, fun n hn => by simp [varCell, Cell.slots] at hn, fun off' h => ?_⟩
  simp only [Home.frame.injEq] at h
  subst h
  rw [hAlloc.2.2]
  exact
    ⟨by
      rw [← hAlloc.2.1]
      exact le, by
      rw [top]
      exact Nat.le_refl _⟩

/-- Address and writability preconditions for `counter_slot_store_reach`. This is proof-only
evidence. -/
private structure CounterStoreAddrOk {width : Width} (fst : Flat.State width.bits) (w : Flat.Width)
    (baseSlot offset baseAddr n : Nat) : Prop where
  /-- target address does not wrap past `2 ^ width.bits` -/
  noWrap : baseAddr + offset < 2 ^ width.bits
  /-- base slot holds `baseAddr` -/
  baseEq : (fst.frame.slots baseSlot).toNat = baseAddr
  /-- store access width matches `n` bytes -/
  widthEq : w.bytes = n
  /-- target `n`-byte span is writable in memory -/
  writable : fst.mem.writable (baseAddr + offset) n = true

/-- Storing a word-sized counter slot into `dataAddr + off + offset` writes `Memory.natBytes val n`. -/
private theorem counter_slot_store_reach {fst : Flat.State width.bits} {w : Flat.Width}
    {baseSlot srcSlot offset baseAddr val n : Nat}
    (hAddr : CounterStoreAddrOk fst w baseSlot offset baseAddr n)
    (hVal : fst.frame.slots srcSlot = BitVec.ofNat width.bits val ∧ val < 2 ^ width.bits) :
    Reaches run.flat (.store w (.slot baseSlot) offset (.slot srcSlot)) fst
      { fst with mem := fst.mem.writeBytes (baseAddr + offset) (Memory.natBytes val n) } := by
  simpa only [Memory.writeNat, Flat.Operand.eval, hVal.1, BitVec.toNat_ofNat, hAddr.widthEq,
    Nat.mod_eq_of_lt hVal.2] using
    Reaches.store (ctx := run.flat) (st := fst) (width := w) (base := .slot baseSlot) (offset :=
      offset) (addr := baseAddr + offset) (src := .slot srcSlot)
      (effectiveAddr_ofNat (base := baseAddr) hAddr.noWrap hAddr.baseEq)
      (by
        rw [hAddr.widthEq]
        exact hAddr.writable)

end counterHelpers

section narrowRep

-- word width, single-word loop run, counter index, and Flat state
variable {width : Width} {r : LoopRun width} {idx : Nat} {fstT : Flat.State width.bits}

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
    have hAlloc := bOk.alloc
    rw [ok.scopeWidth] at hAlloc
    rw [LoopCode.counterVar, bOk.homeEq]
    exact
      counter_freshHome_frame ⟨grows, Nat.le_trans body.size fits⟩
        ⟨hAlloc, rfl, by rw [bOk.inBodyEq, bOk.slotEq]⟩
  | false =>
    rw [hb] at home
    simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at home
    obtain ⟨homeEq, -, inBody⟩ := home
    refine
      ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => by
        simp only [LoopCode.counterVar, homeEq] at h
        cases h⟩
    have hnw : Ty.isWide width (.scalar r.ty) = false := by
      have := ok.code.notWide
      rw [ok.scopeWidth] at this
      simp [Ty.isWide]
      omega
    simp only [varCell, LoopCode.counterVar, homeEq, hnw, Bool.false_eq_true, ↓reduceIte,
      Cell.slots, List.mem_singleton] at hn
    subst hn
    rw [inBody]
    exact ⟨Nat.le_refl _, by simp [LoopCode.afterSlots]⟩

/-- Executing the borrowed single-word counter store writes `Memory.natBytes idx (r.ty.bytes width)`. -/
private theorem narrow_store_reach {b : BorrowedCounterData} (ok : r.Ok)
    (bOk :
      BorrowedHomeOk r.low.scope.width r.ty r.code.afterSlots r.code.inBody r.code.home r.code.store
        (narrowCounterStore r.code b) (r.ty.bytes r.low.scope.width) b)
    (hReady :
      idx < r.ty.size width ∧
        fstT.frame.dataAddr = r.run.dataAddr ∧
        fstT.frame.slots r.code.counter = BitVec.ofNat width.bits idx)
    (span :
      FreshSpanOut r.run r.low.scope fstT
        ⟨r.run.dataAddr + b.off, (Ty.scalar r.ty).size width, false⟩) :
    Reaches r.run.flat r.code.store fstT
      { fstT with
        frame :=
          fstT.frame.set b.afterAlloc.nextSlot
            (BitVec.ofNat width.bits (fstT.frame.dataAddr + b.off))
        mem :=
          fstT.mem.writeBytes (r.run.dataAddr + b.off)
            (Memory.natBytes idx (r.ty.bytes width)) } := by
  obtain ⟨-, -, tSlot⟩ := allocData_ok bOk.alloc
  have tEq : b.afterAlloc.nextSlot = r.code.afterHi.nextSlot + 3 := tSlot
  have ends : r.run.dataAddr + b.off + r.ty.bytes width ≤ 2 ^ width.bits := span.ends
  have pos : 0 < r.ty.bytes width := by
    rcases width.valid with hbits | hbits <;> cases h : r.ty <;>
      simp [Scalar.bytes, Width.bytes, hbits]
  have wBytes := bOk.widthEq
  rw [ok.scopeWidth] at wBytes
  have hIdxLt : idx < 2 ^ width.bits := by
    rw [← ok.counterSize]
    exact hReady.1
  let fstF : Flat.State width.bits :=
    { fstT with
      frame :=
        fstT.frame.set b.afterAlloc.nextSlot
          (BitVec.ofNat width.bits (fstT.frame.dataAddr + b.off)) }
  have reachStore :=
    counter_slot_store_reach (run := r.run) (fst := fstF) (w := b.memWidth) (baseSlot :=
      b.afterAlloc.nextSlot) (srcSlot := r.code.counter) (offset := 0) (baseAddr :=
      r.run.dataAddr + b.off) (val := idx) (n := r.ty.bytes width)
      ⟨by omega, by
        simp [fstF, hReady.2.1,
          Nat.mod_eq_of_lt (show r.run.dataAddr + b.off < 2 ^ width.bits by omega)],
        wBytes, by simpa [Ty.size, Ty.shape] using span.writable⟩
      ⟨by simp [fstF, tEq, hReady.2.2], hIdxLt⟩
  rw [bOk.storeEq, narrowCounterStore, bOk.slotEq]
  exact
    (Reaches.frameAddr _ b.afterAlloc.nextSlot b.off).seqs_cons
      (Reaches.seqs_cons (by simpa using reachStore) (Reaches.skip _))

/-- Single-word `TestRunOut` at the exact state `{ fst with frame := fst.frame.set r.code.test ... }`. -/
private theorem narrow_testRunOut {i : Nat} {fst : Flat.State width.bits} (ok : r.Ok)
    (small : i < r.ty.size width)
    (holds : (r.code.toRep width r.ty).holdsSlots i r.upper fst.frame) :
    TestRunOut (r.code.toRep width r.ty) r.run.flat r.low.before i r.upper fst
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
    ⟨reach, OnlyFresh.set (show r.low.before.nextSlot ≤ r.code.afterHi.nextSlot + 2 by omega) _, by
      simp [Frame.set_slots], by simp [holds.1, holds.2]⟩

/-- Establishes `CounterRep.Ok` for a single-word loop counter. -/
private theorem narrow_repOk (ok : r.Ok) :
    (r.code.toRep width r.ty).Ok r.run r.low.scope r.low.before r.upper := by
  have growsHi := ok.grows.1
  have freshH := narrow_freshHome ok
  have hUpper : r.upper < r.ty.size width := by
    rw [ok.counterSize]
    exact ok.upper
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
    ⟨hUpper, growsHi, ok.code.home.grows, freshH, hCongr, fun small holds =>
      ⟨_, narrow_testRunOut ok small holds⟩, fun {i fstB} _ holds => ?_,
      fun {i st fst₀ fstT} small invT keepsT holdsT => ?_⟩
  · let next : Word width.bits := fstB.frame.slots r.code.counter + BitVec.ofNat width.bits 1
    exact
      ⟨{ fstB with frame := fstB.frame.set r.code.counter next },
        Reaches.bin fstB r.code.counter .add (.slot r.code.counter) (.imm 1),
        OnlyFresh.set growsHi.slots next, by simp [next, holds.1, holds.2, BitVec.ofNat_add_ofNat]⟩
  · have home := ok.code.home
    cases hb : borrowsAt 0 r.body with
    | true =>
      rw [hb] at home
      obtain ⟨b, bOk⟩ := CounterHome.unpackBorrowed home
      have hAlloc := bOk.alloc
      rw [ok.scopeWidth] at hAlloc
      exact
        enterFrame_shared
          ⟨small, growsHi, freshH, hAlloc, bOk.homeEq, hCongr, invT, keepsT, holdsT, fun span =>
            narrow_store_reach ok bOk ⟨small, invT.dataAddr, holdsT.1⟩ span⟩
    | false =>
      rw [hb] at home
      simp only [CounterHome, Bool.false_eq_true, ↓reduceIte] at home
      obtain ⟨homeEq, storeEq, -⟩ := home
      have hle : r.ty.bytes width ≤ width.bytes := by
        have := ok.code.notWide
        rw [ok.scopeWidth] at this
        omega
      have hnw : Ty.isWide width (.scalar r.ty) = false := by
        simp [Ty.isWide]
        omega
      have hReach : Reaches r.run.flat r.code.store fstT fstT := by
        rw [storeEq]
        exact Reaches.skip _
      refine ⟨fstT, hReach, invT, ?_, keepsT, holdsT⟩
      simp only [varCell, homeEq, hnw, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [Ty.admits, small], i, by simp [wordOf, hle, Scalar.word_of_ne width ok.notI32], by
          simp [holdsT.1]⟩

/-- Converts `LoopRun.Ok` into `ParamLoop.Ok`. -/
private theorem LoopRun.Ok.toParamOk (ok : r.Ok) : r.toParam.Ok :=
  ⟨narrow_repOk ok, ok.code.body, ok.code.after, ok.sim, ok.fits, ok.workFits, ok.typed,
    ok.borrowed, ok.agrees, ok.callees, ok.dest⟩

/-- Converts `LoopRun.Head` into `ParamLoop.Head`. -/
private theorem LoopRun.Head.toParamHead {i : Nat} {st : State} {fst : Flat.State width.bits}
    (ok : r.Ok) (head : r.Head i st fst) : r.toParam.Head i st fst :=
  ⟨⟨head.inv, head.keeps, head.counter, head.bound⟩, by
    rw [ok.counterSize]
    exact head.small, head.iterate, head.sound⟩

end narrowRep

/-- After the test of a head whose counter is below the bound, the code that stores the counter
binds the counter's cell. -/
-- readability-allow: binders (public LowerSimLoop API called by LowerCtExpr)
public theorem LoopRun.Head.enter {width : Width} {r : LoopRun width} {i : Nat} {st : State}
    {fst : Flat.State width.bits} (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    ∃ fstS,
      Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS ∧
        r.Entered i st fstS := by
  have hSmall : i < r.ty.size width := by
    rw [ok.counterSize]
    exact head.small
  have tOut := narrow_testRunOut ok hSmall ⟨head.counter, head.bound⟩
  simp only [below, ↓reduceIte] at tOut
  obtain ⟨fstS, reach, ent⟩ := ParamLoop.Head.enter ok.toParamOk (head.toParamHead ok) below tOut
  exact ⟨fstS, reach, ent.inv, ent.keeps, ent.holds.1, ent.holds.2⟩

/-- The body keeps the counter's slot, which is not writable, and the bound's, which no cell
occupies, and dropping the counter's cell after it gives `Inv` of the loop's scope. -/
-- readability-allow: binders (public LowerSimLoop API called by LowerCtExpr)
public theorem LoopRun.Entered.leave {width : Width} {r : LoopRun width} {i : Nat} {st st' : State}
    {fst fstS fstB : Flat.State width.bits} {tyBody : Option Ty} (ok : r.Ok)
    (head : r.Head i st fst) (ent : r.Entered i st fstS)
    (body : LoopBodyOut r tyBody st' fstS fstB) : r.At r.low.scope r.low.before i st'.pop fstB := by
  have left :=
    ParamLoop.Entered.leave ok.toParamOk (head.toParamHead ok)
      ⟨ent.inv, ent.keeps, ent.counter, ent.bound⟩ ⟨tyBody, body.keeps, body.inv⟩
  exact ⟨left.inv, left.keeps, left.holds.1, left.holds.2⟩

/-- Executing one iteration's prefix runs the bound test, skips the exit branch, and stores the
counter before entering the body block. -/
-- readability-allow: binders (public LowerSimLoop API called by LowerCtExpr)
public theorem LoopRun.Head.prefix {width : Width} {r : LoopRun width} {i : Nat} {st : State}
    {fst fstS : Flat.State width.bits} (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper)
    (store : Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS)
    {rest : List Flat.Stmt} {out : Flat.Outcome width.bits}
    (ends : Ends r.run.flat (seqs (.block r.code.inner :: rest)) fstS out) :
    Ends r.run.flat
      (seqs
        (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound) ::
          .ite (.slot r.code.test) .skip (.br 1) :: r.code.store :: .block r.code.inner :: rest))
      fst out := by
  have hSmall : i < r.ty.size width := by
    rw [ok.counterSize]
    exact head.small
  have tOut := narrow_testRunOut ok hSmall ⟨head.counter, head.bound⟩
  simp only [below, ↓reduceIte] at tOut
  exact ParamLoop.Head.prefix (p := r.toParam) below tOut store ends

/-- Evaluating the bounds of a single-word loop and initializing `(counter, bound)` establishes
`LoopInitOut`. -/
private theorem loop_sim_narrow_init {width : Width} {s : LoopSimCtx width} {c : LoopCode}
    (ready : LoopSimReady s)
    (codeOk : c.Ok s.base.low.scope s.term.ty s.term.lo s.term.hi s.term.body s.base.low) :
    ∃ fstInit,
      LoopInitOut s (c.toRep width s.term.ty)
        [.tick 1, c.loCode, c.hiCode, .mov c.bound c.hiOp, .mov c.counter c.loOp] fstInit := by
  have loVal := Atom.evalScalar_eval ready.loEval
  have hiVal := Atom.evalScalar_eval ready.hiEval
  have invT := ready.before.inv.tick
  have growsLo := simGrows_atomOperand codeOk.lo
  have growsHi := simGrows_atomOperand codeOk.hi
  have hGrowsHi := growsHi.slots
  obtain ⟨fst₁, wLo⟩ :=
    atomOperand_word_view (query :=
      ⟨⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state.tick,
          { s.base.flatState with cost := s.base.flatState.cost + 1 }⟩,
        c.afterLo, s.term.lo, c.loCode, c.loOp, s.term.ty, s.loVal⟩)
      invT codeOk.lo loVal
  obtain ⟨fst₂, wHi⟩ :=
    atomOperand_word_view (query :=
      ⟨⟨s.base.run, s.base.low.scope, c.afterLo, s.base.state.tick, fst₁⟩, c.afterHi, s.term.hi,
        c.hiCode, c.hiOp, s.term.ty, s.hiVal⟩)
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
          atomOperand s.base.low.scope s.term.lo s.base.low.before =
            .ok ((c.loCode, .slot k), c.afterLo) := by
          rw [← hk]
          exact codeOk.lo
        exact
          atomOperand_below (c :=
            ⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state, s.base.flatState⟩)
            ready.before.inv ⟨s.term.lo, c.loCode, k, c.afterLo⟩ hLo']
  have fresh : s.base.low.before.nextSlot ≤ c.afterHi.nextSlot := (growsLo.trans growsHi).slots
  have only :
    OnlyFresh s.base.low.before { s.base.flatState with cost := s.base.flatState.cost + 1 } fst₄ :=
    (wLo.fresh.trans (wHi.fresh.mono growsLo.slots)).trans
      ((OnlyFresh.set (show s.base.low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
        (OnlyFresh.set fresh _))
  refine ⟨fst₄, ?_, only, ?_, ?_⟩
  · exact
      (Reaches.tick s.base.flatState 1).seqs_cons
        (wLo.reach.seqs_cons
          (wHi.reach.seqs_cons
            ((Reaches.mov fst₂ c.bound c.hiOp).seqs_cons
              ((Reaches.mov fst₃ c.counter c.loOp).seqs_cons (Reaches.skip _)))))
  · simp [fst₄, loKept]
  · simp [fst₄, fst₃, hiWord]

/-- A word-sized loop whose counter fits in a single machine word simulates when its body does. -/
private theorem loop_sim_narrow {width : Width} {s : LoopSimCtx width} (ready : LoopSimReady s)
    (hwide : ¬width.bytes < s.term.ty.bytes width) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  have hiVal := Atom.evalScalar_eval ready.hiEval
  have hnw : ¬s.base.low.scope.width.bytes < s.term.ty.bytes s.base.low.scope.width := by
    rw [ready.before.inv.scopeWidth]
    exact hwide
  obtain ⟨c, codeOk⟩ := lowered_loop hnw ready.before.lowered
  obtain ⟨fst₄, init⟩ := loop_sim_narrow_init ready codeOk
  have notI32 : s.term.ty ≠ .i32 := by rcases ready.counterTy with h | h <;> simp [h]
  have counterSize : s.term.ty.size width = 2 ^ width.bits := by
    have hnb : s.term.ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hwide
    rcases width.valid with hw | hw <;> rcases ready.counterTy with h | h <;>
      simp [h, Scalar.bytes, Scalar.size, Width.bytes, hw] at hnb ⊢
  have upperLt : s.hiVal < 2 ^ width.bits :=
    Nat.lt_of_lt_of_le (ready.before.inv.atom_lt hiVal) (Nat.le_of_eq counterSize)
  let r : LoopRun width :=
    ⟨s.base.run, s.base.low, s.base.chk, c, s.term.ty, s.term.lo, s.term.hi, s.term.limit,
      s.term.body, s.base.flatState, s.out, s.hiVal⟩
  have ok : r.Ok :=
    { code := codeOk, sim := ready.sim, fits := ready.before.fits, workFits := ready.before.workFits
      typed := ready.typedBody, borrowed := loop_borrowed_body ready.before.borrowed
      agrees := ready.before.agrees, dest := ready.before.dest .unit ready.tyUnit
      callees :=
        ready.before.callees.mono
          ⟨fun x h => by simpa [callSites] using h, fun x h => by simpa [externSites] using h,
            fun x h => by simpa [syscallSites] using h⟩
      scopeWidth := ready.before.inv.scopeWidth, notI32, upper := upperLt, counterSize }
  exact
    loop_sim_run ready
      ⟨c.toRep width s.term.ty, c.inner, c.afterBody,
        [.tick 1, c.loCode, c.hiCode, .mov c.bound c.hiOp, .mov c.counter c.loOp], fst₄,
        narrow_repOk ok, codeOk.body, codeOk.after, codeOk.code, init⟩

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

/-- Temporary slot holding the high-word `<` flag. -/
private abbrev LoopCodeWide.ltHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 4

/-- Temporary slot holding the high-word `=` flag. -/
private abbrev LoopCodeWide.eqHi (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 5

/-- Temporary slot holding the low-word `<` flag. -/
private abbrev LoopCodeWide.ltLo (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 6

/-- Temporary slot holding the combined 64-bit comparison result. -/
private abbrev LoopCodeWide.test (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 7

/-- Temporary slot holding the carry bit for the wide counter increment. -/
private abbrev LoopCodeWide.carry (c : LoopCodeWide) : Nat :=
  c.afterHi.nextSlot + 8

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
    [.bin c.ltHi .ult (.slot c.cHi) (.slot c.bHi), .bin c.eqHi .eq (.slot c.cHi) (.slot c.bHi),
      .bin c.ltLo .ult (.slot c.cLo) (.slot c.bLo), .bin c.test .band (.slot c.eqHi) (.slot c.ltLo),
      .bin c.test .bor (.slot c.ltHi) (.slot c.test)]
  incStmts :=
    [.bin c.cLo .add (.slot c.cLo) (.imm 1), .bin c.carry .eq (.slot c.cLo) (.imm 0),
      .bin c.cHi .add (.slot c.cHi) (.slot c.carry)]
  home := c.home
  store := c.store
  inBody := c.inBody
  holdsSlots := WideSlots c

/-- Expected frame-store sequence for a borrowed wide `u64` loop counter. -/
private def wideCounterStore (c : LoopCodeWide) (b : BorrowedCounterData) : Flat.Stmt :=
  seqs
    [.frameAddr b.addrSlot b.off, .store b.memWidth (.slot b.addrSlot) 0 (.slot c.cLo),
      .store b.memWidth (.slot b.addrSlot) 4 (.slot c.cHi)]

/-- The wide `u64` counter lives in its slot pair, or in the data block when borrowed by the body.
This is proof-only evidence. -/
private inductive CounterHomeWide : Bool → LoopCodeWide → Prop where
  /-- unborrowed counter stored in the `(cLo, cHi)` slot pair -/
  |
  slot {c : LoopCodeWide} (homeEq : c.home = .slot c.cLo) (storeEq : c.store = .skip)
    (inBodyEq : c.inBody = c.toRep.afterSlots) : CounterHomeWide false c
  /-- borrowed counter stored into an 8-byte frame slot on each iteration -/
  |
  frame {c : LoopCodeWide} (data : BorrowedCounterData)
    (ok :
      BorrowedHomeOk .w32 .u64 c.toRep.afterSlots c.inBody c.home c.store (wideCounterStore c data)
        4 data) :
    CounterHomeWide true c

/-- The body of a wide loop is lowered from an allocation state at or after its nine slots. -/
private theorem CounterHomeWide.grows {borrowed : Bool} {c : LoopCodeWide}
    (h : CounterHomeWide borrowed c) : Alloc.Grows c.toRep.afterSlots c.inBody := by
  cases h with
  | frame b bOk =>
    rw [bOk.inBodyEq, bOk.slotEq]
    exact (simGrows_allocData bOk.alloc).trans (Alloc.Grows.bump _ 1)
  | slot _ _ inBodyEq =>
    rw [inBodyEq]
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

/-- Three consecutive `freshSlot` binds pass consecutive slots and bump `nextSlot` by three. -/
private theorem loopFresh3_bind_ok {α : Type} {cont : Nat → Nat → Nat → M α} {before after : Alloc}
    {result : α}
    (h :
      (do
            let s0 ← freshSlot
            let s1 ← freshSlot
            let s2 ← freshSlot
            cont s0 s1 s2)
          before =
        .ok (result, after)) :
    cont before.nextSlot (before.nextSlot + 1) (before.nextSlot + 2)
        { before with nextSlot := before.nextSlot + 3 } =
      .ok (result, after) := by
  have h1 := simFresh_bind_ok h
  have h2 := simFresh_bind_ok h1
  simpa only [Nat.add_assoc] using simFresh_bind_ok h2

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
  obtain ⟨loRes, afterLo, hLoStep⟩ := simBind_ok h
  obtain ⟨hiRes, afterHi, hHiStep⟩ := simBind_ok hLoStep.2
  have rest1 := loopFresh3_bind_ok hHiStep.2
  have rest2 := loopFresh3_bind_ok rest1
  have rest := loopFresh3_bind_ok rest2
  simp only [Nat.add_assoc] at rest
  obtain ⟨_, inner, after⟩ := withinScope_ok rest
  rw [hw] at inner
  simp only [Width.bytes, Width.w32] at inner
  cases hb : borrowsAt 0 term.body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨_, _, hPair⟩ := simBind_ok inner
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := simBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2.1, loRes.2.2, afterLo, hiRes.1, hiRes.2.1, hiRes.2.2, afterHi, _, _, _,
          innerCode, afterBody⟩,
        hw, hLoStep.1, hHiStep.1, by
        rw [hb]
        exact .slot rfl rfl rfl, hInner.1, after, codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, aOff, hOffStep⟩ := simBind_ok inner
    obtain ⟨w, _, hWStep⟩ := simBind_ok (simFresh_bind_ok hOffStep.2)
    obtain ⟨wBytes, rfl⟩ := accessOf_ok hWStep.1
    obtain ⟨_, _, hPair⟩ := simBind_ok hWStep.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPair.1
    obtain ⟨innerCode, afterBody, hInner⟩ := simBind_ok hPair.2
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hInner.2
    exact
      ⟨⟨loRes.1, loRes.2.1, loRes.2.2, afterLo, hiRes.1, hiRes.2.1, hiRes.2.2, afterHi, .frame off,
          seqs
            [.frameAddr aOff.nextSlot off,
              .store w (.slot aOff.nextSlot) 0 (.slot afterHi.nextSlot),
              .store w (.slot aOff.nextSlot) 4 (.slot (afterHi.nextSlot + 1))],
          _, innerCode, afterBody⟩,
        hw, hLoStep.1, hHiStep.1, by
        rw [hb]
        exact .frame ⟨off, aOff, aOff.nextSlot, w⟩ ⟨hOffStep.1, rfl, rfl, wBytes, rfl, rfl⟩,
        hInner.1, after, by
        dsimp only [LoopCodeWide.cLo, LoopCodeWide.cHi, LoopCodeWide.bLo, LoopCodeWide.bHi,
          LoopCodeWide.ltHi, LoopCodeWide.eqHi, LoopCodeWide.ltLo, LoopCodeWide.test,
          LoopCodeWide.carry, LoopCodeWide.toRep, CounterRep.iteration]
        simpa [hw] using codeEq.symm⟩

/-- Result of evaluating the five-instruction 64-bit comparison frame updates. -/
private def wideTestFrame (code : LoopCodeWide) (frame : Flat.Frame Width.w32.bits) :
    Flat.Frame Width.w32.bits :=
  let f₁ := frame.set code.ltHi (Flat.BinOp.ult.eval (frame.slots code.cHi) (frame.slots code.bHi))
  let f₂ := f₁.set code.eqHi (Flat.BinOp.eq.eval (f₁.slots code.cHi) (f₁.slots code.bHi))
  let f₃ := f₂.set code.ltLo (Flat.BinOp.ult.eval (f₂.slots code.cLo) (f₂.slots code.bLo))
  let f₄ := f₃.set code.test (Flat.BinOp.band.eval (f₃.slots code.eqHi) (f₃.slots code.ltLo))
  f₄.set code.test (Flat.BinOp.bor.eval (f₄.slots code.ltHi) (f₄.slots code.test))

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

section wideRep

-- wide loop code, run, scope, and allocator before the loop
variable {run : Run .w32} {scope : Scope} {lo hi : Atom} {body : Exp} {low : Lowered}
  {c : LoopCodeWide}

/-- Five-instruction 64-bit unsigned `<` comparison establishes `TestRunOut` via
`LowerSimLimb64.pair64_cmp_ult`. -/
private theorem wide_test_run {i upper : Nat} {fst : Flat.State Width.w32.bits}
    (hb : low.before.nextSlot ≤ c.afterHi.nextSlot) (hBounds : i < 2 ^ 64 ∧ upper < 2 ^ 64)
    (holds : c.toRep.holdsSlots i upper fst.frame) :
    ∃ fstT, TestRunOut c.toRep run.flat low.before i upper fst fstT := by
  have hpres :
    ∀ k < c.afterHi.nextSlot + 4, (wideTestFrame c fst.frame).slots k = fst.frame.slots k := by
    intro k hk
    simp [wideTestFrame, Frame.set_slots, LoopCodeWide.ltHi, LoopCodeWide.eqHi, LoopCodeWide.ltLo,
      LoopCodeWide.test, show k ≠ c.afterHi.nextSlot + 4 by omega,
      show k ≠ c.afterHi.nextSlot + 5 by omega, show k ≠ c.afterHi.nextSlot + 6 by omega,
      show k ≠ c.afterHi.nextSlot + 7 by omega]
  have hTest : (wideTestFrame c fst.frame).slots c.test = if i < upper then 1 else 0 := by
    have hCmp := pair64_cmp_ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 upper)
    simp only [lo32_ofNat, hi32_ofNat hBounds.1, hi32_ofNat hBounds.2] at hCmp
    have hRhs :
      lo32 (Flat.BinOp.ult.eval (BitVec.ofNat 64 i) (BitVec.ofNat 64 upper)) =
        if i < upper then 1 else 0 := by
      simp only [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBounds.1,
        Nat.mod_eq_of_lt hBounds.2]
      split <;> rfl
    have hVal :
      (wideTestFrame c fst.frame).slots c.test =
        (Flat.BinOp.ult.eval (BitVec.ofNat 32 (i / 2 ^ 32)) (BitVec.ofNat 32 (upper / 2 ^ 32)) |||
          (Flat.BinOp.eq.eval (BitVec.ofNat 32 (i / 2 ^ 32)) (BitVec.ofNat 32 (upper / 2 ^ 32)) &&&
            Flat.BinOp.ult.eval (BitVec.ofNat 32 (i % 2 ^ 32))
              (BitVec.ofNat 32 (upper % 2 ^ 32)))) := by
      dsimp only [wideTestFrame]
      simp only [Frame.set_slots, LoopCodeWide.test, LoopCodeWide.ltHi, LoopCodeWide.eqHi,
        LoopCodeWide.ltLo, LoopCodeWide.cHi, LoopCodeWide.bHi, LoopCodeWide.cLo, LoopCodeWide.bLo,
        Nat.add_left_cancel_iff, show (1 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 4 by decide,
        show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 6 by decide,
        show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide,
        show c.afterHi.nextSlot ≠ c.afterHi.nextSlot + 5 by omega,
        show c.afterHi.nextSlot ≠ c.afterHi.nextSlot + 4 by omega, ↓reduceIte]
      rw [holds.counterLo, holds.counterHi, holds.boundLo, holds.boundHi]
      rfl
    exact hVal.trans (hCmp.trans hRhs)
  exact
    ⟨{ fst with frame := wideTestFrame c fst.frame }, Reaches.of_execPure (by rfl),
      ⟨fun k hk => hpres k (by omega), rfl, rfl, rfl, rfl⟩, hTest,
      ⟨(hpres _ (show c.afterHi.nextSlot < c.afterHi.nextSlot + 4 by omega)).trans holds.counterLo,
        (hpres _ (show c.afterHi.nextSlot + 1 < c.afterHi.nextSlot + 4 by omega)).trans
          holds.counterHi,
        (hpres _ (show c.afterHi.nextSlot + 2 < c.afterHi.nextSlot + 4 by omega)).trans
          holds.boundLo,
        (hpres _ (show c.afterHi.nextSlot + 3 < c.afterHi.nextSlot + 4 by omega)).trans
          holds.boundHi⟩⟩

/-- Adding `1` to a 32-bit word wraps to zero iff `carry32 x 1#32` is `1`. -/
private theorem carry32_one_eq (x : BitVec 32) :
    (if x + 1#32 = 0#32 then (1 : BitVec 32) else 0) = carry32 x 1#32 := by
  have hx := x.isLt
  simp only [carry32, Flat.BinOp.eval]
  by_cases hWrap : x.toNat = 2 ^ 32 - 1
  · have hEq : x + 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, hWrap])
    simp only [hEq, BitVec.toNat_ofNat, hWrap, ↓reduceIte]
    decide
  · have hNe : ¬(x + 1#32 = 0#32) := fun h => by
      have hNat := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
      omega
    have hNotLt : ¬((x + 1#32).toNat < x.toNat) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [hNe, hNotLt, ↓reduceIte]

/-- Result of evaluating the three-instruction wide counter increment on a frame. -/
private def wideIncFrame (code : LoopCodeWide) (frame : Flat.Frame Width.w32.bits) :
    Flat.Frame Width.w32.bits :=
  let f₁ :=
    frame.set code.cLo (Flat.BinOp.add.eval (frame.slots code.cLo) (BitVec.ofNat Width.w32.bits 1))
  let f₂ :=
    f₁.set code.carry (Flat.BinOp.eq.eval (f₁.slots code.cLo) (BitVec.ofNat Width.w32.bits 0))
  f₂.set code.cHi (Flat.BinOp.add.eval (f₂.slots code.cHi) (f₂.slots code.carry))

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
  have hCarry :
    Flat.BinOp.eq.eval (Flat.BinOp.add.eval lo (BitVec.ofNat Width.w32.bits 1))
        (BitVec.ofNat Width.w32.bits 0) =
      carry32 (lo32 (BitVec.ofNat 64 i)) (lo32 (BitVec.ofNat 64 1)) := by
    have hEq := carry32_one_eq lo
    rw [show lo32 (BitVec.ofNat 64 i) = lo
        by
        rw [hLoEq, lo32_ofNat]
        rfl]
    simp [Flat.BinOp.eval, Width.w32, lo32_ofNat]
    exact hEq
  refine limbs_of_pair64 (x := BitVec.ofNat 64 (i + 1)) ?_ rfl hIncLt
  have hLo :
    Flat.BinOp.add.eval lo (BitVec.ofNat Width.w32.bits 1) =
      lo32 (BitVec.ofNat 64 i) + lo32 (BitVec.ofNat 64 1) := by
    simp [Flat.BinOp.eval, hLoEq, lo32_ofNat, Width.w32]
    rfl
  have hHi :
    Flat.BinOp.add.eval hi
        (Flat.BinOp.eq.eval (Flat.BinOp.add.eval lo (BitVec.ofNat Width.w32.bits 1))
          (BitVec.ofNat Width.w32.bits 0)) =
      hi32 (BitVec.ofNat 64 i) + hi32 (BitVec.ofNat 64 1) +
        carry32 (lo32 (BitVec.ofNat 64 i)) (lo32 (BitVec.ofNat 64 1)) := by
    rw [hCarry]
    simp [Flat.BinOp.eval, hHiEq, hi32_ofNat (show i < 2 ^ 64 by omega),
      hi32_ofNat (by decide : 1 < 2 ^ 64), Width.w32]
    rfl
  rw [hHi, hLo, pair64_add_carry, BitVec.ofNat_add_ofNat]

/-- Three-instruction wide counter increment establishes `IncRunOut` via
`LowerSimLimb64.pair64_add_carry`. -/
private theorem wide_inc_run {i upper : Nat} {fstB : Flat.State Width.w32.bits}
    (hb : low.before.nextSlot ≤ c.afterHi.nextSlot) (hIncLt : i + 1 < 2 ^ 64)
    (holds : c.toRep.holdsSlots i upper fstB.frame) :
    ∃ fstNext, IncRunOut c.toRep run.flat low.before i upper fstB fstNext := by
  have hLimbs := wide_inc_limbs hIncLt holds.counterLo holds.counterHi
  refine
    ⟨{ fstB with frame := wideIncFrame c fstB.frame }, Reaches.of_execPure (by rfl),
      ⟨fun k hk => by
        simp [wideIncFrame, LoopCodeWide.cLo, LoopCodeWide.cHi, LoopCodeWide.carry,
          show k ≠ c.afterHi.nextSlot by omega, show k ≠ c.afterHi.nextSlot + 1 by omega,
          show k ≠ c.afterHi.nextSlot + 8 by omega],
        rfl, rfl, rfl, rfl⟩,
      ⟨by
        dsimp only [wideIncFrame]
        simpa [Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi, LoopCodeWide.carry] using
          hLimbs.1,
        by
        dsimp only [wideIncFrame]
        simpa [Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi, LoopCodeWide.carry] using
          hLimbs.2,
        by
        simp [wideIncFrame, LoopCodeWide.bLo, LoopCodeWide.cHi, LoopCodeWide.carry,
          LoopCodeWide.cLo, holds.boundLo],
        by
        simp [wideIncFrame, LoopCodeWide.bHi, LoopCodeWide.cHi, LoopCodeWide.carry,
          LoopCodeWide.cLo, holds.boundHi]⟩⟩

/-- Preconditions for storing a borrowed wide `u64` counter into the data block. This is
proof-only evidence. -/
private structure WideStoreReady (run : Run .w32) (c : LoopCodeWide) (i : Nat)
    (fstT : Flat.State Width.w32.bits) : Prop where
  /-- counter value fits in 64 bits -/
  small : i < 2 ^ 64
  /-- frame data pointer matches `run.dataAddr` -/
  dataAddr : fstT.frame.dataAddr = run.dataAddr
  /-- low counter slot holds `i % 2 ^ 32` -/
  counterLo : fstT.frame.slots c.cLo = BitVec.ofNat Width.w32.bits (i % 2 ^ 32)
  /-- high counter slot holds `i / 2 ^ 32` -/
  counterHi : fstT.frame.slots c.cHi = BitVec.ofNat Width.w32.bits (i / 2 ^ 32)

/-- Executing the borrowed-counter store code for a wide `u64` loop writes `Memory.natBytes i 8`. -/
private theorem wide_store_reach {b : BorrowedCounterData} {i : Nat}
    {fstT : Flat.State Width.w32.bits}
    (bOk :
      BorrowedHomeOk .w32 .u64 c.toRep.afterSlots c.inBody c.home c.store (wideCounterStore c b) 4
        b)
    (hReady : WideStoreReady run c i fstT)
    (span : FreshSpanOut run scope fstT ⟨run.dataAddr + b.off, (Ty.scalar .u64).size .w32, false⟩) :
    Reaches run.flat c.store fstT
      { fstT with
        frame :=
          fstT.frame.set b.afterAlloc.nextSlot
            (BitVec.ofNat Width.w32.bits (fstT.frame.dataAddr + b.off))
        mem := fstT.mem.writeBytes (run.dataAddr + b.off) (Memory.natBytes i 8) } := by
  obtain ⟨_, -, tSlot⟩ := allocData_ok bOk.alloc
  have tEq : b.afterAlloc.nextSlot = c.afterHi.nextSlot + 9 := tSlot
  let fstF : Flat.State Width.w32.bits :=
    { fstT with
      frame :=
        fstT.frame.set b.afterAlloc.nextSlot
          (BitVec.ofNat Width.w32.bits (fstT.frame.dataAddr + b.off)) }
  have hEnds : run.dataAddr + b.off + 8 ≤ 2 ^ 32 := by
    simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, Width.bits, Width.w32] using span.ends
  have hWr : fstT.mem.writable (run.dataAddr + b.off) 8 = true := by
    simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes] using span.writable
  have hAddrMod : (fstF.frame.slots b.afterAlloc.nextSlot).toNat = run.dataAddr + b.off := by
    simp [fstF, hReady.dataAddr, Width.w32,
      Nat.mod_eq_of_lt (show run.dataAddr + b.off < 2 ^ 32 by omega)]
  have hSmall := hReady.small
  have rStore1 :=
    counter_slot_store_reach (run := run) (fst := fstF) (w := b.memWidth) (baseSlot :=
      b.afterAlloc.nextSlot) (srcSlot := c.cLo) (offset := 0) (baseAddr := run.dataAddr + b.off)
      (val := i % 2 ^ 32) (n := 4)
      ⟨by simpa [Width.w32] using (show run.dataAddr + b.off + 0 < 2 ^ 32 by omega), hAddrMod,
        bOk.widthEq, by simpa using writable_within hWr (start := 0) (len := 4) (by omega)⟩
      ⟨by simp [fstF, tEq, hReady.counterLo, LoopCodeWide.cLo], by
        simpa [Width.w32] using Nat.mod_lt i (by decide : 0 < 2 ^ 32)⟩
  let fstF1 : Flat.State Width.w32.bits :=
    { fstF with mem := fstF.mem.writeBytes (run.dataAddr + b.off) (Memory.natBytes (i % 2 ^ 32) 4) }
  have rStore2 :=
    counter_slot_store_reach (run := run) (fst := fstF1) (w := b.memWidth) (baseSlot :=
      b.afterAlloc.nextSlot) (srcSlot := c.cHi) (offset := 4) (baseAddr := run.dataAddr + b.off)
      (val := i / 2 ^ 32) (n := 4)
      ⟨by simpa [Width.w32] using (show run.dataAddr + b.off + 4 < 2 ^ 32 by omega), hAddrMod,
        bOk.widthEq, by
        simp only [fstF1, writable_writeBytes]
        exact writable_within hWr (start := 4) (len := 4) (by omega)⟩
      ⟨by simp [fstF1, fstF, tEq, hReady.counterHi, LoopCodeWide.cHi], by
        simp only [Width.w32]
        omega⟩
  rw [writeBytes_split_u64 fstT.mem (run.dataAddr + b.off) i hSmall] at rStore2
  rw [bOk.storeEq, wideCounterStore, bOk.slotEq]
  exact
    (Reaches.frameAddr _ b.afterAlloc.nextSlot b.off).seqs_cons
      (Reaches.seqs_cons (by simpa [fstF1] using rStore1)
        (Reaches.seqs_cons rStore2 (Reaches.skip _)))

/-- Fresh-home proof for a wide `u64` loop counter. -/
private theorem wide_freshHome (codeOk : c.Ok scope lo hi body low)
    (fits : low.after.dataMax ≤ run.dataBytes) :
    FreshHome run c.afterHi c.inBody c.toRep.counterVar := by
  have grows : Alloc.Grows c.afterHi c.inBody :=
    (Alloc.Grows.bump c.afterHi 9 : Alloc.Grows c.afterHi c.toRep.afterSlots).trans
      codeOk.home.grows
  have bodyG := simGrows_lowerExp codeOk.body
  rw [codeOk.after] at fits
  have hHome := codeOk.home
  generalize borrowsAt 0 body = borrowed at hHome
  cases hHome with
  | frame b bOk =>
    dsimp only [CounterRep.counterVar, LoopCodeWide.toRep]
    rw [bOk.homeEq]
    exact
      counter_freshHome_frame ⟨grows, Nat.le_trans bodyG.size fits⟩
        ⟨bOk.alloc, rfl, by rw [bOk.inBodyEq, bOk.slotEq]⟩
  | slot homeEq _
    inBody =>
    refine
      ⟨grows, Nat.le_trans bodyG.size fits, fun n hn => ?_, fun off' h => by
        simp only [homeEq] at h
        cases h⟩
    simp only [varCell, homeEq, Cell.slots] at hn
    rw [inBody]
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨by simp [LoopCodeWide.cLo], by simp⟩
    · rcases List.mem_singleton.1 hn with rfl
      exact ⟨by simp, by simp⟩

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
      wide_test_run growsHi.slots ⟨small, upperLt⟩ holds, fun below holds =>
      wide_inc_run growsHi.slots (by omega) holds, fun {i st fst₀ fstT} small invT keepsT holdsT =>
      ?_⟩
  have hHome := codeOk.home
  generalize borrowsAt 0 body = borrowed at hHome
  cases hHome with
  | frame b bOk =>
    exact
      enterFrame_shared
        ⟨small, growsHi, freshH, bOk.alloc, bOk.homeEq, hCongr, invT, keepsT, holdsT, fun span =>
          wide_store_reach bOk ⟨small, invT.dataAddr, holdsT.counterLo, holdsT.counterHi⟩ span⟩
  | slot homeEq storeEq
    _ =>
    have vc :
      varCell .w32 run.dataAddr c.toRep.counterVar = ⟨.scalar .u64, .pair c.cLo, false⟩ := by
      simp [varCell, homeEq, LoopCodeWide.cLo]
      decide
    have hReach : Reaches run.flat c.store fstT fstT := by
      rw [storeEq]
      exact Reaches.skip _
    refine ⟨fstT, hReach, invT, ?_, keepsT, holdsT⟩
    rw [vc]
    have hSmall64 : i < 18446744073709551616 := by simpa [Scalar.size] using small
    simp [Holds, Ty.admits, Scalar.size, hSmall64, holdsT.counterLo, holdsT.counterHi, Scalar.bytes,
      Width.bytes, Width.w32]

end wideRep

/-- Frame after moving the four evaluated wide loop bound operands into `(bLo, bHi, cLo, cHi)`. -/
private def wideMovesFrame (c : LoopCodeWide) (f : Flat.Frame Width.w32.bits) :
    Flat.Frame Width.w32.bits :=
  let f₁ := f.set c.bLo (c.hiLo.eval f)
  let f₂ := f₁.set c.bHi (c.hiHi.eval f₁)
  let f₃ := f₂.set c.cLo (c.loLo.eval f₂)
  f₃.set c.cHi (c.loHi.eval f₃)

/-- Evaluating an operand depends only on the slots in `operandSlots`. -/
private theorem loop_op_eval_congr {bits : Nat} {op : Flat.Operand} {f₁ f₂ : Flat.Frame bits}
    (h : ∀ k ∈ operandSlots op, f₂.slots k = f₁.slots k) : op.eval f₂ = op.eval f₁ := by
  cases op with
  | slot k => exact h k (by simp [operandSlots])
  | imm _ => rfl

/-- Slot-ordering and preservation preconditions for `wideMovesFrame_holds`. This is proof-only
evidence. -/
private structure WideMovesSlotsOk (c : LoopCodeWide) (before : Alloc)
    (f₁ f₂ : Flat.Frame Width.w32.bits) : Prop where
  /-- allocator slots grew from `before` to `c.afterHi` -/
  beforeLe : before.nextSlot ≤ c.afterHi.nextSlot
  /-- allocator slots grew from `c.afterLo` to `c.afterHi` -/
  afterLoLe : c.afterLo.nextSlot ≤ c.afterHi.nextSlot
  /-- upper-bound evaluation preserved all slots below `c.afterLo.nextSlot` -/
  keptLo : ∀ k < c.afterLo.nextSlot, f₂.slots k = f₁.slots k
  /-- lower-bound operand slots lie below `c.afterLo.nextSlot` -/
  loBelow : ∀ k ∈ operandSlots c.loLo ++ operandSlots c.loHi, k < c.afterLo.nextSlot
  /-- upper-bound operand slots lie below `c.afterHi.nextSlot` -/
  hiBelow : ∀ k ∈ operandSlots c.hiLo ++ operandSlots c.hiHi, k < c.afterHi.nextSlot

/-- Evaluated 32-bit limb values of the lower and upper bounds for `wideMovesFrame_holds`. This is
proof-only evidence. -/
private structure WideMovesValsOk (c : LoopCodeWide) (f₁ f₂ : Flat.Frame Width.w32.bits)
    (loVal hiVal : Nat) : Prop where
  /-- low operand of the lower bound evaluates to `loVal % 2 ^ 32` -/
  loLo : c.loLo.eval f₁ = BitVec.ofNat Width.w32.bits (loVal % 2 ^ 32)
  /-- high operand of the lower bound evaluates to `loVal / 2 ^ 32` -/
  loHi : c.loHi.eval f₁ = BitVec.ofNat Width.w32.bits (loVal / 2 ^ 32)
  /-- low operand of the upper bound evaluates to `hiVal % 2 ^ 32` -/
  hiLo : c.hiLo.eval f₂ = BitVec.ofNat Width.w32.bits (hiVal % 2 ^ 32)
  /-- high operand of the upper bound evaluates to `hiVal / 2 ^ 32` -/
  hiHi : c.hiHi.eval f₂ = BitVec.ofNat Width.w32.bits (hiVal / 2 ^ 32)

/-- Moving the four evaluated wide bound operands into `(bLo, bHi, cLo, cHi)` preserves slots
below `before` and establishes `c.toRep.holdsSlots`. -/
private theorem wideMovesFrame_holds {c : LoopCodeWide} {before : Alloc}
    {f₁ f₂ : Flat.Frame Width.w32.bits} {loVal hiVal : Nat}
    (hSlots : WideMovesSlotsOk c before f₁ f₂) (hVals : WideMovesValsOk c f₁ f₂ loVal hiVal) :
    (∀ k < before.nextSlot, (wideMovesFrame c f₂).slots k = f₂.slots k) ∧
      c.toRep.holdsSlots loVal hiVal (wideMovesFrame c f₂) := by
  have hB := hSlots.beforeLe
  have hG := hSlots.afterLoLe
  refine
    ⟨fun k hk => by
      dsimp only [wideMovesFrame]
      simp only [Frame.set_slots, LoopCodeWide.cHi, LoopCodeWide.cLo, LoopCodeWide.bHi,
        LoopCodeWide.bLo, show k ≠ c.afterHi.nextSlot by omega,
        show k ≠ c.afterHi.nextSlot + 1 by omega, show k ≠ c.afterHi.nextSlot + 2 by omega,
        show k ≠ c.afterHi.nextSlot + 3 by omega, ↓reduceIte],
      ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only [wideMovesFrame]
    simp only [Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.cHi,
      show c.afterHi.nextSlot ≠ c.afterHi.nextSlot + 1 by omega, ↓reduceIte]
    rw [← hVals.loLo]
    exact
      loop_op_eval_congr fun k hk => by
        have hlt := hSlots.loBelow k (by simp [hk])
        simp [Frame.set_slots, LoopCodeWide.bHi, LoopCodeWide.bLo,
          show k ≠ c.afterHi.nextSlot + 2 by omega, show k ≠ c.afterHi.nextSlot + 3 by omega,
          hSlots.keptLo k hlt]
  · dsimp only [wideMovesFrame]
    simp only [Frame.set_slots, ↓reduceIte]
    rw [← hVals.loHi]
    exact
      loop_op_eval_congr fun k hk => by
        have hlt := hSlots.loBelow k (by simp [hk])
        simp [Frame.set_slots, LoopCodeWide.cLo, LoopCodeWide.bHi, LoopCodeWide.bLo,
          show k ≠ c.afterHi.nextSlot by omega, show k ≠ c.afterHi.nextSlot + 2 by omega,
          show k ≠ c.afterHi.nextSlot + 3 by omega, hSlots.keptLo k hlt]
  · dsimp only [wideMovesFrame]
    simp only [Frame.set_slots, LoopCodeWide.bLo, LoopCodeWide.cHi, LoopCodeWide.cLo,
      LoopCodeWide.bHi, show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot + 1 by omega,
      show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot by omega,
      show c.afterHi.nextSlot + 2 ≠ c.afterHi.nextSlot + 3 by omega, ↓reduceIte]
    exact hVals.hiLo
  · dsimp only [wideMovesFrame]
    simp only [Frame.set_slots, LoopCodeWide.bHi, LoopCodeWide.cHi, LoopCodeWide.cLo,
      show c.afterHi.nextSlot + 3 ≠ c.afterHi.nextSlot + 1 by omega,
      show c.afterHi.nextSlot + 3 ≠ c.afterHi.nextSlot by omega, ↓reduceIte]
    rw [← hVals.hiHi]
    exact
      loop_op_eval_congr fun k hk => by
        have hlt := hSlots.hiBelow k (by simp [hk])
        simp [Frame.set_slots, LoopCodeWide.bLo, show k ≠ c.afterHi.nextSlot + 2 by omega]

section wideInit

-- context and loop components for wide loop initialization
variable {base : ExpSimCtx .w32} {lo hi : Atom} {limit : Nat} {body : Exp} {out : Core.Outcome}
  {loVal hiVal : Nat}

/-- Evaluating the bounds of a wide `u64` loop and initializing `(cLo, cHi, bLo, bHi)` establishes
`LoopInitOut`. -/
private theorem loop_sim_wide_init {c : LoopCodeWide}
    (ready : LoopSimReady ⟨base, ⟨.u64, lo, hi, limit, body⟩, out, loVal, hiVal⟩)
    (codeOk : c.Ok base.low.scope lo hi body base.low) :
    ∃ fstInit,
      LoopInitOut ⟨base, ⟨.u64, lo, hi, limit, body⟩, out, loVal, hiVal⟩ c.toRep
        [.tick 1, c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo,
          .mov c.cHi c.loHi]
        fstInit := by
  have hLo := Atom.evalScalar_eval ready.loEval
  have hHi := Atom.evalScalar_eval ready.hiEval
  have invT := ready.before.inv.tick
  have growsLo := simGrows_atomWide codeOk.lo
  have growsHi := simGrows_atomWide codeOk.hi
  have hWideU64 : Width.w32.bytes < Scalar.bytes .w32 .u64 := by decide
  obtain ⟨fst₁, wLo⟩ :=
    atomWide_word_out (query :=
      ⟨⟨base.run, base.low.scope, base.low.before, base.state.tick,
          { base.flatState with cost := base.flatState.cost + 1 }⟩,
        c.afterLo, lo, c.loCode, c.loLo, c.loHi, .u64, loVal⟩)
      invT codeOk.lo hLo hWideU64
  have invLo := (wLo.fresh.inv invT).realloc (ready.before.inv.allocated.grow growsLo)
  obtain ⟨fst₂, wHi⟩ :=
    atomWide_word_out (query :=
      ⟨⟨base.run, base.low.scope, c.afterLo, base.state.tick, fst₁⟩, c.afterHi, hi, c.hiCode,
        c.hiLo, c.hiHi, .u64, hiVal⟩)
      invLo codeOk.hi hHi hWideU64
  have hMoves :=
    wideMovesFrame_holds (c := c) (before := base.low.before) (f₁ := fst₁.frame) (f₂ := fst₂.frame)
      ⟨(growsLo.trans growsHi).slots, growsHi.slots, fun k hk => wHi.fresh.slots k hk,
        atomWide_below ready.before.inv hLo codeOk.lo, atomWide_below invLo hHi codeOk.hi⟩
      ⟨wLo.lo, wLo.hi, wHi.lo, wHi.hi⟩
  exact
    ⟨{ fst₂ with frame := wideMovesFrame c fst₂.frame },
      (Reaches.tick base.flatState 1).seqs_cons
        (wLo.reach.seqs_cons (wHi.reach.seqs_cons (Reaches.of_execPure (by rfl)))),
      (wLo.fresh.trans (wHi.fresh.mono growsLo.slots)).trans ⟨hMoves.1, rfl, rfl, rfl, rfl⟩,
      hMoves.2⟩

end wideInit

/-- A wide `u64` loop on a 32-bit target simulates when its body does. -/
private theorem loop_sim_wide {s : LoopSimCtx .w32} (ready : LoopSimReady s)
    (hty : s.term.ty = .u64) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  cases s with
  | mk base term out loVal hiVal =>
    cases term with
    | mk ty lo hi limit body =>
      dsimp only at hty
      subst hty
      have hiEval := Atom.evalScalar_eval ready.hiEval
      obtain ⟨c, codeOk⟩ := lowered_loop_wide ready.before.inv.scopeWidth rfl ready.before.lowered
      obtain ⟨fst₆, init⟩ := loop_sim_wide_init ready codeOk
      have upperLt : hiVal < 2 ^ 64 := by simpa [Scalar.size] using ready.before.inv.atom_lt hiEval
      exact
        loop_sim_run ready
          ⟨c.toRep, c.inner, c.afterBody,
            [.tick 1, c.loCode, c.hiCode, .mov c.bLo c.hiLo, .mov c.bHi c.hiHi, .mov c.cLo c.loLo,
              .mov c.cHi c.loHi],
            fst₆, wide_repOk codeOk ready.before.fits upperLt, codeOk.body, codeOk.after,
            codeOk.code, init⟩

/-! ## Top-level loop simulation -/

/-- A loop simulates when its body does, running the Flat `loop` against `Exp.iterate` after
evaluating the bounds. -/
public theorem loop_sim (width : Width) {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (sim : ExpSim width body) : ExpSim width (.loop ty lo hi limit body) := by
  intro run low chk st fst out before eval
  obtain ⟨tyUnit, counterTy, typedBody⟩ := typed_loop ⟨ty, lo, hi, limit, body⟩ before.typed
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
            ⟨⟨run, low, chk, st, fst⟩, ⟨ty, lo, hi, limit, body⟩, out, l, h⟩
          have ready : LoopSimReady ctx :=
            ⟨sim, before, tyUnit, counterTy, typedBody, loEval, hiEval, within, eval⟩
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
          · exact loop_sim_narrow ready hwide
      · simp at eval

end Millipede.Lower.Sim
