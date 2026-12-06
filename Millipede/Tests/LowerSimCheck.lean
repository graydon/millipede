module

public import Millipede.Compile.LowerSim
meta import Millipede.Compile.LowerSim

/-!
# The simulation relation of lower on compiled examples

This file evaluates `Lower.Sim.Inv`, and the premises and conclusion of `Lower.Sim.ExpSim`, on
runs of `kindOf`, `bump` and `twice`, and on returns of a narrow scalar from a slot, of a structure
of two words from the data block and of a structure of three words through the hidden pointer,
by `same8`, `pair` and `wide`. `invB` is `Inv` as a check, with every universally
quantified address restricted to a window that covers the memory in use, and `beforeB` and
`finishB` are the parts of `Before` and `Finish` that a run decides.

A run is followed at every Core term it evaluates. `walk` lists those points in the order
`Core.Exp.eval` reaches them, each with the scope, destination, target, allocation state and
borrow checker's loans that `lower` and the checks gave the term, found by running their own
steps. `execT` runs the Flat body and records the state at each `tick`, and the code of every
Core term begins with one, so the points and the ticks pair up in order. At each pair the tests
check `invB` and that the Flat cost equals the Core step count, and they run the term's own
lowered code from that Flat state and check `beforeB` and `finishB` against the Core outcome.
Every construct the three functions use is checked this way: atoms, unary and binary operations,
reads, borrows, structures, calls, `let`, assignment, sequences, conditionals, loops and
`return`. `Before.callees` is not evaluated, because it is about every input of a callee.

The suite catches seeded bugs: making `Lower.resolvePlace` give `.mem n 1` for a dereference
makes the checks of `bump` and `twice` fail, and so does making the target cell of a reference
parameter read-only in `targetCells`, because an exclusive reference to it then has no word.
Taking a narrow argument's word as it came, without the mask of `Lower.lowerParams`, makes the
check of `same8` fail, because the slot then holds bits above the byte.
-/

namespace Millipede.Tests.LowerSimCheck

open Millipede.Core
open Millipede.Lower
open Millipede.Lower.Sim

/-! ## The relation as checks -/

/-- The window of addresses the checks look at, which covers the memory of the tests. -/
def window : List Nat := List.range 20480

/-- The addresses of a span. -/
def spanAddrs (s : Span) : List Nat := (List.range s.len).map (s.addr + ·)

/-- `SliceHolds` as a check. -/
def sliceHoldsB (homeOf : Path → Option PathHome) (fst : Flat.State 64) (n : Nat)
    (exclusive : Bool) (elem : Ty) (array : Path) (start len : Nat) : Bool :=
  match homeOf array with
  | some home =>
    match home.ty with
    | .arr e count => e == elem && start + len ≤ count && (!exclusive || home.writable) &&
        len < 2 ^ 64 &&
        fst.frame.slots n == BitVec.ofNat 64 (home.addr + start * elem.size .w64) &&
        fst.frame.slots (n + 1) == BitVec.ofNat 64 len
    | _ => false
  | none => false

/-- `Holds` as a check. -/
def holdsB (homeOf : Path → Option PathHome) (fst : Flat.State 64) (cell : Cell) (v : Val) :
    Bool :=
  match cell.place with
  | .none => cell.ty == .unit && v == .unit
  | .slot n =>
    cell.ty.admits .w64 v &&
      match wordOf homeOf cell.ty v with
      | some w => fst.frame.slots n == BitVec.ofNat 64 w
      | none => false
  | .pair n =>
    match cell.ty, v with
    | .slice exclusive elem, .slice array start len =>
      sliceHoldsB homeOf fst n exclusive elem array start len
    | _, _ => false
  | .mem addr =>
    match Sim.Ty.encodeIn .w64 homeOf cell.ty v with
    | some bytes => fst.mem.readBytes addr bytes.length == bytes
    | none => false

/-- `CellsApart` as a check. -/
def apartB (cells : List Cell) : Bool :=
  (List.range cells.length).all fun i => (List.range cells.length).all fun j =>
    i == j ||
      match cells[i]?.bind (Cell.span .w64), cells[j]?.bind (Cell.span .w64) with
      | some s, some t => !(s.exclusive || t.exclusive) || s.disjoint t
      | _, _ => true

/-- `Run.mayWrite` as a check. -/
def mayWriteB (run : Run .w64) (a : Nat) : Bool :=
  run.free a || run.spans.any fun span => span.exclusive && span.contains a

/-- `RunOk` as a check, on the window. -/
def runOkB (run : Run .w64) : Bool :=
  run.core.width.bits == 64 &&
    window.all (fun a => !run.free a || !run.entry.regions.any (·.contains a)) &&
    (List.range run.dataBytes).all (fun k => run.free (run.dataAddr + k)) &&
    run.dataAddr + run.dataBytes ≤ 2 ^ 64 &&
    run.targets.all fun c => match c.span .w64 with
      | some s => (spanAddrs s).all (!run.free ·)
      | none => true

/-- `SpansOk` as a check. -/
def spansB (run : Run .w64) (scope : Scope) (mem : Memory) : Bool :=
  (cellsOf run scope).all fun c => match c.span .w64 with
    | some s => s.addr + s.len ≤ 2 ^ 64 && mem.readable s.addr s.len &&
        (!c.writable || mem.writable s.addr s.len && (spanAddrs s).all (mayWriteB run))
    | none => true

/-- `HiddenOk` as a check. -/
def hiddenOkB (run : Run .w64) (scope : Scope) (mem : Memory) : Bool :=
  match scope.result with
  | .hidden bytes =>
    run.hidden + bytes ≤ 2 ^ 64 && mem.writable run.hidden bytes &&
      (spanAddrs ⟨run.hidden, bytes, true⟩).all (fun a => !run.free a &&
        run.spans.any fun span => span.exclusive && span.contains a) &&
      (cellsOf run scope).all fun c => match c.span .w64 with
        | some s => s.disjoint ⟨run.hidden, bytes, true⟩
        | none => true
  | _ => true

/-- `Allocated` as a check. -/
def allocatedB (run : Run .w64) (scope : Scope) (alloc : Alloc) : Bool :=
  ((cellsOf run scope).flatMap Cell.slots).all (fun n =>
    n < alloc.nextSlot && !(hiddenSlots scope).contains n) &&
  (hiddenSlots scope).all (· < alloc.nextSlot) &&
  scope.vars.all (fun v => match v.home with
    | .frame off => off + v.ty.size .w64 ≤ alloc.dataTop
    | _ => true) &&
  alloc.dataTop ≤ alloc.dataMax

/-- `Inv` as a check, with its addresses restricted to `window`. -/
def invB (run : Run .w64) (scope : Scope) (alloc : Alloc) (st : Core.State)
    (fst : Flat.State 64) : Bool :=
  let cells := cellsOf run scope
  runOkB run && scope.width.bits == 64 &&
  st.cells.length == cells.length &&
  (List.range cells.length).all (fun i =>
    match cells[i]?, st.cells[i]? with
    | some cell, some v => holdsB (homeIn run scope) fst cell v
    | _, _ => false) &&
  decide (cells.flatMap Cell.slots).Nodup &&
  allocatedB run scope alloc &&
  apartB cells &&
  spansB run scope fst.mem &&
  hiddenOkB run scope fst.mem &&
  fst.frame.dataAddr == run.dataAddr &&
  fst.mem.regions == frameRegion run.dataAddr run.dataBytes :: run.entry.regions &&
  window.all (fun a => run.free a ||
    run.spans.any (fun span => span.exclusive && span.contains a) ||
    fst.mem.bytes a == run.entry.bytes a) &&
  fst.world == st.world &&
  (hiddenSlots scope).all (fun n => fst.frame.slots n == BitVec.ofNat 64 run.hidden) &&
  Borrow.NoAlias.pointsDown st

/-- `DestOk` as a check. -/
def destOkB (run : Run .w64) (scope : Scope) (alloc : Alloc) (fst : Flat.State 64) (ty : Ty)
    (dest : Dest) (target : Target) : Bool :=
  let cells := cellsOf run scope
  (destSlots dest).all (fun n => n < alloc.nextSlot && !(hiddenSlots scope).contains n) &&
  destFits ty dest &&
  (match dest with
    | .mem a o => ty.size .w64 == 0 || (fst.frame.slots a).toNat + o < 2 ^ 64
    | _ => true) &&
  match target with
  | .fresh =>
    (destSlots dest).all (fun n => cells.all fun cell => !cell.slots.contains n) &&
    match (destCell fst ty dest).bind (Cell.span .w64) with
    | some s => s.len == 0 || run.dataAddr ≤ s.addr && s.addr + s.len ≤ run.dataAddr + alloc.dataTop &&
        cells.all fun c => match c.span .w64 with
          | some t => s.disjoint t
          | none => true
    | none => true
  | .place path =>
    !Lower.Ty.holdsRef ty &&
    match dest with
    | .slot n | .pair n => path.sel.isEmpty &&
        match cellAt cells path.root with
        | some c => c.slots.head? == some n && c.ty == ty && c.writable
        | none => false
    | .mem a o => homeIn run scope path == some ⟨effectiveAddr (fst.frame.slots a) o, ty, true⟩ &&
        cells.all fun c => !c.slots.contains a || c.isRef
    | .none => path.sel.isEmpty &&
        match cellAt cells path.root with
        | some c => c.place == .none && c.ty == ty
        | none => false

/-- `Keeps` as a check. -/
def keepsB (run : Run .w64) (scope : Scope) (alloc : Alloc) (ty : Option Ty) (dest : Dest)
    (fst₀ fst : Flat.State 64) : Bool :=
  let cells := cellsOf run scope
  (List.range alloc.nextSlot).all (fun n =>
    cells.any (fun c => c.slots.contains n && !c.isRef && c.writable) ||
      (destWrites dest).contains n ||
      fst.frame.slots n == fst₀.frame.slots n) &&
  (window.filter fun a => run.dataAddr ≤ a && a < run.dataAddr + alloc.dataTop).all fun a =>
    cells.any (fun c => match c.span .w64 with
      | some s => s.contains a
      | none => false) ||
    (match ty with
      | some t => match (destCell fst₀ t dest).bind (Cell.span .w64) with
        | some s => s.contains a
        | none => false
      | none => false) ||
    fst.mem.bytes a == fst₀.mem.bytes a

/-- `Finish` as a check. -/
def finishB (run : Run .w64) (scope : Scope) (alloc : Alloc) (ty : Option Ty) (dest : Dest)
    (target : Target) (fst₀ : Flat.State 64) (out : Core.Outcome) :
    Flat.Outcome 64 → Bool
  | .normal fst =>
    keepsB run scope alloc ty dest fst₀ fst &&
    match out.signal with
    | .normal v =>
      (match ty with
        | some t => t != .unit || v == .unit
        | none => false) &&
      match target with
      | .fresh =>
        invB run scope alloc out.state fst &&
          match ty with
          | some t => match destCell fst t dest with
            | some cell => holdsB (homeIn run scope) fst cell v
            | none => true
          | none => true
      | .place path =>
        match out.state.set path v with
        | some st' => invB run scope alloc st' fst
        | none => false
    | _ => false
  | .branch depth fst =>
    keepsB run scope alloc ty dest fst₀ fst &&
      (out.signal == .brk && depth == 2 || out.signal == .cont && depth == 0) &&
      invB run scope alloc out.state fst
  | .ret vals fst =>
    match out.signal with
    | .ret v => resultRepresents .w64 scope.result scope.resultTy v [run.hidden]
        (vals.map (·.toNat)) fst.mem && invB run scope alloc out.state fst
    | _ => false
  | _ => false

/-! ## Following a run -/

/-- A point of a run: a Core term, the Core state it is evaluated in, and how `lower` lowered
it and the checks saw it. -/
structure Point where
  /-- the term -/
  exp : Exp
  /-- the Core state -/
  st : Core.State
  /-- the scope it was lowered in -/
  scope : Scope
  /-- its destination -/
  dest : Dest
  /-- what the destination stands for -/
  target : Target
  /-- the allocation state before it -/
  alloc : Alloc
  /-- the checker's context, loans and live levels -/
  chk : Checked

/-- Run a lowering step from an allocation state. -/
def runM {α : Type} (m : M α) (a : Alloc) : Option (α × Alloc) := (m.run a).toOption

/-- The points of `count` iterations of a loop body from counter value `counter`. -/
def walkIterate (body : Nat → Core.State → List Point × Option Core.Outcome) :
    Nat → Nat → Core.State → List Point
  | 0, _, _ => []
  | count + 1, counter, st =>
    let (points, out) := body counter st
    points ++ match out with
      | some ⟨.normal _, st'⟩ | some ⟨.cont, st'⟩ => walkIterate body count (counter + 1) st'
      | _ => []

/-- The checker's view of a term in a context, with loans and live levels. -/
def checkedAt (ctx : Check.Ctx) (loans : List Borrow.Loan) (liveAfter : List Nat) (e : Exp) :
    Checked :=
  ⟨ctx, ((Check.typeOf ctx e).toOption).join, loans, liveAfter⟩

/-- The points of a run of a term from a state, the term's own first, with how `lower` lowered
each and the checks saw it. Only the constructs of the tests' functions are followed into. -/
def walk (ctx : Core.Ctx) : Exp → Scope → Checked → Dest → Target → Alloc → Core.State →
    List Point
  | e@(.letIn ty bound body), scope, chk, dest, target, a, st =>
    let here : Point := ⟨e, st, scope, dest, target, a, chk⟩
    let inner := chk.ctx.push ty .local
    let boundLive := chk.liveAfter ++ Borrow.usedLevels inner body
    let boundChk := checkedAt chk.ctx chk.loans boundLive bound
    let held := match Borrow.borrowExp chk.ctx chk.loans boundLive bound with
      | .ok targets => targets.map (⟨inner.vars.length - 1, ·⟩)
      | .error _ => []
    let bodyChk := checkedAt inner (held ++ chk.loans) chk.liveAfter body
    match runM (do
        let home ← homeFor scope.width ty (borrowsAt 0 body)
        let (_, hd) ← homeDest ty home
        pure (home, hd)) a with
    | some ((home, hd), a₁) =>
      let inBound := walk ctx bound scope boundChk hd .fresh a₁ st.tick
      match runM (lowerExp scope bound hd) a₁, bound.eval ctx st.tick with
      | some (_, a₂), some ⟨.normal v, st'⟩ =>
        here :: inBound ++ walk ctx body (scope.push ⟨ty, home, true⟩) bodyChk dest target a₂
          (st'.push v)
      | _, _ => here :: inBound
    | none => [here]
  | e@(.seq first second), scope, chk, dest, target, a, st =>
    let here : Point := ⟨e, st, scope, dest, target, a, chk⟩
    let firstChk := checkedAt chk.ctx chk.loans
      (chk.liveAfter ++ Borrow.usedLevels chk.ctx second) first
    let inFirst := walk ctx first scope firstChk .none .fresh a st.tick
    match runM (lowerExp scope first .none) a, first.eval ctx st.tick with
    | some (_, a₁), some ⟨.normal _, st'⟩ =>
      here :: inFirst ++ walk ctx second scope (checkedAt chk.ctx chk.loans chk.liveAfter second)
        dest target a₁ st'
    | _, _ => here :: inFirst
  | e@(.ite cond thenBranch elseBranch), scope, chk, dest, target, a, st =>
    let here : Point := ⟨e, st, scope, dest, target, a, chk⟩
    let partChk (part : Exp) := checkedAt chk.ctx chk.loans chk.liveAfter part
    match runM (atomOperand scope cond) a with
    | some (_, a₁) =>
      match cond.evalScalar ctx.width st.cells .bool, runM (lowerExp scope thenBranch dest) a₁ with
      | some 1, _ =>
        here :: walk ctx thenBranch scope (partChk thenBranch) dest target a₁ st.tick
      | some 0, some (_, a₂) =>
        here :: walk ctx elseBranch scope (partChk elseBranch) dest target a₂ st.tick
      | _, _ => [here]
    | none => [here]
  | e@(.assign p rhs), scope, chk, dest, target, a, st =>
    let here : Point := ⟨e, st, scope, dest, target, a, chk⟩
    let rhsChk := checkedAt chk.ctx chk.loans (chk.liveAfter ++ Borrow.placeLevels chk.ctx p) rhs
    match runM (resolvePlace scope p) a, p.resolve ctx.width st.tick with
    | some (r, a₁), some path =>
      here :: walk ctx rhs scope rhsChk r.loc.dest (.place path) a₁ st.tick
    | _, _ => [here]
  | e@(.loop ty lo hi _ body), scope, chk, dest, target, a, st =>
    let here : Point := ⟨e, st, scope, dest, target, a, chk⟩
    let preamble : M Home := do
      let _ ← atomOperand scope lo
      let _ ← atomOperand scope hi
      let counter ← freshSlot
      let _ ← freshSlot
      let _ ← freshSlot
      if borrowsAt 0 body then
        let off ← allocData scope.width (.scalar ty)
        let _ ← freshSlot
        let _ ← accessOf (ty.bytes scope.width)
        pure (.frame off)
      else pure (.slot counter)
    let innerCtx : Check.Ctx := { chk.ctx.push (.scalar ty) .counter with inLoop := true }
    let bodyChk := checkedAt innerCtx chk.loans
      (chk.liveAfter ++ Borrow.usedLevels chk.ctx e) body
    match runM preamble a, lo.evalScalar ctx.width st.cells ty,
        hi.evalScalar ctx.width st.cells ty with
    | some (home, a₁), some l, some h =>
      let inner : Scope := { scope.push ⟨.scalar ty, home, false⟩ with inLoop := true }
      here :: walkIterate (fun i s =>
          (walk ctx body inner bodyChk .none .fresh a₁ (s.push (.scalar ty i)),
            (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop))
        (h - l) l st.tick
    | _, _, _ => [here]
  | e, scope, chk, dest, target, a, st => [⟨e, st, scope, dest, target, a, chk⟩]

/-- Run a Flat statement as `Flat.exec` does, and list the state at each `tick`. -/
def execT (ctx : Flat.Ctx 64) : Nat → Flat.Stmt → Flat.State 64 →
    Flat.Outcome 64 × List (Flat.State 64)
  | 0, _, _ => (.outOfFuel, [])
  | fuel + 1, .seq first second, st =>
    match execT ctx fuel first st with
    | (.normal st', ticks) =>
      let (out, ticks') := execT ctx fuel second st'
      (out, ticks ++ ticks')
    | other => other
  | fuel + 1, .ite cond thenBranch elseBranch, st =>
    if cond.eval st.frame = 0 then execT ctx fuel elseBranch st
    else execT ctx fuel thenBranch st
  | fuel + 1, .block body, st =>
    match execT ctx fuel body st with
    | (.branch 0 st', ticks) => (.normal st', ticks)
    | (.branch (d + 1) st', ticks) => (.branch d st', ticks)
    | other => other
  | fuel + 1, .loop body, st =>
    match execT ctx fuel body st with
    | (.branch 0 st', ticks) =>
      let (out, ticks') := execT ctx fuel (.loop body) st'
      (out, ticks ++ ticks')
    | (.branch (d + 1) st', ticks) => (.branch d st', ticks)
    | other => other
  | _ + 1, .tick n, st => (Flat.execSimple ctx st (.tick n), [st])
  | _ + 1, s, st => (Flat.execSimple ctx st s, [])

/-! ## One call of a compiled function -/

/-- Everything the checks of one call need: the run, the points of the Core run and the Flat
states at the ticks of the body. -/
structure Call where
  /-- the run -/
  run : Run .w64
  /-- the points of the Core run -/
  points : List Point
  /-- the Flat states at the ticks of the body -/
  ticks : List (Flat.State 64)

/-- The cells of the targets of the reference and slice parameters, in parameter order, at the
spans the call passes. -/
def targetCells : List Ty → List Val → List Span → List Cell
  | .ref _ target :: tys, _ :: vals, span :: spans =>
    ⟨target, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | .slice _ elem :: tys, .agg elems :: vals, span :: spans =>
    ⟨.arr elem elems.length, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | _ :: tys, _ :: vals, spans => targetCells tys vals spans
  | _, _, _ => []

/-- What a call is made with: its contexts, the free stack, the function, the address of its data
block, the Core arguments, their words and the caller's memory. This is data. -/
structure CallInput where
  /-- the Core context -/
  core : Core.Ctx
  /-- the Flat context -/
  flat : Flat.Ctx 64
  /-- the free stack -/
  free : Nat → Bool
  /-- the function -/
  fn : Fn
  /-- the address of the data block -/
  dataAddr : Nat
  /-- the Core arguments -/
  vals : List Val
  /-- the argument words -/
  words : List Nat
  /-- the caller's memory -/
  mem : Memory

/-- Set up one call as `lowerFn` lowers the function and `Fn.meaning` starts its body. -/
def setup (input : CallInput) : Option Call := do
  let f := input.fn
  let flatFn ← (lowerFn .w64 f).toOption
  let conv ← (Convention.ofSig .w64 f.sig).toOption
  let view := callView .w64 f.sig conv input.vals input.words input.mem
  let hidden : Nat := match conv.result with | .hidden _ => 1 | _ => 0
  let ((params, dest), a₀) ← runM (do
    let params ← lowerParams .w64 f.body f.sig.params conv.params hidden f.sig.params.length
    let (_, dest, _) ← tempFor .w64 f.sig.result
    pure (params, dest)) { nextSlot := conv.argWords }
  let scope : Scope := { width := .w64, vars := params.vars.reverse, inLoop := false,
                         resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 }
  let run : Run .w64 :=
    { core := input.core, flat := input.flat, dataAddr := input.dataAddr,
      dataBytes := flatFn.dataBytes, free := input.free, entry := input.mem,
      spans := view.spans, targets := (targetCells f.sig.params input.vals view.spans).reverse,
      hidden := if hidden = 1 then input.words.headD 0 else 0 }
  let entry ← entryCells f.sig.params input.vals 0
  let st : Core.State :=
    { cells := entry.params.reverse ++ entry.targets.reverse, world := [], steps := 0 }
  let ctx : Check.Ctx := { width := .w64, vars := f.sig.params.reverse.map (⟨·, .param⟩),
                           result := f.sig.result, inLoop := false,
                           callable := [("bump", ⟨[.ref true .u64], .unit⟩)] }
  let entryMem ← enterFrame input.mem input.dataAddr flatFn.dataBytes
  let fst : Flat.State 64 :=
    { frame := Flat.Frame.entry (input.words.map (BitVec.ofNat 64)) input.dataAddr,
      mem := entryMem, world := [], cost := 0 }
  let (_, ticks) := execT input.flat 10000 flatFn.body fst
  pure ⟨run, walk input.core f.body scope (checkedAt ctx [] [] f.body) dest .fresh a₀ st, ticks⟩

/-- The scope agrees with the checker's context, as `Agrees` says. -/
def agreesB (scope : Scope) (ctx : Check.Ctx) : Bool :=
  ctx.width.bits == scope.width.bits && ctx.vars.map (·.ty) == scope.vars.map (·.ty) &&
    ctx.inLoop == scope.inLoop && ctx.result == scope.resultTy &&
    (ResultClass.ofTy scope.width scope.resultTy).toOption == some scope.result

/-- `Before`'s decidable parts at a point whose Flat state is `fst`. -/
def beforeB (call : Call) (p : Point) (fst : Flat.State 64) : Bool :=
  match Check.typeOf p.chk.ctx p.exp, runM (lowerExp p.scope p.exp p.dest) p.alloc with
  | .ok ty, some (_, after) =>
    ty == p.chk.ty && after.dataMax ≤ call.run.dataBytes &&
      (Borrow.borrowExp p.chk.ctx p.chk.loans p.chk.liveAfter p.exp).toOption.isSome &&
      agreesB p.scope p.chk.ctx &&
      invB call.run p.scope p.alloc p.st fst &&
      (Borrow.NoAlias.visits call.run.core p.exp p.st).all (·.sound .w64) &&
      (match ty with
        | some t => destOkB call.run p.scope p.alloc fst t p.dest p.target
        | none => true)
  | _, _ => false

/-- `Finish`'s check at a point: the term's lowered code, run from the point's Flat state,
finishes as the Core term does. -/
def finishAt (call : Call) (p : Point) (fst : Flat.State 64) : Bool :=
  match runM (lowerExp p.scope p.exp p.dest) p.alloc, p.exp.eval call.run.core p.st with
  | some (code, _), some out =>
    finishB call.run p.scope p.alloc p.chk.ty p.dest p.target fst out
      (Flat.exec call.run.flat 10000 code fst)
  | _, _ => false

/-- Every check of one call: the points and ticks pair up, and at each pair `Inv` holds, the
cost is the step count, and the term's premises and conclusion hold. -/
def checkCall (call : Call) : Bool :=
  call.points.length == call.ticks.length &&
    (call.points.zip call.ticks).all fun (p, fst) =>
      fst.cost == p.st.steps && beforeB call p fst && finishAt call p fst

/-- The constructs of the points of a call, by name, for the record of what was checked. -/
def kinds (call : Call) : List String :=
  (call.points.map fun p => match p.exp with
    | .atom _ => "atom" | .bin .. => "bin" | .un .. => "un" | .read _ => "read"
    | .borrow .. => "borrow" | .mk .. => "mk" | .call .. => "call" | .letIn .. => "letIn"
    | .assign .. => "assign" | .seq .. => "seq" | .ite .. => "ite" | .loop .. => "loop"
    | .ret _ => "ret" | _ => "other").eraseDups

/-! ## The examples -/

/-- The oracle of the tests, which answers every call with the word 5 and no bytes. -/
def oracle : Oracle := fun _ _ => ⟨5, []⟩

/-- The free stack of the tests, `[4096, 12288)`. -/
def free (a : Nat) : Bool := 4096 ≤ a && a < 12288

/-- A memory of zeros with one writable region `[12288, 20480)` above the free stack. -/
def mem0 : Memory := { bytes := fun _ => 0, regions := [⟨12288, 8192, true⟩] }

/-- `bump (p : &mut UInt64) : Unit`, which adds one through its reference. -/
def bump : Fn where
  name := "bump"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- `twice (x : UInt64) : UInt64`, which calls `bump` twice on a local copy of `x`. -/
def twice : Fn where
  name := "twice"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .ret (.var 1)

/-- `kindOf` of the language document. -/
def kindOf : Fn where
  name := "kindOf"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u64 3) (.mk (.arr .u64 3) [.lit .u64 40, .lit .u64 91, .lit .u64 123]) <|
    .seq
      (.loop .u64 (.lit .u64 0) (.lit .u64 3) 3 <|
        .letIn .usize (.un .toUsize .u64 (.var 0)) <|
        .letIn .u64 (.read (.index (.var 2) (.var 0))) <|
        .letIn .bool (.bin .eq .u64 (.var 0) (.var 4)) <|
        .ite (.var 0) (.ret (.var 3)) (.atom .unit))
      (.ret (.lit .u64 3))

/-- The Core context in which `bump` means its body. -/
def coreCtx : Core.Ctx where
  width := .w64
  env := fun sym => if sym = "bump" then bump.meaning
    { width := .w64, env := fun _ _ _ => none, oracle } else fun _ _ => none
  oracle := oracle

/-- The Flat context in which `bump` means its lowered code, with its data block at 4096. -/
def flatCtx : Flat.Ctx 64 where
  env := fun sym world args mem =>
    if sym = "bump" then
      match lowerFn .w64 bump with
      | .ok f =>
        match f.run { env := fun _ _ _ _ => none, oracle, syscalls := .linux } 1000 4096 world
            args mem with
        | .returned r => some r.outcome
        | _ => none
      | .error _ => none
    else none
  oracle := oracle
  syscalls := .linux

/-- A memory that holds the word 41 at 16384, above the free stack. -/
def memRef : Memory := mem0.writeNat 16384 8 41

/-- A call of one of the tests' functions with its data block at 8192. -/
def callOf (f : Fn) (vals : List Val) (words : List Nat) (mem : Memory) : Option Call :=
  setup ⟨coreCtx, flatCtx, free, f, 8192, vals, words, mem⟩

/-- `same8 (x : UInt8) : UInt8`, which returns its narrow argument from a slot. -/
def same8 : Fn where
  name := "same8"
  sig := ⟨[.u8], .u8⟩
  body := .ret (.var 0)

/-- A structure of a word and a byte, which returns in two words. -/
def wordByte : Ty := .struct (TyList.ofList [.u64, .u8]) false

/-- `pair (x : UInt64) : wordByte`, which returns `(x, 7)` from the data block. -/
def pair : Fn where
  name := "pair"
  sig := ⟨[.u64], wordByte⟩
  body := .letIn wordByte (.mk wordByte [.var 0, .lit .u8 7]) (.ret (.var 0))

/-- A structure of three words, which returns through the hidden pointer. -/
def triple : Ty := .struct (TyList.ofList [.u64, .u64, .u64]) false

/-- `wide (x : UInt64) : triple`, which returns `(x, x, 9)` through the hidden pointer. -/
def wide : Fn where
  name := "wide"
  sig := ⟨[.u64], triple⟩
  body := .letIn triple (.mk triple [.var 0, .var 0, .lit .u64 9]) (.ret (.var 0))

/-- The calls of the tests. -/
def calls : List (Option Call) :=
  [40, 91, 123, 7].map (fun c => callOf kindOf [.u64 c] [c] mem0) ++
    [callOf bump [.u64 41] [16384] memRef, callOf twice [.u64 40] [40] mem0,
      callOf same8 [.u8 255] [0x1ff] mem0, callOf pair [.u64 41] [41] mem0,
      callOf wide [.u64 41] [16384, 41] mem0]

-- every call is set up and passes every check at every point
#guard calls.all fun call => match call with
  | some call => checkCall call
  | none => false

-- the checks cover these constructs
#guard (calls.filterMap id |>.flatMap kinds).eraseDups.length == 13

end Millipede.Tests.LowerSimCheck
