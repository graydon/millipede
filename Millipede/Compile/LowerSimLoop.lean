module

public import Millipede.Compile.LowerSimControlProofs
public import Millipede.Compile.LowerSimPath
public import Millipede.Compile.LowerSimLoopCheck
public import Millipede.Compile.LowerSimStore

/-!
# The simulation of a loop

`loop_sim` proves that a loop simulates when its body does. `lower` turns a loop into code that
computes the bounds into the slots `counter` and `bound`, followed by a Flat
`block` around a `loop`, whose body tests the counter against the bound, leaves by `br 1` when
it is not below, stores the counter into the data block when the body borrows it, runs the
body's code inside a second `block` and increments the counter. Core runs the loop by
`Exp.iterate`, one iteration per counter value from the lower bound below the upper.

The proof follows both runs together, one iteration at a time. At the head of each iteration
`LoopRun.Head` holds: `Inv` relates the states, the counter's slot holds the Core counter, the
bound's slot holds the upper bound, and the code so far kept what every term keeps. From a head,
`Inv.push` binds the counter, the body's simulation runs the body, and `Inv.pop` drops the
counter again, so either the next head holds or the loop ends as Core's does. The counter is not
writable, so `Keeps` keeps its slot across the body.

`LoopRun.Head.exit` ends the loop when the counter has reached the bound, `LoopRun.Head.enter`
binds the counter, `LoopRun.Entered.leave` drops it after the body, `LoopRun.Head.next` runs one
whole iteration from those, and `LoopRun.Head.loop` runs the Flat `loop` by `Ends.loop`. The file
also holds what the proof needs of the lowering and the checks: `lowered_loop` takes the
lowering apart, and `typed_loop` and `borrowed_loop` give the body's checks, for which
`Compile/LowerSimLoopCheck.lean` shows that the borrow checker does not read whether a term is
inside a loop. `finish_unit` finishes a term whose value is `()` at any destination.
-/

@[expose] public section

namespace Millipede.Lower

/-- `withinScope` runs a step and gives back the data-block bytes it allocated. -/
theorem withinScope_ok {α : Type} {m : M α} {a a' : Alloc} {r : α}
    (h : withinScope m a = .ok (r, a')) :
    ∃ a₁, m a = .ok (r, a₁) ∧ a' = { a₁ with dataTop := a.dataTop } := by
  unfold withinScope at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet] at h
  split at h
  · cases h
  · next x mid heq =>
    obtain ⟨r', a₁⟩ := mid
    cases h
    exact ⟨a₁, heq, rfl⟩

/-- `allocData` gives an offset at or above the data-block top, and moves the top past the
type's bytes from there, leaving the slots alone. -/
theorem allocData_ok {width : Core.Width} {ty : Core.Ty} {a a' : Alloc} {off : Nat}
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
structure LoopCode where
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
abbrev LoopCode.counter (c : LoopCode) : Nat := c.afterHi.nextSlot

/-- The slot of the loop's upper bound. -/
abbrev LoopCode.bound (c : LoopCode) : Nat := c.afterHi.nextSlot + 1

/-- The slot of the loop's test. -/
abbrev LoopCode.test (c : LoopCode) : Nat := c.afterHi.nextSlot + 2

/-- The allocation state after the three slots of the counter, the bound and the test. -/
def LoopCode.afterSlots (c : LoopCode) : Alloc := { c.afterHi with nextSlot := c.afterHi.nextSlot + 3 }

/-- The body of the Flat `loop` of a lowered loop. -/
def LoopCode.iteration (c : LoopCode) : Flat.Stmt :=
  seqs [.bin c.test .ult (.slot c.counter) (.slot c.bound), .ite (.slot c.test) .skip (.br 1),
    c.store, .block c.inner, .bin c.counter .add (.slot c.counter) (.imm 1), .br 0]

/-- The counter variable of the body's scope. -/
def LoopCode.counterVar (c : LoopCode) (ty : Scalar) : Var := ⟨.scalar ty, c.home, false⟩

/-- The scope the body is lowered in. -/
def LoopCode.bodyScope (c : LoopCode) (scope : Scope) (ty : Scalar) : Scope :=
  { scope.push (c.counterVar ty) with inLoop := true }

/-- Where the counter lives and how it gets there: in its slot, or, when the body borrows it, in
the data block from the top after the bounds, where `store` writes it through a fresh slot. This
is proof-only evidence. -/
def CounterHome (width : Width) (ty : Scalar) (borrowed : Bool) (c : LoopCode) : Prop :=
  if borrowed then
    ∃ off a t w, allocData width (.scalar ty) c.afterSlots = .ok (off, a) ∧ t = a.nextSlot ∧
      c.inBody = { a with nextSlot := t + 1 } ∧ w.bytes = ty.bytes width ∧ c.home = .frame off ∧
      c.store = seqs [.frameAddr t off, .store w (.slot t) 0 (.slot c.counter)]
  else c.home = .slot c.counter ∧ c.store = .skip ∧ c.inBody = c.afterSlots

/-- What `lower` did with a loop: the pieces of its code, each lowered from the allocation state
the one before left. This is proof-only evidence. -/
structure LoopCode.Ok (scope : Scope) (ty : Scalar) (lo hi : Atom) (body : Exp) (low : Lowered)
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
  code : low.code = seqs [.tick 1, c.loCode, c.hiCode, .mov c.bound c.hiOp, .mov c.counter c.loOp,
    .block (.loop c.iteration)]

/-- How `lower` lowers a loop. -/
theorem lowered_loop {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {low : Lowered}
    (h : lowerExp low.scope (.loop ty lo hi limit body) low.dest low.before =
      .ok (low.code, low.after)) :
    ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
  simp only [lowerExp, M.bind_ok] at h
  obtain ⟨⟨loCode, loOp⟩, afterLo, loOk, ⟨hiCode, hiOp⟩, afterHi, hiOk, counter, a₃, cOk, bound,
    a₄, bOk, test, a₅, tOk, rest⟩ := h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 cOk
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 bOk
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 tOk
  cases hb : borrowsAt 0 body
  · -- the counter lives in its slot
    simp only [hb, Bool.false_eq_true, ite_false] at rest
    obtain ⟨a₆, inner, after⟩ := withinScope_ok rest
    simp only [M.bind_ok] at inner
    obtain ⟨⟨home, store⟩, a₇, homeOk, innerCode, a₈, innerOk, pureOk⟩ := inner
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
    obtain ⟨homeEq, rfl⟩ := M.pure_ok.1 homeOk
    simp only [Prod.mk.injEq] at homeEq
    obtain ⟨rfl, rfl⟩ := homeEq
    exact ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩,
      { lo := loOk, hi := hiOk, home := by simp [CounterHome, LoopCode.afterSlots, hb]
        body := innerOk, after := after, code := codeEq.symm }⟩
  · -- the counter lives in the data block
    simp only [hb, ite_true] at rest
    obtain ⟨a₆, inner, after⟩ := withinScope_ok rest
    simp only [M.bind_ok] at inner
    obtain ⟨off, a₇, offOk, t, a₈, tOk, w, a₉, wOk, ⟨home, store⟩, a₁₀, homeOk, innerCode, a₁₁,
      innerOk, pureOk⟩ := inner
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 tOk
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk
    obtain ⟨homeEq, rfl⟩ := M.pure_ok.1 homeOk
    simp only [Prod.mk.injEq] at homeEq
    obtain ⟨rfl, rfl⟩ := homeEq
    exact ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩,
      { lo := loOk, hi := hiOk
        home := by
          simp only [CounterHome, hb, ite_true]
          exact ⟨off, a₇, _, w, offOk, rfl, rfl, wBytes, rfl, rfl⟩
        body := innerOk, after := after, code := codeEq.symm }⟩

/-! ## The loop's checks -/

/-- How the type checker sees a loop: its type is `Unit`, its counter is a `usize` or a word, and
its body has a type in the context with the counter bound and `inLoop` set. -/
theorem typed_loop {ctx : Check.Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    {t : Option Ty} (h : Check.typeOf ctx (.loop ty lo hi limit body) = .ok t) :
    t = some .unit ∧ (ty = .usize ∨ ty = .u64) ∧ ∃ tyBody,
      Check.typeOf ((ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨-, -, -, -, rest⟩ := h
  split at rest
  · next counter =>
    simp only [except_bind_ok] at rest
    obtain ⟨tyBody, typed, rest⟩ := rest
    refine ⟨?_, by cases ty <;> simp_all, tyBody, typed⟩
    cases tyBody with
    | none => simp_all [pure, Except.pure]
    | some tb =>
      simp only at rest
      split at rest <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-- How the borrow checker sees a loop: its body in the context with the counter bound, with the
levels the loop uses live after it. -/
theorem borrowed_loop {chk : Checked} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (h : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter (.loop ty lo hi limit body) =
      .ok result) :
    ∃ result, Borrow.borrowExp ((chk.ctx.push (.scalar ty) .counter).withLoop true) chk.loans
      (chk.liveAfter ++ Borrow.usedLevels chk.ctx (.loop ty lo hi limit body)) body = .ok result := by
  obtain ⟨result, h⟩ := h
  simp only [Borrow.borrowExp, except_bind_ok] at h
  obtain ⟨-, -, -, -, r, body, -⟩ := h
  exact ⟨r, by rw [Borrow.borrowExp_inLoop]; exact body⟩

/-- A scalar that a cell holds is below `2 ^ 64` on a 64-bit target. -/
theorem Holds.scalar_lt {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {cell : Cell} {s : Scalar} {n : Nat} (bits : width.bits = 64)
    (h : Holds width homeOf fst cell (.scalar s n)) : n < 2 ^ 64 := by
  have small : ∀ t : Scalar, t.size width ≤ 2 ^ 64 := fun t => by
    cases t <;> simp [Scalar.size, bits]
  unfold Holds at h
  split at h
  · simp at h
  · obtain ⟨admits, -⟩ := h
    cases hty : cell.ty <;> simp [hty, Ty.admits] at admits
    exact Nat.lt_of_lt_of_le admits.2 (small _)
  · split at h <;> simp_all
  · obtain ⟨bytes, enc, -⟩ := h
    cases hty : cell.ty <;> simp [hty, Ty.encodeIn, Ty.encode] at enc
    exact Nat.lt_of_lt_of_le enc.1.2 (small _)

/-- The value of a scalar atom is below `2 ^ 64` on a 64-bit target. -/
theorem atom_scalar_lt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {a : Atom}
    {s : Scalar} {n : Nat} (h : a.eval width st.cells = some (.scalar s n)) : n < 2 ^ 64 := by
  have bits := inv.runOk.bits
  cases a with
  | unit => simp [Atom.eval] at h
  | lit t v =>
    simp only [Atom.eval] at h
    split at h
    · simp only [Option.some.injEq, Val.scalar.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : t.size width ≤ 2 ^ 64 := by cases t <;> simp [Scalar.size, bits]
      omega
    · simp at h
  | var idx =>
    simp only [Atom.eval] at h
    have lt := (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨cell, hc⟩ : ∃ cell, (cellsOf run scope)[idx]? = some cell :=
      ⟨_, List.getElem?_eq_getElem (by rw [← inv.cells.1]; exact lt)⟩
    exact (inv.cells.2 idx cell _ hc h).scalar_lt bits

/-! ## The body's scope -/

/-- `Inv` does not read whether the code is inside a loop. -/
theorem Inv.withLoop {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) (b : Bool) :
    Inv run { scope with inLoop := b } alloc st fst :=
  { inv with
    allocated := ⟨inv.allocated.slots, inv.allocated.hidden, inv.allocated.data,
      inv.allocated.top⟩ }

/-- `Keeps` does not read whether the code is inside a loop. -/
theorem Keeps.withLoop {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {fst₀ fst : Flat.State width.bits}
    (h : Keeps run scope alloc ty dest fst₀ fst) (b : Bool) :
    Keeps run { scope with inLoop := b } alloc ty dest fst₀ fst :=
  ⟨h.slots, h.bytes⟩

/-- What a term in the scope of one more variable leaves alone it leaves alone in the outer scope,
from an earlier allocation state below the variable's storage. -/
theorem Keeps.pop {width : Width} {run : Run width} {scope : Scope} {a b : Alloc} {nv : Var}
    {ty : Option Ty} {dest : Dest} {fst₀ fst : Flat.State width.bits}
    (h : Keeps run (scope.push nv) b ty dest fst₀ fst) (grows : Alloc.Grows a b)
    (slots : ∀ n ∈ (varCell run.dataAddr nv).slots, a.nextSlot ≤ n)
    (bytes : ∀ off, nv.home = .frame off → a.dataTop ≤ off) :
    Keeps run scope a ty dest fst₀ fst where
  slots n below cells notDest := h.slots n (Nat.lt_of_lt_of_le below grows.slots) (fun c hc hn => by
      rw [cellsOf_push] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · have := slots n hn; omega
      · exact cells c hc hn) notDest
  bytes addr lo hi cells _ := h.bytes addr lo (Nat.lt_of_lt_of_le hi
      (Nat.add_le_add_left grows.top _)) (fun c hc t ht => by
      rw [cellsOf_push] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · -- the variable's bytes lie above the outer top
        cases hh : nv.home with
        | none => simp [varCell, Cell.span, hh] at ht
        | slot n => cases hty : nv.ty <;> simp [varCell, Cell.span, hh, hty] at ht
        | frame off =>
          simp only [varCell, Cell.span, hh, Option.some.injEq] at ht
          subst ht
          have := bytes off hh
          simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
            Nat.not_lt]
          omega
      · exact cells c hc t ht) ‹_›

/-- What two pieces of code that write no destination leave alone, one after the other, both
leave alone. -/
theorem Keeps.then {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst₀ fst₁ fst₂ : Flat.State width.bits} (first : Keeps run scope alloc none .none fst₀ fst₁)
    (second : Keeps run scope alloc none .none fst₁ fst₂) :
    Keeps run scope alloc none .none fst₀ fst₂ :=
  first.trans second (Alloc.Grows.refl _) (by simp [destReads])

/-- Writing a slot from the first free slot on keeps what every term keeps. -/
theorem Keeps.setFresh {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {n : Nat} (above : alloc.nextSlot ≤ n) (value : Word width.bits) :
    Keeps run scope alloc none .none fst { fst with frame := fst.frame.set n value } :=
  (OnlyFresh.set above value).keeps

/-! ## A loop's value -/

/-- Setting an element of a list to what it already holds gives the list back. -/
theorem list_set_self {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    l.set i a = l := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self lt

/-- Setting a part of a value to what it already holds gives the value back. -/
theorem Val.set_get_self : (sel : List Nat) → (v w : Val) → v.get sel = some w → v.set sel w = some v
  | [], v, w, h => by simp only [Val.get, Option.some.injEq] at h; subst h; rfl
  | k :: rest, v, w, h => by
    cases v with
    | agg elems =>
      simp only [Val.get] at h
      split at h
      · next elem helem =>
        simp only [Val.set, helem, Val.set_get_self rest elem w h, Option.some.injEq]
        rw [list_set_self helem]
      · simp at h
    | _ => simp [Val.get] at h

/-- Setting the place at a path to what it already holds gives the state back. -/
theorem State.set_get_self {st : Core.State} {path : Path} {v : Val} (h : st.get path = some v) :
    st.set path v = some st := by
  simp only [State.get] at h
  split at h
  · next cell hcell =>
    simp only [State.set, hcell, Val.set_get_self path.sel cell v h, Option.some.injEq]
    simp only [State.cellAt] at hcell
    split at hcell
    · rw [list_set_self hcell]
    · simp at hcell
  · simp at h

/-- A destination of type `Unit` finishes with `()` once the code before has kept what every term
keeps: nothing is written, a destination in memory holds the no bytes of `()`, and a place of
type `Unit` already holds `()`. -/
theorem finish_unit {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst fst' : Flat.State width.bits} {dest : Dest} {target : Target}
    (inv : Inv run scope alloc st fst') (keeps : Keeps run scope alloc none .none fst fst')
    (destOk : DestOk run scope alloc fst .unit dest target) :
    Finish run scope alloc (some .unit) dest target fst ⟨.normal .unit, st⟩ (.normal fst') := by
  refine ⟨keeps.weaken, ⟨.unit, rfl, fun _ => rfl⟩, ?_⟩
  have fits := destOk.fits
  cases target with
  | fresh =>
    refine ⟨inv, fun t cell ht hc => ?_⟩
    simp only [Option.some.injEq] at ht
    subst ht
    cases dest with
    | none => simp [destCell] at hc
    | slot n => simp [destFits, Ty.isWord] at fits
    | pair n => simp [destFits] at fits
    | mem a o =>
      simp only [destCell, Option.some.injEq] at hc
      subst hc
      exact ⟨[], rfl, rfl⟩
  | place path =>
    -- the place has type `Unit`, so it already holds `()`
    have unit : st.get path = some .unit := by
      have place := destOk.place path rfl
      cases dest with
      | slot n => simp [destFits, Ty.isWord] at fits
      | pair n => simp [destFits] at fits
      | mem a o =>
        obtain ⟨-, v, get, bytes, enc, -⟩ := inv.pathValue place.1
        cases v <;> simp [Ty.encodeIn] at enc
        exact get
      | none =>
        obtain ⟨sel, c, hc, cplace, cty⟩ := place
        obtain ⟨lt, hidx⟩ := cellAt_index hc
        have len := inv.cells.1
        obtain ⟨v, hv⟩ : ∃ v, st.cells[st.cells.length - 1 - path.root]? = some v :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have holds := inv.cells.2 _ c v (by rw [len]; exact hidx) hv
        simp only [Holds, cplace] at holds
        simp only [State.get, State.cellAt_index (show path.root < st.cells.length by omega), hv,
          sel, Val.get, holds.2]
    exact ⟨st, State.set_get_self unit, inv⟩

/-! ## One run of a loop -/

/-- What is fixed while one loop runs: the run, how the loop was lowered and checked, the pieces of
its code, the loop's parts, its destination, the Flat state before its code, the Core outcome
and the upper bound's value. This is data. -/
structure LoopRun (width : Width) where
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
  /-- what the loop's destination stands for -/
  target : Target
  /-- the Flat state before the loop's code -/
  fst : Flat.State width.bits
  /-- how Core finishes the loop -/
  out : Core.Outcome
  /-- the upper bound's value -/
  upper : Nat

/-- The loop term. -/
abbrev LoopRun.exp {width : Width} (r : LoopRun width) : Exp := .loop r.ty r.lo r.hi r.limit r.body

/-- One iteration of the loop in Core, as `Exp.eval` gives it to `Exp.iterate`. -/
def LoopRun.step {width : Width} (r : LoopRun width) (i : Nat) (s : Core.State) :
    Option Core.Outcome :=
  (r.body.eval r.run.core (s.push (.scalar r.ty i))).map Outcome.pop

/-- The visits of one iteration of the loop, as `Borrow.NoAlias.visits` gives them. -/
def LoopRun.visitStep {width : Width} (r : LoopRun width) (i : Nat) (s : Core.State) :
    List Borrow.NoAlias.Visit :=
  Borrow.NoAlias.visits r.run.core r.body (s.push (.scalar r.ty i))

/-- The checker's context of the body. -/
def LoopRun.bodyCtx {width : Width} (r : LoopRun width) : Check.Ctx :=
  (r.chk.ctx.push (.scalar r.ty) .counter).withLoop true

/-- How the body was checked. -/
def LoopRun.bodyChk {width : Width} (r : LoopRun width) (tyBody : Option Ty) : Checked :=
  ⟨r.bodyCtx, tyBody, r.chk.loans, r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx r.exp⟩

/-- The scope of the body. -/
abbrev LoopRun.bodyScope {width : Width} (r : LoopRun width) : Scope :=
  r.code.bodyScope r.low.scope r.ty

/-- How the body was lowered. -/
def LoopRun.bodyLow {width : Width} (r : LoopRun width) : Lowered :=
  ⟨r.bodyScope, .none, r.code.inBody, r.code.afterBody, r.code.inner⟩

/-- What a run of a loop assumes besides the states at an iteration's head: the loop's code is
what `lower` made, its body simulates, has been checked and makes only the loop's calls, the
destination may receive `()`, and the target's words are 64 bits wide, which holds the upper
bound and every counter. This is proof-only evidence. -/
structure LoopRun.Ok {width : Width} (r : LoopRun width) : Prop where
  /-- the loop's code -/
  code : r.code.Ok r.low.scope r.ty r.lo r.hi r.body r.low
  /-- the body simulates -/
  sim : ExpSim width r.body
  /-- the data block holds everything the loop allocates -/
  fits : r.low.after.dataMax ≤ r.run.dataBytes
  /-- the body's type -/
  typed : ∃ tyBody, Check.typeOf r.bodyCtx r.body = .ok tyBody
  /-- the body passed the borrow checker -/
  borrowed : ∃ result, Borrow.borrowExp r.bodyCtx r.chk.loans
    (r.chk.liveAfter ++ Borrow.usedLevels r.chk.ctx r.exp) r.body = .ok result
  /-- the checker's context describes the loop's scope -/
  agrees : Agrees r.low.scope r.chk.ctx
  /-- the body's callees realise their meanings -/
  callees : Callees r.run r.body
  /-- the destination may receive `()` -/
  dest : DestOk r.run r.low.scope r.low.before r.fst .unit r.low.dest r.target
  /-- the scope has the target's width -/
  scopeWidth : r.low.scope.width = width
  /-- words are 64 bits wide -/
  bits : width.bits = 64
  /-- the counter is a `usize` or a word, whose numbers are those below `2 ^ 64` -/
  counterSize : r.ty.size width = 2 ^ 64
  /-- the upper bound is below `2 ^ 64` -/
  upper : r.upper < 2 ^ 64

/-- The states at the head of an iteration whose counter is `i`: `Inv` relates them, the counter's
and the bound's slots hold their numbers, Core's iterations from here give the loop's outcome
with every visit sound, and the code so far kept what every term keeps. This is proof-only
evidence. -/
structure LoopRun.Head {width : Width} (r : LoopRun width) (i : Nat) (st : Core.State)
    (fst : Flat.State width.bits) : Prop where
  /-- the states are related -/
  inv : Inv r.run r.low.scope r.low.before st fst
  /-- the counter's slot holds the counter -/
  counter : fst.frame.slots r.code.counter = BitVec.ofNat width.bits i
  /-- the bound's slot holds the upper bound -/
  bound : fst.frame.slots r.code.bound = BitVec.ofNat width.bits r.upper
  /-- the counter is below `2 ^ 64` -/
  small : i < 2 ^ 64
  /-- the iterations from here give the loop's outcome -/
  iterate : Exp.iterate r.step (r.upper - i) i st = some r.out
  /-- every visit of them is sound -/
  sound : ∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep r.step (r.upper - i) i st,
    visit.sound width
  /-- the code so far kept what every term keeps -/
  keeps : Keeps r.run r.low.scope r.low.before none .none r.fst fst

/-- How the whole loop finishes when the Flat `loop`'s body ends with `o`. -/
def LoopRun.done {width : Width} (r : LoopRun width) (o : Flat.Outcome width.bits) : Prop :=
  Finish r.run r.low.scope r.low.before (some .unit) r.low.dest r.target r.fst r.out
    (blockExit (loopExit o))

/-- The slots of the loop's bounds, counter and test are above the cells' slots. -/
theorem LoopRun.Ok.slotsAbove {width : Width} {r : LoopRun width} (ok : r.Ok) :
    r.low.before.nextSlot ≤ r.code.afterHi.nextSlot :=
  ((grows_atomOperand _ _ _ _ _ ok.code.lo).trans (grows_atomOperand _ _ _ _ _ ok.code.hi)).slots

/-- The test of an iteration's head puts whether the counter is below the bound in the test's
slot, changing only that fresh slot. -/
theorem LoopRun.Head.test {width : Width} {r : LoopRun width} {i : Nat} {st : Core.State}
    {fst : Flat.State width.bits} (ok : r.Ok) (head : r.Head i st fst) :
    Reaches r.run.flat (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)) fst
      { fst with frame := (fst.frame.set r.code.test (if i < r.upper then 1 else 0)) } := by
  have reach := Reaches.bin (ctx := r.run.flat) fst r.code.test .ult (.slot r.code.counter)
    (.slot r.code.bound)
  simp only [Flat.BinOp.eval, Flat.Operand.eval, head.counter, head.bound, BitVec.toNat_ofNat,
    ok.bits, Nat.mod_eq_of_lt head.small, Nat.mod_eq_of_lt ok.upper] at reach
  exact reach

/-- An iteration whose counter has reached the bound leaves the loop by `br 1`, and the loop
finishes with `()` as Core's does. -/
theorem LoopRun.Head.exit {width : Width} {r : LoopRun width} {i : Nat} {st : Core.State}
    {fst : Flat.State width.bits} (ok : r.Ok) (head : r.Head i st fst) (reached : r.upper ≤ i) :
    ∃ o, Ends r.run.flat r.code.iteration fst o ∧ (∀ s, o ≠ .branch 0 s) ∧ r.done o := by
  have zero : r.upper - i = 0 := by omega
  have out := head.iterate
  rw [zero] at out
  simp only [Exp.iterate, Option.some.injEq] at out
  have test := head.test ok
  simp only [show ¬ i < r.upper by omega, ite_false] at test
  have fresh : r.low.before.nextSlot ≤ r.code.test :=
    show _ ≤ r.code.afterHi.nextSlot + 2 by have := ok.slotsAbove; omega
  refine ⟨.branch 1 _, Ends.seqs_cons test (Ends.seqs_stop (Ends.ite_false (by
    simp [Flat.Operand.eval]) (Ends.br _ 1)) (by simp)), by simp, ?_⟩
  simp only [LoopRun.done, blockExit, loopExit, ← out]
  exact finish_unit ((OnlyFresh.set fresh _).inv head.inv)
    (head.keeps.then (Keeps.setFresh fresh _)) ok.dest

/-! ## Entering an iteration -/

/-- A run's first visit is the term's own. -/
theorem visits_self (ctx : Core.Ctx) (e : Exp) (st : Core.State) :
    (⟨e, st⟩ : Borrow.NoAlias.Visit) ∈ Borrow.NoAlias.visits ctx e st := by
  cases e <;> simp [Borrow.NoAlias.visits]

/-- What holds once an iteration has bound its counter, from the head `fst` to the state `fstS`
before the body's code: `Inv` holds of the body's scope with the counter's cell, the code kept
what every term keeps, and the counter's and the bound's slots still hold their numbers. This is
proof-only evidence. -/
structure LoopRun.Entered {width : Width} (r : LoopRun width) (i : Nat) (st : Core.State)
    (fst fstS : Flat.State width.bits) : Prop where
  /-- the body's scope, with the counter bound to `i` -/
  inv : Inv r.run r.bodyScope r.code.inBody (st.push (.scalar r.ty i)) fstS
  /-- the loop's code so far kept what every term keeps -/
  keeps : Keeps r.run r.low.scope r.low.before none .none r.fst fstS
  /-- the counter's slot holds the counter -/
  counter : fstS.frame.slots r.code.counter = BitVec.ofNat width.bits i
  /-- the bound's slot holds the upper bound -/
  bound : fstS.frame.slots r.code.bound = BitVec.ofNat width.bits r.upper

/-- The three slots after the bounds' code are new, and the counter's home is allocated after
them. -/
theorem LoopRun.Ok.grows {width : Width} {r : LoopRun width} (ok : r.Ok) :
    Alloc.Grows r.low.before r.code.afterHi ∧ Alloc.Grows r.code.afterHi r.code.inBody ∧
      Alloc.Grows r.code.inBody r.code.afterBody := by
  have afterLo := grows_atomOperand _ _ _ _ _ ok.code.lo
  have afterHi := grows_atomOperand _ _ _ _ _ ok.code.hi
  have slots : Alloc.Grows r.code.afterHi r.code.afterSlots :=
    ⟨by simp [LoopCode.afterSlots], Nat.le_refl _, Nat.le_refl _, id⟩
  refine ⟨afterLo.trans afterHi, ?_, lowerExp_grows _ _ _ _ _ _ ok.code.body⟩
  have home := ok.code.home
  unfold CounterHome at home
  split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -⟩ := home
    rw [inBody]
    exact slots.trans ((grows_allocData _ _ _ _ _ alloc).trans
      ⟨by simp, Nat.le_refl _, Nat.le_refl _, id⟩)
  · rw [home.2.2]; exact slots

/-- The counter's home is a `FreshHome` between the allocation state after the bounds and the
one the body is lowered from. -/
theorem LoopRun.Ok.freshHome {width : Width} {r : LoopRun width} (ok : r.Ok) :
    FreshHome r.run r.code.afterHi r.code.inBody (r.code.counterVar r.ty) := by
  obtain ⟨-, grows, body⟩ := ok.grows
  have fits : r.code.inBody.dataMax ≤ r.run.dataBytes := by
    have := ok.fits; rw [ok.code.after] at this; exact Nat.le_trans body.size this
  have home := ok.code.home
  unfold CounterHome at home
  split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -, homeEq, -⟩ := home
    obtain ⟨le, top, -⟩ := allocData_ok alloc
    refine ⟨grows, fits, fun n hn => ?_, fun off' h => ?_⟩
    · simp [varCell, LoopCode.counterVar, homeEq, Cell.slots] at hn
    · simp only [LoopCode.counterVar, homeEq, Home.frame.injEq] at h
      subst h
      rw [inBody]
      simp only [LoopCode.afterSlots] at le top
      exact ⟨le, by rw [top, ok.scopeWidth]; exact Nat.le_refl _⟩
  · obtain ⟨homeEq, -, inBody⟩ := home
    refine ⟨grows, fits, fun n hn => ?_, fun off' h => ?_⟩
    · simp only [varCell, LoopCode.counterVar, homeEq, Cell.slots, List.mem_singleton] at hn
      subst hn
      rw [inBody]
      simp [LoopCode.afterSlots]
    · simp [LoopCode.counterVar, homeEq] at h

/-- Writing bytes from the top of the data block on keeps what every term keeps. -/
theorem Keeps.writeAbove {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {addr : Nat} {data : List UInt8}
    (above : run.dataAddr + alloc.dataTop ≤ addr) :
    Keeps run scope alloc none .none fst { fst with mem := fst.mem.writeBytes addr data } where
  slots _ _ _ _ := rfl
  bytes a _ hi _ _ := by
    simp only [Memory.writeBytes]
    split
    · omega
    · rfl

/-- From the head of an iteration whose counter is below the bound and after its test, the code
that stores the counter binds the counter's cell, which holds `i` in its slot or, when the body
borrows it, in the data block. -/
theorem LoopRun.Head.enter {width : Width} {r : LoopRun width} {i : Nat} {st : Core.State}
    {fst : Flat.State width.bits} (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    ∃ fstS, Reaches r.run.flat r.code.store
      { fst with frame := fst.frame.set r.code.test 1 } fstS ∧ r.Entered i st fst fstS := by
  obtain ⟨growsHi, -, -⟩ := ok.grows
  have above := ok.slotsAbove
  have bits := ok.bits
  have fresh : r.low.before.nextSlot ≤ r.code.test :=
    show _ ≤ r.code.afterHi.nextSlot + 2 by omega
  -- the test changes only its fresh slot
  have invT := ((OnlyFresh.set fresh (1 : Word width.bits)).inv head.inv).realloc
    (head.inv.allocated.grow growsHi)
  have keepsT := head.keeps.then (Keeps.setFresh fresh (1 : Word width.bits))
  -- the counter's cell points nowhere, and the references below it still point down
  have down : Borrow.NoAlias.pointsDown (st.push (.scalar r.ty i)) = true := by
    have sound := head.sound ⟨r.body, st.push (.scalar r.ty i)⟩ (by
      obtain ⟨n, hn⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
      rw [hn]
      simp only [Borrow.NoAlias.visitIterate, List.mem_append]
      exact .inl (visits_self _ _ _))
    simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true] at sound
    exact sound.1
  have admits : (Ty.scalar r.ty).admits width (.scalar r.ty i) = true := by
    simp [Ty.admits, ok.counterSize, head.small]
  have home := ok.code.home
  unfold CounterHome at home
  split at home
  · -- the body borrows the counter, so `store` writes it into the data block
    obtain ⟨off, a, t, w, alloc, rfl, inBody, wBytes, homeEq, storeEq⟩ := home
    obtain ⟨offLe, -, tSlot⟩ := allocData_ok alloc
    have tFresh : r.low.before.nextSlot ≤ a.nextSlot := by
      rw [tSlot]; simp only [LoopCode.afterSlots]; omega
    have vc : varCell r.run.dataAddr (r.code.counterVar r.ty) =
        ⟨.scalar r.ty, .mem (r.run.dataAddr + off), false⟩ := by
      simp [varCell, LoopCode.counterVar, homeEq]
    obtain ⟨apart, -, ends, -, writable, free⟩ := ok.freshHome.span invT
      (s := ⟨r.run.dataAddr + off, (Ty.scalar r.ty).size width, false⟩) (by rw [vc]; rfl)
    have size : (Ty.scalar r.ty).size width = r.ty.bytes width := rfl
    have endsLt : r.run.dataAddr + off + r.ty.bytes width ≤ 2 ^ width.bits := ends
    have writableAt : fst.mem.writable (r.run.dataAddr + off) (r.ty.bytes width) = true := writable
    have pos : 0 < r.ty.bytes width := by
      cases h : r.ty <;> simp [Scalar.bytes, Width.bytes, bits]
    rw [ok.scopeWidth] at wBytes
    have tEq : a.nextSlot = r.code.afterHi.nextSlot + 3 := by rw [tSlot]; rfl
    -- the address the store writes is the counter's cell's
    have dataAddr : fst.frame.dataAddr = r.run.dataAddr := head.inv.dataAddr
    let fstF : Flat.State width.bits := { fst with frame := ((fst.frame.set r.code.test 1).set
      a.nextSlot (BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + off))) }
    have at_ : effectiveAddr ((Flat.Operand.slot a.nextSlot).eval fstF.frame) 0 =
        r.run.dataAddr + off := by
      refine effectiveAddr_ofNat (show r.run.dataAddr + off + 0 < 2 ^ width.bits by omega) ?_
      simp [fstF, Flat.Operand.eval, dataAddr, Nat.mod_eq_of_lt
        (show r.run.dataAddr + off < 2 ^ width.bits by omega)]
    have counterF : fstF.frame.slots r.code.counter = BitVec.ofNat width.bits i := by
      simp [fstF, tEq, head.counter]
    have boundF : fstF.frame.slots r.code.bound = BitVec.ofNat width.bits r.upper := by
      simp [fstF, tEq, head.bound]
    have reachStore := Reaches.store (ctx := r.run.flat) (st := fstF) (width := w)
      (src := .slot r.code.counter) at_ (by rw [wBytes]; exact writableAt)
    have memEq : fstF.mem.writeNat (r.run.dataAddr + off) w.bytes
        ((Flat.Operand.slot r.code.counter).eval fstF.frame).toNat =
        fst.mem.writeBytes (r.run.dataAddr + off) (Memory.natBytes i (r.ty.bytes width)) := by
      simp only [Memory.writeNat, Flat.Operand.eval, counterF, BitVec.toNat_ofNat, wBytes]
      rw [Nat.mod_eq_of_lt (show i < 2 ^ width.bits by rw [bits]; exact head.small)]
    rw [memEq] at reachStore
    refine ⟨_, by
      rw [storeEq]
      exact (Reaches.frameAddr _ a.nextSlot off).seqs_cons
        (Reaches.seqs_cons reachStore (Reaches.skip _)), ?_⟩
    -- the store writes no cell's bytes and only bytes of the data block
    have invS := ((OnlyFresh.set (fst := { fst with frame := fst.frame.set r.code.test 1 })
      (alloc := r.code.afterHi) (show r.code.afterHi.nextSlot ≤ a.nextSlot by omega)
      (BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + off))).inv invT).writeApart
      (data := Memory.natBytes i (r.ty.bytes width)) (addr := r.run.dataAddr + off)
      (fun c hc s hs => by
        rw [Span.disjoint_comm]
        have := apart c hc s hs
        simp only [Memory.natBytes_length]
        exact this)
      (fun x lo hi => .inl (free x (by
        simp only [Memory.natBytes_length] at hi
        simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨lo, hi⟩)))
    have holds : Holds width (homeIn r.run r.low.scope)
        { fstF with mem := (fst.mem.writeBytes (r.run.dataAddr + off)
          (Memory.natBytes i (r.ty.bytes width))) }
        (varCell r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      rw [vc]
      refine ⟨Memory.natBytes i (r.ty.bytes width), ?_, ?_⟩
      · simp [Ty.encodeIn, Ty.encode, ok.counterSize, head.small]
      · have := readBytes_writeBytes_self fst.mem (r.run.dataAddr + off)
          (Memory.natBytes i (r.ty.bytes width))
        exact this
    have offAbove : r.run.dataAddr + r.low.before.dataTop ≤ r.run.dataAddr + off := by
      have := growsHi.top
      simp only [LoopCode.afterSlots] at offLe
      omega
    have keepsF := keepsT.then (Keeps.setFresh (show r.low.before.nextSlot ≤ a.nextSlot by omega)
      (BitVec.ofNat width.bits ((fst.frame.set r.code.test 1).dataAddr + off)))
    exact ⟨(invS.push ok.freshHome holds down).withLoop true, keepsF.then (Keeps.writeAbove (data := Memory.natBytes i (r.ty.bytes width)) offAbove),
      counterF, boundF⟩
  · -- the counter stays in its slot
    obtain ⟨homeEq, storeEq, -⟩ := home
    have counterT : ({ fst with frame := fst.frame.set r.code.test 1 } : Flat.State width.bits).frame.slots
        r.code.counter = BitVec.ofNat width.bits i := by simp [head.counter]
    have holds : Holds width (homeIn r.run r.low.scope) { fst with frame := fst.frame.set r.code.test 1 }
        (varCell r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      simp only [varCell, LoopCode.counterVar, homeEq]
      exact ⟨admits, i, rfl, counterT⟩
    refine ⟨_, by rw [storeEq]; exact Reaches.skip _, ?_⟩
    exact ⟨(invT.push ok.freshHome holds down).withLoop true, keepsT, counterT,
      by simp [head.bound]⟩

/-! ## Leaving an iteration -/

/-- What holds once the body has run from the state `fstS` that `Entered` describes to `fstB` and
left the Core state `st`, whose innermost cell is the counter's: `Inv` holds of the loop's scope
without the counter, the loop's code so far kept what every term keeps, and the counter's and
the bound's slots still hold their numbers. This is proof-only evidence. -/
structure LoopRun.Left {width : Width} (r : LoopRun width) (i : Nat) (st : Core.State)
    (fstB : Flat.State width.bits) : Prop where
  /-- the loop's scope, without the counter -/
  inv : Inv r.run r.low.scope r.low.before st.pop fstB
  /-- the loop's code so far kept what every term keeps -/
  keeps : Keeps r.run r.low.scope r.low.before none .none r.fst fstB
  /-- the counter's slot holds the counter -/
  counter : fstB.frame.slots r.code.counter = BitVec.ofNat width.bits i
  /-- the bound's slot holds the upper bound -/
  bound : fstB.frame.slots r.code.bound = BitVec.ofNat width.bits r.upper

/-- The body keeps the counter's slot, which is not writable, and the bound's, which no cell
occupies, and dropping the counter's cell after it gives `Inv` of the loop's scope. -/
theorem LoopRun.Entered.leave {width : Width} {r : LoopRun width} {i : Nat} {st st' : Core.State}
    {fst fstS fstB : Flat.State width.bits} {tyBody : Option Ty} (ok : r.Ok)
    (head : r.Head i st fst) (ent : r.Entered i st fst fstS)
    (body : Keeps r.run r.bodyScope r.code.inBody tyBody .none fstS fstB ∧
      Inv r.run r.bodyScope r.code.inBody st' fstB) : r.Left i st' fstB := by
  obtain ⟨growsHi, growsBody, -⟩ := ok.grows
  have above := ok.slotsAbove
  have home := ok.freshHome
  have keeps : Keeps r.run (r.low.scope.push (r.code.counterVar r.ty)) r.code.inBody tyBody .none
      fstS fstB := ⟨body.1.slots, body.1.bytes⟩
  have inv : Inv r.run (r.low.scope.push (r.code.counterVar r.ty)) r.code.inBody st' fstB :=
    body.2.withLoop (r.low.scope.push (r.code.counterVar r.ty)).inLoop
  -- the body keeps a slot from the counter's on below its first free slot that is the counter's
  -- or no cell's
  have kept : ∀ n, r.code.afterHi.nextSlot ≤ n → n < r.code.inBody.nextSlot →
      fstB.frame.slots n = fstS.frame.slots n := fun n le lt =>
    keeps.slots n lt (fun c hc hn => by
      rw [cellsOf_push] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inr (by simp [varCell, LoopCode.counterVar]; split <;> rfl)
      · have := (head.inv.allocated.slots n (List.mem_flatMap.2 ⟨c, hc, hn⟩)).1
        omega) (by simp [destWrites])
  have slotsHi : r.code.afterHi.nextSlot + 3 ≤ r.code.inBody.nextSlot := by
    have := ok.code.home
    unfold CounterHome at this
    split at this
    · obtain ⟨off, a, t, w, alloc, rfl, inBody, -⟩ := this
      rw [inBody, (allocData_ok alloc).2.2]; simp [LoopCode.afterSlots]
    · rw [this.2.2]; simp [LoopCode.afterSlots]
  refine ⟨inv.pop.realloc head.inv.allocated, ?_, ?_, ?_⟩
  · -- the counter's storage lies above what the loop's scope keeps
    refine ent.keeps.then (Keeps.weaken (keeps.pop (growsHi.trans growsBody) (fun n hn => ?_)
      (fun off h => ?_)))
    · have := (home.slots n hn).1; omega
    · have := (home.bytes off h).1; have := growsHi.top; omega
  · rw [kept _ (Nat.le_refl _) (by omega)]; exact ent.counter
  · rw [kept _ (Nat.le_succ _) (show r.code.afterHi.nextSlot + 1 < _ by omega)]; exact ent.bound

/-! ## One iteration -/

/-- The checker's context of the body describes the body's scope. -/
theorem LoopRun.Ok.bodyAgrees {width : Width} {r : LoopRun width} (ok : r.Ok) :
    Agrees r.bodyScope r.bodyCtx where
  width := ok.agrees.width
  vars := by
    simp [LoopRun.bodyCtx, LoopCode.bodyScope, LoopCode.counterVar, Check.Ctx.withLoop,
      Check.Ctx.push, Scope.push, ok.agrees.vars]
  inLoop := rfl
  result := ok.agrees.result
  resultClass := ok.agrees.resultClass

/-- An iteration's prefix, from its head to the body's code: the test, the branch that does not
leave, and the store of the counter. -/
theorem LoopRun.Head.prefix {width : Width} {r : LoopRun width} {i : Nat} {st : Core.State}
    {fst fstS : Flat.State width.bits} (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper)
    (store : Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS)
    {rest : List Flat.Stmt} {out : Flat.Outcome width.bits}
    (ends : Ends r.run.flat (seqs (.block r.code.inner :: rest)) fstS out) :
    Ends r.run.flat (seqs (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound) ::
      .ite (.slot r.code.test) .skip (.br 1) :: r.code.store :: .block r.code.inner :: rest))
      fst out := by
  have test := head.test ok
  simp only [below, ite_true] at test
  have one : (Flat.Operand.slot r.code.test).eval (fst.frame.set r.code.test 1) ≠ 0 := by
    simp only [Flat.Operand.eval, Frame.set_slots, ite_true]
    intro h
    have := congrArg BitVec.toNat h
    simp [ok.bits] at this
  exact Ends.seqs_cons test (Ends.seqs_cons (Reaches.ite_true one (Reaches.skip _))
    (Ends.seqs_cons store ends))

/-- An iteration from a head whose counter is below the bound runs the body once: when the body
finishes normally or by `continue`, the loop's code increments the counter and goes on to the
next head, and when it finishes by `break` or `return`, the loop ends as Core's does. -/
theorem LoopRun.Head.next {width : Width} {r : LoopRun width} {i : Nat} {st : Core.State}
    {fst : Flat.State width.bits} (ok : r.Ok) (head : r.Head i st fst) (below : i < r.upper) :
    (∃ st' fst', Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧ r.Head (i + 1) st' fst') ∨
      ∃ o, Ends r.run.flat r.code.iteration fst o ∧ (∀ s, o ≠ .branch 0 s) ∧ r.done o := by
  obtain ⟨fstS, store, ent⟩ := head.enter ok below
  obtain ⟨n, count⟩ : ∃ n, r.upper - i = n + 1 := ⟨r.upper - i - 1, by omega⟩
  have iterate := head.iterate
  have sound := head.sound
  rw [count] at iterate sound
  simp only [Exp.iterate, LoopRun.step] at iterate
  simp only [Borrow.NoAlias.visitIterate, List.mem_append] at sound
  cases evalBody : r.body.eval r.run.core (st.push (.scalar r.ty i)) with
  | none => simp [evalBody] at iterate
  | some outB =>
  obtain ⟨tyBody, typed⟩ := ok.typed
  obtain ⟨growsHi, growsBody, -⟩ := ok.grows
  -- the body simulates from the state after the store
  obtain ⟨fuel, finish⟩ := ok.sim r.run r.bodyLow (r.bodyChk tyBody) .fresh _ fstS outB
    { lowered := ok.code.body
      fits := by have := ok.fits; rw [ok.code.after] at this; exact this
      typed := typed
      borrowed := ok.borrowed
      agrees := ok.bodyAgrees
      callees := ok.callees
      inv := ent.inv
      sound := fun visit mem => sound visit (.inl mem)
      dest := fun _ _ => DestOk.none } evalBody
  simp only [evalBody, Option.map_some, Outcome.pop] at iterate
  simp only [LoopRun.step, evalBody, Option.map_some, Outcome.pop] at sound
  replace finish : Finish r.run r.bodyScope r.code.inBody tyBody .none .fresh fstS outB
      (Flat.exec r.run.flat fuel r.code.inner fstS) := finish
  generalize exec : Flat.exec r.run.flat fuel r.code.inner fstS = flatOut at finish
  obtain ⟨signal, stB⟩ := outB
  -- the body's code ends inside the `block` around it
  have block : ∀ o, o ≠ .outOfFuel → Flat.exec r.run.flat fuel r.code.inner fstS = o →
      Ends r.run.flat (.block r.code.inner) fstS (blockExit o) :=
    fun o fueled e => Ends.block ⟨fueled, fuel, e⟩
  -- the iteration goes on to the next head from a state where the body fell through
  have goOn : ∀ fstB, Ends r.run.flat (.block r.code.inner) fstS (.normal fstB) →
      r.Left i stB fstB →
      Exp.iterate r.step n (i + 1) stB.pop = some r.out →
      (∀ visit ∈ Borrow.NoAlias.visitIterate r.visitStep r.step n (i + 1) stB.pop,
        visit.sound width) →
      ∃ st' fst', Ends r.run.flat r.code.iteration fst (.branch 0 fst') ∧
        r.Head (i + 1) st' fst' := by
    intro fstB ends left iterate' sound'
    have fresh : r.low.before.nextSlot ≤ r.code.counter := ok.slotsAbove
    let next : Word width.bits := fstB.frame.slots r.code.counter + BitVec.ofNat width.bits 1
    refine ⟨stB.pop, { fstB with frame := fstB.frame.set r.code.counter next }, ?_, ?_⟩
    · exact head.prefix ok below store (Ends.seq_normal ends.2 (Ends.seqs_cons
        (Reaches.bin fstB r.code.counter .add (.slot r.code.counter) (.imm 1))
        (Ends.br _ 0)))
    · refine
        { inv := (OnlyFresh.set fresh next).inv left.inv
          counter := by simp [next, left.counter, BitVec.ofNat_add_ofNat]
          bound := by simp [left.bound]
          small := by have := ok.upper; omega
          iterate := by rw [show r.upper - (i + 1) = n by omega]; exact iterate'
          sound := by rw [show r.upper - (i + 1) = n by omega]; exact sound'
          keeps := left.keeps.then (Keeps.setFresh fresh next) }
  have iteration : r.code.iteration = seqs [.bin r.code.test .ult (.slot r.code.counter)
      (.slot r.code.bound), .ite (.slot r.code.test) .skip (.br 1), r.code.store,
      .block r.code.inner, .bin r.code.counter .add (.slot r.code.counter) (.imm 1), .br 0] := rfl
  -- the body's `Inv` without the counter's cell
  have popInv : ∀ fstB, Inv r.run r.bodyScope r.code.inBody stB fstB →
      Inv r.run r.low.scope r.low.before stB.pop fstB := fun fstB inv =>
    (Inv.pop (nv := r.code.counterVar r.ty)
      (inv.withLoop (r.low.scope.push (r.code.counterVar r.ty)).inLoop)).realloc
      head.inv.allocated
  cases flatOut with
  | normal fstB =>
    obtain ⟨keeps, rest⟩ := finish
    cases signal with
    | normal v =>
      obtain ⟨-, inv, -⟩ := rest
      exact .inl (goOn fstB (block _ (by simp) exec) (ent.leave ok head ⟨keeps, inv⟩) iterate
        fun visit mem => sound visit (.inr mem))
    | _ => exact rest.elim
  | branch depth fstB =>
    obtain ⟨keeps, signalEq, inv⟩ := finish
    rcases signalEq with ⟨brk, rfl⟩ | ⟨cont, rfl⟩
    · -- `break` leaves the loop with `()`
      simp only at brk
      subst brk
      simp only [Option.some.injEq] at iterate
      have left := ent.leave ok head ⟨keeps, inv⟩
      refine .inr ⟨.branch 1 fstB, ?_, by simp, ?_⟩
      · rw [iteration]
        exact head.prefix ok below store (Ends.seqs_stop (block _ (by simp) exec) (by simp))
      · simp only [LoopRun.done, blockExit, loopExit, ← iterate]
        exact finish_unit left.inv left.keeps ok.dest
    · -- `continue` goes on to the next iteration
      simp only at cont
      subst cont
      exact .inl (goOn fstB (block _ (by simp) exec) (ent.leave ok head ⟨keeps, inv⟩) iterate
        fun visit mem => sound visit (.inr mem))
  | ret vals fstB =>
    -- `return` leaves the loop and the function
    obtain ⟨v, signalEq, returns, inv⟩ := finish
    simp only at signalEq
    subst signalEq
    simp only [Option.some.injEq] at iterate
    refine .inr ⟨.ret vals fstB, ?_, by simp, ?_⟩
    · rw [iteration]
      exact head.prefix ok below store (Ends.seqs_stop (block _ (by simp) exec) (by simp))
    · simp only [LoopRun.done, blockExit, loopExit, ← iterate]
      exact ⟨v, rfl, returns, popInv fstB inv⟩
  | stuck | outOfFuel => exact finish.elim

/-! ## The loop -/

/-- The operand `atomOperand` gives reads a slot below the first free slot after it, when the
variables' slots are below the first free slot before it. -/
theorem atomOperand_below {scope : Scope} {a : Atom} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Flat.Operand} (lowered : atomOperand scope a alloc = .ok ((code, op), after))
    (vars : ∀ v ∈ scope.vars, ∀ m, v.home = .slot m → m < alloc.nextSlot) :
    ∀ n, op = .slot n → n < after.nextSlot := by
  intro n hop
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨⟨code₀, src, ty⟩, mid, srcOk, rest⟩ := lowered
  cases src with
  | word op' =>
    obtain ⟨eq, rfl⟩ := M.pure_ok.1 rest
    simp only [Prod.mk.injEq] at eq
    obtain ⟨-, rfl⟩ := eq
    subst hop
    cases a with
    | lit t v => simp [atomSrc, M.pure_ok] at srcOk
    | unit => simp [atomSrc, M.pure_ok] at srcOk
    | var idx =>
      cases hv : scope.vars[idx]? with
      | none =>
        simp [atomSrc, varSrc, hv, refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift,
          Functor.map, Except.map] at srcOk
      | some v =>
        simp only [atomSrc, varSrc, hv] at srcOk
        cases hh : v.home with
        | none => simp [hh, M.pure_ok] at srcOk
        | frame off =>
          simp only [hh, M.bind_ok] at srcOk
          obtain ⟨t, a₁, -, eq⟩ := srcOk
          simp [M.pure_ok] at eq
        | slot m =>
          cases hty : v.ty <;> simp only [hh, hty, M.pure_ok, Prod.mk.injEq, Src.word.injEq,
            reduceCtorEq, false_and, and_false] at srcOk
          all_goals
            obtain ⟨⟨-, same, -⟩, rfl⟩ := srcOk
            simp only [Flat.Operand.slot.injEq] at same
            subst same
            exact vars v (List.mem_of_getElem? hv) _ hh
  | mem addr off =>
    simp only [M.bind_ok] at rest
    obtain ⟨t, a₁, tOk, load, a₂, loadOk, pureOk⟩ := rest
    obtain ⟨eq, rfl⟩ := M.pure_ok.1 pureOk
    simp only [Prod.mk.injEq] at eq
    obtain ⟨-, rfl⟩ := eq
    simp only [Flat.Operand.slot.injEq] at hop
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 tOk
    have := (grows_copy _ _ _ _ _ _ _ loadOk).slots
    simp only at this
    omega
  | none | pair _ =>
    simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
      Except.map] at rest

/-- An operand reads the same in two frames that agree on the slot it reads. -/
theorem Operand.eval_congr {w : Nat} {op : Flat.Operand} {frame frame' : Flat.Frame w}
    (same : ∀ n, op = .slot n → frame'.slots n = frame.slots n) : op.eval frame' = op.eval frame := by
  cases op with
  | slot n => exact same n rfl
  | imm _ => rfl

/-- From the head of an iteration, the Flat `loop` ends as the whole loop finishes. The proof is
`Ends.loop` over the iterations left, each run by `Head.next` or `Head.exit`. -/
theorem LoopRun.Head.loop {width : Width} {r : LoopRun width} {l : Nat} {st : Core.State}
    {fst : Flat.State width.bits} (ok : r.Ok) (head : r.Head l st fst) :
    ∃ o, Ends r.run.flat (.loop r.code.iteration) fst (loopExit o) ∧ r.done o :=
  Ends.loop (fun k f => ∃ s, r.Head (l + k) s f) r.done (r.upper - l)
    (fun k f _ ⟨s, head⟩ => by
      by_cases below : l + k < r.upper
      · rcases head.next ok below with ⟨s', f', ends, head'⟩ | stop
        · exact .inl ⟨by omega, f', ends, s', by rw [← Nat.add_assoc]; exact head'⟩
        · exact .inr stop
      · exact .inr (head.exit ok (by omega)))
    0 fst (Nat.zero_le _) ⟨st, head⟩

/-- A loop simulates when its body does. The bounds' code leaves the bounds' numbers in their
operands, the loop's code moves them into the counter's and the bound's slots, and from there
`LoopRun.Head.loop` runs the Flat `loop` against `Exp.iterate`. -/
theorem loop_sim (width : Width) {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (sim : ExpSim width body) : ExpSim width (.loop ty lo hi limit body) := by
  intro run low chk target st fst out before eval
  obtain ⟨c, codeOk⟩ := lowered_loop before.lowered
  obtain ⟨tyUnit, counterTy, tyBody, typed⟩ := typed_loop before.typed
  have borrowed := borrowed_loop before.borrowed
  have coreWidth := before.inv.runOk.coreWidth
  have bits := before.inv.runOk.bits
  -- Core evaluates both bounds and iterates from the lower one
  simp only [Exp.eval, coreWidth] at eval
  cases loEval : lo.evalScalar width st.cells ty with
  | none => simp [loEval] at eval
  | some l =>
  cases hiEval : hi.evalScalar width st.cells ty with
  | none => simp [loEval, hiEval] at eval
  | some h =>
  simp only [loEval, hiEval] at eval
  split at eval
  · next within =>
    have loVal : lo.eval width st.cells = some (.scalar ty l) := by
      unfold Atom.evalScalar at loEval; split at loEval <;> simp_all
    have hiVal : hi.eval width st.cells = some (.scalar ty h) := by
      unfold Atom.evalScalar at hiEval; split at hiEval <;> simp_all
    -- the bounds' code leaves their numbers in their operands
    have invT := before.inv.tick 1
    obtain ⟨fuelLo, fst₁, execLo, freshLo, loWord⟩ := atomOperand_word invT codeOk.lo loVal
    have invLo := (freshLo.inv invT).realloc
      (before.inv.allocated.grow (grows_atomOperand _ _ _ _ _ codeOk.lo))
    obtain ⟨fuelHi, fst₂, execHi, freshHi, hiWord⟩ := atomOperand_word invLo codeOk.hi hiVal
    have growsLo := grows_atomOperand _ _ _ _ _ codeOk.lo
    have growsHi := grows_atomOperand _ _ _ _ _ codeOk.hi
    have varsBelow : ∀ v ∈ low.scope.vars, ∀ m, v.home = .slot m → m < low.before.nextSlot :=
      fun v hv m hm => (before.inv.allocated.slots m (by
        refine List.mem_flatMap.2 ⟨varCell run.dataAddr v, ?_, ?_⟩
        · simp only [cellsOf, List.mem_append, List.mem_map]; exact .inl ⟨v, hv, rfl⟩
        · simp only [varCell, hm]; split <;> simp [Cell.slots])).1
    have loBelow := atomOperand_below codeOk.lo varsBelow
    -- the bound's and the counter's slots get the bounds' numbers
    let fst₃ : Flat.State width.bits :=
      { fst₂ with frame := fst₂.frame.set c.bound (c.hiOp.eval fst₂.frame) }
    let fst₄ : Flat.State width.bits :=
      { fst₃ with frame := fst₃.frame.set c.counter (c.loOp.eval fst₃.frame) }
    have loKept : c.loOp.eval fst₃.frame = BitVec.ofNat width.bits l := by
      rw [← loWord]
      refine Operand.eval_congr fun n hn => ?_
      have := loBelow n hn
      have := growsHi.slots
      simp only [fst₃, Frame.set_slots, LoopCode.bound, show n ≠ c.afterHi.nextSlot + 1 by omega,
        ite_false]
      exact freshHi.slots n (by omega)
    have lSmall := atom_scalar_lt before.inv loVal
    have hSmall := atom_scalar_lt before.inv hiVal
    let r : LoopRun width := ⟨run, low, chk, c, ty, lo, hi, limit, body, target, fst, out, h⟩
    have fresh : low.before.nextSlot ≤ c.afterHi.nextSlot := (growsLo.trans growsHi).slots
    have ok : r.Ok :=
      { code := codeOk
        sim
        fits := before.fits
        typed := ⟨tyBody, typed⟩
        borrowed
        agrees := before.agrees
        callees := before.callees.mono ⟨fun x h => by simpa [callSites] using h,
          fun x h => by simpa [externSites] using h, fun x h => by simpa [syscallSites] using h⟩
        dest := before.dest .unit tyUnit
        scopeWidth := before.inv.scopeWidth
        bits
        counterSize := show ty.size width = 2 ^ 64 by
          rcases counterTy with rfl | rfl <;> simp [Scalar.size, bits]
        upper := hSmall }
    have head : r.Head l st.tick fst₄ :=
      { inv := (((freshLo.trans (freshHi.mono growsLo.slots)).trans
          ((OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
            (OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot by omega) _))).inv invT)
        counter := show fst₄.frame.slots c.counter = _ by simp [fst₄, loKept]
        bound := show fst₄.frame.slots c.bound = BitVec.ofNat width.bits h by
          simp [fst₄, fst₃, hiWord]
        small := lSmall
        iterate := eval
        sound := fun visit mem => before.sound visit (by
          rw [Borrow.NoAlias.visits.eq_def]
          simp only [coreWidth, loEval, hiEval, within, ite_true]
          exact List.mem_cons_of_mem _ mem)
        keeps := ((⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ :
            Keeps run low.scope low.before none .none fst { fst with cost := fst.cost + 1 }).then
          ((freshLo.trans (freshHi.mono growsLo.slots)).keeps)).then
          (((OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
            (OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot by omega) _)).keeps) }
    obtain ⟨o, ends, done⟩ := head.loop ok
    have all : Ends run.flat (seqs [.tick 1, c.loCode, c.hiCode, .mov c.bound c.hiOp,
        .mov c.counter c.loOp, .block (.loop c.iteration)]) fst (blockExit (loopExit o)) :=
      Ends.seqs_cons (Reaches.tick fst 1) (Ends.seqs_cons ⟨fuelLo, execLo⟩
        (Ends.seqs_cons ⟨fuelHi, execHi⟩ (Ends.seqs_cons (Reaches.mov fst₂ c.bound c.hiOp)
          (Ends.seqs_cons (ys := []) (Reaches.mov fst₃ c.counter c.loOp) (Ends.block ends)))))
    obtain ⟨fueled, fuel, exec⟩ := all
    refine ⟨fuel, ?_⟩
    rw [codeOk.code, exec, tyUnit]
    exact done
  · simp at eval

end Millipede.Lower.Sim
