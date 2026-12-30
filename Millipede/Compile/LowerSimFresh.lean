module

public import Millipede.Compile.LowerSimInv
public import Millipede.Compile.LowerSimAlloc
public import Millipede.Compile.LowerScalar

/-!
# Shared lemmas of the simulation of lower

The simulation of a compound term runs its parts one after another, each lowered from a later
allocation state, and this file holds what every such proof uses: taking a lowering step apart,
running a Flat sequence, moving `Inv`, `Keeps` and `Finish` across a part that writes no
destination, and `OnlyFresh`, code that changes only temporaries.

Flat's semantics never reads the cost, so a run from a state with `d` more cost is the same run
with `d` more cost in its outcome, `exec_addCost`. A node's code charges its tick and then the
iterations of its own word loops, at most `run.work` more, which `charge_le` fits into the
`run.work + 1` units `Inv.cost` allows for the node's step; `Inv.withCost` and `Finish.charge`
move `Inv` and `Finish` to the state with that cost, and `Finish.uncharge` back to a state with
less, as when a part runs from a state charged ahead with the cost of code after it.
-/

namespace Millipede.Lower

/-- A lowering step that is a `bind` succeeds exactly when its first step does and the rest
does from the state after it. -/
public theorem M.bind_ok {α β : Type} {m : M α} {f : α → M β} {a a' : Alloc} {r : β} :
    (m >>= f) a = .ok (r, a') ↔ ∃ x a₁, m a = .ok (x, a₁) ∧ f x a₁ = .ok (r, a') := by
  constructor
  · intro hm
    cases h : m a with
    | error e => simp only [bind, StateT.bind, Except.bind, h, reduceCtorEq] at hm
    | ok p => exact ⟨p.1, p.2, rfl, by simpa only [bind, StateT.bind, Except.bind, h] using hm⟩
  · rintro ⟨x, a₁, hx, hf⟩
    simp only [bind, StateT.bind, Except.bind, hx, hf]

/-- A lowering step that is `pure` gives its value and keeps the allocation state. -/
public theorem M.pure_ok {α : Type} {x r : α} {a a' : Alloc} :
    (pure x : M α) a = .ok (r, a') ↔ x = r ∧ a = a' := by simp [pure, StateT.pure, Except.pure]

/-- A refusal never succeeds. -/
@[simp]
public theorem M.refuse_ok {α : Type} {msg : String} {a a' : Alloc} {r : α} :
    (refuse msg : M α) a = .ok (r, a') ↔ False := by
  simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map]

/-- A fresh slot is the first free slot, and the next one becomes the first free. -/
public theorem freshSlot_ok {a a' : Alloc} {n : Nat} :
    freshSlot a = .ok (n, a') ↔ n = a.nextSlot ∧ a' = { a with nextSlot := a.nextSlot + 1 } := by
  simp [freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, eq_comm]

/-- A memory access of a number of bytes has that many bytes, and allocates nothing. -/
public theorem accessOf_ok {a a' : Alloc} {count : Nat} {w : Flat.Width}
    (h : accessOf count a = .ok (w, a')) : w.bytes = count ∧ a' = a := by
  unfold accessOf at h
  split at h <;>
    first
    | ( obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h
        exact ⟨rfl, rfl⟩)
    | simp at h

end Millipede.Lower

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {run : Run width} {scope : Scope} {alloc a b : Alloc} {st : Core.State}
  {fst fst' fst₀ fst₀' fst₁ fst₂ : Flat.State width.bits} {ty ty' : Option Ty} {dest : Dest}
  {out : Core.Outcome} {o : Flat.Outcome width.bits}

/-- A checking step that is a `bind` succeeds exactly when both of its steps do. -/
public theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} :
    (x >>= f) = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by cases x <;> simp [bind, Except.bind]

/-- Value and intermediate allocator produced by the first step of a monadic bind. This is data. -/
public structure BindRes (α : Type) where
  /-- value produced by the first monadic step -/
  val : α
  /-- allocator state after the first monadic step -/
  mid : Alloc

/-- Evidence that a monadic bind succeeded via `res`. This is proof-only evidence. -/
public structure BindStep {α β : Type} (m : M α) (f : α → M β) (alloc after : Alloc) (out : β)
    (res : BindRes α) : Prop where
  /-- first step produced `res.val` and `res.mid` -/
  first : m alloc = .ok (res.val, res.mid)
  /-- continuation produced `out` and `after` from `res` -/
  next : f res.val res.mid = .ok (out, after)

/-- Unpacks a successful monadic bind into `BindRes` and `BindStep`. -/
public theorem BindStep.of_bind {α β : Type} {m : M α} {f : α → M β} {alloc after : Alloc} {out : β}
    (h : (m >>= f) alloc = .ok (out, after)) :
    ∃ res : BindRes α, BindStep m f alloc after out res := by
  obtain ⟨v, hVal⟩ := M.bind_ok.1 h
  obtain ⟨a₁, hStep⟩ := hVal
  exact ⟨⟨v, a₁⟩, hStep.1, hStep.2⟩

/-- Unpacks a `freshSlot >>= f` step directly into the continuation from the bumped allocator. -/
public theorem freshSlot_bind_ok {β : Type} {f : Nat → M β} {alloc after : Alloc} {out : β}
    (h : (freshSlot >>= f) alloc = .ok (out, after)) :
    f alloc.nextSlot { alloc with nextSlot := alloc.nextSlot + 1 } = .ok (out, after) := by
  obtain ⟨res, step⟩ := BindStep.of_bind h
  obtain ⟨hVal, hMid⟩ := freshSlot_ok.1 step.first
  rw [← hMid, ← hVal]
  exact step.next

/-- Unpacks an `accessOf count >>= f` step into a matching width `w` with `w.bytes = count`. -/
public theorem accessOf_bind_ok {β : Type} {count : Nat} {f : Flat.Width → M β}
    {alloc after : Alloc} {out : β} (h : (accessOf count >>= f) alloc = .ok (out, after)) :
    ∃ w : Flat.Width, w.bytes = count ∧ f w alloc = .ok (out, after) := by
  obtain ⟨res, step⟩ := BindStep.of_bind h
  obtain ⟨hBytes, hMid⟩ := accessOf_ok step.first
  have hNext := step.next
  rw [hMid] at hNext
  exact ⟨res.val, hBytes, hNext⟩

/-- Unpacks an `addWork n >>= f` step directly into the continuation with updated work count. -/
public theorem addWork_bind_ok {β : Type} {n : Nat} {f : Unit → M β} {alloc after : Alloc} {out : β}
    (h : (addWork n >>= f) alloc = .ok (out, after)) :
    f () { alloc with work := alloc.work + n } = .ok (out, after) := by
  obtain ⟨res, step⟩ := BindStep.of_bind h
  have hMid := addWork_ok.1 step.first
  have hNext := step.next
  cases res.val
  rw [← hMid]
  exact hNext

/-- Unpacks a `withinScope m >>= f` step into `m`'s result and `f` with restored `dataTop`. -/
public theorem withinScope_bind_ok {α β : Type} {m : M α} {f : α → M β} {alloc after : Alloc}
    {out : β} (h : (withinScope m >>= f) alloc = .ok (out, after)) :
    ∃ x a₁,
      m alloc = .ok (x, a₁) ∧ f x { a₁ with dataTop := alloc.dataTop } = .ok (out, after) := by
  obtain ⟨res, step⟩ := BindStep.of_bind h
  obtain ⟨a₁, hM, hMid⟩ := withinScope_ok step.first
  have hNext := step.next
  rw [hMid] at hNext
  exact ⟨res.val, a₁, hM, hNext⟩

/-- Unpacks a bind whose continuation is `pure`. -/
public theorem M.bind_pure_ok {α β : Type} {m : M α} {g : α → β} {a a' : Alloc} {r : β} :
    (m >>= fun x => pure (g x)) a = .ok (r, a') ↔ ∃ x, m a = .ok (x, a') ∧ g x = r := by
  constructor
  · intro h
    obtain ⟨res, step⟩ := BindStep.of_bind h
    obtain ⟨hG, hA⟩ := M.pure_ok.1 step.next
    have hFirst := step.first
    rw [hA] at hFirst
    exact ⟨res.val, hFirst, hG⟩
  · rintro ⟨x, hM, rfl⟩
    exact M.bind_ok.2 ⟨x, a', hM, M.pure_ok.2 ⟨rfl, rfl⟩⟩

/-! ## Running Flat sequences -/

/-- The context, statement, and starting state of one Flat execution. This is data. -/
public structure ExecInput (width : Nat) where
  /-- the Flat context -/
  ctx : Flat.Ctx width
  /-- the statement to execute -/
  code : Flat.Stmt
  /-- the starting state -/
  state : Flat.State width

/-- A run that ends does so with any more fuel. -/
public theorem exec_more {width fuel more : Nat} {input : ExecInput width}
    {out : Flat.Outcome width} (h : Flat.exec input.ctx fuel input.code input.state = out)
    (fueled : out ≠ .outOfFuel) (le : fuel ≤ more) :
    Flat.exec input.ctx more input.code input.state = out := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have hMono :=
    Flat.exec_fuel_mono fuel k
      (by
        rw [h]
        exact fueled)
  rw [hMono, h]

/-- Execution parameters for sequencing a normal-ending statement with a second statement. This
is data. -/
public structure SeqNormal (width : Nat) where
  /-- execution input for the first statement -/
  input : ExecInput width
  /-- second statement in the sequence -/
  second : Flat.Stmt
  /-- fuel used by the first statement -/
  fuel₁ : Nat
  /-- fuel used by the second statement -/
  fuel₂ : Nat
  /-- state reached after the first statement -/
  mid : Flat.State width
  /-- outcome produced by the second statement -/
  out : Flat.Outcome width

/-- A sequence whose first statement falls through runs its second from the state after it. -/
public theorem exec_seq_normal {width : Nat} (seq : SeqNormal width)
    (h₁ : Flat.exec seq.input.ctx seq.fuel₁ seq.input.code seq.input.state = .normal seq.mid)
    (h₂ : Flat.exec seq.input.ctx seq.fuel₂ seq.second seq.mid = seq.out)
    (fueled : seq.out ≠ .outOfFuel) :
    Flat.exec seq.input.ctx (max seq.fuel₁ seq.fuel₂ + 1) (.seq seq.input.code seq.second)
        seq.input.state =
      seq.out := by
  have hFirst := exec_more (input := seq.input) h₁ (by simp) (Nat.le_max_left seq.fuel₁ seq.fuel₂)
  have hSecond :=
    exec_more (input := ⟨seq.input.ctx, seq.second, seq.mid⟩) h₂ fueled
      (Nat.le_max_right seq.fuel₁ seq.fuel₂)
  simp only [Flat.exec, hFirst, hSecond]

/-- Execution parameters for sequencing a non-normal statement with a skipped second statement.
This is data. -/
public structure SeqStop (width : Nat) where
  /-- execution input for the first statement -/
  input : ExecInput width
  /-- second statement in the sequence -/
  second : Flat.Stmt
  /-- fuel used by the first statement -/
  fuel : Nat
  /-- non-normal outcome of the first statement -/
  out : Flat.Outcome width

/-- A sequence whose first statement does not fall through ends as it does. -/
public theorem exec_seq_stop {width : Nat} (seq : SeqStop width)
    (h : Flat.exec seq.input.ctx seq.fuel seq.input.code seq.input.state = seq.out)
    (stops : ∀ mid, seq.out ≠ .normal mid) :
    Flat.exec seq.input.ctx (seq.fuel + 1) (.seq seq.input.code seq.second) seq.input.state =
      seq.out := by
  cases ho : seq.out <;> rw [ho] at h stops
  · exact absurd rfl (stops _)
  all_goals simp only [Flat.exec, h]

/-- A sequence that starts with `tick n` runs the rest from the state with `n` more cost. -/
public theorem exec_tick {width : Nat} {ctx : Flat.Ctx width} {fuel n : Nat} {rest : Flat.Stmt}
    {st : Flat.State width} :
    Flat.exec ctx (fuel + 2) (.seq (.tick n) rest) st =
      Flat.exec ctx (fuel + 1) rest { st with cost := st.cost + n } := by
  simp only [Flat.exec, Flat.execSimple]

/-- An outcome with `d` more cost charged in its state. -/
@[expose]
public def _root_.Millipede.Flat.Outcome.addCost {width : Nat} (d : Nat) :
    Flat.Outcome width → Flat.Outcome width
  | .normal st => .normal { st with cost := st.cost + d }
  | .branch depth st => .branch depth { st with cost := st.cost + d }
  | .ret vals st => .ret vals { st with cost := st.cost + d }
  | o => o

/-- A run from a state with `d` more cost produces the same run with `d` more cost in its outcome,
because Flat semantics never reads the cost field. The proof follows `Flat.exec`, statement by
statement. -/
public theorem exec_addCost {width : Nat} (ctx : Flat.Ctx width) (d : Nat) :
    ∀ (fuel : Nat) (code : Flat.Stmt) (st : Flat.State width),
      Flat.exec ctx fuel code { st with cost := st.cost + d } =
        (Flat.exec ctx fuel code st).addCost d
  | 0, _, _ => rfl
  | fuel + 1, code, st => by
    have ih := exec_addCost ctx d fuel
    cases code
    case seq first second =>
      simp only [Flat.exec, ih first st]
      cases Flat.exec ctx fuel first st <;> simp [Flat.Outcome.addCost, ih]
    case ite cond a b =>
      simp only [Flat.exec, ih]
      split <;> rfl
    case block body | loop body =>
      simp only [Flat.exec, ih body st]
      rcases Flat.exec ctx fuel body st with _ | ⟨_ | _, _⟩ <;> simp [Flat.Outcome.addCost, ih]
    case call | syscall =>
      simp only [Flat.exec, Flat.execSimple, Flat.finishCall]
      split <;> (try split) <;> rfl
    case load | store =>
      simp only [Flat.exec, Flat.execSimple]
      split <;> rfl
    case tick n => simp only [Flat.exec, Flat.execSimple, Flat.Outcome.addCost, Nat.add_right_comm]
    all_goals rfl

/-! ## Moving `Inv` -/

/-- `Allocated` holds of every later allocation state whose data-block top is within its size. -/
public theorem Allocated.grow (h : Allocated run scope a) (grows : Alloc.Grows a b) :
    Allocated run scope b
    where
  slots n mem := ⟨Nat.lt_of_lt_of_le (h.slots n mem).1 grows.slots, (h.slots n mem).2⟩
  hidden n mem := Nat.lt_of_lt_of_le (h.hidden n mem) grows.slots
  data v mem off home := Nat.le_trans (h.data v mem off home) grows.top
  top := grows.fit h.top

/-- `Inv` holds at another allocation state whose `Allocated` part holds, because no other part
of it reads the allocation state. -/
public theorem Inv.realloc (inv : Inv run scope a st fst) (allocated : Allocated run scope b) :
    Inv run scope b st fst :=
  { inv with allocated }

/-- A node's step of Core pays for its tick and at most `work` more units of its own code. -/
public theorem charge_le {work cost steps more : Nat} (h : cost ≤ (work + 1) * steps)
    (le : more ≤ work) : cost + 1 + more ≤ (work + 1) * (steps + 1) := by
  rw [Nat.mul_succ]
  omega

/-- `Inv` holds of the Flat state with any cost within what Core's steps allow, because no other
part of it reads the cost. -/
public theorem Inv.withCost (inv : Inv run scope alloc st fst) {cost : Nat}
    (le : cost ≤ (run.work + 1) * st.steps) : Inv run scope alloc st { fst with cost } :=
  { inv with cost := le }

/-- Counting a Core step and charging one unit of Flat cost keep `Inv`. -/
public theorem Inv.tick (inv : Inv run scope alloc st fst) :
    Inv run scope alloc st.tick { fst with cost := fst.cost + 1 } :=
  { inv with cost := by simpa [State.tick] using charge_le inv.cost (Nat.zero_le run.work) }

/-- Whether a cell holds a value depends only on the cell's slots and on memory. -/
public theorem Holds.congr {homeOf : Path → Option PathHome} {cell : Cell} {v : Val}
    (h : Holds width homeOf fst cell v)
    (slots : ∀ n ∈ cell.slots, fst'.frame.slots n = fst.frame.slots n) (mem : fst'.mem = fst.mem) :
    Holds width homeOf fst' cell v := by
  unfold Holds at h ⊢
  unfold Cell.slots at slots
  cases hp : cell.place <;> simp only [hp] at h ⊢
  · exact h
  · obtain ⟨ad, w, hPair⟩ := h
    exact ⟨ad, w, hPair.1, (slots _ (by simp [hp])).trans hPair.2⟩
  · simp only [SliceHolds] at h ⊢
    rw [slots _ (by simp [hp]), slots _ (by simp [hp])]
    exact h
  · rw [mem]
    exact h

/-- Agreement between two Flat states on every component read by `Inv`. This is proof-only
evidence. -/
public structure InvFrameEq {width : Width} (run : Run width) (scope : Scope)
    (fst fst' : Flat.State width.bits) : Prop where
  /-- cell slots and hidden slots agree -/
  slots :
    ∀ n,
      (n ∈ (cellsOf run scope).flatMap Cell.slots ∨ n ∈ hiddenSlots scope) →
        fst'.frame.slots n = fst.frame.slots n
  /-- memory agrees -/
  mem : fst'.mem = fst.mem
  /-- world agrees -/
  world : fst'.world = fst.world
  /-- frame data address agrees -/
  dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr
  /-- cost agrees -/
  cost : fst'.cost = fst.cost

/-- `Inv` reads only the slots of the cells and the hidden pointer, the memory, the world and the
data block's address of the Flat state, so a state that agrees with it on those keeps it. -/
public theorem Inv.frame (inv : Inv run scope alloc st fst) (eq : InvFrameEq run scope fst fst') :
    Inv run scope alloc st fst' :=
  { inv with
    cells :=
      ⟨inv.cells.1, fun i cell v hc hv =>
        (inv.cells.2 i cell v hc hv).congr
          (fun n memCell =>
            eq.slots n (.inl (List.mem_flatMap.2 ⟨cell, List.mem_of_getElem? hc, memCell⟩)))
          eq.mem⟩
    hidden := fun n h => (eq.slots n (.inr h)).trans (inv.hidden n h)
    dataAddr := eq.dataAddr.trans inv.dataAddr
    spans := by
      rw [eq.mem]
      exact inv.spans
    hiddenBuf := by
      rw [eq.mem]
      exact inv.hiddenBuf
    regions := by
      rw [eq.mem]
      exact inv.regions
    world := eq.world.trans inv.world
    cost := by
      rw [eq.cost]
      exact inv.cost
    untouched := by
      rw [eq.mem]
      exact inv.untouched }

/-! ## What a part leaves alone -/

/-- What a part that writes no destination leaves alone, it leaves alone for any destination and
type. -/
public theorem Keeps.weaken (h : Keeps run scope alloc ty' .none fst₀ fst) :
    Keeps run scope alloc ty dest fst₀ fst
    where
  slots n below cells _ := h.slots n below cells (by simp [destWrites])
  bytes a lo hi cells _ := h.bytes a lo hi cells (by simp [destCell])

/-- The slot that holds a destination's address, when it is in memory. -/
@[expose]
public def destReads : Dest → List Nat
  | .mem a _ => [a]
  | _ => []

/-- What a term leaves alone from one state it leaves alone from another with the same frame and
memory, such as the state before its tick. -/
public theorem Keeps.restart (h : Keeps run scope alloc ty dest fst₀' fst)
    (frame : fst₀'.frame = fst₀.frame) (mem : fst₀'.mem = fst₀.mem) :
    Keeps run scope alloc ty dest fst₀ fst := by
  cases fst₀
  cases fst₀'
  simp only at frame mem
  subst frame mem
  exact ⟨h.slots, h.bytes⟩

/-- A destination's cell depends only on the slot that holds its address. -/
public theorem destCell_congr {width : Nat} {fst fst' : Flat.State width} {ty : Ty}
    (slots : ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n) :
    destCell fst' ty dest = destCell fst ty dest := by
  cases dest <;> simp only [destCell, destReads, List.mem_singleton] at slots ⊢
  rw [slots _ rfl]

/-- What a part that writes no destination leaves alone, followed by what the rest leaves alone
from a later allocation state, is left alone by both, when the rest's destination keeps its
slots across the part. -/
public theorem Keeps.trans (first : Keeps run scope a ty' .none fst₀ fst₁)
    (second : Keeps run scope b ty dest fst₁ fst₂) (grows : Alloc.Grows a b)
    (destKept : ∀ t, ty = some t → ∀ n ∈ destReads dest, fst₁.frame.slots n = fst₀.frame.slots n) :
    Keeps run scope a ty dest fst₀ fst₂
    where
  slots n below cells notDest :=
    (second.slots n (Nat.lt_of_lt_of_le below grows.slots) cells notDest).trans
      (first.slots n below cells (by simp [destWrites]))
  bytes addr lo hi cells notDest :=
    (second.bytes addr lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left grows.top _)) cells
          (fun t cell ht hc =>
            notDest t cell ht
              (by
                rw [← destCell_congr (destKept t ht)]
                exact hc))).trans
      (first.bytes addr lo hi cells (by simp [destCell]))

/-- Counting one unit of Flat cost keeps everything. -/
public theorem Keeps.tick : Keeps run scope alloc ty dest fst { fst with cost := fst.cost + 1 } :=
  ⟨fun _slot _lt _cells _notDest => rfl, fun _addr _lo _hi _cells _notDest => rfl⟩

/-- A finished term never ran out of fuel. -/
public theorem Finish.fueled (h : Finish run scope alloc ty dest fst₀ out o) : o ≠ .outOfFuel := by
  rintro rfl
  exact h

/-- A term finishes from one state as from another with the same frame and memory, such as the
state before its tick. -/
public theorem Finish.restart (h : Finish run scope alloc ty dest fst₀' out o)
    (frame : fst₀'.frame = fst₀.frame) (mem : fst₀'.mem = fst₀.mem) :
    Finish run scope alloc ty dest fst₀ out o := by
  cases o <;>
    first
    | exact h
    | exact ⟨h.1.restart frame mem, h.2⟩

/-- A term finishes normally at a state with more cost, within what Core's steps allow. -/
public theorem Finish.charge (h : Finish run scope alloc ty dest fst₀ out (.normal fst)) {d : Nat}
    (le : fst.cost + d ≤ (run.work + 1) * out.state.steps) :
    Finish run scope alloc ty dest fst₀ out (.normal { fst with cost := fst.cost + d }) := by
  obtain ⟨keeps, rest⟩ := h
  refine ⟨⟨keeps.slots, keeps.bytes⟩, ?_⟩
  revert rest
  split <;>
    first
    | exact fun ⟨typed, inv, holds⟩ => ⟨typed, inv.withCost le, holds⟩
    | exact id

/-- A term finishes as it does at a state with more cost at the state with less. -/
public theorem Finish.uncharge {d : Nat}
    (h : Finish run scope alloc ty dest fst₀ out (o.addCost d)) :
    Finish run scope alloc ty dest fst₀ out o := by
  match o, h with
  | .normal fst, ⟨keeps, rest⟩ =>
    refine ⟨⟨keeps.slots, keeps.bytes⟩, ?_⟩
    revert rest
    split
    · exact fun ⟨typed, inv, holds⟩ =>
        ⟨typed, by simpa using inv.withCost (Nat.le_trans (Nat.le_add_right _ d) inv.cost), holds⟩
    · exact id
  | .branch depth fst, ⟨keeps, sig, inv⟩ =>
    exact
      ⟨⟨keeps.slots, keeps.bytes⟩, sig, by
        simpa using inv.withCost (Nat.le_trans (Nat.le_add_right _ d) inv.cost)⟩
  | .ret vals fst, ⟨v, sig, returns, inv⟩ =>
    exact
      ⟨v, sig, returns, by simpa using inv.withCost (Nat.le_trans (Nat.le_add_right _ d) inv.cost)⟩

/-- What a term whose code runs a prefix and then a part needs of the prefix. This is proof-only
evidence. -/
public structure Prefix {width : Width} (run : Run width) (scope : Scope) (a b : Alloc)
    (ty : Option Ty) (dest : Dest) (fst₀ fst₁ : Flat.State width.bits) : Prop where
  /-- the prefix keeps what every term keeps -/
  keeps : Keeps run scope a none .none fst₀ fst₁
  /-- the part was lowered after the prefix -/
  grows : Alloc.Grows a b
  /-- the cells lie in storage allocated before the prefix -/
  allocated : Allocated run scope a
  /-- the prefix keeps the slot of the destination's address -/
  destKept : ∀ t, ty = some t → ∀ n ∈ destReads dest, fst₁.frame.slots n = fst₀.frame.slots n

/-- A part's finish from the state after a prefix is the finish of the term made of both from
the state before the prefix. -/
public theorem Finish.after (h : Finish run scope b ty dest fst₁ out o)
    (pre : Prefix run scope a b ty dest fst₀ fst₁) : Finish run scope a ty dest fst₀ out o := by
  cases o <;> try exact h
  case ret =>
    obtain ⟨v, signal, rest⟩ := h
    exact ⟨v, signal, rest.1, rest.2.realloc pre.allocated⟩
  case branch =>
    exact ⟨pre.keeps.trans h.1 pre.grows pre.destKept, h.2.1, h.2.2.realloc pre.allocated⟩
  case normal =>
    refine ⟨pre.keeps.trans h.1 pre.grows pre.destKept, ?_⟩
    have rest := h.2
    revert rest
    split <;> intro rest
    · exact ⟨rest.1, rest.2.1.realloc pre.allocated, rest.2.2⟩
    · exact rest

/-- A part that writes no destination and does not finish normally finishes as a term around it
that starts from the same state, and its Flat code does not fall through. -/
public theorem Finish.stop (h : Finish run scope alloc ty' .none fst₀ out o)
    (signal : ∀ v, out.signal ≠ .normal v) :
    Finish run scope alloc ty dest fst₀ out o ∧ ∀ mid, o ≠ .normal mid := by
  match o, h with
  | .normal fst, ⟨_, rest⟩ =>
    revert rest
    cases sig : out.signal <;>
      first
      | exact absurd sig (signal _)
      | exact False.elim
  | .branch depth fst, ⟨keeps, sig, inv⟩ => exact ⟨⟨keeps.weaken, sig, inv⟩, nofun⟩
  | .ret vals fst, h => exact ⟨h, nofun⟩

/-- What a term of a type leaves alone it leaves alone as a term of a type that is the same
whenever the first is some type, such as the type of a conditional around it. -/
public theorem Keeps.retype (h : Keeps run scope alloc ty dest fst₀ fst)
    (same : ∀ t, ty = some t → ty' = some t) : Keeps run scope alloc ty' dest fst₀ fst
    where
  slots := h.slots
  bytes a lo hi cells notDest := h.bytes a lo hi cells fun t cell ht => notDest t cell (same t ht)

/-- A term of a type finishes as a term of a type that is the same whenever the first is some
type, such as the type of a conditional around it. -/
public theorem Finish.retype (h : Finish run scope alloc ty dest fst₀ out o)
    (same : ∀ t, ty = some t → ty' = some t) : Finish run scope alloc ty' dest fst₀ out o := by
  match o, h with
  | .normal fst, ⟨keeps, rest⟩ =>
    refine ⟨keeps.retype same, ?_⟩
    revert rest
    split
    · rintro ⟨⟨t, ht, unit⟩, rest⟩
      have ht' := same t ht
      rw [ht] at rest
      refine ⟨⟨t, ht', unit⟩, ?_⟩
      rw [ht']
      exact rest
    · exact id
  | .branch depth fst, ⟨keeps, rest⟩ => exact ⟨keeps.retype same, rest⟩
  | .ret vals fst, h => exact h

/-! ## Destinations -/

/-- Nowhere is a destination for every value. -/
public theorem DestOk.none {ty : Ty} : DestOk run scope alloc fst ty .none where
  below := by simp [destSlots]
  fits := rfl
  fresh := ⟨by simp [destSlots], by simp [destCell]⟩
  noWrap _ _ h := nomatch h

/-- A slot a destination's address is read from is one of its slots that it does not write. -/
public theorem destReads_slots {dest : Dest} {n : Nat} (h : n ∈ destReads dest) :
    n ∈ destSlots dest ∧ n ∉ destWrites dest := by
  cases dest <;>
    simp only [destReads, destSlots, destWrites, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, and_true] at h ⊢
  exact h

/-- A term that writes a destination leaves alone the slot of the destination's address, which is
a fresh temporary that no cell occupies. -/
public theorem Keeps.reads {ty : Ty} (h : Keeps run scope alloc ty' dest fst₀ fst)
    (ok : DestOk run scope alloc fst₀ ty dest) :
    ∀ n ∈ destReads dest, fst.frame.slots n = fst₀.frame.slots n := fun n hn =>
  h.slots n (ok.below n (destReads_slots hn).1).1
    (fun c hc hn' => absurd hn' (ok.fresh.1 n (destReads_slots hn).1 c hc)) (destReads_slots hn).2

/-- A destination stays one across a part that writes no destination, lowered before it. Its
address slot holds a fresh temporary or a reference, which the part leaves alone. -/
public theorem DestOk.keep {ty : Ty} (h : DestOk run scope a fst ty dest)
    (keeps : Keeps run scope a ty' .none fst fst') (grows : Alloc.Grows a b) :
    DestOk run scope b fst' ty dest ∧
      ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n := by
  have kept : ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n := fun n hn =>
    keeps.slots n (h.below n (destReads_slots hn).1).1
      (fun c hc hn' => absurd hn' (h.fresh.1 n (destReads_slots hn).1 c hc)) (by simp [destWrites])
  refine
    ⟨⟨fun n mem => ⟨Nat.lt_of_lt_of_le (h.below n mem).1 grows.slots, (h.below n mem).2⟩, h.fits,
        ?_, fun a o hd pos => by
        subst hd
        rw [kept a (by simp [destReads])]
        exact h.noWrap a o rfl pos⟩,
      kept⟩
  rw [destCell_congr kept]
  exact
    ⟨h.fresh.1, fun cell hc s hs pos =>
      let ⟨lo, hi, apart⟩ := h.fresh.2 cell hc s hs pos
      ⟨lo, by
        have := grows.top
        omega, apart⟩⟩

/-! ## Temporaries -/

/-- The state `fst'` differs from `fst` only in slots from `alloc.nextSlot` on, which hold the
temporaries of code lowered from `alloc`. This is proof-only evidence. -/
public structure OnlyFresh {width : Nat} (alloc : Alloc) (fst fst' : Flat.State width) : Prop where
  /-- the slots allocated before keep their words -/
  slots : ∀ n, n < alloc.nextSlot → fst'.frame.slots n = fst.frame.slots n
  /-- the data block's address is kept -/
  dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr
  /-- memory is kept -/
  mem : fst'.mem = fst.mem
  /-- the events are kept -/
  world : fst'.world = fst.world
  /-- the cost is kept -/
  cost : fst'.cost = fst.cost

/-- An unchanged Flat state trivially satisfies `OnlyFresh`. -/
public theorem OnlyFresh.refl {width : Nat} (alloc : Alloc) (fst : Flat.State width) :
    OnlyFresh alloc fst fst :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Writing a slot at or above the first free slot changes only temporaries. -/
public theorem OnlyFresh.set {width : Nat} {fst : Flat.State width} {n : Nat}
    (above : alloc.nextSlot ≤ n) (value : Word width) :
    OnlyFresh alloc fst { fst with frame := fst.frame.set n value } :=
  ⟨fun m lt => by
    simp only [Flat.Frame.set]
    rw [ite_eq_right_iff]
    omega, rfl, rfl, rfl, rfl⟩

/-- Composing two `OnlyFresh` steps yields an `OnlyFresh` step from start to finish. -/
public theorem OnlyFresh.trans {width : Nat} {fst₀ fst₁ fst₂ : Flat.State width}
    (first : OnlyFresh alloc fst₀ fst₁) (second : OnlyFresh alloc fst₁ fst₂) :
    OnlyFresh alloc fst₀ fst₂ :=
  ⟨fun n lt => (second.slots n lt).trans (first.slots n lt), second.dataAddr.trans first.dataAddr,
    second.mem.trans first.mem, second.world.trans first.world, second.cost.trans first.cost⟩

/-- An operand whose slot was allocated before keeps its word through code that changes only
temporaries. -/
public theorem OnlyFresh.operand {width : Nat} {fst fst' : Flat.State width}
    (h : OnlyFresh alloc fst fst') {op : Flat.Operand}
    (below : ∀ k, op = .slot k → k < alloc.nextSlot) : op.eval fst'.frame = op.eval fst.frame := by
  cases op <;> simp only [Flat.Operand.eval]
  exact h.slots _ (below _ rfl)

/-- Code that changes only temporaries keeps `Inv`, whose cells lie below the first free slot. -/
public theorem OnlyFresh.inv (h : OnlyFresh alloc fst fst') (inv : Inv run scope alloc st fst) :
    Inv run scope alloc st fst' :=
  inv.frame
    ⟨fun n mem => h.slots n (mem.elim (inv.allocated.slots n · |>.1) (inv.allocated.hidden n)),
      h.mem, h.world, h.dataAddr, h.cost⟩

/-- Code that changes only temporaries keeps what every term keeps. -/
public theorem OnlyFresh.keeps (h : OnlyFresh alloc fst fst') :
    Keeps run scope alloc ty .none fst fst'
    where
  slots n lt _ _ := h.slots n lt
  bytes addr _lo _hi _cells _notDest := by rw [h.mem]

/-! ## Atoms -/

/-- The number a run of bytes holds little-endian is the number of the list of bytes read. -/
public theorem readNat_eq_bytesToNat (mem : Memory) (addr count : Nat) :
    mem.readNat addr count = Layout.bytesToNat (mem.readBytes addr count) := by
  unfold Memory.readNat Memory.readBytes
  induction List.range count with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, Layout.bytesToNat]
    rw [ih]
    omega

/-- Postcondition of `atomOperand_word` stating that `code` reaches `fst'` using only fresh slots
while evaluating `op` to the scalar word of `n`. This is proof-only evidence. -/
public abbrev AtomOperandRun {width : Width} (run : Run width) (alloc : Alloc) (code : Flat.Stmt)
    (op : Flat.Operand) (fst : Flat.State width.bits) (s : Scalar) (n fuel : Nat)
    (fst' : Flat.State width.bits) : Prop :=
  Flat.exec run.flat fuel code fst = .normal fst' ∧
    OnlyFresh alloc fst fst' ∧ op.eval fst'.frame = BitVec.ofNat width.bits (s.word width n)

/-- Inputs for proving `atomOperand_word` in one of its cases. This is data. -/
public structure AtomWordCase (width : Width) where
  /-- the run environment -/
  run : Run width
  /-- the current variable scope -/
  scope : Scope
  /-- the allocation state before lowering the atom -/
  alloc : Alloc
  /-- the Core state -/
  st : Core.State
  /-- the Flat state -/
  fst : Flat.State width.bits
  /-- the lowered code -/
  code : Flat.Stmt
  /-- the resulting Flat operand -/
  op : Flat.Operand
  /-- the allocation state after lowering -/
  after : Alloc
  /-- the scalar type of the evaluated atom -/
  scalar : Scalar
  /-- the numeric value of the evaluated atom -/
  val : Nat

/-- A scalar literal atom lowers directly to an immediate operand with its word value. -/
private theorem atomOperand_word_lit {width : Width} {caseData : AtomWordCase width} :
    ∀ {ty' : Scalar} {litVal : Nat},
      Inv caseData.run caseData.scope caseData.alloc caseData.st caseData.fst →
        atomOperand caseData.scope (.lit ty' litVal) caseData.alloc =
          .ok ((caseData.code, caseData.op), caseData.after) →
        (Atom.lit ty' litVal).eval width caseData.st.cells =
          some (.scalar caseData.scalar caseData.val) →
        ∃ fuel fst',
          AtomOperandRun caseData.run caseData.alloc caseData.code caseData.op caseData.fst
            caseData.scalar caseData.val fuel fst' := by
  intro ty' litVal inv lowered value
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨srcRes, mid, pair⟩ := lowered
  have srcOk := pair.1
  have rest := pair.2
  simp only [atomSrc] at srcOk
  by_cases hwide : caseData.scope.width.bytes < ty'.bytes caseData.scope.width
  · simp only [hwide, ↓reduceIte, M.pure_ok] at srcOk
    have hRes := srcOk.1
    subst hRes
    simp at rest
  · simp only [hwide, ↓reduceIte, M.pure_ok] at srcOk
    have hRes := srcOk.1
    subst hRes
    simp only [M.pure_ok] at rest
    have hPair := rest.1
    have hCode : Flat.Stmt.skip = caseData.code := congrArg Prod.fst hPair
    have hOp : Flat.Operand.imm (ty'.word caseData.scope.width litVal) = caseData.op :=
      congrArg Prod.snd hPair
    simp only [Atom.eval] at value
    split at value <;> simp only [Option.some.injEq, reduceCtorEq] at value
    obtain ⟨rfl, rfl⟩ := value
    refine ⟨1, caseData.fst, ?_, OnlyFresh.refl _ _, ?_⟩
    · rw [← hCode]
      rfl
    · rw [← hOp]
      simp [Flat.Operand.eval, inv.scopeWidth]

/-- A slot-resident variable atom lowers to its slot operand with the variable's scalar word. -/
private theorem atomOperand_word_var_slot {width : Width} {caseData : AtomWordCase width} :
    ∀ {idx slot : Nat} {v : Var},
      Inv caseData.run caseData.scope caseData.alloc caseData.st caseData.fst →
        caseData.scope.vars[idx]? = some v →
        Holds width (homeIn caseData.run caseData.scope) caseData.fst
          (varCell width caseData.run.dataAddr v) (.scalar caseData.scalar caseData.val) →
        atomOperand caseData.scope (.var idx) caseData.alloc =
          .ok ((caseData.code, caseData.op), caseData.after) →
        v.home = .slot slot →
        ∃ fuel fst',
          AtomOperandRun caseData.run caseData.alloc caseData.code caseData.op caseData.fst
            caseData.scalar caseData.val fuel fst' := by
  intro idx slot v inv inScope holds lowered home
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨srcRes, mid, pair⟩ := lowered
  have srcOk := pair.1
  have rest := pair.2
  simp only [atomSrc, varSrc, inScope, home] at srcOk
  by_cases hwide : Ty.isWide caseData.scope.width v.ty
  · rw [hwide] at srcOk
    cases hty : v.ty <;> simp only [hty, ↓reduceIte, M.pure_ok] at srcOk
    all_goals
      have hRes := srcOk.1
      subst hRes
      simp at rest
  · have hw' : Ty.isWide caseData.scope.width v.ty = false := Bool.eq_false_iff.mpr hwide
    rw [hw'] at srcOk
    have hnw : Ty.isWide width v.ty = false := by
      rw [← inv.scopeWidth]
      exact hw'
    cases hty : v.ty <;> simp only [hty, Bool.false_eq_true, ↓reduceIte, M.pure_ok] at srcOk hnw
    all_goals
      have hRes := srcOk.1
      subst hRes
      simp only [M.pure_ok, M.refuse_ok] at rest
    all_goals
      have hPair := rest.1
      have hCode : Flat.Stmt.skip = caseData.code := congrArg Prod.fst hPair
      have hOp : Flat.Operand.slot slot = caseData.op := congrArg Prod.snd hPair
      simp only [varCell, home, hty, hnw, Bool.false_eq_true, ↓reduceIte, Holds] at holds
      obtain ⟨-, wordVal, hWord⟩ := holds
      have hw := hWord.1
      have slotEq := hWord.2
      simp only [wordOf, reduceCtorEq] at hw
    all_goals
      split at hw <;> simp only [Option.some.injEq, reduceCtorEq] at hw
      subst hw
      refine ⟨1, caseData.fst, ?_, OnlyFresh.refl _ _, ?_⟩
      · rw [← hCode]
        rfl
      · rw [← hOp]
        simp [Flat.Operand.eval, slotEq]

/-- A scalar stored in the frame at `dataAddr + off` is loaded into a fresh slot by `copy` and
canonicalized when narrower than a machine word. -/
private theorem atomOperand_frame_exec {width : Width} {caseData : AtomWordCase width} :
    ∀ {off : Nat} {accessWidth : Flat.Width},
      Inv caseData.run caseData.scope caseData.alloc caseData.st caseData.fst →
        accessWidth.bytes = caseData.scalar.bytes width →
          caseData.run.dataAddr + off + caseData.scalar.bytes width ≤ 2 ^ width.bits →
            caseData.fst.mem.readable (caseData.run.dataAddr + off) (caseData.scalar.bytes width) =
                true →
              caseData.val < caseData.scalar.size width →
                caseData.fst.mem.readBytes (caseData.run.dataAddr + off)
                      (caseData.scalar.bytes width) =
                    Memory.natBytes caseData.val (caseData.scalar.bytes width) →
                  let loadStmt : Flat.Stmt :=
                    seqs
                      [.frameAddr caseData.alloc.nextSlot off,
                        if
                            caseData.scalar.signed &&
                              decide (caseData.scalar.bytes width < width.bytes) then
                          (Flat.Stmt.load (caseData.alloc.nextSlot + 1) accessWidth
                                (.slot caseData.alloc.nextSlot) 0).seq
                            (canonOf width caseData.scalar (caseData.alloc.nextSlot + 1))
                        else
                          .load (caseData.alloc.nextSlot + 1) accessWidth
                            (.slot caseData.alloc.nextSlot) 0]
                  ∃ fuel fst',
                    AtomOperandRun caseData.run caseData.alloc loadStmt
                      (.slot (caseData.alloc.nextSlot + 1)) caseData.fst caseData.scalar
                      caseData.val fuel fst' := by
  intro off accessWidth inv wBytes inRange readable small readOk
  have pos : 0 < caseData.scalar.bytes width := by
    cases caseData.scalar <;> simp [Scalar.bytes, Width.bytes_pos]
  have addrLt : caseData.run.dataAddr + off < 2 ^ width.bits := by omega
  have readNat :
    caseData.fst.mem.readNat (caseData.run.dataAddr + off) (caseData.scalar.bytes width) =
      caseData.val := by
    rw [readNat_eq_bytesToNat, readOk, Layout.bytesToNat_natBytes,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Layout.scalar_size_le width caseData.scalar))]
  have fresh :=
    (OnlyFresh.set (fst := caseData.fst) (n := caseData.alloc.nextSlot) (Nat.le_refl _)
          (BitVec.ofNat width.bits (caseData.fst.frame.dataAddr + off))).trans
      (OnlyFresh.set (alloc := caseData.alloc) (n := caseData.alloc.nextSlot + 1) (by omega)
        (BitVec.ofNat width.bits (caseData.scalar.word width caseData.val)))
  dsimp only
  split
  · rename_i narrow
    have nLt : caseData.val < 2 ^ (8 * caseData.scalar.bytes width) := by
      have hSz := Layout.scalar_size_le width caseData.scalar
      rw [show (2 : Nat) ^ (8 * caseData.scalar.bytes width) = 256 ^ caseData.scalar.bytes width by
          rw [Nat.pow_mul]]
      omega
    have hb : 8 * caseData.scalar.bytes width ≤ width.bits := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at narrow
      rcases width.valid with h | h <;> simp only [Width.bytes, h] at narrow ⊢ <;> omega
    refine ⟨4, _, ?_, fresh, by simp [Flat.Operand.eval, Flat.Frame.set]⟩
    simp only [seqs, Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set, ite_true,
      inv.dataAddr, wBytes, effectiveAddr, BitVec.ofNat_add_ofNat, Nat.add_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt addrLt, loadWord, readable, readNat]
    rw [exec_canonOf_word (run := ⟨_, 0, _⟩) (n := caseData.val)]
    · simp only [Flat.Frame.set, Flat.Outcome.normal.injEq, Flat.State.mk.injEq,
        Flat.Frame.mk.injEq, and_true]
      funext k
      by_cases hk : k = caseData.alloc.nextSlot + 1 <;> simp [hk]
    · simp only [ite_true, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le nLt (Nat.pow_le_pow_right (by omega) hb)),
        Nat.mod_eq_of_lt nLt]
  · rename_i wide
    refine ⟨2, _, ?_, fresh, by simp [Flat.Operand.eval, Flat.Frame.set]⟩
    rw [ofNat_word_of_wide small (by simpa using wide)]
    simp only [seqs, Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set, ite_true,
      inv.dataAddr, wBytes, effectiveAddr, BitVec.ofNat_add_ofNat, Nat.add_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt addrLt, loadWord, readable, readNat]

/-- A frame-resident scalar variable atom lowers to a frame-address calculation and load into a
fresh temporary slot. -/
private theorem atomOperand_word_var_frame {width : Width} {caseData : AtomWordCase width} :
    ∀ {idx off : Nat} {v : Var},
      Inv caseData.run caseData.scope caseData.alloc caseData.st caseData.fst →
        caseData.scope.vars[idx]? = some v →
        varCell width caseData.run.dataAddr v ∈ cellsOf caseData.run caseData.scope →
        Holds width (homeIn caseData.run caseData.scope) caseData.fst
          (varCell width caseData.run.dataAddr v) (.scalar caseData.scalar caseData.val) →
        atomOperand caseData.scope (.var idx) caseData.alloc =
          .ok ((caseData.code, caseData.op), caseData.after) →
        v.home = .frame off →
        ∃ fuel fst',
          AtomOperandRun caseData.run caseData.alloc caseData.code caseData.op caseData.fst
            caseData.scalar caseData.val fuel fst' := by
  intro idx off v inv inScope memCell holds lowered home
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨srcRes, mid, pair⟩ := lowered
  have srcOk := pair.1
  have rest := pair.2
  simp only [atomSrc, varSrc, inScope, home, M.bind_ok, freshSlot_ok, M.pure_ok] at srcOk
  obtain ⟨t, a₁, hStep1⟩ := srcOk
  have ht : t = caseData.alloc.nextSlot := hStep1.1.1
  have ha₁ : a₁ = { caseData.alloc with nextSlot := caseData.alloc.nextSlot + 1 } := hStep1.1.2
  have hSrcRes : (Flat.Stmt.frameAddr t off, Src.mem t 0, v.ty) = srcRes := hStep1.2.1
  have hMid : a₁ = mid := hStep1.2.2
  subst ht ha₁ hSrcRes hMid
  have vc :
    varCell width caseData.run.dataAddr v =
      ⟨v.ty, .mem (caseData.run.dataAddr + off), v.writable⟩ := by
    simp [varCell, home]
  have spans :=
    inv.spans _ memCell ⟨caseData.run.dataAddr + off, v.ty.size width, v.writable⟩
      (by
        rw [vc]
        rfl)
  rw [vc] at holds
  obtain ⟨enc, encOk, readOk⟩ := holds
  cases hty : v.ty <;> simp [hty, Ty.encodeIn, Ty.encode] at encOk
  rename_i s'
  have hsEq : s' = caseData.scalar := encOk.1.1
  have small : caseData.val < s'.size width := encOk.1.2
  have hEnc : Memory.natBytes caseData.val (s'.bytes width) = enc := encOk.2
  subst hsEq hEnc
  have hRest1 := freshSlot_bind_ok rest
  obtain ⟨rCopy, sCopy⟩ := BindStep.of_bind hRest1
  have hCopy := sCopy.first
  simp only [copy, hty] at hCopy
  obtain ⟨rBytes, sBytes⟩ := BindStep.of_bind hCopy
  obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sBytes.next
  have hBytesEq : caseData.scalar.bytes caseData.scope.width = rBytes.val :=
    (M.pure_ok.1 (by simpa only [wordBytes] using sBytes.first)).1
  have hLoadEq := (M.pure_ok.1 sAcc.next).1
  have hOutPair := (M.pure_ok.1 sCopy.next).1
  have hCode : seqs [.frameAddr caseData.alloc.nextSlot off, rCopy.val] = caseData.code :=
    congrArg Prod.fst hOutPair
  have hOp : Flat.Operand.slot (caseData.alloc.nextSlot + 1) = caseData.op :=
    congrArg Prod.snd hOutPair
  have wBytes : rAcc.val.bytes = caseData.scalar.bytes width := by
    have hwb := (accessOf_ok sAcc.first).1
    rw [← hBytesEq, inv.scopeWidth] at hwb
    exact hwb
  simp only [hty,
    show Ty.size width (.scalar caseData.scalar) = caseData.scalar.bytes width from rfl] at spans
  have hExec :=
    atomOperand_frame_exec (caseData := caseData) inv wBytes spans.1 spans.2.1 small
      (by simpa only [Memory.natBytes_length] using readOk)
  rw [← hCode, ← hOp, ← hLoadEq, inv.scopeWidth]
  exact hExec

/-- The operand `atomOperand` gives a scalar atom holds the atom's word after the operand's code
runs, and the code changes only temporaries. -/
public theorem atomOperand_word (caseData : AtomWordCase width)
    (inv : Inv caseData.run caseData.scope caseData.alloc caseData.st caseData.fst) {a : Atom}
    (lowered :
      atomOperand caseData.scope a caseData.alloc =
        .ok ((caseData.code, caseData.op), caseData.after))
    (value : a.eval width caseData.st.cells = some (.scalar caseData.scalar caseData.val)) :
    ∃ fuel fst',
      AtomOperandRun caseData.run caseData.alloc caseData.code caseData.op caseData.fst
        caseData.scalar caseData.val fuel fst' := by
  cases a with
  | unit => simp [Atom.eval] at value
  | lit ty' litVal => exact atomOperand_word_lit (caseData := caseData) inv lowered value
  | var idx =>
    simp only [Atom.eval] at value
    cases hv : caseData.scope.vars[idx]? with
    | none => simp [atomOperand, atomSrc, varSrc, hv, M.bind_ok] at lowered
    | some
      v =>
      have cell :
        (cellsOf caseData.run caseData.scope)[idx]? =
          some (varCell width caseData.run.dataAddr v) := by
        have hlt :
          idx < (caseData.scope.vars.map (varCell width caseData.run.dataAddr)).length := by
          simp [(List.getElem?_eq_some_iff.1 hv).1]
        simp [cellsOf, List.getElem?_append_left hlt, hv]
      have holds := inv.cells.2 idx _ _ cell value
      cases home : v.home with
      | none => simp [atomOperand, atomSrc, varSrc, hv, home] at lowered
      | slot slot =>
        exact atomOperand_word_var_slot (caseData := caseData) inv hv holds lowered home
      | frame off =>
        exact
          atomOperand_word_var_frame (caseData := caseData) inv hv (List.mem_of_getElem? cell) holds
            lowered home

/-! ## Callees -/

/-- The calls of a part of a term are among the term's. This is proof-only evidence. -/
public structure SitesWithin (part whole : Exp) : Prop where
  /-- the Millipede calls -/
  fns : ∀ x ∈ callSites part, x ∈ callSites whole
  /-- the C calls -/
  externs : ∀ x ∈ externSites part, x ∈ externSites whole
  /-- the system calls -/
  syscalls : ∀ x ∈ syscallSites part, x ∈ syscallSites whole

/-- A part of a term has the term's callees. -/
public theorem Callees.mono {e e' : Exp} (h : Callees run e) (within : SitesWithin e' e) :
    Callees run e'
    where
  fns sym sig mem := h.fns sym sig (within.fns _ mem)
  externs sym sig mem := h.externs sym sig (within.externs _ mem)
  syscalls number sig mem := h.syscalls number sig (within.syscalls _ mem)
  oracle := h.oracle

/-! ## Composable fresh-temporary lowering phases -/

/-- Monotonicity of `OnlyFresh` when moving to an earlier allocation watermark. -/
public theorem OnlyFresh.weaken {w : Nat} {a b : Alloc} {fst fst' : Flat.State w}
    (h : OnlyFresh b fst fst') (le : a.nextSlot ≤ b.nextSlot) : OnlyFresh a fst fst' :=
  ⟨fun n lt => h.slots n (Nat.lt_of_lt_of_le lt le), h.dataAddr, h.mem, h.world, h.cost⟩

/-- Witness that executing `code` from `fst` falls through to `fst'` while modifying only fresh
temporary slots at or above `alloc.nextSlot`, growing the allocator monotonically to `after`, and
establishing `post fst'`. This is proof-only evidence. -/
public structure FreshPhaseRun {w : Nat} (ctx : Flat.Ctx w) (alloc after : Alloc) (code : Flat.Stmt)
    (post : Flat.State w → Prop) (fst fst' : Flat.State w) : Prop where
  /-- execution of `code` from `fst` falls through to `fst'` -/
  reaches : ∃ fuel, Flat.exec ctx fuel code fst = .normal fst'
  /-- only fresh temporary slots at or above `alloc.nextSlot` change -/
  fresh : OnlyFresh alloc fst fst'
  /-- the allocator grows monotonically from `alloc` to `after` -/
  grows : Alloc.Grows alloc after
  /-- the postcondition holds at `fst'` -/
  post : post fst'

/-- Composable monadic lowering-phase simulation judgment: from `fst`, `code` falls through to
some `fst'` modifying only fresh temporaries above `alloc`, growing the allocator to `after`,
and satisfying `post fst'`. -/
@[expose]
public def FreshPhase {w : Nat} (ctx : Flat.Ctx w) (alloc after : Alloc) (code : Flat.Stmt)
    (fst : Flat.State w) (post : Flat.State w → Prop) : Prop :=
  ∃ fst', FreshPhaseRun ctx alloc after code post fst fst'

section FreshPhaseRules

-- Shared word width, Flat context, allocators, and starting state for `FreshPhase` combinators.
variable {w : Nat} {ctx : Flat.Ctx w} {a b c : Alloc} {fst : Flat.State w}
  {post P Q R : Flat.State w → Prop}

/-- Executes `.skip` as an identity lowering phase with unchanged allocator. -/
public theorem FreshPhase.skip (hPost : post fst) : FreshPhase ctx a a .skip fst post :=
  ⟨fst, ⟨1, rfl⟩, OnlyFresh.refl a fst, Alloc.Grows.refl a, hPost⟩

/-- Lifts a known normal execution modifying only fresh slots into a `FreshPhase`. -/
public theorem FreshPhase.of_pure {code : Flat.Stmt} {fst' : Flat.State w}
    (hRun : ∃ fuel, Flat.exec ctx fuel code fst = .normal fst') (hFresh : OnlyFresh a fst fst')
    (hGrows : Alloc.Grows a b) (hPost : post fst') : FreshPhase ctx a b code fst post :=
  ⟨fst', hRun, hFresh, hGrows, hPost⟩

/-- Executes a single `.mov dst src` into a fresh temporary slot as a `FreshPhase`. -/
public theorem FreshPhase.of_mov {dst : Nat} {src : Flat.Operand} (hAbove : a.nextSlot ≤ dst)
    (hGrows : Alloc.Grows a b)
    (hPost : post { fst with frame := fst.frame.set dst (src.eval fst.frame) }) :
    FreshPhase ctx a b (.mov dst src) fst post :=
  ⟨_, ⟨1, rfl⟩, OnlyFresh.set hAbove _, hGrows, hPost⟩

/-- Executes a single `.bin dst op lhs rhs` into a fresh temporary slot as a `FreshPhase`. -/
public theorem FreshPhase.of_bin {dst : Nat} {op : Flat.BinOp} {lhs rhs : Flat.Operand}
    (hAbove : a.nextSlot ≤ dst) (hGrows : Alloc.Grows a b)
    (hPost :
      post
        { fst with
          frame := fst.frame.set dst (op.eval (lhs.eval fst.frame) (rhs.eval fst.frame)) }) :
    FreshPhase ctx a b (.bin dst op lhs rhs) fst post :=
  ⟨_, ⟨1, rfl⟩, OnlyFresh.set hAbove _, hGrows, hPost⟩

/-- Executes a single `.frameAddr dst off` into a fresh temporary slot as a `FreshPhase`. -/
public theorem FreshPhase.of_frameAddr {dst off : Nat} (hAbove : a.nextSlot ≤ dst)
    (hGrows : Alloc.Grows a b)
    (hPost :
      post { fst with frame := fst.frame.set dst (BitVec.ofNat w (fst.frame.dataAddr + off)) }) :
    FreshPhase ctx a b (.frameAddr dst off) fst post :=
  ⟨_, ⟨1, rfl⟩, OnlyFresh.set hAbove _, hGrows, hPost⟩

/-- Sequences two fresh-temporary lowering phases over `.seq code₁ code₂`, composing execution,
fresh-slot preservation, and monotonic allocator growth. -/
public theorem FreshPhase.seq {code₁ code₂ : Flat.Stmt} (first : FreshPhase ctx a b code₁ fst P)
    (second : ∀ fst₁, OnlyFresh a fst fst₁ → P fst₁ → FreshPhase ctx b c code₂ fst₁ Q) :
    FreshPhase ctx a c (.seq code₁ code₂) fst Q := by
  obtain ⟨fst₁, r₁⟩ := first
  obtain ⟨fst₂, r₂⟩ := second fst₁ r₁.fresh r₁.post
  obtain ⟨f₁, e₁⟩ := r₁.reaches
  obtain ⟨f₂, e₂⟩ := r₂.reaches
  exact
    ⟨fst₂,
      ⟨_, exec_seq_normal ⟨⟨ctx, code₁, fst⟩, code₂, f₁, f₂, fst₁, .normal fst₂⟩ e₁ e₂ (by simp)⟩,
      r₁.fresh.trans (r₂.fresh.weaken r₁.grows.slots), r₁.grows.trans r₂.grows, r₂.post⟩

/-- Sequences a single statement and a list of statements over `seqs (s :: ss)`. -/
public theorem FreshPhase.seqs_cons {s : Flat.Stmt} {ss : List Flat.Stmt}
    (first : FreshPhase ctx a b s fst P)
    (rest : ∀ fst₁, OnlyFresh a fst fst₁ → P fst₁ → FreshPhase ctx b c (seqs ss) fst₁ Q) :
    FreshPhase ctx a c (seqs (s :: ss)) fst Q := by
  cases ss with
  | nil =>
    obtain ⟨fst₁, r₁⟩ := first
    obtain ⟨fst₂, r₂⟩ := rest fst₁ r₁.fresh r₁.post
    obtain ⟨f₂, e₂⟩ := r₂.reaches
    cases f₂ with
    | zero => cases e₂
    | succ _ =>
      simp only [seqs, Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e₂
      subst e₂
      exact ⟨fst₁, r₁.reaches, r₁.fresh, r₁.grows.trans r₂.grows, r₂.post⟩
  | cons y ys => exact first.seq rest

/-- Composes two normal executions over concatenated `seqs` lists. -/
private theorem exec_seqs_append_normal {xs ys : List Flat.Stmt} {mid st' : Flat.State w}
    (h₁ : ∃ f₁, Flat.exec ctx f₁ (seqs xs) fst = .normal mid)
    (h₂ : ∃ f₂, Flat.exec ctx f₂ (seqs ys) mid = .normal st') :
    ∃ f, Flat.exec ctx f (seqs (xs ++ ys)) fst = .normal st' := by
  induction xs generalizing fst with
  | nil =>
    obtain ⟨f₁, e₁⟩ := h₁
    cases f₁ with
    | zero => cases e₁
    | succ _ =>
      simp only [seqs, Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e₁
      subst e₁
      exact h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        obtain ⟨f₂, e₂⟩ := h₂
        cases f₂ with
        | zero => cases e₂
        | succ _ =>
          simp only [seqs, Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e₂
          subst e₂
          simpa using h₁
      | cons y ys =>
        obtain ⟨f₁, e₁⟩ := h₁
        obtain ⟨f₂, e₂⟩ := h₂
        exact
          ⟨_,
            exec_seq_normal ⟨⟨ctx, x, fst⟩, seqs (y :: ys), f₁, f₂, mid, .normal st'⟩ e₁ e₂
              (by simp)⟩
    | cons x' xs' =>
      obtain ⟨f₁, e₁⟩ := h₁
      cases f₁ with
      | zero => cases e₁
      | succ f₁' =>
        simp only [seqs, Flat.exec] at e₁
        cases hx : Flat.exec ctx f₁' x fst with
        | normal mid₁ =>
          simp only [hx] at e₁
          obtain ⟨fRest, eRest⟩ := ih ⟨f₁', e₁⟩
          exact
            ⟨_,
              exec_seq_normal
                ⟨⟨ctx, x, fst⟩, seqs ((x' :: xs') ++ ys), f₁', fRest, mid₁, .normal st'⟩ hx eRest
                (by simp)⟩
        | _ => simp only [hx, reduceCtorEq] at e₁

/-- Sequences two statement lists over `seqs (xs ++ ys)`. -/
public theorem FreshPhase.seqs_append {xs ys : List Flat.Stmt}
    (first : FreshPhase ctx a b (seqs xs) fst P)
    (second : ∀ fst₁, OnlyFresh a fst fst₁ → P fst₁ → FreshPhase ctx b c (seqs ys) fst₁ Q) :
    FreshPhase ctx a c (seqs (xs ++ ys)) fst Q := by
  obtain ⟨fst₁, r₁⟩ := first
  obtain ⟨fst₂, r₂⟩ := second fst₁ r₁.fresh r₁.post
  exact
    ⟨fst₂, exec_seqs_append_normal r₁.reaches r₂.reaches,
      r₁.fresh.trans (r₂.fresh.weaken r₁.grows.slots), r₁.grows.trans r₂.grows, r₂.post⟩

/-- Strengthens or maps the postcondition of a `FreshPhase`, exposing `OnlyFresh a fst fst'`. -/
public theorem FreshPhase.conseq {code : Flat.Stmt} (h : FreshPhase ctx a b code fst P)
    (imp : ∀ fst', OnlyFresh a fst fst' → P fst' → Q fst') : FreshPhase ctx a b code fst Q := by
  obtain ⟨fst', r⟩ := h
  exact ⟨fst', r.reaches, r.fresh, r.grows, imp fst' r.fresh r.post⟩

/-- Rewrites the statement and ending allocator of a `FreshPhase`. -/
public theorem FreshPhase.castCode {code code' : Flat.Stmt} (h : FreshPhase ctx a b code fst P)
    (hCode : code = code') (hAfter : b = c) : FreshPhase ctx a c code' fst P := by
  subst hCode
  subst hAfter
  exact h

/-- Conjoins any invariant `R` preserved by `OnlyFresh a` onto a `FreshPhase`. -/
public theorem FreshPhase.frame {code : Flat.Stmt} (h : FreshPhase ctx a b code fst P) (hR : R fst)
    (hPres : ∀ fst', OnlyFresh a fst fst' → R fst → R fst') :
    FreshPhase ctx a b code fst (fun fst' => P fst' ∧ R fst') :=
  h.conseq fun fst' fresh p => ⟨p, hPres fst' fresh hR⟩

/-- Lifts a `FreshPhase` from a later allocator `b` back to an earlier allocator `a`. -/
public theorem FreshPhase.weaken {code : Flat.Stmt} (h : FreshPhase ctx b c code fst P)
    (hGrows : Alloc.Grows a b) : FreshPhase ctx a c code fst P := by
  obtain ⟨fst', r⟩ := h
  exact ⟨fst', r.reaches, r.fresh.weaken hGrows.slots, hGrows.trans r.grows, r.post⟩

/-- Branches a `FreshPhase` over `.ite cond thenCode elseCode`. -/
public theorem FreshPhase.of_branch {cond : Flat.Operand} {thenCode elseCode : Flat.Stmt}
    (hTrue : cond.eval fst.frame ≠ 0 → FreshPhase ctx a b thenCode fst Q)
    (hFalse : cond.eval fst.frame = 0 → FreshPhase ctx a b elseCode fst Q) :
    FreshPhase ctx a b (.ite cond thenCode elseCode) fst Q := by
  by_cases hZero : cond.eval fst.frame = 0
  · obtain ⟨fst', r⟩ := hFalse hZero
    obtain ⟨fuel, e⟩ := r.reaches
    exact
      ⟨fst', ⟨fuel + 1, by simpa only [Flat.exec, hZero, ↓reduceIte] using e⟩, r.fresh, r.grows,
        r.post⟩
  · obtain ⟨fst', r⟩ := hTrue hZero
    obtain ⟨fuel, e⟩ := r.reaches
    exact
      ⟨fst', ⟨fuel + 1, by simpa only [Flat.exec, hZero, ↓reduceIte] using e⟩, r.fresh, r.grows,
        r.post⟩

end FreshPhaseRules

/-- Wraps `atomOperand_word` directly as a `FreshPhase`. -/
public theorem FreshPhase.of_atomOperand {res : Flat.Stmt × Flat.Operand} {atom : Atom}
    (inv : Inv run scope a st fst) (lowered : atomOperand scope atom a = .ok (res, b)) :
    ∀ {s : Scalar} {n : Nat},
      atom.eval width st.cells = some (.scalar s n) →
        FreshPhase run.flat a b res.1 fst fun fst' =>
          res.2.eval fst'.frame = BitVec.ofNat width.bits (s.word width n) := by
  intro s n value
  obtain ⟨fuel, fst', hStep⟩ :=
    atomOperand_word ⟨run, scope, a, st, fst, res.1, res.2, b, s, n⟩ inv lowered value
  exact ⟨fst', ⟨fuel, hStep.1⟩, hStep.2.1, grows_atomOperand scope atom a res b lowered, hStep.2.2⟩

/-- Prepends a fresh-temporary `FreshPhase` prefix before a `Finish`-producing continuation,
automatically threading `Prefix`, `DestOk.keep`, `Finish.after`, and `exec_seq_normal`. -/
public theorem FreshPhase.then_finish {preCode bodyCode : Flat.Stmt}
    {P : Flat.State width.bits → Prop} (inv : Inv run scope a st fst)
    (hDest : ∀ t, ty = some t → DestOk run scope a fst t dest)
    (hPre : FreshPhase run.flat a b preCode fst P)
    (hBody :
      ∀ fst₁,
        OnlyFresh a fst fst₁ →
          P fst₁ →
          Inv run scope b st fst₁ →
          (∀ t, ty = some t → DestOk run scope b fst₁ t dest) →
          ∃ fuel, Finish run scope b ty dest fst₁ out (Flat.exec run.flat fuel bodyCode fst₁)) :
    ∃ fuel,
      Finish run scope a ty dest fst out (Flat.exec run.flat fuel (.seq preCode bodyCode) fst) := by
  obtain ⟨fst₁, r₁⟩ := hPre
  have hKeep := fun t ht => (hDest t ht).keep (r₁.fresh.keeps (ty := none)) r₁.grows
  obtain ⟨fuel₂, hFin⟩ :=
    hBody fst₁ r₁.fresh r₁.post ((r₁.fresh.inv inv).realloc (inv.allocated.grow r₁.grows))
      (fun t ht => (hKeep t ht).1)
  obtain ⟨fuel₁, e₁⟩ := r₁.reaches
  refine ⟨max fuel₁ fuel₂ + 1, ?_⟩
  rw [exec_seq_normal
      ⟨⟨run.flat, preCode, fst⟩, bodyCode, fuel₁, fuel₂, fst₁,
        Flat.exec run.flat fuel₂ bodyCode fst₁⟩
      e₁ rfl hFin.fueled]
  exact hFin.after ⟨r₁.fresh.keeps, r₁.grows, inv.allocated, fun t ht => (hKeep t ht).2⟩

/-- Runs a sub-expression via `ExpSim` after a leading `.tick 1` and a fresh-temporary `FreshPhase`
prefix, discharging `Prefix`, `Inv`, `DestOk`, and `Finish.after` in one step. -/
public theorem FreshPhase.of_subExp {e : Exp} {low : Lowered} {chk : Checked} (sim : ExpSim width e)
    (hInv : Inv run low.scope a st fst)
    (hDest : ∀ t, chk.ty = some t → DestOk run low.scope a fst t low.dest) :
    ∀ {preCode : Flat.Stmt} {P : Flat.State width.bits → Prop},
      FreshPhase run.flat a low.before preCode { fst with cost := fst.cost + 1 } P →
        (∀ fst₁,
          OnlyFresh a { fst with cost := fst.cost + 1 } fst₁ →
            P fst₁ →
            Inv run low.scope low.before st.tick fst₁ →
            (∀ t, chk.ty = some t → DestOk run low.scope low.before fst₁ t low.dest) →
            Before run low chk e st.tick fst₁ ∧ e.eval run.core st.tick = some out) →
        ∃ fuel,
          Finish run low.scope a chk.ty low.dest fst out
            (Flat.exec run.flat fuel (.seq (.tick 1) (.seq preCode low.code)) fst) := by
  intro preCode P hPre hBody
  have hDestTick :
    ∀ t, chk.ty = some t → DestOk run low.scope a { fst with cost := fst.cost + 1 } t low.dest :=
    fun t ht => ((hDest t ht).keep (Keeps.tick (ty := none)) (Alloc.Grows.refl a)).1
  obtain ⟨fuel, hFin⟩ :=
    hPre.then_finish hInv.tick hDestTick fun fst₁ hFresh hP hInv₁ hDest₁ =>
      let ⟨hBef, hEval⟩ := hBody fst₁ hFresh hP hInv₁ hDest₁
      sim run low chk st.tick fst₁ out hBef hEval
  refine ⟨fuel + 2, ?_⟩
  rw [exec_tick,
    exec_more (input := ⟨run.flat, .seq preCode low.code, { fst with cost := fst.cost + 1 }⟩) rfl
      hFin.fueled (Nat.le_succ fuel)]
  exact hFin.restart rfl rfl

end Millipede.Lower.Sim
