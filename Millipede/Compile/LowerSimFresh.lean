module

public import Millipede.Compile.LowerSimInv
public import Millipede.Compile.LowerSimAlloc

/-!
# Shared lemmas of the simulation of lower

The simulation of a compound term runs its parts one after another, each lowered with a later
allocation state, and this file holds what every such proof uses. `M.bind_ok` and `M.pure_ok`
take a successful lowering step apart, and `exec_seq_normal`, `exec_seq_stop` and `exec_tick`
run a Flat sequence. `Inv.realloc` moves `Inv` to another allocation state whose `Allocated` part
holds, which `Allocated.grow` gives for a later state. `Inv.frame` says that `Inv` reads only the
cells' slots, so writing a fresh slot keeps it. `Keeps.weaken`, `Keeps.trans` and
`DestOk.keep` carry what a part leaves alone and where a destination is across a part that
writes no destination, and `Finish.after` puts a `Prefix`, code that keeps what it must, in front
of a term's code. `OnlyFresh` is code that changes only temporaries, such as the code
`atomOperand_word` runs for an atom. `Callees.mono` gives a part the callees of the whole.
-/

@[expose] public section

namespace Millipede.Lower

/-- A lowering step that is a `bind` succeeds exactly when its first step does and the rest
does from the state after it. -/
theorem M.bind_ok {α β : Type} {m : M α} {f : α → M β} {a a' : Alloc} {r : β} :
    (m >>= f) a = .ok (r, a') ↔ ∃ x a₁, m a = .ok (x, a₁) ∧ f x a₁ = .ok (r, a') := by
  simp only [bind, StateT.bind, Except.bind]
  split
  · simp_all
  · next v heq =>
    obtain ⟨x, a₁⟩ := v
    refine ⟨fun h => ⟨x, a₁, heq, h⟩, fun ⟨x', a', h1, h2⟩ => ?_⟩
    rw [heq] at h1; cases h1; exact h2

/-- A lowering step that is `pure` gives its value and keeps the allocation state. -/
theorem M.pure_ok {α : Type} {x r : α} {a a' : Alloc} :
    (pure x : M α) a = .ok (r, a') ↔ x = r ∧ a = a' := by
  simp [pure, StateT.pure, Except.pure]

/-- A fresh slot is the first free slot, and the next one becomes the first free. -/
theorem freshSlot_ok {a a' : Alloc} {n : Nat} :
    freshSlot a = .ok (n, a') ↔ n = a.nextSlot ∧ a' = { a with nextSlot := a.nextSlot + 1 } := by
  simp only [freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- A memory access of a number of bytes has that many bytes, and allocates nothing. -/
theorem accessOf_ok {a a' : Alloc} {count : Nat} {w : Flat.Width}
    (h : accessOf count a = .ok (w, a')) : w.bytes = count ∧ a' = a := by
  unfold accessOf at h
  split at h
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h; exact ⟨rfl, rfl⟩)
    | simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
        Except.map] at h

end Millipede.Lower

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A checking step that is a `bind` succeeds exactly when both of its steps do. -/
theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} :
    (x >>= f) = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp [bind, Except.bind]

/-! ## Running Flat sequences -/

/-- A sequence whose first statement falls through runs its second from the state after it. -/
theorem exec_seq_normal {width : Nat} {ctx : Flat.Ctx width} {fuel₁ fuel₂ : Nat}
    {first second : Flat.Stmt} {st mid : Flat.State width} {out : Flat.Outcome width}
    (h₁ : Flat.exec ctx fuel₁ first st = .normal mid)
    (h₂ : Flat.exec ctx fuel₂ second mid = out) (fueled : out ≠ .outOfFuel) :
    Flat.exec ctx (max fuel₁ fuel₂ + 1) (.seq first second) st = out := by
  have e₁ : Flat.exec ctx (max fuel₁ fuel₂) first st = .normal mid := by
    rw [← Nat.add_sub_cancel' (Nat.le_max_left fuel₁ fuel₂),
      Flat.exec_fuel_mono _ _ _ _ _ (by rw [h₁]; simp)]
    exact h₁
  have e₂ : Flat.exec ctx (max fuel₁ fuel₂) second mid = out := by
    rw [← Nat.add_sub_cancel' (Nat.le_max_right fuel₁ fuel₂),
      Flat.exec_fuel_mono _ _ _ _ _ (by rw [h₂]; exact fueled)]
    exact h₂
  simp only [Flat.exec, e₁, e₂]

/-- A sequence whose first statement does not fall through ends as it does. -/
theorem exec_seq_stop {width : Nat} {ctx : Flat.Ctx width} {fuel : Nat}
    {first second : Flat.Stmt} {st : Flat.State width} {out : Flat.Outcome width}
    (h : Flat.exec ctx fuel first st = out) (stops : ∀ mid, out ≠ .normal mid) :
    Flat.exec ctx (fuel + 1) (.seq first second) st = out := by
  cases out with
  | normal mid => exact absurd rfl (stops mid)
  | _ => simp only [Flat.exec, h]

/-- A sequence that starts with `tick n` runs the rest from the state with `n` more cost. -/
theorem exec_tick {width : Nat} {ctx : Flat.Ctx width} {fuel n : Nat} {rest : Flat.Stmt}
    {st : Flat.State width} :
    Flat.exec ctx (fuel + 2) (.seq (.tick n) rest) st =
      Flat.exec ctx (fuel + 1) rest { st with cost := st.cost + n } := by
  simp only [Flat.exec, Flat.execSimple]

/-! ## Moving `Inv` -/

/-- `Allocated` holds of every later allocation state whose data-block top is within its size. -/
theorem Allocated.grow {width : Width} {run : Run width} {scope : Scope} {a b : Alloc}
    (h : Allocated run scope a) (grows : Alloc.Grows a b) : Allocated run scope b where
  slots n mem := ⟨Nat.lt_of_lt_of_le (h.slots n mem).1 grows.slots, (h.slots n mem).2⟩
  hidden n mem := Nat.lt_of_lt_of_le (h.hidden n mem) grows.slots
  data v mem off home := Nat.le_trans (h.data v mem off home) grows.top
  top := grows.fit h.top

/-- `Inv` holds at another allocation state whose `Allocated` part holds, because no other part
of it reads the allocation state. -/
theorem Inv.realloc {width : Width} {run : Run width} {scope : Scope} {a b : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope a st fst)
    (allocated : Allocated run scope b) : Inv run scope b st fst :=
  { inv with allocated }

/-- Counting a Core step and charging Flat cost keep `Inv`, which mentions neither. -/
theorem Inv.tick {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) (n : Nat) :
    Inv run scope alloc st.tick { fst with cost := fst.cost + n } :=
  { inv with }

/-- Whether a cell holds a value depends only on the cell's slots and on memory. -/
theorem Holds.congr {width : Width} {homeOf : Path → Option PathHome}
    {fst fst' : Flat.State width.bits} {cell : Cell} {v : Val}
    (h : Holds width homeOf fst cell v) (slots : ∀ n ∈ cell.slots, fst'.frame.slots n =
      fst.frame.slots n) (mem : fst'.mem = fst.mem) : Holds width homeOf fst' cell v := by
  unfold Holds at h ⊢
  unfold Cell.slots at slots
  split at h
  · exact h
  · next n place => simp only [place, List.mem_singleton, forall_eq] at slots; rw [slots]; exact h
  · next n place =>
    simp only [place, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at slots
    split at h
    · obtain ⟨home, count, a, b, c, d, e, f, g⟩ := h
      exact ⟨home, count, a, b, c, d, e, slots.1 ▸ f, slots.2 ▸ g⟩
    · exact h
  · rw [mem]; exact h

/-- `Inv` reads only the slots of the cells and the hidden pointer, the memory, the world and the
data block's address of the Flat state, so a state that agrees with it on those keeps it. -/
theorem Inv.frame {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst fst' : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    (slots : ∀ n, (n ∈ (cellsOf run scope).flatMap Cell.slots ∨ n ∈ hiddenSlots scope) →
      fst'.frame.slots n = fst.frame.slots n)
    (mem : fst'.mem = fst.mem) (world : fst'.world = fst.world)
    (dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr) : Inv run scope alloc st fst' where
  runOk := inv.runOk
  scopeWidth := inv.scopeWidth
  cells := ⟨inv.cells.1, fun i cell v hc hv =>
    (inv.cells.2 i cell v hc hv).congr
      (fun n mem => slots n (.inl (List.mem_flatMap.2 ⟨cell, List.mem_of_getElem? hc, mem⟩)))
      mem⟩
  slots := inv.slots
  allocated := inv.allocated
  apart := inv.apart
  spans := mem ▸ inv.spans
  hiddenBuf := mem ▸ inv.hiddenBuf
  dataAddr := dataAddr ▸ inv.dataAddr
  regions := mem ▸ inv.regions
  untouched := mem ▸ inv.untouched
  world := world ▸ inv.world
  hidden n h := (slots n (.inr h)).trans (inv.hidden n h)
  refsDown := inv.refsDown

/-! ## What a part leaves alone -/

/-- What a part that writes no destination leaves alone, it leaves alone for any destination and
type. -/
theorem Keeps.weaken {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty ty' : Option Ty} {dest : Dest} {fst₀ fst : Flat.State width.bits}
    (h : Keeps run scope alloc ty' .none fst₀ fst) : Keeps run scope alloc ty dest fst₀ fst where
  slots n below cells _ := h.slots n below cells (by simp [destWrites])
  bytes a lo hi cells _ := h.bytes a lo hi cells (by simp [destCell])

/-- The slot that holds a destination's address, when it is in memory. -/
def destReads : Dest → List Nat
  | .mem a _ => [a]
  | _ => []

/-- What a term leaves alone from one state it leaves alone from another with the same frame and
memory, such as the state before its tick. -/
theorem Keeps.restart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {fst₀ fst₀' fst : Flat.State width.bits}
    (h : Keeps run scope alloc ty dest fst₀' fst) (frame : fst₀'.frame = fst₀.frame)
    (mem : fst₀'.mem = fst₀.mem) : Keeps run scope alloc ty dest fst₀ fst := by
  obtain ⟨frame₀, mem₀, world₀, cost₀⟩ := fst₀
  obtain ⟨frame₀', mem₀', world₀', cost₀'⟩ := fst₀'
  simp only at frame mem
  subst frame mem
  exact ⟨h.slots, h.bytes⟩

/-- A destination's cell depends only on the slot that holds its address. -/
theorem destCell_congr {width : Nat} {fst fst' : Flat.State width} {ty : Ty} {dest : Dest}
    (slots : ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n) :
    destCell fst' ty dest = destCell fst ty dest := by
  cases dest <;> simp_all [destCell, destReads]

/-- What a part that writes no destination leaves alone, followed by what the rest leaves alone
from a later allocation state, is left alone by both, when the rest's destination keeps its
slots across the part. -/
theorem Keeps.trans {width : Width} {run : Run width} {scope : Scope} {a b : Alloc}
    {ty ty' : Option Ty} {dest : Dest} {fst₀ fst₁ fst₂ : Flat.State width.bits}
    (first : Keeps run scope a ty' .none fst₀ fst₁) (second : Keeps run scope b ty dest fst₁ fst₂)
    (grows : Alloc.Grows a b)
    (destKept : ∀ t, ty = some t → ∀ n ∈ destReads dest, fst₁.frame.slots n = fst₀.frame.slots n) :
    Keeps run scope a ty dest fst₀ fst₂ where
  slots n below cells notDest :=
    (second.slots n (Nat.lt_of_lt_of_le below grows.slots) cells notDest).trans
      (first.slots n below cells (by simp [destWrites]))
  bytes addr lo hi cells notDest :=
    (second.bytes addr lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left grows.top _)) cells
        (fun t cell ht hc => notDest t cell ht (by rw [← destCell_congr (destKept t ht)]; exact hc))).trans
      (first.bytes addr lo hi cells (by simp [destCell]))

/-- A finished term never ran out of fuel. -/
theorem Finish.fueled {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {target : Target} {fst₀ : Flat.State width.bits}
    {out : Core.Outcome} {o : Flat.Outcome width.bits}
    (h : Finish run scope alloc ty dest target fst₀ out o) : o ≠ .outOfFuel := by
  rintro rfl; exact h

/-- A term finishes from one state as from another with the same frame and memory, such as the
state before its tick. -/
theorem Finish.restart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {target : Target} {fst₀ fst₀' : Flat.State width.bits}
    {out : Core.Outcome} {o : Flat.Outcome width.bits}
    (h : Finish run scope alloc ty dest target fst₀' out o) (frame : fst₀'.frame = fst₀.frame)
    (mem : fst₀'.mem = fst₀.mem) : Finish run scope alloc ty dest target fst₀ out o := by
  match o, h with
  | .normal fst, ⟨keeps, rest⟩ => exact ⟨keeps.restart frame mem, rest⟩
  | .branch depth fst, ⟨keeps, rest⟩ => exact ⟨keeps.restart frame mem, rest⟩
  | .ret vals fst, h => exact h

/-- What a term's code that runs a prefix and then a part, from `fst₀` through `fst₁`, needs of
the prefix: it writes no destination and keeps what every term keeps, it was lowered from `a` and
the part from `b`, the cells lie in storage allocated before `a`, and when the term has a type the
prefix keeps the slot of its destination's address. This is proof-only evidence. -/
structure Prefix {width : Width} (run : Run width) (scope : Scope) (a b : Alloc)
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
theorem Finish.after {width : Width} {run : Run width} {scope : Scope} {a b : Alloc}
    {ty : Option Ty} {dest : Dest} {target : Target} {fst₀ fst₁ : Flat.State width.bits}
    {out : Core.Outcome} {o : Flat.Outcome width.bits}
    (h : Finish run scope b ty dest target fst₁ out o)
    (pre : Prefix run scope a b ty dest fst₀ fst₁) :
    Finish run scope a ty dest target fst₀ out o := by
  match o, h with
  | .normal fst, ⟨keeps, rest⟩ =>
    refine ⟨pre.keeps.trans keeps pre.grows pre.destKept, ?_⟩
    revert rest
    split
    · split
      · rintro ⟨some, inv, holds⟩; exact ⟨some, inv.realloc pre.allocated, holds⟩
      · rintro ⟨some, st', set, inv⟩; exact ⟨some, st', set, inv.realloc pre.allocated⟩
    · exact id
  | .branch depth fst, ⟨keeps, signal, inv⟩ =>
    exact ⟨pre.keeps.trans keeps pre.grows pre.destKept, signal, inv.realloc pre.allocated⟩
  | .ret vals fst, ⟨v, signal, returns, inv⟩ =>
    exact ⟨v, signal, returns, inv.realloc pre.allocated⟩

/-- A part that writes no destination and does not finish normally finishes as a term around it
that starts from the same state, and its Flat code does not fall through. -/
theorem Finish.stop {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty ty' : Option Ty} {dest : Dest} {target : Target} {fst₀ : Flat.State width.bits}
    {out : Core.Outcome} {o : Flat.Outcome width.bits}
    (h : Finish run scope alloc ty' .none .fresh fst₀ out o)
    (signal : ∀ v, out.signal ≠ .normal v) :
    Finish run scope alloc ty dest target fst₀ out o ∧ ∀ mid, o ≠ .normal mid := by
  match o, h with
  | .normal fst, ⟨_, rest⟩ =>
    revert rest
    cases sig : out.signal with
    | normal v => exact absurd sig (signal v)
    | _ => exact False.elim
  | .branch depth fst, ⟨keeps, sig, inv⟩ => exact ⟨⟨keeps.weaken, sig, inv⟩, nofun⟩
  | .ret vals fst, h => exact ⟨h, nofun⟩

/-- What a term of a type leaves alone it leaves alone as a term of a type that is the same
whenever the first is some type, such as the type of a conditional around it. -/
theorem Keeps.retype {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty ty' : Option Ty} {dest : Dest} {fst₀ fst : Flat.State width.bits}
    (h : Keeps run scope alloc ty dest fst₀ fst) (same : ∀ t, ty = some t → ty' = some t) :
    Keeps run scope alloc ty' dest fst₀ fst where
  slots := h.slots
  bytes a lo hi cells notDest := h.bytes a lo hi cells fun t cell ht =>
    notDest t cell (same t ht)

/-- A term of a type finishes as a term of a type that is the same whenever the first is some
type, such as the type of a conditional around it. -/
theorem Finish.retype {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty ty' : Option Ty} {dest : Dest} {target : Target} {fst₀ : Flat.State width.bits}
    {out : Core.Outcome} {o : Flat.Outcome width.bits}
    (h : Finish run scope alloc ty dest target fst₀ out o)
    (same : ∀ t, ty = some t → ty' = some t) :
    Finish run scope alloc ty' dest target fst₀ out o := by
  match o, h with
  | .normal fst, ⟨keeps, rest⟩ =>
    refine ⟨keeps.retype same, ?_⟩
    revert rest
    split
    · rintro ⟨⟨t, ht, unit⟩, rest⟩
      refine ⟨⟨t, same t ht, unit⟩, ?_⟩
      rw [same t ht]; rw [ht] at rest; exact rest
    · exact id
  | .branch depth fst, ⟨keeps, rest⟩ => exact ⟨keeps.retype same, rest⟩
  | .ret vals fst, h => exact h

/-! ## Destinations -/

/-- Nowhere is a destination for every value. -/
theorem DestOk.none {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {ty : Ty} : DestOk run scope alloc fst ty .none .fresh where
  below := by simp [destSlots]
  fits := rfl
  fresh _ := ⟨by simp [destSlots], by simp [destCell]⟩
  place _ h := nomatch h
  noRef _ h := nomatch h
  noWrap _ _ h := nomatch h

/-- A destination stays one across a part that writes no destination, lowered before it. Its
address slot holds a fresh temporary or a reference, which the part leaves alone. -/
theorem DestOk.keep {width : Width} {run : Run width} {scope : Scope} {a b : Alloc}
    {fst fst' : Flat.State width.bits} {ty : Ty} {ty' : Option Ty} {dest : Dest}
    {target : Target} (h : DestOk run scope a fst ty dest target)
    (keeps : Keeps run scope a ty' .none fst fst') (grows : Alloc.Grows a b) :
    DestOk run scope b fst' ty dest target ∧
      ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n := by
  -- the slot a destination's address is in was allocated before the part, and is a fresh
  -- temporary's or a reference's, so the part keeps it
  have kept : ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n := by
    intro n mem
    cases dest with
    | mem addr off =>
      simp only [destReads, List.mem_singleton] at mem
      rw [mem]
      refine keeps.slots addr (h.below addr (by simp [destSlots])).1 (fun c hc hn => ?_)
        (by simp [destWrites])
      cases target with
      | fresh => exact absurd hn ((h.fresh rfl).1 addr (by simp [destSlots]) c hc)
      | place path => exact .inl ((h.place path rfl).2 c hc hn)
    | _ => simp [destReads] at mem
  refine ⟨⟨fun n mem => ⟨Nat.lt_of_lt_of_le (h.below n mem).1 grows.slots, (h.below n mem).2⟩,
    h.fits, fun fresh => ?_, fun path place => ?_, h.noRef, fun a o hd pos => ?_⟩, kept⟩
  · rw [destCell_congr kept]
    obtain ⟨slots, cells⟩ := h.fresh fresh
    refine ⟨slots, fun cell hc s hs pos => ?_⟩
    obtain ⟨lo, hi, apart⟩ := cells cell hc s hs pos
    exact ⟨lo, Nat.le_trans hi (Nat.add_le_add_left grows.top _), apart⟩
  · have := h.place path place
    cases dest with
    | mem addr off =>
      dsimp only at this ⊢
      rw [kept addr (by simp [destReads])]; exact this
    | _ => exact this
  · subst hd
    rw [kept a (by simp [destReads])]; exact h.noWrap a o rfl pos

/-! ## Temporaries -/

/-- The state `fst'` differs from `fst` only in slots from `alloc.nextSlot` on, which hold the
temporaries of code lowered from `alloc`. This is proof-only evidence. -/
structure OnlyFresh {width : Nat} (alloc : Alloc) (fst fst' : Flat.State width) : Prop where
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

theorem OnlyFresh.refl {width : Nat} (alloc : Alloc) (fst : Flat.State width) :
    OnlyFresh alloc fst fst :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Writing a slot at or above the first free slot changes only temporaries. -/
theorem OnlyFresh.set {width : Nat} {alloc : Alloc} {fst : Flat.State width} {n : Nat}
    (above : alloc.nextSlot ≤ n) (value : Word width) :
    OnlyFresh alloc fst { fst with frame := fst.frame.set n value } :=
  ⟨fun m lt => by simp only [Flat.Frame.set]; rw [ite_eq_right_iff]; omega, rfl, rfl, rfl, rfl⟩

theorem OnlyFresh.trans {width : Nat} {alloc : Alloc} {fst₀ fst₁ fst₂ : Flat.State width}
    (first : OnlyFresh alloc fst₀ fst₁) (second : OnlyFresh alloc fst₁ fst₂) :
    OnlyFresh alloc fst₀ fst₂ :=
  ⟨fun n lt => (second.slots n lt).trans (first.slots n lt), second.dataAddr.trans first.dataAddr,
    second.mem.trans first.mem, second.world.trans first.world, second.cost.trans first.cost⟩

/-- Code that changes only temporaries keeps `Inv`, whose cells lie below the first free slot. -/
theorem OnlyFresh.inv {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst fst' : Flat.State width.bits} (h : OnlyFresh alloc fst fst')
    (inv : Inv run scope alloc st fst) : Inv run scope alloc st fst' :=
  inv.frame (fun n mem => h.slots n (by
      rcases mem with mem | mem
      · exact (inv.allocated.slots n mem).1
      · exact inv.allocated.hidden n mem))
    h.mem h.world h.dataAddr

/-- Code that changes only temporaries keeps what every term keeps. -/
theorem OnlyFresh.keeps {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {fst fst' : Flat.State width.bits} (h : OnlyFresh alloc fst fst') :
    Keeps run scope alloc ty .none fst fst' where
  slots n lt _ _ := h.slots n lt
  bytes _ _ _ _ _ := by rw [h.mem]

/-! ## Atoms -/

/-- The number a run of bytes holds little-endian is the number of the list of bytes read. -/
theorem readNat_eq_bytesToNat (mem : Memory) (addr count : Nat) :
    mem.readNat addr count = Layout.bytesToNat (mem.readBytes addr count) := by
  induction count generalizing addr with
  | zero => rfl
  | succ count ih =>
    have shift : mem.readBytes addr (count + 1) = mem.bytes addr :: mem.readBytes (addr + 1) count := by
      simp only [Memory.readBytes, List.range_succ_eq_map, List.map_cons, List.map_map,
        Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      omega
    have succ : mem.readNat addr (count + 1) =
        mem.readNat (addr + 1) count * 256 + (mem.bytes addr).toNat := by
      simp only [Memory.readNat, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
        Nat.add_zero]
      congr 2
      simp only [Nat.succ_eq_add_one, Nat.add_comm _ 1, Nat.add_assoc, Nat.add_left_comm addr 1]
    rw [shift, Layout.bytesToNat, succ, ih]
    omega

/-- The operand `atomOperand` gives a scalar atom holds the atom's number after the operand's
code runs, and the code changes only temporaries. A literal is an immediate, a variable in a slot
is its slot, and a variable in the data block is loaded from its bytes, which hold its number's
little-endian bytes. -/
theorem atomOperand_word {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {a : Atom} {code : Flat.Stmt} {op : Flat.Operand} {after : Alloc}
    (lowered : atomOperand scope a alloc = .ok ((code, op), after)) {s : Scalar} {n : Nat}
    (value : a.eval width st.cells = some (.scalar s n)) :
    ∃ fuel fst', Flat.exec run.flat fuel code fst = .normal fst' ∧ OnlyFresh alloc fst fst' ∧
      op.eval fst'.frame = BitVec.ofNat width.bits n := by
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨⟨srcCode, src, ty⟩, mid, srcOk, rest⟩ := lowered
  cases a with
  | unit => simp [Atom.eval] at value
  | lit ty' v =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at srcOk
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := srcOk
    simp only [M.pure_ok, Prod.mk.injEq] at rest
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := rest
    simp only [Atom.eval] at value
    split at value
    · simp only [Option.some.injEq, Val.scalar.injEq] at value
      obtain ⟨rfl, rfl⟩ := value
      exact ⟨1, fst, rfl, OnlyFresh.refl _ _, rfl⟩
    · simp at value
  | var idx =>
    simp only [Atom.eval] at value
    cases hv : scope.vars[idx]? with
    | none =>
      simp [atomSrc, varSrc, hv, refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        Functor.map, Except.map] at srcOk
    | some v =>
    -- the variable's cell holds its number
    have cell : (cellsOf run scope)[idx]? = some (varCell run.dataAddr v) := by
      simp only [cellsOf]
      rw [List.getElem?_append_left (by simp [(List.getElem?_eq_some_iff.1 hv).1]),
        List.getElem?_map, hv]
      rfl
    have holds := inv.cells.2 idx _ _ cell value
    simp only [atomSrc, varSrc, hv] at srcOk
    cases home : v.home with
    | none =>
      simp only [home, M.pure_ok, Prod.mk.injEq] at srcOk
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := srcOk
      simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
        Except.map] at rest
    | slot m =>
      cases hty : v.ty
      case slice e el =>
        -- a slice is a pair of slots, which is not a word
        simp only [home, hty, M.pure_ok, Prod.mk.injEq] at srcOk
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := srcOk
        simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
          Except.map] at rest
      -- otherwise the variable's slot holds the word of its number
      all_goals
        simp only [home, hty, M.pure_ok, Prod.mk.injEq] at srcOk
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := srcOk
        simp only [M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := rest
        simp only [varCell, home, hty, Holds] at holds
        obtain ⟨-, w, hw, slotEq⟩ := holds
        simp only [wordOf, Option.some.injEq, reduceCtorEq] at hw
      subst hw
      exact ⟨1, fst, rfl, OnlyFresh.refl _ _, by simp [Flat.Operand.eval, slotEq]⟩
    | frame off =>
      -- the variable's bytes are loaded through its address in a fresh slot
      simp only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at srcOk
      obtain ⟨t, a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := srcOk
      simp only [copy, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at rest
      obtain ⟨t', a₂, ⟨rfl, rfl⟩, load, a₃, loadOk, ⟨rfl, rfl⟩, rfl⟩ := rest
      obtain ⟨bytes, a₄, bytesOk, w, a₅, accessOk, rfl, rfl⟩ := loadOk
      obtain ⟨wBytes, rfl⟩ := accessOf_ok accessOk
      rw [inv.scopeWidth] at bytesOk
      have vc : varCell run.dataAddr v = ⟨v.ty, .mem (run.dataAddr + off), v.writable⟩ := by
        unfold varCell; rw [home]
      have spans := inv.spans _ (List.mem_of_getElem? cell)
        ⟨run.dataAddr + off, v.ty.size width, v.writable⟩ (by rw [vc]; rfl)
      rw [vc] at holds
      obtain ⟨enc, encOk, readOk⟩ := holds
      -- the variable is a scalar of the atom's type, whose bytes are its number's
      cases hty : v.ty with
      | scalar s' =>
        rw [hty] at encOk bytesOk spans
        simp only [wordBytes, M.pure_ok] at bytesOk
        obtain ⟨rfl, rfl⟩ := bytesOk
        simp only [Ty.encodeIn, Ty.encode] at encOk
        split at encOk
        · next same =>
          obtain ⟨rfl, small⟩ := same
          simp only [Option.some.injEq] at encOk
          subst encOk
          have size : Ty.size width (.scalar s') = s'.bytes width := rfl
          rw [size] at spans
          simp only at spans
          have pos : 0 < s'.bytes width := by
            cases s' <;> simp [Scalar.bytes, Width.bytes_pos]
          have addrLt : run.dataAddr + off < 2 ^ width.bits := by omega
          have readNat : fst.mem.readNat (run.dataAddr + off) (s'.bytes width) = n := by
            rw [readNat_eq_bytesToNat, ← Memory.natBytes_length n (s'.bytes width), readOk,
              Layout.bytesToNat_natBytes,
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Layout.scalar_size_le width s'))]
          refine ⟨2, _, ?_, (OnlyFresh.set (n := alloc.nextSlot) (Nat.le_refl _)
            (BitVec.ofNat width.bits (fst.frame.dataAddr + off))).trans
            (OnlyFresh.set (alloc := alloc) (n := alloc.nextSlot + 1) (by omega)
              (BitVec.ofNat width.bits n)), ?_⟩
          · simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set, ite_true,
              inv.dataAddr, wBytes, effectiveAddr, BitVec.ofNat_add_ofNat, Nat.add_zero,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt addrLt, loadWord, spans.2.1, readNat]
          · simp [Flat.Operand.eval, Flat.Frame.set]
        · simp at encOk
      | ref _ _ => simp [hty, Ty.encodeIn] at encOk
      | _ =>
        simp [hty, wordBytes, refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift,
          Functor.map, Except.map] at bytesOk

/-! ## Callees -/

/-- The calls of a part of a term are among the term's. This is proof-only evidence. -/
structure SitesWithin (part whole : Exp) : Prop where
  /-- the Millipede calls -/
  fns : ∀ x ∈ callSites part, x ∈ callSites whole
  /-- the C calls -/
  externs : ∀ x ∈ externSites part, x ∈ externSites whole
  /-- the system calls -/
  syscalls : ∀ x ∈ syscallSites part, x ∈ syscallSites whole

/-- A part of a term has the term's callees. -/
theorem Callees.mono {width : Width} {run : Run width} {e e' : Exp} (h : Callees run e)
    (within : SitesWithin e' e) : Callees run e' where
  fns sym sig mem := h.fns sym sig (within.fns _ mem)
  externs sym sig mem := h.externs sym sig (within.externs _ mem)
  syscalls number sig mem := h.syscalls number sig (within.syscalls _ mem)

end Millipede.Lower.Sim
