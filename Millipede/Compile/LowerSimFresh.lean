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
writes no destination, and `Finish.after` puts a prefix that keeps what it must in front of a
term's code. `Callees.mono` gives a part the callees of the whole.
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

/-- A term's finish from the state after a prefix that writes no destination and leaves alone
what it must, lowered before the term, is the finish from the state before the prefix. -/
theorem Finish.after {width : Width} {run : Run width} {scope : Scope} {a b : Alloc}
    {ty ty' : Option Ty} {dest : Dest} {target : Target} {fst₀ fst₁ : Flat.State width.bits}
    {out : Core.Outcome} {o : Flat.Outcome width.bits}
    (h : Finish run scope b ty dest target fst₁ out o)
    (prefixKeeps : Keeps run scope a ty' .none fst₀ fst₁) (grows : Alloc.Grows a b)
    (allocated : Allocated run scope a)
    (destKept : ∀ t, ty = some t → ∀ n ∈ destReads dest, fst₁.frame.slots n = fst₀.frame.slots n) :
    Finish run scope a ty dest target fst₀ out o := by
  match o, h with
  | .normal fst, ⟨keeps, rest⟩ =>
    refine ⟨prefixKeeps.trans keeps grows destKept, ?_⟩
    revert rest
    split
    · split
      · rintro ⟨some, inv, holds⟩; exact ⟨some, inv.realloc allocated, holds⟩
      · rintro ⟨some, st', set, inv⟩; exact ⟨some, st', set, inv.realloc allocated⟩
    · exact id
  | .branch depth fst, ⟨keeps, signal, inv⟩ =>
    exact ⟨prefixKeeps.trans keeps grows destKept, signal, inv.realloc allocated⟩
  | .ret vals fst, ⟨v, signal, returns, inv⟩ => exact ⟨v, signal, returns, inv.realloc allocated⟩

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

/-! ## Destinations -/

/-- Nowhere is a destination for every value. -/
theorem DestOk.none {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {ty : Ty} : DestOk run scope alloc fst ty .none .fresh where
  below := by simp [destSlots]
  fits := rfl
  fresh _ := ⟨by simp [destSlots], by simp [destCell]⟩
  place _ h := nomatch h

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
      | place path => exact (h.place path rfl).2 c hc hn
    | _ => simp [destReads] at mem
  refine ⟨⟨fun n mem => ⟨Nat.lt_of_lt_of_le (h.below n mem).1 grows.slots, (h.below n mem).2⟩,
    h.fits, fun fresh => ?_, fun path place => ?_⟩, kept⟩
  · rw [destCell_congr kept]; exact h.fresh fresh
  · have := h.place path place
    cases dest with
    | mem addr off =>
      dsimp only at this ⊢
      rw [kept addr (by simp [destReads])]; exact this
    | _ => exact this

/-! ## Callees -/

/-- A term whose calls are among another's has the other's callees. -/
theorem Callees.mono {width : Width} {run : Run width} {e e' : Exp} (h : Callees run e)
    (fns : ∀ x ∈ callSites e', x ∈ callSites e) (externs : ∀ x ∈ externSites e', x ∈ externSites e)
    (syscalls : ∀ x ∈ syscallSites e', x ∈ syscallSites e) : Callees run e' where
  fns sym sig mem := h.fns sym sig (fns _ mem)
  externs sym sig mem := h.externs sym sig (externs _ mem)
  syscalls number sig mem := h.syscalls number sig (syscalls _ mem)

end Millipede.Lower.Sim
