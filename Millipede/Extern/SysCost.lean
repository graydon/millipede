module

public import Millipede.Extern.Oracle

@[expose] public section

/-!
# The kernel's cost of a system call

The machine model does not run the operating system, so the work the kernel does for an extern
call is outside every model run. A `SysCost` declares, for each extern symbol, a bound on that work
as a function of the call's event, which holds the arguments, the bytes passed in, the result and
the bytes passed out. The bound may have any shape. A symbol whose kernel work has no declared bound
maps to `none`, and a program that calls it cannot take part in a claim that counts the kernel's
work. These bounds are trusted, and the ledger lists them.

`SysCost.std` is the table every target uses. `read` and `write` cost `sysBase` plus `sysByte` per
byte the call moves, and `exit` costs `exitBase`, because Millipede's memory is static, so the
process the kernel tears down has a size fixed by the image. A bound that depends on the
environment, such as the size of a file the call reads, would be read from the reply recorded in the
event, so the guarantee that counts it holds when the environment reports that bound truthfully.

## Theorem map

`SysCost.trace_append` and `SysCost.trace_mono` say how a trace's cost grows as events are
appended. `SysCost.trace_le` turns a per-event bound into a bound on a trace, and
`SysCost.std_event_le` gives the per-event bound of `std`.
-/

namespace Millipede

/-- The bytes an extern call moved, which are its result word capped at the bytes in its buffers.
For `read` this is the number of bytes read and for `write` the number written, an error result
counts every byte of the buffers, and a call without buffers, such as `exit`, moves none. -/
def Event.moved (e : Event) : Nat :=
  min e.result.toNat ((e.bytesIn.map List.length).sum + (e.bytesOut.map List.length).sum)

/-- Declared bounds on the kernel's work for each extern symbol, in machine instructions. This is
data, part of a cost model, and trusted. -/
structure SysCost where
  /-- the bound for an event of the symbol, or `none` when the kernel's work has no declared
  bound -/
  bound : String → Option (Event → Nat)
  /-- the bound written out for the ledger -/
  describe : String → String

instance : Repr SysCost := ⟨fun _ _ => "SysCost"⟩

namespace SysCost

/-- Whether the kernel's work for the symbol has a declared bound. -/
def Bounded (c : SysCost) (sym : String) : Bool := (c.bound sym).isSome

/-- The declared kernel cost of one event, where a symbol without a bound counts as `0`. -/
def event (c : SysCost) (e : Event) : Nat := ((c.bound e.sym).map (· e)).getD 0

/-- The declared kernel cost of a trace. -/
def trace (c : SysCost) (es : List Event) : Nat := (es.map c.event).sum

@[simp] theorem trace_nil (c : SysCost) : c.trace [] = 0 := rfl

@[simp] theorem trace_append (c : SysCost) (es fs : List Event) :
    c.trace (es ++ fs) = c.trace es + c.trace fs := by
  simp [trace]

/-- A trace's kernel cost is no more than that of any extension of it. -/
theorem trace_mono (c : SysCost) {es fs : List Event} (h : es <+: fs) : c.trace es ≤ c.trace fs := by
  obtain ⟨gs, rfl⟩ := h; simp

/-- When every event costs at most `a` plus `b` per byte moved, a trace costs at most `a` per
event plus `b` per byte moved. -/
theorem trace_le (c : SysCost) {a b : Nat} (h : ∀ e, c.event e ≤ a + b * e.moved) :
    ∀ es : List Event, c.trace es ≤ a * es.length + b * (es.map Event.moved).sum
  | [] => by simp
  | e :: es => by
    have := trace_le c h es
    have := h e
    simp only [trace, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.mul_add, Nat.mul_succ, Nat.mul_add]; omega

/-- The fixed part of the kernel's work for `read` and `write`, in instructions. Trusted. -/
def sysBase : Nat := 4000

/-- The kernel's work per byte moved by `read` and `write`, in instructions. Trusted. -/
def sysByte : Nat := 1

/-- The kernel's work for `exit`, in instructions. Trusted. -/
def exitBase : Nat := 4000

/-- The kernel's declared costs for the externs that the backends accept. -/
def std : SysCost where
  bound sym :=
    if sym = "read" ∨ sym = "write" then some fun e => sysBase + sysByte * e.moved
    else if sym = "exit" then some fun _ => exitBase
    else none
  describe sym :=
    if sym = "read" ∨ sym = "write" then s!"{sysBase} + {sysByte} per byte moved"
    else if sym = "exit" then s!"{exitBase}"
    else "unbounded"

/-- Every event costs at most `sysBase` plus `sysByte` per byte moved under `std`. -/
theorem std_event_le (e : Event) : std.event e ≤ sysBase + sysByte * e.moved := by
  simp only [event, std]
  split
  · simp
  · split <;> simp [exitBase, sysBase]

end SysCost

end Millipede
