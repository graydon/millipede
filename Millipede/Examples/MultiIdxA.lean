module

public import Millipede.Meta

/-!
# Indices, units and linearity across modules: the types

`MultiIdxA` defines a door whose state is a type index, units of time, and a linear token, with
the functions that make, change and use them. `MultiIdxB` and `MultiIdxC` use them through these
functions' declarations alone, where a door in the wrong state, a time in the wrong unit, and a
token dropped or used twice are refused as they are here. `scripts/test-multimodule.sh` builds
the three modules.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiIdx

open Millipede

/-- The states of a door. -/
public inductive DoorState where
  | opened
  | closed

/-- A door in a state, which changes only on an owned door. -/
public structure Door (state : DoorState) where
  handle : UInt64
  deriving Linear, Data

/-- A token, which is spent exactly once. -/
public structure Tok where
  serial : UInt64
  deriving Linear, Data

/-- The dimension of the units here. -/
public inductive Dim where
  | time

/-- Nanoseconds. -/
public abbrev ns : Measure Dim := ⟨.time, 1⟩
/-- Microseconds. -/
public abbrev us : Measure Dim := ⟨.time, 1000⟩

public mp def openDoor (h : UInt64) : Door .opened := ⟨h⟩

public mp def closeDoor (d : Door .opened) : Door .closed := do
  let ⟨h⟩ := d
  ⟨h⟩

public mp def finish (d : Door .closed) : UInt64 := do
  let ⟨h⟩ := d
  h

public mp def mint (n : UInt64) : Tok := ⟨n⟩

public mp def spend (t : Tok) : UInt64 := do
  let ⟨serial⟩ := t
  serial

public mp def usToNs (t : Q us) requires t.val.toNat ≤ 18446744073709551 : Q ns := Q.conv t

end Millipede.Examples.MultiIdx

mp unit
