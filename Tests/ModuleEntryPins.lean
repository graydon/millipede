module

public import Millipede.Object.Module
meta import Millipede.Object.Module

@[expose] public section

/-!
# Tests for the check of an export's entry map

An x64 module compile refuses a function whose entry map holds a pair outside the entry map that
its type gives (`Mod.x64Entry`), which takes argument word `i`, for the first six words, to the
location of C's argument register `i`. The check refuses a pair whose word is the number of words or
beyond, a pair at another argument register and a slot kept in itself, also for a function with
seven argument words.
-/

namespace Millipede.Tests.ModuleEntryPins

open Millipede

/-- The number `k` of preserved register locations of the x64 target under the default options. -/
def k : Nat := Compile.x64K {}

/-- Whether the entry map `entry` of a function with `q` argument words fits the one its type gives,
as `Mod.fitsSig` checks it. -/
def fits (q : Nat) (entry : List (Nat × Nat)) : Bool := entry.all ((Mod.x64Entry k q).contains ·)

/-- The location of argument register `i`. -/
def arg (i : Nat) : Nat := k + Compile.x64Args.getD i 0

-- The check passes pins and an empty map, and refuses a word beyond the count, another register and
-- a slot kept in itself, with seven words too.
/-- info: [true, true, false, false, false, false] -/
#guard_msgs in
#eval [fits 2 [(Flat.FR, arg 0), (Flat.FR + 1, arg 1)],
  fits 0 [],
  fits 1 [(Flat.FR, arg 0), (Flat.FR + 1, arg 1)],
  fits 2 [(Flat.FR, arg 1)],
  fits 2 [(Flat.FR, Flat.FR)],
  fits 7 [(Flat.FR, Flat.FR)]]

end Millipede.Tests.ModuleEntryPins
