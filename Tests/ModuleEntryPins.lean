module

public import Millipede.Object.Module
meta import Millipede.Object.Module

@[expose] public section

/-!
# Tests for the check of an export's entry map

An x64 module compile refuses a module when the entry map of one of its exports with at most six
argument words past the fixed ones holds a pair that is not a pin, that is, a pair that does not
take argument word `i`, below the number of those words, to the location of C's argument register
`i`. The check refuses a pair whose word is the number of words or beyond, a pair at another
argument register and a slot kept in itself, and it asks nothing of a function with seven argument
words.
-/

namespace Millipede.Tests.ModuleEntryPins

open Millipede

/-- The number `k` of preserved register locations of the x64 target under the default options. -/
def k : Nat := Compile.x64K {}

/-- A signature whose entry map is `entry`. -/
def sigOf (entry : List (Nat × Nat)) : Mod.Sig := { (default : Mod.Sig) with entry }

/-- The location of argument register `i`. -/
def arg (i : Nat) : Nat := k + Compile.x64Args.getD i 0

-- The check passes pins and an empty map, refuses a word beyond the count, another register and a
-- slot kept in itself, and asks nothing of seven words.
/-- info: [true, true, false, false, false, true] -/
#guard_msgs in
#eval [Mod.entryPins k 2 (sigOf [(Flat.FR, arg 0), (Flat.FR + 1, arg 1)]),
  Mod.entryPins k 0 (sigOf []),
  Mod.entryPins k 1 (sigOf [(Flat.FR, arg 0), (Flat.FR + 1, arg 1)]),
  Mod.entryPins k 2 (sigOf [(Flat.FR, arg 1)]),
  Mod.entryPins k 2 (sigOf [(Flat.FR, Flat.FR)]),
  Mod.entryPins k 7 (sigOf [(Flat.FR, Flat.FR)])]

end Millipede.Tests.ModuleEntryPins
