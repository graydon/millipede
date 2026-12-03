module

public import Millipede.Top.Modules
public import Tests.Sep.Modular
meta import Millipede.Top.Modules
meta import Tests.Sep.Modular

@[expose] public section

/-!
# Tests for the check of an export's entry map

An x64 module compile refuses a module when the entry map of one of its exports with at most six
argument words past the fixed ones holds a pair that is not a pin, that is, a pair that does not
take argument word `i`, below the number of those words, to the location of C's argument register
`i`. The program of Tests/Sep/C.lean compiles module by module, and its function `A.sum2` has a
nonempty entry map, every pair of which is a pin. A target whose check expects the argument
registers one location higher refuses the same modules with the check's message, so a compile
that dropped the check would be caught. The check itself refuses a pair whose word is the number
of words or beyond, a pair at another argument register and a slot kept in itself, and it asks
nothing of a function with seven argument words.
-/

namespace Millipede.Tests.ModuleEntryPins

open Millipede

/-- The modules of Tests/Sep/C.lean. -/
def srcs : List Mod.Src :=
  match Compile.lowerAt Sep.C.prog with
  | .ok l => match Mod.split Sep.Modular.modOfName "top" "program" ⟨"", "", [], []⟩ l (Mod.coreDefs Sep.C.prog) with
    | .ok srcs => srcs
    | .error _ => []
  | .error _ => []

/-- The x64 target under the default options. -/
def target : Mod.Tgt := Mod.x64Tgt {}

/-- The number `k` of preserved register locations of `target`. -/
def k : Nat := Compile.x64K {}

/-- Each export of the compiled modules with its argument words past the fixed ones, its entry map
and whether `entryPins` passes it. -/
def pins (T : Mod.Tgt) : Except String (List (String × Nat × List (Nat × Nat) × Bool)) := do
  let outs ← Mod.compileAll T {} srcs
  pure <| (srcs.zip outs).flatMap fun (s, out) =>
    out.exports.zipIdx.map fun (sg, j) =>
      let q := s.words.getD j 0 - Flat.FR
      (sg.name, q, sg.entry, Mod.entryPins k q sg)

-- Every export passes, and `A.sum2` pins its two argument words.
/-- info: (true, some (2, true, true)) -/
#guard_msgs in
#eval match pins target with
  | .ok l => (l.all fun (x : String × Nat × List (Nat × Nat) × Bool) => x.2.2.2,
      (l.find? fun (x : String × Nat × List (Nat × Nat) × Bool) => x.1 == "Millipede.Tests.Sep.A.sum2").map
        fun (x : String × Nat × List (Nat × Nat) × Bool) => (x.2.1, !x.2.2.1.isEmpty, x.2.2.2))
  | .error _ => (false, none)

-- A target that expects each argument register one location higher refuses the modules.
/-- info: true -/
#guard_msgs in
#eval match Mod.compileAll { target with entryPinsOk := Mod.entryPins (k + 1) } {} srcs with
  | .ok _ => false
  | .error e => (e.splitOn "C argument register at entry").length > 1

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
