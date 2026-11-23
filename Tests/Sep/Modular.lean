import Tests.Sep.C
import Millipede.Object.ModuleProof

/-!
# The compiler that compiles module by module, in process

`compileModular` checks that the program the modules make together renumbers the linearized
program before it compiles the modules. This file runs it on the program of Tests/Sep/C.lean,
with each function in the module named by its declaration's namespace, on both targets, and shows
that the check refuses a numbering that does not renumber the program.
-/

namespace Millipede.Tests.Sep.Modular

open Millipede

/-- The namespace of a table name, which serves as its module. -/
def modOfName (n : String) : String :=
  let parts := ((n.splitOn "#").headD n).splitOn "."
  ".".intercalate (parts.take (parts.length - 1))

/-- info: [true, true] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t =>
  (compileModular {} modOfName "top" [] C.prog t).toBool

/-- The linearized program and the program its modules make together, with the numbering. -/
def parts : Option (Lin.Prog × Lin.Prog × (Nat → Nat)) :=
  match Compile.lowerAt C.prog with
  | .error _ => none
  | .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l, Mod.canonNames l.tab.funs.toArray with
    | .ok srcs, .ok names =>
      let (Q, idx) := Mod.combined srcs
      let π := fun i => if i < l.tab.funs.length then idx.getD (names[i]?.getD "") 0
        else idx.getD Mod.entrySym 0
      some (Lin.linearizeTab l.tab l.memBytes, Q, π)
    | _, _ => none

/-- info: (true, false, false) -/
#guard_msgs in
#eval match parts with
  | some (P, Q, π) =>
    -- the numbering checks; numbering every function one higher, or swapping the first two, does not
    (Lin.Renum.check P Q π, Lin.Renum.check P Q (π · + 1),
      Lin.Renum.check P Q fun i => if i = 0 then π 1 else if i = 1 then π 0 else π i)
  | none => (false, true, true)

end Millipede.Tests.Sep.Modular
