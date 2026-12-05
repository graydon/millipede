module

public import Tests.Sep.C
public import Millipede.Meta.EmitUnit
meta import Tests.Sep.C
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# `inline` across modules

The driver's entry for the program of Tests/Sep/C.lean lists the callees that the Core inliner
leaves called: each function that a function of another module calls and that is not declared
`inline`. `A.mix`, which B and C call, is on the list, and `A.keep`, declared `inline` and called
from C, is not. After the Core passes the program's table still holds `mix` and no longer holds
`keep`, whose body the inliner put into C's step. The seeded bug is an inliner that leaves no
callee called, as when every function counts as `inline`, and with it `mix` leaves the table too.
-/

namespace Millipede.Tests.Sep.Inline

open Millipede

/-- The driver's entry of the three-module program. -/
def entry : Entry := mp_entry% "sep" "three modules" C.prog

/-- info: ["Millipede.Tests.Sep.A.sum2", "Millipede.Tests.Sep.B.blend", "Millipede.Tests.Sep.A.mix",
  "Millipede.Tests.Sep.A.addN$5", "Millipede.Tests.Sep.A.twist", "Millipede.Tests.Sep.A.addN$3"] -/
#guard_msgs in
#eval entry.noInline

/-- The base names of the functions of the program's table after the Core passes on x64, with the
callees `nl` left called. -/
def namesWith (nl : List String) : List String :=
  match Compile.lowerAt ({ Opt.Config.all with noInline := nl }.optimize x64Linux.costModel x64Linux.frameModel
      C.prog) with
  | .ok l => l.tab.funs.map (siteBase ·.name)
  | .error _ => []

/-- Whether `mix` stays called and `keep` is inlined. -/
def crossesOnlyInline (nl : List String) : Bool :=
  (namesWith nl).contains "Millipede.Tests.Sep.A.mix" &&
    !(namesWith nl).contains "Millipede.Tests.Sep.A.keep"

#guard crossesOnlyInline entry.noInline

-- the seeded bug: no callee is left called, and `mix` is inlined into its callers
#guard !crossesOnlyInline []

/-! The driver runs the same passes before it splits the program into module units, so the units
call `mix` and hold no `keep`. Without the Core passes, the seeded bug of `Entry.lowered`, the
program's table holds `keep`. -/

/-- The base names of the functions of the driver's module units. -/
def unitNames : List String := entry.tableNames.map siteBase

#guard unitNames.contains "Millipede.Tests.Sep.A.mix" &&
  !unitNames.contains "Millipede.Tests.Sep.A.keep"

#guard match Compile.lowerAt C.prog with
  | .ok l => l.tab.funs.any (siteBase ·.name == "Millipede.Tests.Sep.A.keep")
  | .error _ => false

end Millipede.Tests.Sep.Inline
