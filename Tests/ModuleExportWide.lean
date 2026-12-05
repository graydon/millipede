module

public import Millipede.Meta.EmitMod
public import Millipede.Top.ModFrontL
public import Tests.Sep.Wide
meta import Millipede.Meta.EmitMod
meta import Millipede.Top.ModFrontL
meta import Tests.Sep.Wide

@[expose] public section

/-!
# Tests for the refusal of an export of more than six argument words

A call between modules passes at most six argument words in registers, so the module compile
refuses a module that exports a function of seven and names the export. The module of
Tests/Sep/Wide.lean exports `wide`, of seven words, and `narrow`, of six. The compile refuses the
module, and the front, which makes the check, accepts it when `wide` is not exported. The seeded
bugs move the limit of `Mod.exportWordsOk` to seven, which the first `#guard` catches, and to five,
which the second catches.
-/

#mp_emit_mod ".lake/test-emitmod/wide-units" for Tests.Sep.Wide

namespace Millipede.Tests.ModuleExportWide

open Millipede

/-- The module with `wide` not exported. -/
def narrowOnly : ModSrcI :=
  { Tests.Sep.Wide.modSrcI with
    members := Tests.Sep.Wide.modSrcI.members.map fun e =>
      if e.conv.decl.name == "Millipede.Tests.Sep.Wide.wide" then { e with exported := false } else e }

#guard match Mod.buildPart {} Tests.Sep.Wide.modSrcI (fun _ => none) with
  | .error msg => msg == "module Tests.Sep.Wide: export Millipede.Tests.Sep.Wide.wide takes 7 \
      argument words, above the six that a call between modules passes"
  | .ok _ => false

#guard (Mod.front {} narrowOnly).toBool
