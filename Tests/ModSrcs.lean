module

public import Millipede.Meta.Emit
public import Millipede.Link.Headline
public import Tests.Sep.C
public import Examples.Httpd.Main
meta import Millipede.Meta.Emit
meta import Millipede.Link.Headline
meta import Tests.Sep.C
meta import Examples.Httpd.Main

@[expose] public section

/-!
# Module sources written by `#mp_mod_srcs`, and the proof that they fit together

The program of `Tests.Sep.C` reaches functions of the Lean modules `Tests.Sep.A`, `Tests.Sep.B`
and `Tests.Sep.C`, and the HTTP server of `Examples.Httpd` reaches functions of eleven modules.
`#mp_mod_srcs` declares one source per module and proves `Mod.Resolved` of them, from which
`LinkSrc.of_resolved` gives `LinkSrc`, and for `Tests.Sep.C` it proves the sources' functions built
(`Mod.Built`), which gives an export's result without padding a canonical type. The HTTP server
has a function whose types are not built, so it has no such proof. A plan list with an import from a later module fails the
check that the proof rests on.
-/

namespace Millipede.Tests.ModSrcs

open Millipede

/-- info: declared the sources of 3 modules of `Millipede.Tests.Sep.C.prog` and `Millipede.Tests.Sep.C.prog.modSrcs_resolved` and `Millipede.Tests.Sep.C.prog.modSrcs_built` -/
#guard_msgs in
#mp_mod_srcs Millipede.Tests.Sep.C.prog

/-- The three modules of `Tests.Sep.C`'s program fit together. -/
theorem sepC_linkSrc : LinkSrc Sep.C.prog.modSrcs := LinkSrc.of_resolved Sep.C.prog.modSrcs_resolved

/-- An own function of `Tests.Sep.C`'s modules whose result type has no padding has a canonical
result type, from the proof that the sources' functions are built. -/
theorem sepC_canon {m : ModSrc} (hm : m ∈ Sep.C.prog.modSrcs) {g : FnDef} (hg : m.own.get? g.name = some g)
    (hpad : g.ret.data.shape.padFree = true) : Data.Canonical g.ret.carrier :=
  Sep.C.prog.modSrcs_built.canon hm hg hpad

-- `A` comes first and imports nothing, `B` imports from `A`, and the program's module `C` comes
-- last, holds the root program and exports nothing. Each module records the declaration of each of
-- its functions and imports.
/-- info: [("Tests.Sep.A", 7, 0, 7, false), ("Tests.Sep.B", 1, 3, 4, false), ("Tests.Sep.C", 0, 6, 7, true)] -/
#guard_msgs in
#eval Sep.C.prog.modPlans.map fun pl => (pl.name, pl.exports.length, pl.imports.length, pl.decls.length, pl.isRoot)

-- `A` records the reference view of `sum2`, which `C` calls, and compiles alone; `sum2`'s slice
-- parameter lends the cells its length counts.
#guard Sep.C.prog.modSrcs.map (·.refs.map (·.name)) ==
  [["Millipede.Tests.Sep.A.sum2"], [], ["Millipede.Tests.Sep.C.cStep", "Millipede.Tests.Sep.A.sum2"]]
/-- info: Except.ok () -/
#guard_msgs in
#eval match Sep.C.prog.modSrcs with
  | a :: _ => (Mod.build {} a fun _ => none).map fun _ => ()
  | [] => .ok ()

-- The check behind the proof refuses the modules in the reverse order, where `B` imports from `A`
-- after it, and refuses a plan that imports one of its own functions.
#guard !Mod.plansOk 9 Sep.C.prog.modPlans.reverse
#guard !Mod.plansOk 9 (Sep.C.prog.modPlans.map fun pl => { pl with imports := pl.imports ++ pl.own })

/-- info: declared the sources of 11 modules of `Httpd.httpd` and `Httpd.httpd.modSrcs_resolved`; a function of the library has a type that is not built, so there is no `Httpd.httpd.modSrcs_built` -/
#guard_msgs in
#mp_mod_srcs Httpd.httpd

/-- The eleven modules of the HTTP server fit together. -/
theorem httpd_linkSrc : LinkSrc Httpd.httpd.modSrcs := LinkSrc.of_resolved Httpd.httpd.modSrcs_resolved

/-- info: ["Examples.Httpd.OutBuf", "Millipede.Lib.Slice", "Examples.Httpd.Decimal", "Examples.Httpd.InBuf",
  "Examples.Httpd.Bytes", "Examples.Httpd.Content", "Examples.Httpd.ReqLine", "Examples.Httpd.Response",
  "Examples.Httpd.Headers", "Examples.Httpd.Server", "Examples.Httpd.Main"] -/
#guard_msgs in
#eval Httpd.httpd.modPlans.map (·.name)


end Millipede.Tests.ModSrcs
