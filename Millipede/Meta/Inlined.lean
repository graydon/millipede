module

public import Millipede.Meta.Unit
public meta import Millipede.Meta.Unit
public meta import Millipede.Compile.Inline

/-!
# The calls left after inlining

`#mp_inlined` shows, for each of the current module's functions, the functions its body calls
and those it still calls once the inliner has substituted the `inline` bodies it sees, as the
compile of the module for the default target sees them: the bodies the module's imports publish
and those of the module's earlier functions marked `inline`. It shows how a module is compiled,
so a test can check that a call is substituted without linking an object.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command

/-- `#mp_inlined` shows each function of the current module with its callees before and after
inlining. -/
syntax (name := mpInlined) "#mp_inlined" : command

@[command_elab mpInlined]
def elabMpInlined : CommandElab := fun stx => do
  let m ← liftCoreM currentModule
  let imports ←
    match importDecls (← getEnv) defaultTarget m with
    | .ok decls =>
      pure decls
    | .error msg =>
      throwErrorAt stx "the module is refused: {msg}"
  let lines :=
    (m.fns.zip (Inline.module imports m).fns).map fun (f, g) =>
      m!"{f.name}: {f.body.callees} before inlining, {g.body.callees} after"
  logInfoAt stx (MessageData.joinSep lines "\n")

end Millipede.Meta
