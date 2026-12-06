import Lean
import Millipede
import Millipede.Lib
import Millipede.Examples

/-!
Print the name of every unproved claim of the library, one per line after `STATEMENT `. A claim
is a definition in a module of `Millipede`, the Millipede library of arenas or the examples, whose name ends in `Statement` and whose type ends in
`Prop`. `scripts/audit.sh` compares the list with the open-claims files.
-/

open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut found : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let some moduleName := env.header.moduleNames[moduleIdx.toNat]? | continue
    unless (`Millipede).isPrefixOf moduleName do continue
    let .defnInfo defn := info | continue
    let .str _ last := name | continue
    unless last.endsWith "Statement" do continue
    let isClaim ← liftTermElabM <| forallTelescopeReducing defn.type fun _ body => pure body.isProp
    if isClaim then found := found.push name
  for name in found.qsort (·.toString < ·.toString) do
    logInfo m!"STATEMENT {name}"
