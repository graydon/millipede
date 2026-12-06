import Lean
import Millipede
import Millipede.Lib
import Millipede.Examples

/-!
Print the name of every unproved claim of the library, one per line after `STATEMENT `. A claim
is a definition in a module of `Millipede`, the Millipede library of arenas or the examples, whose
name ends in `Statement` and whose type, after its binders, is `Prop`. `scripts/audit.sh` runs this
file with `lean --run` and compares the list with the open-claims files. It reads the imported
environment with plain IO, so it holds no elaborator code.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Millipede }, { module := `Millipede.Lib },
    { module := `Millipede.Examples }] {}
  let mut found : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let some moduleName := env.header.moduleNames[moduleIdx.toNat]? | continue
    unless (`Millipede).isPrefixOf moduleName do continue
    let .defnInfo defn := info | continue
    let .str _ last := name | continue
    unless last.endsWith "Statement" do continue
    if defn.type.getForallBody.isProp then found := found.push name
  for name in found.qsort (·.toString < ·.toString) do
    IO.println s!"STATEMENT {name}"
