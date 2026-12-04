module

public import Lean

@[expose] public meta section

/-!
# Source lines of `mp def`s

`debug_lines% [f, g]` is the list of each named function's full name with the line of its `mp def`
command, which the debug line table of a module object maps the function's first instruction to.
The line comes from the declaration range that `mp def` records.
-/

namespace Millipede.Meta

open Lean Elab Term

/-- `debug_lines% [f, …]`: the list of `(full name, line)` of the named `mp def`s. -/
syntax (name := debugLines) "debug_lines% " "[" ident,* "]" : term

@[term_elab debugLines] def elabDebugLines : TermElab := fun stx _ => do
  let ids := stx[2].getSepArgs
  let mut out : Array Term := #[]
  for id in ids do
    let n ← realizeGlobalConstNoOverload id
    let some r ← findDeclarationRanges? n
      | throwErrorAt id "`{n}` has no recorded source range"
    out := out.push (← `(($(quote n.toString), $(quote r.range.pos.line))))
  elabTerm (← `(([$out,*] : List (String × Nat)))) none

end Millipede.Meta
