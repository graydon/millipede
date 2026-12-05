module

public import Lean
public import Millipede.Meta.Contracts
public import Millipede.Meta.Program
public meta import Millipede.Meta.Contracts
public meta import Millipede.Meta.Program

@[expose] public meta section

/-!
# `mp prove`, one command for obligations, contracts and root invariants

`mp prove f.safe := …`, `mp prove f.spec := …`, `mp prove p.inv_init := …` and
`mp prove p.inv_step := …` dispatch on the target to the elaborators of obligations, contracts and
programs.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- The elaborator of `mp prove`. By the target it proves obligations `f.safe`, a contract
`f.spec` or a root invariant `p.inv_init` or `p.inv_step`. -/
@[command_elab mpProve] def elabMpProveCmd : CommandElab := fun stx => do
  match stx[3].getId.components.getLast? with
  | some `safe => elabMpProveSafe stx
  | some `spec =>
    elabMpProveSpec stx
    -- A program whose `step` this contract is gets `p.reach`.
    if let some (.fn f) ← liftTermElabM ((resolveEntry (mkIdentFrom stx[3]
        stx[3].getId.getPrefix)).run' 0) then
      liftTermElabM (withRef stx[3] (deriveReachAfter f.declName))
  | some `halt =>
    elabMpProveHalt stx
    if let some (.fn f) ← liftTermElabM ((resolveEntry (mkIdentFrom stx[3]
        stx[3].getId.getPrefix)).run' 0) then
      liftTermElabM (withRef stx[3] (deriveReachAfter f.declName))
  | some `inv_init | some `inv_step => elabMpProveInv stx
  | _ => throwErrorAt stx[3] "`mp prove` proves `f.safe`, `f.spec`, `f.halt`, `p.inv_init` or \
      `p.inv_step`"

end Millipede.Meta
