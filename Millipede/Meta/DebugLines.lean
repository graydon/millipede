module

public import Lean
public import Millipede.Meta.ANF
public meta import Millipede.Meta.ANF

@[expose] public meta section

/-!
# Source lines of `mp def`s

A debug line table maps code to source lines. `mp def` records two kinds of line for it: the line
of the command, which is the function's declaration range, and the line of each node of the body.
The nodes are those of the Core term `f.exp` in pre-order, which is the order in which the
elaborator emits them from the A-normal form, so node `k` of `f.exp` has line `k` of the list that
`nodeLinesExt` holds for `f`. A node's line is that of its syntax, and 0 for a node that the
elaborator adds, such as the binding of a temporary.

`debug_lines% [f, g]` is the list of each named function's full name, the line of its `mp def`
command and the lines of the nodes of its body, as a `List Millipede.Debug.FnLines`.
-/

namespace Millipede.Meta

open Lean Elab Term

/-- The node lines of each `mp def`, by its full name, saved when its term is emitted. -/
initialize nodeLinesExt : SimplePersistentEnvExtension (Name × Array Nat) (NameMap (Array Nat)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, a) => m.insert n a
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, v) => m.insert n v) m) {}
  }

/-- The syntax of a node of an `AExp`, which only nodes that come from a statement or an
expression of the source have, and `.missing` for the others. The elaborator adds nodes without
syntax, such as the bindings of temporaries, whose code starts where the code of a node of the
source starts or continues the code of the node before. -/
def AExp.lineRef : AExp → Syntax
  | .let_ _ r .. | .ite r .. | .match_ r .. | .extMut r .. | .read r .. | .assign r .. | .case r ..
  | .put r .. | .take r .. | .borrow r .. | .borrow2 r .. | .callRef r .. | .guard r _
  | .loop r .. => r
  | _ => .missing

/-- The direct subterms of a node, in the order in which `emit` emits them. -/
def AExp.children : AExp → List AExp
  | .let_ _ _ _ e₁ e₂ | .ite _ _ e₁ e₂ | .match_ _ _ _ _ _ e₁ _ e₂ | .case _ _ _ _ _ _ _ _ e₁ _ e₂
  | .borrow _ _ _ _ _ _ e₁ _ _ e₂ | .borrow2 _ _ _ _ _ _ _ e₁ _ _ e₂ => [e₁, e₂]
  | .loop _ _ _ _ _ _ _ c b _ k => [c, b, k]
  | .extMut _ _ _ _ k | .assign _ _ _ _ k | .put _ _ _ _ k | .take _ _ _ _ _ _ k
  | .callRef _ _ _ _ k => [k]
  | _ => []

/-- The line of each node of `e` in pre-order, or 0 for a node without syntax. -/
partial def AExp.nodeLines (fm : FileMap) (e : AExp) : Array Nat :=
  let line := match e.lineRef.getPos? with
    | some p => (fm.toPosition p).line
    | none => 0
  e.children.foldl (fun acc c => acc ++ c.nodeLines fm) #[line]

/-- Records the node lines of the body `body` of the `mp def` named `declName`. -/
def recordNodeLines (declName : Name) (body : AExp) : TermElabM Unit := do
  modifyEnv (nodeLinesExt.addEntry · (declName, body.nodeLines (← getFileMap)))

/-- `debug_lines% [f, …]`: for each named `mp def`, its full name, the line of its command and the
lines of the nodes of its body, as a `List Millipede.Debug.FnLines`. -/
syntax (name := debugLines) "debug_lines% " "[" ident,* "]" : term

@[term_elab debugLines] def elabDebugLines : TermElab := fun stx _ => do
  let ids := stx[2].getSepArgs
  let mut out : Array Term := #[]
  for id in ids do
    let n ← realizeGlobalConstNoOverload id
    let some r ← findDeclarationRanges? n
      | throwErrorAt id "`{n}` has no recorded source range"
    let nodes := (((nodeLinesExt.getState (← getEnv)).find? n).getD #[]).toList
    out := out.push (← `(⟨$(quote n.toString), $(quote r.range.pos.line), $(quote nodes)⟩))
  elabTerm (← `(([$out,*] : List $(mkIdent `Millipede.Debug.FnLines)))) none

end Millipede.Meta
