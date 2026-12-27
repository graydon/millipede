module

public import Millipede.Core.Sem
public import Millipede.Core.Decl
public import Millipede.Core.Generic
public import Millipede.Compile.InlineShape

/-!
# The label check over Core

The label check refuses a function whose public results, public final values or public events
could depend on its secret arguments. It runs on the Core term of every function that names a
label, with labels of two kinds, public and secret: a label of the elaborator's lattice is secret
here when it is above the least label. It reads the labels of the function's parameters and
result, and the labels that the declaration of each function and extern it calls publishes, which
`LabelInfo` carries. `Millipede.Compile.LabelSound` proves that a function it accepts
noninterferes.

The check gives each cell of the store a label for its whole scope. A parameter's cell has the
parameter's label, a cell bound by `let` the label of its value, raised to secret when the body
assigns a secret to it, a loop's counter and a `match` arm's payload the label of the control path.
A cell that holds a reference or a slice has the label of the cell it points into, and only a
`let` binds one, of a borrow, a slice or a copy of another reference. A place goes through a
reference only by dereferencing it or by indexing a slice, so every write lands in a cell that
holds no reference.

A slice is cut only at public bounds, and every slice variable's length is public whatever its
elements' label. Any slice may pass to a slice parameter.

The label of a term's value joins the labels of what it reads and the label of the control path,
the program counter. A branch on a secret makes the program counter secret in its arms, where the
check refuses a write to a public cell and a call that reaches the world. A `break`, `continue` or
`return` under a secret program counter makes everything after it run under one too, and the
function's result secret. A function generic over label variables is checked at each
instantiation of them.
-/

namespace Millipede.LabelCheck

open Millipede.Core

/-- What the check knows of a cell of the store: its label tree and whether it holds a
reference or slice, whose label is then that of the target it points into. This is data. -/
public structure Cell where
  /-- the label tree of the value or target -/
  label : LabelTree
  /-- whether the cell holds a reference or a slice -/
  ref : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Why a check fails: a cell, by de Bruijn index, and field path within it that must reach
`need`, which the `let` that binds it raises and checks again, or a refusal with its reason. -/
public inductive Fail where
  /-- the cell with this index, at field path `sel`, must be at least `need` -/
  | raise (idx : Nat) (sel : List Nat) (need : LabelTree)
  /-- a refusal -/
  | refuse (reason : String)
  deriving Repr, Inhabited

/-- What a check gives. -/
public abbrev Result (α : Type) :=
  Except Fail α

/-- Refuse with `reason`. -/
@[expose] public def refuse {α : Type} (reason : String) : Result α :=
  .error (.refuse reason)

/-- A failure as the scope outside one more binder sees it: a cell the binder binds can no longer
be raised. -/
@[expose] public def unbind {α : Type} : Result α → Result α
  | .error (.raise 0 _ _) => refuse "a variable would need a secret label that it cannot take"
  | .error (.raise (idx + 1) sel need) => .error (.raise idx sel need)
  | r => r

/-! ## Atoms and places -/

/-- The label of an atom's value: a literal is public, and a variable that holds a reference has
no value an operation may use. -/
@[expose] public def atomLabel (cells : List Cell) : Atom → Result LabelTree
  | .var idx =>
    match cells[idx]? with
    | some cell => if cell.ref then refuse "a reference is used as a value" else .ok cell.label
    | none => refuse "a variable is out of scope"
  | .lit .. | .unit => .ok (.leaf false)

/-- The label of the target a reference or slice variable points into. -/
@[expose] public def refLabel (cells : List Cell) (idx : Nat) : Result LabelTree :=
  match cells[idx]? with
  | some cell => if cell.ref then .ok cell.label else refuse "a variable is not a reference"
  | none => refuse "a variable is out of scope"

/-- The labels of a place, which is data: the label tree of the place within its cell, the join
of the labels of the indices that choose it within the cell, and the variable and field path it
starts from, whose `let` may raise the cell's label, or the `let` of the variable it borrows when
it is a reference. -/
public structure PlaceLabel where
  /-- the label tree of the place -/
  tree : LabelTree
  /-- the join of the labels of the indices -/
  index : Bool
  /-- the variable the place starts from and the field path within it -/
  direct : Option (Nat × List Nat)

/-- The labels of a variable seen as the array a slice views: a slice variable lies in the cell
it points into, and any other variable is its own cell. -/
@[expose] public def viewLabel (cells : List Cell) (idx : Nat) : Result PlaceLabel :=
  match cells[idx]? with
  | some cell => .ok ⟨cell.label, false, some (idx, [])⟩
  | none => refuse "a variable is out of scope"

/-- The labels of a place. A place starts from a variable that holds no reference, dereferences a
reference variable, or indexes a slice variable. -/
@[expose] public def placeLabel (cells : List Cell) : Place → Result PlaceLabel
  | .var idx =>
    match cells[idx]? with
    | some cell =>
      if cell.ref then refuse "a reference is used as a place"
      else .ok ⟨cell.label, false, some (idx, [])⟩
    | none => refuse "a variable is out of scope"
  | .field base k => do
    let l ← placeLabel cells base
    return ⟨l.tree.field k, l.index, l.direct.map fun (idx, sel) => (idx, sel ++ [k])⟩
  | .index base i => do
    let index ← atomLabel cells i
    let view ←
      match base with
      | .var idx =>
        viewLabel cells idx
      | _ =>
        placeLabel cells base
    match view.tree with
    | .leaf _ => return { view with index := view.index || index.isSecret }
    | .node _ _ => refuse "an array or slice cannot have a per-field struct label"
  | .deref base =>
    match base with
    | .var idx => do
      return ⟨← refLabel cells idx, false, some (idx, [])⟩
    | _ => refuse "only a reference variable is dereferenced"

/-- The labels of a place seen as an array or a slice. -/
@[expose] public def viewPlace (cells : List Cell) (p : Place) : Result PlaceLabel :=
  match p with
  | .var idx => viewLabel cells idx
  | _ => placeLabel cells p

/-- Whether a place is a variable that holds a reference or a slice. -/
@[expose] public def isRefVar (cells : List Cell) : Place → Bool
  | .var idx =>
    match cells[idx]? with
    | some cell => cell.ref
    | none => false
  | _ => false

/-- Whether a type is a fixed-size array. -/
@[expose] public def _root_.Millipede.Core.Ty.isArr : Ty → Bool
  | .arr _ _ => true
  | _ => false

/-- Whether a type has a fixed, public length: an array, a reference to an array, or a slice. -/
@[expose] public def _root_.Millipede.Core.Ty.hasFixedLen : Ty → Bool
  | .arr _ _ | .ref _ (.arr _ _) | .slice _ _ => true
  | _ => false

/-- Whether the target cell of a by-reference parameter has a fixed, public length. -/
@[expose] public def _root_.Millipede.Core.Ty.targetHasFixedLen : Ty → Bool
  | .ref _ (.arr _ _) => true
  | _ => false

/-- The label of the length of a place seen as an array or a slice: public for a slice variable,
and otherwise its elements' label joined with the label of the indices that choose it. -/
@[expose] public def lenLabel (cells : List Cell) (p : Place) : Result Bool := do
  let l ← viewPlace cells p
  return (l.tree.isSecret && !isRefVar cells p) || l.index

/-- Whether `p` names a variable or dereference whose cell has a fixed, public length. -/
@[expose] public def placeFixedLen (cells : List Cell) (lens : List Bool) : Place → Bool
  | .var idx => lens.getD idx false
  | .deref (.var idx) =>
    match cells[idx]? with
    | some cell => cell.ref && lens.getD idx false
    | none => false
  | _ => false

/-- The label of the length of a place seen as an array or a slice, using `lens` to identify
cells with a fixed, public length. -/
@[expose] public def lenLabelLens (cells : List Cell) (lens : List Bool) (p : Place) :
    Result Bool := do
  let l ← viewPlace cells p
  return (l.tree.isSecret && !(placeFixedLen cells lens p || isRefVar cells p)) || l.index

/-- Whether a reference or slice bound by `let` has a fixed, public length. -/
@[expose] public def refBoundFixedLen (cells : List Cell) (lens : List Bool) : Exp → Bool
  | .borrow _ p => placeFixedLen cells lens p
  | .slice _ _ _ _ => true
  | .atom (.var idx) | .read (.var idx) => lens.getD idx false
  | _ => false

/-- The cell of a reference or slice that `bound` gives, when it is a borrow, a slice or a copy of
a reference variable, or none for any other term: the label of the target it points into, to which
the indices that choose its target flow, and the variable and field path whose `let` may raise the
label. A slice is cut only at public bounds. -/
@[expose] public def refBound (cells : List Cell) :
    Exp → Option (Result (Cell × Option (Nat × List Nat)))
  | .borrow _ p =>
    some do
      let l ← placeLabel cells p
      if l.index && !l.tree.allSecret then
        refuse "a public place is borrowed at a secret index"
      else
        return (⟨l.tree, true⟩, l.direct)
  | .slice _ p lo hi =>
    some do
      let l ← viewPlace cells p
      let bounds := (← atomLabel cells lo).isSecret || (← atomLabel cells hi).isSecret
      if bounds then
        refuse "a slice is cut at a secret bound"
      else
        match l.tree with
        | .node _ _ => refuse "a slice cannot have a per-field struct label"
        | .leaf _ =>
          if l.index && !l.tree.allSecret then
            refuse "a public array is sliced at a secret index"
          else
            return (⟨l.tree, true⟩, l.direct)
  | .atom (.var idx) =>
    match cells[idx]? with
    | some cell => if cell.ref then some (.ok (cell, some (idx, []))) else none
    | none => none
  | .read (.var idx) =>
    match cells[idx]? with
    | some cell => if cell.ref then some (.ok (cell, some (idx, []))) else none
    | none => none
  | _ => none

/-! ## Calls -/

/-- The label of a call's argument for a parameter of type `ty`: a reference or slice argument has
the label of the target it points into, and any other the label of its value. -/
@[expose] public def argLabel (cells : List Cell) (ty : Ty) (a : Atom) : Result LabelTree :=
  if ty.isByRef then
    match a with
    | .var idx => do
      let l ← refLabel cells idx
      match ty, l with
      | .slice _ _, .node _ _ => refuse "a slice cannot have a per-field struct label"
      | _, _ => return l
    | _ => refuse "a reference parameter is passed a literal"
  else atomLabel cells a

/-- The labels of a call's arguments, one for each parameter. -/
@[expose] public def argLabels (cells : List Cell) : List Ty → List Atom → Result (List LabelTree)
  | [], [] => .ok []
  | ty :: tys, a :: as => do
    return (← argLabel cells ty a) :: (← argLabels cells tys as)
  | _, _ => refuse "a call has as many arguments as parameters"

/-- The instantiation of a callee's label variables at a call: a variable is secret when an
argument requires it so that every argument flows to its parameter. -/
@[expose] public def instOf (params : List SigLabelTree) (args : List LabelTree) (var : Nat) : Bool :=
  (params.zip args).any fun pair => pair.1.instOf var pair.2

/-- Whether each argument's label flows to its parameter's. -/
@[expose] public def flowsAll : List LabelTree → List LabelTree → Bool
  | [], [] => true
  | a :: as, p :: ps => LabelTree.le a p && flowsAll as ps
  | _, _ => false

/-- Whether a call may write the final value of each exclusive parameter into the cell its
argument points into: the final values' labels `finals`, joined with the program counter, flow to
the labels `labels` of the arguments `args` of the exclusive parameters among `tys`. A public
argument that would take a secret is raised. -/
@[expose] public def writesOk (pc : Bool) :
    List Ty → List Atom → List LabelTree → List LabelTree → Result Unit
  | [], [], [], [] => .ok ()
  | ty :: tys, a :: as, l :: ls, finals =>
    if ty.isExclusive then
      match finals with
      | f :: rest =>
        let need := f.raise pc
        if !LabelTree.le need l then
          match a with
          | .var idx => .error (.raise idx [] need)
          | _ => refuse "a call writes a secret into a public place"
        else writesOk pc tys as ls rest
      | [] => refuse "a callee's labels give too few final values"
    else writesOk pc tys as ls finals
  | _, _, _, _ => refuse "a callee's labels do not fit its parameters"

/-- The labels of the exclusive parameters among `tys`, of labels `labels`. -/
@[expose] public def exclusiveLabels {α : Type} : List Ty → List α → List α
  | ty :: tys, l :: ls =>
    if ty.isExclusive then l :: exclusiveLabels tys ls else exclusiveLabels tys ls
  | _, _ => []

/-- Whether a call of a callee with labels `labels` may append events to the world: a function as
its labels say, and an extern always. -/
@[expose] public def reachesWorld (callee : Callee) (labels : FnLabels) : Bool :=
  match callee with
  | .fn _ => labels.effectful
  | _ => true

/-- The labels of the final values a call of `callee` gives at the instantiation `inst`: a
function's as its labels say, and an extern's the label of its parameter joined with the label of
its result, because the oracle chooses what an extern writes. -/
@[expose] public def finalLabels (callee : Callee) (labels : FnLabels) (tys : List Ty)
    (inst : Nat → Bool) : List LabelTree :=
  match callee with
  | .fn _ => labels.finalTreesList.map (·.at inst)
  | _ =>
    let res := labels.resTree.at inst
    exclusiveLabels tys ((labels.paramTreesList.map (·.at inst)).map (·.join res))

/-- Whether `slices` says which of the parameters of types `tys` are slices, those after its end
none. -/
@[expose] public def slicesFit (slices : List Bool) (tys : List Ty) : Bool :=
  slices.length ≤ tys.length &&
    slices ++ List.replicate (tys.length - slices.length) false == tys.map Inline.isSlice

/-- Whether a label names no label variable. -/
@[expose] public def _root_.Millipede.Core.SigLabel.fixed (label : SigLabel) : Bool :=
  label.vars.isEmpty

/-- The label of a call's result, with the checks of its arguments against the callee's labels
at the least instantiation of the callee's variables. An extern's labels name no variable. -/
@[expose] public def callLabel (labels : Callee → Option FnLabels) (cells : List Cell) (pc : Bool)
    (callee : Callee) (sig : Sig) (args : List Atom) : Result LabelTree := do
  let some own := labels callee | refuse "a callee has no labels"
  let argLs ← argLabels cells sig.params args
  let paramSigTrees := own.paramTreesList
  let resSigTree := own.resTree
  let inst := instOf paramSigTrees argLs
  let params := paramSigTrees.map (·.at inst)
  if !(callee matches .fn _) &&
      !(paramSigTrees.all (·.fixed) && resSigTree.fixed &&
        (paramSigTrees == own.params.map SigLabelTree.leaf) && (resSigTree == .leaf own.result)) then
    refuse "an extern's labels name a label variable"
  else
    if !slicesFit own.slices sig.params then
      refuse "a callee's labels do not say which parameters are slices"
    else
      if !flowsAll argLs params then
        refuse "an argument does not flow to its parameter"
      else
        if reachesWorld callee own && pc then
          refuse "a call that reaches the world is made under a secret condition"
        else
          writesOk pc sig.params args argLs (finalLabels callee own sig.params inst)
          return resSigTree.at inst

/-! ## Terms -/

/-- What the check gives for a term, which is data: the label tree of its value, raised by the
program counter and `exit`, and whether it may leave its block early, by `break`, `continue` or
`return`, under a secret program counter. -/
public structure Out where
  /-- the label tree of the value -/
  tree : LabelTree
  /-- whether the term may leave early under a secret program counter -/
  exit : Bool

/-- The outcome of a term under the program counter `pc` with value label tree `tree` and exit
label `exit`. -/
@[expose] public def Out.at (pc : Bool) (tree : LabelTree) (exit : Bool) : Out :=
  ⟨tree.raise (pc || exit), exit⟩

/-- What the check of a function's body reads, which is data: the labels of the callees and the
label tree of the result. -/
public structure Scope where
  /-- the labels of each callee -/
  labels : Callee → Option FnLabels
  /-- the label tree of the result -/
  result : LabelTree

/-- Refuse an early exit under a secret program counter when any part of the result is public,
since whether the function leaves there shows the condition. -/
@[expose] public def exitOk (scope : Scope) (pc : Bool) : Result Unit :=
  if pc && !scope.result.allSecret then
    refuse
      "a function with a public result leaves early under a secret \
    condition"
  else .ok ()

mutual
/-- An upper bound on the number of leaf fields in a type, used to bound `let` label-raising
retries structurally. -/
@[expose] public def tyLeafCount : Ty → Nat
  | .struct fs _ => tyLeafCountList fs + 1
  | _ => 1
/-- Upper bound on leaf fields in a `TyList`. -/
@[expose] public def tyLeafCountList : TyList → Nat
  | .nil => 0
  | .cons t ts => tyLeafCount t + tyLeafCountList ts
end

/-- Retry checking a `let` body with raised field labels when it asks to raise index `0`. -/
@[expose] public def retryBody (f : LabelTree → Result Out) : Nat → LabelTree → Result Out
  | 0, t => unbind (f t)
  | n + 1, t =>
    match f t with
    | .error (.raise 0 sel need) =>
      let t' := t.raiseAt sel need
      match LabelTree.decEq t' t with
      | isTrue _ => refuse "a variable would need a secret label that it cannot take"
      | isFalse _ => retryBody f n t'
    | r => unbind r

mutual
/-- Check a term run in a store whose cells have the labels `cells`, innermost first, under the
program counter `pc`. -/
@[expose] public def check (scope : Scope) : List Cell → Bool → Exp → Result Out
  | cells, pc, .atom a => do
    return .at pc (← atomLabel cells a) false
  | cells, pc, .bin _ _ a b => do
    return .at pc (.leaf ((← atomLabel cells a).isSecret || (← atomLabel cells b).isSecret)) false
  | cells, pc, .checked _ _ a b => do
    return .at pc (.leaf ((← atomLabel cells a).isSecret || (← atomLabel cells b).isSecret)) false
  | cells, pc, .un _ _ a => do
    return .at pc (.leaf (← atomLabel cells a).isSecret) false
  | cells, pc, .read p => do
    let l ← placeLabel cells p
    return .at pc (l.tree.raise l.index) false
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    refuse "a reference is made only to be bound by a `let`"
  | cells, pc, .len p => do
    return .at pc (.leaf (← lenLabel cells p)) false
  | cells, pc, .mk ty args => do
    let argTs ← args.mapM (atomLabel cells)
    let tree := match ty with
      | .struct _ _ => .node false argTs
      | _ => .leaf (argTs.any LabelTree.isSecret)
    return .at pc tree false
  | cells, pc, .ctor _ _ a => do
    return .at pc (.leaf (← atomLabel cells a).isSecret) false
  | cells, pc, .call callee sig args => do
    return .at pc (← callLabel scope.labels cells pc callee sig args) false
  | cells, pc, .letIn ty bound body =>
    match refBound cells bound with
    | some label => do
      let (cell, direct) ← label
      match check scope (cell :: cells) pc body, direct with
      | .error (.raise 0 innerSel need), some (idx, sel) =>
        .error (.raise idx (sel ++ innerSel) need)
      | r, _ =>
        unbind r
    | none => do
      let b ← check scope cells pc bound
      let after := pc || b.exit
      let o ← retryBody (fun t => check scope (⟨t, false⟩ :: cells) after body) (tyLeafCount ty + 1) b.tree
      return .at pc o.tree (b.exit || o.exit)
  | cells, pc, .assign p rhs => do
    let r ← check scope cells pc rhs
    let l ← placeLabel cells p
    let need := r.tree.raise l.index
    if !LabelTree.le need l.tree then
      match l.direct with
      | some (idx, sel) =>
        .error (.raise idx sel need)
      | none =>
        refuse "a secret is written through a reference into a public place"
    else
      return .at pc (.leaf false) r.exit
  | cells, pc, .seq first second => do
    let a ← check scope cells pc first
    let b ← check scope cells (pc || a.exit) second
    return .at pc b.tree (a.exit || b.exit)
  | cells, pc, .ite c t e => do
    let lc := (← atomLabel cells c).isSecret
    let ot ← check scope cells (pc || lc) t
    let oe ← check scope cells (pc || lc) e
    return .at pc ((ot.tree.join oe.tree).raise lc) (ot.exit || oe.exit)
  | cells, pc, .matchEnum p arms => do
    let l ← placeLabel cells p
    let inner := pc || l.tree.isSecret || l.index
    let o ← unbind (checkArms scope (⟨.leaf inner, false⟩ :: cells) inner arms)
    return .at pc (o.tree.raise inner) o.exit
  | cells, pc, .switch a _ arms dflt => do
    let la := (← atomLabel cells a).isSecret
    let oa ← checkArms scope cells (pc || la) arms
    let od ← check scope cells (pc || la) dflt
    return .at pc ((oa.tree.join od.tree).raise la) (oa.exit || od.exit)
  | cells, pc, .loop _ lo hi _ body => do
    let inner := pc || (← atomLabel cells lo).isSecret || (← atomLabel cells hi).isSecret
    let o ← unbind (check scope (⟨.leaf inner, false⟩ :: cells) inner body)
    if o.exit && !inner then
      -- an iteration after a secret exit runs in one run only, so the body is checked again under
      -- a secret program counter
      let o' ← unbind (check scope (⟨.leaf true, false⟩ :: cells) true body)
      return .at pc (.leaf false) o'.exit
    else
      return .at pc (.leaf false) o.exit
  | _, pc, .brk | _, pc, .cont => do
    exitOk scope pc
    return .at pc (.leaf false) pc
  | cells, pc, .ret a => do
    let la ← atomLabel cells a
    if !LabelTree.le (la.raise pc) scope.result then
      refuse "a secret is returned as a public result"
    else
      return .at pc (.leaf false) pc
/-- Check each arm of a `match`. -/
@[expose] public def checkArms (scope : Scope) : List Cell → Bool → ExpList → Result Out
  | _, pc, .nil => .ok (.at pc (.leaf false) false)
  | cells, pc, .cons e es => do
    let o ← check scope cells pc e
    let os ← checkArms scope cells pc es
    return ⟨o.tree.join os.tree, o.exit || os.exit⟩
end

mutual
/-- Check a term run in a store whose cells have the labels `cells` and fixed-length flags
`lens`, innermost first, under the program counter `pc`. -/
@[expose] public def checkLens (scope : Scope) :
    List Cell → List Bool → Bool → Exp → Result Out
  | cells, _, pc, .atom a => do
    return .at pc (← atomLabel cells a) false
  | cells, _, pc, .bin _ _ a b => do
    return .at pc (.leaf ((← atomLabel cells a).isSecret || (← atomLabel cells b).isSecret)) false
  | cells, _, pc, .checked _ _ a b => do
    return .at pc (.leaf ((← atomLabel cells a).isSecret || (← atomLabel cells b).isSecret)) false
  | cells, _, pc, .un _ _ a => do
    return .at pc (.leaf (← atomLabel cells a).isSecret) false
  | cells, _, pc, .read p => do
    let l ← placeLabel cells p
    return .at pc (l.tree.raise l.index) false
  | _, _, _, .borrow .. | _, _, _, .borrow2 .. | _, _, _, .slice .. =>
    refuse "a reference is made only to be bound by a `let`"
  | cells, lens, pc, .len p => do
    return .at pc (.leaf (← lenLabelLens cells lens p)) false
  | cells, _, pc, .mk ty args => do
    let argTs ← args.mapM (atomLabel cells)
    let tree := match ty with
      | .struct _ _ => .node false argTs
      | _ => .leaf (argTs.any LabelTree.isSecret)
    return .at pc tree false
  | cells, _, pc, .ctor _ _ a => do
    return .at pc (.leaf (← atomLabel cells a).isSecret) false
  | cells, _, pc, .call callee sig args => do
    return .at pc (← callLabel scope.labels cells pc callee sig args) false
  | cells, lens, pc, .letIn ty bound body =>
    match refBound cells bound with
    | some label => do
      let (cell, direct) ← label
      let lens' := refBoundFixedLen cells lens bound :: lens
      match checkLens scope (cell :: cells) lens' pc body, direct with
      | .error (.raise 0 innerSel need), some (idx, sel) =>
        .error (.raise idx (sel ++ innerSel) need)
      | r, _ =>
        unbind r
    | none => do
      let b ← checkLens scope cells lens pc bound
      let after := pc || b.exit
      let o ← retryBody
        (fun t => checkLens scope (⟨t, false⟩ :: cells) (ty.isArr :: lens) after body)
        (tyLeafCount ty + 1) b.tree
      return .at pc o.tree (b.exit || o.exit)
  | cells, lens, pc, .assign p rhs => do
    let r ← checkLens scope cells lens pc rhs
    let l ← placeLabel cells p
    let need := r.tree.raise l.index
    if !LabelTree.le need l.tree then
      match l.direct with
      | some (idx, sel) =>
        .error (.raise idx sel need)
      | none =>
        refuse "a secret is written through a reference into a public place"
    else
      return .at pc (.leaf false) r.exit
  | cells, lens, pc, .seq first second => do
    let a ← checkLens scope cells lens pc first
    let b ← checkLens scope cells lens (pc || a.exit) second
    return .at pc b.tree (a.exit || b.exit)
  | cells, lens, pc, .ite c t e => do
    let lc := (← atomLabel cells c).isSecret
    let ot ← checkLens scope cells lens (pc || lc) t
    let oe ← checkLens scope cells lens (pc || lc) e
    return .at pc ((ot.tree.join oe.tree).raise lc) (ot.exit || oe.exit)
  | cells, lens, pc, .matchEnum p arms => do
    let l ← placeLabel cells p
    let inner := pc || l.tree.isSecret || l.index
    let o ← unbind (checkArmsLens scope (⟨.leaf inner, false⟩ :: cells) (false :: lens) inner arms)
    return .at pc (o.tree.raise inner) o.exit
  | cells, lens, pc, .switch a _ arms dflt => do
    let la := (← atomLabel cells a).isSecret
    let oa ← checkArmsLens scope cells lens (pc || la) arms
    let od ← checkLens scope cells lens (pc || la) dflt
    return .at pc ((oa.tree.join od.tree).raise la) (oa.exit || od.exit)
  | cells, lens, pc, .loop _ lo hi _ body => do
    let inner := pc || (← atomLabel cells lo).isSecret || (← atomLabel cells hi).isSecret
    let o ← unbind (checkLens scope (⟨.leaf inner, false⟩ :: cells) (false :: lens) inner body)
    if o.exit && !inner then
      let o' ← unbind (checkLens scope (⟨.leaf true, false⟩ :: cells) (false :: lens) true body)
      return .at pc (.leaf false) o'.exit
    else
      return .at pc (.leaf false) o.exit
  | _, _, pc, .brk | _, _, pc, .cont => do
    exitOk scope pc
    return .at pc (.leaf false) pc
  | cells, _, pc, .ret a => do
    let la ← atomLabel cells a
    if !LabelTree.le (la.raise pc) scope.result then
      refuse "a secret is returned as a public result"
    else
      return .at pc (.leaf false) pc
/-- Check each arm of a `match`, tracking fixed-length flags `lens`. -/
@[expose] public def checkArmsLens (scope : Scope) :
    List Cell → List Bool → Bool → ExpList → Result Out
  | _, _, pc, .nil => .ok (.at pc (.leaf false) false)
  | cells, lens, pc, .cons e es => do
    let o ← checkLens scope cells lens pc e
    let os ← checkArmsLens scope cells lens pc es
    return ⟨o.tree.join os.tree, o.exit || os.exit⟩
end

/-! ## Functions -/

/-- The labels of the cells a function's body starts with, innermost first: the parameters, the
last one first, above the targets of the reference and slice parameters, which have their
parameters' labels and hold no reference. -/
@[expose] public def entryCells (params : List Ty) (trees : List LabelTree) : List Cell :=
  let pairs := params.zip trees
  (pairs.map fun pair => ⟨pair.2, pair.1.isByRef⟩).reverse ++
    ((pairs.filter (·.1.isByRef)).map fun pair => ⟨pair.2, false⟩).reverse

/-- Whether each cell of `entryCells params trees` has a fixed, public length, innermost first. -/
@[expose] public def entryLens (params : List Ty) : List Bool :=
  (params.map Ty.hasFixedLen).reverse ++
    ((params.filter Ty.isByRef).map Ty.targetHasFixedLen).reverse

/-- Whether the labels of a function name only its own label variables. -/
@[expose] public def _root_.Millipede.Core.FnLabels.closed (own : FnLabels) : Bool :=
  (own.resTree :: own.paramTreesList ++ own.finalTreesList).all (·.closed own.vars)

/-- Check a function at one instantiation `inst` of its label variables. -/
@[expose] public def fnAt (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels) (inst : Nat → Bool) :
    Result Unit := do
  let params := own.paramTreesList.map (·.at inst)
  let result := own.resTree.at inst
  if own.params.length != f.sig.params.length || own.paramTreesList.length != f.sig.params.length then
    refuse "the labels do not fit the parameters"
  else
    if own.finals != exclusiveLabels f.sig.params own.params ||
        own.finalTreesList != exclusiveLabels f.sig.params own.paramTreesList then
      refuse "the final values do not have their parameters' labels"
    else
      if !slicesFit own.slices f.sig.params then
        refuse "the labels do not say which parameters are slices"
      else
        let out ← checkLens ⟨labels, result⟩ (entryCells f.sig.params params) (entryLens f.sig.params) false f.body
        if !LabelTree.le out.tree result then
          refuse "a secret is returned as a public result"
        else
          .ok ()

/-- Every instantiation of `count` label variables, each a list of their labels. -/
@[expose] public def instantiations : Nat → List (List Bool)
  | 0 => [[]]
  | count + 1 => (instantiations count).flatMap fun inst => [false :: inst, true :: inst]

/-- Check a function at every instantiation of its label variables. -/
@[expose] public def fnOk (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels) : Result Unit := do
  if !own.closed then
    refuse "the labels name a label variable the function does not have"
  else
    (instantiations own.vars).forM fun inst => fnAt labels f own (fun v => inst.getD v false)

/-! ## Modules -/

mutual
/-- What each call of a term calls. -/
public def calleesOf : Exp → List Callee
  | .call callee _ _ => [callee]
  | .letIn _ a b | .seq a b | .ite _ a b => calleesOf a ++ calleesOf b
  | .assign _ rhs | .loop _ _ _ _ rhs => calleesOf rhs
  | .matchEnum _ arms => armCallees arms
  | .switch _ _ arms dflt => armCallees arms ++ calleesOf dflt
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .brk | .cont | .ret _ => []
/-- What each call of a list of arms calls. -/
public def armCallees : ExpList → List Callee
  | .nil => []
  | .cons arm rest => calleesOf arm ++ armCallees rest
end

/-- The labels a module may rely on for the function or instance with symbol `sym`: those of the
module's own function, of the generic function of one of its instances, or of a declaration it is
compiled with, or `none` when it names no label. A symbol that none of them defines is an error. -/
private def declaredLabels (imports : List Decl) (module : Module) (sym : String) :
    Except String (Option FnLabels) :=
  match module.fns.find? (·.name == sym), module.instances.find? (·.symbol == sym),
    Decl.find? imports sym with
  | some fn, _, _ => .ok (fn.labels.map (·.own))
  | none, some request, _ =>
    match module.fns.find? (·.name == request.generic), Decl.find? imports request.generic with
    | some fn, _ => .ok (fn.labels.map (·.own))
    | none, some decl => .ok decl.labels
    | none, none => .error s!"the instance {sym} has no generic function"
  | none, none, some decl => .ok decl.labels
  | none, none, none => .error s!"{sym} has no declaration"

/-- Whether labels make every parameter public, as a function that names no label has them. A
secret result or final value is what a caller may always assume. -/
public def _root_.Millipede.Core.FnLabels.public (labels : FnLabels) : Bool :=
  labels.params.all (fun l => !l.secret && l.vars.isEmpty) &&
    labels.paramTrees.all fun t? => t?.all fun t => t.fixed && !(t.at (fun _ => false)).isSecret

/-- Check the labels a function records for each function it calls against what the callee
publishes. An extern's labels are trusted, as its contract is. -/
private def checkTable (imports : List Decl) (module : Module) (f : Fn) (info : LabelInfo) :
    Except String Unit :=
  info.callees.forM fun
    | (.fn sym, labels) => do
      match ← declaredLabels imports module sym with
      | some declared =>
        if declared != labels then
          throw s!"{f.name} calls {sym} at labels that differ from those {sym} publishes"
      | none =>
        if !labels.public then
          throw s!"{f.name} calls {sym} at labels, but {sym} names none"
    | _ => pure ()

/-- Check one function: its record of its callees' labels, then, unless it releases information
with `declassify` or `endorse`, its body. -/
private def checkFn (imports : List Decl) (module : Module) (f : Fn) : Except String Unit :=
  match f.labels with
  | none => .ok ()
  | some info => do
    checkTable imports module f info
    if info.releases then
      return
    match fnOk (fun callee => info.callees.lookup callee) f info.own with
    | .ok () =>
      .ok ()
    | .error (.refuse reason) =>
      .error s!"{f.name}: {reason}"
    | .error (.raise _ _ _) =>
      .error s!"{f.name}: a parameter would need a secret label"

/-- Check the labels of each function of a module, against the declarations it is compiled with. -/
public def module (imports : List Decl) (module : Module) : Except String Unit :=
  module.fns.forM (checkFn imports module)

/-! ## Constant-time and declassification audit (D3) -/

/-- Whether a binary operation has variable latency on some target (`div` or `mod`). Mirrors
`Millipede.ctVariableLatency` (in `Millipede/Meta/Labeled.lean`) at the Core level so `Compile`
stays independent of `Meta`. -/
@[expose] public def isVarLatencyOp : BinOp → Bool
  | .div | .mod => true
  | _ => false

/-- The names of the functions in `fns` whose `LabelInfo` marks a `declassify` or `endorse`
release. -/
@[expose] public def coreReleases (fns : List Fn) : List String :=
  fns.filterMap fun f =>
    match f.labels with
    | some info => if info.releases then some f.name else none
    | none => none

/-- Whether every function in `fns` that releases information is in `allowlist`. -/
@[expose] public def coreReleasesAllowed (fns : List Fn) (allowlist : List String) : Bool :=
  (coreReleases fns).all (allowlist.contains ·)

/-- Soundness and completeness of `coreReleasesAllowed` against `Fn.labels`. -/
public theorem coreReleasesAllowed_iff (fns : List Fn) (allowlist : List String) :
    coreReleasesAllowed fns allowlist = true ↔
      ∀ f ∈ fns, (∃ info, f.labels = some info ∧ info.releases = true) → f.name ∈ allowlist := by
  simp only [coreReleasesAllowed, coreReleases, List.all_eq_true, List.mem_filterMap,
    List.contains_iff_mem]
  constructor
  · intro h f hf ⟨info, hlab, hrel⟩
    exact h f.name ⟨f, hf, by simp [hlab, hrel]⟩
  · intro h name ⟨f, hf, hfm⟩
    cases hlab : f.labels with
    | none => simp [hlab] at hfm
    | some info =>
      simp only [hlab] at hfm
      split at hfm
      · rename_i hrel
        cases hfm
        exact h f hf ⟨info, hlab, hrel⟩
      · cases hfm

/-- Whether every array index in `p` is public under `cells`. -/
@[expose] public def ctPlaceOk (cells : List Cell) : Place → Bool
  | .var _ | .deref _ => true
  | .field base _ => ctPlaceOk cells base
  | .index base i =>
    ctPlaceOk cells base &&
      match atomLabel cells i with
      | .ok l => !l.isSecret
      | _ => false

/-- Soundness and completeness of `ctPlaceOk` against `placeLabel`: when `placeLabel` accepts `p`,
`ctPlaceOk` holds iff `p` has no secret array index. -/
public theorem ctPlaceOk_iff_index_false (cells : List Cell) :
    ∀ (p : Place) (l : PlaceLabel),
      placeLabel cells p = .ok l → (ctPlaceOk cells p = true ↔ l.index = false)
  | .var idx, l, h => by
    simp only [placeLabel] at h
    cases hc : cells[idx]? with
    | none => simp [hc, refuse] at h
    | some c =>
      cases hcr : c.ref <;> simp [hc, hcr, refuse] at h
      subst h
      simp [ctPlaceOk]
  | .deref (.var idx), l, h => by
    simp only [placeLabel] at h
    cases hlr : refLabel cells idx with
    | error e => simp [hlr, bind, Except.bind] at h
    | ok lr =>
      simp [hlr, bind, Except.bind, pure, Except.pure] at h
      cases h
      simp [ctPlaceOk]
  | .deref (.field _ _), _, h | .deref (.index _ _), _, h | .deref (.deref _), _, h => by
    simp [placeLabel, refuse] at h
  | .field base _, l, h => by
    simp only [placeLabel, bind, Except.bind, pure, Except.pure] at h
    cases hb : placeLabel cells base with
    | error e => simp [hb] at h
    | ok lb =>
      simp only [hb, Except.ok.injEq] at h
      subst h
      exact ctPlaceOk_iff_index_false cells base lb hb
  | .index base i, l, h => by
    simp only [placeLabel] at h
    cases hli : atomLabel cells i with
    | error e => simp [hli, bind, Except.bind] at h
    | ok li =>
      simp only [hli, bind, Except.bind] at h
      by_cases hvar : ∃ idx, base = .var idx
      · obtain ⟨idx, rfl⟩ := hvar
        simp only at h
        cases hc : cells[idx]? with
        | none => simp [hc, viewLabel, refuse] at h
        | some c =>
          simp only [hc, viewLabel, pure, Except.pure] at h
          cases hcl : c.label <;> simp only [hcl, refuse, Except.ok.injEq, reduceCtorEq] at h
          cases h
          cases hs : li.isSecret <;> simp [ctPlaceOk, hli, hs]
      · split at h
        · exact False.elim (hvar ⟨_, rfl⟩)
        · cases hb : placeLabel cells base with
          | error e => simp [hb] at h
          | ok view =>
            simp only [hb, pure, Except.pure] at h
            cases hvl : view.tree <;> simp only [hvl, refuse, Except.ok.injEq, reduceCtorEq] at h
            cases h
            have ih := ctPlaceOk_iff_index_false cells base view hb
            cases hs : li.isSecret <;> simp [ctPlaceOk, ih, hli, hs]

mutual
/-- Check that a Core term satisfies constant-time discipline under `cells` and `pc`: no
variable-latency binary operation (`div`/`mod`) on a secret operand, no secret branch, loop,
match, or switch condition, no secret array index, and no secret slice bound. -/
@[expose] public def ctCheck (scope : Scope) : List Cell → Bool → Exp → Result Out
  | cells, pc, .atom a => do
    return .at pc (← atomLabel cells a) false
  | cells, pc, .bin op _ a b => do
    let la ← atomLabel cells a
    let lb ← atomLabel cells b
    if isVarLatencyOp op && (la.isSecret || lb.isSecret) then
      refuse "a variable-latency operation has a secret operand"
    else
      return .at pc (.leaf (la.isSecret || lb.isSecret)) false
  | cells, pc, .checked _ _ a b => do
    return .at pc (.leaf ((← atomLabel cells a).isSecret || (← atomLabel cells b).isSecret)) false
  | cells, pc, .un _ _ a => do
    return .at pc (.leaf (← atomLabel cells a).isSecret) false
  | cells, pc, .read p => do
    let l ← placeLabel cells p
    if l.index then
      refuse "a place is read at a secret array index"
    else
      return .at pc l.tree false
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    refuse "a reference is made only to be bound by a `let`"
  | cells, pc, .len p => do
    let l ← placeLabel cells p
    if l.index then
      refuse "a length is read at a secret array index"
    else
      return .at pc (.leaf (← lenLabel cells p)) false
  | cells, pc, .mk ty args => do
    let argTs ← args.mapM (atomLabel cells)
    let tree := match ty with
      | .struct _ _ => .node false argTs
      | _ => .leaf (argTs.any LabelTree.isSecret)
    return .at pc tree false
  | cells, pc, .ctor _ _ a => do
    return .at pc (.leaf (← atomLabel cells a).isSecret) false
  | cells, pc, .call callee sig args => do
    return .at pc (← callLabel scope.labels cells pc callee sig args) false
  | cells, pc, .letIn ty bound body =>
    match refBound cells bound with
    | some label => do
      let (cell, direct) ← label
      match ctCheck scope (cell :: cells) pc body, direct with
      | .error (.raise 0 innerSel need), some (idx, sel) => .error (.raise idx (sel ++ innerSel) need)
      | r, _ => unbind r
    | none => do
      let b ← ctCheck scope cells pc bound
      let after := pc || b.exit
      let o ← retryBody (fun t => ctCheck scope (⟨t, false⟩ :: cells) after body) (tyLeafCount ty + 1) b.tree
      return .at pc o.tree (b.exit || o.exit)
  | cells, pc, .assign p rhs => do
    let r ← ctCheck scope cells pc rhs
    let l ← placeLabel cells p
    if l.index then
      refuse "a place is assigned at a secret array index"
    else if !LabelTree.le r.tree l.tree then
      match l.direct with
      | some (idx, sel) => .error (.raise idx sel r.tree)
      | none => refuse "a secret is written through a reference into a public place"
    else
      return .at pc (.leaf false) r.exit
  | cells, pc, .seq first second => do
    let a ← ctCheck scope cells pc first
    let b ← ctCheck scope cells (pc || a.exit) second
    return .at pc b.tree (a.exit || b.exit)
  | cells, pc, .ite c t e => do
    let lc := (← atomLabel cells c).isSecret
    if lc then
      refuse "a branch condition is secret"
    else
      let ot ← ctCheck scope cells pc t
      let oe ← ctCheck scope cells pc e
      return .at pc (ot.tree.join oe.tree) (ot.exit || oe.exit)
  | cells, pc, .matchEnum p arms => do
    let l ← placeLabel cells p
    if l.tree.isSecret || l.index then
      refuse "a `match` scrutinee is secret"
    else
      let o ← unbind (ctCheckArms scope (⟨.leaf pc, false⟩ :: cells) pc arms)
      return .at pc o.tree o.exit
  | cells, pc, .switch a _ arms dflt => do
    let la := (← atomLabel cells a).isSecret
    if la then
      refuse "a `switch` scrutinee is secret"
    else
      let oa ← ctCheckArms scope cells pc arms
      let od ← ctCheck scope cells pc dflt
      return .at pc (oa.tree.join od.tree) (oa.exit || od.exit)
  | cells, pc, .loop _ lo hi _ body => do
    let llo := (← atomLabel cells lo).isSecret
    let lhi := (← atomLabel cells hi).isSecret
    if llo || lhi then
      refuse "a loop bound is secret"
    else
      let o ← unbind (ctCheck scope (⟨.leaf pc, false⟩ :: cells) pc body)
      if o.exit && !pc then
        let o' ← unbind (ctCheck scope (⟨.leaf true, false⟩ :: cells) true body)
        return .at pc (.leaf false) o'.exit
      else
        return .at pc (.leaf false) o.exit
  | _, pc, .brk | _, pc, .cont => do
    exitOk scope pc
    return .at pc (.leaf false) pc
  | cells, pc, .ret a => do
    let la ← atomLabel cells a
    if !LabelTree.le (la.raise pc) scope.result then
      refuse "a secret is returned as a public result"
    else
      return .at pc (.leaf false) pc
/-- Check each arm of a `match` or `switch` in constant-time mode. -/
@[expose] public def ctCheckArms (scope : Scope) : List Cell → Bool → ExpList → Result Out
  | _, pc, .nil => .ok (.at pc (.leaf false) false)
  | cells, pc, .cons e es => do
    let o ← ctCheck scope cells pc e
    let os ← ctCheckArms scope cells pc es
    return ⟨o.tree.join os.tree, o.exit || os.exit⟩
end

/-- Soundness of `ctCheck` for variable-latency binary operations: if `ctCheck` accepts
`.bin op s a b` and `isVarLatencyOp op = true`, both operands are public. -/
public theorem ctCheck_bin_sound (scope : Scope) (cells : List Cell) (pc : Bool) (op : BinOp)
    (s : Scalar) (a b : Atom) (o : Out)
    (h : ctCheck scope cells pc (.bin op s a b) = .ok o) (hvar : isVarLatencyOp op = true) :
    ∃ la lb, atomLabel cells a = .ok la ∧ atomLabel cells b = .ok lb ∧
      la.isSecret = false ∧ lb.isSecret = false := by
  simp only [ctCheck] at h
  cases hla : atomLabel cells a with
  | error e => simp [hla, bind, Except.bind] at h
  | ok la =>
    cases hlb : atomLabel cells b with
    | error e => simp [hla, hlb, bind, Except.bind] at h
    | ok lb =>
      simp only [hla, hlb, bind, Except.bind, hvar, Bool.true_and] at h
      cases hlab : (la.isSecret || lb.isSecret)
      · simp only [Bool.or_eq_false_iff] at hlab
        exact ⟨la, lb, rfl, rfl, hlab.1, hlab.2⟩
      · simp [hlab, refuse] at h

end Millipede.LabelCheck
