module

public import Millipede.Meta.Indices
public import Millipede.Meta.Generic
public import Millipede.Meta.Capability
public import Millipede.Meta.Slice
public import Millipede.Meta.Labeled
public meta import Millipede.Meta.Indices
public meta import Millipede.Meta.Generic
public meta import Millipede.Meta.Capability
public meta import Millipede.Meta.Slice
public meta import Millipede.Meta.Labeled
public import Millipede.Compile.LabelCheck
public meta import Millipede.Compile.LabelCheck

/-!
# The label check

`checkLabels` runs on the typed body of an `mp def` after the linearity check and before the
erasure of capabilities. It reads the labels written in the types of the parameters, the result
and each `let`, takes the lattice they are drawn from, and walks the body once, keeping the label
of each variable and of the control path, the program counter. A label written on a parameter or
a `let` is fixed, and the label of any other variable is the join of everything assigned to it
under the program counter of the assignment. A value at a label that does not flow to its
destination is refused: a fixed variable, the result, the place a call writes, or the parameter
of a callee, whose labels its declaration publishes in `FnDecl.labels`. A `return`, `break` or
`continue` under a program counter raises the label of everything after it, and a call of a
function that reaches the world is refused under a program counter above the least label, because
its event shows that the call was made. A loop's body is walked again until no label changes.

A label variable is a section variable that the signature names and whose type has an instance of
`LabelLattice`. It is in scope while the types are read, and erased with the labels, so the
function is checked once and is not generic in Core. A label of the walk is a constant label
joined with a set of variables, and it flows to another when its constant flows and its variables
are among the other's. A caller takes each variable of its callee as the join of the arguments at
the parameters that name it. A slice is cut only at public bounds, and its length is public
whatever its elements' label. Constant-time mode, whose bodies may take time that depends on
lengths, sees a parameter's length as public, and a slice's bound by `let` as its bounds'.

In constant-time mode, set by `set_option mp.constantTime true`, the check also refuses a label
above the least one on a branch condition, a loop bound, the scrutinee of a `match`, an array
index, a bound of a slice, an operand of an operation in `ctVariableLatency`, and an argument of
a function that was not checked in constant-time mode. An extern's labels are trusted.

`declassify e` and `endorse e` are recognised by `labelCall?` while the body is checked and kept
as calls of their constants, which the check reads and then removes, so nothing after it sees a
label. A function without any label in its signature, its `let`s or its callees' declarations is
not walked.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Term Meta
open Millipede.Core

/-- `set_option mp.constantTime true` makes `mp def` check that the time of a body does not
depend on its secrets. -/
register_option mp.constantTime : Bool :=
  { defValue := false
    descr := "whether `mp def` checks that a body's time does not depend on its secrets" }

/-- The constants `declassify` and `endorse`, which a call names in the checked body until the
label check removes it. -/
def releaseNames : List Name :=
  [``Millipede.declassify, ``Millipede.endorse]

/-- Check `declassify v`, `endorse v`, or either with a capability first, as the call of its
constant with the checked arguments, or give `none` when `callee?` names neither. -/
def labelCall? (stx : Syntax) (callee? : Option Name) (args : Array Term) (expected : Option MTy)
    (check : Term → Option MTy → SliceM Ex) : SliceM (Option Ex) := do
  let some fn := callee? | return none
  unless releaseNames.contains fn do return none
  let (tok?, val) ← match args.toList with
    | [v] => pure (none, v)
    | [t, v] => pure (some t, v)
    | _ => throwErrorAt stx "`{fn}` takes a value, after a capability when its lattice names a class"
  -- the capability is borrowed, as `Cap.narrow` borrows it, so the release does not use it up
  let tok ← tok?.mapM fun t => return match ← check t none with
    | .read p => .borrow false p
    | .var id name ty => .borrow false (.var id name ty)
    | e => e
  if let some t := tok then
    unless t.ty.holdsCap do throwErrorAt stx "the first of two arguments of `{fn}` is a capability"
  let v ← check val expected
  return some (.call fn (.fn "") { params := [], result := .unit } (tok.toList ++ [v]) v.ty)

/-! ## Labels in types -/

/-- If `e` is `Millipede.Labeled ℓ T`, validate `ℓ` and return `some (ℓ, T)`; otherwise `none`. -/
def labeledParts? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``Millipede.Labeled 3 do return none
  let label := e.getArg! 1
  if (label.hasFVar && !label.isFVar) || label.hasMVar then
    throwError "the label{indentExpr label}\nmust be known before the program runs, or be a label \
      variable"
  return some (label, e.getArg! 2)

/-- The labels written in the Lean type `e`: the label of each `Labeled ℓ T` in it, in the
arguments of the types it applies, in the fields of the structures and enums it names, and in the
reducible definitions it unfolds to. `seen` holds the user types already read. -/
partial def exprLabels (e : Expr) : StateT NameSet MetaM (List Expr) := do
  let e ← instantiateMVars e
  if let some (label, inner) ← labeledParts? e then
    return label :: (← exprLabels inner)
  let some c := e.getAppFn.constName? | return []
  let fromArgs ← e.getAppArgs.toList.flatMapM exprLabels
  let env ← getEnv
  if isStructure env c || (env.find? c matches some (.inductInfo _)) then
    if (← get).contains c then
      return fromArgs
    modify (·.insert c)
    -- a type with universe levels, such as Lean's own, has no fields a Millipede type reads
    let fields ←
      try
        if isStructure env c then
          pure ((← structFieldTypes c).map (·.2))
        else
          pure ((← ctorFieldTypes c).flatMap (·.2.map (·.2)))
      catch _ =>
        pure []
    return fromArgs ++ (← fields.flatMapM exprLabels)
  if let some ty← withReducible (unfoldDefinition? e) then
    return fromArgs ++ (← exprLabels ty)
  return fromArgs

/-- The labels written in a type of a signature or a `let`: a slice type, a reference type, or a
Lean type that Lean elaborates. -/
partial def typeLabels (stx : Term) : SliceM (List Expr) := do
  match stx with
  | `(($t)) =>
    typeLabels t
  | `(&[$t]) | `(&mut [$t]) =>
    typeLabels t
  | _ =>
    if let some (_, target)← refType? stx then
      return ← typeLabels target
    withRef stx <| (exprLabels (← elabTypeAt stx)).run' {}

/-- The labels of each parameter of a signature, in the order of `readParams`: a reader parameter
is its slice, with the labels of its type, and its window, which has none. -/
def paramLabels (binders : Array Syntax) : SliceM (List (List Expr)) := do
  let mut out := #[]
  for b in binders do
    let `(bracketedBinder| ($xs* : $ty)) := b | continue
    let labels ← typeLabels ty
    for x in xs do
      if let some ps← readerParams? x.raw.getId ty fun _ => pure .unit then
        out := out.push labels
        for _ in ps.tail do
          out := out.push []
      else
        out := out.push labels
  return out.toList

/-- A tree of label expressions read from a type: a leaf holds the labels written on a
non-struct type (or a struct with no per-field labels), and a node holds the labels on a struct
itself together with one tree per data field. This is data. -/
inductive ExprLabelTree where
  /-- a leaf with the labels written on the type -/
  | leaf (ls : List Expr)
  /-- a struct with its own labels and one tree per data field -/
  | node (ls : List Expr) (fields : List ExprLabelTree)
  deriving Inhabited

/-- All label expressions anywhere in an `ExprLabelTree`. -/
def ExprLabelTree.allLabels : ExprLabelTree → List Expr
  | .leaf ls => ls
  | .node ls fs => ls ++ fs.flatMap allLabels

/-- Prepend a label expression `l` to the root of an `ExprLabelTree`. -/
def ExprLabelTree.prepend (l : Expr) : ExprLabelTree → ExprLabelTree
  | .leaf ls => .leaf (l :: ls)
  | .node ls fs => .node (l :: ls) fs

/-- The tree of label expressions written in the Lean type `e`, guided by `mty?` so that `mp
struct` types keep one branch per field while other types collect labels at a leaf. -/
partial def exprLabelTree (mty? : Option MTy) (e : Expr) : StateT NameSet MetaM ExprLabelTree := do
  let e ← instantiateMVars e
  if let some (label, inner) ← labeledParts? e then
    return (← exprLabelTree mty? inner).prepend label
  if let some (.struct _ mfields) := mty? then
    if let some c := e.getAppFn.constName? then
      let env ← getEnv
      if isStructure env c then
        if (← get).contains c then
          return .leaf []
        modify (·.insert c)
        let fieldExprs ←
          try
            pure ((← structFieldTypesAt c e.getAppArgs).map (·.2))
          catch _ =>
            pure []
        if fieldExprs.length == mfields.length && !fieldExprs.isEmpty then
          let fieldTrees ←
            (fieldExprs.zip mfields).mapM fun (fe, (_, fm)) => exprLabelTree (some fm) fe
          if fieldTrees.any (!·.allLabels.isEmpty) then
            return .node [] fieldTrees
          return .leaf []
  return .leaf (← exprLabels e)

/-- The tree of label expressions written in a type of a signature or a `let`, guided by
`mty?`. -/
partial def typeLabelTree (stx : Term) (mty? : Option MTy) : SliceM ExprLabelTree := do
  match stx with
  | `(($t)) =>
    typeLabelTree t mty?
  | `(&[$t]) | `(&mut [$t]) =>
    typeLabelTree t (mty?.map MTy.elemTy)
  | _ =>
    if let some (_, target) ← refType? stx then
      return ← typeLabelTree target (mty?.map fun | .ref _ t => t | t => t)
    withRef stx <| (exprLabelTree mty? (← elabTypeAt stx)).run' {}

/-- The label trees of each parameter of a signature, in the order of `readParams`. -/
def paramLabelTrees (binders : Array Syntax) (paramTys : List MTy) :
    SliceM (List ExprLabelTree) := do
  let mut out := #[]
  let mut tys := paramTys
  for b in binders do
    let `(bracketedBinder| ($xs* : $ty)) := b | continue
    for x in xs do
      if let some ps ← readerParams? x.raw.getId ty fun _ => pure .unit then
        let mty? := tys.head?
        let tree ← typeLabelTree ty mty?
        out := out.push tree
        tys := tys.drop ps.length
        for _ in ps.tail do
          out := out.push (.leaf [])
      else
        let mty? := tys.head?
        tys := tys.drop 1
        out := out.push (← typeLabelTree ty mty?)
  return out.toList

/-- The `let`s of a body whose types carry labels, each with its variable's name and type syntax,
in the order they are written. A label written in a type ascription `(e : T)` is refused, because
only a variable keeps one. -/
partial def letLabelTerms (stx : Syntax) : SliceM (List (Name × Term)) := do
  let here ←
    match stx with
    | `(doElem| let $x:ident : $t := $_) | `(doElem| let mut $x:ident : $t := $_) |
      `(let $x:ident : $t := $_;
        $_) =>
      let labels ← typeLabels t
      pure (if labels.isEmpty then [] else [(x.getId, t)])
    | `(($_ : $t)) =>
      unless (← typeLabels t).isEmpty do
        throwErrorAt t "a label is written on a parameter, a result, a `let` or an extern, not on \
          a type ascription"
      pure []
    | _ =>
      pure []
  return here ++ (← stx.getArgs.toList.flatMapM letLabelTerms)

/-! ## Lattices -/

/-- Reduce a label in the public view, as every module that reads a declaration's labels sees it.
A label that names a constant private to this module is refused. -/
def reduceLabel (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let pub := (← getEnv).setExporting true
  if let some c := e.getUsedConstants.find? (!pub.contains ·) then
    throwError "the label{indentExpr e}\nnames `{c}`, which is private to this module, but every \
      module that reads a declaration's labels must see them alike"
  withExporting <| withTransparency .all <| reduce e

/-- A lattice of labels as the check evaluates it. This is data. -/
structure Lattice where
  /-- the Lean type of the labels -/
  type : Expr
  /-- its `LabelLattice` instance -/
  inst : Expr
  /-- the least label, reduced -/
  bot : Expr
  /-- whether the labels are of integrity -/
  integrity : Bool
  /-- the class of the capability that `declassify` or `endorse` requires, if one is required -/
  release : Option Name

/-- The lattice whose labels have the types `types`, which must all be one, or none when there
are none. -/
def latticeOf? (types : List Expr) : MetaM (Option Lattice) := do
  let some type := types.head? | return none
  let type ← instantiateMVars type
  for ty in types do
    unless ← isDefEq ty type do
      throwError "one function mixes labels of `{type}` and of `{ty}`, but its labels are drawn \
        from one lattice"
  let some inst ←
    synthInstance?
        (mkApp (mkConst ``Millipede.LabelLattice)
          type) | throwError "labels of `{type}` need an instance of `LabelLattice`, which gives their order"
  let field (f : Name) : MetaM Expr := reduceLabel (mkApp2 (mkConst f) type inst)
  let integrity := (← field ``Millipede.LabelLattice.integrity).isConstOf ``Bool.true
  let release :=
    match ← field ``Millipede.LabelLattice.release with
    | .app (.app (.const ``Option.some _) _) (.lit (.strVal cls)) => some cls.toName
    | _ => none
  return some { type, inst, bot := ← field ``Millipede.LabelLattice.bot, integrity, release }

/-- A label as the walk keeps it: a reduced label of the lattice joined with some of the function's
label variables, by index, in increasing order. This is data. -/
structure Lab where
  /-- the constant part, reduced -/
  c : Expr
  /-- the label variables it joins -/
  vs : List Nat := []
  deriving BEq, Inhabited

namespace Lattice

/-- Whether information may flow from `a` to `b`. -/
def le (lat : Lattice) (a b : Expr) : MetaM Bool := do
  if a == b || a == lat.bot then
    return true
  let r ← reduceLabel (mkApp4 (mkConst ``Millipede.LabelLattice.le) lat.type lat.inst a b)
  return r.isConstOf ``Bool.true

/-- The join of `a` and `b`, reduced. -/
def join (lat : Lattice) (a b : Expr) : MetaM Expr := do
  if a == b || b == lat.bot then
    return a
  if a == lat.bot then
    return b
  reduceLabel (mkApp4 (mkConst ``Millipede.LabelLattice.join) lat.type lat.inst a b)

/-- Whether `a` flows to `b`: its constant part flows to `b`'s and its variables are among `b`'s,
which holds at every value of the variables. -/
def labLe (lat : Lattice) (a b : Lab) : MetaM Bool :=
  return a.vs.all b.vs.contains && (← lat.le a.c b.c)

/-- The join of `a` and `b`, part by part. -/
def labJoin (lat : Lattice) (a b : Lab) : MetaM Lab :=
  return { c := ← lat.join a.c b.c, vs := (a.vs ++ b.vs).eraseDups.mergeSort }

/-- The join of the labels `labels` written in types, where a variable is one of `vars`. -/
def labOf (lat : Lattice) (vars : List Expr) (labels : List Expr) : MetaM Lab :=
  labels.foldlM (init := { c := lat.bot }) fun acc l => do
    if l.isFVar then
      let some k := vars.idxOf? l
        | throwError "the label variable `{l}` is not named in the function's signature"
      lat.labJoin acc { c := lat.bot, vs := [k] }
    else
      lat.labJoin acc { c := ← reduceLabel l }

/-- What a declaration publishes of the constant part of a label: `none` for the least one. -/
def published (lat : Lattice) (l : Lab) : Option Expr :=
  if l.c == lat.bot then none else some l.c

end Lattice

/-- The labels of an extern's parameters and result, from its signature. -/
def externLabels (binders : Array Syntax) (resultStx : Term) : SliceM LabelSig := do
  let params ← paramLabels binders
  let result ← typeLabels resultStx
  let some lat ← latticeOf? (← (params.flatten ++ result).mapM fun l => inferType l) | return {}
  let pub (ls : List Expr) : MetaM (Option Expr) := return lat.published (← lat.labOf [] ls)
  return { params := ← params.mapM fun ls => pub ls, result := ← pub result,
           lattice := some lat.type }

/-! ## Label variables -/

/-- The label variables of the function whose binders and result type are `signature`: the section
variables that the signature names and whose types have an instance of `LabelLattice`, each with
its type, in the order they are declared. -/
def labelVars (signature : Array Syntax) : Command.CommandElabM (List (Name × Expr)) := do
  let named := signature.toList.flatMap identsIn
  Command.runTermElabM fun vars =>
      vars.toList.filterMapM fun x => do
        let decl ← x.fvarId!.getDecl
        let ty ← instantiateMVars decl.type
        unless named.contains decl.userName && !ty.hasFVar do
          return none
        let inst ← synthInstance? (mkApp (mkConst ``Millipede.LabelLattice) ty)
        return inst.map fun _ => (decl.userName, ty)

/-- Run `x` with the label variables `vars` in its local context, so that the labels of the types
it reads may name them. They are not parameters of the function, whose labels are erased. -/
def withLabelVars {α : Type} (vars : List (Name × Expr)) (x : TermElabM α) : TermElabM α :=
  vars.foldr (fun (n, ty) k => withLocalDeclD n ty fun _ => k) x

/-! ## The walk -/

/-- A label of the walk with the part of it that lengths of slices give: constant-time mode reads
`ct`, which leaves the lengths out because a body's time may depend on them, and a flow reads
`flow`, which joins them in. This is data. -/
structure Lbl where
  /-- the label without the lengths -/
  ct : Lab
  /-- the label with the lengths -/
  flow : Lab
  deriving BEq, Inhabited

/-- The label `l` with no part from lengths. -/
def Lbl.of (l : Lab) : Lbl :=
  ⟨l, l⟩

/-- A tree of labels for a value during the walk: a leaf holds one label, and a struct node holds
the label of the whole struct together with one tree per field. This is data. -/
inductive LblTree where
  /-- a single label -/
  | leaf (l : Lbl)
  /-- a struct with its own label and one tree per field -/
  | node (l : Lbl) (fields : Array LblTree)
  deriving BEq, Inhabited

/-- Whether a `LblTree` has per-field structure whose leaves do not all carry the same label. -/
partial def LblTree.hasMixed : LblTree → Bool
  | .leaf _ => false
  | .node _ fs =>
    if fs.isEmpty then false
    else fs.any hasMixed || !(fs.toList.eraseDups.length ≤ 1)

/-- Convert an `ExprLabelTree` into a `LblTree` in `lat`. -/
partial def LblTree.ofExprLabelTree (lat : Lattice) (vars : List Expr) :
    ExprLabelTree → MetaM LblTree
  | .leaf ls => return .leaf (.of (← lat.labOf vars ls))
  | .node ls fs => do
    let l := .of (← lat.labOf vars ls)
    let fts ← fs.mapM (ofExprLabelTree lat vars)
    return .node l fts.toArray

/-- Default `LblTree` for an unlabelled `MTy`, preserving struct fields so local unlabelled structs
track per-field labels. -/
partial def LblTree.ofMTy (bot : Lbl) : MTy → LblTree
  | .struct _ fields => .node bot (fields.map fun (_, fty) => ofMTy bot fty).toArray
  | _ => .leaf bot

/-- Publish a `LblTree` as a `LabelSigTree` (if it has a `.node`), or `none` for a plain leaf. -/
partial def LblTree.toSigTree? (lat : Lattice) : LblTree → Option LabelSigTree
  | .leaf _ => none
  | .node l fs =>
    let rec go : LblTree → LabelSigTree
      | .leaf x => .leaf (lat.published x.flow) x.flow.vs
      | .node x gs => .node (lat.published x.flow) x.flow.vs (gs.toList.map go)
    some (go (.node l fs))

/-- What the walk of a body reads: the lattice, the function, the names of its label variables,
the fixed labels of its parameters and labelled `let`s, the label of its result, the program
counter, the mode, and whether it releases. This is data. -/
structure LabelCx where
  /-- the lattice -/
  lat : Lattice
  /-- the function being checked -/
  fn : Name
  /-- the names of the function's label variables -/
  names : List Name
  /-- the fixed label tree of each parameter and labelled `let`, by unique id -/
  fixed : Std.HashMap Nat LblTree
  /-- the unique ids of the parameters, whose slices' lengths are public in constant-time mode -/
  params : List Nat
  /-- the label tree of the result, or none when the result is `Unit` and shows nothing -/
  target? : Option LblTree
  /-- the label of the control path -/
  pc : Lbl
  /-- whether the function is checked in constant-time mode -/
  ct : Bool
  /-- whether the function releases, so that Core's check does not check it -/
  releases : Bool := false

/-- What the walk changes: the inferred label tree of each variable that is not fixed, the label
of the bounds of each slice bound by `let`, and the join of the program counters at which the body
has left a block early. This is data. -/
structure LabelState where
  /-- the label tree of each variable that is not fixed, by unique id -/
  vars : Std.HashMap Nat LblTree := {}
  /-- the label of the bounds of each slice bound by `let`, by unique id -/
  lens : Std.HashMap Nat Lbl := {}
  /-- the join of the program counters at each `return`, `break` and `continue` so far -/
  exit : Lbl
  /-- whether a label rose since the flag was last cleared, which a loop walks again on -/
  changed : Bool := false

/-- The walk's monad. -/
abbrev LabelM :=
  StateT LabelState MetaM

namespace LabelCx

/-- The least label. -/
def bot (cx : LabelCx) : Lbl :=
  .of { c := cx.lat.bot }

/-- The join of `a` and `b`, part by part. -/
def join (cx : LabelCx) (a b : Lbl) : MetaM Lbl :=
  return { ct := ← cx.lat.labJoin a.ct b.ct, flow := ← cx.lat.labJoin a.flow b.flow }

/-- The label `l` as a message: its constant part, its variables, or both joined. -/
def shown (cx : LabelCx) (l : Lab) : MetaM MessageData := do
  let vars := l.vs.map fun k => m!"{cx.names.getD k `_}"
  if l.c == cx.lat.bot && !vars.isEmpty then
    return .joinSep vars " ⊔ "
  return .joinSep (m!"{← ppExpr l.c}" :: vars) " ⊔ "

/-- The program counter now: the control path's label and the label of every early exit so far. -/
def pcNow (cx : LabelCx) : LabelM Lbl := do
  cx.join cx.pc (← get).exit

/-- The context under a branch on a value of label `l`. -/
def under (cx : LabelCx) (l : Lbl) : LabelM LabelCx :=
  return { cx with pc := ← cx.join cx.pc l }

/-- Refuse `l` unless it flows to `target`. -/
def flows (cx : LabelCx) (what : MessageData) (l target : Lbl) : LabelM Unit := do
  unless ← cx.lat.labLe l.flow target.flow do
    throwError "in `{cx.fn}`, {what} has the label `{← cx.shown l.flow}`, which does not flow to \
      `{← cx.shown target.flow}`"

/-- In constant-time mode, refuse `l` above the least label for `what`. -/
def constant (cx : LabelCx) (what : MessageData) (l : Lbl) : LabelM Unit := do
  if cx.ct && !(← cx.lat.labLe l.ct cx.bot.ct) then
    throwError "`{cx.fn}` is checked in constant-time mode, but {what} has the label \
      `{← cx.shown l.ct}`, so its time would depend on a secret"

end LabelCx

/-- Collapse a `LblTree` to a single `Lbl` by joining all its nodes and fields. -/
partial def LblTree.collapse (cx : LabelCx) : LblTree → MetaM Lbl
  | .leaf l => pure l
  | .node l fs => fs.foldlM (fun acc f => do cx.join acc (← f.collapse cx)) l

/-- Join two `LblTree`s, broadcasting a leaf into all fields of a struct node. -/
partial def LblTree.join (cx : LabelCx) : LblTree → LblTree → MetaM LblTree
  | .leaf a, .leaf b => .leaf <$> cx.join a b
  | .node a fs, .node b gs => do
    if fs.size == gs.size then
      let merged ← (fs.toList.zip gs.toList).mapM fun (f, g) => f.join cx g
      return .node (← cx.join a b) merged.toArray
    else
      return .leaf (← cx.join (← (LblTree.node a fs).collapse cx) (← (LblTree.node b gs).collapse cx))
  | .leaf a, .node b gs => do
    let merged ← gs.mapM fun g => (LblTree.leaf a).join cx g
    return .node (← cx.join a b) merged
  | .node a fs, .leaf b => do
    let merged ← fs.mapM fun f => f.join cx (.leaf b)
    return .node (← cx.join a b) merged

/-- Read the sub-tree at field path `path`. -/
partial def LblTree.atPath (cx : LabelCx) (t : LblTree) : List Nat → MetaM LblTree
  | [] => pure t
  | k :: rest =>
    match t with
    | .leaf l => pure (.leaf l)
    | .node l fs =>
      match fs[k]? with
      | some sub => do (LblTree.leaf l).join cx (← sub.atPath cx rest)
      | none => pure (.leaf l)

/-- Raise the sub-tree at field path `path` by joining `val` into it. -/
partial def LblTree.raiseAtPath (cx : LabelCx) (t : LblTree) (path : List Nat) (val : LblTree) :
    MetaM LblTree := do
  match path, t with
  | [], _ => t.join cx val
  | _ :: _, .leaf _ => t.join cx val
  | k :: rest, .node l fs =>
    if h : k < fs.size then
      let updated ← fs[k].raiseAtPath cx rest val
      return .node l (fs.set k updated h)
    else
      t.join cx val

/-- Instantiate a `LabelSigTree` at `inst`. -/
partial def LblTree.ofSigTree (cx : LabelCx) (inst : Array Lbl) : LabelSigTree → MetaM LblTree
  | .leaf c vs => do
    let l ← vs.foldlM (fun acc v => cx.join acc inst[v]!) (.of { c := c.getD cx.lat.bot })
    return .leaf l
  | .node c vs fs => do
    let l ← vs.foldlM (fun acc v => cx.join acc inst[v]!) (.of { c := c.getD cx.lat.bot })
    let fts ← fs.mapM (ofSigTree cx inst)
    return .node l fts.toArray

namespace LabelCx

/-- The label tree of the variable `id`. -/
def varTree (cx : LabelCx) (id : Nat) : LabelM LblTree := do
  match cx.fixed.get? id with
  | some t => pure t
  | none => return (← get).vars.getD id (.leaf cx.bot)

/-- The collapsed label of the variable `id`. -/
def varLabel (cx : LabelCx) (id : Nat) : LabelM Lbl := do
  (← cx.varTree id).collapse cx

/-- Check that `a` flows to `b` field by field. -/
partial def flowsTree (cx : LabelCx) (what : MessageData) (a b : LblTree) : LabelM Unit := do
  match a, b with
  | .leaf la, .leaf lb => cx.flows what la lb
  | .node la fs, .node lb gs =>
    if fs.size == gs.size then
      cx.flows what la lb
      for (f, g) in fs.toList.zip gs.toList do
        cx.flowsTree what f (← (LblTree.leaf lb).join cx g)
    else
      cx.flows what (← a.collapse cx) (← b.collapse cx)
  | .leaf la, .node lb gs =>
    cx.flows what la lb
    for g in gs.toList do
      cx.flowsTree what (.leaf la) g
  | .node _ _, .leaf lb =>
    cx.flows what (← a.collapse cx) lb

/-- Let the variable `id` at field path `path` hold `t`: check against a fixed tree, or raise an
inferred one. -/
def raiseAt (cx : LabelCx) (id : Nat) (path : List Nat) (t : LblTree) (what : MessageData) :
    LabelM Unit := do
  match cx.fixed.get? id with
  | some fixed =>
    cx.flowsTree what t (← fixed.atPath cx path)
  | none =>
    let old ← cx.varTree id
    let new ← old.raiseAtPath cx path t
    unless new == old do
      modify fun s => { s with vars := s.vars.insert id new, changed := true }

/-- Let the variable `id` hold a value of label `l`. -/
def raise (cx : LabelCx) (id : Nat) (l : Lbl) (what : MessageData) : LabelM Unit :=
  cx.raiseAt id [] (.leaf l) what

/-- Leave a block early at the program counter now. -/
def leave (cx : LabelCx) : LabelM Unit := do
  let s ← get
  let exit ← cx.join s.exit cx.pc
  unless exit == s.exit do
    set
        { s with
          exit, changed := true }

end LabelCx

/-- How an operation is written, for a message. -/
def opShown : BinOp → String
  | .div => "/"
  | .mod => "%"
  | .mul => "*"
  | .mulW => "*%"
  | .mulHi => "mulHi"
  | .shl => "<<<"
  | .shr => ">>>"
  | _ => "this operation"

def checkConst (cx : LabelCx) (what : MessageData) (l : Lbl) : LabelM Lbl := do
  cx.constant what l;
  pure l

mutual
/-- The label tree of an expression's value, with the checks of everything it evaluates. -/
partial def exLabelTree (cx : LabelCx) : Ex → LabelM LblTree
  | .var id .. => cx.varTree id
  | .lit .. | .unit => pure (.leaf cx.bot)
  | .bin op _ a b => do
    let l ← cx.join (← exLabel cx a) (← exLabel cx b)
    if ctVariableLatency.contains op then
      cx.constant m!"an operand of `{opShown op}`, whose time on some target depends on it," l
    pure (.leaf l)
  | .checked _ _ a b => do
    pure (.leaf (← cx.join (← exLabel cx a) (← exLabel cx b)))
  | .un _ _ _ a => exLabelTree cx a
  | .and a b | .or a b => do
    let la ←
      checkConst cx m!"the left operand of `&&` or `||`, which decides whether the right one runs,"
          (← exLabel cx a)
    pure (.leaf (← cx.join la (← exLabel (← cx.under la) b)))
  | .minLit a _ _ => do
    pure (.leaf (← checkConst cx m!"the operand of `min`, which is compared and branched on,"
      (← exLabel cx a)))
  | .read p => placeLabelTree cx p
  | .mk (.struct _ _) args => do
    let argTrees ← args.mapM (exLabelTree cx)
    pure (.node cx.bot argTrees.toArray)
  | .mk _ args => .leaf <$> joinEx cx args
  | .call fn _ _ args _ => callLabelTree cx fn args
  | .ite c a b _ => do
    let lc ← checkConst cx m!"the condition of an `if`" (← exLabel cx c)
    let cx' ← cx.under lc
    (LblTree.leaf lc).join cx (← (← exLabelTree cx' a).join cx (← exLabelTree cx' b))
  | .ctor _ _ _ payload => exLabelTree cx payload
  | .borrow _ p => placeLabelTree cx p
  | .proj e k _ _ => do
    (← exLabelTree cx e).atPath cx [k]
  | .replace p e => do
    let old ← placeLabelTree cx p
    writePlaceTree cx p (← exLabelTree cx e) m!"the value `replace` writes into `{p.root.1}`"
    pure old
  | .slice _ p lo hi => do
    let l ← checkConst cx m!"a bound of a slice" (← cx.join (← exLabel cx lo) (← exLabel cx hi))
    -- a slice's length is public, so it is cut only at public bounds
    cx.flows m!"a bound of a slice, whose length is public," l cx.bot
    (LblTree.leaf l).join cx (← placeLabelTree cx p)
  | .len p => .leaf <$> lenLabel cx p
  | .elem e i _ => do
    .leaf <$> cx.join (← exLabel cx e) (← checkConst cx m!"an index" (← exLabel cx i))
/-- The collapsed label of an expression's value, with the checks of everything it evaluates. -/
partial def exLabel (cx : LabelCx) (e : Ex) : LabelM Lbl := do
  (← exLabelTree cx e).collapse cx
/-- The join of the labels of `es`. -/
partial def joinEx (cx : LabelCx) (es : List Ex) : LabelM Lbl :=
  es.foldlM
    (fun acc e => do
      cx.join acc (← exLabel cx e))
    cx.bot
/-- Decompose a place into its root variable id, its struct field path, and the join of its
array index labels. -/
partial def placeParts (cx : LabelCx) : Pl → LabelM (Nat × List Nat × Lbl)
  | .var id _ _ => pure (id, [], cx.bot)
  | .deref base _ => placeParts cx base
  | .field base k _ _ => do
    let (id, path, idx) ← placeParts cx base
    pure (id, path ++ [k], idx)
  | .index base i _ => do
    let (id, path, idx) ← placeParts cx base
    let li ← checkConst cx m!"an array index" (← exLabel cx i)
    pure (id, path, ← cx.join idx li)
/-- The label of the indices of a place, which choose the part it names. -/
partial def indexLabel (cx : LabelCx) (p : Pl) : LabelM Lbl := do
  let (_, _, idx) ← placeParts cx p
  pure idx
/-- The label tree of the value of a place: its root's tree at its field path, joined with its
indices' labels. -/
partial def placeLabelTree (cx : LabelCx) (p : Pl) : LabelM LblTree := do
  let (id, path, idx) ← placeParts cx p
  let sub ← (← cx.varTree id).atPath cx path
  (LblTree.leaf idx).join cx sub
/-- The label of the value of a place: its root's and its indices'. -/
partial def placeLabel (cx : LabelCx) (p : Pl) : LabelM Lbl := do
  (← placeLabelTree cx p).collapse cx
/-- The label of the length of the slice place `p`. A flow sees the least label for a slice
variable, and constant-time mode sees the least label for a parameter, whose length its caller
chose, and the label of the bounds of a slice bound by `let`. -/
partial def lenLabel (cx : LabelCx) (p : Pl) : LabelM Lbl := do
  let l ← placeLabel cx p
  let l :=
    match p with
    | .var _ _ (.slice ..) => { l with flow := cx.bot.flow }
    | _ => l
  match p with
  | .var id .. | .deref (.var id ..) _ =>
    if cx.params.contains id then
      return { l with ct := cx.bot.ct }
    if let some bounds := (← get).lens.get? id then
      return { l with ct := bounds.ct }
    pure l
  | _ =>
    pure l
/-- The label of the length of the slice `e` passed as an argument, for a flow: the bounds' label
when cut inline, the least label for a slice variable, and the slice's label otherwise. -/
partial def argLenLabel (cx : LabelCx) (e : Ex) : LabelM Lab := do
  match e with
  | .slice _ _ lo hi =>
    return (← cx.join (← exLabel cx lo) (← exLabel cx hi)).flow
  | .var id name ty | .read (.var id name ty) =>
    return (← lenLabel cx (.var id name ty)).flow
  | _ =>
    return (← exLabel cx e).flow
/-- Write a value of label tree `t` into the place `p`, at the program counter now. -/
partial def writePlaceTree (cx : LabelCx) (p : Pl) (t : LblTree) (what : MessageData) :
    LabelM Unit := do
  let (id, path, idx) ← placeParts cx p
  let joined ← (LblTree.leaf (← cx.join (← cx.pcNow) idx)).join cx t
  cx.raiseAt id path joined what
/-- The label tree of a call's result, with the checks of its arguments against the callee's
declaration. Each label variable of the callee takes the join of the labels of the arguments at
the parameters whose labels name it, the least value at which every argument flows. -/
partial def callLabelTree (cx : LabelCx) (fn : Name) (args : List Ex) : LabelM LblTree := do
  if releaseNames.contains fn then
    return .leaf (← releaseLabel cx fn args)
  let some decl := findFn? (← getEnv) fn | .leaf <$> joinEx cx args
  let sig := decl.labels
  if decl.effectful then
    cx.flows m!"the call of `{fn}`, an event of the world that shows it was made," (← cx.pcNow)
        cx.bot
  let argTrees ← args.mapM fun arg =>
    if arg.ty.holdsCap then pure (.leaf cx.bot) else exLabelTree cx arg
  let labels ← argTrees.mapM (·.collapse cx)
  let mut inst := Array.replicate sig.vars.length cx.bot
  for (l, vs) in labels.zip sig.paramVars do
    for v in vs do
      inst := inst.set! v (← cx.join inst[v]! l)
  let at_ (c : Option Expr) (vs : List Nat) : LabelM Lbl :=
    vs.foldlM (fun acc v => cx.join acc inst[v]!) (.of { c := c.getD cx.lat.bot })
  let result ← at_ sig.result sig.resultVars
  let resultTree ←
    match sig.resultTree with
    | some st => LblTree.ofSigTree cx inst st
    | none => pure (.leaf result)
  for (((arg, argTree), l), k) in ((args.zip argTrees).zip labels).zipIdx do
    if arg.ty.holdsCap then
      continue
    let target ← at_ sig.params[k]?.join (sig.paramVars[k]?.getD [])
    let targetTree ←
      match sig.paramTrees[k]?.join with
      | some st => LblTree.ofSigTree cx inst st
      | none => pure (.leaf target)
    match arg with
    | .borrow true p | .slice true p .. =>
      let root := p.root.1
      cx.flowsTree m!"`{root}`, lent to `{fn}`," argTree targetTree
      -- what an extern writes comes from its answer, which may depend on all it is given
      let writtenTree ←
        if decl.extern?.isSome then
          (LblTree.leaf result).join cx targetTree
        else
          pure targetTree
      writePlaceTree cx p writtenTree m!"what `{fn}` writes into `{root}`"
    | _ =>
      cx.flowsTree m!"argument {k + 1} of `{fn}`" argTree targetTree
    -- the callee sees a slice parameter's length as public
    if arg.ty matches .slice .. then
      cx.flows m!"the length of argument {k + 1} of `{fn}`, which it sees as public,"
          (.of (← argLenLabel cx arg)) cx.bot
    if decl.extern?.isNone && !sig.constantTime then
      cx.constant m!"argument {k + 1} of `{fn}`, which was not checked in constant-time mode," l
  return resultTree
  /-- The label of `declassify v` or `endorse v`, the program counter now, with the checks of its
capability. -/
  partial def releaseLabel (cx : LabelCx) (fn : Name) (args : List Ex) : LabelM Lbl := do
    let (tok?, val) ←
      match args with
      | [v] =>
        pure (none, v)
      | [t, v] =>
        pure (some t, v)
      | _ =>
        throwError "`{fn}` takes a value, after a capability when its lattice names a class"
    let lattice ← ppExpr cx.lat.type
    if fn == ``Millipede.declassify && cx.lat.integrity then
      throwError "the labels of `{lattice}` are of integrity, which `endorse` lowers, not `declassify`"
    if fn == ``Millipede.endorse && !cx.lat.integrity then
      throwError "the labels of `{lattice}` are of secrecy, which `declassify` lowers, not `endorse`"
    match cx.lat.release, tok? with
    | some cls, some t =>
      let held ← capClass t.ty
      unless held.isPrefixOf cls do
        throwError "`{fn}` of a label of `{lattice}` needs a capability of class `{cls}`, which \
        `{held}` does not cover"
    | some cls, none =>
      throwError "`{fn}` of a label of `{lattice}` takes a capability of class `{cls}` first"
    | none, some _ =>
      throwError "`{lattice}` names no class, so `{fn}` takes no capability"
    | none, none =>
      pure ()
    discard <| exLabel cx val
    cx.pcNow
end

mutual
/-- Walk a statement. With `value`, it is the last of a block whose value is the result. -/
partial def stLabels (cx : LabelCx) (value : Bool) : St → LabelM Unit
  | .letDecl id name ty _ rhs => do
    if !cx.fixed.contains id && !(← get).vars.contains id then
      if ty matches .struct _ _ then
        modify fun s => { s with vars := s.vars.insert id (LblTree.ofMTy cx.bot ty) }
    let t ← exLabelTree cx rhs
    cx.raiseAt id [] (← (LblTree.leaf (← cx.pcNow)).join cx t) m!"the value bound to `{name}`"
    if let .slice _ _ lo hi := rhs then
      let bounds ← cx.join (← exLabel cx lo) (← exLabel cx hi)
      modify fun s => { s with lens := s.lens.insert id bounds }
  | .assign p rhs => do
    writePlaceTree cx p (← exLabelTree cx rhs) m!"the value assigned to `{p.root.1}`"
  | .ite c t e => do
    let cx' ← cx.under (← checkConst cx m!"the condition of an `if`" (← exLabel cx c))
    blockLabels cx' value t
    blockLabels cx' value e
  | .loop id _ _ lo hi _ body => do
    let cx' ←
      cx.under
          (← checkConst cx m!"a bound of a loop" (← cx.join (← exLabel cx lo) (← exLabel cx hi)))
    cx.raise id (← cx'.pcNow) m!"the counter of a loop"
    loopLabels cx' body 0
  | .brk | .cont => cx.leave
  | .ret e => do
    let t ← (LblTree.leaf (← cx.pcNow)).join cx (← exLabelTree cx e)
    if let some target := cx.target? then
      cx.flowsTree m!"the value returned" t target
    cx.leave
  | .expr e => do
    let t ← (.leaf (← cx.pcNow) : LblTree).join cx (← exLabelTree cx e)
    if value then
      if let some target := cx.target? then
        cx.flowsTree m!"the value of the body" t target
  | .matchEnum scrut arms => do
    let cx' ← cx.under (← checkConst cx m!"the value a `match` takes apart" (← exLabel cx scrut))
    for arm in arms do
      let .mk _ id _ _ body := arm
      cx'.raise id (← cx'.pcNow) m!"the payload of a `match`"
      blockLabels cx' value body
  | .require .. => pure ()
/-- Walk a block. With `value`, its last statement gives the result. -/
partial def blockLabels (cx : LabelCx) (value : Bool) (sts : List St) : LabelM Unit := do
  for (st, k) in sts.zipIdx do
    stLabels cx (value && k + 1 == sts.length) st
/-- Walk the body of a loop until no label rises, since each iteration sees the labels the one
before it left. A label rises at most the height of the lattice for each variable, so the walk
ends; `rounds` counts the walks, and many more than that height means the lattice's order is not
one. -/
partial def loopLabels (cx : LabelCx) (body : List St) (rounds : Nat) : LabelM Unit := do
  let before := (← get).changed
  modify ({ · with changed := false })
  blockLabels cx false body
  let rose := (← get).changed
  modify fun s => { s with changed := before || rose }
  if rose then
    if 64 ≤ rounds then
      throwError "the labels of a loop in `{cx.fn}` keep rising; the order of `{← ppExpr cx.lat.type}` \
        is not a lattice of finite height"
    loopLabels cx body (rounds + 1)
end

/-! ## Removing the releases -/

mutual
/-- An expression with each `declassify` and `endorse` replaced by its value. -/
partial def stripEx : Ex → Ex
  | .call fn callee sig args res =>
    if releaseNames.contains fn then (args.getLast?.map stripEx).getD .unit
    else .call fn callee sig (args.map stripEx) res
  | .bin op s a b => .bin op s (stripEx a) (stripEx b)
  | .checked op s a b => .checked op s (stripEx a) (stripEx b)
  | .un op s res a => .un op s res (stripEx a)
  | .and a b => .and (stripEx a) (stripEx b)
  | .or a b => .or (stripEx a) (stripEx b)
  | .minLit a s n => .minLit (stripEx a) s n
  | .read p => .read (stripPl p)
  | .mk ty args => .mk ty (args.map stripEx)
  | .ite c a b ty => .ite (stripEx c) (stripEx a) (stripEx b) ty
  | .ctor ty tag c payload => .ctor ty tag c (stripEx payload)
  | .borrow x p => .borrow x (stripPl p)
  | .proj e k f ty => .proj (stripEx e) k f ty
  | .replace p e => .replace (stripPl p) (stripEx e)
  | .slice x p lo hi => .slice x (stripPl p) (stripEx lo) (stripEx hi)
  | .len p => .len (stripPl p)
  | .elem e i ty => .elem (stripEx e) (stripEx i) ty
  | e => e
/-- A place with its indices stripped. -/
partial def stripPl : Pl → Pl
  | .field base k f ty => .field (stripPl base) k f ty
  | .index base i ty => .index (stripPl base) (stripEx i) ty
  | .deref base ty => .deref (stripPl base) ty
  | p => p
/-- A statement with its releases stripped. -/
partial def stripSt : St → St
  | .letDecl id name ty mutable rhs => .letDecl id name ty mutable (stripEx rhs)
  | .assign p rhs => .assign (stripPl p) (stripEx rhs)
  | .ite c t e => .ite (stripEx c) (t.map stripSt) (e.map stripSt)
  | .loop id name s lo hi limit body =>
    .loop id name s (stripEx lo) (stripEx hi) limit (body.map stripSt)
  | .ret e => .ret (stripEx e)
  | .expr e => .expr (stripEx e)
  | .matchEnum scrut arms =>
    .matchEnum (stripEx scrut)
      (arms.map fun
        | .mk c id x ty body => .mk c id x ty (body.map stripSt))
  | .require pre args => .require pre (args.map stripEx)
  | st => st
end

/-! ## The check -/

/-- The `let`s of a body that the labelled `let`s `anns` name, in order: each labelled `let`
gives its type syntax and `MTy` to the first unclaimed `let` of its name in the order the body is
walked. -/
partial def claimLets (sts : List St) :
    StateM (List (Name × Term)) (List (Nat × MTy × Term)) :=
  sts.flatMapM fun
    | .letDecl id name ty .. => do
      let pending ← get
      match pending.findIdx? (·.1 == name) with
      | some k =>
        set (pending.eraseIdx k);
        return [(id, ty, pending[k]!.2)]
      | none =>
        return []
    | .ite _ t e => return (← claimLets t) ++ (← claimLets e)
    | .loop _ _ _ _ _ _ body => claimLets body
    | .matchEnum _ arms =>
      arms.flatMapM fun
        | .mk _ _ _ _ body => claimLets body
    | _ => return []

/-- What `checkLabels` reads of an `mp def`. This is data. -/
structure LabelInput where
  /-- the function's name -/
  name : Name
  /-- its binders, from which the parameters' labels are read -/
  binders : Array Syntax
  /-- its result type as written -/
  resultStx : Term
  /-- its body as written, from which the labelled `let`s are read -/
  bodyStx : Term
  /-- the unique ids of its parameters, capabilities included, in order -/
  paramIds : List Nat
  /-- the types of its parameters, capabilities included, in order -/
  paramTys : List MTy := []
  /-- its result type -/
  result : MTy
  /-- the typed body -/
  body : List St
  /-- the functions the body calls -/
  callees : List Name

/-- What `checkLabels` gives: the body without releases and the labels the declaration
publishes. This is data. -/
structure Labelled where
  /-- the body, each `declassify` and `endorse` replaced by its value -/
  body : List St
  /-- the labels of the parameters and the result -/
  sig : LabelSig

/-- Check the labels of an `mp def`, as the module doc describes, and give its body without
releases and the labels its declaration publishes. -/
def checkLabels (input : LabelInput) : SliceM Labelled := do
  let ct := mp.constantTime.get (← getOptions)
  let stripped := input.body.map stripSt
  let releases := input.callees.any releaseNames.contains
  let paramTys :=
    if input.paramTys.length == input.paramIds.length then input.paramTys
    else List.replicate input.paramIds.length .unit
  let paramExprTrees ← paramLabelTrees input.binders paramTys
  let resultExprTree ← typeLabelTree input.resultStx (some input.result)
  let annTerms ← letLabelTerms input.bodyStx
  let claimedAnns := Id.run ((claimLets input.body).run' annTerms)
  let letExprTrees ← claimedAnns.mapM fun (id, ty, stx) => do
    return (id, ← typeLabelTree stx (some ty))
  let env ← getEnv
  -- the lattice of each callee that names a label
  let calleeTypes :=
    input.callees.filterMap (findFn? env) |>.filterMap fun d =>
      let s := d.labels
      if s.params.any Option.isSome || s.result.isSome || !s.vars.isEmpty then s.lattice else none
  let paramFlat := paramExprTrees.map ExprLabelTree.allLabels
  let resultFlat := resultExprTree.allLabels
  let letFlat := letExprTrees.flatMap fun (_, t) => t.allLabels
  let written := paramFlat.flatten ++ resultFlat ++ letFlat
  let some lat ←
    latticeOf?
        ((← written.mapM fun l => inferType l) ++
          calleeTypes) | return { body := stripped, sig := { constantTime := ct, releases } }
  unless paramExprTrees.length == input.paramIds.length do
    throwError "the labels of the parameters of `{input.name}` were not all read"
  -- the label variables, in the order the signature first names them
  let vars := (paramFlat.flatten ++ resultFlat).filter (·.isFVar) |>.eraseDups
  let paramTrees ← paramExprTrees.mapM fun t => liftM (LblTree.ofExprLabelTree lat vars t)
  let resultTree ← LblTree.ofExprLabelTree lat vars resultExprTree
  let letTrees ← letExprTrees.mapM fun (id, t) => do
    return (id, ← LblTree.ofExprLabelTree lat vars t)
  let fixed :=
    (input.paramIds.zip paramTrees ++ letTrees).foldl (init := {}) fun m (id, t) =>
      m.insert id t
  let names ← vars.mapM fun v => return (← v.fvarId!.getDecl).userName
  let target? := if input.result == .unit then none else some resultTree
  let cx : LabelCx :=
    { lat, fn := input.name, names, fixed, params := input.paramIds, target?,
      pc := .of { c := lat.bot }, ct, releases }
  let (_, st) ← (blockLabels cx (input.result != .unit) input.body).run { exit := cx.bot }
  let paramCollapsed ← paramTrees.mapM (·.collapse cx)
  let resultCollapsed ← resultTree.collapse cx
  let perField :=
    paramTrees.any LblTree.hasMixed || resultTree.hasMixed ||
      letTrees.any (·.2.hasMixed) || st.vars.toList.any (·.2.hasMixed)
  return { body := stripped,
           sig :=
             { params := paramCollapsed.map (fun l => lat.published l.flow),
               result := lat.published resultCollapsed.flow,
               constantTime := ct, vars := names,
               paramVars := paramCollapsed.map (·.flow.vs),
               resultVars := resultCollapsed.flow.vs, checked := true, releases,
               lattice := some lat.type,
               paramTrees := paramTrees.map (·.toSigTree? lat),
               resultTree := resultTree.toSigTree? lat,
               perField } }

/-! ## The labels Core's check reads -/

/-- Convert a `LabelSigTree` to Core's `SigLabelTree`. -/
partial def toCoreSigTree : LabelSigTree → Core.SigLabelTree
  | .leaf c vars => .leaf { secret := c.isSome, vars }
  | .node c vars fs => .node { secret := c.isSome, vars } (fs.map toCoreSigTree)

/-- The labels of a function or extern as Core's label check reads them, from its declaration: a
label is secret when its constant part is above the least label, and it keeps its label variables.
The capability parameters, which Core does not have, are left out, and a `Unit` result is secret,
since it shows nothing. -/
def coreLabels (decl : FnDecl) : FnLabels :=
  let sig := decl.labels
  let caps := decl.caps.params.map (·.1)
  let surface := List.range (decl.params.length + caps.length)
  let coreIndices := surface.filter (!caps.contains ·)
  let params : List SigLabel :=
    coreIndices.map fun k =>
      { secret := (sig.params[k]?.getD none).isSome, vars := sig.paramVars[k]?.getD [] }
  let paramTrees : List (Option Core.SigLabelTree) :=
    coreIndices.map fun k => (sig.paramTrees[k]?.join).map toCoreSigTree
  let resultTree : Option Core.SigLabelTree :=
    if decl.sig.result == .unit then none else sig.resultTree.map toCoreSigTree
  { vars := sig.vars.length, params, finals := LabelCheck.exclusiveLabels decl.sig.params params,
    result := { secret := sig.result.isSome || decl.sig.result == .unit, vars := sig.resultVars },
    effectful := decl.effectful, slices := decl.sig.params.map Inline.isSlice,
    paramTrees, finalTrees := LabelCheck.exclusiveLabels decl.sig.params paramTrees, resultTree }

/-- What Core's label check reads of the function `info`, or none when its label check did not
walk it: its labels, and those of each function and extern its Core term calls, found among the
functions and instances its body calls. -/
def coreLabelInfo (env : Environment) (info : LocalFn) : Option LabelInfo := do
  guard info.labels.checked
  let decls := info.callees.filterMap (findFn? env)
  let declOf : Callee → Option FnDecl := fun
    | .fn sym =>
      (decls.find? fun d => d.extern?.isNone && d.sym == sym) <|>
        ((info.instanceCalls.find? (·.request.symbol == sym)).bind (findFn? env ·.fn))
    | callee => decls.find? (·.extern? == some callee)
  let callees :=
    (LabelCheck.calleesOf info.body.body).eraseDups.filterMap fun callee =>
      (declOf callee).map fun d => (callee, coreLabels d)
  return { own := coreLabels info.toFnDecl, callees, releases := info.labels.releases,
           perField := info.labels.perField }

/-! ## Constant-time and declassification audit (D3) -/

/-- Whether a `LabelSigTree` contains any non-least constant label or label variable. -/
partial def LabelSigTree.hasSecret : LabelSigTree → Bool
  | .leaf c vs => c.isSome || !vs.isEmpty
  | .node c vs fs => c.isSome || !vs.isEmpty || fs.any hasSecret

/-- Whether `decl` has any secret or label-variable parameter, result, or struct field. -/
def FnDecl.hasSecretLabel (decl : FnDecl) : Bool :=
  let s := decl.labels
  s.params.any Option.isSome || !s.paramVars.all List.isEmpty ||
    s.result.isSome || !s.resultVars.isEmpty ||
    s.paramTrees.any (·.any LabelSigTree.hasSecret) ||
    (s.resultTree.any LabelSigTree.hasSecret)

/-- The transitive closure of Millipede functions reachable from `roots` via `LocalFn.callees`,
in breadth-first order. -/
partial def reachableFns (env : Environment) (roots : List Name) : List Name :=
  go roots {} []
where
  go (queue : List Name) (seen : NameSet) (acc : List Name) : List Name :=
    match queue with
    | [] => acc.reverse
    | fn :: rest =>
      if seen.contains fn then
        go rest seen acc
      else
        let seen' := seen.insert fn
        let next :=
          match findLocal? env fn with
          | some lfn => lfn.callees
          | none => []
        go (rest ++ next) seen' (fn :: acc)

/-- Every function in the transitive closure of `roots` whose `LabelSig.releases` is true. -/
def releaseFns (env : Environment) (roots : List Name) : List Name :=
  (reachableFns env roots).filter fun fn =>
    (findFn? env fn).any (·.labels.releases)

/-- Verify that every releasing function reachable from `roots` is in `allowlist`. -/
def auditReleases (env : Environment) (roots allowlist : List Name) : Except String Unit := do
  let unexpected := (releaseFns env roots).filter (!allowlist.contains ·)
  unless unexpected.isEmpty do
    throw s!"unexpected `declassify`/`endorse` in: {unexpected}"

/-- Verify that every non-extern, non-releasing function reachable from `roots` that operates on
secret or label-polymorphic inputs/fields was checked in constant-time mode (`mp.constantTime`)
and passes Core's `LabelCheck.ctCheck` when applicable. Returns the audited function names. -/
def auditConstantTime (env : Environment) (roots : List Name) : Except String (List Name) := do
  let fns := reachableFns env roots
  let mut audited := #[]
  for fn in fns do
    let some decl := findFn? env fn | continue
    if decl.extern?.isSome || decl.labels.releases then
      continue
    if decl.hasSecretLabel then
      unless decl.labels.constantTime do
        throw s!"`{fn}` operates on secret data but was not checked with `mp.constantTime`"
      if let some lfn := findLocal? env fn then
        if let some info := lfn.body.labels then
          if !info.releases then
            let labels : Core.Callee → Option Core.FnLabels := fun c => info.callees.lookup c
            for inst in LabelCheck.instantiations info.own.vars do
              let instFn := fun v => inst.getD v false
              let params := info.own.paramTreesList.map (·.at instFn)
              let result := info.own.resTree.at instFn
              match LabelCheck.ctCheck ⟨labels, result⟩
                  (LabelCheck.entryCells lfn.body.sig.params params) false lfn.body.body with
              | .ok _ => pure ()
              | .error (.refuse reason) =>
                throw s!"`{fn}` failed Core `ctCheck`: {reason}"
              | .error (.raise _ _ _) =>
                throw s!"`{fn}` failed Core `ctCheck`: a parameter would need a secret label"
      audited := audited.push fn
  return audited.toList

/-- Run both `auditReleases` and `auditConstantTime` over the transitive closure of `roots`. -/
def auditProgram (env : Environment) (roots releaseAllowlist : List Name) :
    Except String (List Name) := do
  auditReleases env roots releaseAllowlist
  auditConstantTime env roots

end Millipede.Meta
