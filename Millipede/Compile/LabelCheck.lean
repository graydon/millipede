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

A slice is cut only at public bounds, and its length is public whatever the label of its elements
when the slice is fixed. A fixed array keeps its length: the array of a slice parameter, which the
body reaches only through the parameter, and an array bound by `let` that the body names only to
index, cut or measure it, so it is never written or lent whole. A slice parameter is a fixed slice,
and so is a slice of a fixed slice or of a fixed array, so two runs hold the same fixed slices. Any
other slice, as one of an array behind a reference, has its elements' label as its length's, and a
slice parameter, whose length the callee sees as public, is passed a fixed slice or a slice of
public elements.

The label of a term's value joins the labels of what it reads and the label of the control path,
the program counter. A branch on a secret makes the program counter secret in its arms, where the
check refuses a write to a public cell and a call that reaches the world. A `break`, `continue` or
`return` under a secret program counter makes everything after it run under one too, and the
function's result secret. A function generic over label variables is checked at each
instantiation of them.
-/

@[expose] public section

namespace Millipede.LabelCheck

open Millipede.Core

/-- What the check knows of a cell of the store: whether its value is secret, whether it holds a
reference or slice, whose label is then that of the cell it points into, and whether it is fixed.
This is data. -/
structure Cell where
  /-- whether the value is secret -/
  secret : Bool
  /-- whether the cell holds a reference or a slice -/
  ref : Bool
  /-- for a cell that holds no reference, whether it is a fixed array, which the body names only
  through its slices and elements; for one that holds a reference, whether it is a fixed slice -/
  fixed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Why a check fails: a cell, by de Bruijn index, that must be secret, which the `let` that binds
it makes secret and checks again, or a refusal with its reason. -/
inductive Fail where
  /-- the cell with this index must be secret -/
  | raise (idx : Nat)
  /-- a refusal -/
  | refuse (reason : String)
  deriving Repr, Inhabited

/-- What a check gives. -/
abbrev Result (α : Type) := Except Fail α

/-- Refuse with `reason`. -/
def refuse {α : Type} (reason : String) : Result α := .error (.refuse reason)

/-- A failure as the scope outside one more binder sees it: a cell the binder binds can no longer
be raised. -/
def unbind {α : Type} : Result α → Result α
  | .error (.raise 0) => refuse "a variable would need a secret label that it cannot take"
  | .error (.raise (idx + 1)) => .error (.raise idx)
  | r => r

/-! ## Atoms and places -/

/-- The label of an atom's value: a literal is public, and a variable that holds a reference has
no value an operation may use. -/
def atomLabel (cells : List Cell) : Atom → Result Bool
  | .var idx =>
    match cells[idx]? with
    | some cell => if cell.ref then refuse "a reference is used as a value" else .ok cell.secret
    | none => refuse "a variable is out of scope"
  | .lit .. | .unit => .ok false

/-- The label of the cell a reference or slice variable points into. -/
def refLabel (cells : List Cell) (idx : Nat) : Result Bool :=
  match cells[idx]? with
  | some cell => if cell.ref then .ok cell.secret else refuse "a variable is not a reference"
  | none => refuse "a variable is out of scope"

/-- The labels of a place, which is data: the label of the cell it lies in, the join of the
labels of the indices that choose it within the cell, and the variable it starts from, whose
`let` may raise the cell's label, or the `let` of the variable it borrows when it is a reference. -/
structure PlaceLabel where
  /-- the label of the cell -/
  root : Bool
  /-- the join of the labels of the indices -/
  index : Bool
  /-- the variable the place starts from -/
  direct : Option Nat

/-- The labels of a variable seen as the array a slice views: a slice variable lies in the cell
it points into, and any other variable is its own cell. -/
def viewLabel (cells : List Cell) (idx : Nat) : Result PlaceLabel :=
  match cells[idx]? with
  | some cell => .ok ⟨cell.secret, false, some idx⟩
  | none => refuse "a variable is out of scope"

/-- The labels of a place. A place starts from a variable that holds no reference and is not a
fixed array, or dereferences a reference variable, or indexes a slice variable. -/
def placeLabel (cells : List Cell) : Place → Result PlaceLabel
  | .var idx =>
    match cells[idx]? with
    | some cell =>
      if cell.ref then refuse "a reference is used as a place" else
      if cell.fixed then refuse "a fixed array is named whole" else
      .ok ⟨cell.secret, false, some idx⟩
    | none => refuse "a variable is out of scope"
  | .field base _ => placeLabel cells base
  | .index base i => do
    let index ← atomLabel cells i
    let view ← match base with
      | .var idx => viewLabel cells idx
      | _ => placeLabel cells base
    return { view with index := view.index || index }
  | .deref base =>
    match base with
    | .var idx => do return ⟨← refLabel cells idx, false, some idx⟩
    | _ => refuse "only a reference variable is dereferenced"

/-- The labels of a place seen as an array or a slice. -/
def viewPlace (cells : List Cell) (p : Place) : Result PlaceLabel :=
  match p with
  | .var idx => viewLabel cells idx
  | _ => placeLabel cells p

/-- Whether a place is a fixed slice variable. -/
def fixedSlice (cells : List Cell) : Place → Bool
  | .var idx =>
    match cells[idx]? with
    | some cell => cell.ref && cell.fixed
    | none => false
  | _ => false

/-- Whether a place is a fixed array variable. -/
def fixedArray (cells : List Cell) : Place → Bool
  | .var idx =>
    match cells[idx]? with
    | some cell => !cell.ref && cell.fixed
    | none => false
  | _ => false

/-- The label of the length of a place seen as an array or a slice: public for a fixed slice, and
otherwise its elements' label joined with the label of the indices that choose it. -/
def lenLabel (cells : List Cell) (p : Place) : Result Bool := do
  let l ← viewPlace cells p
  return (l.root && !fixedSlice cells p) || l.index

/-- The cell of a reference or slice that `bound` gives, when it is a borrow, a slice or a copy of
a reference variable, or none for any other term: the label of the cell it points into, to which
the indices that choose its target flow, whether it is a fixed slice, and the variable whose `let`
may raise the label. A slice is cut only at public bounds. -/
def refBound (cells : List Cell) : Exp → Option (Result (Cell × Option Nat))
  | .borrow _ p => some do
    let l ← placeLabel cells p
    if l.index && !l.root then refuse "a public place is borrowed at a secret index" else
    return (⟨l.root, true, false⟩, l.direct)
  | .slice _ p lo hi => some do
    let l ← viewPlace cells p
    let bounds := (← atomLabel cells lo) || (← atomLabel cells hi)
    if bounds then refuse "a slice is cut at a secret bound" else
    if l.index && !l.root then refuse "a public array is sliced at a secret index" else
    return (⟨l.root, true, fixedSlice cells p || fixedArray cells p⟩, l.direct)
  | .atom (.var idx) =>
    match cells[idx]? with
    | some cell => if cell.ref then some (.ok (cell, some idx)) else none
    | none => none
  | .read (.var idx) =>
    match cells[idx]? with
    | some cell => if cell.ref then some (.ok (cell, some idx)) else none
    | none => none
  | _ => none

/-- Whether the place `p` names the variable `idx` whole: as itself, or as the base of a field.
Indexing a variable names an element. -/
def placeNames (idx : Nat) : Place → Bool
  | .var j => j == idx
  | .field base _ => placeNames idx base
  | .index base _ =>
    match base with
    | .var _ => false
    | _ => placeNames idx base
  | .deref _ => false

/-- Whether the place `p`, seen as an array or a slice, names the variable `idx` whole. -/
def viewNames (idx : Nat) (p : Place) : Bool :=
  match p with
  | .var _ => false
  | _ => placeNames idx p

mutual
/-- Whether a term names the variable `idx` whole in a place, so that the variable cannot be a
fixed array. A term that binds a variable sees `idx` one further. -/
def namesWhole (idx : Nat) : Exp → Bool
  | .read p | .borrow _ p => placeNames idx p
  | .borrow2 p q => placeNames idx p || placeNames idx q
  | .slice _ p _ _ | .len p => viewNames idx p
  | .assign p rhs => placeNames idx p || namesWhole idx rhs
  | .matchEnum p arms => placeNames idx p || armsName (idx + 1) arms
  | .letIn _ bound body => namesWhole idx bound || namesWhole (idx + 1) body
  | .seq a b | .ite _ a b => namesWhole idx a || namesWhole idx b
  | .switch _ _ arms dflt => armsName idx arms || namesWhole idx dflt
  | .loop _ _ _ _ body => namesWhole (idx + 1) body
  | .atom _ | .bin .. | .checked .. | .un .. | .mk .. | .ctor .. | .call .. | .brk | .cont
  | .ret _ => false
/-- Whether an arm of a list names the variable `idx` whole. -/
def armsName (idx : Nat) : ExpList → Bool
  | .nil => false
  | .cons arm rest => namesWhole idx arm || armsName idx rest
end

/-! ## Calls -/

/-- The label of a call's argument for a parameter of type `ty`: a reference or slice argument has
the label of the cell it points into, and any other the label of its value. A slice parameter's
length is public, so it is passed a fixed slice or one of public elements. -/
def argLabel (cells : List Cell) (ty : Ty) (a : Atom) : Result Bool :=
  if ty.isByRef then
    match a with
    | .var idx => do
      let l ← refLabel cells idx
      if l && Inline.isSlice ty && !fixedSlice cells (.var idx) then
        refuse "a slice parameter is passed a slice whose length is secret, a slice of an array \
          behind a reference or of an array the function names whole" else .ok l
    | _ => refuse "a reference parameter is passed a literal"
  else atomLabel cells a

/-- The labels of a call's arguments, one for each parameter. -/
def argLabels (cells : List Cell) : List Ty → List Atom → Result (List Bool)
  | [], [] => .ok []
  | ty :: tys, a :: as => do return (← argLabel cells ty a) :: (← argLabels cells tys as)
  | _, _ => refuse "a call has as many arguments as parameters"

/-- The instantiation of a callee's label variables at a call: a variable is secret when an
argument is secret at a parameter whose label names it, the least instantiation at which every
argument flows to its parameter. -/
def instOf (params : List SigLabel) (args : List Bool) (var : Nat) : Bool :=
  (params.zip args).any fun pair => pair.2 && pair.1.vars.contains var

/-- Whether each argument's label flows to its parameter's. -/
def flowsAll : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, p :: ps => (!a || p) && flowsAll as ps
  | _, _ => false

/-- Whether a call may write the final value of each exclusive parameter into the cell its
argument points into: the final values' labels `finals`, joined with the program counter, flow to
the labels `labels` of the arguments `args` of the exclusive parameters among `tys`. A public
argument that would take a secret is raised. -/
def writesOk (pc : Bool) : List Ty → List Atom → List Bool → List Bool → Result Unit
  | [], [], [], [] => .ok ()
  | ty :: tys, a :: as, l :: ls, finals =>
    if ty.isExclusive then
      match finals with
      | f :: rest =>
        if (f || pc) && !l then
          match a with
          | .var idx => .error (.raise idx)
          | _ => refuse "a call writes a secret into a public place"
        else writesOk pc tys as ls rest
      | [] => refuse "a callee's labels give too few final values"
    else writesOk pc tys as ls finals
  | _, _, _, _ => refuse "a callee's labels do not fit its parameters"

/-- The labels of the exclusive parameters among `tys`, of labels `labels`. -/
def exclusiveLabels {α : Type} : List Ty → List α → List α
  | ty :: tys, l :: ls => if ty.isExclusive then l :: exclusiveLabels tys ls else exclusiveLabels tys ls
  | _, _ => []

/-- Whether a call of a callee with labels `labels` may append events to the world: a function as
its labels say, and an extern always. -/
def reachesWorld (callee : Callee) (labels : FnLabels) : Bool :=
  match callee with
  | .fn _ => labels.effectful
  | _ => true

/-- The labels of the final values a call of `callee` gives at the instantiation `inst`: a
function's as its labels say, and an extern's the label of its parameter joined with the label of
its result, because the oracle chooses what an extern writes. The answer's bytes are laid over the
exclusive parameters at offsets that their types and their lengths set, which are public. -/
def finalLabels (callee : Callee) (labels : FnLabels) (tys : List Ty) (inst : Nat → Bool) :
    List Bool :=
  match callee with
  | .fn _ => labels.finals.map (·.at inst)
  | _ => exclusiveLabels tys (labels.params.map fun p => p.at inst || labels.result.at inst)

/-- Whether `slices` says which of the parameters of types `tys` are slices, those after its end
none. -/
def slicesFit (slices : List Bool) (tys : List Ty) : Bool :=
  slices.length ≤ tys.length &&
    slices ++ List.replicate (tys.length - slices.length) false == tys.map Inline.isSlice

/-- Whether a label names no label variable. -/
def _root_.Millipede.Core.SigLabel.fixed (label : SigLabel) : Bool := label.vars.isEmpty

/-- The label of a call's result, with the checks of its arguments against the callee's labels
at the least instantiation of the callee's variables. An extern's labels name no variable. -/
def callLabel (labels : Callee → Option FnLabels) (cells : List Cell) (pc : Bool) (callee : Callee)
    (sig : Sig) (args : List Atom) : Result Bool := do
  let some own := labels callee | refuse "a callee has no labels"
  let argLs ← argLabels cells sig.params args
  let inst := instOf own.params argLs
  let params := own.params.map (·.at inst)
  if !(callee matches .fn _) && !(own.params.all (·.fixed) && own.result.fixed) then
    refuse "an extern's labels name a label variable" else
  if !slicesFit own.slices sig.params then
    refuse "a callee's labels do not say which parameters are slices" else
  if !flowsAll argLs params then refuse "an argument does not flow to its parameter" else
  if reachesWorld callee own && pc then
    refuse "a call that reaches the world is made under a secret condition" else
  writesOk pc sig.params args argLs (finalLabels callee own sig.params inst)
  return own.result.at inst

/-! ## Terms -/

/-- What the check gives for a term, which is data: the label of its value, joined with the
program counter and with `exit`, and whether it may leave its block early, by `break`, `continue`
or `return`, under a secret program counter. -/
structure Out where
  /-- the label of the value -/
  value : Bool
  /-- whether the term may leave early under a secret program counter -/
  exit : Bool

/-- The outcome of a term under the program counter `pc` with value label `value` and exit label
`exit`. -/
def Out.at (pc value exit : Bool) : Out := ⟨value || pc || exit, exit⟩

/-- What the check of a function's body reads, which is data: the labels of the callees and the
label of the result. -/
structure Scope where
  /-- the labels of each callee -/
  labels : Callee → Option FnLabels
  /-- the label of the result -/
  result : Bool

/-- Refuse an early exit under a secret program counter when the result is public, since whether
the function leaves there shows the condition. -/
def exitOk (scope : Scope) (pc : Bool) : Result Unit :=
  if pc && !scope.result then refuse "a function with a public result leaves early under a secret \
    condition" else .ok ()

mutual
/-- Check a term run in a store whose cells have the labels `cells`, innermost first, under the
program counter `pc`. -/
def check (scope : Scope) : List Cell → Bool → Exp → Result Out
  | cells, pc, .atom a => do return .at pc (← atomLabel cells a) false
  | cells, pc, .bin _ _ a b => do return .at pc ((← atomLabel cells a) || (← atomLabel cells b)) false
  | cells, pc, .checked _ _ a b => do
    return .at pc ((← atomLabel cells a) || (← atomLabel cells b)) false
  | cells, pc, .un _ _ a => do return .at pc (← atomLabel cells a) false
  | cells, pc, .read p => do
    let l ← placeLabel cells p
    return .at pc (l.root || l.index) false
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    refuse "a reference is made only to be bound by a `let`"
  | cells, pc, .len p => do return .at pc (← lenLabel cells p) false
  | cells, pc, .mk _ args => do
    return .at pc ((← args.mapM (atomLabel cells)).any id) false
  | cells, pc, .ctor _ _ a => do return .at pc (← atomLabel cells a) false
  | cells, pc, .call callee sig args => do
    return .at pc (← callLabel scope.labels cells pc callee sig args) false
  | cells, pc, .letIn _ bound body =>
    match refBound cells bound with
    | some label => do
      let (cell, direct) ← label
      match check scope (cell :: cells) pc body, direct with
      | .error (.raise 0), some idx => .error (.raise idx)
      | r, _ => unbind r
    | none => do
      let b ← check scope cells pc bound
      let after := pc || b.exit
      -- a variable the body never names whole is a fixed array, whose slices have public lengths
      let fixed := !namesWhole 0 body
      let o ← match check scope (⟨b.value, false, fixed⟩ :: cells) after body with
        | .error (.raise 0) => unbind (check scope (⟨true, false, fixed⟩ :: cells) after body)
        | r => unbind r
      return .at pc o.value (b.exit || o.exit)
  | cells, pc, .assign p rhs => do
    let r ← check scope cells pc rhs
    let l ← placeLabel cells p
    if (r.value || l.index) && !l.root then
      match l.direct with
      | some idx => .error (.raise idx)
      | none => refuse "a secret is written through a reference into a public place"
    else return .at pc false r.exit
  | cells, pc, .seq first second => do
    let a ← check scope cells pc first
    let b ← check scope cells (pc || a.exit) second
    return .at pc b.value (a.exit || b.exit)
  | cells, pc, .ite c t e => do
    let lc ← atomLabel cells c
    let ot ← check scope cells (pc || lc) t
    let oe ← check scope cells (pc || lc) e
    return .at pc (lc || ot.value || oe.value) (ot.exit || oe.exit)
  | cells, pc, .matchEnum p arms => do
    let l ← placeLabel cells p
    let inner := pc || l.root || l.index
    let o ← unbind (checkArms scope (⟨inner, false, false⟩ :: cells) inner arms)
    return .at pc (inner || o.value) o.exit
  | cells, pc, .switch a _ arms dflt => do
    let la ← atomLabel cells a
    let oa ← checkArms scope cells (pc || la) arms
    let od ← check scope cells (pc || la) dflt
    return .at pc (la || oa.value || od.value) (oa.exit || od.exit)
  | cells, pc, .loop _ lo hi _ body => do
    let inner := pc || (← atomLabel cells lo) || (← atomLabel cells hi)
    let o ← unbind (check scope (⟨inner, false, false⟩ :: cells) inner body)
    if o.exit && !inner then
      -- an iteration after a secret exit runs in one run only, so the body is checked again under
      -- a secret program counter
      let o' ← unbind (check scope (⟨true, false, false⟩ :: cells) true body)
      return .at pc false o'.exit
    else return .at pc false o.exit
  | _, pc, .brk | _, pc, .cont => do
    exitOk scope pc
    return .at pc false pc
  | cells, pc, .ret a => do
    let la ← atomLabel cells a
    if (la || pc) && !scope.result then refuse "a secret is returned as a public result" else
    return .at pc false pc
/-- Check each arm of a `match`. -/
def checkArms (scope : Scope) : List Cell → Bool → ExpList → Result Out
  | _, pc, .nil => .ok (.at pc false false)
  | cells, pc, .cons e es => do
    let o ← check scope cells pc e
    let os ← checkArms scope cells pc es
    return ⟨o.value || os.value, o.exit || os.exit⟩
end

/-! ## Functions -/

/-- The labels of the cells a function's body starts with, innermost first: the parameters, the
last one first, above the targets of the reference and slice parameters, which have their
parameters' labels and hold no reference. A slice parameter and its array are fixed. -/
def entryCells (params : List Ty) (secret : List Bool) : List Cell :=
  let pairs := params.zip secret
  (pairs.map fun pair => ⟨pair.2, pair.1.isByRef, Inline.isSlice pair.1⟩).reverse ++
    ((pairs.filter (·.1.isByRef)).map fun pair => ⟨pair.2, false, Inline.isSlice pair.1⟩).reverse

/-- Whether the labels of a function name only its own label variables. -/
def _root_.Millipede.Core.FnLabels.closed (own : FnLabels) : Bool :=
  (own.result :: own.params ++ own.finals).all fun l => l.vars.all (· < own.vars)

/-- Check a function at one instantiation `inst` of its label variables. -/
def fnAt (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels) (inst : Nat → Bool) :
    Result Unit := do
  let params := own.params.map (·.at inst)
  let result := own.result.at inst
  if own.params.length != f.sig.params.length then refuse "the labels do not fit the parameters" else
  if own.finals != exclusiveLabels f.sig.params own.params then
    refuse "the final values do not have their parameters' labels" else
  if !slicesFit own.slices f.sig.params then
    refuse "the labels do not say which parameters are slices" else
  let out ← check ⟨labels, result⟩ (entryCells f.sig.params params) false f.body
  if out.value && !result then refuse "a secret is returned as a public result" else .ok ()

/-- Every instantiation of `count` label variables, each a list of their labels. -/
def instantiations : Nat → List (List Bool)
  | 0 => [[]]
  | count + 1 => (instantiations count).flatMap fun inst => [false :: inst, true :: inst]

/-- Check a function at every instantiation of its label variables. -/
def fnOk (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels) : Result Unit := do
  if !own.closed then refuse "the labels name a label variable the function does not have" else
  (instantiations own.vars).forM fun inst => fnAt labels f own (fun v => inst.getD v false)

/-! ## Modules -/

mutual
/-- What each call of a term calls. -/
def calleesOf : Exp → List Callee
  | .call callee _ _ => [callee]
  | .letIn _ a b | .seq a b | .ite _ a b => calleesOf a ++ calleesOf b
  | .assign _ rhs | .loop _ _ _ _ rhs => calleesOf rhs
  | .matchEnum _ arms => armCallees arms
  | .switch _ _ arms dflt => armCallees arms ++ calleesOf dflt
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice ..
  | .len _ | .mk .. | .ctor .. | .brk | .cont | .ret _ => []
/-- What each call of a list of arms calls. -/
def armCallees : ExpList → List Callee
  | .nil => []
  | .cons arm rest => calleesOf arm ++ armCallees rest
end

/-- The labels a module may rely on for the function or instance with symbol `sym`: those of the
module's own function, of the generic function of one of its instances, or of a declaration it is
compiled with, or `none` when it names no label. A symbol that none of them defines is an error. -/
def declaredLabels (imports : List Decl) (module : Module) (sym : String) :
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
def _root_.Millipede.Core.FnLabels.public (labels : FnLabels) : Bool :=
  labels.params.all fun l => !l.secret && l.vars.isEmpty

/-- Check the labels a function records for each function it calls against what the callee
publishes. An extern's labels are trusted, as its contract is. -/
def checkTable (imports : List Decl) (module : Module) (f : Fn) (info : LabelInfo) :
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
def checkFn (imports : List Decl) (module : Module) (f : Fn) : Except String Unit :=
  match f.labels with
  | none => .ok ()
  | some info => do
    checkTable imports module f info
    if info.releases then return
    match fnOk (fun callee => info.callees.lookup callee) f info.own with
    | .ok () => .ok ()
    | .error (.refuse reason) => .error s!"{f.name}: {reason}"
    | .error (.raise _) => .error s!"{f.name}: a parameter would need a secret label"

/-- Check the labels of each function of a module, against the declarations it is compiled with. -/
def module (imports : List Decl) (module : Module) : Except String Unit :=
  module.fns.forM (checkFn imports module)

end Millipede.LabelCheck
