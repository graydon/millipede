module

public import Millipede.Meta.Quantity
public import Millipede.Meta.Ops
public import Millipede.Meta.Place
public import Millipede.Meta.Capability
public import Millipede.Meta.Slice
public import Millipede.Meta.Label
public import Millipede.Meta.Relation
public meta import Lean
public meta import Millipede.Meta.LoopClause
public meta import Millipede.Meta.Label
public meta import Millipede.Meta.Slice
public meta import Millipede.Meta.Relation
public meta import Millipede.Meta.Place
public meta import Millipede.Meta.Quantity
public meta import Millipede.Meta.Capability
public meta import Millipede.Meta.Ops

/-!
# Checking a body

`checkBody` reads the body of an `mp def`, written in the spelling of Lean's `do` notation, and
builds its typed body. It gives every variable a unique id, infers the scalar type of every
operation, and refuses each form that is not part of Millipede with a message at its position.

A numeral takes the type that its context expects. A binary operation types its operand that is
not a numeral first and gives its type to the other one, and a numeral with no expected type is a
`UInt64`, or a `usize` in the bounds of a loop.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Term Meta
open Millipede.Core

/-- A variable in scope while a body is checked. -/
structure VarInfo where
  /-- the variable's unique id -/
  id : Nat
  /-- the name it is written with -/
  name : Name
  /-- its type -/
  ty : MTy
  /-- whether it was bound by `let mut` or is a mutable reference, so that it may be assigned -/
  mutable : Bool
  /-- the place it names, when it is the element of a loop over an array -/
  alias? : Option Pl := none
  /-- whether the alias was bound by `let x := &p`, and not by a loop over an array -/
  letAlias : Bool := false
  /-- for a local writer over a subplace such as a struct field, the target place it writes -/
  target? : Option Pl := none

/-- What a statement is checked against: the variables in scope, innermost first, the function's
result type, and whether the statement is inside a loop. -/
structure CheckCtx where
  /-- the variables in scope, innermost first -/
  vars : List VarInfo
  /-- the result type of the function, which `return` checks against -/
  result : MTy
  /-- whether a `break` or `continue` here has a loop to act on -/
  inLoop : Bool

/-- The checker's monad: a counter for unique ids over Lean's term elaborator, which resolves
constants and evaluates sizes known before the program runs. -/
abbrev CheckM :=
  StateRefT Nat TermElabM

/-- A fresh unique id. -/
def freshId : CheckM Nat :=
  modifyGet fun n => (n, n + 1)

/-- The variable named `name` in scope, if there is one. -/
def CheckCtx.find? (ctx : CheckCtx) (name : Name) : Option VarInfo :=
  ctx.vars.find? (·.name == name)

/-- `ctx` with one more variable in scope. -/
def CheckCtx.push (ctx : CheckCtx) (v : VarInfo) : CheckCtx :=
  { ctx with vars := v :: ctx.vars }

/-- One more than the largest value of a scalar type, which a numeral of the type stays below. -/
def scalarBound (s : Core.Scalar) : Nat :=
  if s.signed then s.size .w32 / 2 else s.size .w32

/-! ## Types -/

/-- The Millipede function whose body `e` reaches, if it reaches one: a constant that holds the
normal form or the Core term of a function among `own` or the registered functions, used by `e`
directly or through the values of the definitions and theorems it uses. Lean's own constants
precede every Millipede function and are not looked through. -/
def bodyReached? (env : Environment) (own : List FnDecl) (e : Expr) : Option Name :=
  Id.run do
    let env := env.setExporting false
    let mut bodies : NameMap Name := {}
    for fn in own ++ (declExt.getState env).toList.map (·.2) do
      for c in bodyConsts env fn do
        bodies := bodies.insert c fn.name
    let mut todo := e.getUsedConstants.toList
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail
      if seen.contains c || isLeanConst env c then
        continue
      seen := seen.insert c
      if let some fn := bodies.find? c then
        return some fn
      if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then
        todo := todo ++ v.getUsedConstants.toList
    return none

/-- Reduce `e`, a value that must be known before the program runs, with every definition
unfolded. A value that depends on the body of a Millipede function is refused first, because it
would make the declaration that holds it depend on that body, which every other function sees
only through its declaration. The functions in `own` count too, as the one being declared. -/
def reduceStatic (e : Expr) (own : List FnDecl := []) : MetaM Expr := do
  let e ← instantiateMVars e
  if let some fn := bodyReached? (← getEnv) own e then
    throwError "this value must be known before the program runs, but it depends on the body of \
      `{fn}`, which another function sees only through its declaration:{indentExpr e}"
  withTransparency .all <| reduce e

/-- The first tactic block in `stx`: a `by` block, written alone or in `show … by`, an assumption
`‹t›`, which is one, or a `by_elab` term. -/
partial def tacticBlock? (stx : Syntax) : Option Syntax :=
  match stx with
  | .atom _ v => if v == "by" || v == "‹" || v == "by_elab" then some stx else none
  | .node _ _ args => args.findSome? tacticBlock?
  | _ => none

/-- Refuse the command `stx`, which declares a Millipede function or program, when it holds a
tactic block. A tactic runs while the declaration is elaborated and can unfold any body, as
`with_unfolding_all decide` does, and choose a term from what it finds, so a type, a length, a
cost or a contract would depend on a body while the term left names no function, and no check
of that term could find it. -/
def refuseTacticBlocks (stx : Syntax) (cmd : String) : CoreM Unit := do
  if let some t := tacticBlock? stx then
    throwErrorAt t "a tactic block is not part of `{cmd}`: it runs while the declaration is \
      elaborated, where it could read the body of another function and leave only what it chose; \
      write the value as a term"

/-- Run `x` with the bodies of every Millipede function sealed: the elaborator's reduction, even
under `with_unfolding_all`, does not unfold a constant that holds a normal form or a Core term, so
a type, a length, a cost or a contract elaborated in `x` does not reach a body by unfolding it.
The kernel, as `decide +kernel` uses it, and the reduction of a `match` under a tactic that
unfolds everything still can, which is why `refuseTacticBlocks` refuses every tactic block. -/
def withSealedBodies {α : Type} (x : TermElabM α) : TermElabM α := do
  let env ← getEnv
  let fns := (declExt.getState env).toList.map (·.2)
  let sealedNames : NameSet :=
    fns.foldl (init := {}) fun s fn => (bodyConsts env fn).foldl NameSet.insert s
  withCanUnfoldPred
      (fun cfg info =>
        if sealedNames.contains info.name then pure false else canUnfoldDefault cfg info)
      x

/-- Reduce the index `e` of a user type in the public view, as every module that names the type
sees it, so that the module that defines a function and its importers compute the same index.
A definition whose value is not exposed stays as its name. An index that names a constant private
to this module is refused, because no importer could name it. -/
def reduceIndex (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let pub := (← getEnv).setExporting true
  if let some c := e.getUsedConstants.find? (!pub.contains ·) then
    throwError "the index{indentExpr e}\nnames `{c}`, which is private to this module, but every \
      module that names the type must see its indices alike"
  withExporting (reduceStatic e)

/-- The static `Nat` represented by `e`, below `holeBase` or as a generic size hole. -/
def staticNat? (e : Expr) : MetaM (Option Nat) :=
  return (e.nat? <|> e.rawNatLit?).filter (· < Core.Generic.holeBase) <|> (← sizeHole? e)

/-- Evaluate a `Nat` term known before the program runs, such as a numeral or a `Nat` constant,
to its value. -/
def evalStaticNat (stx : Term) : CheckM Nat := do
  let e ← withoutErrToSorry <| elabTermEnsuringType stx (some (mkConst ``Nat))
  synthesizeSyntheticMVarsNoPostponing
  let e ← withRef stx <| reduceStatic e
  let some n ←
    staticNat?
        e | throwErrorAt stx "this size must be known before the program runs, but it is{indentExpr e}"
  pure n

def primMTys : List (Name × MTy) :=
  [(``UInt64, .u64), (``UInt8, .u8), (``Int64, .i64), (``UInt32, .u32), (``Int32, .i32),
    (``Bool, .bool), (``Nat, .usize), (``Unit, .unit), (``PUnit, .unit)]

mutual
/-- The Millipede type of a Lean type: a scalar, `Unit`, `Arr`, `Result`, a pair, a structure or
an enum, whose fields and constructors' fields are Millipede types, applied to its indices, or a
refinement type. A structure's fields whose types are propositions are ghost data and left out.
Each of these is recognised by its constant, so an alias of one, by `open … renaming` or an
`abbrev`, is the same type. -/
partial def mtyOfExpr (e : Expr) : MetaM MTy := do
  let e ← instantiateMVars e
  if let some ty← paramTy? e then
    return ty
  if let some (_, ty) := primMTys.find? (e.isConstOf ·.1) then
    return ty
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``Millipede.Arr, 2 | some ``Vector, 2 =>
    let n ← reduceStatic args[1]!
    let some n ←
      staticNat?
          n | throwError "the length of an array must be known before the program runs, but it is{indentExpr n}"
    return .arr (← mtyOfExpr args[0]!) n
  | some ``Millipede.Result, 2 =>
    return .result (← mtyOfExpr args[0]!) (← mtyOfExpr args[1]!)
  | some ``Prod, 2 =>
    return .pair (← mtyOfExpr args[0]!) (← mtyOfExpr args[1]!)
  | some c, _ =>
    let env ← getEnv
    unless isStructure env c || (env.find? c matches some (.inductInfo _)) do
      -- a refinement type, an `abbrev` of a `Subtype`, is a structure of one field, its value
      if args.isEmpty then
        if let some base← refinementBase? c then
          return .struct { decl := c } [(`val, ← mtyOfExpr base)]
      -- any other reducible definition, such as an `abbrev` of a Millipede type, is that type
      if let some ty← withReducible (unfoldDefinition? e) then
        unless ty.isAppOf ``Subtype do
          return ← mtyOfExpr ty
      throwError "`{c}` is not a Millipede type"
    let params := (← getConstInfoInduct c).numParams
    unless args.size == params do
      throwError "`{c}` takes {params} indices, but it is given {args.size}"
    userTyOf (← userHead c e args reduceIndex)
  | _, _ =>
    throwError "this type is not a Millipede type:{indentExpr e}"
/-- The Millipede type of the user type with head `head`: its fields, or its constructors with
their payloads, at the type's arguments, of which only its type and size parameters change them. -/
partial def userTyOf (head : TyHead) : MetaM MTy := do
  let c := head.decl
  let args := (← head.typeIn).getAppArgs
  if isStructure (← getEnv) c then
    return .struct head
        (← (← structFieldTypesAt c args).mapM fun (f, t) => return (f, ← mtyOfExpr t))
  let ctors ←
    (← ctorFieldTypesAt c args).mapM fun (ctor, fields) => do
        let ts ← fields.mapM fun (f, t) => return (f, ← mtyOfExpr t)
        return (ctor,
            match ts with
            | [] => none
            | [(_, t)] => some t
            | _ => some (ctorPayload ctor ts))
  if ctors.length < 2 then
    throwError "an enum has at least two constructors"
  return .enum head ctors
end

/-- The Millipede type of `e`, the type that Lean elaborates `stx` to, with an error at `stx`. -/
def mtyAt (stx : Syntax) (e : Expr) : MetaM MTy :=
  try mtyOfExpr e catch ex => throwErrorAt stx ex.toMessageData

/-- Read a type written in a signature or a `let`: a slice type, a reference type `&mut T` or `&T`,
or a Lean type that is a Millipede type, which Lean elaborates and `mtyOfExpr` reads. -/
partial def checkType (stx : Term) : CheckM MTy := do
  if let some ty← sliceType? stx checkType then
    return ty
  if let some (exclusive, target)← refType? stx then
    return .ref exclusive (← checkType target)
  mtyAt stx (← elabTypeAt stx)

/-! ## Expressions -/

/-- Strip outer parentheses from a term. -/
partial def unwrapParens : Term → Term
  | `(($t)) => unwrapParens t
  | t => t

/-- Whether an expression is a numeral, a character literal, or one in parentheses, whose type
comes from its context. -/
def isNumeral (stx : Term) : Bool :=
  match unwrapParens stx with
  | `(-$t) => t.raw.isNatLit?.isSome
  | t => t.raw.isNatLit?.isSome || t.raw.isCharLit?.isSome

/-- The scalar of a type, or an error at `stx` naming what was expected. -/
def expectScalar (stx : Syntax) (ty : MTy) (what : String) : CheckM Core.Scalar :=
  match ty with
  | .scalar s => pure s
  | _ => throwErrorAt stx "{what} must be a scalar, but it has type {ty.display}"

/-- Check that an expression has the type expected of it. -/
def expectTy (stx : Syntax) (expected : MTy) (e : Ex) : CheckM Ex := do
  if e.ty == expected then
    return e
  throwErrorAt stx "this expression has type {e.ty.display}, but {expected.display} is expected"

/-- The scalar literal of a Lean constant that `stx` names when it is a scalar or `Nat` or
`Char` constant, or none when it is not. When `forConv` holds, a `Nat` or `Char` constant
defaults to `usize` (`u64` for `Char`) without failing `scalarBound` yet so a trailing scalar
conversion such as `.toUInt64` can widen it before bounds are checked. -/
def constLiteral? (stx : Syntax) (expected : Option MTy) (forConv : Bool := false) :
    CheckM (Option Ex) := do
  let some n ← (try some <$> realizeGlobalConstNoOverload stx catch _ => pure none) | return none
  let ty := (← getConstInfo n).type
  let id := mkCIdent n
  let eval (s : Core.Scalar) (tm : CheckM Term) : CheckM (Option Ex) :=
    return some (.lit s (← withRef stx do evalStaticNat (← tm)))
  for (c, s, conv) in
    [(``UInt64, Core.Scalar.u64, ``UInt64.toNat), (``UInt8, .u8, ``UInt8.toNat),
     (``UInt32, .u32, ``UInt32.toNat), (``Bool, .bool, ``Bool.toNat)] do
    if ty.isConstOf c then return ← eval s `($(mkCIdent conv) $id)
  for (c, s) in [(``Int64, Core.Scalar.i64), (``Int32, .i32)] do
    if ty.isConstOf c then return ← eval s `(($id : $(mkCIdent c)).toBitVec.toNat)
  for (c, dflt, cast) in
    [(``Char, Core.Scalar.u64, fun x => `(Char.toNat $x)), (``Nat, .usize, fun x => pure x)] do
    if ty.isConstOf c then
      let s := match expected with | some (.scalar s) => s | _ => dflt
      let v ← withRef stx do evalStaticNat (← cast id)
      if !forConv && v ≥ scalarBound s then
        throwErrorAt stx "the numeral {v} does not fit in {(MTy.scalar s).display}"
      return some (.lit s v)
  return none

/-- The value of the hex digit `c`, if it is one. -/
def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else
    if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

/-- The bytes that a string literal stands for, or none when `stx` is not one. The bytes of
`"text"` are its UTF-8 encoding. Each character of `#b"…"` is ASCII and is its own byte, and an
escape stands for its character, which must be below 256, so `\xNN` is the byte `NN`. `#x"…"` is
pairs of hex digits, with whitespace ignored. A malformed literal is an error at its position. -/
def literalBytes? (stx : Syntax) : Except (Syntax × String) (Option (List Nat)) := do
  if let some text := stx.isStrLit? then
    return some (text.toUTF8.toList.map (·.toNat))
  let lit := stx[1]
  if stx.isOfKind ``Millipede.Syntax.byteStr then
    let (some raw, some text) := (lit.isLit? strLitKind, lit.isStrLit?) | return none
    if raw.toList.any (·.toNat ≥ 128) then
      throw (lit, "a byte string holds only ASCII characters; write any other byte as `\\xNN`")
    if text.toList.any (·.toNat ≥ 256) then
      throw (lit, "a byte string holds no character above `\\xff`, which is not a byte")
    return some (text.toList.map (·.toNat))
  if stx.isOfKind ``Millipede.Syntax.hexStr then
    let some text := lit.isStrLit? | return none
    let values ←
      (text.toList.filter (!·.isWhitespace)).mapM fun c =>
          match hexDigit? c with
          | some v => pure v
          | none => throw (lit, s!"`{c}` is not a hex digit")
    if values.length % 2 != 0 then
      throw (lit, s!"a hex string has an even number of digits, but this one has {values.length}")
    let rec pairs : List Nat → List Nat
      | hi :: lo :: rest => (16 * hi + lo) :: pairs rest
      | _ => []
    return some (pairs values)
  return none

/-- The bytes of the string literal `stx`, or none when it is not one, with a malformed literal
refused at its position. -/
def literalBytes (stx : Syntax) : CheckM (Option (List Nat)) :=
  match literalBytes? stx with | .ok b? => pure b? | .error (ref, msg) => throwErrorAt ref msg

/-- Outside a body, as in a contract, `#b"…"` and `#x"…"` are the `Vector UInt8 n` of their
bytes. -/
@[macro Millipede.Syntax.byteStr, macro Millipede.Syntax.hexStr]
def expandByteString : Macro := fun stx =>
  match literalBytes? stx with
  | .ok (some bytes) =>
    let elems := bytes.toArray.map (Syntax.mkNumLit <| toString ·)
    `((#v[$elems,*] : Vector UInt8 $(Syntax.mkNumLit (toString bytes.length))))
  | .ok none => Macro.throwUnsupported
  | .error (ref, msg) => Macro.throwErrorAt ref msg

/-- A piece of an array literal written with sugar: elements written out, `bytes` when they are a
string literal's, or the element that `.replicate _ x` copies as often as the type expected
leaves room for. -/
inductive Piece where
  | elems (xs : Array Term) (bytes : Bool)
  | fill (x : Term)

/-- The pieces of an array literal written with sugar, or none when `stx` is not one. The sugar is
a string literal, `.replicate n x` or `Vector.replicate n x` with `n` a numeral or `_` and `x` a
numeral or a character, and `a ++ b`, which joins these and `#v[…]`. -/
partial def pieces? (stx : Term) (inner : Bool := false) : CheckM (Option (List Piece)) := do
  if let some bytes← literalBytes stx then
    return some [.elems (bytes.toArray.map fun b => Syntax.mkNumLit (toString b)) true]
  let fill (n x : Term) : CheckM (Option (List Piece)) := do
    unless isNumeral x do
      throwErrorAt x "`replicate` copies a numeral or a character"
    if n.raw.isOfKind ``Lean.Parser.Term.hole then
      return some [.fill x]
    let some k := n.raw.isNatLit? | throwErrorAt n "the count of `replicate` is a numeral or `_`"
    return some [.elems (Array.replicate k x) false]
  match stx with
  | `(#v[$xs,*]) =>
    return if inner then some [.elems xs.getElems false] else none
  | `(.$f:ident $n $x) =>
    if f.getId == `replicate then
      fill n x
    else
      return none
  | `($f:ident $n $x) =>
    if f.getId == `Vector.replicate then
      fill n x
    else
      return none
  | `($a ++ $b) =>
    let (some pa, some pb) := (← pieces? a true, ← pieces? b true)
      | throwErrorAt stx "`++` joins string literals, `#v[…]` and `.replicate n x`"
    return some (pa ++ pb)
  | _ =>
    return none

/-- A numeral of scalar type `s`, checked to be below the type's bound. -/
def scalarLit (stx : Syntax) (s : Core.Scalar) (v : Nat) : CheckM Ex := do
  if s == .bool then
    throwErrorAt stx "a numeral is not a Bool"
  if v < scalarBound s then
    return .lit s v
  -- a size parameter, which only a section variable gives
  if s == .usize && stx.isNatLit?.isNone && (← sizeParamName? v).isSome then
    return .lit s v
  throwErrorAt stx "the numeral {v} does not fit in {(MTy.scalar s).display}"

/-- The constant that the callee `f` of a call names as Lean resolves it, or none when it names no
single constant. A built-in such as `min` or `replace` is recognised by this constant, so it is
recognised under any name that `open` gives it. A variable of `ctx` shadows every constant, as in
Lean, and a body does not call a variable. -/
def calleeConst? (ctx : CheckCtx) (f : Ident) : CheckM (Option Name) := do
  let head := f.getId.components.headD .anonymous
  if (ctx.find? head).isSome then
    throwErrorAt f "`{head}` is a variable, which shadows every function of its name and is not \
      called"
  try
    some <$> resolveGlobalConstNoOverload f
  catch _ =>
    pure none

/-- The run-time value `e` and the static bound `N` of an expression `min e N`, which bounds a
loop or a value known only at run time. -/
def minArgs? (ctx : CheckCtx) (stx : Term) : CheckM (Option (Term × Term)) := do
  let `($f:ident $e $n) := stx | return none
  return if (← calleeConst? ctx f) == some ``Min.min then some (e, n) else none

/-- The expression that reads a variable. A reference variable or an alias reads the place it
names. -/
def varEx (v : VarInfo) : Ex :=
  match v.alias?, v.ty with
  | some p, _ => .read p
  | none, .ref _ target => .read (.deref (.var v.id v.name v.ty) target)
  | none, ty => .var v.id v.name ty

/-- Refuse a write of the place `stx` names when it is read only: a part of the element of a loop
over `a` or `&a`, or of a use of an accessor whose result is a shared reference. -/
partial def refuseReadOnly (ctx : CheckCtx) (stx : Term) : CheckM Unit := do
  match stx with
  | `(($t)) | `($t[$_]) => refuseReadOnly ctx t
  | `($t.$_:ident) => refuseReadOnly ctx t
  | `($f:ident $_*) =>
    if let some acc ← resolveAccessor? f then
      if acc.result matches .ref false _ then
        throwErrorAt stx "`{acc.name}` gives a shared reference, through which nothing is written"
  | `($x:ident) =>
    if let some v := ctx.find? (x.getId.components.headD .anonymous) then
      if v.alias?.isSome && !v.mutable then
        throwErrorAt stx (if v.letAlias then
            m!"`{v.name}` names a place through a shared borrow, through which \
              nothing is written; borrow it with `&mut` to write it"
          else m!"`{v.name}` is an element of a loop over a shared array, through which \
            nothing is written; loop over `&mut` the array to write it")
  | _ => pure ()

/-- The name, optional type annotation, value, and mutability of a `let` statement. -/
def letDeclParts? (stx : Syntax) : Option (Name × Option Term × Term × Bool) :=
  match stx with
  | `(doElem| let $x:ident := $e) => some (x.getId, none, e, false)
  | `(doElem| let mut $x:ident := $e) => some (x.getId, none, e, true)
  | `(doElem| let $x:ident : $t := $e) => some (x.getId, some t, e, false)
  | `(doElem| let mut $x:ident : $t := $e) => some (x.getId, some t, e, true)
  | _ => none

/-- The parts of a `let` that binds a borrow, `let x := &p` or `let x := &mut p`, with `mut` or a
type or neither. -/
def refLet? (stx : Syntax) : Option (Name × Option Term × Term) := do
  let (x, t?, e, _) ← letDeclParts? stx
  guard (e matches `(&mut $_) | `(&$_))
  return (x, t?, e)

/-- The parts of a `let` that binds a double borrow, `let (x, y) := &mut (p, q)` or
`let (x, y) := (&mut p, &mut q)`. -/
def refPairLet? (stx : Syntax) : Option (Name × Name × Term × Term) :=
  match stx with
  | `(doElem| let ($x:ident, $y:ident) := &mut ($p:term, $q:term)) => some (x.getId, y.getId, p, q)
  | `(doElem| let ($x:ident, $y:ident) := (&mut $p:term, &mut $q:term)) =>
    some (x.getId, y.getId, p, q)
  | _ => none

/-- Whether two checked places are syntactically identical. -/
partial def samePl : Pl → Pl → Bool
  | .var id1 _ _, .var id2 _ _ => id1 == id2
  | .field b1 k1 _ _, .field b2 k2 _ _ => k1 == k2 && samePl b1 b2
  | .index b1 i1 _, .index b2 i2 _ => samePl b1 b2 && sameIdx i1 i2
  | .deref b1 _, .deref b2 _ => samePl b1 b2
  | _, _ => false
where sameIdx : Ex → Ex → Bool
    | .var id1 _ _, .var id2 _ _ => id1 == id2
    | .lit s1 v1, .lit s2 v2 => s1 == s2 && v1 == v2
    | _, _ => false

/-- Refuse a call that borrows the same place exclusively twice, or borrows a variable
exclusively while a later exclusive borrow in the same call uses that variable as an index. -/
def checkCallMutPlaces (stx : Syntax) (args : List Ex) : CheckM Unit := do
  let mut mutPlaces : List Pl := []
  for a in args do
    if let .borrow true p := a then
      if mutPlaces.any (samePl p) then
        throwErrorAt stx "a double borrow of one place twice"
      if mutPlaces.any fun prev => p.indexIds.contains prev.root.2 then
        throwErrorAt stx "a mutable borrow cannot also index another mutable borrow in the same call"
      mutPlaces := p :: mutPlaces

/-- The constructors of an enum type with their payload types, in order, and the type's Lean
name. `Result` is the enum whose constructor 0 is `ok` and constructor 1 is `err`. -/
def enumCtors? : MTy → Option (List (Name × MTy))
  | .enum _ ctors => some (ctors.map fun (c, p) => (c, p.getD .unit))
  | .result errTy okTy => some [(``Millipede.Result.ok, okTy), (``Millipede.Result.err, errTy)]
  | _ => none

/-- The scalar type and number of a literal that is not a generic size placeholder. -/
def concreteLit? : Ex → Option (Core.Scalar × Nat)
  | .lit s v => if s == .usize && Core.Generic.holeBase ≤ v then none else some (s, v)
  | _ => none

/-- The constant operands of `a` and `b` when both are concrete literals of `s` within 32-bit
`usize` bounds. -/
def concretePair? (s : Core.Scalar) (a b : Ex) : Option (Nat × Nat) := do
  let (sa, va) ← concreteLit? a
  let (sb, vb) ← concreteLit? b
  guard
      (sa == s && sb == s && !(s == .usize && (scalarBound .usize ≤ va || scalarBound .usize ≤ vb)))
  pure (va, vb)

/-- Fold a binary operation on two constant literals when Core defines the operation independently
of target word width, leaving operations whose obligation fails unfolded. -/
def foldBin? (op : BinOp) (s : Core.Scalar) (a b : Ex) : Option Ex := do
  let (va, vb) ← concretePair? s a b
  match Core.BinOp.apply .w32 op s va vb with
  | some (.scalar rs rv) =>
    some (.lit rs rv)
  | _ =>
    none

/-- Fold a checked operation on two constant literals when the result does not depend on target
word width (`usize` addition and multiplication are left unfolded when they would overflow `usize`
on 32 bits). -/
def foldChecked? (op : CheckedOp) (s : Core.Scalar) (a b : Ex) : Option Ex := do
  let (va, vb) ← concretePair? s a b
  match Core.CheckedOp.apply .w32 op s va vb with
  | some (.ok (.scalar _ v)) =>
    some (.ctor (.result .unit (.scalar s)) 0 ``Millipede.Result.ok (.lit s v))
  | some (.err .unit) =>
    if s == .usize && op != .sub then
      none
    else
      some (.ctor (.result .unit (.scalar s)) 1 ``Millipede.Result.err .unit)
  | _ =>
    none

/-- Build a scalar conversion unary expression, folding concrete constant operands when Core defines
the conversion and its result fits the target scalar type. -/
def mkUnConv (op : UnOp) (s t : Core.Scalar) (e : Ex) : Ex :=
  let folded : Option Ex := do
    let (se, v) ← concreteLit? e
    guard (se == s && !(op == UnOp.toU64 && scalarBound .u64 ≤ v))
    let .scalar rt rv ← Core.UnOp.apply .w32 op s v | none
    guard (rt == t)
    pure (Ex.lit t rv)
  folded.getD (.un op s t e)

/-- True when `stx` is an anonymous constructor `⟨…⟩`, optionally parenthesised or given a type
ascription. -/
partial def anonCtor? : Term → Bool
  | `(($t)) => anonCtor? t
  | `(($t : $_)) => anonCtor? t
  | `(⟨$_args,*⟩) => true
  | _ => false

/-- True when checking `stx` waits for an expected type because its own type comes from the
context. -/
partial def needsExpected (stx : Term) : Bool :=
  stx.raw.isNatLit?.isSome || stx.raw.isCharLit?.isSome ||
    match stx with
    | `(($t)) => needsExpected t
    | `(⟨$_args,*⟩) => true
    | `(&$p) => needsExpected p && anonCtor? p
    | _ => false

/-- Scalar conversion member table: member name, target scalar, and narrowing `UnOp` when any. -/
def scalarConvTable : List (Name × Core.Scalar × Option UnOp) :=
  [(`toUsize, .usize, some .toUsize), (`toUInt64, .u64, some .toU64), (`toUInt8, .u8, some .toU8),
    (`toInt64, .i64, none), (`toUInt32, .u32, none), (`toInt32, .i32, none)]

/-- The scalar conversion for member `f` on scalar `s`: `some none` when `toUsize` is a no-op on
`usize`, `some (some (op, target))` for a supported conversion, or `none` otherwise. -/
def scalarConv? (f : Name) (s : Core.Scalar) : Option (Option (UnOp × Core.Scalar)) := do
  guard (s != .bool)
  if f == `toUsize && s == .usize then
    return none
  let (_, target, narrow?) ← scalarConvTable.find? (·.1 == f)
  guard (s != target)
  let op :=
    match narrow?, s with
    | some op, .usize | some op, .u64 | some op, .u8 => op
    | _, _ => .conv target
  return some (op, target)

/-- Bind a temporary expression into the pending statement queue and return its variable id. -/
def pushTempId (name : Name) (e : Ex) : CheckM Nat := do
  let id ← freshId
  modifyEnv (requireExt.modifyState · (.letDecl id name e.ty false e :: ·))
  return id

inductive BinForm
  | arith (op : BinOp)
  | checked (op : CheckedOp)
  | cmp (op : BinOp) (swap : Bool := false)
  | bool (isAnd : Bool)

def binOpMap : NameMap BinForm :=
  [(``«term_+_», BinForm.arith .add), (``«term_-_», .arith .sub), (``«term_*_», .arith .mul),
        (``«term_/_», .arith .div), (``«term_%_», .arith .mod),
        (``Millipede.Syntax.«term_+%_», .arith .addW),
        (``Millipede.Syntax.«term_-%_», .arith .subW),
        (``Millipede.Syntax.«term_*%_», .arith .mulW), (``«term_&&&_», .arith .band),
        (``«term_|||_», .arith .bor), (``«term_^^^_», .arith .bxor), (``«term_<<<_», .arith .shl),
        (``«term_>>>_», .arith .shr), (``Millipede.Syntax.«term_+?_», .checked .add),
        (``Millipede.Syntax.«term_-?_», .checked .sub),
        (``Millipede.Syntax.«term_*?_», .checked .mul), (``«term_==_», .cmp .eq),
        (``«term_!=_», .cmp .ne), (``«term_≠_», .cmp .ne), (``«term_<_», .cmp .lt),
        (``«term_≤_», .cmp .le), (``«term_>_», .cmp .lt true), (``«term_≥_», .cmp .le true),
        (``«term_&&_», .bool true), (``«term_||_», .bool false)].foldl
    (fun m (k, v) => m.insert k v) {}

/-- Require a non-Bool scalar type, throwing `what` or an arithmetic-on-Bool error at `ref`. -/
def expectNonBoolScalar (ref : Syntax) (ty : MTy) (what : String) : CheckM Core.Scalar := do
  let s ← expectScalar ref ty what
  if s == .bool then
    throwErrorAt ref "arithmetic does not apply to Bool"
  return s

/-- Bit-preserving scalar reinterpretation functions and their source/target scalar types. -/
def bitsConvTable : List (Name × Core.Scalar × Core.Scalar) :=
  [(``Millipede.bitsToInt64, .u64, .i64), (``Millipede.bitsToUInt64, .i64, .u64),
    (``Millipede.bitsToInt32, .u32, .i32), (``Millipede.bitsToUInt32, .i32, .u32)]

mutual

/-- Check `args` against `tys` when their counts match, throwing `err` otherwise. -/
partial def checkFieldList (ctx : CheckCtx) (ref : Syntax) (err : String) (tys : List MTy)
    (args : Array Term) : CheckM (List Ex) := do
  unless args.size == tys.length do throwErrorAt ref "{err}"
  (args.toList.zip tys).mapM fun (a, fty) => checkExpr ctx a (some fty)

/-- Check the application of a constructor: a structure's `mk`, or a constructor of an enum or
of `Result`, whose type comes from the expected type. Returns `none` when `f` names no
constructor. -/
partial def ctorApp? (ctx : CheckCtx) (f : Syntax) (args : Array Term) (expected : Option MTy) :
    CheckM (Option Ex) := do
  let name? ← match f with
    | `(.$c:ident) =>
      match expected with
      | some (.enum head _) => pure (some (head.decl ++ c.getId))
      | some (.result ..) => pure (some (``Millipede.Result ++ c.getId))
      | _ => throwErrorAt f "the type of this constructor must be known from its context"
    | _ => try pure (some (← realizeGlobalConstNoOverload f)) catch _ => pure none
  let some name := name? | return none
  let some (.ctorInfo info) := (← getEnv).find? name | return none
  let ty ← if info.induct == ``Millipede.Result then
      match expected with
      | some ty@(.result ..) => pure ty
      | _ => throwErrorAt f "the type of this `Result` must be known from its context"
    else match expected with
      -- a type with indices takes them from the context
      | some ty@(.struct head _) | some ty@(.enum head _) =>
        if head.decl == info.induct then pure ty else mtyOfExpr (mkConst info.induct)
      | _ => mtyOfExpr (mkConst info.induct)
  match ty with
  | .struct _ fields =>
    return some (.mk ty (← checkFieldList ctx f
      s!"`{name}` takes {fields.length} fields, but {args.size} are given" (fields.map (·.2)) args))
  | _ =>
    let some ctors := enumCtors? ty | throwErrorAt f "`{name}` is not a Millipede constructor"
    let some tag := ctors.findIdx? (·.1 == name) | throwErrorAt f "unknown constructor"
    let payloadTy := ctors[tag]!.2
    let payload ← match ctorFields? name payloadTy, args.toList with
      | some fields, _ =>
        .mk payloadTy <$> checkFieldList ctx f
          s!"`{name}` takes {fields.length} fields, but {args.size} are given" (fields.map (·.2)) args
      | none, [] => pure Ex.unit
      | none, [a] => checkExpr ctx a (some payloadTy)
      | none, _ => throwErrorAt f "`{name}` takes one field"
    return some (.ctor ty tag name payload)

/-- Check an expression against an optional expected type. -/
partial def checkExpr (ctx : CheckCtx) (stx : Term) (expected : Option MTy) : CheckM Ex := do
  if let some (v, what) := (stx.raw.isNatLit?.map (·, "a numeral")) <|>
      (stx.raw.isCharLit?.map (·.toNat, "a character")) then
    let s ← match expected with | some ty => expectScalar stx ty what | none => pure .u64
    return ← scalarLit stx s v
  -- a negative numeral is an `Int64` or an `Int32`, held as its two's-complement bits
  if let `(-$t) := stx then
    if let some v := t.raw.isNatLit? then
      let s ← match expected with
        | some ty => expectScalar stx ty "a numeral"
        | none => pure .i64
      unless s.signed do
        throwErrorAt stx "a negative numeral is signed, but {(MTy.scalar s).display} is expected"
      let bits := s.shiftBits
      unless v ≤ 2 ^ (bits - 1) do
        throwErrorAt stx "the numeral -{v} does not fit in {(MTy.scalar s).display}"
      return .lit s ((2 ^ bits - v) % 2 ^ bits)
  if let some pieces ← pieces? stx then return ← sugarLiteral ctx stx pieces expected
  let e ← checkExprCore ctx stx expected
  expected.elim (pure e) fun ty => (coerceSlice ty e).elim (expectTy stx ty e) pure

/-- Check an array literal written with sugar as the array literal `#v[…]` of its elements. A
`.replicate _ x` fills what the expected array's length leaves. With no array expected, the bytes
of a string literal are `UInt8`, so that `let s := "…"` has the type `Arr UInt8 n`. -/
partial def sugarLiteral (ctx : CheckCtx) (stx : Syntax) (pieces : List Piece)
    (expected : Option MTy) : CheckM Ex := withRef stx do
  let known := pieces.foldl (fun k p => match p with | .elems xs _ => k + xs.size | .fill _ => k) 0
  let count ← match pieces.countP (· matches .fill _), expected with
    | 0, _ => pure 0
    | 1, some (.arr _ n) => pure (n - known)
    | 1, _ => throwErrorAt stx "`.replicate _ x` takes its count from the array type expected"
    | _, _ => throwErrorAt stx "only one `.replicate _ x` may take its count from the type"
  let elems := pieces.foldl (init := #[]) fun acc p => match p with
    | .elems xs _ => acc ++ xs
    | .fill x => acc ++ Array.replicate count x
  let bytes := pieces.any (· matches .elems _ true)
  if elems.isEmpty then
    throwErrorAt stx (if bytes then "a string literal needs at least one byte"
      else "an array literal needs at least one element")
  let elems ← match expected, bytes with
    | some ty@(.arr elem n), true =>
      unless elem == .u8 do
        throwErrorAt stx "a string literal is an array of bytes, but {ty.display} is expected"
      unless n == elems.size do
        throwErrorAt stx "this literal has {elems.size} bytes, but {ty.display} has {n}"
      pure elems
    | _, true => pure (elems.set! 0 (← `(($(elems[0]!) : UInt8))))
    | _, false => pure elems
  checkExpr ctx (← `(#v[$elems,*])) expected

/-- The part of the checker that the checks of slices and readers call back. -/
partial def sliceChecker (ctx : CheckCtx) : SliceChecker :=
  { expr := checkExpr ctx, place := checkPlace ctx,
    var? := fun n => (ctx.find? n).map fun v =>
      { id := v.id, ty := v.ty, mutable := v.mutable, target? := v.target? },
    refuse := refuseReadOnly ctx }

/-- Check an expression that is not a numeral. -/
partial def checkExprCore (ctx : CheckCtx) (stx : Term) (expected : Option MTy) : CheckM Ex := do
  if let some e ← sliceExpr? (sliceChecker ctx) stx then return e
  if stx.raw.getNumArgs == 3 then
    if let some form := binOpMap.find? stx.raw.getKind then
      let (a, b) : Term × Term := (⟨stx.raw[0]⟩, ⟨stx.raw[2]⟩)
      return ← match (form : BinForm) with
        | .arith op => arith ctx op a b expected
        | .checked op => checkedArith ctx op a b expected
        | .cmp op swap => compare ctx op a b swap
        | .bool isAnd =>
          let a ← checkExpr ctx a (some .bool)
          let b ← checkExpr ctx b (some .bool)
          match concreteLit? a, concreteLit? b with
          | some (.bool, va), some (.bool, vb) =>
            pure (.lit .bool (if (if isAnd then va == 1 && vb == 1 else va == 1 || vb == 1) then 1 else 0))
          | _, _ => pure (if isAnd then .and a b else .or a b)
  let dotCtor (c : Ident) (head : Syntax) (args : Array Term) : CheckM Ex := do
    let some e ← ctorApp? ctx head args expected | throwErrorAt c "unknown constructor"
    return e
  match stx with
  | `(($t)) => checkExpr ctx t expected
  | `(($t : $ty)) => checkExpr ctx t (some (← checkType ty))
  | `(()) => return .unit
  | `(!$a) =>
    let a ← checkExpr ctx a (some .bool)
    if let some (.bool, v) := concreteLit? a then return .lit .bool (1 - v)
    return .un .not .bool .bool a
  | `(~~~$a) =>
    let a ← checkExpr ctx a expected
    let s ← expectScalar stx a.ty "the operand of ~~~"
    if s == .bool || s == .usize then throwErrorAt stx "~~~ applies to words and bytes"
    if let some (_, v) := concreteLit? a then
      if let some (.scalar _ rv) := Core.UnOp.apply .w32 .not s v then return .lit s rv
    return .un .not s s a
  | `(if $c then $a else $b) =>
    let c ← checkExpr ctx c (some .bool)
    let a ← checkExpr ctx a expected
    return .ite c a (← checkExpr ctx b (some a.ty)) a.ty
  | `(#v[$xs,*]) =>
    let elemTy? := match expected with | some (.arr elem _) => some elem | _ => none
    let xs := xs.getElems
    if xs.isEmpty then throwErrorAt stx "an array literal needs at least one element"
    let first ← checkExpr ctx xs[0]! elemTy?
    let rest ← xs[1:].toArray.mapM fun x => checkExpr ctx x (some first.ty)
    return .mk (.arr first.ty xs.size) (first :: rest.toList)
  | `(&mut $p) => do refuseReadOnly ctx p; return .borrow true (← checkPlace ctx p)
  | `(&$p) =>
    -- a borrowed string literal or anonymous constructor is bound to a temporary before the
    -- statement
    let temp? ← if let some pieces ← pieces? p then some <$> sugarLiteral ctx p pieces none
      else if anonCtor? p then
        some <$> checkExpr ctx p (match expected with | some (.ref _ t) => some t | _ => none)
      else pure none
    temp?.elim (.borrow false <$> checkPlace ctx p) fun e =>
      return .borrow false (.var (← pushTempId `literal e) `literal e.ty)
  | `(⟨$args,*⟩) => match expected with
    | some ty@(.struct _ fs) =>
      .mk ty <$> checkFieldList ctx stx
        s!"this structure has {fs.length} fields, but {args.getElems.size} are given"
        (fs.map (·.2)) args.getElems
    | some ty@(.pair a b) =>
      .mk ty <$> checkFieldList ctx stx "a pair has two components" [a, b] args.getElems
    | _ => throwErrorAt stx "the type of `⟨…⟩` must be a structure known from its context"
  | `(($a, $b)) =>
    let (ea, eb) := match expected with | some (.pair a b) => (some a, some b) | _ => (none, none)
    let (a, b) := (← checkExpr ctx a ea, ← checkExpr ctx b eb)
    return .mk (.pair a.ty b.ty) [a, b]
  | `(.$c:ident) => dotCtor c stx #[]
  | `(.$c:ident $args*) => do dotCtor c (← `(.$c)) args
  | `($_[$_]) => return .read (← checkPlace ctx stx)
  | `($e.$f:ident) => checkMember ctx stx e f.getId
  | `(← $_) => throwErrorAt stx "`←` is not part of Millipede; a call is written without it"
  | `($f:ident $args*) => checkApp ctx stx f args expected
  | `($id:ident) => checkIdent ctx id expected
  | _ => throwErrorAt stx "this expression is not part of Millipede"

/-- Check a binary arithmetic operation. Both operands have the operation's type. -/
partial def arith (ctx : CheckCtx) (op : BinOp) (a b : Term) (expected : Option MTy) :
    CheckM Ex := do
  let scaling := op == .mul || op == .mulW || op == .div
  let (a', b') ← operands ctx a b (if scaling && !isNumeral a then none else expected) scaling
  if let some e ← quantArith? a op a' b' then return e
  if scaling then discard <| expectTy b a'.ty b'
  let s ← expectNonBoolScalar a a'.ty "an operand of arithmetic"
  if s == .usize && (op == .addW || op == .subW || op == .mulW) then
    throwErrorAt a "a size has no wrapping arithmetic, because its result would depend on the \
      width of a word"
  if s == .usize && (op == .band || op == .bor || op == .bxor || op == .shl || op == .shr) then
    throwErrorAt a "a size has no bitwise operations"
  if s == .u8 && (op == .shl || op == .shr) then
    throwErrorAt a "a byte is not shifted; widen it with `toUInt64` first"
  if s != .u64 && op == .mulHi then
    throwErrorAt a "`mulHi` applies to words; widen the operands with `toUInt64` first"
  return (foldBin? op s a' b').getD (.bin op s a' b')

/-- Check a checked arithmetic operation `+?`, `-?` or `*?`, whose value is a `Result`. -/
partial def checkedArith (ctx : CheckCtx) (op : CheckedOp) (a b : Term)
    (expected : Option MTy) : CheckM Ex := do
  let operandTy := match expected with | some (.result _ okTy) => some okTy | _ => none
  let (a', b') ← operands ctx a b operandTy
  let s ← expectNonBoolScalar a a'.ty "an operand of checked arithmetic"
  if s.signed then throwErrorAt a "checked arithmetic applies to unsigned types; a signed \
    type's arithmetic has the obligation that its result fits"
  unless s.hasChecked do
    throwErrorAt a "checked arithmetic applies to `UInt64`, `UInt8` and `usize`"
  return (foldChecked? op s a' b').getD (.checked op s a' b')

/-- Check a comparison, whose operands have one scalar type. With `swap` the operands are
exchanged, so that `a > b` is `b < a`. -/
partial def compare (ctx : CheckCtx) (op : BinOp) (a b : Term) (swap : Bool) : CheckM Ex := do
  let (a', b') ← operands ctx a b none
  if let some e ← quantCompare? a op a' b' then
    return if swap then (match e with | .bin op s x y => .bin op s y x | e => e) else e
  let s ← expectScalar a a'.ty "an operand of a comparison"
  if s == .bool && (op == .lt || op == .le) then throwErrorAt a "Bool values are not ordered"
  let (lhs, rhs) := if swap then (b', a') else (a', b')
  return (foldBin? op s lhs rhs).getD (.bin op s lhs rhs)

/-- Check the two operands of a binary operation, which have one type. The operand that is not a
numeral is checked first, and its type is expected of the other; a numeral beside a quantity is a
word. With `loose`, as for scaling a quantity, a second operand that is not a numeral is checked
without an expected type. -/
partial def operands (ctx : CheckCtx) (a b : Term) (expected : Option MTy) (loose := false) :
    CheckM (Ex × Ex) := do
  let numeralTy (ty : MTy) : MTy := if (quantity? ty).isSome then .u64 else ty
  if isNumeral a && !isNumeral b then
    let b' ← checkExpr ctx b expected
    let a' ← checkExpr ctx a (some (numeralTy b'.ty))
    return (a', b')
  let a' ← checkExpr ctx a expected
  let b' ← checkExpr ctx b (if isNumeral b then some (numeralTy a'.ty)
    else if loose || (quantity? a'.ty).isSome then none else some a'.ty)
  return (a', b')

/-- Check a name: a variable, a field path `p.f.g` or conversion `x.toUsize` on a variable, or a
Lean constant that takes no parameters. -/
partial def checkIdent (ctx : CheckCtx) (id : Ident) (expected : Option MTy) : CheckM Ex := do
  let name := id.getId
  if let some v := ctx.find? name then return varEx v
  let comps := name.components
  for k in [1:comps.length] do
    let (head, tail) := (comps.take (comps.length - k), comps.drop (comps.length - k))
    let base := head.foldl Name.append .anonymous
    if let some v := ctx.find? base then return ← tail.foldlM (applyMember id) (varEx v)
    if let some e ← constLiteral? (mkIdentFrom id base) none true then
      return ← applyConstConv id e tail
  if let some e ← constLiteral? id expected then return e
  if let some e ← ctorApp? ctx id #[] expected then return e
  if let some n ← (try sizeHole? (← elabTerm id none) catch _ => pure none) then
    return ← scalarLit id .usize n
  throwErrorAt id "unknown variable `{name}`"

/-- Apply member conversions to a constant literal, then enforce `usize` bounds. -/
partial def applyConstConv (ref : Syntax) (base : Ex) (members : List Name) : CheckM Ex := do
  let e ← members.foldlM (applyMember ref) base
  if let .lit .usize v := e then
    unless v < scalarBound .usize || (← sizeParamName? v).isSome do
      throwErrorAt ref "the numeral {v} does not fit in {(MTy.scalar .usize).display}"
  return e

/-- Check `e.f` for an expression `e`. -/
partial def checkMember (ctx : CheckCtx) (stx : Term) (e : Term) (f : Name) : CheckM Ex := do
  if let `($id:ident) := unwrapParens e then
    if (ctx.find? id.getId).isNone then
      if let some baseEx ← constLiteral? id none true then return ← applyConstConv stx baseEx [f]
  applyMember stx (← checkExpr ctx e none) f

/-- Apply a field or conversion `f` to a checked expression. -/
partial def applyMember (stx : Syntax) (e : Ex) (f : Name) : CheckM Ex := do
  let ty := match e.ty with | .ref _ t => t | t => t
  match f, ty with
  | _, .scalar s => match scalarConv? f s with
    | some (some (op, target)) => return mkUnConv op s target e
    | some none => return e
    | none => throwErrorAt stx "`{f}` does not apply to a value of type {ty.display}"
  | `len, .slice .. => .len <$> exToPlace stx e
  | _, .struct head _ =>
    let some path := fieldPath? (← getEnv) ty f
      | if ← isGhostField head.decl f then
          throwErrorAt stx "the field `{f}` of {ty.display} is ghost data, a proposition that \
            proofs use and a body does not read"
        throwErrorAt stx "the type {ty.display} has no field `{f}`"
    let base : Ex ← match e, path with
      | .var .., _ | .read _, _ => pure e
      | _, [(k, f, fty)] => return .proj e k f fty
      | _, _ => throwErrorAt stx "a field of a parent is taken only of a variable or of a part of one"
    return .read (path.foldl (fun p (k, f, fty) => .field p k f fty) (← exToPlace stx base))
  | _, _ => throwErrorAt stx "`{f}` does not apply to a value of type {ty.display}"

/-- The place that an expression reads, for a field or element access on it. -/
partial def exToPlace (stx : Syntax) : Ex → CheckM Pl
  | .var id name ty => pure (.var id name ty)
  | .read p => pure p
  | _ => throwErrorAt stx "a field or element is taken only of a variable or of a part of one"

/-- Check a place: a variable, a field of a place or an element of an array place. -/
partial def checkPlace (ctx : CheckCtx) (stx : Term) : CheckM Pl := do
  match stx with
  | `(($t)) => checkPlace ctx t
  | `($a[$i]) =>
    let base ← checkPlace ctx a
    match base.ty with
    | .arr elem _ | .slice _ elem =>
      return .index base (← byteIndex? ctx base.ty i <|> checkExpr ctx i (some .usize)) elem
    | ty => throwErrorAt a "only an array is indexed, but this has type {ty.display}"
  | `($e.$f:ident) => exToPlace stx (← checkExpr ctx (← `($e.$f)) none)
  | `($id:ident) => exToPlace stx (← checkIdent ctx id none)
  | `($f:ident $args*) =>
    let some p ← accessorPlace? ctx stx f args
      | throwErrorAt stx "this is not a place, which is a variable or a part of one"
    return p
  | _ => throwErrorAt stx "this is not a place, which is a variable or a part of one"

/-- A byte `i` that indexes an array of at least 256 elements, converted to a size, which needs
no obligation because every byte is in range; fails for any other index. -/
partial def byteIndex? (ctx : CheckCtx) (ty : MTy) (i : Term) : CheckM Ex := do
  let .arr _ n := ty | failure
  unless 256 ≤ n && !isNumeral i do failure
  let e ← checkExpr ctx i none
  unless e.ty == .u8 do failure
  return .un .toUsize .u8 .usize e

/-- The place a use of an accessor names, or none when `f` names no accessor. -/
partial def accessorPlace? (ctx : CheckCtx) (stx : Syntax) (f : Ident) (args : Array Term) :
    CheckM (Option Pl) := do
  let some acc ← resolveAccessor? f | return none
  unless args.size == acc.params.length do
    throwErrorAt stx "`{acc.name}` takes {acc.params.length} arguments, but {args.size} are given"
  let args ← (args.toList.zip acc.params).mapM fun (a, (_, ty)) => checkExpr ctx a (some ty)
  return some (← useAccessor stx acc args)

/-- Check an application: a call of an earlier `mp def`, or `min e n`. -/
partial def checkApp (ctx : CheckCtx) (stx : Term) (f : Ident) (args : Array Term)
    (expected : Option MTy) : CheckM Ex := do
  let callee? ← calleeConst? ctx f
  match callee?, args.size with
  | some ``Min.min, 2 =>
    let a ← checkExpr ctx args[0]! expected
    return .minLit a (← expectScalar args[0]! a.ty "the operand of min") (← evalStaticNat args[1]!)
  | some ``Millipede.mulHi, 2 => return ← arith ctx .mulHi args[0]! args[1]! expected
  | some ``Millipede.Q.conv, 1 =>
    let some target := expected
      | throwErrorAt stx "the unit that `Q.conv` converts to must be known from its context"
    return ← quantConv stx target (← checkExpr ctx args[0]! none)
  | some fn, 1 =>
    if fn == narrowName then return ← capNarrow stx (← checkExpr ctx args[0]! none) expected
    if let some (_, src, dst) := bitsConvTable.find? (·.1 == fn) then
      return .un (.convW dst) src dst (← checkExpr ctx args[0]! (some (.scalar src)))
  | _, _ => pure ()
  if callee? == some ``Millipede.replace then
    throwErrorAt stx "`replace p e` is the right side of a `let`, which binds the old value"
  if let some e ← labelCall? stx callee? args expected (checkExpr ctx) then
    return e
  if let some e ← ctorApp? ctx f args expected then
    return e
  if let some p ← accessorPlace? ctx stx f args then
    return .read p
  let some info ← resolveFn? f
    | throwErrorAt f "`{f.getId}` is not a Millipede function; only functions defined with \
        `mp def` or `mp extern` before this one are called"
  let fnName := info.name
  let params := info.surfaceParams
  let args ← readerArgs (sliceChecker ctx) params args
  if args.size != params.length then
    throwErrorAt stx "`{fnName}` takes {params.length} arguments, but {args.size} are given"
  let call ←
    if !info.generic.isEmpty then
      genericCall stx info args needsExpected fun a ty => checkExpr ctx a ty
    else
      let args ← (args.toList.zip params).mapM fun (a, (_, ty)) => checkExpr ctx a (some ty)
      pure (.call info.name info.callee info.sig args info.surfaceResult)
  if let .call _ _ _ exs _ := call then
    checkCallMutPlaces stx exs
  return call

end

/-! ## Statements -/

/-- The statements of a `do` sequence. -/
def doElems (seq : Syntax) : Array Syntax :=
  if seq.isOfKind ``Lean.Parser.Term.doSeqBracketed then seq[1].getArgs.map (·[0])
  else seq[0].getArgs.map (·[0])

/-- Whether a statement leaves its block, so that statements after it never run. -/
def St.leaves : St → Bool
  | .brk | .cont | .ret _ => true
  | _ => false

/-- The message for a form of `do` notation that Millipede refuses, by syntax kind. -/
def refusedForm? (k : SyntaxNodeKind) : Option String :=
  let loopMsg :=
    "a `while` or `repeat` loop is not part of Millipede, because every loop has a \
    bound known before the program runs; write `for i in lo...<hi`"
  let arrowMsg := "`←` is not part of Millipede; a call is written without it"
  [(``Lean.Parser.Term.doWhile, loopMsg), (``Lean.Parser.Term.doRepeat, loopMsg),
          (``Lean.Parser.Term.doRepeatUntil, loopMsg),
          (``Lean.Parser.Term.doTry,
            "`try` is not part of Millipede, which has no exceptions; a \
     function that can fail returns a `Result`"),
          (``Lean.Parser.Term.doLetArrow, arrowMsg), (``Lean.Parser.Term.doReassignArrow, arrowMsg),
          (``Lean.Parser.Term.doUnless, "`unless` is not part of Millipede; write `if !c then`"),
          (``Lean.Parser.Term.doLetElse,
            "`let ... | ...` is not part of Millipede; take a value apart with `match`")].find?
      (·.1 == k) |>.map
    (·.2)

/-- Bind a new variable in `ctx`. -/
def bindVar (ctx : CheckCtx) (name : Name) (ty : MTy) (mutable : Bool) :
    CheckM (VarInfo × CheckCtx) := do
  let v : VarInfo := { id := ← freshId, name, ty, mutable }
  return (v, ctx.push v)

/-- Whether every index of a place is a variable or a numeral, which the Core term reads without
binding a temporary. -/
def placeIndicesAtomic : Pl → Bool
  | .var .. => true
  | .field base .. | .deref base _ => placeIndicesAtomic base
  | .index base i _ => placeIndicesAtomic base && (i matches .var .. || i matches .lit ..)

/-- `ctx` with the variables that the `let`s among `sts` bind. -/
def bindLets (ctx : CheckCtx) (sts : List St) (targets : List (Nat × Pl) := []) : CheckCtx :=
  sts.foldl (init := ctx) fun ctx st =>
    match st with
    | .letDecl id name ty mutable _ =>
      ctx.push { id, name, ty, mutable, target? := targets.lookup id }
    | _ => ctx

/-- Ensure the root variable of `p` is bound in `ctx` as mutable. -/
def requireMutable (ctx : CheckCtx) (ref : Syntax) (p : Pl) (checkKnown : Bool := false) :
    CheckM Unit := do
  let (name, id) := p.root
  match ctx.vars.find? (·.id == id) with
  | none =>
    throwErrorAt ref (if checkKnown then m!"unknown variable `{name}`"
      else m!"`{name}` is not mutable; declare it with `let mut`")
  | some v =>
    unless v.mutable do throwErrorAt ref "`{name}` is not mutable; declare it with `let mut`"

/-- Extract `(root, fields)` from a static place `p` for loop-invariant view lookup. -/
partial def windowDataPath? : Pl → Option (Name × List Name)
  | .var _ n _ => some (n, [])
  | .deref (.var _ n _) _ => some (n, [])
  | .field base _ f _ => (windowDataPath? base).map fun (r, fs) => (r, fs ++ [f])
  | .deref base _ => windowDataPath? base
  | _ => none

/-- The reader and writer windows in scope in `ctx` for a loop's `invariant` clause. -/
def windowViews (ctx : CheckCtx) : Array LoopClause.WindowView :=
  Id.run do
    let k := sliceChecker ctx
    let mut seen : List Name := []
    let mut out := #[]
    for v in ctx.vars do
      if seen.contains v.name then
        continue
      let some cur := readerOf? k v.name | continue
      let some (dataRoot, fields) := windowDataPath? cur.data | continue
      seen := v.name :: seen
      out := out.push { name := v.name, isReader := cur.kind == .read, dataRoot, fields }
    return out

/-- Register an optional `invariant` clause on a loop, falling back to `dflt`. -/
def regLoopName (ctx : CheckCtx) (clause? : Option Syntax) (tag dflt : Name) : CheckM Name :=
  return (← clause?.mapM fun c => LoopClause.register c tag dflt (windowViews ctx)).getD dflt

/-- Extract `e` from `try? e` (`mpTry`, directly or wrapped in `doExpr`). -/
def bareTryExpr? (stx : Syntax) : Option Term :=
  if stx.isOfKind ``Millipede.Syntax.mpTry then some ⟨stx[1]⟩
  else
    match stx with
    | `(doElem| $e:term) =>
      if e.raw.isOfKind ``Millipede.Syntax.mpTry then some ⟨e.raw[1]⟩ else none
    | _ => none

/-- Extract `(binding?, e)` from `try? e`, `let [mut] x [: T] := try? e`, or `let _ := try? e`. -/
def tryParts? (stx : Syntax) : Option (Option (Option Name × Option Term × Bool) × Term) :=
  if let some e := bareTryExpr? stx then some (none, e)
  else
    if let some (x, t?, rhs, isMut) := letDeclParts? stx then
      (bareTryExpr? rhs.raw).map fun e => (some (some x, t?, isMut), e)
    else
      if let `(doElem| let _ := $rhs) := stx then
        (bareTryExpr? rhs.raw).map fun e => (some (none, none, false), e)
      else none

/-- Bind each named field of `base` into `let` statements, updating `ctx`. -/
def bindFieldReads (ctx : CheckCtx) (base : Pl) (fields : List (Name × MTy))
    (binders : List (Option Name)) (keepUnused : Bool := false) : CheckM (List St × CheckCtx) := do
  let mut ctx := ctx
  let mut reads : Array St := #[]
  for (((f, fty), k), x?) in fields.zipIdx.zip binders do
    let some name := x?.orElse (fun _ => if keepUnused then some `_unused else none) | continue
    let (v, ctx') ← bindVar ctx name fty false
    if name != `_unused then
      ctx := ctx'
    reads := reads.push (.letDecl v.id name fty false (.read (.field base k f fty)))
  return (reads.toList, ctx)

mutual

/-- Check a block whose value has type `valueTy`. -/
partial def checkBlock (ctx : CheckCtx) (elems : List Syntax) (valueTy : MTy) :
    CheckM (List St) := do
  match elems with
  | [] => return []
  | stx :: rest =>
    let last := rest.isEmpty
    let checkEndValue : CheckM Unit := do
      if last && valueTy != .unit then
        throwErrorAt stx "the block ends here without a value of type {valueTy.display}"
    let finish (ctx' : CheckCtx) (pre : List St) : CheckM (List St) := do
      checkEndValue
      return pre ++ (← checkBlock ctx' rest valueTy)
    if let some (binding?, e) := tryParts? stx then
      checkEndValue
      let ((scrut, okTy, fnErrTy), reqs) ← withRequires do
        let .result fnErrTy _ := ctx.result
          | throwErrorAt stx "`try?` can only be used in a function returning `Result`, but \
              {ctx.result.display} is returned"
        let expected? ← match binding? with
          | some (_, some t, _) => pure (some (.result fnErrTy (← checkType t)))
          | _ => pure none
        let scrut ← checkExpr ctx e expected?
        let .result exprErrTy okTy := scrut.ty
          | throwErrorAt e "`try?` expects a `Result`, but this expression has type {scrut.ty.display}"
        unless exprErrTy == fnErrTy do
          throwErrorAt e "`try?` expects error type {fnErrTy.display}, but this expression has \
            error type {exprErrTy.display}"
        return (scrut, okTy, fnErrTy)
      let okId ← freshId
      let errId ← freshId
      let okArm ← match binding? with
        | some (some x, _, true) =>
          let (var, ctx') ← bindVar ctx x okTy true
          let okBody ← checkBlock ctx' rest valueTy
          pure (MatchArm.mk ``Millipede.Result.ok okId (some `__mp_try_ok) okTy
            (.letDecl var.id x okTy true (.var okId `__mp_try_ok okTy) :: okBody))
        | some (some x, _, false) =>
          let ctx' := ctx.push { id := okId, name := x, ty := okTy, mutable := false }
          pure (MatchArm.mk ``Millipede.Result.ok okId (some x) okTy
            (← checkBlock ctx' rest valueTy))
        | _ =>
          pure (MatchArm.mk ``Millipede.Result.ok okId none okTy (← checkBlock ctx rest valueTy))
      let errArm := MatchArm.mk ``Millipede.Result.err errId (some `__mp_try_err) fnErrTy
        [.ret (.ctor ctx.result 1 ``Millipede.Result.err (.var errId `__mp_try_err fnErrTy))]
      return reqs ++ [.matchEnum scrut [okArm, errArm]]
    if let `(doElem| let ⟨$xs,*⟩ := $e) := stx then
      let ((sts, ctx'), reqs) ← withRequires (destructStmt ctx xs.getElems e)
      return ← finish ctx' (reqs ++ sts)
    if let some (x, y, p, q) := refPairLet? stx then
      let (ctx', reqs) ← withRequires (refPairAlias? ctx stx x y p q)
      return ← finish ctx' reqs
    if let some (x, t?, e) := refLet? stx then
      let (alias?, reqs) ← withRequires (refAlias? ctx x t? e)
      if let some ctx' := alias? then return ← finish ctx' reqs
    let savedTargets := writerTargetExt.getState (← getEnv)
    modifyEnv (writerTargetExt.setState · [])
    let ((sliced?, reqs), newTargets) ← try
      let res ← withRequires (sliceStmts? (sliceChecker ctx) stx)
      pure (res, writerTargetExt.getState (← getEnv))
    finally modifyEnv (writerTargetExt.setState · savedTargets)
    if let some sts := sliced? then return ← finish (bindLets ctx sts newTargets) (reqs ++ sts)
    -- an assignment to a guarded place is refused or tests its transition relation
    let (guarded?, reqs) ← withRequires (guardedAssign? (sliceChecker ctx) (refuseReadOnly ctx) stx)
    if let some sts := guarded? then return ← finish (bindLets ctx sts) (reqs ++ sts)
    let ((st, ctx'), reqs) ← withRequires (checkStmt ctx stx (if last then some valueTy else none))
    if st.leaves && !rest.isEmpty then throwErrorAt rest.head!
      "this statement follows a `break`, `continue` or `return` in its block and can never run"
    match st with
    | .letDecl .. | .assign .. | .loop .. => finish ctx' (reqs ++ [st])
    | _ => return reqs ++ st :: (← checkBlock ctx' rest valueTy)

/-- Check one statement. `value?` is the type of the block's value when the statement is the
last of its block. Returns the statement and the context for the statements after it. -/
partial def checkStmt (ctx : CheckCtx) (stx : Syntax) (value? : Option MTy) :
    CheckM (St × CheckCtx) := do
  if let some msg := refusedForm? stx.getKind then throwErrorAt stx msg
  if let some (x, t?, e, isMut) := letDeclParts? stx then return ← letStmt ctx x t? e isMut
  match stx with
  | `(doElem| let _ := $e) =>
    let e ← checkExpr ctx e none
    return (.letDecl (← freshId) `_unused e.ty false e, ctx)
  | `(doElem| $x:ident := $e) => assignStmt ctx x e
  | `(doElem| $p:term := $e) => assignStmt ctx p e
  | `(doElem| break) | `(doElem| continue) =>
    let brk := stx.isOfKind ``Lean.Parser.Term.doBreak
    unless ctx.inLoop do
      throwErrorAt stx "`{if brk then "break" else "continue"}` is only used inside a loop"
    return (if brk then .brk else .cont, ctx)
  | `(doElem| return $e:term) => return (.ret (← checkExpr ctx e (some ctx.result)), ctx)
  | `(doElem| return) =>
    unless ctx.result == .unit do
      throwErrorAt stx "`return` needs a value of type {ctx.result.display}"
    return (.ret .unit, ctx)
  | `(doElem| do $_) => throwErrorAt stx "a nested `do` block is not part of Millipede"
  | `(doElem| $e:term) =>
    if e.raw.isOfKind ``Lean.Parser.Term.match then return (← matchStmt ctx e value? false, ctx)
    let e ← checkExpr ctx e value?
    if value?.isNone && e.ty != .unit then
      throwErrorAt stx "the value of this statement is not used; bind it with `let _ :=`"
    return (.expr e, ctx)
  | _ =>
    if stx.isOfKind ``Lean.Parser.Term.doIf then return (← ifStmt ctx stx value?, ctx)
    if stx.isOfKind ``Lean.Parser.Term.doMatch then return (← matchStmt ctx stx value? true, ctx)
    if stx.isOfKind ``Lean.Parser.Term.doFor then return (← forStmt ctx stx, ctx)
    throwErrorAt stx "this statement is not part of Millipede"

/-- Check `let ⟨a, b, …⟩ := e`, which takes a structure apart into its fields, binding each
field named by a variable and dropping each one written `_`, which must not be linear. Every field
is read, so the structure is taken apart whole. A value that is not a place is bound to a
variable first. -/
partial def destructStmt (ctx : CheckCtx) (xs : Array Term) (e : Term) :
    CheckM (List St × CheckCtx) := do
  let src ← checkExpr ctx e none
  let .struct _ fields := (match src.ty with | .ref _ t => t | t => t)
    | throwErrorAt e "only a structure is taken apart by `let ⟨…⟩`, but this has type \
        {src.ty.display}"
  unless xs.size == fields.length do
    throwErrorAt e "this structure has {fields.length} fields, but the pattern names {xs.size}"
  let (pre, base, ctx) ← match src with
    | .var .. | .read _ => pure ([], ← exToPlace e src, ctx)
    | _ =>
      let (v, ctx') ← bindVar ctx `__mp_whole src.ty false
      pure ([St.letDecl v.id v.name src.ty false src], Pl.var v.id v.name src.ty, ctx')
  let binders ← xs.toList.mapM fun (x : Term) => match x with
    | `(_) => pure none | `($x:ident) => pure (some x.getId)
    | _ => throwErrorAt x "a field is bound to a name or `_`"
  let (reads, ctx) ← bindFieldReads ctx base fields binders (keepUnused := true)
  return (pre ++ reads, ctx)

/-- Check `let x := replace p e`, which reads the place `p` into `x` and writes `e` there in the
same statement, so a linear value is taken out of a part of a variable or a reference and the part
keeps a value. -/
partial def replaceStmt (ctx : CheckCtx) (x : Name) (t? : Option Term) (p e : Term)
    (mutable : Bool) : CheckM (St × CheckCtx) := do
  refuseReadOnly ctx p
  let place ← checkPlace ctx p
  requireMutable ctx p place
  unless placeIndicesAtomic place do
    throwErrorAt p "an index of the place that `replace` writes is a variable or a numeral"
  if let some t := t? then
    let ty ← checkType t
    unless ty == place.ty do
      throwErrorAt t "this place has type {place.ty.display}, but {ty.display} is written"
  let v ← checkExpr ctx e (some place.ty)
  let (var, ctx') ← bindVar ctx x place.ty mutable
  return (.letDecl var.id x place.ty mutable (.replace place v), ctx')

/-- Check `let x := &p` or `let x := &mut p`, which makes `x` an alias of the place `p`: the checker
replaces `x` by `p` wherever it is used, and the Core term and the normal form never bind it, so
a use of `x` is a use of `p` and the borrow checker sees `p`. Returns the context for the
statements after it, or none when `e` borrows a slice. An index of `p` is a numeral or a variable
bound by `let`, so that `p` names the same part wherever `x` is used. -/
partial def refAlias? (ctx : CheckCtx) (x : Name) (t? : Option Term) (e : Term) :
    CheckM (Option CheckCtx) := do
  let ex ← checkExpr ctx e (← t?.mapM checkType)
  let .borrow exclusive place := ex | return none
  unless place.fixedIndices fun id => (ctx.vars.find? (·.id == id)).any (!·.mutable) do
    throwErrorAt e "an index of the place a reference names is a numeral or a variable bound by \
      `let`"
  let alias : VarInfo := { id := ← freshId, name := x, ty := place.ty, mutable := exclusive,
                           alias? := some place, letAlias := true }
  return some (ctx.push alias)

/-- Check one place in `let (x, y) := &mut (p, q)`: writable, not read-only, with fixed indices. -/
partial def checkMutAliasPlace (ctx : CheckCtx) (p : Term) : CheckM Pl := do
  refuseReadOnly ctx p
  let place ← checkPlace ctx p
  requireMutable ctx p place
  unless place.fixedIndices fun id => (ctx.vars.find? (·.id == id)).any (!·.mutable) do
    throwErrorAt p "an index of the place a reference names is a numeral or a variable bound by \
      `let`"
  return place

/-- Check `let (x, y) := &mut (p, q)` or `let (x, y) := (&mut p, &mut q)`, which makes `x` and
`y` mutable aliases of the places `p` and `q`, refusing identical places and mutable index
variables. -/
partial def refPairAlias? (ctx : CheckCtx) (stx : Syntax) (x y : Name) (p q : Term) :
    CheckM CheckCtx := do
  if x == y then throwErrorAt stx "a double borrow binds two distinct names"
  let placeP ← checkMutAliasPlace ctx p
  let placeQ ← checkMutAliasPlace ctx q
  if samePl placeP placeQ then
    throwErrorAt stx "a double borrow of one place twice"
  let aliasX : VarInfo := { id := ← freshId, name := x, ty := placeP.ty, mutable := true,
                            alias? := some placeP, letAlias := true }
  let aliasY : VarInfo := { id := ← freshId, name := y, ty := placeQ.ty, mutable := true,
                            alias? := some placeQ, letAlias := true }
  return (ctx.push aliasX).push aliasY

/-- Check `let x := e` or `let mut x := e`. -/
partial def letStmt (ctx : CheckCtx) (x : Name) (t? : Option Term) (e : Term) (mutable : Bool) :
    CheckM (St × CheckCtx) := do
  if let `($f:ident $args*) := e then
    if (← calleeConst? ctx f) == some ``Millipede.replace && args.size == 2 then
      return ← replaceStmt ctx x t? args[0]! args[1]! mutable
  let ex ← checkExpr ctx e (← t?.mapM checkType)
  if ex.ty matches .slice true _ then
    throwErrorAt e "an exclusive slice is passed to a call and not bound by `let`"
  let (v, ctx') ← bindVar ctx x ex.ty mutable
  return (.letDecl v.id x ex.ty mutable ex, ctx')

/-- Check an assignment to a place. -/
partial def assignStmt (ctx : CheckCtx) (p : Term) (e : Term) : CheckM (St × CheckCtx) := do
  refuseReadOnly ctx p
  let place ← checkPlace ctx p
  requireMutable ctx p place true
  let e ← checkExpr ctx e (some place.ty)
  return (.assign place e, ctx)

/-- Check an `if` statement with its `else if` arms. -/
partial def ifStmt (ctx : CheckCtx) (stx : Syntax) (value? : Option MTy) : CheckM St := do
  let valueTy := value?.getD .unit
  let cond (c : Syntax) : CheckM Ex := do
    if c.isOfKind ``Lean.Parser.Term.doIfLet then
      throwErrorAt c "`if let` is not part of Millipede; take a value apart with `match`"
    unless c[0].isNone do throwErrorAt c "`if h : c` is not part of Millipede"
    checkExpr ctx ⟨c[1]⟩ (some .bool)
  let (c, thenBlock) := (← cond stx[1], ← checkBlock ctx (doElems stx[3]).toList valueTy)
  let elseBlock ← if stx[5].getNumArgs == 2 then checkBlock ctx (doElems stx[5][1]).toList valueTy
    else
      if valueTy != .unit then
        throwErrorAt stx "this `if` needs an `else`, because the block's value has type {valueTy.display}"
      pure []
  let elseBlock ← stx[4].getArgs.foldrM (init := elseBlock) fun arm acc => do
    return [.ite (← cond arm[1]) (← checkBlock ctx (doElems arm[3]).toList valueTy) acc]
  return .ite c thenBlock elseBlock

/-- Check a loop `for i in lo...<hi do body` or `for i in lo...=hi do body`. -/
partial def forStmt (ctx : CheckCtx) (stx : Syntax) : CheckM St := do
  let decls := stx[1].getSepArgs
  unless decls.size == 1 do throwErrorAt stx "a loop runs over one range"
  let decl := decls[0]!
  unless decl[0].isNone do throwErrorAt decl "`for h : x in` is not part of Millipede"
  unless stx[3].isNone do
    throwErrorAt stx[3] "a Millipede loop takes no `decreasing` clause, because its bound ends it"
  let x ← match decl[1] with
    | `($x:ident) => pure x.getId | `(_) => pure `_counter
    | other => throwErrorAt other "the counter of a loop is a name"
  -- an `invariant` clause is recorded, and the loop's name carries its number
  let clause? := stx[2].getOptional?
  let range : Term := ⟨decl[3]⟩
  let (lo, hi, inclusive) ← match range with
    | `($lo...<$hi) => pure (lo, hi, false)
    | `($lo...=$hi) => pure (lo, hi, true)
    | _ => return ← elemLoop ctx x range (doElems stx[5]).toList clause?
  let hiMin? ← minArgs? ctx hi
  -- the counter's type: the lower bound's, or the run-time part of the upper bound's
  let (loE, s) ← if isNumeral lo then
      let s ← hiMin?.elim (pure .usize) fun (e, _) =>
        do expectScalar e (← checkExpr ctx e none).ty "the bound of a loop"
      pure (← checkExpr ctx lo (some (.scalar s)), s)
    else
      let loE ← checkExpr ctx lo none
      pure (loE, ← expectScalar lo loE.ty "the counter of a loop")
  if s == .bool then throwErrorAt lo "the counter of a loop is a size, a word or a byte"
  let (hiE, limit) ← match hiMin? with
    | some (e, n) => pure (Ex.minLit (← checkExpr ctx e (some (.scalar s))) s (← evalStaticNat n), ← evalStaticNat n)
    | none =>
      let n ← try evalStaticNat hi catch _ =>
        throwErrorAt hi "the upper bound of a loop must be known before the program runs; \
          a bound known only at run time is written `min e N`"
      pure (← scalarLit hi s n, n)
  if inclusive && Core.Generic.holeBase ≤ limit then
    throwErrorAt hi "a loop up to a size parameter is written `lo...<n`"
  let (hiE, limit) :=
    if inclusive then (Ex.bin .add s hiE (.lit s 1), limit + 1) else (hiE, limit)
  let (v, bodyCtx) ← bindVar { ctx with inLoop := true } x (.scalar s) false
  let body ← checkBlock bodyCtx (doElems stx[5]).toList .unit
  for st in body do
    if let .assign p _ := st then
      if p.root.2 == v.id then throwErrorAt stx "the counter of a loop is not assigned"
  let name ← regLoopName ctx clause? (if x == `_counter then .anonymous else x) x
  return .loop v.id name s loE hiE limit body

/-- Check a loop over the elements of an array, `for x in &mut a`, `for x in &a` or `for x in a`:
a loop over the indices `i` of `a` in whose body `x` names the element `a[i]`, which it writes only
when the loop is over `&mut a`. The place `a` names the same part of its root throughout. -/
partial def elemLoop (ctx : CheckCtx) (x : Name) (src : Term) (body : List Syntax)
    (clause? : Option Syntax := none) : CheckM St := do
  let (exclusive, arr) := match src with
    | `(&mut $a) => (true, a) | `(&$a) => (false, a) | a => (false, a)
  let base ← checkPlace ctx arr
  let some ⟨elem, hi, limit⟩ := elemBounds? base
    | throwErrorAt src "a loop runs over a range `lo...<hi` or `lo...=hi` or over the elements of an \
        array or a slice, but this has type {base.ty.display}"
  if exclusive && base.ty matches .slice false _ then
    throwErrorAt arr "a loop over `&mut` runs over an array or an exclusive slice"
  let (root, _) := base.root
  if exclusive then requireMutable ctx arr base
  unless base.fixedIndices fun id => (ctx.vars.find? (·.id == id)).any (!·.mutable) do
    throwErrorAt arr "an index of the array a loop runs over is a numeral or a variable bound by `let`"
  let i : VarInfo := { id := ← freshId, name := .mkSimple s!"__mp_elem{← get}", ty := .usize, mutable := false }
  let alias : VarInfo := { id := ← freshId, name := x, ty := elem, mutable := exclusive,
                           alias? := some (.index base (.var i.id i.name .usize) elem) }
  let body ← checkBlock { (ctx.push i).push alias with inLoop := true } body .unit
  if (blockBinds body).contains root then
    throwErrorAt src "the body of this loop binds `{root}` again, while `{x}` names a part of it"
  return .loop i.id (← regLoopName ctx clause? x i.name) .usize (.lit .usize 0) hi limit body

/-- Check a `match` statement, in `do` notation (`isDo`) or as a term whose arms are expressions.
A `match` on an enum or a `Result` has an arm for each constructor or a last arm `_` for the
constructors left; a `match` on a scalar compares it with numerals and has a last arm `_`, and it
is a chain of `if`s whose tests compare the value, read once, with each arm's numerals. -/
partial def matchStmt (ctx : CheckCtx) (stx : Syntax) (value? : Option MTy) (isDo : Bool) :
    CheckM St := do
  let valueTy := value?.getD .unit
  -- a `match` in `do` notation has one more optional part before its discriminants
  let shift := if isDo then 1 else 0
  let discrs := stx[3 + shift].getSepArgs
  unless discrs.size == 1 do throwErrorAt stx "a `match` takes apart one value"
  unless discrs[0]![0].isNone do throwErrorAt discrs[0]! "`match h : e` is not part of Millipede"
  let scrut ← checkExpr ctx ⟨discrs[0]![1]⟩ none
  let rawArms := stx[5 + shift][0].getArgs.toList.map fun alt => (alt[1].getSepArgs.toList, alt[3])
  let alts := rawArms.flatMap fun (ps, rhs) => ps.map (·, rhs)
  let armBlock (ctx : CheckCtx) (rhs : Syntax) : CheckM (List St) := do
    let elems ← if isDo then pure (doElems rhs).toList else pure [← `(doElem| $(⟨rhs⟩):term)]
    checkBlock ctx elems valueTy
  for (pats, _) in alts do
    unless pats.getSepArgs.size == 1 do throwErrorAt pats "an arm matches one pattern"
  let pattern (pats : Syntax) : Syntax := pats.getSepArgs[0]!
  let isWild (p : Syntax) : Bool := p.isOfKind ``Lean.Parser.Term.hole
  let decl := match scrut.ty with | .enum head _ => head.decl | _ => ``Millipede.Result
  match enumCtors? scrut.ty with
  | some ctors =>
    -- the constructor and payload name of each pattern, or `none` for `_`
    let parsed ← alts.mapM fun (pats, rhs) => do
      let p := pattern pats
      if isWild p then return (none, rhs)
      let (head, args, isDot) ← match p with
        | `($c:ident $args*) => pure (c.raw, args, false)
        | `(.$c:ident $args*) => pure (c.raw, args, true)
        | `($c:ident) => pure (c.raw, #[], false) | `(.$c:ident) => pure (c.raw, #[], true)
        | _ => throwErrorAt p "this pattern is not a constructor"
      let ctorName ← if isDot then pure (decl ++ head.getId)
        else try realizeGlobalConstNoOverload head catch _ => pure head.getId
      let some (_, payloadTy) := ctors.find? (·.1 == ctorName)
        | throwErrorAt p "`{ctorName}` is not a constructor of {scrut.ty.display}"
      let binders ← args.toList.mapM fun (a : Term) => match a with
        | `($x:ident) => pure (some x.getId) | `(_) => pure none
        | _ => throwErrorAt a "the field of a constructor is bound to a name or `_`"
      let fieldCount := ((ctorFields? ctorName payloadTy).map (·.length)).getD 1
      unless binders.length ≤ fieldCount && (fieldCount == 1 || binders.length == fieldCount) do
        throwErrorAt p "`{ctorName}` has {fieldCount} fields, but the pattern names {binders.length}"
      return (some (ctorName, binders), rhs)
    let dflt? := (parsed.find? (·.1.isNone)).map (·.2)
    let arms ← ctors.mapM fun (ctorName, payloadTy) => do
      let (binders, rhs) ← match parsed.find? fun (c, _) => c.any (·.1 == ctorName) with
        | some (some (_, binders), rhs) => pure (binders, rhs)
        | _ => match dflt? with
          | some rhs => pure ([], rhs)
          | none => throwErrorAt stx "this `match` has no arm for `{ctorName}`"
      let id ← freshId
      if let some fields := ctorFields? ctorName payloadTy then
        -- a payload of several fields is bound whole, and each named field is read out of it
        let ctx' := ctx.push { id, name := `__mp_payload, ty := payloadTy, mutable := false }
        let (reads, ctx') ← bindFieldReads ctx' (.var id `__mp_payload payloadTy) fields binders
        return MatchArm.mk ctorName id (some `__mp_payload) payloadTy (reads ++ (← armBlock ctx' rhs))
      let binder := binders.head?.bind (·)
      let ctx' := binder.elim ctx fun x => ctx.push { id, name := x, ty := payloadTy, mutable := false }
      return MatchArm.mk ctorName id binder payloadTy (← armBlock ctx' rhs)
    return .matchEnum scrut arms
  | none =>
    -- a chain of `if`s, one for each arm, which tests the value against the arm's numerals
    let s ← expectScalar stx scrut.ty "the value a `match` takes apart"
    let some (lastPats, lastRhs) := rawArms.getLast? | throwErrorAt stx "a `match` needs an arm"
    unless lastPats.length == 1 && lastPats.all (isWild ∘ pattern) do
      throwErrorAt stx[5 + shift][0].getArgs.back! "a `match` on a scalar ends with an arm `_`"
    if rawArms.length == 1 then throwErrorAt stx "a `match` on a scalar needs an arm besides `_`"
    -- a value that is not a variable or a numeral is read once, into a temporary
    let scrut ← if scrut matches .var .. | .lit .. then pure scrut
      else pure (.var (← pushTempId `__mp_scrut scrut) `__mp_scrut scrut.ty)
    let test (pats : Syntax) : CheckM Ex := do
      let p := pattern pats
      match ← checkExpr ctx ⟨p⟩ (some (.scalar s)) with
        | .lit _ v => pure (.bin .eq s scrut (.lit s v))
        | _ => throwErrorAt p "an arm of a `match` on a scalar is a numeral or a character"
    let tests ← rawArms.dropLast.mapM fun (pats, rhs) => do
      let first :: rest := pats | throwErrorAt stx "an arm of a `match` needs a pattern"
      return (← rest.foldlM (fun c p => return .or c (← test p)) (← test first), ← armBlock ctx rhs)
    let some (cond, first) := tests.head? | throwErrorAt stx "a `match` needs an arm"
    return .ite cond first (tests.tail.foldr (fun (c, b) e => [.ite c b e]) (← armBlock ctx lastRhs))

end

mutual
/-- Fold `onEx` and `onPl` top-down over every subexpression and place in `e`. -/
partial def Ex.fold {α : Type} (onEx : α → Ex → α) (onPl : α → Pl → α) (acc : α) (e : Ex) : α :=
  let (goE, goP, acc) := (Ex.fold onEx onPl, Pl.fold onEx onPl, onEx acc e)
  match e with
  | .call _ _ _ args _ | .mk _ args => args.foldl goE acc
  | .bin _ _ a b | .checked _ _ a b | .and a b | .or a b | .elem a b _ => goE (goE acc a) b
  | .un _ _ _ a | .minLit a _ _ | .ctor _ _ _ a | .proj a .. => goE acc a
  | .read p | .borrow _ p | .len p => goP acc p
  | .ite c a b _ => goE (goE (goE acc c) a) b
  | .replace p e => goE (goP acc p) e
  | .slice _ p lo hi => goE (goE (goP acc p) lo) hi
  | _ => acc
/-- Fold `onEx` and `onPl` top-down over every subexpression and place in `p`. -/
partial def Pl.fold {α : Type} (onEx : α → Ex → α) (onPl : α → Pl → α) (acc : α) (p : Pl) : α :=
  let acc := onPl acc p
  match p with
  | .var .. => acc
  | .field base .. | .deref base _ => Pl.fold onEx onPl acc base
  | .index base i _ => Ex.fold onEx onPl (Pl.fold onEx onPl acc base) i
end

/-- Fold `onSt`, `onEx`, and `onPl` top-down over every statement, expression, and place in `b`. -/
partial def blockFold {α : Type} (acc : α) (b : List St) (onSt : α → St → α := fun a _ => a)
    (onEx : α → Ex → α := fun a _ => a) (onPl : α → Pl → α := fun a _ => a) : α :=
  let (goE, goB) := (Ex.fold onEx onPl, fun a b => blockFold a b onSt onEx onPl)
  b.foldl (init := acc) fun acc st =>
    let acc := onSt acc st
    match st with
    | .letDecl _ _ _ _ e | .expr e | .ret e => goE acc e
    | .assign p e => goE (Pl.fold onEx onPl acc p) e
    | .ite c t e => goB (goB (goE acc c) t) e
    | .loop _ _ _ lo hi _ body => goB (goE (goE acc lo) hi) body
    | .matchEnum scrut arms => arms.foldl (fun a (.mk _ _ _ _ body) => goB a body) (goE acc scrut)
    | _ => acc

/-- Whether a block contains a `return`. -/
def hasReturn (b : List St) : Bool :=
  blockFold false b (onSt := fun r st => r || st matches .ret _)

/-- The functions a block calls. -/
def blockCallees (b : List St) : List Name :=
  (blockFold #[] b (onEx := fun acc => fun
      | .call fn .. => acc.push fn
      | _ => acc)).toList

end Millipede.Meta
