module

public import Millipede.Compile.Abi
public import Millipede.Core.Sem

/-!
# The checks of types and signatures

`Check.module` checks a Core module before it is compiled and refuses it with a message that
names the construct at fault. Every term must have the type its context expects, every signature
a word convention, and every call a function defined before it or imported, at the signature it
declares. Linearity and borrowing are checked by `Millipede.Compile.Borrow`.

Only a variable bound by a `let` of the body, or a place reached through an exclusive reference,
is assigned, and only by a statement of the block that binds the variable or of a block nested in
it. A place that holds a reference is never assigned, because a reference is made only by a `let`
or by passing it to a call.

A term that leaves by `return`, `break` or `continue` on every path has the type `none`, which
agrees with any other type where two branches of an `if` or `match` meet.
-/

namespace Millipede.Check

open Millipede.Core

/-- How a variable was bound, which decides whether it may be assigned. This is data. -/
public inductive Binder where
  /-- a parameter of the function -/
  | param
  /-- a `let` of the body -/
  | local
  /-- the counter of a loop -/
  | counter
  /-- the payload of a `match` arm -/
  | payload
  deriving DecidableEq, Repr, Inhabited

/-- A variable in scope while a function is checked: its type and how it was bound. This is
data. -/
public structure Var where
  /-- the variable's type -/
  ty : Ty
  /-- how the variable was bound -/
  binder : Binder
  deriving DecidableEq, Repr, Inhabited

/-- What a term is checked against, which is data: the word width, the variables in scope, the
function's result type, whether the term is inside a loop, and the functions it may call. -/
public structure Ctx where
  /-- the width of a word -/
  width : Width
  /-- the variables in scope, innermost first -/
  vars : List Var
  /-- the function's result type -/
  result : Ty
  /-- whether `break` and `continue` have a loop to act on -/
  inLoop : Bool
  /-- the functions that may be called, by symbol, with their signatures -/
  callable : List (String × Sig)

/-- The context with one more innermost variable. -/
@[expose]
public def Ctx.push (ctx : Ctx) (ty : Ty) (binder : Binder) : Ctx :=
  { ctx with vars := ⟨ty, binder⟩ :: ctx.vars }

/-- The variable with de Bruijn index `idx`. -/
@[expose]
public def Ctx.var (ctx : Ctx) (idx : Nat) : Except String Var :=
  match ctx.vars[idx]? with
  | some v => .ok v
  | none => .error s!"variable {idx} is not in scope"

/-- The type of an atom. A literal must fit its type. -/
@[expose]
public def atomTy (ctx : Ctx) : Atom → Except String Ty
  | .var idx => return (← ctx.var idx).ty
  | .lit s value =>
    if value < s.size ctx.width then .ok (.scalar s)
    else .error s!"the literal {value} does not fit its type {repr s}"
  | .unit => .ok .unit

/-- Require an atom to have a type. -/
@[expose]
public def expectAtom (ctx : Ctx) (a : Atom) (ty : Ty) (what : String) : Except String Unit := do
  let t ← atomTy ctx a
  unless t == ty do
    throw s!"{what}: expected {repr ty}, found {repr t}"

/-- Whether a place may be written: an element of an exclusive slice, a place reached through an
exclusive reference, or a path without dereference or slice from a local variable. -/
@[expose]
public def placeWritable (ctx : Ctx) : Place → Except String Bool
  | .var idx => return (← ctx.var idx).binder == .local
  | .field base _ => placeWritable ctx base
  | .index base _ => do
    -- an element of a slice is writable exactly when the slice is exclusive
    match ← placeTy ctx base with
    | .slice exclusive _ =>
      return exclusive
    | _ =>
      placeWritable ctx base
  | .deref base => do
    let t ← placeTy ctx base
    match t with
    | .ref exclusive _ =>
      return exclusive
    | _ =>
      return false
where
  /-- The type of a place, as `placeTy` below gives it. -/
  placeTy (ctx : Ctx) : Place → Except String Ty
    | .var idx => return (← ctx.var idx).ty
    | .field base k => do
      match ← placeTy ctx base with
      | .struct fields _ =>
        match fields.get? k with
        | some t =>
          return t
        | none =>
          throw s!"field {k} does not exist"
      | t =>
        throw s!"field {k} of a value of type {repr t}, which is not a structure"
    | .index base i => do
      expectAtom ctx i .usize "an index"
      match ← placeTy ctx base with
      | .arr elem _ | .slice _ elem =>
        return elem
      | t =>
        throw s!"an index into a value of type {repr t}, which is not an array or slice"
    | .deref base => do
      match ← placeTy ctx base with
      | .ref _ target =>
        return target
      | t =>
        throw s!"a dereference of a value of type {repr t}, which is not a reference"

/-- The type of a place. -/
public abbrev placeTy (ctx : Ctx) (p : Place) : Except String Ty :=
  placeWritable.placeTy ctx p

/-- Require a place to be writable. -/
@[expose]
public def expectWritable (ctx : Ctx) (p : Place) (what : String) : Except String Unit := do
  unless ← placeWritable ctx p do
    throw s!"{what} of a place that is not a `let mut` variable or reached through `&mut`"

/-- Whether a type may be held by a `let` variable: a value type, or a reference or slice to
values that hold no reference, or a pair of exclusive references from a double borrow. -/
@[expose]
public def localTyOk : Ty → Bool
  | .ref _ t | .slice _ t => !Lower.Ty.holdsRef t
  | .struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false =>
    !Lower.Ty.holdsRef a && !Lower.Ty.holdsRef b
  | t => !Lower.Ty.holdsRef t

/-- Whether a scalar type is `Int64`, `UInt32` or `Int32`, whose conversions are `conv` and
`convW`. -/
@[expose]
public def _root_.Millipede.Core.Scalar.usesConv : Scalar → Bool
  | .i64 | .u32 | .i32 => true
  | _ => false

/-- The type of a scalar operation's result, or a refusal when the type lacks the operation. -/
@[expose]
public def binTy (op : BinOp) (s : Scalar) : Except String Ty :=
  let ok (allowed : Bool) (name : String) : Except String Ty :=
    if allowed then .ok (.scalar s) else .error s!"{name} is not defined on {repr s}"
  match op with
  | .add | .sub | .mul | .div | .mod => ok s.hasArith "arithmetic"
  | .addW | .subW | .mulW => ok s.hasWrap "wrapping arithmetic"
  | .mulHi => ok (s == .u64) "the high word of a product"
  | .shl | .shr => ok s.hasWrap "a shift"
  | .band | .bor | .bxor => ok s.hasBits "a bitwise operation"
  | .eq | .ne | .lt | .le => .ok .bool

/-- The type of a unary operation's result, or a refusal. -/
@[expose]
public def unTy (op : UnOp) (s : Scalar) : Except String Ty :=
  match op, s with
  | .not, .usize => .error "`not` is not defined on usize"
  | .not, s => .ok (.scalar s)
  | .toU64, _ => .ok .u64
  | .toU8, _ | .toU8W, _ => .ok .u8
  | .toUsize, _ => .ok .usize
  | .conv target, s =>
    if s != .bool && target != .bool && (s.usesConv || target.usesConv) then .ok (.scalar target)
    else .error s!"no conversion from {repr s} to {repr target}"
  | .convW target, s =>
    if s.hasWrap && target.hasWrap && (s.usesConv || target.usesConv) then .ok (.scalar target)
    else .error s!"no wrapping conversion from {repr s} to {repr target}"

/-- Whether two places are the same path. -/
@[expose]
public def samePlace : Place → Place → Bool
  | .var i, .var j => i == j
  | .field p k, .field q l => k == l && samePlace p q
  | .index p i, .index q j => i == j && samePlace p q
  | .deref p, .deref q => samePlace p q
  | _, _ => false

/-- The variable at the root of a place. -/
@[expose]
public def placeRoot : Place → Nat
  | .var idx => idx
  | .field base _ | .index base _ | .deref base => placeRoot base

mutual
/-- Whether a term assigns to a place whose root variable is bound outside it, where `depth`
variables are bound between the term and the point where it is checked. -/
@[expose]
public def assignsOutside (depth : Nat) : Exp → Bool
  | .assign p rhs => depth ≤ placeRoot p || assignsOutside depth rhs
  | .letIn _ bound body => assignsOutside depth bound || assignsOutside (depth + 1) body
  | .seq a b | .ite _ a b => assignsOutside depth a || assignsOutside depth b
  | .matchEnum _ arms => armsAssignOutside (depth + 1) arms
  | .switch _ _ arms dflt => armsAssignOutside depth arms || assignsOutside depth dflt
  | .loop _ _ _ _ body => assignsOutside (depth + 1) body
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont | .ret _ => false
/-- Whether any of a list of arms, each binding `depth` variables more than the point where it
is checked, assigns to a place whose root variable is bound outside it. -/
@[expose]
public def armsAssignOutside (depth : Nat) : ExpList → Bool
  | .nil => false
  | .cons arm rest => assignsOutside depth arm || armsAssignOutside depth rest
end

/-- The common type of two branches, either of which may never finish normally. -/
@[expose]
public def join (a b : Option Ty) (what : String) : Except String (Option Ty) :=
  match a, b with
  | none, t | t, none => .ok t
  | some s, some t =>
    if s == t then .ok (some s) else .error s!"{what} have different types {repr s} and {repr t}"

/-- Whether a parameter type may be passed to a system call: a scalar, or a slice of bytes. -/
@[expose]
public def externParamOk : Ty → Bool
  | .scalar _ | .slice _ (.scalar .u8) => true
  | _ => false

/-- Check the arguments of a call against the parameter types. -/
@[expose]
public def checkArgs (ctx : Ctx) : List Ty → List Atom → Except String Unit
  | [], [] => .ok ()
  | t :: ts, a :: as => do
    expectAtom ctx a t "an argument"
    checkArgs ctx ts as
  | _, _ => .error "a call with the wrong number of arguments"

mutual
/-- The type of a term, or `none` when it never finishes normally. -/
@[expose]
public def typeOf (ctx : Ctx) : Exp → Except String (Option Ty)
  | .atom a => return some (← atomTy ctx a)
  | .bin op s lhs rhs => do
    expectAtom ctx lhs (.scalar s) "an operand"
    expectAtom ctx rhs (.scalar s) "an operand"
    return some (← binTy op s)
  | .checked _ s lhs rhs => do
    expectAtom ctx lhs (.scalar s) "an operand"
    expectAtom ctx rhs (.scalar s) "an operand"
    unless s.hasChecked do
      throw s!"checked arithmetic is not defined on {repr s}"
    return some (.result .unit (.scalar s))
  | .un op s arg => do
    expectAtom ctx arg (.scalar s) "an operand"
    return some (← unTy op s)
  | .read p => return some (← placeTy ctx p)
  | .borrow exclusive p => do
    let t ← placeTy ctx p
    if exclusive then
      expectWritable ctx p "`&mut`"
    if Lower.Ty.holdsRef t then
      throw "a reference to a value that holds a reference"
    return some (.ref exclusive t)
  | .borrow2 p q => do
    let tp ← placeTy ctx p
    let tq ← placeTy ctx q
    expectWritable ctx p "a double borrow"
    expectWritable ctx q "a double borrow"
    if samePlace p q then
      throw "a double borrow of one place twice"
    return some (.pair (.ref true tp) (.ref true tq))
  | .slice exclusive p lo hi => do
    expectAtom ctx lo .usize "the start of a slice"
    expectAtom ctx hi .usize "the end of a slice"
    match ← placeTy ctx p with
    | .arr elem _ =>
      if exclusive then
        expectWritable ctx p "`&mut` slice"
      return some (.slice exclusive elem)
    | .slice ex elem =>
      if exclusive && !ex then
        throw "an exclusive slice of a shared slice"
      return some (.slice exclusive elem)
    | t =>
      throw s!"a slice of a value of type {repr t}, which is not an array or slice"
  | .len p => do
    match ← placeTy ctx p with
    | .arr _ n =>
      if 2 ^ ctx.width.bits ≤ n then
        throw s!"the length {n} of an array does not fit a usize"
      return some .usize
    | .slice _ _ =>
      return some .usize
    | t =>
      throw s!"the length of a value of type {repr t}"
  | .mk ty args => do
    if Lower.Ty.holdsRef ty then
      throw "a structure or array that holds a reference"
    match ty with
    | .struct fields _ =>
      checkArgs ctx fields.toList args
    | .arr elem n =>
      if args.length ≠ n then
        throw s!"an array of {n} elements built from {args.length}"
      checkArgs ctx (List.replicate n elem) args
    | t =>
      throw s!"a construction of {repr t}, which is not a structure or array"
    return some ty
  | .ctor ty tag payload => do
    if Lower.Ty.holdsRef ty then
      throw "an enum that holds a reference"
    match ty with
    | .enum payloads _ =>
      match payloads.get? tag with
      | some t =>
        expectAtom ctx payload t s!"the payload of constructor {tag}"
      | none =>
        throw s!"constructor {tag} does not exist"
      if 2 ^ ctx.width.bits ≤ tag then
        throw s!"constructor {tag} does not fit in a word"
    | t =>
      throw s!"a constructor of {repr t}, which is not an enum"
    return some ty
  | .call callee sig args => do
    match Lower.Convention.ofSig ctx.width sig with
    | .error e =>
      throw s!"a call of {repr callee}: {e}"
    | .ok _ =>
      pure ()
    match callee with
    | .fn sym =>
      match ctx.callable.lookup sym with
      | none =>
        throw s!"a call of {sym}, which is neither defined before nor imported"
      | some declared =>
        unless declared == sig do
          throw s!"a call of {sym} with a signature it does not declare"
    | .externC _ =>
      pure ()
    | .syscall _ =>
      unless sig.params.all externParamOk do
        throw s!"a call of {repr callee} with a parameter that is not a scalar or a byte slice"
      match sig.result with
      | .unit | .scalar _ =>
        pure ()
      | _ =>
        throw s!"a call of {repr callee} whose result is not a scalar"
    checkArgs ctx sig.params args
    return some sig.result
  | .letIn ty bound body => do
    unless localTyOk ty do
      throw s!"a `let` of type {repr ty}, which a variable may not hold"
    if assignsOutside 0 bound then
      throw "an assignment inside the value of a `let` to a variable bound outside it"
    match ← typeOf ctx bound with
    | none =>
      return none
    | some t =>
      unless t == ty do
        throw s!"a `let` of type {repr ty} bound to a value of type {repr t}"
      typeOf (ctx.push ty .local) body
  | .assign p rhs => do
    expectWritable ctx p "an assignment"
    let t ← placeTy ctx p
    if Lower.Ty.holdsRef t then
      throw
          "an assignment of a reference; a reference is made only by `let` or by passing it \
        to a call"
    if assignsOutside 0 rhs then
      throw "an assignment inside the right side of an assignment to a variable bound outside it"
    match ← typeOf ctx rhs with
    | none =>
      return none
    | some r =>
      unless r == t do
        throw s!"an assignment of {repr r} to a place of type {repr t}"
      return some .unit
  | .seq first second => do
    match ← typeOf ctx first with
    | none =>
      return none
    | some t =>
      if t.isLinear then
        throw s!"a value of linear type {repr t} is discarded"
      typeOf ctx second
  | .ite cond thenBranch elseBranch => do
    expectAtom ctx cond .bool "the condition of an `if`"
    join (← typeOf ctx thenBranch) (← typeOf ctx elseBranch) "the branches of an `if`"
  | .matchEnum scrut arms => do
    match ← placeTy ctx scrut with
    | .enum payloads _ =>
      armsTy ctx payloads arms
    | t =>
      throw s!"a `match` on a value of type {repr t}, which is not an enum"
  | .switch scrut cases arms dflt => do
    match ← atomTy ctx scrut with
    | .scalar s =>
      -- an `Int32`'s word is not its number, which the cases are compared with
      unless s != .i32 && cases.all (· < s.size ctx.width) do
        throw "a `match` on numerals of an Int32, or a case that does not fit"
      let armsT ← casesTy ctx cases.length arms
      join armsT (← typeOf ctx dflt) "the arms of a `match`"
    | t =>
      throw s!"a `match` on numerals of a value of type {repr t}"
  | .loop s lo hi _ body => do
    expectAtom ctx lo (.scalar s) "the lower bound of a loop"
    expectAtom ctx hi (.scalar s) "the upper bound of a loop"
    unless s == .usize || s == .u64 do
      throw "a loop counter that is not a usize or a word"
    match ← typeOf { ctx.push (.scalar s) .counter with inLoop := true } body with
    | some t =>
      if t.isLinear then
        throw "a loop body whose linear value is discarded"
    | none =>
      pure ()
    return some .unit
  | .brk => if ctx.inLoop then return none else throw "`break` outside a loop"
  | .cont => if ctx.inLoop then return none else throw "`continue` outside a loop"
  | .ret a => do
    expectAtom ctx a ctx.result "the value of `return`"
    return none
/-- The common type of the arms of an enum `match`, one per payload type. -/
@[expose]
public def armsTy (ctx : Ctx) : TyList → ExpList → Except String (Option Ty)
  | .nil, .nil => .error "a `match` without arms"
  | .cons t .nil, .cons arm .nil => typeOf (ctx.push t .payload) arm
  | .cons t ts, .cons arm rest => do
    join (← typeOf (ctx.push t .payload) arm) (← armsTy ctx ts rest) "the arms of a `match`"
  | _, _ => .error "a `match` whose arms are not one per constructor"
/-- The common type of `count` arms of a `match` on numerals. -/
@[expose]
public def casesTy (ctx : Ctx) : Nat → ExpList → Except String (Option Ty)
  | 0, .nil => .ok none
  | n + 1, .cons arm rest => do
    join (← typeOf ctx arm) (← casesTy ctx n rest) "the arms of a `match`"
  | _, _ => .error "a `match` with different numbers of cases and arms"
end

/-- Check one function, given the functions it may call: its signature has a word convention,
and its body has its result type. -/
@[expose]
public def fn (width : Width) (callable : List (String × Sig)) (f : Fn) : Except String Unit := do
  let fail (msg : String) : Except String Unit := .error s!"function {f.name}: {msg}"
  match Lower.Convention.ofSig width f.sig with
  | .error e =>
    fail e
  | .ok _ =>
    let ctx : Ctx :=
      { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
        inLoop := false, callable }
    match typeOf ctx f.body with
    | .error e =>
      fail e
    | .ok none =>
      .ok ()
    | .ok (some t) =>
      if t == f.sig.result then
        .ok ()
      else
        fail s!"the body has type {repr t} but the result type is {repr f.sig.result}"

/-- Check a module: each function may call the imports and the functions before it. -/
@[expose]
public def module (width : Width) (m : Module) : Except String Unit := do
  let mut callable := m.imports
  for f in m.fns do
    fn width callable f
    callable := callable ++ [(f.name, f.sig)]

end Millipede.Check
