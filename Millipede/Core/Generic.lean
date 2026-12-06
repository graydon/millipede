module

public import Millipede.Core.Decl

/-!
# Generic functions and their instances

A generic function is generic over types and sizes, and it is compiled once for each instance its
callers use. Its Core function names its parameters by placeholders: type parameter `k` is the
type `typeHole k` and size parameter `k` is the number `sizeHole k`, wherever a size stands in a
type, a loop's static bound or a size literal. A placeholder is at least `2^64`, which no length
or size of a program reaches, because every size is at most `Word.max`. `Fn.inst` replaces each
placeholder by the argument an instance gives for it, which is how an instance is an application
of the generic function to its arguments.

An instance is compiled under `instanceSymbol`, the generic function's symbol followed by a key
for each argument, so the instances that several callers request under the same arguments have
the same symbol. `Decl.instantiate` gives the declaration of an instance from the declaration of
its generic function, which is what a caller's compile reads. The declaration holds the generic
function's parameters, signature and bounds, and not its body, which only the compile of the
instances reads, from the unit of the module that defines the function.

A generic function's bounds on cost and stack are linear functions in named quantities: the value
of each size parameter, the words of each type parameter, and their products, each named by
`GenericParam.quantity` with products joined by `*`. `Generic.quantity` gives each quantity its
value at an instance. The bounds are written with the operations on `LinExpr` below, which treat a
`LinExpr` as a polynomial with natural coefficients.
-/

@[expose] public section

namespace Millipede.Core

namespace Generic

/-- The least placeholder: no length, size or static bound of a program reaches it. -/
def holeBase : Nat := 2 ^ 64

/-- The placeholder of size parameter `k`. -/
def sizeHole (k : Nat) : Nat := holeBase + k

/-- The placeholder of type parameter `k`, a row of unit cells longer than any program has. -/
def typeHole (k : Nat) : Ty := .slots .unit (2 * holeBase + k)

/-- A number with a size placeholder replaced by the argument given for it. -/
def natInst (args : List GenericArg) (n : Nat) : Nat :=
  if holeBase ≤ n ∧ n < 2 * holeBase then
    match args[n - holeBase]? with
    | some (.size m) => m
    | _ => n
  else n

end Generic

open Generic

mutual
/-- A type with each placeholder replaced by the argument given for it. -/
def Ty.inst (args : List GenericArg) : Ty → Ty
  | .unit => .unit
  | .scalar s => .scalar s
  | .arr elem len => .arr (elem.inst args) (natInst args len)
  | .struct fields linear => .struct (fields.inst args) linear
  | .enum payloads linear => .enum (payloads.inst args) linear
  | .ref exclusive target => .ref exclusive (target.inst args)
  | .slice exclusive elem => .slice exclusive (elem.inst args)
  | .slots elem len =>
    if elem = .unit ∧ 2 * holeBase ≤ len then
      match args[len - 2 * holeBase]? with
      | some (.type ty) => ty
      | _ => .slots elem len
    else .slots (elem.inst args) (natInst args len)
/-- A list of types with each placeholder replaced. -/
def TyList.inst (args : List GenericArg) : TyList → TyList
  | .nil => .nil
  | .cons ty rest => .cons (ty.inst args) (rest.inst args)
end

mutual
/-- Whether a type has no placeholder. -/
def Ty.closed : Ty → Bool
  | .unit | .scalar _ => true
  | .arr elem len | .slots elem len => len < holeBase && elem.closed
  | .struct fields _ | .enum fields _ => fields.closed
  | .ref _ target | .slice _ target => target.closed
/-- Whether no type of a list has a placeholder. -/
def TyList.closed : TyList → Bool
  | .nil => true
  | .cons ty rest => ty.closed && rest.closed
end

/-- An atom with a size placeholder replaced. -/
def Atom.inst (args : List GenericArg) : Atom → Atom
  | .var idx => .var idx
  | .lit ty value => .lit ty (if ty = .usize then natInst args value else value)
  | .unit => .unit

/-- A signature with each placeholder replaced. -/
def Sig.inst (args : List GenericArg) (sig : Sig) : Sig :=
  { params := sig.params.map (·.inst args), result := sig.result.inst args }

/-- A place with each placeholder replaced. -/
def Place.inst (args : List GenericArg) : Place → Place
  | .var idx => .var idx
  | .field base k => .field (base.inst args) k
  | .index base idx => .index (base.inst args) (idx.inst args)
  | .deref base => .deref (base.inst args)

mutual
/-- A term with each placeholder replaced by the argument given for it. -/
def Exp.inst (args : List GenericArg) : Exp → Exp
  | .atom a => .atom (a.inst args)
  | .bin op ty lhs rhs => .bin op ty (lhs.inst args) (rhs.inst args)
  | .checked op ty lhs rhs => .checked op ty (lhs.inst args) (rhs.inst args)
  | .un op ty arg => .un op ty (arg.inst args)
  | .read p => .read (p.inst args)
  | .borrow exclusive p => .borrow exclusive (p.inst args)
  | .borrow2 p q => .borrow2 (p.inst args) (q.inst args)
  | .slice exclusive p lo hi => .slice exclusive (p.inst args) (lo.inst args) (hi.inst args)
  | .len p => .len (p.inst args)
  | .mk ty elems => .mk (ty.inst args) (elems.map (·.inst args))
  | .ctor ty tag payload => .ctor (ty.inst args) tag (payload.inst args)
  | .call callee sig callArgs => .call callee (sig.inst args) (callArgs.map (·.inst args))
  | .letIn ty bound body => .letIn (ty.inst args) (bound.inst args) (body.inst args)
  | .assign p rhs => .assign (p.inst args) (rhs.inst args)
  | .seq first second => .seq (first.inst args) (second.inst args)
  | .ite cond thenBranch elseBranch =>
    .ite (cond.inst args) (thenBranch.inst args) (elseBranch.inst args)
  | .matchEnum scrut arms => .matchEnum (scrut.inst args) (arms.inst args)
  | .switch scrut cases arms dflt =>
    .switch (scrut.inst args) cases (arms.inst args) (dflt.inst args)
  | .loop ty lo hi limit body =>
    .loop ty (lo.inst args) (hi.inst args) (natInst args limit) (body.inst args)
  | .brk => .brk
  | .cont => .cont
  | .ret a => .ret (a.inst args)
/-- A list of arms with each placeholder replaced. -/
def ExpList.inst (args : List GenericArg) : ExpList → ExpList
  | .nil => .nil
  | .cons arm rest => .cons (arm.inst args) (rest.inst args)
end

/-- Whether an atom has no size placeholder. -/
def Atom.closed : Atom → Bool
  | .lit _ value => value < holeBase
  | _ => true

/-- Whether a place has no size placeholder. -/
def Place.closed : Place → Bool
  | .var _ => true
  | .field base _ | .deref base => base.closed
  | .index base idx => base.closed && idx.closed

mutual
/-- Whether a term has no placeholder. -/
def Exp.closed : Exp → Bool
  | .atom a | .ret a => a.closed
  | .bin _ _ lhs rhs | .checked _ _ lhs rhs => lhs.closed && rhs.closed
  | .un _ _ arg => arg.closed
  | .read p | .borrow _ p | .len p => p.closed
  | .borrow2 p q => p.closed && q.closed
  | .slice _ p lo hi => p.closed && lo.closed && hi.closed
  | .mk ty elems => ty.closed && elems.all (·.closed)
  | .ctor ty _ payload => ty.closed && payload.closed
  | .call _ sig callArgs =>
    sig.result.closed && sig.params.all (·.closed) && callArgs.all (·.closed)
  | .letIn ty bound body => ty.closed && bound.closed && body.closed
  | .assign p rhs => p.closed && rhs.closed
  | .seq first second => first.closed && second.closed
  | .ite cond thenBranch elseBranch => cond.closed && thenBranch.closed && elseBranch.closed
  | .matchEnum scrut arms => scrut.closed && arms.closed
  | .switch scrut _ arms dflt => scrut.closed && arms.closed && dflt.closed
  | .loop _ lo hi limit body => lo.closed && hi.closed && limit < holeBase && body.closed
  | .brk | .cont => true
/-- Whether no arm of a list has a placeholder. -/
def ExpList.closed : ExpList → Bool
  | .nil => true
  | .cons arm rest => arm.closed && rest.closed
end

/-- The instance of a generic function under `args`: its body and signature with every
placeholder replaced, under the symbol `sym`, and no longer generic. -/
def Fn.inst (sym : String) (args : List GenericArg) (f : Fn) : Fn :=
  { name := sym, sig := f.sig.inst args, body := f.body.inst args, params := [] }

/-- Whether a function has no placeholder in its signature and body. -/
def Fn.closed (f : Fn) : Bool :=
  f.sig.result.closed && f.sig.params.all (·.closed) && f.body.closed

/-! ## Instance symbols -/

/-- The key of a scalar type. -/
def Scalar.key : Scalar → String
  | .u64 => "w"
  | .u8 => "b"
  | .bool => "o"
  | .usize => "z"

/-- The number of types in a list. -/
def TyList.length : TyList → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

mutual
/-- The key of a type, a string from which the type can be read back, so two types have the same
key only when they are equal. -/
def Ty.key : Ty → String
  | .unit => "v"
  | .scalar s => s.key
  | .arr elem len => s!"A{len}_" ++ elem.key
  | .struct fields linear => s!"S{if linear then 1 else 0}{fields.length}_" ++ fields.key
  | .enum payloads linear => s!"E{if linear then 1 else 0}{payloads.length}_" ++ payloads.key
  | .ref exclusive target => s!"R{if exclusive then 1 else 0}" ++ target.key
  | .slice exclusive elem => s!"L{if exclusive then 1 else 0}" ++ elem.key
  | .slots elem len => s!"T{len}_" ++ elem.key
/-- The keys of a list of types, one after another. -/
def TyList.key : TyList → String
  | .nil => ""
  | .cons ty rest => ty.key ++ rest.key
end

/-- The key of an argument: a type's key, which starts with a letter, or a size in decimal. -/
def GenericArg.key : GenericArg → String
  | .type ty => ty.key
  | .size n => toString n

namespace Generic

/-- The symbol of the instance of the generic function `generic` under `args`: the generic
function's symbol followed by `$` and the key of each argument. -/
def instanceSymbol (generic : String) (args : List GenericArg) : String :=
  generic ++ String.join (args.map fun arg => "$" ++ arg.key)

/-- The symbol of an instance. -/
abbrev _root_.Millipede.Core.Instance.symbol (inst : Instance) : String :=
  instanceSymbol inst.generic inst.args

/-! ## Bounds in named quantities -/

/-- The quantity a parameter names: a size parameter's value, or the words of a value of a type
parameter's type, as `T.words`. -/
def _root_.Millipede.Core.GenericParam.quantity : GenericParam → String
  | .size name => name
  | .type name => name ++ ".words"

/-- The value of a factor of a quantity at an instance: the size given for a size parameter, or
the words of the type given for a type parameter. -/
def factorValue (width : Width) (params : List GenericParam) (args : List GenericArg)
    (factor : String) : Nat :=
  match (params.zip args).find? (·.1.quantity == factor) with
  | some (_, .size n) => n
  | some (_, .type ty) => (ty.size width + 7) / 8
  | none => 0

/-- The value of each named quantity at an instance: the product of its factors. -/
def quantity (width : Width) (params : List GenericParam) (args : List GenericArg)
    (name : String) : Nat :=
  (name.splitOn "*").foldl (fun acc factor => acc * factorValue width params args factor) 1

/-- Whether the arguments of an instance fit the parameters of its generic function: one for each
parameter, of its kind, and for each type parameter a type that has no placeholder, is not
linear and is passed by value. -/
def argsFit (params : List GenericParam) (args : List GenericArg) : Bool :=
  params.length == args.length && (params.zip args).all fun
    | (.type _, .type ty) => ty.closed && !ty.isLinear && !ty.isByRef
    | (.size _, .size n) => n < holeBase
    | _ => false

end Generic

/-! ## Polynomials -/

namespace LinExpr

/-- The constant `n`. -/
def ofNat (n : Nat) : LinExpr := { const := n, terms := [] }

/-- The quantity `name` times `coeff`. -/
def term (name : String) (coeff : Nat := 1) : LinExpr := { const := 0, terms := [(name, coeff)] }

/-- The coefficient of the quantity `name`. -/
def coeff (e : LinExpr) (name : String) : Nat :=
  (e.terms.filter (·.1 == name)).foldl (· + ·.2) 0

/-- The same function with one term for each quantity. -/
def normalize (e : LinExpr) : LinExpr :=
  { e with terms := (e.terms.map (·.1)).eraseDups.map fun name => (name, e.coeff name) }

/-- The sum of two functions. -/
protected def add (a b : LinExpr) : LinExpr :=
  normalize { const := a.const + b.const, terms := a.terms ++ b.terms }

instance : Add LinExpr := ⟨LinExpr.add⟩

/-- The name of the product of two quantities, with its factors sorted, so that equal products
have equal names. -/
def mulName (a b : String) : String :=
  "*".intercalate ((a.splitOn "*" ++ b.splitOn "*").mergeSort (· ≤ ·))

/-- The product of two functions, whose terms are products of quantities. -/
protected def mul (a b : LinExpr) : LinExpr :=
  normalize
    { const := a.const * b.const,
      terms := a.terms.map (fun t => (t.1, t.2 * b.const)) ++
        b.terms.map (fun t => (t.1, t.2 * a.const)) ++
        a.terms.flatMap fun ta => b.terms.map fun tb => (mulName ta.1 tb.1, ta.2 * tb.2) }

instance : Mul LinExpr := ⟨LinExpr.mul⟩

/-- A function at least as large as each of two, taking the larger coefficient of each
quantity. -/
def maxCw (a b : LinExpr) : LinExpr :=
  { const := max a.const b.const,
    terms := ((a.terms ++ b.terms).map (·.1)).eraseDups.map fun name =>
      (name, max (a.coeff name) (b.coeff name)) }

end LinExpr

namespace Generic

/-- A number of a generic function's body as a function of its parameters: a size placeholder is
its parameter's quantity. -/
def natPoly (params : List GenericParam) (n : Nat) : LinExpr :=
  if holeBase ≤ n then
    match params[n - holeBase]? with
    | some param => .term param.quantity
    | none => .ofNat n
  else .ofNat n

mutual
/-- At least the words of a value of a type, as a function of the parameters. A closed type has
its own words; an array has at most its length times its element's words, because every element
type is aligned to at most a word. -/
def wordsPoly (width : Width) (params : List GenericParam) (ty : Ty) : LinExpr :=
  if ty.closed then .ofNat ((ty.size width + 7) / 8) else match ty with
  | .slots elem len =>
    if elem = .unit ∧ 2 * holeBase ≤ len then
      match params[len - 2 * holeBase]? with
      | some param => .term param.quantity
      | none => .ofNat 0
    else natPoly params len * (wordsPoly width params elem + .ofNat 1)
  | .arr elem len => natPoly params len * wordsPoly width params elem
  | .struct fields _ => .ofNat 1 + wordsListPoly width params fields
  | .enum payloads _ => .ofNat 1 + wordsMaxPoly width params payloads
  | ty => .ofNat ((ty.size width + 7) / 8)
/-- At least the words of the fields of a structure. -/
def wordsListPoly (width : Width) (params : List GenericParam) : TyList → LinExpr
  | .nil => .ofNat 0
  | .cons ty rest => wordsPoly width params ty + wordsListPoly width params rest
/-- At least the words of the largest payload of an enum. -/
def wordsMaxPoly (width : Width) (params : List GenericParam) : TyList → LinExpr
  | .nil => .ofNat 0
  | .cons ty rest => (wordsPoly width params ty).maxCw (wordsMaxPoly width params rest)
end

/-- What the bound of a generic body is computed from. This is data. -/
structure BoundCtx where
  /-- the parameters of the generic function -/
  params : List GenericParam
  /-- the instructions one node may take -/
  node : LinExpr
  /-- the declared cost of each function the body calls, by symbol -/
  callee : String → LinExpr

mutual
/-- The instructions on the worst path through a generic body, as a function of its parameters,
with the declared cost of each call: the symbolic form of `Exp.localBound` and `Exp.callCount`. -/
def expBound (ctx : BoundCtx) : Exp → LinExpr
  | .letIn _ bound body => ctx.node + expBound ctx bound + expBound ctx body
  | .assign _ rhs => ctx.node + expBound ctx rhs
  | .seq first second => ctx.node + expBound ctx first + expBound ctx second
  | .ite _ thenBranch elseBranch =>
    ctx.node + (expBound ctx thenBranch).maxCw (expBound ctx elseBranch)
  | .matchEnum _ arms => ctx.node + armsBound ctx arms
  | .switch _ _ arms dflt => ctx.node + (armsBound ctx arms).maxCw (expBound ctx dflt)
  | .loop _ _ _ limit body => ctx.node + natPoly ctx.params limit * expBound ctx body
  | .call callee _ _ =>
    ctx.node + match callee with
      | .fn sym => ctx.callee sym
      | _ => .ofNat 0
  | _ => ctx.node
/-- The largest bound of an arm of a list. -/
def armsBound (ctx : BoundCtx) : ExpList → LinExpr
  | .nil => .ofNat 0
  | .cons arm rest => (expBound ctx arm).maxCw (armsBound ctx rest)
end

end Generic

/-- The declaration of the instance of the generic function `decl` under `args`, which is what a
caller's compile reads: the instance's symbol and signature, and the generic function's bounds at
the arguments. It is refused when `decl` is not generic or the arguments do not fit. -/
def Decl.instantiate (width : Width) (decl : Decl) (args : List GenericArg) : Except String Decl := do
  let some generic := decl.generic
    | throw s!"{decl.name} is not generic"
  let params := generic.params
  unless Generic.argsFit params args do
    throw s!"the arguments of an instance of {decl.name} do not fit its parameters"
  let value : String → Nat := Generic.quantity width params args
  let sym := Generic.instanceSymbol decl.name args
  return { name := sym, sig := decl.sig.inst args,
           cost := .ofNat (decl.cost.eval value), stack := generic.stack.eval value,
           bounded := decl.bounded }

end Millipede.Core
