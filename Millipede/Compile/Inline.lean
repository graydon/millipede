module

public import Millipede.Core.Decl
public import Millipede.Compile.InlineShape
public import Millipede.Compile.BorrowSound

/-!
# The inliner

The inliner is a Core pass that replaces a call of a function marked `inline`, or of a small
private function of the module without an `inline` mark, by the function's body, which it takes
from the callee's declaration or from an earlier function in the module. The substitute does what
the call does, in the caller's store. A call passes a reference parameter the value its reference points at, and writes the parameter's final value
back when the callee returns, so the substitute binds each reference argument and a copy of the
value it points at, runs the body on parameters that borrow those copies, and then assigns each
exclusive parameter's copy back through its reference, in parameter order. Every other
parameter is bound to its argument. The body sees its parameters as its innermost variables and
the copies just below them, as a callee sees its parameters and their targets, so it needs no
renaming. Because the substitute copies as the call does, it keeps the call's meaning whether or
not two arguments name one place.

A slice is passed through rather than copied, as a C compiler passes it, so the body indexes the
caller's array. Its argument is bound with the references, its copy is `()`, which keeps the cells
of the body where a callee has them, and its parameter is the argument. The inliner substitutes
a slice only when it is exclusive and comes before every reference parameter, so the call writes
the slice's elements back before any reference's value, as the substitute writes them in place
before its write-backs, and the two end alike even when a reference points into the slice's
array. `Millipede.Compile.InlineShape` says which bodies and parameters the inliner can
substitute, and a call of any other function stays a call. The inliner substitutes transitively up
to `inlineDepth` levels deep, so a small helper called inside a substituted body is also inlined
within its module without risking unbounded expansion.

`Inline.Statement` says that the pass keeps the meaning of every function, and
`Inline.statement` of `Millipede.Compile.InlineCall` proves it: a substitute runs as the call it
replaces, and a checked function passes a reference wherever a callee takes one and values
without references.
-/

namespace Millipede.Inline

open Millipede.Core

/-- An atom with its variable index raised by `k`, for use under `k` more bindings. -/
@[expose]
public def shiftAtom (k : Nat) : Atom → Atom
  | .var idx => .var (idx + k)
  | a => a

/-- The type a reference points at, or the type itself when it is not a reference. -/
public def refTarget : Ty → Ty
  | .ref _ target => target
  | ty => ty

/-- The types of the parameters passed by reference with their arguments, in parameter order. -/
@[expose]
public def refArgs {α : Type} : List Ty → List α → List (Ty × α)
  | ty :: tys, a :: as => if ty.isByRef then (ty, a) :: refArgs tys as else refArgs tys as
  | _, _ => []

/-- `rest` under a `let` of each reference argument, the `k`th read under the `k` bindings
before it, so that the write-back after the body finds the places the call was passed. -/
@[expose]
public def bindRefs (rest : Exp) : List (Ty × Atom) → Nat → Exp
  | [], _ => rest
  | (ty, a) :: more, k => .letIn ty (.atom (shiftAtom k a)) (bindRefs rest more (k + 1))

/-- `rest` under a `let` of a copy of the value each of `count` references of types `tys` points
at, each read through the reference bound `count` bindings before it. A slice's elements are not
copied, and its copy is `()`. -/
@[expose]
public def bindCopies (rest : Exp) (count : Nat) : List Ty → Exp
  | [] => rest
  | ty :: more =>
    if isSlice ty then .letIn .unit (.atom .unit) (bindCopies rest count more)
    else .letIn (refTarget ty) (.read (.deref (.var (count - 1)))) (bindCopies rest count more)

/-- The body under a `let` of each parameter, in order, above the `count` references and their
`count` copies: parameter `i`, the `j`th passed by reference, borrows its copy or, for a slice,
is the argument bound with the references, and any other parameter is its argument. -/
@[expose]
public def bindParams (body : Exp) (count : Nat) : List Ty → List Atom → Nat → Nat → Exp
  | ty :: tys, a :: as, i, j =>
    if ty.isByRef then
      .letIn ty
        (if isSlice ty then .atom (.var (2 * count + i - j - 1))
        else .borrow ty.isExclusive (.var (count + i - j - 1)))
        (bindParams body count tys as (i + 1) (j + 1))
    else .letIn ty (.atom (shiftAtom (2 * count + i) a)) (bindParams body count tys as (i + 1) j)
  | _, _, _, _ => body

/-- The write-back after the body, whose value is bound above the `count` references of types
`tys` and their copies: the copy of each exclusive reference's value, the `j`th, is assigned
through the reference in parameter order, and the value is the body's. -/
@[expose]
public def writeBacks (count : Nat) : List Ty → Nat → Exp
  | [], _ => .atom (.var 0)
  | ty :: more, j =>
    if writesBack ty then
      .seq (.assign (.deref (.var (2 * count - j))) (.read (.var (count - j))))
        (writeBacks count more (j + 1))
    else writeBacks count more (j + 1)

/-- The substitute for a call of `g` with arguments `args`, applying `transform` to `g.body`
before converting its tail `return`s to values: the call's copy-in, the transformed body, and the
call's write-back, or `none` when `g` cannot be substituted. -/
@[expose]
public def substituteFnWith (transform : Exp → Exp) (g : Fn) (args : List Atom) : Option Exp := do
  guard (args.length == g.sig.params.length && (refusal g).isNone)
  let body ← tailValue (transform g.body)
  let refs := refArgs g.sig.params args
  let tys := refs.map (·.1)
  let count := refs.length
  let call := bindParams body count g.sig.params args 0 0
  let inner :=
    if tys.any writesBack then .letIn g.sig.result call (writeBacks count tys 0) else call
  return bindRefs (bindCopies inner count tys) refs 0

/-- The substitute for a call of `g` with arguments `args`: the call's copy-in, the body with its
tail `return`s made values, and the call's write-back, or `none` when `g` cannot be substituted. -/
@[expose]
public def substituteFn (g : Fn) (args : List Atom) : Option Exp :=
  substituteFnWith id g args

/-- The most Core AST nodes a private function without an `inline` mark may have for the inliner
to inline its calls automatically within its module. -/
public def autoInlineLimit : Nat :=
  32

/-- The maximum nesting depth of transitive inlining within one function body. -/
public def inlineDepth : Nat :=
  2

/-- Whether `sym` names a private function of its module, whose name Lean places under `_private.`
and whose body no module interface publishes. -/
private def isPrivateSym (sym : String) : Bool :=
  sym.startsWith "_private."

/-- The number of nodes of a Core term. -/
public def expNodes : Exp → Nat
  | .letIn _ a b | .seq a b | .ite _ a b => 1 + expNodes a + expNodes b
  | .assign _ rhs | .loop _ _ _ _ rhs => 1 + expNodes rhs
  | .matchEnum _ arms => 1 + armNodes arms
  | .switch _ _ arms dflt => 1 + armNodes arms + expNodes dflt
  | _ => 1
where
  /-- The number of nodes of the arms of a `match`. -/
  armNodes : ExpList → Nat
    | .nil => 0
    | .cons arm rest => expNodes arm + armNodes rest

/-- Whether the inliner may substitute calls of `g`: either `g` is marked `inline`, or `g` is a
concrete private function whose body has a shape the inliner substitutes and at most
`autoInlineLimit` nodes. -/
public def canInline (g : Fn) : Bool :=
  g.inline ||
    (isPrivateSym g.name && g.params.isEmpty && (refusal g).isNone &&
      expNodes g.body ≤ autoInlineLimit)

/-- The substitute for a call of an inlinable function among `inlinable`, applying `transform` to
the callee's tail-valued body, if there is one. -/
@[expose]
public def substituteWith (transform : Exp → Exp) (inlinable : List Fn) (sym : String) (sig : Sig)
    (args : List Atom) : Option Exp := do
  let g ← inlinable.find? fun g => canInline g && g.name == sym
  guard (g.sig == sig)
  substituteFnWith transform g args

/-- The substitute for a call of an inlinable function among `inlinable`, if there is one. -/
@[expose]
public def substitute (inlinable : List Fn) (sym : String) (sig : Sig) (args : List Atom) :
    Option Exp :=
  substituteWith id inlinable sym sig args

mutual
/-- One pass replacing every call of an inlinable function with its substitute, applying `step` to
each substituted callee's tail-valued body. -/
@[expose]
public def inlineExpStep (step : Exp → Exp) (inlinable : List Fn) : Exp → Exp
  | e@(.call (.fn sym) sig args) => (substituteWith step inlinable sym sig args).getD e
  | .letIn ty bound body =>
    .letIn ty (inlineExpStep step inlinable bound) (inlineExpStep step inlinable body)
  | .assign p rhs => .assign p (inlineExpStep step inlinable rhs)
  | .seq a b => .seq (inlineExpStep step inlinable a) (inlineExpStep step inlinable b)
  | .ite c a b => .ite c (inlineExpStep step inlinable a) (inlineExpStep step inlinable b)
  | .matchEnum p arms => .matchEnum p (inlineArmsStep step inlinable arms)
  | .switch a cases arms dflt =>
    .switch a cases (inlineArmsStep step inlinable arms) (inlineExpStep step inlinable dflt)
  | .loop ty lo hi limit body => .loop ty lo hi limit (inlineExpStep step inlinable body)
  | e@(.atom _) | e@(.bin ..) | e@(.checked ..) | e@(.un ..) | e@(.read _) | e@(.borrow ..) |
    e@(.borrow2 ..) | e@(.slice ..) | e@(.len _) | e@(.mk ..) | e@(.ctor ..) |
    e@(.call (.externC _) ..) | e@(.call (.syscall _) ..) | e@.brk | e@.cont | e@(.ret _) => e
/-- One pass over match arms replacing calls using `step` on each substituted callee body. -/
@[expose]
public def inlineArmsStep (step : Exp → Exp) (inlinable : List Fn) : ExpList → ExpList
  | .nil => .nil
  | .cons arm rest => .cons (inlineExpStep step inlinable arm) (inlineArmsStep step inlinable rest)
end

/-- A term with calls of inlinable functions replaced up to `depth` nesting levels deep. -/
@[expose]
public def inlineExpFuel (inlinable : List Fn) : Nat → Exp → Exp
  | 0 => id
  | depth + 1 => inlineExpStep (inlineExpFuel inlinable depth) inlinable

/-- A term with calls of inlinable functions replaced up to `inlineDepth` nesting levels deep. -/
@[expose]
public def inlineExp (inlinable : List Fn) : Exp → Exp :=
  inlineExpFuel inlinable inlineDepth

/-- The bodies the inliner may substitute into a function: those that the declarations
`imports` publish, and those of the functions `earlier` in the module that `canInline` accepts.
A public function not marked `inline` and any private function above `autoInlineLimit` are never
handed to the inliner, so an edit of such a function changes no other function. -/
@[expose]
public def visible (imports : List Decl) (earlier : List Fn) : List Fn :=
  imports.filterMap (·.inlineBody) ++ earlier.filter canInline

/-- Inline a module's calls. A function's calls are replaced using the bodies `visible` gives
it from the functions of the module before it, so the inliner sees an imported function only
through its declaration and a function of the module only when it is marked `inline` or is a
small private function. -/
@[expose]
public def module (imports : List Decl) (m : Module) : Module :=
  { m with
    fns :=
      m.fns.mapIdx fun i f => { f with body := inlineExp (visible imports (m.fns.take i)) f.body } }

/-- The symbols reachable from `syms` through up to `depth` steps of inlinable calls. -/
@[expose]
public def reachableSyms (inlinable : List Fn) : Nat → List String → List String
  | 0, syms => syms
  | depth + 1, syms =>
    let next :=
      (inlinable.filter fun g => canInline g && syms.contains g.name).flatMap (·.body.callees)
    reachableSyms inlinable depth (syms ++ next)

/-- The functions among `inlinable` that `canInline` accepts and that the body of `f` calls
directly or through up to `inlineDepth` levels of inlining, which are the only ones whose bodies
inlining into `f` substitutes. -/
@[expose]
public def callees (inlinable : List Fn) (f : Fn) : List Fn :=
  let syms := reachableSyms inlinable (inlineDepth - 1) f.body.callees
  inlinable.filter fun g => canInline g && syms.contains g.name

/-- A function passes every check: its types and signature, and its linearity and borrows. -/
@[expose]
public def checked (width : Width) (callable : List (String × Sig)) (f : Fn) : Prop :=
  Check.fn width callable f = .ok () ∧ Borrow.fn width f = .ok ()

open Borrow.NoAlias (refFree) in
/-- A meaning gives back a result and final values without references whenever it is passed
values without references. This is a `Prop`. -/
@[expose]
public def RefFree (meaning : FnMeaning) : Prop :=
  ∀ passed world r,
    (∀ v ∈ passed, refFree v = true) →
      meaning passed world = some r → refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true

/-- What inlining into one function assumes. This is proof-only evidence. -/
public structure Premises (ctx : Ctx) (callable : List (String × Sig)) (inlinable : List Fn)
    (f : Fn) : Prop where
  /-- the environment gives each `inline` function the body calls the meaning of its own body -/
  envMeans : ∀ g ∈ callees inlinable f, ctx.env g.name = g.meaning ctx
  /-- each `inline` function the body calls passes the checks, with the signatures of its own
  calls -/
  inlinableChecked : ∀ g ∈ callees inlinable f, ∃ calls, checked ctx.width calls g
  /-- the function inlined into passes the checks -/
  fnChecked : checked ctx.width callable f
  /-- the functions the body calls, and those that the `inline` functions it calls call, give
  back no reference when passed none -/
  calleesRefFree :
    ∀ sym ∈ f.body.callees ++ (callees inlinable f).flatMap (·.body.callees), RefFree (ctx.env sym)

/-- Inlining keeps the meaning of a function: when the function and the `inline` functions it
calls pass the checks, the environment gives each of those the meaning of its body, and the
arguments and the callees' results hold no reference, a call of the function that gives back a
result gives back the same result, final values and world after inlining. The cost counted in
steps may differ, which is why only these are compared. A substitute runs the callee's body
higher in the store, and the checks make sure that the body follows only references it made or
was passed, which move with it. A value of a type without references that held one anyway, as
an argument or a callee's result, would not move, and the body could follow it by indexing an
array, so the arguments and the callees' results must hold none. -/
@[expose]
public def Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (inlinable : List Fn) (f : Fn) (args : List Val)
    (world : World) (r : CallResult),
    Premises ctx callable inlinable f →
      (∀ v ∈ args, Borrow.NoAlias.refFree v = true) →
      f.meaning ctx args world = some r →
      (({ f with body := inlineExp inlinable f.body } : Fn).meaning ctx args world).map
          (fun r' => (r'.result, r'.finals, r'.world)) =
        some (r.result, r.finals, r.world)

end Millipede.Inline
