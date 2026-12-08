module

public import Millipede.Core.Decl
public import Millipede.Compile.BorrowSound

/-!
# The inliner

The inliner is a Core pass that replaces a call of a function marked `inline` by the function's
body, which it takes from the callee's declaration or from an `inline` function earlier in the
module. The substitute does what the call does, in the caller's store. A call passes a
reference parameter the value its reference points at, and writes the parameter's final value
back when the callee returns, so the substitute binds each reference argument and a copy of the
value it points at, runs the body on parameters that borrow those copies, and then assigns each
exclusive parameter's copy back through its reference, in parameter order. Every other
parameter is bound to its argument. The body sees its parameters as its innermost variables and
the copies just below them, as a callee sees its parameters and their targets, so it needs no
renaming. Because the substitute copies as the call does, it keeps the call's meaning whether or
not two arguments name one place.

A body can be substituted only when every `return` in it is in tail position, where its value is
the value of the body, and when no parameter is a slice, whose elements Core cannot copy into a
variable, or a reference to a linear value. A tail `return a` becomes the atom `a`, and a
function whose body returns from elsewhere, such as from inside a loop, is called as before.
The inliner substitutes once, so a call inside a substituted body stays a call.

`Inline.Statement` says that the pass keeps the meaning of every function, and
`Millipede.Compile.InlineProofs` proves it from two claims about single functions: that a
substitute runs as the call it replaces, and that a checked function passes a reference
wherever a callee takes one and values without references.
-/

@[expose] public section

namespace Millipede.Inline

open Millipede.Core

/-- An atom with its variable index raised by `k`, for use under `k` more bindings. -/
def shiftAtom (k : Nat) : Atom → Atom
  | .var idx => .var (idx + k)
  | a => a

mutual
/-- The term with each `return` in tail position replaced by its atom, or `none` when a
`return` is somewhere else. -/
def tailValue : Exp → Option Exp
  | .ret a => some (.atom a)
  | .letIn ty bound body => do
    guard (noRet bound)
    return .letIn ty bound (← tailValue body)
  | .seq first second => do
    guard (noRet first)
    return .seq first (← tailValue second)
  | .ite c t e => return .ite c (← tailValue t) (← tailValue e)
  | .matchEnum p arms => return .matchEnum p (← tailArms arms)
  | .switch a cases arms dflt => return .switch a cases (← tailArms arms) (← tailValue dflt)
  | .assign p rhs => do guard (noRet rhs); return .assign p rhs
  | .loop ty lo hi limit body => do guard (noRet body); return .loop ty lo hi limit body
  | e@(.atom _) | e@(.bin ..) | e@(.checked ..) | e@(.un ..) | e@(.read _) | e@(.borrow ..)
  | e@(.borrow2 ..) | e@(.slice ..) | e@(.len _) | e@(.mk ..) | e@(.ctor ..) | e@(.call ..)
  | e@.brk | e@.cont => some e
/-- The arms with their tail `return`s replaced. -/
def tailArms : ExpList → Option ExpList
  | .nil => some .nil
  | .cons arm rest => return .cons (← tailValue arm) (← tailArms rest)
/-- Whether a term has no `return`. -/
def noRet : Exp → Bool
  | .ret _ => false
  | .letIn _ a b | .seq a b | .ite _ a b => noRet a && noRet b
  | .matchEnum _ arms => armsNoRet arms
  | .switch _ _ arms dflt => armsNoRet arms && noRet dflt
  | .assign _ rhs => noRet rhs
  | .loop _ _ _ _ body => noRet body
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice ..
  | .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont => true
/-- Whether no arm has a `return`. -/
def armsNoRet : ExpList → Bool
  | .nil => true
  | .cons arm rest => noRet arm && armsNoRet rest
end

/-- The type a reference points at, or the type itself when it is not a reference. -/
def refTarget : Ty → Ty
  | .ref _ target => target
  | ty => ty

/-- Whether the inliner can pass an argument of a parameter type: by value, or by a reference to
a value that is not linear, which the substitute copies. A slice parameter cannot be passed,
because Core has no term that copies a slice's elements into a variable. -/
def passable : Ty → Bool
  | .slice .. => false
  | .ref _ target => !target.isLinear
  | _ => true

/-- The types of the parameters passed by reference with their arguments, in parameter order. -/
def refArgs {α : Type} : List Ty → List α → List (Ty × α)
  | ty :: tys, a :: as => if ty.isByRef then (ty, a) :: refArgs tys as else refArgs tys as
  | _, _ => []

/-- `rest` under a `let` of each reference argument, the `k`th read under the `k` bindings
before it, so that the write-back after the body finds the places the call was passed. -/
def bindRefs (rest : Exp) : List (Ty × Atom) → Nat → Exp
  | [], _ => rest
  | (ty, a) :: more, k => .letIn ty (.atom (shiftAtom k a)) (bindRefs rest more (k + 1))

/-- `rest` under a `let` of a copy of the value each of `count` references of types `tys` points
at, each read through the reference bound `count` bindings before it. -/
def bindCopies (rest : Exp) (count : Nat) : List Ty → Exp
  | [] => rest
  | ty :: more =>
    .letIn (refTarget ty) (.read (.deref (.var (count - 1)))) (bindCopies rest count more)

/-- The body under a `let` of each parameter, in order, above the `count` references and their
`count` copies: parameter `i`, the `j`th passed by reference, borrows its copy, and any other
parameter is its argument. -/
def bindParams (body : Exp) (count : Nat) : List Ty → List Atom → Nat → Nat → Exp
  | ty :: tys, a :: as, i, j =>
    if ty.isByRef then
      .letIn ty (.borrow ty.isExclusive (.var (count + i - j - 1)))
        (bindParams body count tys as (i + 1) (j + 1))
    else .letIn ty (.atom (shiftAtom (2 * count + i) a)) (bindParams body count tys as (i + 1) j)
  | _, _, _, _ => body

/-- The write-back after the body, whose value is bound above the `count` references of types
`tys` and their copies: the copy of each exclusive reference's value, the `j`th, is assigned
through the reference in parameter order, and the value is the body's. -/
def writeBacks (count : Nat) : List Ty → Nat → Exp
  | [], _ => .atom (.var 0)
  | ty :: more, j =>
    if ty.isExclusive then
      .seq (.assign (.deref (.var (2 * count - j))) (.read (.var (count - j))))
        (writeBacks count more (j + 1))
    else writeBacks count more (j + 1)

/-- The substitute for a call of `g` with arguments `args`: the call's copy-in, the body with its
tail `return`s made values, and the call's write-back, or `none` when `g` cannot be substituted. -/
def substituteFn (g : Fn) (args : List Atom) : Option Exp := do
  guard (args.length == g.sig.params.length && g.sig.params.all passable)
  let body ← tailValue g.body
  let refs := refArgs g.sig.params args
  let tys := refs.map (·.1)
  let count := refs.length
  let call := bindParams body count g.sig.params args 0 0
  let inner :=
    if tys.any (·.isExclusive) then .letIn g.sig.result call (writeBacks count tys 0) else call
  return bindRefs (bindCopies inner count tys) refs 0

/-- The substitute for a call of a function marked `inline` among `inlinable`, if there is one. -/
def substitute (inlinable : List Fn) (sym : String) (sig : Sig) (args : List Atom) :
    Option Exp := do
  let g ← inlinable.find? fun g => g.inline && g.name == sym
  guard (g.sig == sig)
  substituteFn g args

mutual
/-- A term with every call of an inlinable function replaced by its substitute. -/
def inlineExp (inlinable : List Fn) : Exp → Exp
  | e@(.call (.fn sym) sig args) => (substitute inlinable sym sig args).getD e
  | .letIn ty bound body => .letIn ty (inlineExp inlinable bound) (inlineExp inlinable body)
  | .assign p rhs => .assign p (inlineExp inlinable rhs)
  | .seq a b => .seq (inlineExp inlinable a) (inlineExp inlinable b)
  | .ite c a b => .ite c (inlineExp inlinable a) (inlineExp inlinable b)
  | .matchEnum p arms => .matchEnum p (inlineArms inlinable arms)
  | .switch a cases arms dflt =>
    .switch a cases (inlineArms inlinable arms) (inlineExp inlinable dflt)
  | .loop ty lo hi limit body => .loop ty lo hi limit (inlineExp inlinable body)
  | e@(.atom _) | e@(.bin ..) | e@(.checked ..) | e@(.un ..) | e@(.read _) | e@(.borrow ..)
  | e@(.borrow2 ..) | e@(.slice ..) | e@(.len _) | e@(.mk ..) | e@(.ctor ..)
  | e@(.call (.externC _) ..) | e@(.call (.syscall _) ..) | e@.brk | e@.cont | e@(.ret _) => e
/-- The arms with every call of an inlinable function replaced. -/
def inlineArms (inlinable : List Fn) : ExpList → ExpList
  | .nil => .nil
  | .cons arm rest => .cons (inlineExp inlinable arm) (inlineArms inlinable rest)
end

/-- The bodies the inliner may substitute into a function: those that the declarations
`imports` publish, and those of the functions `earlier` in the module that are marked `inline`.
The body of a function not marked `inline` is never handed to the inliner, so an edit of it changes
no other function. -/
def visible (imports : List Decl) (earlier : List Fn) : List Fn :=
  imports.filterMap (·.inlineBody) ++ earlier.filter (·.inline)

/-- Inline a module's calls. A function's calls are replaced using the bodies `visible` gives
it from the functions of the module before it, so the inliner sees an imported function only
through its declaration and a function of the module only when it is marked `inline`. -/
def module (imports : List Decl) (m : Module) : Module :=
  { m with fns := m.fns.mapIdx fun i f =>
      { f with body := inlineExp (visible imports (m.fns.take i)) f.body } }

/-- The functions among `inlinable` that are marked `inline` and that the body of `f` calls,
which are the only ones whose bodies inlining into `f` substitutes. -/
def callees (inlinable : List Fn) (f : Fn) : List Fn :=
  inlinable.filter fun g => g.inline && f.body.callees.contains g.name

/-- A function passes every check: its types and signature, and its linearity and borrows. -/
def checked (width : Width) (callable : List (String × Sig)) (f : Fn) : Prop :=
  Check.fn width callable f = .ok () ∧ Borrow.fn width f = .ok ()

open Borrow.NoAlias (refFree) in
/-- A meaning gives back a result and final values without references whenever it is passed
values without references. This is a `Prop`. -/
def RefFree (meaning : FnMeaning) : Prop :=
  ∀ passed world r, (∀ v ∈ passed, refFree v = true) → meaning passed world = some r →
    refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true

/-- What inlining into one function assumes. This is proof-only evidence. -/
structure Premises (ctx : Ctx) (callable : List (String × Sig)) (inlinable : List Fn)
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
  calleesRefFree : ∀ sym ∈ f.body.callees ++ (callees inlinable f).flatMap (·.body.callees),
    RefFree (ctx.env sym)

/-- Inlining keeps the meaning of a function: when the function and the `inline` functions it
calls pass the checks, the environment gives each of those the meaning of its body, and the
arguments and the callees' results hold no reference, a call of the function that gives back a
result gives back the same result, final values and world after inlining. The cost counted in
steps may differ, which is why only these are compared. A substitute runs the callee's body
higher in the store, and the checks make sure that the body follows only references it made or
was passed, which move with it. A value of a type without references that held one anyway, as
an argument or a callee's result, would not move, and the body could follow it by indexing an
array, so the arguments and the callees' results must hold none. -/
def Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (inlinable : List Fn) (f : Fn)
    (args : List Val) (world : World) (r : CallResult),
    Premises ctx callable inlinable f → (∀ v ∈ args, Borrow.NoAlias.refFree v = true) →
    f.meaning ctx args world = some r →
    (({ f with body := inlineExp inlinable f.body } : Fn).meaning ctx args world).map
      (fun r' => (r'.result, r'.finals, r'.world)) = some (r.result, r.finals, r.world)

end Millipede.Inline
