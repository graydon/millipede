module

public import Millipede.Core.Decl
public import Millipede.Compile.Borrow

/-!
# The inliner

The inliner is a Core pass that replaces a call of a function marked `inline` by the function's
body. The body sees its parameters as its only variables, so the call becomes a `let` of each
argument in parameter order around the body, and the body needs no renaming. An argument of a
reference type becomes a `let` of a copy of the reference, so the body writes through it to the
caller's place directly, where the call wrote the final value back when it returned.

A body can be substituted only when every `return` in it is in tail position, where its value is
the value of the body. A tail `return a` becomes the atom `a`, and a function whose body returns
from elsewhere, such as from inside a loop, is called as before. The inliner substitutes once,
so a call inside a substituted body stays a call.

`Inline.Statement` says that the pass keeps the meaning of every function.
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

/-- The body of a call with its arguments bound in parameter order: the `k`th argument, counted
from 0, is read under the `k` bindings before it. -/
def bindArgs (body : Exp) : List Ty → List Atom → Nat → Exp
  | ty :: tys, a :: as, k => .letIn ty (.atom (shiftAtom k a)) (bindArgs body tys as (k + 1))
  | _, _, _ => body

/-- The substitute for a call of a function marked `inline` among `inlinable`, if there is one:
its body with tail `return`s made values and its arguments bound. -/
def substitute (inlinable : List Fn) (sym : String) (sig : Sig) (args : List Atom) :
    Option Exp := do
  let f ← inlinable.find? fun f => f.inline && f.name == sym
  guard (f.sig == sig && args.length == sig.params.length)
  let body ← tailValue f.body
  return bindArgs body sig.params args 0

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

/-- What inlining into one function assumes. This is proof-only evidence. -/
structure Premises (ctx : Ctx) (callable : List (String × Sig)) (inlinable : List Fn)
    (f : Fn) : Prop where
  /-- the environment gives each `inline` function the body calls the meaning of its own body -/
  envMeans : ∀ g ∈ callees inlinable f, ctx.env g.name = g.meaning ctx
  /-- each `inline` function the body calls passes the checks -/
  inlinableChecked : ∀ g ∈ callees inlinable f, checked ctx.width callable g
  /-- the function inlined into passes the checks -/
  fnChecked : checked ctx.width callable f

/-- Inlining keeps the meaning of a function: when the function and the `inline` functions it
calls pass the checks and the environment gives each of those the meaning of its body, a call
of the function that gives back a result gives back the same result, final values and world
after inlining. The cost counted in steps may differ, which is why only these are compared. The
checks matter: without the borrow checker, a callee given one exclusive reference twice would
see its own writes through the other one only after inlining. -/
def Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (inlinable : List Fn) (f : Fn)
    (args : List Val) (world : World) (r : CallResult),
    Premises ctx callable inlinable f →
    f.meaning ctx args world = some r →
    (({ f with body := inlineExp inlinable f.body } : Fn).meaning ctx args world).map
      (fun r' => (r'.result, r'.finals, r'.world)) = some (r.result, r.finals, r.world)

end Millipede.Inline
