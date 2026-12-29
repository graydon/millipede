module

public import Millipede.Core.Syntax

/-!
# What the inliner can substitute

The inliner replaces a call of a function marked `inline` by the function's body when the body
and the parameters have a shape it can substitute, and `refusal` names the first shape that stops
it. A body can be substituted when every `return` in it is in tail position, where its value is
the value of the body, and when it names no variable but its parameters and its own bindings, which
holds for every checked body. A tail `return a` becomes the atom `a`.

The parameters can be passed when the target of each reference parameter is not linear, because
the substitute copies it, and when at most one parameter is a slice, which is exclusive and comes
before every reference parameter. The substitute passes the caller's slice through to the body,
so the body writes the caller's elements in place, and a call writes them back before the targets
of the references that follow, as the substitute's write-back does after the body. A shared slice
is refused, because the meaning of a call does not show that the callee leaves its elements alone,
and nor does it show that a slice the caller passes lies inside its array.

`mp def inline` warns with the reason when a function can never be substituted, because the
inliner then leaves every call of it in place.
-/

namespace Millipede.Inline

open Millipede.Core

mutual
/-- The term with each `return` in tail position replaced by its atom, or `none` when a
`return` is somewhere else. -/
@[expose]
public def tailValue : Exp → Option Exp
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
  | .assign p rhs => do
    guard (noRet rhs);
    return .assign p rhs
  | .loop ty lo hi limit body => do
    guard (noRet body);
    return .loop ty lo hi limit body
  | e@(.atom _) | e@(.bin ..) | e@(.checked ..) | e@(.un ..) | e@(.read _) | e@(.borrow ..) |
    e@(.borrow2 ..) | e@(.slice ..) | e@(.len _) | e@(.mk ..) | e@(.ctor ..) | e@(.call ..) |
    e@.brk | e@.cont => some e
/-- The arms with their tail `return`s replaced. -/
@[expose]
public def tailArms : ExpList → Option ExpList
  | .nil => some .nil
  | .cons arm rest => return .cons (← tailValue arm) (← tailArms rest)
/-- Whether a term has no `return`. -/
@[expose]
public def noRet : Exp → Bool
  | .ret _ => false
  | .letIn _ a b | .seq a b | .ite _ a b => noRet a && noRet b
  | .matchEnum _ arms => armsNoRet arms
  | .switch _ _ arms dflt => armsNoRet arms && noRet dflt
  | .assign _ rhs => noRet rhs
  | .loop _ _ _ _ body => noRet body
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont => true
/-- Whether no arm has a `return`. -/
@[expose]
public def armsNoRet : ExpList → Bool
  | .nil => true
  | .cons arm rest => noRet arm && armsNoRet rest
end

/-- Whether an atom names only variables below `k`. -/
@[expose]
public def inScopeAtom (k : Nat) : Atom → Bool
  | .var idx => decide (idx < k)
  | .lit .. | .unit => true

/-- Whether a place names only variables below `k`. -/
@[expose]
public def inScopePlace (k : Nat) : Place → Bool
  | .var idx => decide (idx < k)
  | .field base _ => inScopePlace k base
  | .index base a => inScopePlace k base && inScopeAtom k a
  | .deref base => inScopePlace k base

mutual
/-- Whether a term names only variables below `k`, counting its own bindings: a term in scope of
the `k` variables nearest to it names no cell below them. -/
@[expose]
public def inScope (k : Nat) : Exp → Bool
  | .atom a | .un _ _ a | .ctor _ _ a | .ret a => inScopeAtom k a
  | .bin _ _ a b | .checked _ _ a b => inScopeAtom k a && inScopeAtom k b
  | .read p | .borrow _ p | .len p => inScopePlace k p
  | .borrow2 p q => inScopePlace k p && inScopePlace k q
  | .slice _ p lo hi => inScopePlace k p && inScopeAtom k lo && inScopeAtom k hi
  | .mk _ args | .call _ _ args => args.all (inScopeAtom k)
  | .letIn _ bound body => inScope k bound && inScope (k + 1) body
  | .assign p rhs => inScopePlace k p && inScope k rhs
  | .seq a b => inScope k a && inScope k b
  | .ite c a b => inScopeAtom k c && inScope k a && inScope k b
  | .matchEnum p arms => inScopePlace k p && inScopeArms (k + 1) arms
  | .switch a _ arms dflt => inScopeAtom k a && inScopeArms k arms && inScope k dflt
  | .loop _ lo hi _ body => inScopeAtom k lo && inScopeAtom k hi && inScope (k + 1) body
  | .brk | .cont => true
/-- Whether every arm names only variables below `k`. -/
@[expose]
public def inScopeArms (k : Nat) : ExpList → Bool
  | .nil => true
  | .cons arm rest => inScope k arm && inScopeArms k rest
end

/-- Whether a parameter type is a slice. -/
@[expose]
public def isSlice : Ty → Bool
  | .slice .. => true
  | _ => false

/-- Whether the substitute writes a parameter's copy back after the body: an exclusive
reference. A slice is written in place. -/
@[expose]
public def writesBack : Ty → Bool
  | .ref exclusive _ => exclusive
  | _ => false

/-- Why the inliner cannot pass the arguments of parameters of types `tys`, or `none` when it
can. `refSeen` says whether an earlier parameter is passed by reference. -/
@[expose]
public def paramsRefusal (refSeen : Bool) : List Ty → Option String
  | [] => none
  | ty :: rest =>
    match ty with
    | .ref _ target =>
      if target.isLinear then some "a parameter is a reference to a linear value"
      else paramsRefusal true rest
    | .slice exclusive _ =>
      if !exclusive then some "a parameter is a shared slice"
      else
        if refSeen then some "a slice parameter comes after a reference or slice parameter"
        else paramsRefusal true rest
    | _ => paramsRefusal refSeen rest

/-- Why the inliner never substitutes a call of `g`, or `none` when it substitutes every call
made with one argument per parameter. -/
@[expose]
public def refusal (g : Fn) : Option String :=
  match tailValue g.body with
  | none => some "it returns from somewhere other than the end of its body"
  | some _ =>
    match paramsRefusal false g.sig.params with
    | some reason => some reason
    | none =>
      if inScope g.sig.params.length g.body then none
      else some "its body names a variable that is not a parameter or a local"

end Millipede.Inline
