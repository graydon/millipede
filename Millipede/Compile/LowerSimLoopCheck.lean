module

public import Millipede.Compile.Borrow

/-!
# The borrow checker does not read whether a term is inside a loop, nor what it may call

The type checker checks a loop's body with `inLoop` set, while the borrow checker checks it in the
context without that flag, and it checks a function's body knowing the signatures it may call,
which the borrow checker is not given. `borrowExp_inLoop` says that the borrow checker gives the
same answer whatever the flag and the callable functions are, so the simulation of a loop and of
a whole function can use one context for both. Each lemma says the same of one function the
checker calls, by unfolding along that function's recursion.
-/

namespace Millipede.Borrow

open Millipede.Core

/-- The checker's context with `inLoop` set to `b` and the callable functions `callable`. -/
@[expose] public def _root_.Millipede.Check.Ctx.withLoop (ctx : Check.Ctx) (b : Bool)
    (callable : List (String × Sig) := ctx.callable) : Check.Ctx :=
  { ctx with
    inLoop := b, callable }

@[simp]
private theorem withLoop_vars (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) :
    (ctx.withLoop b c).vars = ctx.vars :=
  rfl

@[simp]
private theorem withLoop_push (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (ty : Ty)
    (binder : Check.Binder) :
    (ctx.withLoop b c).push ty binder = (ctx.push ty binder).withLoop b c :=
  rfl

/-- `placeTy` does not read the flag. -/
@[simp]
private theorem placeTy_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (p : Place) :
    Check.placeWritable.placeTy (ctx.withLoop b c) p = Check.placeWritable.placeTy ctx p := by
  cases p <;> simp [Check.placeWritable.placeTy, placeTy_inLoop] <;> rfl

/-- `rootPath` does not read the flag. -/
@[simp]
private theorem rootPath_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (p : Place) :
    rootPath (ctx.withLoop b c) p = rootPath ctx p := by
  cases p <;> (simp [rootPath, rootPath_inLoop]; try rfl)

/-- `placeLevels` does not read the flag. -/
@[simp]
private theorem placeLevels_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (p : Place) :
    placeLevels (ctx.withLoop b c) p = placeLevels ctx p := by
  cases p <;> simp [placeLevels, placeLevels_inLoop] <;> rfl

mutual
/-- `usedLevels` does not read the flag. -/
@[simp]
private theorem usedLevels_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (e : Exp) :
    usedLevels (ctx.withLoop b c) e = usedLevels ctx e := by
  cases e <;> simp [usedLevels, usedLevels_inLoop, usedArms_inLoop, usedCases_inLoop] <;> rfl
/-- `usedArms` does not read the flag. -/
@[simp]
private theorem usedArms_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (arms : ExpList) :
    usedArms (ctx.withLoop b c) arms = usedArms ctx arms := by
  cases arms <;> simp [usedArms, usedLevels_inLoop, usedArms_inLoop]
/-- `usedCases` does not read the flag. -/
@[simp]
private theorem usedCases_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (arms : ExpList) :
    usedCases (ctx.withLoop b c) arms = usedCases ctx arms := by
  cases arms <;> simp [usedCases, usedLevels_inLoop, usedCases_inLoop]
end

mutual
/-- `exclusiveRoots` does not read the flag. -/
@[simp]
private theorem exclusiveRoots_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig))
    (loans : List Loan) (e : Exp) :
    exclusiveRoots (ctx.withLoop b c) loans e = exclusiveRoots ctx loans e := by
  cases e <;>
    simp [exclusiveRoots, borrowTargets, exclusiveRoots_inLoop, exclusiveRootsArms_inLoop,
      exclusiveRootsCases_inLoop]
/-- `exclusiveRootsArms` does not read the flag. -/
@[simp]
private theorem exclusiveRootsArms_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig))
    (loans : List Loan) (arms : ExpList) :
    exclusiveRootsArms (ctx.withLoop b c) loans arms = exclusiveRootsArms ctx loans arms := by
  cases arms <;> simp [exclusiveRootsArms, exclusiveRoots_inLoop, exclusiveRootsArms_inLoop]
/-- `exclusiveRootsCases` does not read the flag. -/
@[simp]
private theorem exclusiveRootsCases_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig))
    (loans : List Loan) (arms : ExpList) :
    exclusiveRootsCases (ctx.withLoop b c) loans arms = exclusiveRootsCases ctx loans arms := by
  cases arms <;> simp [exclusiveRootsCases, exclusiveRoots_inLoop, exclusiveRootsCases_inLoop]
end

/-- `indexKept` does not read the flag. -/
@[simp]
private theorem indexKept_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (loans : List Loan)
    (p : Place) (rhs : Exp) :
    indexKept (ctx.withLoop b c) loans p rhs = indexKept ctx loans p rhs := by
  simp only [indexKept, exclusiveRoots_inLoop, usedLevels_inLoop, withLoop_vars]; rfl

section

variable {ctx : Check.Ctx} {b : Bool} {c : List (String × Sig)} {loans : List Loan}
  {live : List Nat}

@[simp]
private theorem accessAtom_inLoop (a : Atom) :
    accessAtom (ctx.withLoop b c) loans live a = accessAtom ctx loans live a := by
  cases a <;> simp [accessAtom, access, rootPath_inLoop]

@[simp]
private theorem accessArg_inLoop (ty : Ty) (a : Atom) :
    accessArg (ctx.withLoop b c) loans live ty a = accessArg ctx loans live ty a := by
  cases a <;> simp [accessArg, access, rootPath_inLoop]

@[simp]
private theorem accessPlace_inLoop (w : Bool) (p : Place) :
    accessPlace (ctx.withLoop b c) loans live w p = accessPlace ctx loans live w p := by
  simp [accessPlace, access, rootPath_inLoop]

@[simp]
private theorem readChecked_inLoop (p : Place) :
    readChecked (ctx.withLoop b c) loans live p = readChecked ctx loans live p := by
  simp [readChecked, readTargets, rootPath_inLoop]

end

mutual
/-- The borrow checker gives the same answer whether or not a term is inside a loop. -/
public theorem borrowExp_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (loans : List Loan)
    (live : List Nat) (e : Exp) :
    borrowExp (ctx.withLoop b c) loans live e = borrowExp ctx loans live e := by
  cases e <;>
    simp only [borrowExp, borrowExp_inLoop, borrowArms_inLoop, borrowCases_inLoop,
      accessAtom_inLoop, accessArg_inLoop, accessPlace_inLoop, readChecked_inLoop, borrowTargets,
      atomLevels, distinctExclusive, varTy, level, rootPath_inLoop, withLoop_vars, withLoop_push,
      indexKept_inLoop, usedLevels_inLoop, usedArms_inLoop, usedCases_inLoop, placeLevels_inLoop,
      placeTy_inLoop];
  try rfl
/-- `borrowArms` does not read the flag. -/
private theorem borrowArms_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig)) (loans : List Loan)
    (live : List Nat) (tys : TyList) (arms : ExpList) :
    borrowArms (ctx.withLoop b c) loans live tys arms = borrowArms ctx loans live tys arms := by
  cases tys <;> cases arms <;> simp [borrowArms, borrowExp_inLoop, borrowArms_inLoop]
/-- `borrowCases` does not read the flag. -/
private theorem borrowCases_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig))
    (loans : List Loan) (live : List Nat) (arms : ExpList) :
    borrowCases (ctx.withLoop b c) loans live arms = borrowCases ctx loans live arms := by
  cases arms <;> simp [borrowCases, borrowExp_inLoop, borrowCases_inLoop]
end

end Millipede.Borrow
