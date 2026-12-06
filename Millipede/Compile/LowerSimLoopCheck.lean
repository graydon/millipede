module

public import Millipede.Compile.Borrow

/-!
# The borrow checker does not read whether a term is inside a loop

The type checker checks a loop's body with `inLoop` set, while the borrow checker checks it in the
context without that flag. `borrowExp_inLoop` says that the borrow checker gives the same answer
whatever the flag is, so the simulation of a loop can use one context for both. Each lemma says
the same of one function the checker calls, by unfolding along that function's recursion.
-/

@[expose] public section

namespace Millipede.Borrow

open Millipede.Core

/-- The checker's context with `inLoop` set to `b`. -/
def _root_.Millipede.Check.Ctx.withLoop (ctx : Check.Ctx) (b : Bool) : Check.Ctx :=
  { ctx with inLoop := b }

@[simp] theorem withLoop_vars (ctx : Check.Ctx) (b : Bool) : (ctx.withLoop b).vars = ctx.vars :=
  rfl

@[simp] theorem withLoop_push (ctx : Check.Ctx) (b : Bool) (ty : Ty) (binder : Check.Binder) :
    (ctx.withLoop b).push ty binder = (ctx.push ty binder).withLoop b := rfl

/-- `placeTy` does not read the flag. -/
@[simp] theorem placeTy_inLoop (ctx : Check.Ctx) (b : Bool) (p : Place) :
    Check.placeWritable.placeTy (ctx.withLoop b) p = Check.placeWritable.placeTy ctx p := by
  cases p <;> simp [Check.placeWritable.placeTy, placeTy_inLoop] <;> rfl

/-- `rootPath` does not read the flag. -/
@[simp] theorem rootPath_inLoop (ctx : Check.Ctx) (b : Bool) (p : Place) :
    rootPath (ctx.withLoop b) p = rootPath ctx p := by
  cases p <;> simp [rootPath, rootPath_inLoop] <;> rfl

/-- `placeLevels` does not read the flag. -/
@[simp] theorem placeLevels_inLoop (ctx : Check.Ctx) (b : Bool) (p : Place) :
    placeLevels (ctx.withLoop b) p = placeLevels ctx p := by
  cases p <;> simp [placeLevels, placeLevels_inLoop] <;> rfl

mutual
/-- `usedLevels` does not read the flag. -/
@[simp] theorem usedLevels_inLoop (ctx : Check.Ctx) (b : Bool) (e : Exp) :
    usedLevels (ctx.withLoop b) e = usedLevels ctx e := by
  cases e <;> simp [usedLevels, usedLevels_inLoop, usedArms_inLoop, usedCases_inLoop] <;> rfl
/-- `usedArms` does not read the flag. -/
@[simp] theorem usedArms_inLoop (ctx : Check.Ctx) (b : Bool) (arms : ExpList) :
    usedArms (ctx.withLoop b) arms = usedArms ctx arms := by
  cases arms <;> simp [usedArms, usedLevels_inLoop, usedArms_inLoop]
/-- `usedCases` does not read the flag. -/
@[simp] theorem usedCases_inLoop (ctx : Check.Ctx) (b : Bool) (arms : ExpList) :
    usedCases (ctx.withLoop b) arms = usedCases ctx arms := by
  cases arms <;> simp [usedCases, usedLevels_inLoop, usedCases_inLoop]
end

mutual
/-- `exclusiveRoots` does not read the flag. -/
@[simp] theorem exclusiveRoots_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (e : Exp) :
    exclusiveRoots (ctx.withLoop b) loans e = exclusiveRoots ctx loans e := by
  cases e <;> simp [exclusiveRoots, borrowTargets, exclusiveRoots_inLoop,
    exclusiveRootsArms_inLoop, exclusiveRootsCases_inLoop]
/-- `exclusiveRootsArms` does not read the flag. -/
@[simp] theorem exclusiveRootsArms_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan)
    (arms : ExpList) : exclusiveRootsArms (ctx.withLoop b) loans arms =
      exclusiveRootsArms ctx loans arms := by
  cases arms <;> simp [exclusiveRootsArms, exclusiveRoots_inLoop, exclusiveRootsArms_inLoop]
/-- `exclusiveRootsCases` does not read the flag. -/
@[simp] theorem exclusiveRootsCases_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan)
    (arms : ExpList) : exclusiveRootsCases (ctx.withLoop b) loans arms =
      exclusiveRootsCases ctx loans arms := by
  cases arms <;> simp [exclusiveRootsCases, exclusiveRoots_inLoop, exclusiveRootsCases_inLoop]
end

/-- `indexKept` does not read the flag. -/
@[simp] theorem indexKept_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (p : Place)
    (rhs : Exp) : indexKept (ctx.withLoop b) loans p rhs = indexKept ctx loans p rhs := by
  simp only [indexKept, exclusiveRoots_inLoop, usedLevels_inLoop, withLoop_vars]; rfl

mutual
/-- The borrow checker gives the same answer whether or not a term is inside a loop. -/
theorem borrowExp_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (e : Exp) : borrowExp (ctx.withLoop b) loans live e = borrowExp ctx loans live e := by
  cases e <;> simp only [borrowExp, borrowExp_inLoop, borrowArms_inLoop, borrowCases_inLoop,
    access, accessAtom, accessArg, accessPlace, readChecked, readTargets, borrowTargets, atomLevels,
    distinctExclusive, varTy, level, withLoop_vars, withLoop_push, indexKept_inLoop,
    usedLevels_inLoop, usedArms_inLoop, usedCases_inLoop, placeLevels_inLoop, rootPath_inLoop,
    placeTy_inLoop] <;> rfl
/-- `borrowArms` does not read the flag. -/
theorem borrowArms_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (tys : TyList) (arms : ExpList) :
    borrowArms (ctx.withLoop b) loans live tys arms = borrowArms ctx loans live tys arms := by
  cases tys <;> cases arms <;> simp [borrowArms, borrowExp_inLoop, borrowArms_inLoop]
/-- `borrowCases` does not read the flag. -/
theorem borrowCases_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (arms : ExpList) : borrowCases (ctx.withLoop b) loans live arms =
      borrowCases ctx loans live arms := by
  cases arms <;> simp [borrowCases, borrowExp_inLoop, borrowCases_inLoop]
end

end Millipede.Borrow
