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
@[expose]
public def _root_.Millipede.Check.Ctx.withLoop (ctx : Check.Ctx) (b : Bool)
    (callable : List (String × Sig) := ctx.callable) : Check.Ctx :=
  { ctx with
    inLoop := b, callable }

/-- Context overrides ignored by the borrow checker: the loop flag and the list of callable
signatures. This is data. -/
private structure LoopOverride where
  /-- whether the type checker treats the term as inside a loop -/
  inLoop : Bool
  /-- the function signatures visible to the type checker -/
  callable : List (String × Sig)

/-- Updating `inLoop` and `callable` leaves the variable bindings unchanged. -/
@[simp]
private theorem withLoop_vars {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)} :
    (ctx.withLoop inLoop callable).vars = ctx.vars :=
  rfl

/-- Pushing a variable commutes with updating `inLoop` and `callable`. -/
@[simp]
private theorem withLoop_push {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)}
    (ty : Ty) (binder : Check.Binder) :
    (ctx.withLoop inLoop callable).push ty binder = (ctx.push ty binder).withLoop inLoop callable :=
  rfl

/-- `placeTy` does not read the flag. -/
@[simp]
private theorem placeTy_inLoop {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)}
    (place : Place) :
    Check.placeWritable.placeTy (ctx.withLoop inLoop callable) place =
      Check.placeWritable.placeTy ctx place := by
  cases place <;> simp [Check.placeWritable.placeTy, placeTy_inLoop] <;> rfl

/-- `rootPath` does not read the flag. -/
@[simp]
private theorem rootPath_inLoop {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)}
    (place : Place) : rootPath (ctx.withLoop inLoop callable) place = rootPath ctx place := by
  cases place
  all_goals
    simp [rootPath, rootPath_inLoop]
    try rfl

/-- `placeLevels` does not read the flag. -/
@[simp]
private theorem placeLevels_inLoop {ctx : Check.Ctx} {inLoop : Bool}
    {callable : List (String × Sig)} (place : Place) :
    placeLevels (ctx.withLoop inLoop callable) place = placeLevels ctx place := by
  cases place <;> simp [placeLevels, placeLevels_inLoop] <;> rfl

mutual
/-- `usedLevels` does not read the flag. -/
@[simp]
private theorem usedLevels_inLoop {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)}
    (exp : Exp) : usedLevels (ctx.withLoop inLoop callable) exp = usedLevels ctx exp := by
  cases exp <;> simp [usedLevels, usedLevels_inLoop, usedArms_inLoop, usedCases_inLoop] <;> rfl
/-- `usedArms` does not read the flag. -/
@[simp]
private theorem usedArms_inLoop {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)}
    (arms : ExpList) : usedArms (ctx.withLoop inLoop callable) arms = usedArms ctx arms := by
  cases arms <;> simp [usedArms, usedLevels_inLoop, usedArms_inLoop]
/-- `usedCases` does not read the flag. -/
@[simp]
private theorem usedCases_inLoop {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)}
    (arms : ExpList) : usedCases (ctx.withLoop inLoop callable) arms = usedCases ctx arms := by
  cases arms <;> simp [usedCases, usedLevels_inLoop, usedCases_inLoop]
end

mutual
/-- `exclusiveRoots` does not read the flag. -/
@[simp]
private theorem exclusiveRoots_inLoop {ctx : Check.Ctx} {inLoop : Bool}
    {callable : List (String × Sig)} (loans : List Loan) (exp : Exp) :
    exclusiveRoots (ctx.withLoop inLoop callable) loans exp = exclusiveRoots ctx loans exp := by
  cases exp <;>
    simp [exclusiveRoots, borrowTargets, exclusiveRoots_inLoop, exclusiveRootsArms_inLoop,
      exclusiveRootsCases_inLoop]
/-- `exclusiveRootsArms` does not read the flag. -/
@[simp]
private theorem exclusiveRootsArms_inLoop {ctx : Check.Ctx} {inLoop : Bool}
    {callable : List (String × Sig)} (loans : List Loan) (arms : ExpList) :
    exclusiveRootsArms (ctx.withLoop inLoop callable) loans arms =
      exclusiveRootsArms ctx loans arms := by
  cases arms <;> simp [exclusiveRootsArms, exclusiveRoots_inLoop, exclusiveRootsArms_inLoop]
/-- `exclusiveRootsCases` does not read the flag. -/
@[simp]
private theorem exclusiveRootsCases_inLoop {ctx : Check.Ctx} {inLoop : Bool}
    {callable : List (String × Sig)} (loans : List Loan) (arms : ExpList) :
    exclusiveRootsCases (ctx.withLoop inLoop callable) loans arms =
      exclusiveRootsCases ctx loans arms := by
  cases arms <;> simp [exclusiveRootsCases, exclusiveRoots_inLoop, exclusiveRootsCases_inLoop]
end

/-- `indexKept` does not read the flag. -/
@[simp]
private theorem indexKept_inLoop {ctx : Check.Ctx} {inLoop : Bool} {callable : List (String × Sig)}
    (loans : List Loan) (place : Place) (rhs : Exp) :
    indexKept (ctx.withLoop inLoop callable) loans place rhs = indexKept ctx loans place rhs := by
  simp only [indexKept, exclusiveRoots_inLoop, usedLevels_inLoop, withLoop_vars]
  rfl

/-- `accessAtom` does not read the loop flag or callable signatures. -/
@[simp]
private theorem accessAtom_inLoop {ctx : Check.Ctx} {over : LoopOverride} {loans : List Loan}
    {live : List Nat} (atom : Atom) :
    accessAtom (ctx.withLoop over.inLoop over.callable) loans live atom =
      accessAtom ctx loans live atom := by
  cases atom <;> simp [accessAtom, access, rootPath_inLoop]

/-- `accessArg` does not read the loop flag or callable signatures. -/
@[simp]
private theorem accessArg_inLoop {ctx : Check.Ctx} {over : LoopOverride} {loans : List Loan}
    {live : List Nat} (ty : Ty) (atom : Atom) :
    accessArg (ctx.withLoop over.inLoop over.callable) loans live ty atom =
      accessArg ctx loans live ty atom := by
  cases atom <;> simp [accessArg, access, rootPath_inLoop]

/-- `accessPlace` does not read the loop flag or callable signatures. -/
@[simp]
private theorem accessPlace_inLoop {ctx : Check.Ctx} {over : LoopOverride} {loans : List Loan}
    {live : List Nat} (writable : Bool) (place : Place) :
    accessPlace (ctx.withLoop over.inLoop over.callable) loans live writable place =
      accessPlace ctx loans live writable place := by
  simp [accessPlace, access, rootPath_inLoop]

/-- `readChecked` does not read the loop flag or callable signatures. -/
@[simp]
private theorem readChecked_inLoop {ctx : Check.Ctx} {over : LoopOverride} {loans : List Loan}
    {live : List Nat} (place : Place) :
    readChecked (ctx.withLoop over.inLoop over.callable) loans live place =
      readChecked ctx loans live place := by
  simp [readChecked, readTargets, rootPath_inLoop]

mutual
/-- `borrowExp` does not read the loop flag or callable signatures in `over`. -/
private theorem borrowExp_override {ctx : Check.Ctx} {over : LoopOverride} {loans : List Loan}
    {live : List Nat} (exp : Exp) :
    borrowExp (ctx.withLoop over.inLoop over.callable) loans live exp =
      borrowExp ctx loans live exp := by
  cases exp
  all_goals
    simp only [borrowExp, borrowExp_override, borrowArms_override, borrowCases_override,
      accessAtom_inLoop, accessArg_inLoop, accessPlace_inLoop, readChecked_inLoop, borrowTargets,
      atomLevels, distinctExclusive, varTy, level, rootPath_inLoop, withLoop_vars, withLoop_push,
      indexKept_inLoop, usedLevels_inLoop, usedArms_inLoop, usedCases_inLoop, placeLevels_inLoop,
      placeTy_inLoop]
    try rfl
/-- `borrowArms` does not read the loop flag or callable signatures in `over`. -/
private theorem borrowArms_override {ctx : Check.Ctx} {over : LoopOverride} {loans : List Loan}
    {live : List Nat} (tys : TyList) (arms : ExpList) :
    borrowArms (ctx.withLoop over.inLoop over.callable) loans live tys arms =
      borrowArms ctx loans live tys arms := by
  cases tys <;> cases arms <;> simp [borrowArms, borrowExp_override, borrowArms_override]
/-- `borrowCases` does not read the loop flag or callable signatures in `over`. -/
private theorem borrowCases_override {ctx : Check.Ctx} {over : LoopOverride} {loans : List Loan}
    {live : List Nat} (arms : ExpList) :
    borrowCases (ctx.withLoop over.inLoop over.callable) loans live arms =
      borrowCases ctx loans live arms := by
  cases arms <;> simp [borrowCases, borrowExp_override, borrowCases_override]
end

/-- The borrow checker gives the same answer whether or not a term is inside a loop or which
callable signatures are in scope. -/
-- readability-allow: binders (public LowerSimLoopCheck API called by LowerCt, LowerCtExpr)
public theorem borrowExp_inLoop (ctx : Check.Ctx) (b : Bool) (c : List (String × Sig))
    (loans : List Loan) (live : List Nat) (e : Exp) :
    borrowExp (ctx.withLoop b c) loans live e = borrowExp ctx loans live e :=
  borrowExp_override (over := ⟨b, c⟩) e

end Millipede.Borrow
