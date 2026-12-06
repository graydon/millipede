module

public import Millipede.Compile.Borrow

/-!
# The borrow checker does not read whether a term is inside a loop

The type checker checks a loop's body with `inLoop` set, so that `break` and `continue` are
accepted there, while the borrow checker checks it in the context without that flag. The
simulation of a loop needs one context for both, and `borrowExp_inLoop` says that the borrow
checker gives the same answer whatever the flag is, because none of its functions reads it. Each
lemma below says the same of one of the functions it calls, and they are proved by unfolding
along the function's own recursion.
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

theorem placeTy_inLoop (ctx : Check.Ctx) (b : Bool) :
    (p : Place) → Check.placeTy (ctx.withLoop b) p = Check.placeTy ctx p
  | .var _ => rfl
  | .field base _ => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at *
    rw [show Check.placeWritable.placeTy (ctx.withLoop b) base =
      Check.placeWritable.placeTy ctx base from placeTy_inLoop ctx b base]
  | .index base _ => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at *
    rw [show Check.placeWritable.placeTy (ctx.withLoop b) base =
      Check.placeWritable.placeTy ctx base from placeTy_inLoop ctx b base]
    rfl
  | .deref base => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at *
    rw [show Check.placeWritable.placeTy (ctx.withLoop b) base =
      Check.placeWritable.placeTy ctx base from placeTy_inLoop ctx b base]

theorem rootPath_inLoop (ctx : Check.Ctx) (b : Bool) :
    (p : Place) → rootPath (ctx.withLoop b) p = rootPath ctx p
  | .var _ => rfl
  | .field base _ | .index base _ | .deref base => by
    simp only [rootPath, rootPath_inLoop ctx b base]

theorem placeLevels_inLoop (ctx : Check.Ctx) (b : Bool) :
    (p : Place) → placeLevels (ctx.withLoop b) p = placeLevels ctx p
  | .var _ => rfl
  | .field base _ | .deref base => by simp only [placeLevels, placeLevels_inLoop ctx b base]
  | .index base a => by simp only [placeLevels, placeLevels_inLoop ctx b base]; rfl

mutual
theorem usedLevels_inLoop (ctx : Check.Ctx) (b : Bool) :
    (e : Exp) → usedLevels (ctx.withLoop b) e = usedLevels ctx e
  | .atom _ | .un .. | .ctor .. | .ret _ | .bin .. | .checked .. | .mk .. | .call .. | .brk
  | .cont => rfl
  | .read p | .borrow _ p | .len p => placeLevels_inLoop ctx b p
  | .borrow2 p q => by simp only [usedLevels, placeLevels_inLoop]
  | .slice _ p _ _ => by simp only [usedLevels, placeLevels_inLoop]; rfl
  | .letIn ty bound body => by
    simp only [usedLevels, usedLevels_inLoop ctx b bound]
    exact congrArg _ (usedLevels_inLoop (ctx.push ty .local) b body)
  | .assign p rhs => by simp only [usedLevels, placeLevels_inLoop, usedLevels_inLoop ctx b rhs]
  | .seq x y => by simp only [usedLevels, usedLevels_inLoop ctx b x, usedLevels_inLoop ctx b y]
  | .ite c x y => by
    simp only [usedLevels, usedLevels_inLoop ctx b x, usedLevels_inLoop ctx b y]; rfl
  | .matchEnum p arms => by simp only [usedLevels, placeLevels_inLoop, usedArms_inLoop ctx b arms]
  | .switch a _ arms dflt => by
    simp only [usedLevels, usedCases_inLoop ctx b arms, usedLevels_inLoop ctx b dflt]; rfl
  | .loop ty lo hi _ body => by
    simp only [usedLevels]
    exact congrArg _ (usedLevels_inLoop (ctx.push (.scalar ty) .counter) b body)
theorem usedArms_inLoop (ctx : Check.Ctx) (b : Bool) :
    (arms : ExpList) → usedArms (ctx.withLoop b) arms = usedArms ctx arms
  | .nil => rfl
  | .cons arm rest => by
    simp only [usedArms, usedArms_inLoop ctx b rest]
    exact congrArg (· ++ _) (usedLevels_inLoop (ctx.push .unit .payload) b arm)
theorem usedCases_inLoop (ctx : Check.Ctx) (b : Bool) :
    (arms : ExpList) → usedCases (ctx.withLoop b) arms = usedCases ctx arms
  | .nil => rfl
  | .cons arm rest => by
    simp only [usedCases, usedLevels_inLoop ctx b arm, usedCases_inLoop ctx b rest]
end

mutual
theorem exclusiveRoots_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) :
    (e : Exp) → exclusiveRoots (ctx.withLoop b) loans e = exclusiveRoots ctx loans e
  | .atom _ | .un .. | .ctor .. | .ret _ | .bin .. | .checked .. | .mk .. | .call .. | .brk
  | .cont | .read _ | .len _ => rfl
  | .borrow _ p | .slice _ p _ _ => by simp only [exclusiveRoots, borrowTargets, rootPath_inLoop]
  | .borrow2 p q => by simp only [exclusiveRoots, borrowTargets, rootPath_inLoop]
  | .letIn ty bound body => by
    simp only [exclusiveRoots, exclusiveRoots_inLoop ctx b loans bound]
    exact congrArg _ (exclusiveRoots_inLoop (ctx.push ty .local) b loans body)
  | .assign _ rhs => by simp only [exclusiveRoots, exclusiveRoots_inLoop ctx b loans rhs]
  | .seq x y | .ite _ x y => by
    simp only [exclusiveRoots, exclusiveRoots_inLoop ctx b loans x,
      exclusiveRoots_inLoop ctx b loans y]
  | .matchEnum _ arms => by
    simp only [exclusiveRoots, exclusiveRootsArms_inLoop ctx b loans arms]
  | .switch _ _ arms dflt => by
    simp only [exclusiveRoots, exclusiveRootsCases_inLoop ctx b loans arms,
      exclusiveRoots_inLoop ctx b loans dflt]
  | .loop ty _ _ _ body => by
    simp only [exclusiveRoots]
    exact exclusiveRoots_inLoop (ctx.push (.scalar ty) .counter) b loans body
theorem exclusiveRootsArms_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) :
    (arms : ExpList) → exclusiveRootsArms (ctx.withLoop b) loans arms =
      exclusiveRootsArms ctx loans arms
  | .nil => rfl
  | .cons arm rest => by
    simp only [exclusiveRootsArms, exclusiveRootsArms_inLoop ctx b loans rest]
    exact congrArg (· ++ _) (exclusiveRoots_inLoop (ctx.push .unit .payload) b loans arm)
theorem exclusiveRootsCases_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) :
    (arms : ExpList) → exclusiveRootsCases (ctx.withLoop b) loans arms =
      exclusiveRootsCases ctx loans arms
  | .nil => rfl
  | .cons arm rest => by
    simp only [exclusiveRootsCases, exclusiveRoots_inLoop ctx b loans arm,
      exclusiveRootsCases_inLoop ctx b loans rest]
end

theorem access_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (write : Bool) (p : Place) :
    access (ctx.withLoop b) loans live write p = access ctx loans live write p := by
  simp only [access, rootPath_inLoop, withLoop_vars]

theorem accessAtom_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (a : Atom) : accessAtom (ctx.withLoop b) loans live a = accessAtom ctx loans live a := by
  cases a <;> simp only [accessAtom, access_inLoop]

theorem accessArg_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (ty : Ty) (a : Atom) :
    accessArg (ctx.withLoop b) loans live ty a = accessArg ctx loans live ty a := by
  cases a <;> simp only [accessArg, access_inLoop]

theorem accessPlace_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (write : Bool) (p : Place) :
    accessPlace (ctx.withLoop b) loans live write p = accessPlace ctx loans live write p := by
  simp only [accessPlace, access_inLoop, accessAtom_inLoop]

theorem readChecked_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat)
    (p : Place) : readChecked (ctx.withLoop b) loans live p = readChecked ctx loans live p := by
  simp only [readChecked, readTargets, placeTy_inLoop, accessPlace_inLoop, rootPath_inLoop]

theorem borrowTargets_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (exclusive : Bool)
    (p : Place) : borrowTargets (ctx.withLoop b) loans exclusive p =
      borrowTargets ctx loans exclusive p := by
  simp only [borrowTargets, rootPath_inLoop]

theorem atomLevels_inLoop (ctx : Check.Ctx) (b : Bool) (atoms : List Atom) :
    atomLevels (ctx.withLoop b) atoms = atomLevels ctx atoms := rfl

theorem distinctExclusive_inLoop (ctx : Check.Ctx) (b : Bool) (args : List Atom) :
    distinctExclusive (ctx.withLoop b) args = distinctExclusive ctx args := rfl

theorem indexKept_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (p : Place) (rhs : Exp) :
    indexKept (ctx.withLoop b) loans p rhs = indexKept ctx loans p rhs := by
  simp only [indexKept, exclusiveRoots_inLoop, usedLevels_inLoop, atomLevels_inLoop,
    withLoop_vars]

mutual
/-- The borrow checker gives the same answer whether or not a term is inside a loop. -/
theorem borrowExp_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat) :
    (e : Exp) → borrowExp (ctx.withLoop b) loans live e = borrowExp ctx loans live e
  | .atom a => by cases a <;> simp only [borrowExp, readChecked_inLoop, atomLevels_inLoop]
  | .un .. | .ctor .. | .ret _ | .bin .. | .checked .. | .mk .. => by
    simp only [borrowExp, accessAtom_inLoop, atomLevels_inLoop]
  | .call .. => by
    simp only [borrowExp, accessArg_inLoop, atomLevels_inLoop, distinctExclusive_inLoop]
  | .brk | .cont => rfl
  | .read _ | .len _ | .borrow .. | .slice .. | .borrow2 .. => by
    simp only [borrowExp, readChecked_inLoop, usedLevels_inLoop, accessPlace_inLoop,
      accessAtom_inLoop, borrowTargets_inLoop, placeTy_inLoop]
  | .letIn ty bound body => by
    have := fun loans' => borrowExp_inLoop (ctx.push ty .local) b loans' live body
    simp only [borrowExp, borrowExp_inLoop ctx b loans _ bound, withLoop_push, withLoop_vars,
      usedLevels_inLoop, this]
  | .assign p rhs => by
    simp only [borrowExp, borrowExp_inLoop ctx b loans _ rhs, accessPlace_inLoop,
      placeLevels_inLoop, indexKept_inLoop]
  | .seq x y => by
    simp only [borrowExp, borrowExp_inLoop ctx b loans _ x, borrowExp_inLoop ctx b loans _ y,
      usedLevels_inLoop]
  | .ite c x y => by
    simp only [borrowExp, borrowExp_inLoop ctx b loans _ x, borrowExp_inLoop ctx b loans _ y,
      usedLevels_inLoop, accessAtom_inLoop]
  | .matchEnum p arms => by
    have := fun tys => borrowArms_inLoop ctx b loans live tys arms
    simp only [borrowExp, accessPlace_inLoop, usedArms_inLoop, placeTy_inLoop, this]
  | .switch a _ arms dflt => by
    simp only [borrowExp, accessAtom_inLoop, usedCases_inLoop, usedLevels_inLoop,
      borrowCases_inLoop ctx b loans live arms,
      borrowExp_inLoop ctx b loans live dflt]
  | .loop ty lo hi _ body => by
    have := fun live' => borrowExp_inLoop (ctx.push (.scalar ty) .counter) b loans live' body
    simp only [borrowExp, accessAtom_inLoop, usedLevels_inLoop, withLoop_push, this]
theorem borrowArms_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat) :
    (tys : TyList) → (arms : ExpList) →
    borrowArms (ctx.withLoop b) loans live tys arms = borrowArms ctx loans live tys arms
  | .nil, .nil | .cons _ _, .nil | .nil, .cons .. => rfl
  | .cons ty tys, .cons arm rest => by
    have := borrowExp_inLoop (ctx.push ty .payload) b loans live arm
    simp only [borrowArms, borrowArms_inLoop ctx b loans live tys rest, withLoop_push,
      withLoop_vars, this]
theorem borrowCases_inLoop (ctx : Check.Ctx) (b : Bool) (loans : List Loan) (live : List Nat) :
    (arms : ExpList) → borrowCases (ctx.withLoop b) loans live arms = borrowCases ctx loans live arms
  | .nil => rfl
  | .cons arm rest => by
    simp only [borrowCases, borrowExp_inLoop ctx b loans live arm,
      borrowCases_inLoop ctx b loans live rest]
end

end Millipede.Borrow
