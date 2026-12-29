module

public import Millipede.Core.Generic
public import Millipede.Core.Contract
public import Millipede.Core.Cost
import Millipede.Core.SemProofs

/-!
# Renaming the calls of a function keeps its meaning

An instance of a generic function is compiled from the generic body with each call of an instance
renamed to the instance at the instance's own arguments, by `Fn.renameCalls`, while the Core
statements a caller cites are about the body before the renaming. `Fn.meaning_renameCalls` relates
the two: the renamed function means in an environment what the function itself means in the
environment that gives each symbol the meaning of its new name.
-/

namespace Millipede.Core

/-- An environment read through a renaming: each symbol means what its new name means. -/
@[expose]
public def Env.renamed (rename : String → String) (env : Env) : Env := fun sym => env (rename sym)

mutual
/-- **Renaming the calls of a term keeps its evaluation**, in the environment read through the
renaming. The proof follows the term: a call of a function reads its new name's meaning, which the
renamed environment gives the old name, and every other node reads only the width and the
oracle. -/
private theorem Exp.eval_renameCalls (rename : String → String) (ctx : Ctx) :
    ∀ (e : Exp) (st : State),
      (e.renameCalls rename).eval ctx st = e.eval { ctx with env := ctx.env.renamed rename } st
  | .atom _, _ | .bin .., _ | .checked .., _ | .un .., _ | .read _, _ | .borrow .., _ | .borrow2 ..,
    _ | .slice .., _ | .len _, _ | .mk .., _ | .ctor .., _ | .brk, _ | .cont, _ | .ret _, _ => rfl
  | .call callee sig args, st => by cases callee <;> rfl
  | .letIn ty bound body, st => by
    simp only [Exp.renameCalls, Exp.eval, Exp.eval_renameCalls rename ctx bound,
      Exp.eval_renameCalls rename ctx body]
  | .assign p rhs, st => by
    simp only [Exp.renameCalls, Exp.eval, Exp.eval_renameCalls rename ctx rhs]
  | .seq first second, st => by
    simp only [Exp.renameCalls, Exp.eval, Exp.eval_renameCalls rename ctx first,
      Exp.eval_renameCalls rename ctx second]
  | .ite cond thenBranch elseBranch, st => by
    simp only [Exp.renameCalls, Exp.eval, Exp.eval_renameCalls rename ctx thenBranch,
      Exp.eval_renameCalls rename ctx elseBranch]
  | .matchEnum scrut arms, st => by
    simp only [Exp.renameCalls, Exp.eval, ExpList.evalArm_renameCalls rename ctx arms]
  | .switch scrut cases arms dflt, st => by
    simp only [Exp.renameCalls, Exp.eval, ExpList.evalArm_renameCalls rename ctx arms,
      Exp.eval_renameCalls rename ctx dflt]
  | .loop ty lo hi limit body, st => by
    simp only [Exp.renameCalls, Exp.eval, Exp.eval_renameCalls rename ctx body]
/-- Renaming the calls of a list of arms keeps the evaluation of each arm, as
`Exp.eval_renameCalls` says of a term. -/
private theorem ExpList.evalArm_renameCalls (rename : String → String) (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      (arms.renameCalls rename).evalArm ctx k st =
        arms.evalArm { ctx with env := ctx.env.renamed rename } k st
  | .nil, _, _ => rfl
  | .cons arm _, 0, st => Exp.eval_renameCalls rename ctx arm st
  | .cons _ rest, k + 1, st => ExpList.evalArm_renameCalls rename ctx rest k st
end

/-- **Renaming the calls of a function keeps its meaning**: the renamed function means in an
environment what the function means in the environment that gives each symbol the meaning of its
new name. -/
public theorem Fn.meaning_renameCalls (rename : String → String) (ctx : Ctx) (f : Fn) :
    (f.renameCalls rename).meaning ctx = f.meaning { ctx with env := ctx.env.renamed rename } := by
  funext args world
  simp only [Fn.meaning, Fn.renameCalls, Exp.eval_renameCalls]

end Millipede.Core
