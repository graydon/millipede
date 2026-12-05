module

public import Millipede.Link.BuildISim.MemberRun

@[expose] public section

/-!
# The optimised body of a member

The front compiles each member from the optimised module or from the source module. Either body
has the source member's meaning and runs within the source body's steps, when the imports' inline
bodies agree with the imports' meaning and declared charges.

## Theorem map

- `FLib.body_get`: a library's meaning of a member with a body is the body's meaning.
- `memberOpt_holds`: `MemberOpt.Statement`, from `FLib.body_get`, `ModSrcI.optimize_sem` and
  `FLib.optimize_body_steps` with the passes' laws `Config.passesAt_stepsOk` and
  `Config.passesAt_costOk`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- A library's meaning of a member with body `B` is `B`'s meaning under the library's meaning. -/
theorem FLib.body_get (oracle : Oracle) {importSigs : List FSig} (calleeSems : FEnv importSigs) :
    ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs) {s : FSig} (mem : FMem s fnSigs) (B : BodyAt fnSigs s),
      L.body mem = some B → (L.sem oracle calleeSems).get mem = B.sem oracle (L.sem oracle calleeSems) := by
  intro fnSigs L
  induction L with
  | nil => intro s mem B h; cases h
  | cons L n s' fnRen b ih =>
    intro s mem B h
    cases mem with
    | here =>
      simp only [FLib.body, Option.some.injEq] at h; subst h
      funext env w; simp only [FLib.sem, FEnv.get, BodyAt.sem, FEnv.pull_weaken]
    | there mem =>
      simp only [FLib.body, Option.map_eq_some_iff] at h
      obtain ⟨B', h1, rfl⟩ := h
      simp only [FLib.sem, FEnv.get]
      rw [ih mem B' h1]
      funext env w
      simp only [BodyAt.sem, BodyAt.weaken, FEnv.pull_weaken]

variable {o : Compile.Options} in
/-- `MemberOpt.Statement` holds. The compiled body's result is its meaning (`Exp.exec_val`,
`Exp.exec_world`), which is the member's meaning in the compiled library (`FLib.body_get`), and
the optimised library has the source's meaning (`ModSrcI.optimize_sem`). Its steps are the source
body's when the front did not optimise, and at most them otherwise (`FLib.optimize_body_steps`). -/
theorem memberOpt_holds : MemberOpt.Statement o := by
  intro m out P calleeSems imps _ _ _ _ _ hinl e _ B hB own' hown B' hB' oracle env w
  have hdiv : Millipede.X64.costModel.prim ≤ Millipede.X64.costModel.div := by decide
  -- the compiled library has the source's meaning
  have hsem : own'.sem oracle (calleeSems oracle) = m.own.sem oracle (calleeSems oracle) := by
    rcases hown with rfl | rfl
    · exact ModSrcI.optimize_sem _ m oracle _ (hinl.means oracle)
    · rfl
  refine ⟨?_, ?_⟩
  · have hg := congrFun (congrFun (FLib.body_get oracle (calleeSems oracle) own' e.mem B' hB') env) w
    rw [← hsem, Exp.exec_val, Exp.exec_world]
    exact hg.symm
  · rcases hown with rfl | rfl
    · obtain ⟨B'', hB'', hle⟩ := FLib.optimize_body_steps (Mod.libOpt o) Millipede.X64.costModel
        (Opt.Config.passesAt_stepsOk _ _ hdiv []) (Opt.Config.passesAt_costOk _ _ hdiv [])
        m.importTable m.own e.mem B hB
      have : B'' = B' := Option.some.inj (hB''.symm.trans hB')
      subst this
      exact hle oracle (calleeSems oracle) (IfaceConv.costs m.imports) (hinl.means oracle) hinl.charged _ env w
    · have : B = B' := Option.some.inj (hB.symm.trans hB')
      subst this; exact Nat.le_refl _

end Millipede.Comp.X64
