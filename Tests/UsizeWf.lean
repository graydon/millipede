module

public import Millipede.Core.DenoteWf
meta import Millipede.Core.DenoteWf

@[expose] public section

/-!
# Well-formed roots

A reactor whose root is a size and whose step adds `0` to it with the checked `+` has the
obligation that the root is at most `Word.max`. That obligation holds only because every root is
well formed, so the program is `Safe` by `Program.safe_of_wf`. The same step with the wrapping
`+%` does not satisfy `Exp.WfOk`, since its result may exceed `Word.max`.
-/

namespace Millipede.Tests.UsizeWf

/-- The root is a size, `init` is `5`, and each step replaces the root `s` by `s + 0`. -/
def keep : Program where
  State := .usize
  init := .atom (.lit 5)
  step := .prim .addW (.cons (.var .here) (.cons (.lit 0) .nil))

theorem keep_init_ok : keep.init.WfOk := by
  show (5 : Word).toNat ≤ Word.max
  have := Word.le_max; simp; omega

theorem keep_step_ok : keep.step.WfOk := by
  refine ⟨rfl, trivial, ?_, trivial⟩
  show (0 : Word).toNat ≤ Word.max
  simp

/-- The step's obligation `s + 0 ≤ Word.max` holds of every well-formed root. -/
theorem keep_safe : keep.Safe :=
  keep.safe_of_wf keep_init_ok keep_step_ok (fun _ => trivial) fun _ s _ hs => by
    simp only [keep, Exp.safe, Prim.ok, Args.denote, Atom.denote]
    exact (Data.word_wf s).1 hs

/-- The seeded bug: the step adds with the wrapping `+%`, which `Exp.WfOk` rejects. -/
def keepWrap : Exp [] [.usize] .usize := .prim .addWrap (.cons (.var .here) (.cons (.lit 0) .nil))

example : ¬ keepWrap.WfOk := by simp [keepWrap, Exp.WfOk, Prim.keepsWf]

end Millipede.Tests.UsizeWf
