module

public import Millipede.Target.X64.SelOk
public import Millipede.Backend.SelCompose

/-!
# x86-64 selection is correct

`select_correct` proves `target.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed in executable memory, realise its Lin meaning on the x86-64 model, within the
stack `target.stackNeed` gives, provided the symbols its calls name realise theirs. It is
`Backend.select_correct` for `target`, from `Sel.laws` and `Sel.patterns`.
-/

@[expose] public section

namespace Millipede.X64

/-- **x86-64 selection is correct**: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
theorem select_correct : target.SelectCorrect :=
  Backend.select_correct target Sel.laws Sel.patterns

end Millipede.X64
