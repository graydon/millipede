module

public import Millipede.Object.ModuleLive

@[expose] public section

/-!
# The rows of the budget computation

A module computes the potential of each of its functions by sweeps over the functions.
`sweepFn_rows`, `sweep_rows` and `potIter_rows` say that each sweep keeps one row per function.
-/

namespace Millipede.Mod

open Lin (Instr)

section
variable {ins ins' : Sel.InsCount} {rl rl' : Nat → Nat} {costModel : CostModel} {N N' : Sel.Cert}
  {i i' : Nat} {renumbering : Nat → Nat} {fn : Lin.Fn} {n : String}

end

end Millipede.Mod

namespace Millipede.Mod

/-! ## The rows of a module's potentials -/

section
variable {ins : Sel.InsCount} {rl : Nat → Nat} {costModel : CostModel}

theorem sweepFn_rows (i : Nat) (fn : Lin.Fn) (code : Array Lin.Instr) :
    ∀ (n : Nat) (T : Sel.Table), (Sel.sweepFn ins rl costModel i fn code n T).size = T.size ∧
      ∀ i', i' ≠ i → (Sel.sweepFn ins rl costModel i fn code n T)[i']? = T[i']?
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | n + 1, T => by
    obtain ⟨h1, h2⟩ := sweepFn_rows i fn code n (T.modify i fun r => r.set! n _)
    refine ⟨by simp only [Sel.sweepFn]; rw [h1, Array.size_modify], fun i' hi => ?_⟩
    simp only [Sel.sweepFn]
    rw [h2 i' hi, Array.getElem?_modify]
    simp [Ne.symm hi]

theorem sweep_rows : ∀ (i : Nat) (fs : List Lin.Fn) (T : Sel.Table),
    (Sel.sweep ins rl costModel i fs T).size = T.size ∧
      ∀ i', i' < i → (Sel.sweep ins rl costModel i fs T)[i']? = T[i']?
  | _, [], _ => ⟨rfl, fun _ _ => rfl⟩
  | i, fn :: fs, T => by
    obtain ⟨h1, h2⟩ := sweep_rows (i + 1) fs
      (Sel.sweepFn ins rl costModel i fn fn.code.toArray fn.code.length T)
    obtain ⟨h3, h4⟩ := sweepFn_rows (ins := ins) (rl := rl) (costModel := costModel) i fn fn.code.toArray
      fn.code.length T
    exact ⟨by simp only [Sel.sweep]; rw [h1, h3],
      fun i' hi => by simp only [Sel.sweep]; rw [h2 i' (by omega), h4 i' (by omega)]⟩

theorem potIter_rows (base : Nat) (own : List Lin.Fn) : ∀ (fuel : Nat) (T : Sel.Table),
    (potIter ins rl costModel base own fuel T).size = T.size ∧
      ∀ i', i' < base → (potIter ins rl costModel base own fuel T)[i']? = T[i']?
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | fuel + 1, T => by
    obtain ⟨h1, h2⟩ := sweep_rows (ins := ins) (rl := rl) (costModel := costModel) base own T
    obtain ⟨h3, h4⟩ := potIter_rows base own fuel (Sel.sweep ins rl costModel base own T)
    simp only [potIter]
    split
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact ⟨by rw [h3, h1], fun i' hi => by rw [h4 i' hi, h2 i' hi]⟩

end

end Millipede.Mod

namespace Millipede.Mod

end Millipede.Mod
