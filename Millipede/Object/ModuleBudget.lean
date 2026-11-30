module

public import Millipede.Object.ModuleLive

@[expose] public section

/-!
# The budget of the program the modules make together

A module checks the budget of each of its functions in its view, reading at a call into another
module the bound that the callee's signature records, which is at least the callee's potential.
`codeOk_ren` carries the check of one function to its renamed copy in the program the modules make
together, checked with the modules' potentials, when the instruction counts agree and each callee's
potential there is at most the bound the module read.
-/

namespace Millipede.Mod

open Lin (Instr)

/-- What the budget check of a function `fn` at number `i` needs of the check of its copy renamed by
`renumbering` at number `i'`: the same counts, the same potentials at its positions, and at each
callee the same number of returned words and a potential at most the one read at `i`. -/
structure RenBudget (ins ins' : Sel.InsCount) (rl rl' : Nat → Nat) (N N' : Sel.Cert) (i i' : Nat)
    (renumbering : Nat → Nat) (fn : Lin.Fn) (n : String) : Prop where
  ins : ∀ pc x, x ∈ fn.code → ins' i' pc (fn.renN renumbering n) (x.ren renumbering) = ins i pc fn x
  own : ∀ pc, N' i' pc = N i pc
  call : ∀ g a d, Instr.call g a d ∈ fn.code → rl' (renumbering g) = rl g ∧
    ∀ e, N g 0 = some e → ∃ e', N' (renumbering g) 0 = some e' ∧ e' ≤ e

section
variable {ins ins' : Sel.InsCount} {rl rl' : Nat → Nat} {costModel : CostModel} {N N' : Sel.Cert}
  {i i' : Nat} {renumbering : Nat → Nat} {fn : Lin.Fn} {n : String}

theorem instrOk_ren (H : RenBudget ins ins' rl rl' N N' i i' renumbering fn n) {pc : Nat} {v : Int}
    {x : Instr} (hx : x ∈ fn.code) (h : Sel.instrOk ins rl costModel N i pc fn v x = true) :
    Sel.instrOk ins' rl' costModel N' i' pc (fn.renN renumbering n) v (x.ren renumbering) = true := by
  have hI := H.ins pc x hx
  cases x with
  | call g a d =>
    obtain ⟨hr, he⟩ := H.call g a d hx
    simp only [Lin.Instr.ren] at hI ⊢
    simp only [Sel.instrOk, hI, H.own, hr] at h ⊢
    cases hN : N g 0 with
    | none => rw [hN] at h; cases h
    | some e =>
      obtain ⟨e', h1, h2⟩ := he e hN
      rw [hN] at h; rw [h1]
      cases hw : N i (pc + 1) with
      | none => rw [hw] at h; cases h
      | some w =>
        rw [hw] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨by omega, h.2⟩
  | jz c l =>
    cases c <;> simp only [Lin.Instr.ren] at hI ⊢ <;>
      simp only [Sel.instrOk, Sel.succOk, hI, H.own] at h ⊢ <;> exact h
  | ret =>
    simp only [Lin.Instr.ren] at hI ⊢
    simp only [Sel.instrOk, hI]
    exact h
  | _ =>
    simp only [Lin.Instr.ren] at hI ⊢
    simp only [Sel.instrOk, Sel.succOk, hI, H.own] at h ⊢
    simpa only [Lin.Fn.renN] using h

/-- The budget check of a function carries over to its renamed copy, as `RenBudget` says. -/
theorem codeOk_ren (H : RenBudget ins ins' rl rl' N N' i i' renumbering fn n) :
    ∀ (code : List Instr) (pc : Nat), (∀ x ∈ code, x ∈ fn.code) →
      Sel.codeOk ins rl costModel N i fn pc code = true →
      Sel.codeOk ins' rl' costModel N' i' (fn.renN renumbering n) pc (code.map (Instr.ren renumbering)) = true
  | [], _, _, _ => rfl
  | x :: xs, pc, hsub, h => by
    simp only [Sel.codeOk, Bool.and_eq_true, List.map_cons] at h ⊢
    refine ⟨?_, codeOk_ren H xs (pc + 1) (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) h.2⟩
    have h1 := h.1
    rw [H.own]
    split at h1
    · exact instrOk_ren H (hsub x List.mem_cons_self) h1
    · rfl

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

/-- Renaming a call changes no location that an x64 instruction destroys. -/
theorem x64_across_ren (o : Compile.Options) (renumbering : Nat → Nat) (ins : Lin.Instr) (x : Nat) :
    (x64Tgt o).cls.across (ins.ren renumbering) x = (x64Tgt o).cls.across ins x := by
  cases ins <;> rfl

/-- Renaming a call changes no location that an arm64 instruction destroys. -/
theorem a64_across_ren (o : Compile.Options) (renumbering : Nat → Nat) (ins : Lin.Instr) (x : Nat) :
    (a64Tgt o).cls.across (ins.ren renumbering) x = (a64Tgt o).cls.across ins x := by
  cases ins <;> rfl

end Millipede.Mod
