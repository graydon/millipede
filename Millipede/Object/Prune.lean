module

public import Millipede.Object.Renumber

@[expose] public section

/-!
# Keeping the functions a program calls

`Prog.keepOnly P keep` keeps the functions of `P` that `keep` marks and drops the others. The kept
functions keep their order, each is renumbered to the number of kept functions before it, and
every call names its callee's new number. The marks are checked by `keepOk`, which requires that
`main` is marked and that every marked function calls only marked functions with smaller numbers.
A program that passes the check holds each kept function at its new number, which is `Renum` with
the kept set, so `Renum.lock` makes the program with the kept functions a refinement of the
program, with the same stack bound. The module link marks the functions that the entry reaches.
-/

namespace Millipede.Lin

/-- The number of functions below `i` that `keep` keeps. -/
def rank (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => rank keep i + if keep i then 1 else 0

/-- The functions of `fs` that `keep` keeps, numbered from `i`, with their calls renamed by
`renumbering`. -/
def keepFns (keep : Nat → Bool) (renumbering : Nat → Nat) : Nat → List Fn → List Fn
  | _, [] => []
  | i, fn :: fs =>
    if keep i then fn.renN renumbering fn.name :: keepFns keep renumbering (i + 1) fs else keepFns keep renumbering (i + 1) fs

/-- The program of the functions that `keep` keeps, renumbered. -/
def Prog.keepOnly (P : Prog) (keep : Nat → Bool) : Prog :=
  { funs := keepFns keep (rank keep) 0 P.funs, main := rank keep P.main, mem := P.mem }

/-- The calls of `code` go below `i` and to functions that `keep` keeps. -/
def callsKeptOk (keep : Nat → Bool) (i : Nat) (code : List Instr) : Bool :=
  code.all fun | .call g _ _ => decide (g < i) && keep g | _ => true

/-- `keep` keeps `main`, and the calls of every kept function go below it to kept functions. -/
def keepOk (P : Prog) (keep : Nat → Bool) : Bool :=
  keep P.main && decide (P.main < P.funs.length) &&
    (P.funs.zipIdx).all fun x => !keep x.2 || callsKeptOk keep x.2 x.1.code

/-! ## The pruned program renumbers the kept functions -/

section
variable {keep : Nat → Bool}

theorem rank_le_rank {i j : Nat} (h : i ≤ j) : rank keep i ≤ rank keep j := by
  induction j with
  | zero => cases Nat.le_zero.1 h; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · have := ih (by omega); simp only [rank]; omega
    · exact Nat.le_refl _

theorem rank_lt {g i : Nat} (h : g < i) (hk : keep g = true) : rank keep g < rank keep i := by
  have := rank_le_rank (keep := keep) (show g + 1 ≤ i by omega)
  simp only [rank, hk, ↓reduceIte] at this; omega

theorem keepFns_get (renumbering : Nat → Nat) : ∀ (fs : List Fn) (i j : Nat) (fn : Fn), fs[j]? = some fn →
    keep (i + j) = true → (keepFns keep renumbering i fs)[rank keep (i + j) - rank keep i]? =
      some (fn.renN renumbering fn.name)
  | [], _, _, _, h, _ => by simp at h
  | f :: fs, i, 0, fn, h, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [Nat.add_zero] at hk
    simp [keepFns, hk]
  | f :: fs, i, j + 1, fn, h, hk => by
    have ih := keepFns_get renumbering fs (i + 1) j fn (by simpa using h)
      (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hk)
    have hr := rank_le_rank (keep := keep) (show i + 1 ≤ i + 1 + j by omega)
    rw [show i + 1 + j = i + (j + 1) by omega] at ih hr
    simp only [keepFns]
    split
    · rename_i hki
      have e : rank keep (i + 1) = rank keep i + 1 := by simp [rank, hki]
      rw [e] at ih hr
      rw [show rank keep (i + (j + 1)) - rank keep i = rank keep (i + (j + 1)) - (rank keep i + 1) + 1
        by omega]
      simpa using ih
    · rename_i hki
      have e : rank keep (i + 1) = rank keep i := by simp [rank, hki]
      rw [e] at ih
      exact ih

theorem keepFns_onto (renumbering : Nat → Nat) : ∀ (fs : List Fn) (i k : Nat) (fn' : Fn),
    (keepFns keep renumbering i fs)[k]? = some fn' →
      ∃ j fn, fs[j]? = some fn ∧ keep (i + j) = true ∧ rank keep (i + j) - rank keep i = k ∧
        fn' = fn.renN renumbering fn.name
  | [], _, _, _, h => by simp [keepFns] at h
  | f :: fs, i, k, fn', h => by
    simp only [keepFns] at h
    split at h
    · rename_i hki
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨0, f, rfl, by simpa using hki, by simp, h.symm⟩
      | succ k =>
        obtain ⟨j, fn, h1, h2, h3, h4⟩ := keepFns_onto renumbering fs (i + 1) k fn' (by simpa using h)
        have hr := rank_le_rank (keep := keep) (show i + 1 ≤ i + 1 + j by omega)
        refine ⟨j + 1, fn, by simpa using h1, by rw [← h2]; congr 1; omega, ?_, h4⟩
        rw [show i + (j + 1) = i + 1 + j by omega]
        simp only [rank, hki, ↓reduceIte] at h3 hr ⊢; omega
    · rename_i hki
      obtain ⟨j, fn, h1, h2, h3, h4⟩ := keepFns_onto renumbering fs (i + 1) k fn' h
      refine ⟨j + 1, fn, by simpa using h1, by rw [← h2]; congr 1; omega, ?_, h4⟩
      rw [show i + (j + 1) = i + 1 + j by omega]
      simp only [rank, hki, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h3 ⊢; exact h3

end

theorem keepOk_spec {P : Prog} {keep : Nat → Bool} (h : keepOk P keep = true) :
    keep P.main = true ∧ P.main < P.funs.length ∧ ∀ i fn, keep i = true → P.funs[i]? = some fn →
      ∀ g a d, Instr.call g a d ∈ fn.code → g < i ∧ keep g = true := by
  simp only [keepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hm, hlt⟩, hall⟩ := h
  refine ⟨hm, hlt, fun i fn hk hf g a d hc => ?_⟩
  have := hall (fn, i) (List.mem_zipIdx_iff_getElem?.2 (by simpa using hf))
  simp only [hk, Bool.not_true, Bool.false_or, callsKeptOk, List.all_eq_true] at this
  simpa using this _ hc

/-- A program with the functions a checked `keep` keeps is a renumbering of the kept functions. -/
theorem keepOnly_renum {P : Prog} {keep : Nat → Bool} (h : keepOk P keep = true) :
    Renum P (P.keepOnly keep) (rank keep) keep := by
  obtain ⟨hm, hlt, hc⟩ := keepOk_spec h
  refine ⟨fun i fn hk hf => ⟨fn.name, ?_⟩, rfl, rfl, fun i fn hk hf g a d hg => ?_, hlt, hm⟩
  · have := keepFns_get (keep := keep) (rank keep) P.funs 0 i fn hf (by simpa using hk)
    simpa [Prog.keepOnly, rank] using this
  · obtain ⟨hgi, hkg⟩ := hc i fn hk hf g a d hg
    exact ⟨hgi, rank_lt hgi hkg, hkg⟩

/-- Every function of the program with the kept functions is a kept function, renamed. -/
theorem keepOnly_onto {P : Prog} {keep : Nat → Bool} {j : Nat} {fn' : Fn}
    (h : (P.keepOnly keep).funs[j]? = some fn') :
    ∃ i, rank keep i = j ∧ keep i = true ∧ ∃ fn, P.funs[i]? = some fn := by
  obtain ⟨i, fn, h1, h2, h3, -⟩ := keepFns_onto (rank keep) P.funs 0 j fn' h
  exact ⟨i, by simpa [rank] using h3, by simpa using h2, fn, h1⟩

end Millipede.Lin
