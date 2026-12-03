module

public import Millipede.Link.OpenLin
public import Millipede.Object.Renumber

@[expose] public section

/-!
# Renumbering a program with imports

A module's view numbers its functions by the split, with a stub for each import, while the
program that the lowering proof compiles a body into numbers them as the whole program's table
does and holds real code for the imports. `OpenRenum V Q I J renumbering keep` relates the two:
`Q` holds each kept function of `V` at its new number with its calls renamed, and each call of a
kept function goes either to a kept function or to an import of `V`, which `Q`'s imports `J` hold
at the new number. The open semantics never runs an import's code, so a kept state of `V` steps as
its renamed state of `Q` does, and the end of an open call in `Q` and the calls of imports it makes
carry back to `V`.

Theorem map:
- `OpenRenum.impAt_ren` and `OpenRenum.step_ren`: a renamed kept state calls the same import and
  takes the renamed Lin step.
- `OpenRenum.ostep_ren`: one open step of a renamed kept state is the renamed open step, and it
  leads to a kept state; `OpenRenum.run_ren` is the same for runs.
- `OpenRenum.oreturns` and `OpenRenum.callsMeet`: an open call of a kept function of `V` ends and
  meets its imports' preconditions when the open call of its new number in `Q` does.
- `OpenRenum.runs`: an open run of a kept state is never stuck when its renamed run is not.
- `OpenRenum.openRuns`: an open run of a kept state runs a source program when its renamed run
  does, by `run_ren`, `OpenRenum.clockAt_traceAt` and `OpenRenum.atBoundary`.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr Kept)

/-- The open program `Q` with imports `J` renumbers the kept functions of the open program `V` with
imports `I`: each kept function of `V` exists and sits in `Q` at its new number with its calls
renamed and under any name, and a call in a kept function names either a
kept function, which neither side imports, or an import of `V`, which `J` holds at the call's new
number. This is proof-only evidence. -/
structure OpenRenum (V Q : Lin.Prog) (I J : ImpMap) (renumbering : Nat → Nat) (keep : Nat → Bool) :
    Prop where
  /-- every kept function of `V` exists -/
  exists_fn : ∀ i, keep i = true → (V.funs[i]?).isSome = true
  /-- `Q` holds each kept function of `V` at its new number, with its calls renamed -/
  funs : ∀ i fn, keep i = true → V.funs[i]? = some fn →
    ∃ n, Q.funs[renumbering i]? = some (fn.renN renumbering n)
  /-- a call in a kept function calls the same import on both sides, or none and a kept function -/
  calls : ∀ i fn, keep i = true → V.funs[i]? = some fn → ∀ g args d, Instr.call g args d ∈ fn.code →
    J (renumbering g) = I g ∧ (I g = none → keep g = true)

namespace OpenRenum

variable {V Q : Lin.Prog} {I J : ImpMap} {renumbering : Nat → Nat} {keep : Nat → Bool}
  {costModel : CostModel} {oracle : Oracle}

/-- The renamed state of a kept state calls the import that the state calls. -/
theorem impAt_ren (R : OpenRenum V Q I J renumbering keep) {t : State} (hk : keep t.fn = true) :
    impAt Q J (t.ren renumbering) = impAt V I t := by
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (R.exists_fn _ hk)
  obtain ⟨n, hq⟩ := R.funs _ _ hk hfn
  simp only [impAt, State.ren, hq, hfn, Lin.Fn.renN, List.getElem?_map]
  cases hc : fn.code[t.pc]? with
  | none => rfl
  | some i =>
    cases i <;> simp only [Option.map_some, Instr.ren]
    rename_i g args d
    rw [(R.calls _ _ hk hfn g args d (List.mem_of_getElem? hc)).1]

/-- The renamed state of a kept state takes the renamed Lin step. -/
theorem step_ren (R : OpenRenum V Q I J renumbering keep) {t : State} (hk : keep t.fn = true)
    (hnone : impAt V I t = none) :
    Lin.step costModel Q oracle (t.ren renumbering) =
      (Lin.step costModel V oracle t).map (State.ren renumbering) := by
  unfold Lin.step
  by_cases hw : t.world.halted = true
  · simp [State.ren, hw]
  · simp only [State.ren, hw, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (R.exists_fn _ hk)
    obtain ⟨n, hq⟩ := R.funs _ _ hk hfn
    rw [hq, hfn]
    simp only [Lin.Fn.renN, List.getElem?_map]
    cases hc : fn.code[t.pc]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some, Lin.Instr.memOk_ren]
      split
      · -- a call here is not of an import, so its callee is kept and has its block size in `Q`
        have hdata : ∀ g a d, i = .call g a d →
            (Q.funs[renumbering g]?.map (·.data)).getD 0 = (V.funs[g]?.map (·.data)).getD 0 := by
          rintro g a d rfl
          have hIg : I g = none := by
            simpa [impAt, hfn, hc] using hnone
          have hkg := (R.calls _ _ hk hfn g a d (List.mem_of_getElem? hc)).2 hIg
          obtain ⟨gf, hgf⟩ := Option.isSome_iff_exists.1 (R.exists_fn _ hkg)
          obtain ⟨ng, hqg⟩ := R.funs g gf hkg hgf
          simp [hgf, hqg, Lin.Fn.renN]
        have := Lin.exec_ren renumbering n costModel oracle fn i t hdata
        simp only [State.ren, Lin.Fn.renN] at this
        exact this
      · rfl

/-- One open step of a renamed kept state is the renamed open step of the state, and the step of a
kept state leads to a kept state: a call of an import stays in the function, a call of another
function enters a kept function, and a return resumes a kept activation. -/
theorem ostep_ren (R : OpenRenum V Q I J renumbering keep) {t : State} (hk : Kept keep t) :
    ostep costModel Q J oracle (t.ren renumbering) =
      (ostep costModel V I oracle t).map (State.ren renumbering) ∧
    ∀ t', ostep costModel V I oracle t = some t' → Kept keep t' := by
  have himp := R.impAt_ren hk.1
  refine ⟨?_, fun t' ht' => ?_⟩
  · -- the import called, or the Lin step, is the same on both sides
    unfold ostep
    by_cases hw : t.world.halted = true
    · simp [State.ren, hw]
    · simp only [show (t.ren renumbering).world = t.world from rfl, hw, Bool.false_eq_true,
        ↓reduceIte, himp]
      cases hn : impAt V I t with
      | some x => obtain ⟨im, args, d⟩ := x; rfl
      | none => exact R.step_ren hk.1 hn
  · -- the step keeps the running and suspended functions kept
    unfold ostep at ht'
    split at ht'
    · cases ht'; exact hk
    rename_i hw
    cases hi : impAt V I t with
    | some x =>
      obtain ⟨im, args, d⟩ := x
      rw [hi] at ht'; cases ht'; exact hk
    | none =>
      rw [hi] at ht'
      unfold Lin.step at ht'
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at ht'
      cases hf : V.funs[t.fn]? with
      | none => simp [hf] at ht'
      | some fn =>
        cases hc : fn.code[t.pc]? with
        | none => simp [hf, hc] at ht'
        | some i =>
          simp only [hf, hc] at ht'
          split at ht'
          · cases i with
            | call g a d =>
              simp only [Lin.exec, Option.some.injEq] at ht'; subst ht'
              have hg := R.calls _ fn hk.1 hf g a d (List.mem_of_getElem? hc)
              have hIg : I g = none := by
                simp only [impAt, hf, hc] at hi
                simpa using hi
              refine ⟨hg.2 hIg, fun x hx => ?_⟩
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hk.1
              · exact hk.2 x hx
            | ret =>
              simp only [Lin.exec] at ht'
              split at ht'
              · cases ht'
              · rename_i a st hst
                simp only [Option.some.injEq] at ht'; subst ht'
                exact ⟨hk.2 a (by simp [hst]), fun x hx => hk.2 x (by simp [hst, hx])⟩
            | _ => simp only [Lin.exec, Option.some.injEq] at ht'; subst ht'; exact hk
          · cases ht'

/-- An open run of a renamed kept state is the renamed open run of the state, and it runs through
kept states. -/
theorem run_ren (R : OpenRenum V Q I J renumbering keep) :
    ∀ (n : Nat) (t : State), Kept keep t →
      (osem costModel Q J).run oracle (t.ren renumbering) n =
        ((osem costModel V I).run oracle t n).map (State.ren renumbering) ∧
      ∀ t', (osem costModel V I).run oracle t n = some t' → Kept keep t'
  | 0, t, hk => ⟨rfl, fun t' ht' => by cases ht'; exact hk⟩
  | n + 1, t, hk => by
    obtain ⟨hs, hkept⟩ := R.ostep_ren (costModel := costModel) (oracle := oracle) hk
    simp only [Sem.run_succ]
    change (ostep costModel Q J oracle _).bind _ = Option.map _
      ((ostep costModel V I oracle t).bind _) ∧
      ∀ t', (ostep costModel V I oracle t).bind _ = some t' → _
    rw [hs]
    cases hst : ostep costModel V I oracle t with
    | none => exact ⟨rfl, fun t' h => by simp at h⟩
    | some u =>
      have ih := run_ren R n u (hkept u hst)
      exact ⟨ih.1, fun t' h => ih.2 t' h⟩

/-- The open call of a kept function `g` of `V` ends with the outcome and clock with which the
open call of its new number in `Q` ends: the runs agree state by state up to the renaming, which
keeps the frame, memory, world and clock, and a `ret` with nothing suspended in `Q` is one in `V`,
because renaming changes only calls. -/
theorem oreturns (R : OpenRenum V Q I J renumbering keep) {g : Nat} (hk : keep g = true)
    {f : Flat.Frame} {h : Flat.Heap} {w : World} {b : Blocks} {o : Outcome} {clk : Nat}
    (hQ : OReturns costModel Q J oracle (renumbering g) f h w b o clk) :
    OReturns costModel V I oracle g f h w b o clk := by
  obtain ⟨n, s, hs, hc, hm, hw, hend⟩ := hQ
  have hk0 : Kept keep (linEntry g f h w b) := ⟨hk, by simp [linEntry]⟩
  obtain ⟨hrun, hkept⟩ := R.run_ren (costModel := costModel) (oracle := oracle) n _ hk0
  have he : (linEntry g f h w b).ren renumbering = linEntry (renumbering g) f h w b := rfl
  rw [he, hs] at hrun
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hrun.symm
  refine ⟨n, t, ht, hc, hm, hw, ?_⟩
  rcases hend with hh | ⟨fn, hst, hf, hr, ho⟩
  · exact Or.inl hh
  · -- the function that `Q` runs is the renamed function of `V`
    right
    have hkt := (hkept t ht).1
    obtain ⟨fnV, hfV⟩ := Option.isSome_iff_exists.1 (R.exists_fn _ hkt)
    obtain ⟨m, hq⟩ := R.funs _ _ hkt hfV
    have hfn : fn = fnV.renN renumbering m := Option.some.inj (hf.symm.trans hq)
    subst hfn
    refine ⟨fnV, List.map_eq_nil_iff.1 hst, hfV, ?_, ho⟩
    simp only [Lin.Fn.renN, List.getElem?_map, State.ren] at hr
    cases hc' : fnV.code[t.pc]? with
    | none => simp [hc'] at hr
    | some i => rw [hc'] at hr; cases i <;> first | rfl | simp [Instr.ren] at hr

/-- Every call of an import that the open run of `V` from a kept state makes meets the import's
precondition when every one that the open run of `Q` from the renamed state makes does: the runs
agree up to the renaming, which keeps the frame, memory and world, and the renamed state calls the
same import with the same operands. -/
theorem callsMeet (R : OpenRenum V Q I J renumbering keep) {s₀ : State} (hk : Kept keep s₀)
    (hQ : CallsMeet costModel Q J oracle (s₀.ren renumbering)) :
    CallsMeet costModel V I oracle s₀ := by
  intro n s im args d hs hw hi
  obtain ⟨hrun, hkept⟩ := R.run_ren (costModel := costModel) (oracle := oracle) n _ hk
  rw [hs] at hrun
  exact hQ n (s.ren renumbering) im args d hrun hw (by rw [R.impAt_ren (hkept s hs).1, hi])

/-- The open run of a kept state of `V` is never stuck when the open run of its renamed state in
`Q` is not, because the runs agree state by state up to the renaming. -/
theorem runs (R : OpenRenum V Q I J renumbering keep) {s₀ : State} (hk : Kept keep s₀)
    (hQ : ∀ n, ∃ u, (osem costModel Q J).run oracle (s₀.ren renumbering) n = some u) :
    ∀ n, ∃ u, (osem costModel V I).run oracle s₀ n = some u := by
  intro n
  obtain ⟨u, hu⟩ := hQ n
  rw [(R.run_ren (costModel := costModel) (oracle := oracle) n _ hk).1] at hu
  obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hu
  exact ⟨v, hv⟩

/-- A kept state of `V` is at a reactor-step boundary when its renamed state of `Q` is, because the
renaming keeps the world, empties no stack and changes only calls. -/
theorem atBoundary (R : OpenRenum V Q I J renumbering keep) {t : State} (hk : Kept keep t)
    (h : AtBoundary Q (t.ren renumbering)) : AtBoundary V t := by
  intro hw
  obtain ⟨hst, fn, l, hf, hc⟩ := h hw
  obtain ⟨fnV, hfV⟩ := Option.isSome_iff_exists.1 (R.exists_fn _ hk.1)
  obtain ⟨m, hq⟩ := R.funs _ _ hk.1 hfV
  have hfn : fn = fnV.renN renumbering m := Option.some.inj (hf.symm.trans hq)
  subst hfn
  refine ⟨List.map_eq_nil_iff.1 hst, fnV, l, hfV, ?_⟩
  simp only [Lin.Fn.renN, List.getElem?_map, State.ren] at hc
  cases hc' : fnV.code[t.pc]? with
  | none => simp [hc'] at hc
  | some i => rw [hc'] at hc; cases i <;> simp_all [Instr.ren]

/-- The run of `V` from a kept state and the run of `Q` from its renamed state have the same clock
and the same events after each number of steps. -/
theorem clockAt_traceAt (R : OpenRenum V Q I J renumbering keep) {s₀ : State} (hk : Kept keep s₀)
    (n : Nat) :
    (osem costModel Q J).clockAt oracle (s₀.ren renumbering) n = (osem costModel V I).clockAt oracle s₀ n ∧
      (osem costModel Q J).traceAt oracle (s₀.ren renumbering) n =
        (osem costModel V I).traceAt oracle s₀ n := by
  simp only [Sem.clockAt, Sem.traceAt, (R.run_ren (costModel := costModel) (oracle := oracle) n _ hk).1]
  cases (osem costModel V I).run oracle s₀ n <;> exact ⟨rfl, rfl⟩

/-- The open run of a kept state of `V` runs a source program `p` (`OpenRuns`) when the open run of
its renamed state of `Q` does: the runs agree state by state up to the renaming (`run_ren`), which
keeps the clock, the world and the reactor-step boundaries (`atBoundary`). -/
theorem openRuns (R : OpenRenum V Q I J renumbering keep) {p : Program} {s₀ : State}
    (hk : Kept keep s₀) (hQ : OpenRuns p costModel Q J oracle (s₀.ren renumbering)) :
    OpenRuns p costModel V I oracle s₀ := by
  have hrun := fun n => (R.run_ren (costModel := costModel) (oracle := oracle) n _ hk)
  refine ⟨fun n => ?_, ?_, ?_⟩
  · have := hQ.neverStuck n
    rwa [(hrun n).1, Option.isSome_map] at this
  · have he : (osem costModel Q J).traceAt oracle (s₀.ren renumbering) =
        (osem costModel V I).traceAt oracle s₀ := funext fun n => (R.clockAt_traceAt hk n).2
    exact he ▸ hQ.trace
  · obtain ⟨μ, h0, hμ⟩ := hQ.marks
    refine ⟨μ, h0, fun k => ?_⟩
    obtain ⟨hle, s, hs, hev, hb, hc⟩ := hμ k
    rw [(hrun _).1] at hs
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hs
    rw [(R.clockAt_traceAt hk _).1, (R.clockAt_traceAt hk _).1] at hc
    exact ⟨hle, v, hv, hev, R.atBoundary ((hrun _).2 v hv) hb, hc⟩

end OpenRenum

end Millipede.Comp.X64
