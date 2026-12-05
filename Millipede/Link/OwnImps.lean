module

public import Millipede.Link.SrcLin
public import Millipede.Compile.ResolveOwn

@[expose] public section

/-!
# Own calls as imports in the open semantics

A module's open Lin semantics runs a call of a function that its import map names in one step, by
the import's meaning, and never enters that function's code. A call of one of the module's own
functions can therefore be run in the same way as a call of an import, by putting the function's
meaning in the import map at its number. This file proves that the open run then does not depend on
the code of the functions the map names, so the program that keeps each own call on the empty
callee the lowering hoisted for it, which the lowering's simulation matches, and the program in
which the call reaches the compiled function run alike.

Theorem map:
- `ostep_agreeOff` and `orun_agreeOff`: two programs whose functions agree at every number the import
  map leaves out step alike from a state that runs no import and suspends none (`OffImps`), and
  the open step keeps that invariant (`ostep_offImps`).
- `ostep_ren_of_funs` and `resolveOwn_ostep`: the open step of the resolved table is the renamed
  open step of the linked view when the import maps agree along the renaming, as
  `resolveOwn_step` says of the closed step.
- `linearizeTab_agree_linkedLin` and `unresolved_orun_linked`: the linearized table, whose own calls
  name the hoisted empty callees, agrees with the linked view off those callees, so with each of
  them imported the two programs' open runs are equal.
- A member's function has its compiled entry in the linearized table by `Lin.entryCode_linearizeTab`,
  which is the function an own call reaches in the linked view.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr Prog)

/-! ## Programs that agree off the imports -/

/-- State `s` runs no function that `I` imports and suspends none: its running function and every
suspended activation's function are left out of the import map. This is proof-only. -/
def OffImps (I : ImpMap) (s : State) : Prop :=
  I s.fn = none ∧ ∀ a ∈ s.stack, I a.fn = none

/-- Executing an instruction reads the program only through a call's callee's block size, so two
programs with the same block size at the called function execute it alike. -/
theorem exec_agreeOff (costModel : CostModel) (oracle : Oracle) {P Q : Prog} (fn : Lin.Fn) (i : Instr)
    (s : State) (hdata : ∀ g a d, i = .call g a d → Q.funs[g]? = P.funs[g]?) :
    Lin.exec costModel oracle Q fn i s = Lin.exec costModel oracle P fn i s := by
  cases i with
  | call g a d => simp only [Lin.exec, hdata g a d rfl]
  | _ => rfl

/-- Two programs whose functions agree at every number the import map `I` leaves out take the
same open step from a state that runs no import and suspends none. The step fetches from the
running function, and a call that is not of an import reads the callee's block size, both at
numbers the map leaves out. -/
theorem ostep_agreeOff (costModel : CostModel) (oracle : Oracle) {P Q : Prog} {I : ImpMap}
    (hPQ : ∀ g, I g = none → Q.funs[g]? = P.funs[g]?) {s : State} (hs : OffImps I s) :
    ostep costModel Q I oracle s = ostep costModel P I oracle s := by
  have hf := hPQ s.fn hs.1
  unfold ostep impAt Lin.step
  split
  · rfl
  · rw [hf]
    cases P.funs[s.fn]? with
    | none => rfl
    | some fn =>
      simp only
      cases hc : fn.code[s.pc]? with
      | none => rfl
      | some i =>
        cases i with
        | call g a d =>
          cases hg : I g with
          | some im => simp only [hg, Option.map_some]
          | none => simp only [hg, Option.map_none, Lin.exec, hPQ g hg]
        | _ => rfl

/-- The open step keeps a state off the imports: a call it takes as code enters a function the
map leaves out, a return resumes a suspended activation, and an import's call stays in its
caller. -/
theorem ostep_offImps {costModel : CostModel} {oracle : Oracle} {P : Prog} {I : ImpMap}
    {s s' : State} (hs : OffImps I s) (h : ostep costModel P I oracle s = some s') :
    OffImps I s' := by
  unfold ostep at h
  split at h
  · cases h; exact hs
  · cases hi : impAt P I s with
    | some x =>
      rw [hi] at h; obtain ⟨im, args, d⟩ := x; cases h; exact hs
    | none =>
      rw [hi] at h
      unfold Lin.step at h
      simp only [*, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : P.funs[s.fn]? with
      | none => rw [hf] at h; cases h
      | some fn =>
        cases hc : fn.code[s.pc]? with
        | none => simp only [hf, hc] at h; cases h
        | some i =>
          simp only [hf, hc] at h
          split at h
          · cases i with
            | call g a d =>
              have hg : I g = none := by
                simp only [impAt, hf, hc, Option.map_eq_none_iff] at hi; exact hi
              simp only [Lin.exec, Option.some.injEq] at h; subst h
              refine ⟨hg, fun a ha => ?_⟩
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact hs.1
              · exact hs.2 a ha
            | ret =>
              simp only [Lin.exec] at h
              cases hst : s.stack with
              | nil => rw [hst] at h; cases h
              | cons a st =>
                rw [hst] at h; simp only [Option.some.injEq] at h; subst h
                have := hs.2
                rw [hst] at this
                exact ⟨this a List.mem_cons_self, fun b hb => this b (List.mem_cons_of_mem _ hb)⟩
            | _ => simp only [Lin.exec, Option.some.injEq] at h; subst h; exact hs
          · cases h

/-- Two programs whose functions agree at every number the import map leaves out have the same
open run from a state off the imports. -/
theorem orun_agreeOff (costModel : CostModel) (oracle : Oracle) {P Q : Prog} {I : ImpMap}
    (hPQ : ∀ g, I g = none → Q.funs[g]? = P.funs[g]?) :
    ∀ (n : Nat) {s : State}, OffImps I s →
      (osem costModel Q I).run oracle s n = (osem costModel P I).run oracle s n
  | 0, _, _ => rfl
  | n + 1, s, hs => by
    simp only [Sem.run_succ]
    show (ostep costModel Q I oracle s).bind _ = (ostep costModel P I oracle s).bind _
    rw [ostep_agreeOff costModel oracle hPQ hs]
    cases h : ostep costModel P I oracle s with
    | none => rfl
    | some s' => exact orun_agreeOff costModel oracle hPQ n (ostep_offImps hs h)

/-! ## Renaming the functions -/

/-- Two programs whose functions correspond under the renaming `π`, with import maps that agree
along it, take alike open steps: the open step of `Q` from a renamed state is the renamed open step
of `P`. A call of an import is a call of the renamed import, and every other step is
`step_ren_of_funs`. -/
theorem ostep_ren_of_funs {P Q : Prog} {π : Nat → Nat} {I I' : ImpMap}
    (hf : ∀ i, Q.funs[π i]? = P.funs[i]?.map fun fn => fn.renN π fn.name)
    (hI : ∀ g, I' (π g) = I g) (costModel : CostModel) (oracle : Oracle) (s : State) :
    ostep costModel Q I' oracle (s.ren π) = (ostep costModel P I oracle s).map (Lin.State.ren π) := by
  have himp : impAt Q I' (s.ren π) = impAt P I s := by
    unfold impAt
    simp only [Lin.State.ren]
    rw [hf s.fn]
    cases P.funs[s.fn]? with
    | none => rfl
    | some fn =>
      simp only [Option.map_some, Lin.Fn.renN, List.getElem?_map]
      cases fn.code[s.pc]? with
      | none => rfl
      | some i => cases i <;> simp [Lin.Instr.ren, hI]
  unfold ostep
  by_cases hw : s.world.halted = true
  · simp [Lin.State.ren, hw]
  · have hw' : (s.ren π).world.halted = false := by simpa [Lin.State.ren] using hw
    have hw0 : s.world.halted = false := by simpa using hw
    rw [hw', hw0]; simp only [Bool.false_eq_true, ↓reduceIte, himp]
    cases impAt P I s with
    | some x => obtain ⟨im, args, d⟩ := x; rfl
    | none => exact Flat.step_ren_of_funs hf costModel oracle s

/-- The open semantics of the resolved table is the open semantics of the linked view, renamed by
`resolveIdx`, when the import map of the resolved table imports at each renamed number what the
linked view's imports at the number. -/
theorem resolveOwn_ostep (tp : Flat.Tab.Prog) (mainData : Nat) {I I' : ImpMap}
    (hI : ∀ g, I' (Flat.resolveIdx tp.funs g) = I g) (costModel : CostModel) (oracle : Oracle)
    (s : State) :
    ostep costModel (Flat.resolvedLin tp mainData) I' oracle (s.ren (Flat.resolveIdx tp.funs)) =
      (ostep costModel (Flat.linkedLin tp mainData) I oracle s).map
        (Lin.State.ren (Flat.resolveIdx tp.funs)) :=
  ostep_ren_of_funs (Flat.resolveOwn_funs tp mainData) hI costModel oracle s

/-! ## The unresolved table and the linked view -/

/-- The linearized table agrees with the linked view at every function whose calls are not sent
elsewhere: the linked view moves into the slot of a hoisted empty callee the compiled function of
its name, and changes nothing else. -/
theorem linearizeTab_agree_linkedLin (tp : Flat.Tab.Prog) (mainData : Nat) (g : Nat)
    (hg : Flat.resolveTarget tp.funs g = g) :
    (Flat.linkedLin tp mainData).funs[g]? = (Lin.linearizeTab tp mainData).funs[g]? := by
  simp only [Flat.linkedLin, Lin.linearizeTab, Flat.linkView]
  rcases Nat.lt_or_ge g tp.funs.length with hl | hl
  · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_append_left (by simpa using hl)]
    simp [List.getElem?_range hl, hg, List.getElem?_eq_getElem hl]
  · rw [List.getElem?_append_right (by simpa using hl), List.getElem?_append_right (by simpa using hl)]
    simp

/-- With every hoisted empty callee whose calls linking sends elsewhere imported, the open run of
the linearized table, whose own calls name those callees, is the open run of the linked view, from
every state that runs no import and suspends none. So an own call runs exactly as an import's call
in both. -/
theorem unresolved_orun_linked (tp : Flat.Tab.Prog) (mainData : Nat) {I : ImpMap}
    (hI : ∀ g, Flat.resolveTarget tp.funs g ≠ g → I g ≠ none) (costModel : CostModel)
    (oracle : Oracle) (n : Nat) {s : State} (hs : OffImps I s) :
    (osem costModel (Flat.linkedLin tp mainData) I).run oracle s n =
      (osem costModel (Lin.linearizeTab tp mainData) I).run oracle s n :=
  orun_agreeOff costModel oracle (fun g hg => linearizeTab_agree_linkedLin tp mainData g
    (Classical.byContradiction fun hne => hI g hne hg)) n hs

end Millipede.Comp.X64
