module

public import Millipede.Compile.LowerSig
public import Millipede.Compile.Linearize
public import Millipede.Object.Prune

@[expose] public section

/-!
# Resolving the calls of a module's own functions

A module's table may hold a function it compiles next to an empty callee of the same name, which
the lowering hoisted for a call by signature of that function. Linking sends a call of the empty
callee to the compiled function of its name. `Flat.resolveOwn` makes that choice in the table
itself, so its meaning is the meaning of the linked view (`linkView`), in which the slot of each
such callee holds the compiled function.

## Theorem map
`resolveOwn_step` is the headline: the Lin program of the resolved table steps as the Lin program
of the linked view, with every function number renamed by `resolveIdx`, and `resolveOwn_main` says
that the entry is renamed in the same way. Both rest on `resolveOwn_funs`, which finds each
function of the linked view in the resolved table at its renamed number. That lemma comes from
`resolveOwn_lin`, which writes the resolved table as Lin's `keepFns`, from `linT_mapCalls`, which
renames the calls of linearized code, and from the facts about the target of a call:
`resolveTarget_lt`, `resolveTarget_of_ge`, `resolveTarget_idem` and `resolveTarget_name`, the last
saying that a call reaches a function of the name it calls. `step_ren_of_funs` is the renamed step
of two Lin programs whose functions correspond.
-/

namespace Millipede.Flat

open Lin (rank keepFns Instr.ren State.ren)

/-! ## The target of a call -/

/-- A call of a function of the table goes to a function of the table. -/
theorem resolveTarget_lt {fns : List Tab.Fn} {i : Nat} (h : i < fns.length) :
    resolveTarget fns i < fns.length := by
  unfold resolveTarget
  rw [List.getElem?_eq_getElem h]
  simp only
  split
  · cases hf : List.findIdx? _ fns with
    | none => exact h
    | some j => exact (List.findIdx?_eq_some_iff_findIdx_eq.1 hf).1
  · exact h

/-- A number past the table is its own target. -/
theorem resolveTarget_of_ge {fns : List Tab.Fn} {i : Nat} (h : fns.length ≤ i) :
    resolveTarget fns i = i := by
  unfold resolveTarget
  rw [List.getElem?_eq_none h]

/-- A call goes to the function it names or to a function that is not an empty callee. -/
theorem resolveTarget_cases (fns : List Tab.Fn) (i : Nat) :
    resolveTarget fns i = i ∨ ∃ fn, fns[resolveTarget fns i]? = some fn ∧ fn.isImport = false := by
  unfold resolveTarget
  split
  · rename_i fn _
    split
    · cases hf : List.findIdx? (fun g => g.name == fn.name && !g.isImport) fns with
      | none => left; rfl
      | some j =>
        obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
        exact Or.inr ⟨_, List.getElem?_eq_getElem hj, hp.2⟩
    · left; rfl
  · left; rfl

/-- The target of a call is its own target, so the resolved table keeps it. -/
theorem resolveTarget_idem (fns : List Tab.Fn) (i : Nat) :
    resolveTarget fns (resolveTarget fns i) = resolveTarget fns i := by
  rcases resolveTarget_cases fns i with h | ⟨fn, hf, hi⟩
  · rw [h, h]
  · generalize resolveTarget fns i = t at hf ⊢
    unfold resolveTarget; rw [hf]; simp [hi]

/-- A call reaches a function of the name it calls. -/
theorem resolveTarget_name (fns : List Tab.Fn) (i : Nat) :
    fns[resolveTarget fns i]?.map (·.name) = fns[i]?.map (·.name) := by
  unfold resolveTarget
  cases hi : fns[i]? with
  | none => simp [hi]
  | some fn =>
    simp only
    split
    · cases hf : List.findIdx? (fun g => g.name == fn.name && !g.isImport) fns with
      | none => simp [hi]
      | some j =>
        obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        simp [List.getElem?_eq_getElem hj, hp.1]
    · simp [hi]

/-- The target of every call is kept. -/
theorem resolveKeep_target (fns : List Tab.Fn) (i : Nat) :
    resolveKeep fns (resolveTarget fns i) = true := by
  simp [resolveKeep, resolveTarget_idem]

/-! ## The resolved table in Lin -/

/-- The kept numbers below `i` are counted by Lin's `rank`. -/
theorem filter_range_rank (keep : Nat → Bool) (i : Nat) :
    ((List.range i).filter keep).length = rank keep i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : keep i <;> simp [List.range_succ, List.filter_append, rank, h, ih]

theorem resolveIdx_eq (fns : List Tab.Fn) (i : Nat) :
    resolveIdx fns i = rank (resolveKeep fns) (resolveTarget fns i) :=
  filter_range_rank _ _

theorem len_mapCalls (π : Nat → Nat) : ∀ s : Tab.Stmt, (s.mapCalls π).len = s.len := by
  intro s; induction s <;> simp_all [Tab.Stmt.mapCalls, Tab.Stmt.len]

/-- Linearizing a statement with its calls renamed renames the calls of its code. -/
theorem linT_mapCalls (π : Nat → Nat) : ∀ (s : Tab.Stmt) (pc : Nat),
    Lin.linT (s.mapCalls π) pc = (Lin.linT s pc).map (Instr.ren π) := by
  intro s; induction s <;> intro pc <;>
    simp_all [Tab.Stmt.mapCalls, Lin.linT, len_mapCalls, Instr.ren]

theorem linFn_mapCalls (π : Nat → Nat) (fn : Tab.Fn) :
    Lin.linFn { fn with body := fn.body.mapCalls π } = (Lin.linFn fn).renN π (Lin.linFn fn).name := by
  simp [Lin.linFn, Lin.Fn.renN, linT_mapCalls, Instr.ren]

theorem zipIdx_keepFns (keep : Nat → Bool) (π : Nat → Nat) : ∀ (fns : List Tab.Fn) (n : Nat),
    ((fns.zipIdx n).filter (keep ·.2)).map (fun x => Lin.linFn { x.1 with body := x.1.body.mapCalls π }) =
      keepFns keep π n (fns.map Lin.linFn)
  | [], _ => rfl
  | fn :: fns, n => by
    have ih := zipIdx_keepFns keep π fns (n + 1)
    simp only [List.zipIdx_cons, List.filter_cons]
    cases hk : keep n <;> simp only [hk, Bool.false_eq_true, ↓reduceIte, List.map_cons, keepFns, ih]
    rw [linFn_mapCalls]

/-- The resolved table in Lin keeps the kept functions with their calls renamed by `resolveIdx`. -/
theorem resolveOwn_lin (fns : List Tab.Fn) :
    (resolveOwn fns).map Lin.linFn = keepFns (resolveKeep fns) (resolveIdx fns) 0 (fns.map Lin.linFn) := by
  rw [← zipIdx_keepFns]; simp [resolveOwn]

theorem keepFns_length (keep : Nat → Bool) (π : Nat → Nat) : ∀ (fs : List Lin.Fn) (n : Nat),
    (keepFns keep π n fs).length + rank keep n = rank keep (n + fs.length)
  | [], n => by simp [keepFns]
  | f :: fs, n => by
    have ih := keepFns_length keep π fs (n + 1)
    rw [show n + 1 + fs.length = n + (f :: fs).length by simp; omega] at ih
    simp only [keepFns]
    cases hk : keep n <;> simp [rank, hk] at ih ⊢ <;> omega

/-! ## The linked view and the step -/

/-- The table as linking makes it: the slot of each function holds the function that a call of it
reaches, so an empty callee hoisted for a call of a function the module compiles holds that
function. -/
def linkView (fns : List Tab.Fn) : List Tab.Fn :=
  (List.range fns.length).map fun i => (fns[resolveTarget fns i]?).getD default

/-- The Lin program of the linked view of the table form `tp`. -/
def linkedLin (tp : Tab.Prog) (mainData : Nat) : Lin.Prog :=
  Lin.linearizeTab { tp with funs := linkView tp.funs } mainData

/-- The Lin program of the resolved table form `tp`, whose main statement's calls are renamed too. -/
def resolvedLin (tp : Tab.Prog) (mainData : Nat) : Lin.Prog :=
  Lin.linearizeTab { tp with funs := resolveOwn tp.funs, main := tp.main.mapCalls (resolveIdx tp.funs) }
    mainData

/-- Each function of the linked view is a function of the resolved table at its number renamed by
`resolveIdx`, with its calls renamed, and a number with no function is renamed to one with none. -/
theorem resolveOwn_funs (tp : Tab.Prog) (mainData : Nat) (i : Nat) :
    (resolvedLin tp mainData).funs[resolveIdx tp.funs i]? =
      (linkedLin tp mainData).funs[i]?.map fun fn => fn.renN (resolveIdx tp.funs) fn.name := by
  have hlen := keepFns_length (resolveKeep tp.funs) (resolveIdx tp.funs) (tp.funs.map Lin.linFn) 0
  simp only [rank, Nat.zero_add, Nat.add_zero, List.length_map] at hlen
  rw [← resolveOwn_lin] at hlen
  simp only [List.length_map] at hlen
  simp only [resolvedLin, linkedLin, Lin.linearizeTab]
  rcases Nat.lt_trichotomy i tp.funs.length with hi | hi | hi
  · -- a function of the table: the function its call reaches, kept at its rank
    have ht := resolveTarget_lt hi
    have hk := resolveKeep_target tp.funs i
    have hg := Lin.keepFns_get (keep := resolveKeep tp.funs) (resolveIdx tp.funs) (tp.funs.map Lin.linFn) 0
      (resolveTarget tp.funs i) _ (by rw [List.getElem?_map, List.getElem?_eq_getElem ht]; rfl)
      (by simpa using hk)
    simp only [rank, Nat.zero_add, Nat.sub_zero, ← resolveOwn_lin, ← resolveIdx_eq] at hg
    have hq : resolveIdx tp.funs i < ((resolveOwn tp.funs).map Lin.linFn).length :=
      (List.getElem?_eq_some_iff.1 hg).1
    rw [List.getElem?_append_left hq, hg, List.getElem?_append_left (by simpa [linkView] using hi)]
    simp [linkView, List.getElem?_range hi, List.getElem?_eq_getElem ht]
  · -- the main function: the last of both
    subst hi
    have he : resolveIdx tp.funs tp.funs.length = (resolveOwn tp.funs).length := by
      rw [resolveIdx_eq, resolveTarget_of_ge (Nat.le_refl _)]; omega
    rw [he, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [linkView])]
    simp [linkView, Lin.Fn.renN, linT_mapCalls, len_mapCalls, Instr.ren]
  · -- past the main function: no function in either
    have hr := Lin.rank_le_rank (keep := resolveKeep tp.funs) (show tp.funs.length + 1 ≤ i by omega)
    have hkl : resolveKeep tp.funs tp.funs.length = true := by
      simp [resolveKeep, resolveTarget_of_ge (Nat.le_refl _)]
    simp only [rank, hkl, ↓reduceIte] at hr
    rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · rfl
    all_goals first
      | (simp [linkView]; omega)
      | (rw [resolveIdx_eq, resolveTarget_of_ge (by omega)]; simp; omega)

/-- The entry of the resolved program is the entry of the linked view, renamed. -/
theorem resolveOwn_main (tp : Tab.Prog) (mainData : Nat) :
    (resolvedLin tp mainData).main = resolveIdx tp.funs (linkedLin tp mainData).main := by
  have hlen := keepFns_length (resolveKeep tp.funs) (resolveIdx tp.funs) (tp.funs.map Lin.linFn) 0
  simp only [rank, Nat.zero_add, Nat.add_zero, List.length_map, ← resolveOwn_lin] at hlen
  simp only [resolvedLin, linkedLin, Lin.linearizeTab, linkView, List.length_map, List.length_range]
  rw [resolveIdx_eq, resolveTarget_of_ge (Nat.le_refl _)]; omega

/-- Two Lin programs whose functions correspond under the renaming `π` step alike: a step of `Q`
from a renamed state is the renamed step of `P`. -/
theorem step_ren_of_funs {P Q : Lin.Prog} {π : Nat → Nat}
    (hf : ∀ i, Q.funs[π i]? = P.funs[i]?.map fun fn => fn.renN π fn.name)
    (costModel : CostModel) (oracle : Oracle) (s : Lin.State) :
    Lin.step costModel Q oracle (s.ren π) = (Lin.step costModel P oracle s).map (State.ren π) := by
  unfold Lin.step
  by_cases hw : s.world.halted = true
  · simp [State.ren, hw]
  · simp only [State.ren, hw, Bool.false_eq_true, ↓reduceIte]
    rw [hf s.fn]
    cases hfn : P.funs[s.fn]? with
    | none => rfl
    | some fn =>
      simp only [Option.map_some, Lin.Fn.renN, List.getElem?_map]
      cases hc : fn.code[s.pc]? with
      | none => rfl
      | some i =>
        simp only [Option.map_some, Lin.Instr.memOk_ren]
        split
        · have hdata : ∀ g a d, i = .call g a d →
              (Q.funs[π g]?.map (·.data)).getD 0 = (P.funs[g]?.map (·.data)).getD 0 := by
            rintro g a d rfl
            rw [hf g]; cases P.funs[g]? <;> rfl
          have := Lin.exec_ren π fn.name costModel oracle fn i s hdata
          simp only [State.ren, Lin.Fn.renN] at this
          exact this
        · rfl

/-- The meaning of the resolved table is the meaning of the linked view: from every state, a step
of the resolved program from the state with its function numbers renamed by `resolveIdx` is the
renamed step of the linked view. With `resolveOwn_main`, a run of one is a run of the other. -/
theorem resolveOwn_step (tp : Tab.Prog) (mainData : Nat) (costModel : CostModel) (oracle : Oracle)
    (s : Lin.State) :
    Lin.step costModel (resolvedLin tp mainData) oracle (s.ren (resolveIdx tp.funs)) =
      (Lin.step costModel (linkedLin tp mainData) oracle s).map (State.ren (resolveIdx tp.funs)) :=
  step_ren_of_funs (resolveOwn_funs tp mainData) costModel oracle s

end Millipede.Flat
