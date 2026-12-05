module

public import Millipede.Object.ModuleBudget

@[expose] public section

/-!
# The budget check of the program the modules make together

Each module checks the budget of its functions in its view against its potentials, reading at a
call into another module the bound the callee's signature records, and the module that holds the
entry checks the entry. The certificate of the program the modules make together is the modules'
potentials, row after row. `Run.funsOk` shows that every function of that program passes its local
check with this certificate, and `Run.entryOk` that the entry fits in potential 0 when the module
that holds the entry comes last.
-/

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

/-- The budget checks that a successful `emit` ran: the local checks of the module's functions in
its view, and for the module that holds the entry the check of the entry. -/
theorem emit_budget {T : Tgt} {s : Src} {imps : List Sig} {ps : Passes} {exps : List Sig}
    {r : (List Obj × Obj) × List (List String)} (h : emit T s imps ps exps = .ok r) :
    Sel.funsOk (T.insFast (some ps.lv)
        (Sel.ticksOf (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p))
        (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p).frames
        (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p).retLens
        (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p))
      (Lin.natAt (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p).retLens) T.costModel
      ps.pot.get imps.length ps.p = true ∧
    (s.top.isSome = true → ∃ v,
      ps.pot.get (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p).main 0 = some v ∧
      (((T.counts (some ps.lv)).entry (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p)
        : Nat) : Int) + v ≤ 0) := by
  unfold emit at h
  dsimp only at h
  obtain ⟨sel, -, h⟩ := Link.bind_ok h
  cases hb : Sel.funsOk (T.insFast (some ps.lv)
        (Sel.ticksOf (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p))
        (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p).frames
        (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p).retLens
        (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p))
      (Lin.natAt (view imps.length (stubAt (imps.toArray[·]?) (·.frame)) ps.p).retLens) T.costModel
      ps.pot.get imps.length ps.p
  · simp only [List.getElem?_toArray] at hb h
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h
  refine ⟨rfl, fun ht => ?_⟩
  simp only [List.getElem?_toArray] at hb h ⊢
  rw [hb] at h
  simp only [ht, ↓reduceIte] at h
  cases hN : ps.pot.get (view imps.length (stubAt (imps[·]?) (·.frame)) ps.p).main 0 with
  | none => rw [hN] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
  | some v =>
    refine ⟨v, rfl, Classical.byContradiction fun hc => ?_⟩
    rw [hN] at h
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    cases h

/-- The checks of the functions from number `i` on give the check of each. -/
theorem codeOk_of_funsOk {ins : Sel.InsCount} {rl : Nat → Nat} {costModel : CostModel} {N : Sel.Cert} :
    ∀ (i : Nat) (fs : List Lin.Fn), Sel.funsOk ins rl costModel N i fs = true →
      ∀ k fn, fs[k]? = some fn → Sel.codeOk ins rl costModel N (i + k) fn 0 fn.code = true
  | _, [], _, _, _, hk => by simp at hk
  | i, fn :: fs, h, k, f, hk => by
    simp only [Sel.funsOk, Bool.and_eq_true] at h
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact h.1
    | succ k =>
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact codeOk_of_funsOk (i + 1) fs h.2 k f (by simpa using hk)

/-- The check of each function from number `i` on gives the check of the functions. -/
theorem funsOk_of_codeOk {ins : Sel.InsCount} {rl : Nat → Nat} {costModel : CostModel} {N : Sel.Cert} :
    ∀ (i : Nat) (fs : List Lin.Fn),
    (∀ k fn, fs[k]? = some fn → Sel.codeOk ins rl costModel N (i + k) fn 0 fn.code = true) →
    Sel.funsOk ins rl costModel N i fs = true
  | _, [], _ => rfl
  | i, fn :: fs, h => by
    simp only [Sel.funsOk, Bool.and_eq_true]
    refine ⟨by simpa using h 0 fn rfl, funsOk_of_codeOk (i + 1) fs fun k f hk => ?_⟩
    have := h (k + 1) f (by simpa using hk)
    rwa [show i + (k + 1) = i + 1 + k by omega] at this

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- Every exported signature records the fixed entry allowance as its potential. -/
theorem expsOf_pot {base : Nat} {own : List Lin.Fn} {stk : List Nat} {conv : String → SigConv}
    {j : Nat} {sg : Sig} (h : (expsOf T base own stk conv)[j]? = some sg) :
    sg.pot = some (sigPot sg.rets entryAllow) := by
  obtain ⟨_, -, rfl⟩ := expsOf_get h
  rfl

/-- A compiled function that fits its signature has a certified entry whose potential is at most
the allowance `entryAllow`. -/
theorem fitsSig_pot {k c : Nat} {ps : Passes} {N : Sel.Cert} {i ws : Nat} {fp : Lin.Fn} {sg : Sig}
    (h : fitsSig k c false ps N i ws fp sg = true) : ∃ v, N i 0 = some v ∧ v ≤ entryAllow := by
  simp only [fitsSig, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
  replace h := h.2
  revert h
  cases N i 0 <;> simp

/-- The potential at the entry of an import of a module is the bound its signature records. -/
theorem PassFacts.pot_import {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn}
    {ps : Passes} (F : PassFacts T o sigs base own ps) {g : Nat} {sg : Sig} (hb : g < base)
    (hsg : sigs g = some sg) : ps.pot.get g 0 = sg.pot := by
  unfold Sel.Table.get
  rw [F.pot, potOf]
  rw [(potIter_rows _ _ _ _).2 g hb, Array.getElem?_append_left (by simpa using hb),
    Array.getElem?_map, Array.getElem?_range]
  simp only [hb, ↓reduceIte, Option.map_some, hsg, Option.bind_some]
  rfl

/-- The view of a module after allocation, with the frames of its imports after allocation. -/
abbrev viewP (out : Out) (ps : Passes) : Lin.Prog :=
  view out.imports.length (stubAt (out.imports.toArray[·]?) (·.frame)) ps.p

theorem offAt_succ {ι : Type} (len : ι → Nat) {l : List ι} {m : Nat} {x : ι} (h : l[m]? = some x) :
    offAt len l (m + 1) = offAt len l m + len x := by
  simp only [offAt, List.take_add_one, h, Option.toList_some, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- The program the modules make together has the functions of all modules. -/
theorem glob_length_eq {sel : Passes → List Lin.Fn} (hps : pss.length = srcs.length)
    (hl : Lens srcs pss sel) :
    (renumber srcs (pss.map sel)).1.length = offAt Src.len srcs srcs.length := by
  rw [renumber_fst, List.length_flatMap]
  have hm : (modL srcs pss).length = srcs.length := by simp [modL, layout_length, hps]
  calc _ = ((modL srcs pss).map fun x => x.1.1.len).sum := by
        congr 1; exact List.map_congr_left fun x hx => lens_block hl hx
    _ = offAt Src.len srcs srcs.length := by
        rw [← hm, ← modL_off hps]; simp [offAt]

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The entry of the program the modules make together is its last allocated function, when the
module that holds the entry comes last. -/
theorem Run.main_succ (R : Run T o srcs outs pss) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) : (combined srcs).1.main + 1 = (funsP srcs pss).length := by
  have hl1 : Lens srcs pss (·.f1) := R.lens _ fun F => F.lengths.1
  have hlp : (funsP srcs pss).length = (combined srcs).1.funs.length := by
    rw [glob_length R.lens_q R.lens_p, glob_length hl1 R.lens_q, R.length_f1]
  have hs : srcs[srcs.length - 1]? = some s := by rw [← List.getLast?_eq_getElem?]; exact hlast
  have hlen : 0 < s.len := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
    simp [Src.len, Src.lin, ht]
  have hn : srcs.length - 1 + 1 = srcs.length := by
    have := (List.getElem?_eq_some_iff.1 hs).1; omega
  have hoff := offAt_succ Src.len hs
  rw [hn, ← glob_length_eq R.pss_len R.lens_p] at hoff
  show (combined srcs).1.funs.length - 1 + 1 = _
  rw [← hlp]
  show (renumber srcs (pss.map (·.p))).1.length - 1 + 1 = (renumber srcs (pss.map (·.p))).1.length
  omega

end Millipede.Mod
