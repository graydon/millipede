module

public import Millipede.Object.Prune
public import Millipede.Object.ModuleSelect
public import Millipede.Object.ModuleLive

@[expose] public section

/-!
# Selection of a pruned program

A program pruned to the functions that a checked `keep` keeps is selected whenever the program is,
and each function it selects is the function the program selects at the kept number, once every
symbol is renamed into the program's numbering. The pruned program's live sets are the program's
live sets at the kept numbers, because each function's live sets read only the live sets at the
entries of its callees, which it keeps. Its clobber check and its well-formedness check pass for
the same reason, so the backend selects the kept functions with the code it gives them in the whole
program.
-/

namespace Millipede.Mod

open Lin (Instr rank keepOk)
open RegAlloc (LiveSets)

section
variable {P : Lin.Prog} {keep : Nat → Bool}

theorem keepOnly_get {i : Nat} {fn : Lin.Fn} (hf : P.funs[i]? = some fn) (hk : keep i = true) :
    (P.keepOnly keep).funs[rank keep i]? = some (fn.renN (rank keep) fn.name) := by
  simpa [Lin.Prog.keepOnly, Lin.rank] using
    Lin.keepFns_get (keep := keep) (rank keep) P.funs 0 i fn hf (by simpa using hk)

theorem keepOnly_inv {k : Nat} {fn' : Lin.Fn} (h : (P.keepOnly keep).funs[k]? = some fn') :
    ∃ i fn, P.funs[i]? = some fn ∧ keep i = true ∧ rank keep i = k ∧
      fn' = fn.renN (rank keep) fn.name := by
  obtain ⟨i, fn, h1, h2, h3, h4⟩ := Lin.keepFns_onto (rank keep) P.funs 0 k fn' h
  exact ⟨i, fn, h1, by simpa using h2, by simpa [Lin.rank] using h3, h4⟩

theorem keepOnly_length (hk : keepOk P keep = true) : (P.keepOnly keep).main < (P.keepOnly keep).funs.length := by
  obtain ⟨hm, hlt, -⟩ := Lin.keepOk_spec hk
  have := keepOnly_get (List.getElem?_eq_getElem hlt) hm
  exact (List.getElem?_eq_some_iff.1 this).1

/-- A kept callee has its frame and returned words under its new number. -/
theorem keepOnly_shape {g : Nat} (hk : keep g = true) :
    ((P.keepOnly keep).funs[rank keep g]?).map (fun f => (f.frame, f.ret.length)) =
      (P.funs[g]?).map (fun f => (f.frame, f.ret.length)) := by
  cases hf : P.funs[g]? with
  | none =>
    cases h : (P.keepOnly keep).funs[rank keep g]? with
    | none => rfl
    | some f' =>
      obtain ⟨i, fn, h1, h2, h3, -⟩ := keepOnly_inv h
      have hi : i = g := by
        rcases Nat.lt_trichotomy i g with hlt | rfl | hlt
        · exact absurd h3 (Nat.ne_of_lt (Lin.rank_lt hlt h2))
        · rfl
        · exact absurd h3 (Nat.ne_of_gt (Lin.rank_lt hlt hk))
      subst hi; rw [hf] at h1; cases h1
  | some fn => rw [keepOnly_get hf hk]; rfl

theorem keepOnly_retLen {g : Nat} (hk : keep g = true) :
    RegAlloc.retLen (P.keepOnly keep) (rank keep g) = RegAlloc.retLen P g := by
  have := congrArg (fun o => (o.map Prod.snd).getD 0) (keepOnly_shape (P := P) hk)
  simpa [RegAlloc.retLen, Option.map_map, Function.comp_def] using this

theorem keepOnly_frame {g : Nat} (hk : keep g = true) :
    Sel.calleeFrame (P.keepOnly keep) (rank keep g) = Sel.calleeFrame P g := by
  have := congrArg (fun o => (o.map Prod.fst).getD 0) (keepOnly_shape (P := P) hk)
  simpa [Sel.calleeFrame, Option.map_map, Function.comp_def] using this

/-! ## Live sets -/

/-- The pruned program's computed live sets at a kept function's new number are the program's at
its number. -/
theorem compute_keepOnly (hk : keepOk P keep = true) :
    ∀ i, keep i = true → i < P.funs.length →
      (RegAlloc.Live.compute (P.keepOnly keep))[rank keep i]? = (RegAlloc.Live.compute P)[i]? := by
  obtain ⟨-, -, hc⟩ := Lin.keepOk_spec hk
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hki hi
    obtain ⟨fn, hf⟩ : ∃ fn, P.funs[i]? = some fn := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [compute_eq, compute_eq]
    have h1 := liveOwn_at (rl := Lin.natAt (P.keepOnly keep).retLens) #[] _ (keepOnly_get hf hki)
    have h2 := liveOwn_at (rl := Lin.natAt P.retLens) #[] _ hf
    simp only [Array.size_empty, Nat.zero_add] at h1 h2
    rw [h1, h2]
    congr 1
    refine liveRow_ren _ fun g a d hg => ?_
    obtain ⟨hgi, hkg⟩ := hc i fn hki hf g a d hg
    refine ⟨?_, by rw [RegAlloc.natAt_retLens_eq, RegAlloc.natAt_retLens_eq, keepOnly_retLen hkg]⟩
    simp only [Array.getD_eq_getD_getElem?]
    rw [← liveOwn_prefix _ _ (by simpa using Lin.rank_lt hgi hkg), ← liveOwn_prefix _ _ (by simpa using hgi),
      ← compute_eq, ← compute_eq, ih g hgi hkg (by omega)]

theorem liveAt_keepOnly (hk : keepOk P keep = true) {i : Nat} (hki : keep i = true)
    (hi : i < P.funs.length) (pc : Nat) :
    RegAlloc.liveAt (RegAlloc.Live.compute (P.keepOnly keep)) (rank keep i) pc =
      RegAlloc.liveAt (RegAlloc.Live.compute P) i pc := by
  simp only [RegAlloc.liveAt, Array.getD_eq_getD_getElem?, compute_keepOnly hk i hki hi]

/-- The calls of a kept function go to kept functions below it. -/
theorem keep_call (hk : keepOk P keep = true) {i : Nat} {fn : Lin.Fn} (hki : keep i = true)
    (hf : P.funs[i]? = some fn) {g : Nat} {a : List Flat.Operand} {d : Nat}
    (hg : Instr.call g a d ∈ fn.code) : g < i ∧ keep g = true ∧ g < P.funs.length := by
  obtain ⟨hgi, hkg⟩ := (Lin.keepOk_spec hk).2.2 i fn hki hf g a d hg
  exact ⟨hgi, hkg, by have := (List.getElem?_eq_some_iff.1 hf).1; omega⟩

/-- The pruned program passes the well-formedness check when the program does. -/
theorem wfCheck_keepOnly (hk : keepOk P keep = true) (hw : RegAlloc.wfCheck P = true) :
    RegAlloc.wfCheck (P.keepOnly keep) = true := by
  simp only [RegAlloc.wfCheck, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
  refine ⟨keepOnly_length hk, all2_of_get rfl fun k fn' _ h _ => ?_⟩
  obtain ⟨i, fn, hf, hki, rfl, rfl⟩ := keepOnly_inv h
  have := all2_get hw.2 i fn fn hf hf
  simp only [Nat.zero_add, Bool.and_eq_true, List.all_eq_true] at this
  simp only [Nat.zero_add, Bool.and_eq_true, List.all_eq_true, Lin.Fn.renN, List.length_map,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨this.1, fun x hx => ?_⟩
  have hw' := this.2 x hx
  cases x with
  | call g a d =>
    obtain ⟨hgi, hkg, -⟩ := keep_call hk hki hf hx
    simp only [RegAlloc.instrWf, Bool.and_eq_true, decide_eq_true_eq, Lin.Instr.ren] at hw' ⊢
    refine ⟨⟨Lin.rank_lt hgi hkg, hw'.1.2⟩, ?_⟩
    have hs := keepOnly_shape (P := P) hkg
    cases hg : P.funs[g]? with
    | none => rw [hg] at hw'; exact absurd hw'.2 (by simp)
    | some f =>
      rw [hg] at hw' hs
      obtain ⟨f', hf', he⟩ := Option.map_eq_some_iff.1 hs
      simp only [Prod.mk.injEq] at he
      rw [hf']; simpa only [Bool.and_eq_true, decide_eq_true_eq, he.1, he.2] using hw'.2
  | _ => exact hw'

/-- The pruned program's live sets are validated when the program's are. -/
theorem liveOf_keepOnly (hk : keepOk P keep = true)
    (hl : RegAlloc.Live.of P = some (RegAlloc.Live.compute P)) :
    RegAlloc.Live.of (P.keepOnly keep) = some (RegAlloc.Live.compute (P.keepOnly keep)) := by
  simp only [RegAlloc.Live.of, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at hl
  simp only [RegAlloc.Live.of, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
  simp only [RegAlloc.check, Bool.and_eq_true, beq_self_eq_true, true_and] at hl ⊢
  refine ⟨all2_of_get rfl fun k fn' fn2 h h2 => ?_, wfCheck_keepOnly hk hl.2⟩
  obtain rfl : fn2 = fn' := Option.some.inj (h2.symm.trans h)
  obtain ⟨i, fn, hf, hki, rfl, rfl⟩ := keepOnly_inv h
  have hi := (List.getElem?_eq_some_iff.1 hf).1
  have := all2_get hl.1 i fn fn hf hf
  simp only [Nat.zero_add] at this ⊢
  refine RegAlloc.fnOk_ren fn.name fn.name (fun q => ?_) (fun g a d hg => ?_) this
  · simp only [RegAlloc.mapOf_idMaps, liveAt_keepOnly hk hki hi]
  · obtain ⟨-, hkg, hgl⟩ := keep_call hk hki hf hg
    exact ⟨by simp only [RegAlloc.mapOf_idMaps, liveAt_keepOnly hk hkg hgl], keepOnly_retLen hkg⟩

/-- The pruned program passes the clobber check when the program does. -/
theorem clobOk_keepOnly {kill : Instr → Nat → Bool} (hkill : ∀ renumbering ins x, kill (ins.ren renumbering) x = kill ins x)
    (hk : keepOk P keep = true)
    (h : RegAlloc.Live.clobOk kill (some (RegAlloc.Live.compute P)) P = true) :
    RegAlloc.Live.clobOk kill (some (RegAlloc.Live.compute (P.keepOnly keep))) (P.keepOnly keep) =
      true := by
  simp only [RegAlloc.Live.clobOk, ← RegAlloc.Live.defsBy_retLen] at h ⊢
  refine all2_of_get rfl fun k fn' fn2 hf' h2 => ?_
  obtain rfl : fn2 = fn' := Option.some.inj (h2.symm.trans hf')
  obtain ⟨i, fn, hf, hki, rfl, rfl⟩ := keepOnly_inv hf'
  have hi := (List.getElem?_eq_some_iff.1 hf).1
  have := all2_get h i fn fn hf hf
  simp only [Nat.zero_add] at this ⊢
  exact clobFn_ren fn.name (fun q => liveAt_keepOnly hk hki hi q) (hkill _)
    (fun g a d hg => keepOnly_retLen (keep_call hk hki hf hg).2.1) this

/-- What selection reads of a kept function in the pruned program agrees with what it reads of
the function in the program. -/
theorem callAgree_keepOnly (hk : keepOk P keep = true) {i : Nat} {fn : Lin.Fn}
    (hki : keep i = true) (hf : P.funs[i]? = some fn) :
    CallAgree P (P.keepOnly keep) (RegAlloc.Live.compute P) (RegAlloc.Live.compute (P.keepOnly keep))
      i (rank keep i) (rank keep) fn := by
  have hi := (List.getElem?_eq_some_iff.1 hf).1
  refine ⟨hf, ?_, liveAt_keepOnly hk hki hi, fun g a d hg => ?_⟩
  · rw [keepOnly_frame hki]; simp [Sel.calleeFrame, hf]
  · obtain ⟨-, hkg, hgl⟩ := keep_call hk hki hf hg
    exact ⟨keepOnly_shape hkg, liveAt_keepOnly hk hkg hgl 0⟩

end

/-! ## Selection, function by function -/

section
variable {A : Asm.Arch} {D : Sel.Selector A} {P : Lin.Prog}

/-- What `selFns` selected at each position. -/
theorem selFns_get : ∀ {b : Nat} {fs : List Lin.Fn} {fs' : List (Asm.Fn A)}
    {ds' : List (String × List UInt8)}, Sel.selFns D P b fs = .ok (fs', ds') →
      ∀ j fn, fs[j]? = some fn → ∃ r, Sel.selFn D P (b + j) fn = .ok r ∧ fs'[j]? = some r.1 ∧
        ∀ e ∈ r.2, e ∈ ds'
  | _, [], _, _, _, _, _, h => by simp at h
  | b, fn0 :: fs, fs', ds', h, j, fn, hj => by
    simp only [Sel.selFns] at h
    obtain ⟨r, hr, h⟩ := Link.bind_ok h
    obtain ⟨q, hq, h⟩ := Link.bind_ok h
    cases h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
      exact ⟨r, hr, rfl, fun e he => List.mem_append_left _ he⟩
    | succ j =>
      obtain ⟨r', h1, h2, h3⟩ := selFns_get hq j fn (by simpa using hj)
      exact ⟨r', by rw [← h1]; congr 1; omega, by simpa using h2,
        fun e he => List.mem_append_right _ (h3 e he)⟩

theorem selFn_name {i : Nat} {fn : Lin.Fn} {r : Asm.Fn A × List (String × List UInt8)}
    (h : Sel.selFn D P i fn = .ok r) : r.1.name = Sel.fnSym i := by
  simp only [Sel.selFn] at h
  split at h
  · obtain ⟨q, -, h⟩ := Link.bind_ok h
    cases h; rfl
  · cases h

/-- `selFns` succeeds when each function is selected at its position, and each function and
data item it selects comes from one of those selections. -/
theorem selFns_of_get (Q : Nat → Asm.Fn A × List (String × List UInt8) → Prop) :
    ∀ (b : Nat) (fs : List Lin.Fn), (∀ j fn, fs[j]? = some fn →
      ∃ r, Sel.selFn D P (b + j) fn = .ok r ∧ Q (b + j) r) →
      ∃ fs' ds', Sel.selFns D P b fs = .ok (fs', ds') ∧ (∀ f ∈ fs', ∃ k r, Q k r ∧ f = r.1) ∧
        ∀ d ∈ ds', ∃ k r, Q k r ∧ d ∈ r.2
  | _, [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | b, fn :: fs, H => by
    obtain ⟨r, hr, hq⟩ := H 0 fn rfl
    obtain ⟨fs', ds', h, hf, hd⟩ := selFns_of_get Q (b + 1) fs fun j fn hj => by
      obtain ⟨r, h1, h2⟩ := H (j + 1) fn (by simpa using hj)
      exact ⟨r, by rw [← h1]; congr 1; omega, by rw [show b + 1 + j = b + (j + 1) by omega]; exact h2⟩
    refine ⟨r.1 :: fs', r.2 ++ ds', ?_, fun f hf' => ?_, fun d hd' => ?_⟩
    · simp only [Sel.selFns, Nat.add_zero] at hr ⊢; simp [hr, h, bind, Except.bind, pure, Except.pure]
    · rcases List.mem_cons.1 hf' with rfl | hf'
      · exact ⟨b, r, by simpa using hq, rfl⟩
      · exact hf f hf'
    · rcases List.mem_append.1 hd' with hd' | hd'
      · exact ⟨b, r, by simpa using hq, hd'⟩
      · exact hd d hd'

end

/-! ## Renaming symbols back -/

/-- The number below `N` that `keep` keeps and `rank keep` sends to `k`. -/
def unrank (keep : Nat → Bool) (N k : Nat) : Nat :=
  ((List.range N).find? fun i => keep i && rank keep i == k).getD 0

theorem unrank_rank {keep : Nat → Bool} {N i : Nat} (hk : keep i = true) (hi : i < N) :
    unrank keep N (rank keep i) = i := by
  simp only [unrank]
  have hex : (List.range N).find? (fun j => keep j && rank keep j == rank keep i) ≠ none := by
    rw [ne_eq, List.find?_eq_none]; intro h
    exact absurd (h i (List.mem_range.2 hi)) (by simp [hk])
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hex
  rw [hj]
  have hp := List.find?_some hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rcases Nat.lt_trichotomy j i with hlt | rfl | hlt
  · exact absurd hp.2 (Nat.ne_of_lt (Lin.rank_lt hlt hp.1))
  · rfl
  · exact absurd hp.2 (Nat.ne_of_gt (Lin.rank_lt hlt hk))

/-- The symbol of the pruned program's selection named in the program's numbering. -/
def unrankSym (keep : Nat → Bool) (N : Nat) (str : String) : String :=
  match fnNum? str with
  | some k => Sel.fnSym (unrank keep N k)
  | none =>
    match dataNum? str with
    | some (k, pc) => Sel.dataSym (unrank keep N k) pc
    | none => str

theorem unrankSym_fn {keep : Nat → Bool} {N i : Nat} (hk : keep i = true) (hi : i < N) :
    unrankSym keep N (Sel.fnSym (rank keep i)) = Sel.fnSym i := by
  simp [unrankSym, unrank_rank hk hi]

theorem unrankSym_data {keep : Nat → Bool} {N i : Nat} (hk : keep i = true) (hi : i < N) (pc : Nat) :
    unrankSym keep N (Sel.dataSym (rank keep i) pc) = Sel.dataSym i pc := by
  simp [unrankSym, unrank_rank hk hi]

@[simp] theorem unrankSym_mem (keep : Nat → Bool) (N : Nat) : unrankSym keep N Sel.memSym = Sel.memSym := by
  simp [unrankSym]

/-! ## The selection of the pruned program -/

/-- What the selection of the pruned program `P.keepOnly keep` gives, against the selection `A` of
`P`: its entry, its regions, and for each function and data item, a function `A` selects at a
kept number that is the same after renaming the symbols by `symRen` and `symRen'`. -/
structure KeptSel {Ar : Asm.Arch} (ren : (String → String) → Ar.SInstr → Ar.SInstr)
    (keep : Nat → Bool) (P : Lin.Prog) (A A' : Asm.Prog Ar) (symRen symRen' : String → String) : Prop where
  main : A'.main = rank keep P.main
  bss : A'.bss = A.bss
  funs : ∀ f ∈ A'.funs, ∃ i g, keep i = true ∧ i < P.funs.length ∧ A.funs[i]? = some g ∧
    g.name = Sel.fnSym i ∧ renFn ren symRen' f = renFn ren symRen g
  data : ∀ d ∈ A'.data, ∃ e ∈ A.data, (symRen' d.1, d.2) = (symRen e.1, e.2)

/-- The renamings agree on the symbols of kept functions. -/
def SymAgree (keep : Nat → Bool) (N : Nat) (symRen symRen' : String → String) : Prop :=
  (∀ i, keep i = true → i < N → symRen' (Sel.fnSym (rank keep i)) = symRen (Sel.fnSym i) ∧
    ∀ pc, symRen' (Sel.dataSym (rank keep i) pc) = symRen (Sel.dataSym i pc)) ∧ symRen' Sel.memSym = symRen Sel.memSym

theorem symAgree_unrank (keep : Nat → Bool) (N : Nat) (symRen : String → String) :
    SymAgree keep N symRen (symRen ∘ unrankSym keep N) :=
  ⟨fun _ hk hi => ⟨by simp [unrankSym_fn hk hi], fun pc => by simp [unrankSym_data hk hi]⟩,
    by simp⟩

/-- The selection of the pruned program, from the selection of each kept function. -/
theorem sel_keepOnly {Ar : Asm.Arch} {D D' : Sel.Selector Ar} {ren : (String → String) → Ar.SInstr → Ar.SInstr}
    {P : Lin.Prog} {keep : Nat → Bool} {A : Asm.Prog Ar} {symRen symRen' : String → String}
    (hk : keepOk P keep = true) (hA : Sel.select D P = .ok A) (hxD : D.extraFns = [])
    (hxD' : D'.extraFns = []) (hxB : D'.extraBss = D.extraBss)
    (hfn : ∀ i fn r, keep i = true → P.funs[i]? = some fn → Sel.selFn D P i fn = .ok r →
      ∃ r', Sel.selFn D' (P.keepOnly keep) (rank keep i) (fn.renN (rank keep) fn.name) = .ok r' ∧
        renS ren symRen' r' = renS ren symRen r) :
    ∃ A', Sel.select D' (P.keepOnly keep) = .ok A' ∧ KeptSel ren keep P A A' symRen symRen' := by
  simp only [Sel.select] at hA
  split at hA
  · obtain ⟨q, hq, hA⟩ := Link.bind_ok hA
    cases hA
    obtain ⟨fs', ds', h, hf, hd⟩ := selFns_of_get (D := D') (P := P.keepOnly keep)
      (fun _ r' => ∃ i g r, keep i = true ∧ i < P.funs.length ∧ q.1[i]? = some g ∧ r.1 = g ∧
        g.name = Sel.fnSym i ∧
        (∀ e ∈ r.2, e ∈ q.2) ∧ renS ren symRen' r' = renS ren symRen r) 0 _ fun k fn' hk' => by
      obtain ⟨i, fn, hf, hki, rfl, rfl⟩ := keepOnly_inv hk'
      obtain ⟨r, hr, hg, hrd⟩ := selFns_get hq i fn hf
      rw [Nat.zero_add] at hr
      obtain ⟨r', h1, h2⟩ := hfn i fn r hki hf hr
      exact ⟨r', by rw [Nat.zero_add]; exact h1, i, r.1, r, hki, (List.getElem?_eq_some_iff.1 hf).1, hg,
        rfl, selFn_name hr, hrd, h2⟩
    refine ⟨⟨fs', ds', rank keep P.main, (Sel.memSym, P.mem) :: D.extraBss⟩, ?_,
      ⟨rfl, rfl, fun f hf' => ?_, fun d hd' => ?_⟩⟩
    · simp only [Sel.select, keepOnly_length hk, ↓reduceIte]; rw [h]
      simp [bind, Except.bind, pure, Except.pure, hxD', hxB]
      refine ⟨?_, ?_⟩ <;> rfl
    · obtain ⟨k, r', ⟨i, g, r, hki, hil, hg, rfl, hn, -, he⟩, rfl⟩ := hf f hf'
      simp only [renS, Prod.mk.injEq] at he
      exact ⟨i, r.1, hki, hil, by simpa [hxD] using hg, hn, he.1⟩
    · obtain ⟨k, r', ⟨i, g, r, hki, -, hg, rfl, -, hrd, he⟩, hdm⟩ := hd d hd'
      simp only [renS, Prod.mk.injEq] at he
      have : (symRen' d.1, d.2) ∈ r.2.map fun e => (symRen e.1, e.2) := by
        rw [← he.2]; exact List.mem_map_of_mem (f := fun e => (symRen' e.1, e.2)) hdm
      obtain ⟨e, he', hee⟩ := List.mem_map.1 this
      exact ⟨e, hrd e he', hee.symm⟩
  · cases hA

/-- The check of the standard convention's arguments passes on the pruned program when it passes
on the program, because a kept function keeps its live sets and its callees. -/
theorem entryArgs_keepOnly {k n : Nat} {P : Lin.Prog} {keep : Nat → Bool} (hk : keepOk P keep = true)
    (h : (RegAlloc.Live.entryIn k n (some (RegAlloc.Live.compute P)) &&
      RegAlloc.Live.argsOk (some (RegAlloc.Live.compute P)) P) = true) :
    (RegAlloc.Live.entryIn k n (some (RegAlloc.Live.compute (P.keepOnly keep))) &&
      RegAlloc.Live.argsOk (some (RegAlloc.Live.compute (P.keepOnly keep))) (P.keepOnly keep)) = true := by
  simp only [RegAlloc.Live.entryIn, RegAlloc.Live.argsOk, Bool.and_eq_true] at h ⊢
  refine ⟨?_, ?_⟩
  · simp only [RegAlloc.Live.entryOk, Array.all_eq_true] at h ⊢
    intro j hj
    have hj' : j < (P.keepOnly keep).funs.length := by
      rw [compute_eq, liveOwn_size] at hj; simpa using hj
    obtain ⟨fn', hf'⟩ : ∃ f, (P.keepOnly keep).funs[j]? = some f := ⟨_, List.getElem?_eq_getElem hj'⟩
    obtain ⟨i, fn, hf, hki, rfl, -⟩ := keepOnly_inv hf'
    have hi := (List.getElem?_eq_some_iff.1 hf).1
    have e := compute_keepOnly hk i hki hi
    have hi2 : i < (RegAlloc.Live.compute P).size := by rw [compute_eq, liveOwn_size]; simpa using hi
    rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hi2, Option.some.injEq] at e
    rw [e]; exact h.1 i hi2
  · simp only [List.all_eq_true] at h ⊢
    intro fn' hfn' ins hins
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hfn'
    obtain ⟨i, fn, hf, hki, rfl, rfl⟩ := keepOnly_inv hj
    simp only [Lin.Fn.renN, List.mem_map] at hins
    obtain ⟨x, hx, rfl⟩ := hins
    have := h.2 fn (List.mem_of_getElem? hf) x hx
    cases x with
    | call g a d =>
      obtain ⟨-, hkg, hgl⟩ := keep_call hk hki hf hx
      simpa [Lin.Instr.ren, liveAt_keepOnly hk hkg hgl 0] using this
    | _ => rfl

theorem abiArgs_keepOnly {k c : Nat} {P : Lin.Prog} {keep : Nat → Bool} (hk : keepOk P keep = true)
    (h : X64.abiArgs k c (some (RegAlloc.Live.compute P)) P = true) :
    X64.abiArgs k c (some (RegAlloc.Live.compute (P.keepOnly keep))) (P.keepOnly keep) = true :=
  entryArgs_keepOnly hk h

theorem a64_abiArgs_keepOnly {k c : Nat} {P : Lin.Prog} {keep : Nat → Bool} (hk : keepOk P keep = true)
    (h : RegAlloc.A64Reg.abiArgs k c (some (RegAlloc.Live.compute P)) P = true) :
    RegAlloc.A64Reg.abiArgs k c (some (RegAlloc.Live.compute (P.keepOnly keep))) (P.keepOnly keep) = true :=
  entryArgs_keepOnly hk h

/-- Every function of the pruned program has code when every function of the program has. -/
theorem code_keepOnly {P : Lin.Prog} {keep : Nat → Bool} (h : ¬(P.funs.any (·.code.isEmpty) = true)) :
    ¬((P.keepOnly keep).funs.any (·.code.isEmpty) = true) := by
  simp only [List.any_eq_true, not_exists, not_and] at h ⊢
  intro fn' hf'
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hf'
  obtain ⟨i, fn, h1, -, -, rfl⟩ := keepOnly_inv hk
  simpa [Lin.Fn.renN] using h fn (List.mem_of_getElem? h1)

/-- On x64, the pruned program is selected when the program is, and each function and data item
it selects is one the program selects at a kept number, after renaming symbols. -/
theorem x64_select_keepOnly {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {keep : Nat → Bool}
    {A : Asm.Prog X64.arch} {symRen symRen' : String → String} (hk : keepOk P keep = true)
    (hl : RegAlloc.Live.of P = some (RegAlloc.Live.compute P))
    (hρ : SymAgree keep P.funs.length symRen symRen') (hA : X64.select k c P mb = .ok A) :
    ∃ A', X64.select k c (P.keepOnly keep) mb = .ok A' ∧ KeptSel X64.SI.ren keep P A A' symRen symRen' := by
  have hl' := liveOf_keepOnly hk hl
  have hsel : Sel.select (X64.selector k c mb (some (RegAlloc.Live.compute P)) (P := P)) P = .ok A := by
    have h := hA
    unfold X64.select at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h
    · rw [hl] at h; exact h
    · cases h
  obtain ⟨A', h, H⟩ := sel_keepOnly (D' := X64.selector k c mb (some (RegAlloc.Live.compute
    (P.keepOnly keep))) (P := P.keepOnly keep)) (ren := X64.SI.ren) (symRen := symRen) (symRen' := symRen') hk hsel rfl rfl rfl
    fun i fn r hki hf hr => by
      have hi := (List.getElem?_eq_some_iff.1 hf).1
      have Hc := callAgree_keepOnly hk hki hf
      refine selFn_ren fn.name (fun pc x hx => ?_) ?_ rfl (hρ.1 i hki hi).1 hr
      · have := x64_selInstr_ren k c mb Hc fn.name hx pc (symRen := symRen) (symRen' := symRen')
          (fun g a d hg => (hρ.1 g (keep_call hk hki hf hg).2.1 (keep_call hk hki hf hg).2.2).1)
          ((hρ.1 i hki hi).2 pc) (fun _ => hρ.2)
        rw [X64.selInstrArr_eq k c mb _ hf] at this
        exact this
      · simp only [X64.selector, Hc.abiSaveList_eq, abiW_renN]
        split <;> split <;> simp_all [X64.calls, X64.abiEntry, X64.SI.ren, Lin.Fn.renN]
  refine ⟨A', ?_, H⟩
  unfold X64.select at hA ⊢
  split at hA
  · cases hA
  rename_i hm
  simp only [hm, ↓reduceIte, hl']
  split at hA
  · cases hA
  rename_i hcode
  simp only [code_keepOnly hcode, Bool.false_eq_true, ↓reduceIte]
  split at hA
  · cases hA
  rename_i hab
  rw [if_neg fun ⟨h1, h2⟩ => hab ⟨h1, by
    cases hb : X64.abiArgs k c (RegAlloc.Live.of P) P
    · rfl
    · rw [hl] at hb; rw [abiArgs_keepOnly hk hb] at h2; cases h2⟩]
  split at hA
  · rename_i hc
    rw [ite_eq_left (hc.imp id fun h => ?_)]
    · exact h
    rw [hl] at h
    exact clobOk_keepOnly (fun renumbering ins x => by cases ins <;> rfl) hk h
  · cases hA

/-- No frame of the pruned program is far when none of the program's is. -/
theorem farProg_keepOnly {P : Lin.Prog} {keep : Nat → Bool} (hfar : A64.farProg P = false) :
    A64.farProg (P.keepOnly keep) = false := by
  simp only [A64.farProg, List.any_eq_false, decide_eq_true_eq, Nat.not_lt] at hfar ⊢
  intro f hf
  obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.1 hf
  obtain ⟨i, fn, hfi, -, -, rfl⟩ := keepOnly_inv hk'
  exact hfar fn (List.mem_of_getElem? hfi)

/-- On arm64, the pruned program is selected when the program is and none of its frames is far,
and each function and data item it selects is one the program selects at a kept number, after
renaming symbols. -/
theorem a64_select_keepOnly {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {keep : Nat → Bool}
    {A : Asm.Prog A64.arch} {symRen symRen' : String → String} (hk : keepOk P keep = true)
    (hl : RegAlloc.Live.of P = some (RegAlloc.Live.compute P)) (hfar : A64.farProg P = false)
    (hρ : SymAgree keep P.funs.length symRen symRen') (hA : RegAlloc.A64Reg.select k c P mb = .ok A) :
    ∃ A', RegAlloc.A64Reg.select k c (P.keepOnly keep) mb = .ok A' ∧
      KeptSel Asm.WSI.ren keep P A A' symRen symRen' := by
  have hl' := liveOf_keepOnly hk hl
  have hfar' : A64.farProg (P.keepOnly keep) = false := farProg_keepOnly hfar
  have hsel : Sel.select (RegAlloc.A64Reg.selector k c mb (some (RegAlloc.Live.compute P)) (P := P)) P =
      .ok A := by
    have h := hA
    unfold RegAlloc.A64Reg.select at h
    split at h; · cases h
    split at h
    · rw [hl] at h; exact h
    · cases h
  obtain ⟨A', h, H⟩ := sel_keepOnly (D' := RegAlloc.A64Reg.selector k c mb (some (RegAlloc.Live.compute
    (P.keepOnly keep))) (P := P.keepOnly keep)) (ren := Asm.WSI.ren) (symRen := symRen) (symRen' := symRen') hk hsel rfl rfl rfl
    fun i fn r hki hf hr => by
      have hi := (List.getElem?_eq_some_iff.1 hf).1
      have Hc := callAgree_keepOnly hk hki hf
      refine selFn_ren fn.name (fun pc x hx => ?_) ?_ rfl (hρ.1 i hki hi).1 hr
      · have := a64_selInstr_ren k c mb Hc hfar' fn.name hx pc (symRen := symRen) (symRen' := symRen')
          (fun g a d hg => (hρ.1 g (keep_call hk hki hf hg).2.1 (keep_call hk hki hf hg).2.2).1)
          ((hρ.1 i hki hi).2 pc) (fun _ => hρ.2)
        have e := RegAlloc.A64Reg.selInstrArr_eq k c mb (some (RegAlloc.Live.compute P)) hf pc x
        rw [hfar] at e
        rw [e] at this
        exact this
      · simp only [RegAlloc.A64Reg.selector, Hc.abiSaveList_eq, RegAlloc.A64Reg.abiEntry, leafRa_renN]
        exact a64_entry_ren _ _ _
  refine ⟨A', ?_, H⟩
  unfold RegAlloc.A64Reg.select at hA ⊢
  simp only [hl']
  split at hA
  · cases hA
  rename_i hab
  rw [if_neg fun ⟨h1, h2⟩ => hab ⟨h1, by
    cases hb : RegAlloc.A64Reg.abiArgs k c (RegAlloc.Live.of P) P
    · rfl
    · rw [hl] at hb; rw [a64_abiArgs_keepOnly hk hb] at h2; cases h2⟩]
  split at hA
  · rename_i hc
    rw [ite_eq_left (hc.imp id fun h => ?_)]
    · exact h
    rw [hl] at h
    exact clobOk_keepOnly (fun renumbering ins x => by cases ins <;> rfl) hk h
  · cases hA

/-! ## The budget of the pruned program -/

section
variable {P : Lin.Prog} {keep : Nat → Bool}

/-- The budget check of a kept function carries over to its copy in the pruned program, under the
potential renumbered by `unrank`, when each of its instructions counts alike in both. -/
theorem codeOk_keepOnly {ins ins' : Sel.InsCount} {costModel : CostModel} {N : Sel.Cert}
    (hk : keepOk P keep = true) {i : Nat} {fn : Lin.Fn} (hki : keep i = true)
    (hf : P.funs[i]? = some fn)
    (hins : ∀ pc x, x ∈ fn.code →
      ins' (rank keep i) pc (fn.renN (rank keep) fn.name) (x.ren (rank keep)) = ins i pc fn x) :
    ∀ (code : List Instr) (pc : Nat), (∀ x ∈ code, x ∈ fn.code) →
      Sel.codeOk ins (RegAlloc.retLen P) costModel N i fn pc code = true →
      Sel.codeOk ins' (RegAlloc.retLen (P.keepOnly keep)) costModel
        (fun k => N (unrank keep P.funs.length k)) (rank keep i) (fn.renN (rank keep) fn.name) pc
        (code.map (Instr.ren (rank keep))) = true := by
  have hi := (List.getElem?_eq_some_iff.1 hf).1
  have hN : ∀ g, keep g = true → g < P.funs.length →
      N (unrank keep P.funs.length (rank keep g)) = N g := fun g hg hl => by rw [unrank_rank hg hl]
  intro code
  induction code with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro pc hsub h
    simp only [Sel.codeOk, Bool.and_eq_true, List.map_cons] at h ⊢
    refine ⟨?_, ih (pc + 1) (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) h.2⟩
    have hx := hsub x List.mem_cons_self
    rw [hN i hki hi]
    refine (congrArg (fun b => b = true) ?_).mpr h.1
    have e := hins pc x hx
    cases N i pc with
    | none => rfl
    | some v =>
      simp only
      cases x with
      | call g a d =>
        obtain ⟨-, hkg, hgl⟩ := keep_call hk hki hf hx
        simp only [Lin.Instr.ren] at e
        simp only [Sel.instrOk, Lin.Instr.ren, hN g hkg hgl, hN i hki hi, keepOnly_retLen hkg, e]
      | ret => simp only [Lin.Instr.ren] at e; simp only [Sel.instrOk, Lin.Instr.ren, e]; rfl
      | jz o l =>
        simp only [Lin.Instr.ren] at e
        cases o <;> simp only [Sel.instrOk, Sel.succOk, Lin.Instr.ren, hN i hki hi, e]
      | _ =>
        simp only [Lin.Instr.ren] at e
        simp only [Sel.instrOk, Sel.succOk, Lin.Instr.ren, hN i hki hi, e]

/-- The budget check of the pruned program passes under the potential renumbered by `unrank`,
when the program's passes and the counts agree on kept functions. -/
theorem budgetOk_keepOnly {C C' : Sel.Counts} {costModel : CostModel} {N : Sel.Cert}
    (hk : keepOk P keep = true) (hent : C'.entry (P.keepOnly keep) = C.entry P)
    (hins : ∀ i fn, keep i = true → P.funs[i]? = some fn → ∀ pc x, x ∈ fn.code →
      C'.ins (P.keepOnly keep) (rank keep i) pc (fn.renN (rank keep) fn.name) (x.ren (rank keep)) =
        C.ins P i pc fn x)
    (h : Sel.budgetOk C costModel P N = true) :
    Sel.budgetOk C' costModel (P.keepOnly keep) (fun k => N (unrank keep P.funs.length k)) = true := by
  obtain ⟨hm, hml, -⟩ := Lin.keepOk_spec hk
  simp only [Sel.budgetOk, Bool.and_eq_true] at h ⊢
  refine ⟨?_, funsOk_of_codeOk 0 _ fun k fn' hk' => ?_⟩
  · rw [hent, show (P.keepOnly keep).main = rank keep P.main from rfl, unrank_rank hm hml]
    exact h.1
  · obtain ⟨i, fn, hf, hki, rfl, rfl⟩ := keepOnly_inv hk'
    have := codeOk_of_funsOk 0 _ h.2 i fn hf
    rw [Nat.zero_add] at this ⊢
    exact codeOk_keepOnly hk hki hf (hins i fn hki hf) fn.code 0 (fun _ h => h) this

/-- On x64, the budget check of the pruned program passes when the program's does. -/
theorem x64_budget_keepOnly {k c : Nat} {mb : Sel.Flags} {N : Sel.Cert}
    (hk : keepOk P keep = true)
    (hl : RegAlloc.Live.of P = some (RegAlloc.Live.compute P))
    (h : Sel.budgetOk (X64.counts k c mb (RegAlloc.Live.of P)) X64.costModel P N = true) :
    Sel.budgetOk (X64.counts k c mb (RegAlloc.Live.of (P.keepOnly keep))) X64.costModel (P.keepOnly keep)
      (fun g => N (unrank keep P.funs.length g)) = true := by
  rw [liveOf_keepOnly hk hl]
  rw [hl] at h
  have hent : (X64.counts k c mb (some (RegAlloc.Live.compute (P.keepOnly keep)))).entry
      (P.keepOnly keep) = (X64.counts k c mb (some (RegAlloc.Live.compute P))).entry P := by
    obtain ⟨hm, hml, -⟩ := Lin.keepOk_spec hk
    obtain ⟨fn, hf⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    simp only [X64.counts, show (P.keepOnly keep).main = rank keep P.main from rfl,
      keepOnly_get hf hm, hf, Option.map_some, Option.getD_some,
      (callAgree_keepOnly hk hm hf).abiSaveList_eq, abiW_renN]
  refine budgetOk_keepOnly hk hent (fun i fn hki hf pc x hx => ?_) h
  have := x64_instrs_ren k c mb (callAgree_keepOnly hk hki hf) fn.name hx pc
  simp only [X64.counts]
  rw [this]
  have := X64.instrsArr_agree k c mb (some (RegAlloc.Live.compute P)) P i fn hf pc x
  simpa using this

/-- On arm64, the budget check of the pruned program passes when the program's does and none of
its frames is far. -/
theorem a64_budget_keepOnly {k c : Nat} {mb : Sel.Flags} {N : Sel.Cert} (hk : keepOk P keep = true)
    (hl : RegAlloc.Live.of P = some (RegAlloc.Live.compute P)) (hfar : A64.farProg P = false)
    (h : Sel.budgetOk (RegAlloc.A64Reg.counts k c mb (RegAlloc.Live.of P)) A64.costModel P N = true) :
    Sel.budgetOk (RegAlloc.A64Reg.counts k c mb (RegAlloc.Live.of (P.keepOnly keep))) A64.costModel
      (P.keepOnly keep) (fun g => N (unrank keep P.funs.length g)) = true := by
  have hfar' : A64.farProg (P.keepOnly keep) = false := farProg_keepOnly hfar
  rw [liveOf_keepOnly hk hl]
  rw [hl] at h
  obtain ⟨hm, -, -⟩ := Lin.keepOk_spec hk
  refine budgetOk_keepOnly hk ?_ (fun i fn hki hf pc x hx => ?_) h
  · obtain ⟨-, hml, -⟩ := Lin.keepOk_spec hk
    obtain ⟨fn, hf⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    simp only [RegAlloc.A64Reg.counts]
    rw [show (P.keepOnly keep).main = rank keep P.main from rfl, keepOnly_frame hm]
    simp only [keepOnly_get hf hm, hf, Option.map_some, Option.getD_some,
      (callAgree_keepOnly hk hm hf).abiSaveList_eq, Sel.calleeFn_eq (keepOnly_get hf hm),
      Sel.calleeFn_eq hf, leafRa_renN]
  have := a64_instrs_ren k c mb (callAgree_keepOnly hk hki hf) hfar' fn.name hx pc
  simp only [RegAlloc.A64Reg.counts]
  rw [this]
  have := RegAlloc.A64Reg.instrsArr_agree k c mb (some (RegAlloc.Live.compute P)) P i fn hf pc x
  rw [hfar] at this
  simpa using this

end

end Millipede.Mod
