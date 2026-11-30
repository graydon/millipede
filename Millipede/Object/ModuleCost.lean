module

public import Millipede.Object.ModuleSel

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

theorem expsOf_pot {base : Nat} {own : List Lin.Fn} {mems : List Nat} {ps : Passes} {N : Sel.Cert} {j : Nat}
    {sg : Sig} (h : (expsOf base own mems ps N)[j]? = some sg) :
    sg.pot = (N (base + j) 0).map (sigPot sg.rets) := by
  simp only [expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  simp

/-- The bound that an exported signature records for its function's entry is the rounded potential
of the function in its module. -/
theorem Run.sig_pot (R : Run T o srcs outs pss) {G : Nat} {sg : Sig}
    (h : (outs.flatMap (·.exports))[G]? = some sg) :
    ∃ m s ps j, srcs[m]? = some s ∧ pss[m]? = some ps ∧ j < s.len ∧
      G = offAt Src.len srcs m + j ∧
      sg.pot = (ps.pot.get (s.imports.length + j) 0).map (sigPot sg.rets) := by
  obtain ⟨m, out, j, ho, hj, rfl, he⟩ := getElem?_flatMap_inv (·.exports) (·.exports.length) outs
    (fun _ _ => rfl) G sg h
  obtain ⟨s, hs⟩ : ∃ s, srcs[m]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [← R.hOuts.length]; exact (List.getElem?_eq_some_iff.1 ho).1)⟩
  obtain ⟨ps, hp⟩ : ∃ ps, pss[m]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.pss_len]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  have M := R.run m s out ps hs ho hp
  rw [M.exports] at he
  exact ⟨m, s, ps, j, hs, hp, by rw [← R.hOuts.len hs ho]; exact hj, by rw [R.hOuts.off_eq],
    by rw [expsOf_pot he, M.base]⟩

/-- The potentials of a module cover its imports and its own functions. -/
theorem PassFacts.pot_size {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn}
    {ps : Passes} (F : PassFacts T o sigs base own ps) : ps.pot.size = base + own.length := by
  rw [F.pot, potOf, (potIter_rows _ _ _ _).1, ← F.lengths.2.2.1]
  simp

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

/-- The certificate of the program the modules make together: the modules' potentials. -/
def potG (srcs : List Src) (pss : List Passes) : Sel.Cert := Sel.Table.get (rowsG srcs pss (·.pot))

theorem Run.pot_rows (R : Run T o srcs outs pss) {m : Nat} {s : Src} {ps : Passes}
    (hs : srcs[m]? = some s) (hp : pss[m]? = some ps) {j : Nat} (hj : j < s.len) (pc : Nat) :
    potG srcs pss (offAt Src.len srcs m + j) pc = ps.pot.get (s.imports.length + j) pc := by
  simp only [potG, Sel.Table.get]
  rw [rowsG_get R.pss_len (fun m s ps hs hp => ?_) hs hp hj]
  obtain ⟨out, -, M, F⟩ := R.ps_at hs hp
  rw [F.pot_size, M.base]; rfl

/-- The view of a module after allocation, with the frames of its imports after allocation. -/
abbrev viewP (out : Out) (ps : Passes) : Lin.Prog :=
  view out.imports.length (stubAt (out.imports.toArray[·]?) (·.frame)) ps.p

/-- Function `j` of a module after allocation and its renamed copy in the allocated program the
modules make together agree on what selection and the instruction counts read. -/
theorem Run.callAgree (R : Run T o srcs outs pss) (Q0 : Lin.Prog) {m : Nat} {s : Src} {out : Out}
    {ps : Passes} (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps)
    {j : Nat} {fp : Lin.Fn} (hf : ps.p[j]? = some fp) :
    CallAgree (viewP out ps) { Q0 with funs := funsP srcs pss } ps.lv (liveP srcs pss)
      (out.imports.length + j) (offAt Src.len srcs m + j) (atM srcs m s) fp := by
  obtain ⟨out', ho', M, F⟩ := R.ps_at hs hp
  rw [ho] at ho'; cases ho'
  have hj : j < s.len := by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths.2.2.1; simp only [Src.len]; omega
  obtain ⟨n, hn⟩ : ∃ n, (s.lin.map (·.name))[j]? = some n :=
    ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hj)⟩
  have hglob : (funsP srcs pss)[offAt Src.len srcs m + j]? = some (fp.renN (atM srcs m s) n) := by
    rw [glob_get R.pss_len R.lens_p hs hp hj, renBlock_get, hf]; simp [hn]
  refine ⟨by
    rw [viewP, view_get]
    simpa only [Nat.not_lt.2 (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left] using hf, ?_, fun pc => ?_,
    fun g a d hc => ?_⟩
  · simp [Sel.calleeFrame, hglob, Lin.Fn.renN]
  · simp only [RegAlloc.liveAt, Array.getD_eq_getD_getElem?]
    rw [R.live_rows _ m s ps j hs hp hj rfl, M.base]
  · have hw := F.wf_p hf
    have hg := wfFn_call hw hc
    obtain ⟨f, hf'⟩ := wfFn_get_some hw hc
    rw [List.getElem?_toArray] at hf'
    obtain ⟨f', h1, h2, h3⟩ := R.callee R.lens_p (R.fit_p R.lens_p) hs ho hp hj g f hg hf'
    refine ⟨?_, R.live_entry hs hp (by rw [M.base] at hg; omega)⟩
    simp [h1, h2, h3, hf']

/-- Every function of the allocated program the modules make together passes its local budget
check with the modules' potentials, at counts that agree with each module's counts on the
renamed instructions of its functions. -/
theorem Run.funsOk (R : Run T o srcs outs pss) (Q0 : Lin.Prog) (ins' : Sel.InsCount)
    (hins : ∀ (V : Lin.Prog) (lv : LiveSets) (i i' : Nat) (renumbering : Nat → Nat) (fn : Lin.Fn),
      CallAgree V { Q0 with funs := funsP srcs pss } lv (liveP srcs pss) i i' renumbering fn →
      ∀ (n : String) (x : Instr) (pc : Nat), x ∈ fn.code →
      ins' i' pc (fn.renN renumbering n) (x.ren renumbering) =
        T.insFast (some lv) (Sel.ticksOf V) V.frames V.retLens V i pc fn x) :
    Sel.funsOk ins' (RegAlloc.retLen { Q0 with funs := funsP srcs pss }) T.costModel (potG srcs pss) 0
      (funsP srcs pss) = true := by
  refine funsOk_of_codeOk 0 _ fun G f hG => ?_
  rw [Nat.zero_add]
  obtain ⟨m, s, ps, j, hs, hp, hj, rfl, hb⟩ := glob_inv R.pss_len R.lens_p hG
  rw [renBlock_get] at hb
  obtain ⟨fp, hfp, hb⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  have hc := codeOk_of_funsOk _ _ (emit_budget M.emit).1 j fp hfp
  refine codeOk_ren (renumbering := atM srcs m s) (n := n) (i' := offAt Src.len srcs m + j)
    ⟨fun pc x hx => hins _ _ _ _ _ _ (R.callAgree Q0 hs ho hp hfp) n x pc hx,
      fun pc => by rw [R.pot_rows hs hp hj, M.base], fun g a d hcl => ?_⟩ fp.code 0 (fun _ h => h) hc
  have hw := F.wf_p hfp
  have hg := wfFn_call hw hcl
  obtain ⟨f, hf⟩ := wfFn_get_some hw hcl
  rw [List.getElem?_toArray] at hf
  refine ⟨by rw [← RegAlloc.natAt_retLens_eq]; exact R.ret_p hs ho hp hj hg hf, fun e he => ?_⟩
  by_cases hb : g < s.imports.length
  · obtain ⟨sg, hsg⟩ : ∃ sg, out.imports[g]? = some sg :=
      ⟨_, List.getElem?_eq_getElem (by rw [M.base]; exact hb)⟩
    rw [F.pot_import (by rw [M.base]; exact hb) (by simpa using hsg)] at he
    obtain ⟨-, hG⟩ := R.imports m s out g sg hs ho hsg
    obtain ⟨m', s', ps', j', hs', hp', hj', hG', hpot⟩ := R.sig_pot hG
    rw [hG', R.pot_rows hs' hp' hj']
    rw [he] at hpot
    cases h' : ps'.pot.get (s'.imports.length + j') 0 with
    | none => rw [h'] at hpot; cases hpot
    | some e' =>
      rw [h'] at hpot
      exact ⟨e', rfl, by simp only [Option.map_some, Option.some.injEq] at hpot; rw [hpot]; exact le_sigPot _ e'⟩
  · rw [M.base] at hg
    rw [atM_ge (by omega), R.pot_rows hs hp (by omega),
      show s.imports.length + (g - s.imports.length) = g by omega]
    exact ⟨e, he, Int.le_refl e⟩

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

/-- The entry of the allocated program the modules make together fits in potential 0 with the
modules' potentials, when the module that holds the entry comes last and the counts of the entry
depend only on the entry's frame. -/
theorem Run.entryOk (R : Run T o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main + 1 = (funsP srcs pss).length) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) (e' : Nat)
    (hent : ∀ (V : Lin.Prog) (lv : LiveSets) (renumbering : Nat → Nat) (fn : Lin.Fn) (n : String),
      CallAgree V { Q0 with funs := funsP srcs pss } lv (liveP srcs pss) V.main Q0.main renumbering fn →
      (funsP srcs pss)[Q0.main]? = some (fn.renN renumbering n) →
      (T.counts (some lv)).entry V = e') :
    ∃ v, potG srcs pss Q0.main 0 = some v ∧ (e' : Int) + v ≤ 0 := by
  have hs : srcs[srcs.length - 1]? = some s := by rw [← List.getLast?_eq_getElem?]; exact hlast
  obtain ⟨out, ps, ho, hp, M, F⟩ := R.at hs
  obtain ⟨v, hv, hle⟩ := (emit_budget M.emit).2 ht
  have hl := F.lengths.2.2.1
  have hlen : 0 < s.len := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
    simp [Src.len, Src.lin, ht]
  have hn : srcs.length - 1 + 1 = srcs.length := by
    have := (List.getElem?_eq_some_iff.1 hs).1; omega
  have hoff := offAt_succ Src.len hs
  rw [hn, ← glob_length_eq R.pss_len R.lens_p, ← hmain] at hoff
  have hQ : Q0.main = offAt Src.len srcs (srcs.length - 1) + (s.len - 1) := by omega
  have hV : (viewP out ps).main = out.imports.length + (s.len - 1) := by
    simp only [Src.len] at hlen; simp only [viewP, view, hl, Src.len]; omega
  refine ⟨v, ?_, ?_⟩
  · rw [hQ, R.pot_rows hs hp (by omega), ← M.base, ← hV]; exact hv
  · obtain ⟨fp, hfp⟩ : ∃ fp, ps.p[s.len - 1]? = some fp :=
      ⟨_, List.getElem?_eq_getElem (by simp only [Src.len] at hlen ⊢; omega)⟩
    have H := R.callAgree Q0 hs ho hp hfp
    rw [← hV, ← hQ] at H
    have hj : s.len - 1 < s.len := by omega
    obtain ⟨n, hn⟩ : ∃ n, (s.lin.map (·.name))[s.len - 1]? = some n :=
      ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hj)⟩
    rw [← hent (viewP out ps) ps.lv _ fp n H (by
      rw [hQ, glob_get R.pss_len R.lens_p hs hp hj, renBlock_get, hfp]; simp [hn])]
    exact hle

/-- No allocated function of the modules has a frame above the largest the module compile
accepts. -/
theorem Run.frame_le (R : Run T o srcs outs pss) {f : Lin.Fn} (hf : f ∈ funsP srcs pss) :
    f.frame ≤ T.maxFrame := by
  obtain ⟨G, hG⟩ := List.mem_iff_getElem?.1 hf
  obtain ⟨m, s, ps, j, hs, hp, -, -, hb⟩ := glob_inv R.pss_len R.lens_p hG
  rw [renBlock_get] at hb
  obtain ⟨fp, hfp, hb⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨out, -, -, F⟩ := R.ps_at hs hp
  obtain ⟨fq, hfq⟩ : ∃ fq, ps.q[j]? = some fq := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hfp).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j fq fp hfq hfp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- On x64, the allocated program the modules make together passes the budget check with the
modules' potentials, when the module that holds the entry comes last. -/
theorem Run.x64_budget (R : Run (x64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main + 1 = (funsP srcs pss).length) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) :
    Sel.budgetOk (X64.counts (Compile.x64K o) (Compile.x64C o) o.selX64
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss })) X64.costModel { Q0 with funs := funsP srcs pss }
      (potG srcs pss) = true := by
  rw [R.live_of Q0 (by omega)]
  simp only [Sel.budgetOk, Bool.and_eq_true]
  obtain ⟨v, hv, hle⟩ := R.entryOk Q0 hmain hlast ht
    ((X64.counts (Compile.x64K o) (Compile.x64C o) o.selX64 (some (liveP srcs pss))).entry
      { Q0 with funs := funsP srcs pss })
    (fun V lv renumbering fn n H hg => by
      simp only [x64Tgt, X64.counts, H.self, hg, Option.map_some, Option.getD_some,
        H.abiSaveList_eq, abiW_renN])
  refine ⟨?_, R.funsOk Q0 _ fun V lv i i' renumbering fn H n x pc hx => x64_instrs_ren _ _ _ H n hx pc⟩
  rw [hv]; exact decide_eq_true hle

/-- On arm64, the allocated program the modules make together passes the budget check with the
modules' potentials, when the module that holds the entry comes last. -/
theorem Run.a64_budget (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main + 1 = (funsP srcs pss).length) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) :
    Sel.budgetOk (RegAlloc.A64Reg.counts (Compile.a64K o) (Compile.a64C o) o.selA64
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss })) A64.costModel { Q0 with funs := funsP srcs pss }
      (potG srcs pss) = true := by
  have hfar : A64.farProg { Q0 with funs := funsP srcs pss } = false := by
    simp only [A64.farProg, List.any_eq_false, decide_eq_true_eq, Nat.not_lt]
    exact fun f hf => R.frame_le hf
  rw [R.live_of Q0 (by omega)]
  simp only [Sel.budgetOk, Bool.and_eq_true]
  obtain ⟨v, hv, hle⟩ := R.entryOk Q0 hmain hlast ht
    ((RegAlloc.A64Reg.counts (Compile.a64K o) (Compile.a64C o) o.selA64 (some (liveP srcs pss))).entry
      { Q0 with funs := funsP srcs pss })
    (fun V lv renumbering fn n H hg => by
      simp only [a64Tgt, RegAlloc.A64Reg.counts, Sel.calleeFrame, Sel.calleeFn_eq H.self, H.self,
        Option.map_some, Option.getD_some, ← H.frame, Sel.calleeFn_eq (P := { Q0 with funs := funsP srcs pss }) hg,
        leafRa_renN, hg, H.abiSaveList_eq])
  refine ⟨?_, R.funsOk Q0 _ fun V lv i i' renumbering fn H n x pc hx =>
    a64_instrs_ren _ _ _ H hfar n hx pc⟩
  rw [hv]; exact decide_eq_true hle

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
