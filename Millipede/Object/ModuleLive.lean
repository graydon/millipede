module

public import Millipede.Object.ModuleAlloc

@[expose] public section

/-!
# The live sets of the program the modules make together

`Live.compute` computes the live sets of a program one function after another, reading at a call
the live set at the callee's entry, which an earlier function has. A module computes the live sets
of its own functions the same way, reading the live set at an import's entry from the import's
signature. Renaming a function's calls changes nothing that the computation reads, when each
callee has under its new number the live set at its entry and the number of returned words it had,
so the live sets of the allocated program the modules make together are the modules' live sets,
which `Run.live` states.
-/

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

theorem compute_eq (P : Lin.Prog) :
    RegAlloc.Live.compute P = liveOwn (Lin.natAt P.retLens) #[] P.funs := by
  simp only [RegAlloc.Live.compute, Id.run]
  generalize (#[] : LiveSets) = acc
  induction P.funs generalizing acc with
  | nil => rfl
  | cons fn fs ih => simp only [List.forIn_cons, liveOwn]; exact ih _

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

theorem info_ren {renumbering : Nat → Nat} {rl rl' : Nat → Nat} {entry entry' : Nat → List Nat} {fn : Lin.Fn}
    {n : String} {pc : Nat} {ins : Instr}
    (hcall : ∀ g a d, ins = .call g a d → entry' (renumbering g) = entry g ∧ rl' (renumbering g) = rl g) :
    RegAlloc.Alloc.info rl' (fn.renN renumbering n) entry' pc (ins.ren renumbering) =
      RegAlloc.Alloc.info rl fn entry pc ins := by
  cases ins with
  | call g a d => obtain ⟨h1, h2⟩ := hcall g a d rfl; simp [RegAlloc.Alloc.info, Lin.Instr.ren, h1, h2]
  | _ => rfl

/-- The live sets of a function renamed by `renumbering` are those of the function, when each callee
has under its new number the live set at its entry and the number of returned words it had. -/
theorem liveRow_ren {renumbering : Nat → Nat} {rl rl' : Nat → Nat} {entry entry' : Nat → List Nat}
    {fn : Lin.Fn} (n : String)
    (hcall : ∀ g a d, Instr.call g a d ∈ fn.code → entry' (renumbering g) = entry g ∧ rl' (renumbering g) = rl g) :
    liveRow rl' entry' (fn.renN renumbering n) = liveRow rl entry fn := by
  simp only [liveRow]
  congr 1
  apply Array.ext (by simp [Lin.Fn.renN])
  intro pc h1 h2
  simp only [Array.size_map, Array.size_range, List.size_toArray] at h1 h2
  simp only [Array.getElem_map, Array.getElem_range]
  have hc : (fn.renN renumbering n).code.toArray[pc]! = (fn.code.toArray[pc]!).ren renumbering := by
    simp [Lin.Fn.renN, getElem!_pos, h2]
  rw [hc]
  refine info_ren fun g a d he => hcall g a d ?_
  rw [← he]; simp [getElem!_pos, h2]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {rl : Nat → Nat}

theorem liveOwn_append (acc : LiveSets) (ys : List Lin.Fn) :
    ∀ xs : List Lin.Fn, liveOwn rl acc (xs ++ ys) = liveOwn rl (liveOwn rl acc xs) ys := by
  intro xs
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem liveOwn_size : ∀ (acc : LiveSets) (fs : List Lin.Fn),
    (liveOwn rl acc fs).size = acc.size + fs.length
  | _, [] => rfl
  | acc, fn :: fs => by simp only [liveOwn, liveOwn_size _ fs, Array.size_push, List.length_cons]; omega

theorem liveOwn_lt : ∀ (acc : LiveSets) (fs : List Lin.Fn) {i : Nat}, i < acc.size →
    (liveOwn rl acc fs)[i]? = acc[i]?
  | _, [], _, _ => rfl
  | acc, fn :: fs, i, h => by
    simp only [liveOwn]
    rw [liveOwn_lt _ fs (by simp; omega), Array.getElem?_push, ite_eq_right (by omega)]

/-- The rows of `liveOwn` below the first `k` functions are those of the first `k` functions. -/
theorem liveOwn_prefix (acc : LiveSets) (fs : List Lin.Fn) {i k : Nat} (h : i < acc.size + k) :
    (liveOwn rl acc fs)[i]? = (liveOwn rl acc (fs.take k))[i]? := by
  by_cases hk : k ≤ fs.length
  · conv => lhs; rw [← List.take_append_drop k fs]
    rw [liveOwn_append, liveOwn_lt _ _ (by rw [liveOwn_size]; simp; omega)]
  · rw [List.take_of_length_le (by omega)]

/-- Function `k` of `fs` gets the live sets of its code, reading the entries of the rows before
it. -/
theorem liveOwn_at (acc : LiveSets) (fs : List Lin.Fn) {k : Nat} {fn : Lin.Fn} (h : fs[k]? = some fn) :
    (liveOwn rl acc fs)[acc.size + k]? =
      some (liveRow rl (fun g => ((liveOwn rl acc (fs.take k)).getD g #[]).getD 0 []) fn) := by
  have hk : k < fs.length := (List.getElem?_eq_some_iff.1 h).1
  have hfs : fs = fs.take k ++ fn :: fs.drop (k + 1) := by
    conv => lhs; rw [← List.take_append_drop k fs]
    rw [List.drop_eq_getElem_cons hk]
    simp only [List.getElem?_eq_getElem hk, Option.some.injEq] at h
    rw [h]
  conv => lhs; rw [hfs]
  rw [liveOwn_append]
  simp only [liveOwn]
  have hs : (liveOwn rl acc (fs.take k)).size = acc.size + k := by
    rw [liveOwn_size]; simp; omega
  rw [liveOwn_lt _ _ (by simp; omega), Array.getElem?_push, ite_eq_left hs.symm]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The functions of the allocated program the modules make together. -/
abbrev funsP (srcs : List Src) (pss : List Passes) : List Lin.Fn := (renumber srcs (pss.map (·.p))).1

/-- Every function of the allocated program the modules make together has code. -/
theorem Run.code_p (R : Run T o srcs outs pss) {g : Nat} {fn : Lin.Fn}
    (h : (funsP srcs pss)[g]? = some fn) : fn.code ≠ [] := by
  obtain ⟨m, s, ps, j, hs, hp, -, -, hfa⟩ := glob_inv R.pss_len R.lens_p h
  rw [renBlock_get] at hfa
  cases h1 : ps.p[j]? <;> cases h3 : (s.lin.map (·.name))[j]? <;> simp [h1, h3] at hfa
  subst hfa
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  simpa [Lin.Fn.renN] using PassFacts.code_p F h1

/-- A callee of an allocated function of a module returns, at its number in the program the
modules make together, the words it returns in the module's view. -/
theorem Run.ret_p (R : Run T o srcs outs pss) {m : Nat} {s : Src} {out : Out} {ps : Passes}
    (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps)
    {j : Nat} (hj : j < s.len) {g : Nat} (hg : g < out.imports.length + j) {f : Lin.Fn}
    (hf : (view out.imports.length (stubAt (out.imports.toArray[·]?) (·.frame)) ps.p).funs[g]? = some f) :
    Lin.natAt (Lin.Prog.retLens ⟨funsP srcs pss, 0, 0⟩) (atM srcs m s g) =
      Lin.natAt (view out.imports.length (stubAt (out.imports.toArray[·]?) (·.frame)) ps.p).retLens g := by
  obtain ⟨f', h1, -, h3⟩ := R.callee R.lens_p (R.fit_p R.lens_p) hs ho hp hj g f hg hf
  have hf' := hf
  simp only [List.getElem?_toArray] at hf'
  simp [h1, h3, hf']

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The live sets that `Live.compute` computes for the allocated program the modules make
together. -/
def liveP (srcs : List Src) (pss : List Passes) : LiveSets :=
  liveOwn (Lin.natAt (Lin.Prog.retLens ⟨funsP srcs pss, 0, 0⟩)) #[] (funsP srcs pss)

/-- The live sets of function `j` of module `m` in the program the modules make together are the
module's live sets of the function. -/
theorem Run.live_rows (R : Run T o srcs outs pss) : ∀ (G m : Nat) (s : Src) (ps : Passes) (j : Nat),
    srcs[m]? = some s → pss[m]? = some ps → j < s.len → G = offAt Src.len srcs m + j →
    (liveP srcs pss)[G]? = ps.lv[s.imports.length + j]? := by
  intro G
  induction G using Nat.strongRecOn with
  | _ G ih =>
  intro m s ps j hs hp hj hG
  subst hG
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  obtain ⟨fp, hfp⟩ : ∃ fp, ps.p[j]? = some fp := ⟨_, List.getElem?_eq_getElem (by
    have := F.lengths; simp only [Src.len] at hj; omega)⟩
  obtain ⟨n, hn⟩ : ∃ n, (s.lin.map (·.name))[j]? = some n :=
    ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hj)⟩
  have hglob : (funsP srcs pss)[offAt Src.len srcs m + j]? = some (fp.renN (atM srcs m s) n) := by
    rw [glob_get R.pss_len R.lens_p hs hp hj, renBlock_get, hfp]; simp [hn]
  have hL := F.live
  simp only [liveOf] at hL
  generalize hacc : (Array.range out.imports.length).map _ = acc0 at hL
  have hsz : acc0.size = s.imports.length := by rw [← hacc, ← M.base]; simp
  have e2 := liveOwn_at (rl := Lin.natAt (view out.imports.length
    (stubAt (out.imports.toArray[·]?) (·.frame)) ps.p).retLens) acc0 ps.p hfp
  have e1 := liveOwn_at (rl := Lin.natAt (Lin.Prog.retLens ⟨funsP srcs pss, 0, 0⟩)) #[] _ hglob
  rw [hL, ← hsz, e2]
  rw [Array.size_empty, Nat.zero_add] at e1
  rw [liveP, e1]
  congr 1
  refine liveRow_ren n fun g a d hc => ?_
  have hg : g < out.imports.length + j := wfFn_call (F.wf_p hfp) hc
  obtain ⟨f, hf⟩ := wfFn_get_some (F.wf_p hfp) hc
  refine ⟨?_, R.ret_p hs ho hp hj hg (by simpa only [List.getElem?_toArray] using hf)⟩
  have hlt : atM srcs m s g < offAt Src.len srcs m + j := by
    have := R.callee_lt hs ho g hg; rwa [M.base, atM_own] at this
  rw [M.base] at hg
  simp only [Array.getD_eq_getD_getElem?]
  rw [← liveOwn_prefix #[] (funsP srcs pss) (k := offAt Src.len srcs m + j) (by simpa using hlt),
    ← liveOwn_prefix acc0 ps.p (k := j) (by rw [hsz]; exact hg), ← hL]
  show ((liveP srcs pss)[atM srcs m s g]?.getD #[])[0]?.getD [] = (ps.lv[g]?.getD #[])[0]?.getD []
  by_cases hb : g < s.imports.length
  · obtain ⟨sg, hsg⟩ : ∃ sg, out.imports[g]? = some sg :=
      ⟨_, List.getElem?_eq_getElem (by rw [M.base]; exact hb)⟩
    obtain ⟨hlt', hG⟩ := R.imports m s out g sg hs ho hsg
    obtain ⟨m', s', ps', j', -, -, hs', hp', hj', hG', -, -, -, -, -, -, -, hlive⟩ := R.sig hG
    have h1 := ih _ (by omega) m' s' ps' j' hs' hp' hj' hG'
    rw [h1, hL, liveOwn_lt _ _ (by rw [hsz]; exact hb), ← hacc]
    have hb' : g < out.imports.length := by rw [M.base]; exact hb
    simp only [Array.getElem?_map, Array.getElem?_range, hb', ite_true, Option.map_some,
      List.getElem?_toArray, hsg, Option.getD_some]
    rw [hlive, RegAlloc.liveAt, Array.getD_eq_getD_getElem?]
    simp
  · have h1 := ih _ hlt m s ps (g - s.imports.length) hs hp (by omega) (atM_ge (by omega))
    rw [h1, show s.imports.length + (g - s.imports.length) = g by omega]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The live set at the entry of an import of a module is the one its signature records. -/
theorem PassFacts.live_import {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn}
    {ps : Passes} (F : PassFacts T o sigs base own ps) {g : Nat} {sg : Sig} (hb : g < base)
    (hsg : sigs g = some sg) : RegAlloc.liveAt ps.lv g 0 = sg.live := by
  rw [RegAlloc.liveAt, F.live, liveOf]
  simp only [Array.getD_eq_getD_getElem?]
  rw [liveOwn_lt _ _ (by simpa using hb)]
  simp [hb, hsg]

/-- A callee `g` of a module has at its number in the program the modules make together the live
set at its entry that it has in the module. -/
theorem Run.live_entry (R : Run T o srcs outs pss) {m : Nat} {s : Src} {ps : Passes}
    (hs : srcs[m]? = some s) (hp : pss[m]? = some ps) {g : Nat}
    (hg : g < s.imports.length + s.len) :
    RegAlloc.liveAt (liveP srcs pss) (atM srcs m s g) 0 = RegAlloc.liveAt ps.lv g 0 := by
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  by_cases hb : g < s.imports.length
  · obtain ⟨sg, hsg⟩ : ∃ sg, out.imports[g]? = some sg :=
      ⟨_, List.getElem?_eq_getElem (by rw [M.base]; exact hb)⟩
    obtain ⟨-, hG⟩ := R.imports m s out g sg hs ho hsg
    obtain ⟨m', s', ps', j', -, -, hs', hp', hj', hG', -, -, -, -, -, -, -, hlive⟩ := R.sig hG
    rw [F.live_import (by rw [M.base]; exact hb) (by simpa using hsg), hlive]
    simp only [RegAlloc.liveAt, Array.getD_eq_getD_getElem?]
    rw [R.live_rows _ m' s' ps' j' hs' hp' hj' hG']
  · simp only [RegAlloc.liveAt, Array.getD_eq_getD_getElem?]
    rw [R.live_rows _ m s ps (g - s.imports.length) hs hp (by omega) (atM_ge (by omega)),
      show s.imports.length + (g - s.imports.length) = g by omega]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The allocated program the modules make together passes the well-formedness check. -/
theorem Run.wfCheck_p (R : Run T o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) :
    RegAlloc.wfCheck { Q0 with funs := funsP srcs pss } = true :=
  R.wfCheck R.lens_p (R.fit_p R.lens_p) (fun m s out ps j f hs ho hp hf => by
    obtain ⟨out', ho', -, F⟩ := R.ps_at hs hp
    rw [ho] at ho'; cases ho'
    exact F.wf_p hf) Q0 hmain

/-- The live sets of the allocated program the modules make together are validated, and are the
modules' live sets. -/
theorem Run.live_of (R : Run T o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) :
    RegAlloc.Live.of { Q0 with funs := funsP srcs pss } = some (liveP srcs pss) := by
  have hc : RegAlloc.Live.compute { Q0 with funs := funsP srcs pss } = liveP srcs pss := by
    rw [compute_eq]; rfl
  simp only [RegAlloc.Live.of, hc, ite_eq_left_iff]
  simp only [RegAlloc.check, beq_self_eq_true, Bool.true_and, R.wfCheck_p Q0 hmain, Bool.and_true]
  refine fun h => absurd ?_ h
  refine glob_all2 R.pss_len R.lens_p R.lens_p fun m s ps j a b n hs hp hj ha hb _ => ?_
  cases ha.symm.trans hb
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  have h := all2_get F.alloc j _ a (List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 ha).1; have := F.lengths; omega)) ha
  simp only [Bool.and_eq_true, Nat.zero_add] at h
  refine RegAlloc.fnOk_ren n n (fun q => ?_) (fun g x d hc => ?_) h.1.1.1.2
  · simp only [RegAlloc.mapOf_idMaps, RegAlloc.liveAt, Array.getD_eq_getD_getElem?]
    rw [R.live_rows _ m s ps j hs hp hj rfl, M.base]
  · have hw := F.wf_p ha
    have hg := wfFn_call hw hc
    obtain ⟨f, hf⟩ := wfFn_get_some hw hc
    refine ⟨?_, by
      rw [← RegAlloc.natAt_retLens_eq]; exact R.ret_p hs ho hp hj hg (by simpa only [List.getElem?_toArray] using hf)⟩
    rw [RegAlloc.mapOf_idMaps, RegAlloc.mapOf_idMaps,
      R.live_entry hs hp (by rw [M.base] at hg; omega)]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

/-- The clobber check of one function carries over to the function renamed by `renumbering`, at a
number whose live sets are those of its own number, when a callee returns as many words under its
new number and the instructions a renaming changes destroy the same locations. -/
theorem clobFn_ren {renumbering : Nat → Nat} {kill : Instr → Nat → Bool} {lv lv' : RegAlloc.LiveSets}
    {rl rl' : Nat → Nat} {P P' : Lin.Prog} {i j : Nat} {fn : Lin.Fn} (n : String)
    (hrow : ∀ q, RegAlloc.liveAt lv' j q = RegAlloc.liveAt lv i q)
    (hkill : ∀ ins x, kill (ins.ren renumbering) x = kill ins x)
    (hcall : ∀ g a d, Instr.call g a d ∈ fn.code → rl' (renumbering g) = rl g)
    (h : clobFn kill lv rl P i fn = true) : clobFn kill lv' rl' P' j (fn.renN renumbering n) = true := by
  unfold clobFn at h ⊢
  simp only [Lin.Fn.renN]
  have key : ∀ (code : List Instr) (pc : Nat), (∀ x ∈ code, x ∈ fn.code) →
      RegAlloc.all2 (fun pc ins _ => (RegAlloc.liveAt lv i (pc + 1)).all fun x =>
        !kill ins x || RegAlloc.Live.defsBy rl P ins x) pc code code = true →
      RegAlloc.all2 (fun pc ins _ => (RegAlloc.liveAt lv' j (pc + 1)).all fun x =>
        !kill ins x || RegAlloc.Live.defsBy rl' P' ins x) pc
        (code.map (Instr.ren renumbering)) (code.map (Instr.ren renumbering)) = true := by
    intro code
    induction code with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro pc hsub h
      simp only [RegAlloc.all2, Bool.and_eq_true, List.map_cons] at h ⊢
      refine ⟨?_, ih (pc + 1) (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) h.2⟩
      rw [hrow]
      simp only [List.all_eq_true, hkill] at h ⊢
      intro y hy
      have := h.1 y hy
      cases x with
      | call g a d =>
        simpa [Lin.Instr.ren, RegAlloc.Live.defsBy, hcall g a d (hsub _ List.mem_cons_self)]
          using this
      | _ => simpa [Lin.Instr.ren, RegAlloc.Live.defsBy, RegAlloc.Live.defs] using this
  exact key fn.code 0 (fun _ h => h) h



variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- With caller-saved locations, the allocated program the modules make together passes the
clobber check, when renaming a call changes no location that an instruction destroys. -/
theorem Run.clob (R : Run T o srcs outs pss) (hc : T.c ≠ 0)
    (hkill : ∀ (renumbering : Nat → Nat) ins x, T.cls.across (ins.ren renumbering) x = T.cls.across ins x) (Q0 : Lin.Prog) :
    RegAlloc.Live.clobOk T.cls.across (some (liveP srcs pss)) { Q0 with funs := funsP srcs pss } =
      true := by
  simp only [RegAlloc.Live.clobOk, ← RegAlloc.Live.defsBy_retLen]
  refine glob_all2 R.pss_len R.lens_p R.lens_p fun m s ps j a b n hs hp hj ha hb _ => ?_
  cases ha.symm.trans hb
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  have h := all2_get F.alloc j _ a (List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 ha).1; have := F.lengths; omega)) ha
  simp only [Bool.and_eq_true, Nat.zero_add, Bool.or_eq_true, beq_iff_eq, hc,
    false_or] at h
  refine clobFn_ren n (fun q => ?_) (hkill _) (fun g x d hcl => ?_) h.1.2
  · simp only [RegAlloc.liveAt, Array.getD_eq_getD_getElem?]
    rw [R.live_rows _ m s ps j hs hp hj rfl, M.base]
  · have hw := F.wf_p ha
    obtain ⟨f, hf⟩ := wfFn_get_some hw hcl
    rw [← RegAlloc.natAt_retLens_eq]
    exact R.ret_p hs ho hp hj (wfFn_call hw hcl) (by simpa only [List.getElem?_toArray] using hf)

end Millipede.Mod
