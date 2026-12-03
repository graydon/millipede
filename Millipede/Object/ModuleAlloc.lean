module

public import Millipede.Object.ModuleLock

@[expose] public section

/-!
# The modules' passes refine the program the modules make together

Each module runs the identity operations, the branch pass and the allocation on its own
functions, and checks each rewritten function in its view. Renumbered into the program the modules
make together, the modules' functions after each pass form a program, and the whole-program
checkers accept each pass on these programs, because each of their checks is a check of one
function that the module ran. The checkers' theorems then give a lock-step refinement of the
program the modules make together by the program of the allocated functions, which `Run.lock`
states. The entry function of the module that holds it writes zeros at its entry, which refine the
program because no call reaches a function that writes them (`Run.zerosOk`, used by `Run.q_eq`).
-/

namespace Millipede.Mod

open Lin (Instr)

/-- A program `P'` refines `Q` when it comes from a refinement `Q1` of `Q` by a branch rewrite
`Qb`, a refinement `Qc` of `Qb` and an allocation accepted by the whole-program checker, where
the branch rewrite is the identity when it is off (`b`) and accepted by its checker when it is
on. -/
theorem lock_seq {Q Q1 Qb Qc P' : Lin.Prog} {k c : Nat} {FS : Array (Array (List RegAlloc.Branch.Fact))}
    {maps : Array (Array RegAlloc.LocMap)} (L1 : RegAlloc.Lock Q Q1 0 0) {b : Bool}
    (hb : b = false → Qb = Q1) (hb' : b = true → RegAlloc.Branch.check Q1 Qb FS = true)
    (Lc : RegAlloc.Lock Qb Qc 0 0)
    (hr : RegAlloc.check Qc P' maps = true ∧ RegAlloc.frameOk k c Qc P' = true) :
    Nonempty (RegAlloc.Lock Q P' k c) := by
  have L2 : RegAlloc.Lock Q1 Qb 0 0 := by
    cases b
    · rw [hb rfl]; exact RegAlloc.Lock.id Q1 0 0
    · exact RegAlloc.Branch.lockOfCheck (hb' rfl)
  have L3 : RegAlloc.Lock Qc P' k c := RegAlloc.lockOfCheck hr.1 hr.2
  exact ⟨L1.trans (L2.trans (Lc.trans L3))⟩

/-! ## The identity operations -/

theorem idOp_ren (renumbering : Nat → Nat) (i : Instr) :
    RegAlloc.idOp (i.ren renumbering) = (RegAlloc.idOp i).ren renumbering := by
  cases i with
  | bin op x a b =>
    cases b with
    | imm w => simp only [Lin.Instr.ren, RegAlloc.idOp]; split <;> rfl
    | slot _ => rfl
  | _ => rfl

theorem idOpsFn_renN (renumbering : Nat → Nat) (n : String) (f : Lin.Fn) :
    RegAlloc.idOpsFn (f.renN renumbering n) = (RegAlloc.idOpsFn f).renN renumbering n := by
  simp [RegAlloc.idOpsFn, Lin.Fn.renN, idOp_ren]

/-- Renumbering commutes with a map of each function that commutes with renaming. -/
theorem renumber_map (srcs : List Src) (fns : List (List Lin.Fn)) (g : Lin.Fn → Lin.Fn)
    (hg : ∀ f renumbering n, g (f.renN renumbering n) = (g f).renN renumbering n) :
    (renumber srcs (fns.map (·.map g))).1 = (renumber srcs fns).1.map g := by
  have h0 := renumber_fst srcs fns id
  rw [List.map_id] at h0
  rw [renumber_fst srcs fns (·.map g), h0, List.map_flatMap]
  congr 1; funext x
  simp only [renBlock, id, List.map_map]
  rw [List.zip_map_left, List.map_map]
  exact List.map_congr_left fun y _ => (hg _ _ _).symm

/-- Two maps of lists of one length agree when they agree position by position. -/
theorem map_eq_map {α β γ : Type} {as : List α} {bs : List β} {f : α → γ} {g : β → γ}
    (hl : as.length = bs.length) (h : ∀ (m : Nat) a b, as[m]? = some a → bs[m]? = some b → f a = g b) :
    as.map f = bs.map g := by
  apply List.ext_getElem?
  intro m
  simp only [List.getElem?_map]
  cases ha : as[m]? with
  | none =>
    have : bs[m]? = none := by
      rw [List.getElem?_eq_none_iff] at ha ⊢; omega
    simp [this]
  | some a =>
    obtain ⟨b, hb⟩ : ∃ b, bs[m]? = some b :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 ha).1; omega)⟩
    simp [hb, h m a b ha hb]

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The module, compile and passes at number `m`, with the facts of the passes. -/
theorem Run.at (R : Run T o srcs outs pss) {m : Nat} {s : Src} (hs : srcs[m]? = some s) :
    ∃ out ps, outs[m]? = some out ∧ pss[m]? = some ps ∧ ModRun T o s out ps ∧
      PassFacts T o (out.imports.toArray[·]?) out.imports.length s.lin ps := by
  obtain ⟨out, ho⟩ : ∃ out, outs[m]? = some out :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.length]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  obtain ⟨ps, hp⟩ : ∃ ps, pss[m]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.pss_len]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  have M := R.run m s out ps hs ho hp
  exact ⟨out, ps, ho, hp, M, PassFacts.of M.passes⟩

theorem Run.ps_at (R : Run T o srcs outs pss) {m : Nat} {s : Src} {ps : Passes}
    (hs : srcs[m]? = some s) (hp : pss[m]? = some ps) :
    ∃ out, outs[m]? = some out ∧ ModRun T o s out ps ∧
      PassFacts T o (out.imports.toArray[·]?) out.imports.length s.lin ps := by
  obtain ⟨out, ps', ho, hp', M, F⟩ := R.at hs
  rw [hp] at hp'; cases hp'
  exact ⟨out, ho, M, F⟩

theorem Run.lens (R : Run T o srcs outs pss) (sel : Passes → List Lin.Fn)
    (h : ∀ {own : List Lin.Fn} {ps : Passes} {sigs : Nat → Option Sig} {base : Nat},
      PassFacts T o sigs base own ps → (sel ps).length = own.length) : Lens srcs pss sel := by
  intro m s ps hs hp
  obtain ⟨out, -, -, F⟩ := R.ps_at hs hp
  exact h F

/-- The functions after the identity operations, renumbered, are the program the modules make
together after the identity operations. -/
theorem Run.f1 (R : Run T o srcs outs pss) :
    (renumber srcs (pss.map (·.f1))).1 =
      if o.idOps then (renumber srcs (srcs.map (·.lin))).1.map RegAlloc.idOpsFn
      else (renumber srcs (srcs.map (·.lin))).1 := by
  have hm : pss.map (·.f1) =
      srcs.map fun s => if o.idOps then s.lin.map RegAlloc.idOpsFn else s.lin :=
    map_eq_map R.pss_len (fun m ps s hp hs => by
      obtain ⟨_, _, _, F⟩ := R.ps_at hs hp; exact F.f1)
  rw [hm]
  split
  · rw [← renumber_map _ _ _ (fun f renumbering n => idOpsFn_renN renumbering n f), List.map_map]; rfl
  · simp

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The rows of a module's facts or maps cover its imports and its own functions. -/
theorem Run.rows (R : Run T o srcs outs pss) {α : Type} (sel : Passes → Array α)
    (h : ∀ {own : List Lin.Fn} {ps : Passes} {sigs : Nat → Option Sig} {base : Nat},
      PassFacts T o sigs base own ps → (sel ps).size = base + own.length) :
    ∀ (m : Nat) (s : Src) (ps : Passes), srcs[m]? = some s → pss[m]? = some ps →
      (sel ps).size = s.imports.length + s.len := by
  intro m s ps hs hp
  obtain ⟨out, -, M, F⟩ := R.ps_at hs hp
  rw [h F, M.base]; rfl

/-- A row of the modules' rows at the number of function `j` of module `m` is the row of that
function in the module's numbering. -/
theorem Run.row_eq (R : Run T o srcs outs pss) {α : Type} {sel : Passes → Array α}
    (h : ∀ {own : List Lin.Fn} {ps : Passes} {sigs : Nat → Option Sig} {base : Nat},
      PassFacts T o sigs base own ps → (sel ps).size = base + own.length)
    {m : Nat} {s : Src} {ps : Passes} {out : Out} (hs : srcs[m]? = some s) (hp : pss[m]? = some ps)
    (M : ModRun T o s out ps) {j : Nat} (hj : j < s.len) (d : α) :
    (rowsG srcs pss sel).getD (offAt Src.len srcs m + j) d =
      (sel ps).getD (out.imports.length + j) d := by
  simp only [Array.getD_eq_getD_getElem?]
  rw [rowsG_get R.pss_len (R.rows sel h) hs hp hj, M.base]

/-- With the branch pass on, the branch checker accepts each function of the program after the
identity operations against its rewrite, with the modules' facts. -/
theorem Run.branch (R : Run T o srcs outs pss) (hb : branchesOn o = true) :
    RegAlloc.all2 (RegAlloc.Branch.fnOk (rowsG srcs pss (·.fs))) 0
      (renumber srcs (pss.map (·.f1))).1 (renumber srcs (pss.map (·.qb))).1 = true := by
  refine glob_all2 R.pss_len (R.lens _ fun F => F.lengths.1) (R.lens _ fun F => F.lengths.2.2.2.2)
    fun m s ps j a b n hs hp hj ha hb' _ => ?_
  obtain ⟨out, -, M, F⟩ := R.ps_at hs hp
  have h := all2_get F.front j a b ha hb'
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.zero_add] at h
  refine RegAlloc.Branch.fnOk_ren n (fun l => ?_) h.1
  simp only [RegAlloc.Branch.factsOf]
  rw [R.row_eq (fun F => F.lengths.2.2.2.1) hs hp M hj]

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- With allocation on, a callee `g` of function `j` of module `m` has at its number in the
program the modules make together the entry map it has in the module's maps. -/
theorem Run.entry_map (R : Run T o srcs outs pss) {m : Nat} {s : Src}
    {ps : Passes} {out : Out} (hs : srcs[m]? = some s) (hp : pss[m]? = some ps)
    (ho : outs[m]? = some out) (M : ModRun T o s out ps)
    (F : PassFacts T o (out.imports.toArray[·]?) out.imports.length s.lin ps) {j g : Nat}
    (hj : j < s.len) (hg : g < out.imports.length + j) :
    RegAlloc.mapOf (rowsG srcs pss (·.maps)) (atM srcs m s g) 0 = RegAlloc.mapOf ps.maps g 0 := by
  by_cases hlt : g < out.imports.length
  · obtain ⟨sg, hsg⟩ : ∃ sg, out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨-, hG⟩ := R.imports m s out g sg hs ho hsg
    obtain ⟨m', s', ps', j', -, -, hs', hp', hj', hG', -, -, -, -, -, -, he, -⟩ := R.sig hG
    obtain ⟨out', -, M', -⟩ := R.ps_at hs' hp'
    obtain ⟨rs, hm, -⟩ := F.maps
    have h1 : RegAlloc.mapOf ps.maps g 0 = sg.entry := by
      simp [hm, RegAlloc.mapOf, mapsOf, Array.getElem?_append, hlt]
      rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg; rfl
    rw [h1, he, hG', RegAlloc.mapOf, @Run.row_eq T o srcs outs pss R _ (·.maps)
      (fun F => F.maps_size) m' s' ps' out' hs' hp' M' j' hj', M'.base]
    rfl
  · rw [M.base] at hlt hg
    have hj' : g - s.imports.length < s.len := by omega
    rw [atM_ge (by omega), RegAlloc.mapOf, @Run.row_eq T o srcs outs pss R _ (·.maps)
      (fun F => F.maps_size) m s ps out hs hp M _ hj', M.base,
      show s.imports.length + (g - s.imports.length) = g by omega]
    rfl

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

theorem Run.lens_q (R : Run T o srcs outs pss) : Lens srcs pss (·.q) :=
  R.lens _ fun F => F.lengths.2.1

theorem Run.lens_p (R : Run T o srcs outs pss) : Lens srcs pss (·.p) :=
  R.lens _ fun F => F.lengths.2.2.1

theorem Run.lens_qb (R : Run T o srcs outs pss) : Lens srcs pss (·.qb) :=
  R.lens _ fun F => F.lengths.2.2.2.2

/-- Function `j` of a module after the branch pass is well formed in the module's view. -/
theorem PassFacts.wf_qb {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) {j : Nat} {f : Lin.Fn} (hf : ps.qb[j]? = some f) :
    wfFn ((view base (stubAt sigs (·.frame0)) ps.qb).funs.toArray[·]?) (base + j) f = true := by
  obtain ⟨a, ha⟩ : ∃ a, ps.f1[j]? = some a := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths; omega)⟩
  have h := all2_get F.front j a f ha hf
  simp only [Bool.and_eq_true, Nat.zero_add] at h
  exact h.2

/-- Function `j` of a module after the entry copies is well formed in the module's view. -/
theorem PassFacts.wf_q {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) {j : Nat} {f : Lin.Fn} (hf : ps.q[j]? = some f) :
    wfFn ((view base (stubAt sigs (·.frame0)) ps.q).funs.toArray[·]?) (base + j) f = true := by
  obtain ⟨b, hb⟩ : ∃ b, ps.p[j]? = some b := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j f b hf hb
  simp only [Bool.and_eq_true, Nat.zero_add, List.getElem?_toArray] at h
  simpa only [List.getElem?_toArray] using h.1.1.1.1.1.1.2

/-- Function `j` of a module after allocation has code. -/
theorem PassFacts.code_p {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) {j : Nat} {f : Lin.Fn} (hf : ps.p[j]? = some f) :
    f.code ≠ [] := by
  obtain ⟨a, ha⟩ : ∃ a, ps.q[j]? = some a := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j a f ha hf
  simp only [Bool.and_eq_true] at h
  simpa using h.1.1.1.1.1.1.1

/-- Function `j` of a module after allocation is well formed in the module's view. -/
theorem PassFacts.wf_p {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) {j : Nat} {f : Lin.Fn} (hf : ps.p[j]? = some f) :
    wfFn ((view base (stubAt sigs (·.frame)) ps.p).funs.toArray[·]?) (base + j) f = true := by
  obtain ⟨a, ha⟩ : ∃ a, ps.q[j]? = some a := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j a f ha hf
  simp only [Bool.and_eq_true, Nat.zero_add, List.getElem?_toArray] at h
  simpa only [List.getElem?_toArray] using h.1.1.2

/-- With allocation on, the allocation checker accepts each function of the program after the
branch pass against its allocation, with the modules' maps. -/
theorem Run.alloc (R : Run T o srcs outs pss) (Q0 : Lin.Prog) :
    RegAlloc.all2 (RegAlloc.fnOk (RegAlloc.retLen { Q0 with funs := (renumber srcs (pss.map (·.q))).1 })
      (rowsG srcs pss (·.maps))) 0
      (renumber srcs (pss.map (·.q))).1 (renumber srcs (pss.map (·.p))).1 = true := by
  refine glob_all2 R.pss_len R.lens_q R.lens_p fun m s ps j a b n hs hp hj ha hb _ => ?_
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  have h := all2_get F.alloc j a b ha hb
  simp only [Bool.and_eq_true, Nat.zero_add] at h
  refine RegAlloc.fnOk_ren n n (fun q => ?_) (fun g x d hc => ?_) h.1.1.1.1.1.2
  · rw [RegAlloc.mapOf, RegAlloc.mapOf,
      R.row_eq (sel := (·.maps)) (fun F => F.maps_size) hs hp M hj]
  · have hw := F.wf_q ha
    have hg := wfFn_call hw hc
    obtain ⟨f, hf⟩ := wfFn_get_some hw hc
    refine ⟨R.entry_map hs hp ho M F hj hg, ?_⟩
    obtain ⟨f', h1, -, h3⟩ := R.callee R.lens_q (R.fit_q R.lens_q) hs ho hp hj g f hg
      (by simpa only [List.getElem?_toArray] using hf)
    simp only [List.getElem?_toArray] at hf
    simp [RegAlloc.retLen, h1, h3, hf]

/-- Each allocated frame, counted in the words of a selection, is no larger than the frame it
replaces. -/
theorem Run.frame (R : Run T o srcs outs pss) :
    RegAlloc.all2 (fun _ fn fn' => decide (Sel.frameW T.k T.c fn'.frame ≤ fn.frame)) 0
      (renumber srcs (pss.map (·.q))).1 (renumber srcs (pss.map (·.p))).1 = true := by
  refine glob_all2 R.pss_len R.lens_q R.lens_p fun m s ps j a b n hs hp hj ha hb _ => ?_
  obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
  have h := all2_get F.alloc j a b ha hb
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The program of the functions `sel` after the passes passes `RegAlloc.wfCheck` when its entry
is one of its functions and each module checked each of its functions in its view. -/
theorem Run.wfCheck (R : Run T o srcs outs pss) {sel : Passes → List Lin.Fn} {fr : Sig → Nat}
    (hl : Lens srcs pss sel) (hfit : SigsFit srcs outs pss sel fr)
    (hmod : ∀ (m : Nat) (s : Src) (out : Out) (ps : Passes) (j : Nat) (f : Lin.Fn),
      srcs[m]? = some s → outs[m]? = some out → pss[m]? = some ps → (sel ps)[j]? = some f →
      wfFn ((view out.imports.length (stubAt (out.imports.toArray[·]?) fr) (sel ps)).funs.toArray[·]?)
        (out.imports.length + j) f = true)
    (Q0 : Lin.Prog) (hmain : Q0.main < (renumber srcs (pss.map sel)).1.length) :
    RegAlloc.wfCheck { Q0 with funs := (renumber srcs (pss.map sel)).1 } = true := by
  simp only [RegAlloc.wfCheck, hmain, decide_true, Bool.true_and]
  exact R.wf hl hfit hmod

theorem Run.map_eq (R : Run T o srcs outs pss) {β : Type} (f g : Passes → β)
    (h : ∀ {own : List Lin.Fn} {ps : Passes} {sigs : Nat → Option Sig} {base : Nat},
      PassFacts T o sigs base own ps → f ps = g ps) : pss.map f = pss.map g := by
  refine List.map_congr_left fun ps hps => ?_
  obtain ⟨m, hp⟩ := List.mem_iff_getElem?.1 hps
  obtain ⟨s, hs⟩ : ∃ s, srcs[m]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [← R.pss_len]; exact (List.getElem?_eq_some_iff.1 hp).1)⟩
  obtain ⟨_, _, _, F⟩ := R.ps_at hs hp
  exact h F

/-- The program the modules make together after the identity operations. -/
theorem Run.prog_f1 (R : Run T o srcs outs pss) :
    { (combined srcs).1 with funs := (renumber srcs (pss.map (·.f1))).1 } =
      if o.idOps then RegAlloc.idOps (combined srcs).1 else (combined srcs).1 := by
  rw [R.f1]; split <;> rfl

theorem Run.length_f1 (R : Run T o srcs outs pss) :
    (renumber srcs (pss.map (·.f1))).1.length = (combined srcs).1.funs.length := by
  rw [R.f1]; split <;> simp [combined]

/-! ## The entry copies and zeros -/

theorem startsJz_renN (renumbering : Nat → Nat) (n : String) (fn : Lin.Fn) :
    startsJz (fn.renN renumbering n) = startsJz fn := by
  rcases fn with ⟨_, _, _ | ⟨i, _⟩, _⟩
  · rfl
  · cases i <;> rfl

theorem mainJumps_of {P : Lin.Prog} {fn : Lin.Fn} (h : P.funs[P.main]? = some fn) :
    RegAlloc.EntryCopy.mainJumps P = startsJz fn := by
  unfold RegAlloc.EntryCopy.mainJumps startsJz; rw [h]; rfl

theorem fnWith_renN (renumbering : Nat → Nat) (n : String) (pre : List Lin.Instr) (fn : Lin.Fn) :
    (RegAlloc.EntryCopy.fnWith pre fn).renN renumbering n =
      RegAlloc.EntryCopy.fnWith (pre.map (Lin.Instr.ren renumbering)) (fn.renN renumbering n) := by
  have hs : ∀ m (i : Lin.Instr), (RegAlloc.EntryCopy.shift m i).ren renumbering =
      RegAlloc.EntryCopy.shift m (i.ren renumbering) := fun m i => by cases i <;> rfl
  simp only [RegAlloc.EntryCopy.fnWith, Lin.Fn.renN, List.map_append, List.map_map, Function.comp_def,
    hs, List.length_map]

/-- The entry instructions of a module's function, which call nothing, are those of the function
renumbered. -/
theorem entryPre_renN (renumbering : Nat → Nat) (nm : String) (base : Nat) (cs : Array (List Nat))
    (zs : List Nat) (n j : Nat) (fn : Lin.Fn) :
    (entryPre base cs zs n j fn).map (Lin.Instr.ren renumbering) =
      entryPre base cs zs n j (fn.renN renumbering nm) := by
  simp only [entryPre, startsJz_renN]
  split
  · rfl
  · simp [RegAlloc.EntryCopy.zeroPre, RegAlloc.EntryCopy.zeroIns, RegAlloc.EntryCopy.copyPre,
      RegAlloc.EntryCopy.copyIns, Lin.Fn.renN, Lin.Instr.ren, Function.comp_def]; rfl

/-- The slots zeroed at the entry of each function of a module's view, by its number: those of
`Passes.zs` at the module's last function and none elsewhere. This is data. -/
def zeroRow (ps : Passes) : Array (List Nat) :=
  Array.replicate (ps.cs.size - ps.qb.length) [] ++
    ((List.range ps.qb.length).map fun j => if j + 1 = ps.qb.length then ps.zs else []).toArray

theorem zeroRow_size {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) : (zeroRow ps).size = base + own.length := by
  have := F.lengths; have := F.cs
  simp only [zeroRow, Array.size_append, Array.size_replicate, List.size_toArray, List.length_map,
    List.length_range]
  omega

theorem zeroRow_get {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) {j : Nat} (hj : j < own.length) :
    (zeroRow ps).getD (base + j) [] = if j + 1 = own.length then ps.zs else [] := by
  have hl := F.lengths; have hc := F.cs
  simp only [zeroRow, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_right (by simp; omega)]
  rw [hl.2.2.2.2]
  simp [show base + j - (ps.cs.size - own.length) = j by omega, hj]

/-- A module whose last function has zeroed slots holds the entry function. -/
theorem ModRun.top_of_zs {s : Src} {out : Out} {ps : Passes} (M : ModRun T o s out ps)
    (h : ps.zs ≠ []) : s.top.isSome = true := by
  obtain ⟨-, -, -, -, -, hz, -⟩ := passes_ok M.passes
  cases ht : s.top.isSome
  · rw [hz, ht] at h; simp [zerosOwn] at h
  · rfl

/-- The last function of a module that holds the entry function is the entry function. -/
theorem Src.lin_last_name {s : Src} (h : s.top.isSome = true) :
    (s.lin.map (·.name))[s.len - 1]? = some entrySym := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  simp [Src.len, Src.lin, ht]

/-- An export of the modules at number `G` is function `j` of a module, under that function's
name. -/
theorem Run.export_name (R : Run T o srcs outs pss) {G : Nat} {sg : Sig}
    (h : (outs.flatMap (·.exports))[G]? = some sg) :
    ∃ m s ps, srcs[m]? = some s ∧ pss[m]? = some ps ∧
      ∃ j, j < s.len ∧ G = offAt Src.len srcs m + j ∧ (s.lin.map (·.name))[j]? = some sg.name := by
  obtain ⟨m, out, j, ho, hj, rfl, he⟩ := getElem?_flatMap_inv (·.exports) (·.exports.length) outs
    (fun _ _ => rfl) G sg h
  obtain ⟨s, hs⟩ : ∃ s, srcs[m]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [← R.hOuts.length]; exact (List.getElem?_eq_some_iff.1 ho).1)⟩
  obtain ⟨ps, hp⟩ : ∃ ps, pss[m]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.pss_len]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  refine ⟨m, s, ps, hs, hp, j, by rw [← R.hOuts.len hs ho]; exact hj, by rw [R.hOuts.off_eq], ?_⟩
  rw [← R.hOuts.names m s out hs ho, List.getElem?_map, he]; rfl

/-- The slots copied at the entry of function `G` of the program `Pb` the modules make together
after the branch pass: those of its module's row, and none when it starts with a conditional
jump. -/
def copiesG (srcs : List Src) (pss : List Passes) (Pb : List Lin.Fn) (G : Nat) : List Nat :=
  if (Pb[G]?).any startsJz then [] else (rowsG srcs pss (·.cs)).getD G []

/-- The slots zeroed at the entry of each function `G` of the program `Pb` the modules make together
after the branch pass: those of its module's row, and none when it starts with a conditional jump.
-/
def zerosG (srcs : List Src) (pss : List Passes) (Pb : List Lin.Fn) : List (List Nat) :=
  (List.range Pb.length).map fun G =>
    if (Pb[G]?).any startsJz then [] else (rowsG srcs pss zeroRow).getD G []

theorem zerosG_get {Pb : List Lin.Fn} {G : Nat} {f : Lin.Fn} (h : Pb[G]? = some f) :
    (zerosG srcs pss Pb).getD G [] =
      if startsJz f then [] else (rowsG srcs pss zeroRow).getD G [] := by
  obtain ⟨hG, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp [zerosG, hG]

theorem zerosG_nil {Pb : List Lin.Fn} {G : Nat} (h : (rowsG srcs pss zeroRow).getD G [] = []) :
    (zerosG srcs pss Pb).getD G [] = [] := by
  simp only [Array.getD_eq_getD_getElem?] at h
  by_cases hG : G < Pb.length
  · simp [zerosG, hG, h]
  · simp [zerosG, hG]

/-- The zeroed slots of function `j` of module `m` in the program the modules make together. -/
theorem Run.zeroRow_eq (R : Run T o srcs outs pss) {m : Nat} {s : Src} {ps : Passes} {out : Out}
    (hs : srcs[m]? = some s) (hp : pss[m]? = some ps) (M : ModRun T o s out ps) {j : Nat}
    (hj : j < s.len) :
    (rowsG srcs pss zeroRow).getD (offAt Src.len srcs m + j) [] =
      if j + 1 = s.len then ps.zs else [] := by
  have F := PassFacts.of M.passes
  rw [R.row_eq (sel := zeroRow) zeroRow_size hs hp M hj, zeroRow_get F (by simpa [Src.len] using hj)]
  rfl

/-- No call of the program the modules make together after the branch pass passes anything in a
zeroed slot of its callee, because no function with zeroed slots is called. Such a function is the
last function of a module that holds the entry function, which is the entry function. A call of a
module's own function names an earlier function of the module, which the well-formedness check
reads, and a call of an import names an export of another module, which is not the entry function
because no module imports it. -/
theorem Run.zerosOk (R : Run T o srcs outs pss) :
    RegAlloc.EntryCopy.zerosOk { (combined srcs).1 with funs := (renumber srcs (pss.map (·.qb))).1 }
      (zerosG srcs pss (renumber srcs (pss.map (·.qb))).1) = true := by
  simp only [RegAlloc.EntryCopy.zerosOk, List.all_eq_true]
  intro fn hfn ins hins
  -- the caller is function `j'` of module `m'`, renumbered
  obtain ⟨I, hI⟩ := List.mem_iff_getElem?.1 hfn
  obtain ⟨m', s', ps', j', hs', hp', hj', -, hfb⟩ := glob_inv R.pss_len R.lens_qb hI
  rw [renBlock_get] at hfb
  obtain ⟨fb, hfb1, hfb⟩ := Option.bind_eq_some_iff.1 hfb
  obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 hfb
  obtain ⟨out', ho', M', F'⟩ := R.ps_at hs' hp'
  obtain ⟨ins0, hins0, rfl⟩ := List.mem_map.1 hins
  cases ins0 with
  | call g args d =>
    simp only [Lin.Instr.ren]
    -- it suffices that the callee has no zeroed slots
    suffices hz : (rowsG srcs pss zeroRow).getD (atM srcs m' s' g) [] = [] by
      rw [zerosG_nil hz]; rfl
    by_cases hg : g < s'.imports.length
    · -- an import: an export of another module that is not the entry function
      have hsg : ∃ sg, out'.imports[g]? = some sg :=
        ⟨_, List.getElem?_eq_getElem (by rw [M'.base]; exact hg)⟩
      obtain ⟨sg, hsg⟩ := hsg
      have hne : sg.name ≠ entrySym := by
        have hn := congrArg (·[g]?) M'.names
        simp only [List.getElem?_map, hsg, Option.map_some] at hn
        exact M'.noEntry _ (List.mem_of_getElem? hn.symm)
      obtain ⟨-, he⟩ := R.imports m' s' out' g sg hs' ho' hsg
      obtain ⟨m, s, ps, hs, hp, j, hj, hG, hn⟩ := R.export_name he
      obtain ⟨out, -, M, -⟩ := R.ps_at hs hp
      rw [hG, R.zeroRow_eq hs hp M hj]
      split
      · rename_i hlast
        cases hz : ps.zs with
        | nil => rfl
        | cons y ys =>
          have hl := Src.lin_last_name (M.top_of_zs (by rw [hz]; exact List.cons_ne_nil y ys))
          rw [show s.len - 1 = j by omega, hn] at hl
          exact absurd (Option.some.inj hl) hne
      · rfl
    · -- an own function: earlier than the caller, so not the last of the module
      have hw := F'.wf_qb hfb1
      simp only [wfFn, Bool.and_eq_true, List.all_eq_true] at hw
      have hc := hw.2 _ hins0
      simp only [RegAlloc.instrWf, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt := hc.1.1
      have hb' := M'.base
      rw [atM_ge (Nat.le_of_not_lt hg), R.zeroRow_eq hs' hp' M' (by omega)]
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  | _ => rfl

/-- The modules' functions after the entry instructions, renumbered, are the entry copies and zeros
of the program the modules make together after the branch pass. -/
theorem Run.q_eq (R : Run T o srcs outs pss) :
    { (combined srcs).1 with funs := (renumber srcs (pss.map (·.q))).1 } =
      RegAlloc.EntryCopy.insert (copiesG srcs pss (renumber srcs (pss.map (·.qb))).1)
        (zerosG srcs pss (renumber srcs (pss.map (·.qb))).1)
        { (combined srcs).1 with funs := (renumber srcs (pss.map (·.qb))).1 } := by
  simp only [RegAlloc.EntryCopy.insert]
  rw [R.zerosOk]
  congr 1
  apply List.ext_getElem?
  intro G
  rw [List.getElem?_mapIdx]
  cases hb : (renumber srcs (pss.map (·.qb))).1[G]? with
  | none =>
    simp only [Option.map_none]
    rw [List.getElem?_eq_none_iff] at hb ⊢
    rw [glob_length R.lens_qb R.lens_q]; exact hb
  | some fb' =>
    obtain ⟨m, s, ps, j, hs, hp, hj, rfl, hfb⟩ := glob_inv R.pss_len R.lens_qb hb
    obtain ⟨out, -, M, F⟩ := R.ps_at hs hp
    rw [glob_get R.pss_len R.lens_q hs hp hj, renBlock_get, F.qc, withCopies_get]
    rw [renBlock_get] at hfb
    obtain ⟨fb, hfb1, hfb⟩ := Option.bind_eq_some_iff.1 hfb
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hfb
    simp only [hfb1, hn, Option.map_some, Option.bind_some, Option.some.injEq]
    have hrow := R.row_eq (sel := (·.cs)) (fun F => F.cs) hs hp M hj []
    rw [fnWith_renN, entryPre_renN _ n]
    congr 1
    have hlq : ps.qb.length = s.len := by have := F.lengths; simp only [Src.len]; omega
    -- the copies and the zeros of the program are the module's
    have hcg : copiesG srcs pss (renumber srcs (pss.map (·.qb))).1 (offAt Src.len srcs m + j) =
        if startsJz fb then [] else ps.cs.getD (out.imports.length + j) [] := by
      simp only [copiesG, hb, Option.any_some, startsJz_renN, hrow]
    have hzg : (zerosG srcs pss (renumber srcs (pss.map (·.qb))).1).getD (offAt Src.len srcs m + j) [] =
        if startsJz fb then [] else if j + 1 = s.len then ps.zs else [] := by
      rw [zerosG_get hb, startsJz_renN, R.zeroRow_eq hs hp M hj]
    have hz : RegAlloc.EntryCopy.zeroPre true (zerosG srcs pss (renumber srcs (pss.map (·.qb))).1)
        (offAt Src.len srcs m + j) (fb.renN (atM srcs m s) n) =
        if startsJz fb then [] else
          RegAlloc.EntryCopy.zeroPre true [if j + 1 = ps.qb.length then ps.zs else []] 0
            (fb.renN (atM srcs m s) n) := by
      simp only [RegAlloc.EntryCopy.zeroPre, ite_true, hzg, hlq]
      split <;> simp
    simp only [RegAlloc.EntryCopy.preOf, entryPre, startsJz_renN, hz, hcg, M.base]
    by_cases hm : offAt Src.len srcs m + j = (combined srcs).1.main
    · have hmj := mainJumps_of (P := { (combined srcs).1 with funs := (renumber srcs (pss.map (·.qb))).1 })
        (by rw [← hm]; exact hb)
      rw [startsJz_renN] at hmj
      cases hzj : startsJz fb <;> simp [hm, hmj, hzj, RegAlloc.EntryCopy.copyPre]
    · cases startsJz fb <;> simp [hm, RegAlloc.EntryCopy.copyPre]

/-- Every signature that the outputs export describes the function at its number in the program
of the functions after the branch pass, with the frame before allocation. -/
theorem Run.fit_qb (R : Run T o srcs outs pss) : SigsFit srcs outs pss (·.qb) (·.frame0) := by
  intro G sg h
  obtain ⟨m, s, ps, j, fq, fp, hs, hp, hj, rfl, h2, -, e1, -, e3, e4, -⟩ := R.sig h
  obtain ⟨out, -, -, F⟩ := R.ps_at hs hp
  rw [F.qc, withCopies_get] at h2
  obtain ⟨fb, hfb, rfl⟩ := Option.map_eq_some_iff.1 h2
  rw [glob_get R.pss_len R.lens_qb hs hp hj, renBlock_get, hfb]
  obtain ⟨n, hn⟩ : ∃ n, (s.lin.map (·.name))[j]? = some n :=
    ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hj)⟩
  exact ⟨fb.renN (atM srcs m s) n, by simp [hn], by simp [Lin.Fn.renN, e1, RegAlloc.EntryCopy.fnWith],
    by simp only [RegAlloc.EntryCopy.fnWith] at e4; simp [Lin.Fn.renN, e3, e4]⟩

/-- The modules' allocated functions, renumbered, refine the program the modules make together,
when its entry is one of its functions. -/
theorem Run.lock (R : Run T o srcs outs pss)
    (hmain : (combined srcs).1.main < (combined srcs).1.funs.length) :
    Nonempty (RegAlloc.Lock (combined srcs).1
      { (combined srcs).1 with funs := (renumber srcs (pss.map (·.p))).1 } T.k T.c) := by
  have hl1 : Lens srcs pss (·.f1) := R.lens _ fun F => F.lengths.1
  have hlq : (renumber srcs (pss.map (·.q))).1.length = (combined srcs).1.funs.length := by
    rw [glob_length hl1 R.lens_q, R.length_f1]
  have hlb : (renumber srcs (pss.map (·.qb))).1.length = (combined srcs).1.funs.length := by
    rw [glob_length hl1 R.lens_qb, R.length_f1]
  have hlp : (renumber srcs (pss.map (·.p))).1.length = (combined srcs).1.funs.length := by
    rw [glob_length R.lens_q R.lens_p, hlq]
  have L1 : RegAlloc.Lock (combined srcs).1
      { (combined srcs).1 with funs := (renumber srcs (pss.map (·.f1))).1 } 0 0 := by
    rw [R.prog_f1]; split
    · exact RegAlloc.Lock.idOps _
    · exact RegAlloc.Lock.id _ 0 0
  have Lc : RegAlloc.Lock { (combined srcs).1 with funs := (renumber srcs (pss.map (·.qb))).1 }
      { (combined srcs).1 with funs := (renumber srcs (pss.map (·.q))).1 } 0 0 := by
    rw [R.q_eq]; exact RegAlloc.EntryCopy.lock _ _ _
  refine lock_seq (b := branchesOn o)
    (Qb := { (combined srcs).1 with funs := (renumber srcs (pss.map (·.qb))).1 })
    (FS := rowsG srcs pss (·.fs)) (maps := rowsG srcs pss (·.maps)) L1 (fun hb => ?_) (fun hb => ?_)
    Lc ?_
  · rw [R.map_eq (·.qb) (·.f1) fun F => F.noBranch hb]
  · simp only [RegAlloc.Branch.check, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
    refine ⟨R.branch hb, R.wfCheck R.lens_qb R.fit_qb
      (fun m s out ps j f hs ho hp hf => ?_) _ (by rw [hlb]; exact hmain)⟩
    obtain ⟨out', ho', -, F⟩ := R.ps_at hs hp
    rw [ho] at ho'; cases ho'
    exact F.wf_qb hf
  · refine ⟨?_, by simpa [RegAlloc.frameOk] using R.frame⟩
    simp only [RegAlloc.check, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
    refine ⟨R.alloc _, R.wfCheck R.lens_p (R.fit_p R.lens_p)
      (fun m s out ps j f hs ho hp hf => ?_) _ (by rw [hlp]; exact hmain)⟩
    obtain ⟨out', ho', -, F⟩ := R.ps_at hs hp
    rw [ho] at ho'; cases ho'
    exact F.wf_p hf

end Millipede.Mod
