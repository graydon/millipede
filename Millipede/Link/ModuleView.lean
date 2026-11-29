module

public import Millipede.Link.ModuleOf

@[expose] public section

/-!
# The live sets of a module's view

A module compiled on its own is selected in its view, the program whose first functions are code-less
stubs of its imports and whose other functions are its own functions after allocation. The selector
reads the live sets that the module's compile computed, which give each import the live set of its
signature. The allocation checker accepts the view against itself with the identity maps of those
live sets, so they are live sets of the view in the sense of the backend's simulation. With them
the view is selected to the stubs' entry sequences followed by the functions the module's emit
selected, and that selection passes the argument and clobber checks, which is what the backend's
simulation reads of a selection.
-/

namespace Millipede.Mod

/-- The allocation checker accepts the view of a compiled module after allocation against itself
with the identity maps of the module's live sets, with any data region, when the module has a
function of its own. A
stub has no code, so its check is empty, and the check of each own function is one that the
module's compile ran. -/
theorem ModRun.viewCheck {T : Tgt} {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun T o s out ps) (hne : ps.p ≠ []) (m : Nat) :
    RegAlloc.check { viewP out ps with mem := m } { viewP out ps with mem := m }
      (RegAlloc.idMaps ps.lv) = true := by
  have F := PassFacts.of M.passes
  have hown : ∀ j a, ps.p[j]? = some a →
      RegAlloc.fnOk (RegAlloc.retLen { viewP out ps with mem := m }) (RegAlloc.idMaps ps.lv)
        (out.imports.length + j) a a = true ∧
      wfFn ((viewP out ps).funs[·]?) (out.imports.length + j) a = true := by
    intro j a ha
    obtain ⟨b, hb⟩ : ∃ b, ps.q[j]? = some b := ⟨_, List.getElem?_eq_getElem (by
      have := (List.getElem?_eq_some_iff.1 ha).1; have := F.lengths; omega)⟩
    have h := all2_get F.alloc j b a hb ha
    simp only [Bool.and_eq_true, Nat.zero_add] at h
    refine ⟨?_, by simpa only [viewP, List.getElem?_toArray] using h.1.1.2⟩
    rw [← RegAlloc.natAt_retLens_eq]
    exact h.1.1.1.2
  simp only [RegAlloc.check, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨all2_of_get rfl fun g a b ha hb => ?_, ?_⟩
  · cases ha.symm.trans hb
    rw [Nat.zero_add]
    rw [viewP, view_get] at ha
    split at ha
    · cases ha
      simp only [stubAt]; split <;> simp [RegAlloc.fnOk, stubOf, RegAlloc.all2]
    · rename_i hg
      have := (hown _ a ha).1
      rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt hg)] at this
  · simp only [RegAlloc.wfCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, all2_of_get rfl fun g a b ha hb => ?_⟩
    · have : 0 < ps.p.length := List.length_pos_iff.2 hne
      simp [viewP, view]; omega
    · cases ha.symm.trans hb
      have ha' := ha
      rw [viewP, view_get] at ha
      split at ha
      · cases ha
        simp only [stubAt]; split <;> simp [stubOf, RegAlloc.opsBelow]
      · rename_i hg
        have := (hown _ a ha).2
        rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hg)] at this
        simpa [wfFn] using this

/-- The live sets of a compiled module have a row for each function of its view. -/
theorem PassFacts.lv_size {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig} {base : Nat}
    {own : List Lin.Fn} {ps : Passes} (F : PassFacts T o sigs base own ps) :
    ps.lv.size = base + ps.p.length := by
  rw [F.live, liveOf, liveOwn_size]; simp

/-- The live set at entry of every function of a compiled module's view lies in the argument
locations, and every call of the view passes each location live at its callee's entry, when the
signature of each import has its live set in the argument locations. A module checks this of its
own functions; an import's signature records the live set its own module checked. -/
theorem ModRun.viewArgs {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun (x64Tgt o) o s out ps) (ha : o.abi = true)
    (himp : ∀ (g : Nat) (sg : Sig), out.imports[g]? = some sg → ∀ x ∈ sg.live,
      Compile.x64K o ≤ x ∧ x < Compile.x64K o + Compile.x64C o) (m : Nat) :
    X64.abiArgs (Compile.x64K o) (Compile.x64C o) (some ps.lv) { viewP out ps with mem := m } =
      true := by
  have F := PassFacts.of M.passes
  obtain ⟨-, -, -, -, -, hargs⟩ := M.emit_inv
  have hA : ∀ j fn, ps.p[j]? = some fn →
      argsFn (Compile.x64K o) (Compile.x64C o) ps.lv (out.imports.length + j) fn = true :=
    fun j fn hj => argsFn_of (by simpa [x64Tgt, ha] using hargs) hj
  simp only [X64.abiArgs, RegAlloc.Live.entryIn, RegAlloc.Live.argsOk, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp only [RegAlloc.Live.entryOk, Array.all_eq_true, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    intro G hG x hx
    have hrow : x ∈ RegAlloc.liveAt ps.lv G 0 := by
      simpa [RegAlloc.liveAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hG] using hx
    by_cases hb : G < out.imports.length
    · obtain ⟨sg, hsg⟩ : ∃ sg, out.imports[G]? = some sg := ⟨_, List.getElem?_eq_getElem hb⟩
      rw [F.live_import hb (by simpa using hsg)] at hrow
      exact himp G sg hsg x hrow
    · have hG' : G - out.imports.length < ps.p.length := by rw [F.lv_size] at hG; omega
      have h := hA _ _ (List.getElem?_eq_getElem hG')
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hb)] at h
      simp only [argsFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact h.1 x hrow
  · simp only [List.all_eq_true]
    intro f hf ins hins
    obtain ⟨G, hG⟩ := List.mem_iff_getElem?.1 hf
    rw [viewP, view_get] at hG
    split at hG
    · cases hG
      simp only [stubAt] at hins; split at hins <;> simp [stubOf] at hins
    · have h := hA _ _ hG
      simp only [argsFn, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2 ins hins

/-- With caller-saved locations, the view of a compiled module passes the clobber check with the
module's live sets. A stub has no code, and each own function passed the check in the module's
compile. -/
theorem ModRun.viewClob {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun (x64Tgt o) o s out ps) (m : Nat) :
    Compile.x64C o = 0 ∨ RegAlloc.Live.clobOk (X64.cls (Compile.x64K o) (Compile.x64C o)).across
      (some ps.lv) { viewP out ps with mem := m } = true := by
  have F := PassFacts.of M.passes
  by_cases hc : Compile.x64C o = 0
  · exact Or.inl hc
  refine Or.inr ?_
  simp only [RegAlloc.Live.clobOk, ← RegAlloc.Live.defsBy_retLen]
  refine all2_of_get rfl fun G a b ha hb => ?_
  cases ha.symm.trans hb
  have ha' := ha
  simp only [viewP, view_get] at ha
  split at ha
  · cases ha
    simp only [stubAt]; split <;> simp [stubOf, RegAlloc.all2]
  · rename_i hg
    obtain ⟨fq, hfq⟩ : ∃ fq, ps.q[G - out.imports.length]? = some fq := ⟨_, List.getElem?_eq_getElem (by
      have := (List.getElem?_eq_some_iff.1 ha).1; have := F.lengths; omega)⟩
    have h := all2_get F.alloc _ fq a hfq ha
    simp only [Bool.and_eq_true, Nat.zero_add, Bool.or_eq_true, beq_iff_eq, x64Tgt, hc,
      false_or] at h
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hg)] at h
    rw [← RegAlloc.natAt_retLens_eq, Nat.zero_add]
    exact h.1.2

/-- Functions that one selector selects, each to what another selects them to, are selected by
the second as a list: the functions and the concatenated buffers. -/
theorem selFns_of_mapM {A : Asm.Arch} {D D' : Sel.Selector A} {P P' : Lin.Prog} :
    ∀ (fs : List Lin.Fn) (b : Nat) (sel : List (Asm.Fn A × List (String × List UInt8))),
      (∀ j fn r, fs[j]? = some fn → Sel.selFn D P (b + j) fn = .ok r → Sel.selFn D' P' (b + j) fn = .ok r) →
      (fs.zipIdx b).mapM (fun x => Sel.selFn D P x.2 x.1) = .ok sel →
      Sel.selFns D' P' b fs = .ok (sel.map (·.1), sel.flatMap (·.2))
  | [], _, sel, _, h => by
    simp only [List.zipIdx_nil, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | fn :: fs, b, sel, H, h => by
    simp only [List.zipIdx_cons, List.mapM_cons] at h
    obtain ⟨r, hr, h⟩ := Link.bind_ok h
    obtain ⟨rs, hrs, h⟩ := Link.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have h1 := H 0 fn r rfl (by simpa using hr)
    have h2 := selFns_of_mapM fs (b + 1) rs (fun j fn r hj hr => by
      have := H (j + 1) fn r (by simpa using hj) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hr)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this) hrs
    simp only [Nat.add_zero] at h1
    simp [Sel.selFns, h1, h2, bind, Except.bind, pure, Except.pure]

/-- Two selectors that give the same block for each instruction of a function select its code
alike. -/
theorem selCode_congr {A : Asm.Arch} {D D' : Sel.Selector A} {P P' : Lin.Prog} {i : Nat} {fn : Lin.Fn}
    (h : ∀ pc ins, D.instr P i pc fn ins = D'.instr P' i pc fn ins) :
    ∀ pc code, Sel.selCode D P i fn pc code = Sel.selCode D' P' i fn pc code
  | _, [] => rfl
  | pc, ins :: rest => by simp only [Sel.selCode, h, selCode_congr h (pc + 1) rest]

/-- Two selectors that agree on a function's blocks, entry sequence and limits select it alike. -/
theorem selFn_congr {A : Asm.Arch} {D D' : Sel.Selector A} {P P' : Lin.Prog} {i : Nat} {fn : Lin.Fn}
    (h : ∀ pc ins, D.instr P i pc fn ins = D'.instr P' i pc fn ins) (he : D.entry fn = D'.entry fn)
    (hf : D.fnOk fn = D'.fnOk fn) : Sel.selFn D P i fn = Sel.selFn D' P' i fn := by
  simp only [Sel.selFn, hf, he, selCode_congr h]

end Millipede.Mod

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The view of compiled module `P` after allocation, with the data region of `m` bytes. -/
abbrev Part.viewM (P : Part) (m : Nat) : Lin.Prog := { viewP P.out P.ps with mem := m }

/-- The x64 selector of a compiled module's view with the data region of `m` bytes, with the
module's live sets. -/
abbrev Part.selV (P : Part) (m : Nat) : Sel.Selector Millipede.X64.arch :=
  Millipede.X64.selector P.k (Compile.x64C P.o) P.o.selX64 (some P.ps.lv) {}
    (Sel.fnSym (P.viewM m).main) (P.viewM m)

/-- The selected function of import `g`'s stub: the entry sequence of the stub and no code. -/
def Part.stubFn (P : Part) (m g : Nat) : Asm.Fn Millipede.X64.arch :=
  ⟨Sel.fnSym g, (P.selV m).entry (stubAt (P.out.imports.toArray[·]?) (·.frame) g), []⟩

/-- The selected program of a compiled module's view: the stubs' functions, then the module's
selected functions with their buffers. -/
def Part.selProg (P : Part) (m : Nat) : Asm.Prog Millipede.X64.arch :=
  { funs := (List.range P.base).map (P.stubFn m) ++ P.sel.map (·.1), data := P.sel.flatMap (·.2),
    main := (P.viewM m).main, bss := [(Sel.memSym, m)] }

/-- Each own function of a compiled module selects in its view with the data region of `m` bytes
as the module's emit selected it. -/
theorem Part.selFn_own (P : Part) (m : Nat) {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) :
    Sel.selFn (P.selV m) (P.viewM m) (P.base + j) fn =
      Sel.selFn (selOf (x64Tgt P.o) P.out P.ps) (viewP P.out P.ps) (P.base + j) fn := by
  have hv : (viewP P.out P.ps).funs[P.base + j]? = some fn := by rw [viewP_own]; exact hj
  refine selFn_congr (fun pc ins => ?_) rfl rfl
  show _ = Millipede.X64.selInstrArr _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [Millipede.X64.selInstrArr_eq _ _ _ _ hv]
  cases ins <;> rfl

/-- A compiled module with a function of its own has register locations that x64 can select. -/
theorem Part.kc {P : Part} (hs : P.Selected) (hne : P.ps.p ≠ []) :
    Millipede.X64.KC P.k (Compile.x64C P.o) := by
  obtain ⟨fn, hfn⟩ : ∃ fn, P.ps.p[0]? = some fn := by
    cases h : P.ps.p with
    | nil => exact absurd h hne
    | cons fn _ => exact ⟨fn, rfl⟩
  have hl : P.sel.length = P.ps.p.length := (length_mapM_ok hs).trans List.length_zipIdx
  obtain ⟨r, hr⟩ : ∃ r, P.sel[0]? = some r := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hfn).1; omega)⟩
  obtain ⟨x, hx, hf⟩ := mapM_ok_get hs 0 r hr
  simp only [List.getElem?_zipIdx, hfn, Option.map_some, Option.some.injEq] at hx
  subst hx
  unfold Sel.selFn at hf
  split at hf
  · rename_i hok
    exact ((Millipede.X64.fnOk_iff (mb := P.o.selX64) (lvo := some P.ps.lv) (pl := {}) (ms := "")
      (Ps := viewP P.out P.ps)).1 hok).2.1
  · cases hf

/-- Import `g`'s stub selects to its entry sequence and no code, when its frame and returned
words are within x64's limits. -/
theorem Part.selFn_stub (P : Part) (m : Nat) (hk : Millipede.X64.KC P.k (Compile.x64C P.o))
    {g : Nat} (hfit : ∀ sg : Mod.Sig, P.out.imports[g]? = some sg → sg.frame < 2 ^ 24 ∧ sg.rets ≤ 2) :
    Sel.selFn (P.selV m) (P.viewM m) g (stubAt (P.out.imports.toArray[·]?) (·.frame) g) =
      .ok (P.stubFn m g, []) := by
  have hok : (P.selV m).fnOk (stubAt (P.out.imports.toArray[·]?) (·.frame) g) = true := by
    rw [Millipede.X64.fnOk_iff]
    simp only [stubAt]
    split
    · rename_i sg hsg
      have := hfit sg (by simpa using hsg)
      simp only [stubOf, List.length_replicate]
      exact ⟨⟨this.1, by omega⟩, hk, Or.inr (by omega)⟩
    · exact ⟨⟨by decide, by decide⟩, hk, Or.inr (by decide)⟩
  have hc : (stubAt (P.out.imports.toArray[·]?) (·.frame) g).code = [] := by
    simp only [stubAt]; split <;> rfl
  simp only [Sel.selFn, hok, ite_true, hc, Sel.selCode, bind, Except.bind, pure, Except.pure,
    Part.stubFn]

/-- The view of a compiled module with a function of its own and with the data region of `m`
bytes is selected, with the module's live sets, to the stubs' entry sequences followed by the
functions and buffers the module's emit selected, when the frame and returned words of each import
are within x64's limits. An import's signature records the frame of a function its own module
selected and at most two returned words, which the contract allows. -/
theorem Part.viewSelect {P : Part} (hs : P.Selected) (hne : P.ps.p ≠ [])
    (hfit : ∀ (g : Nat) (sg : Mod.Sig), P.out.imports[g]? = some sg → sg.frame < 2 ^ 24 ∧ sg.rets ≤ 2)
    (m : Nat) : Sel.select (P.selV m) (P.viewM m) = .ok (P.selProg m) := by
  have hk := Part.kc hs hne
  have hst : ∀ n, n ≤ P.base → Sel.selFns (P.selV m) (P.viewM m) 0
      ((List.range n).map (stubAt (P.out.imports.toArray[·]?) (·.frame))) =
        .ok ((List.range n).map (P.stubFn m), []) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.map_append, selFns_append, ih (by omega)]
      simp only [List.length_map, List.length_range, Nat.zero_add, List.map_cons, List.map_nil,
        Sel.selFns, P.selFn_stub m hk (hfit n), bind, Except.bind, pure, Except.pure,
        List.append_nil]
  have hown := selFns_of_mapM (D' := P.selV m) (P' := P.viewM m) P.ps.p P.base P.sel
    (fun j fn r hj h => by rw [P.selFn_own m hj]; exact h) hs
  have hlen : (P.viewM m).main < (P.viewM m).funs.length := by
    have : 0 < P.ps.p.length := List.length_pos_iff.2 hne
    simp [viewP, view]; omega
  have hf : (viewP P.out P.ps).funs =
      (List.range P.base).map (stubAt (P.out.imports.toArray[·]?) (·.frame)) ++ P.ps.p := rfl
  have hlen' : (viewP P.out P.ps).main <
      ((List.range P.base).map (stubAt (P.out.imports.toArray[·]?) (·.frame)) ++ P.ps.p).length :=
    hf ▸ hlen
  have hx : (P.selV m).extraFns = [] := rfl
  have hb : (P.selV m).extraBss = [] := rfl
  simp only [Sel.select, hf, hlen', ↓reduceIte, selFns_append, hst P.base (Nat.le_refl _),
    List.length_map, List.length_range, Nat.zero_add, hown, bind, Except.bind, pure, Except.pure,
    Part.selProg, hx, hb, List.append_nil, List.nil_append]

/-- A compiled module's view, with the data region of `m` bytes, is a selection with the live sets
the module's compile computed, under the standard convention, when the module has a function of its
own, each import's frame and returned words are within x64's limits and each import's live set at
entry lies in the argument locations. The second holds of an import whose own module selected it
and that returns at most two words; the third holds because its own module checked it. -/
theorem Part.selectedWith {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps)
    (hs : P.Selected) (hne : P.ps.p ≠ []) (ha : P.o.abi = true)
    (hfit : ∀ (g : Nat) (sg : Mod.Sig), P.out.imports[g]? = some sg → sg.frame < 2 ^ 24 ∧ sg.rets ≤ 2)
    (himp : ∀ (g : Nat) (sg : Mod.Sig), P.out.imports[g]? = some sg → ∀ x ∈ sg.live,
      P.k ≤ x ∧ x < P.k + Compile.x64C P.o) (m : Nat) :
    Millipede.X64.SelectedWith P.k (Compile.x64C P.o) P.o.selX64 (.fixed P.ps.lv) (P.viewM m)
      (P.selProg m) := by
  have hlv : (RegAlloc.LiveFn.fixed P.ps.lv).live (P.viewM m) = some P.ps.lv := by
    simp only [RegAlloc.LiveFn.fixed, M.viewCheck hne m, ite_true]
  refine ⟨?_, fun _ => ?_, ?_, fun hm => ?_⟩
  · rw [hlv]; exact Part.viewSelect hs hne hfit m
  · rw [hlv]; exact M.viewArgs ha himp m
  · rw [hlv]; exact M.viewClob m
  · have hg := M.guard
    simp only [x64Tgt, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Nat.not_le] at hg
    rcases hg with hg | hg
    · simp [Compile.Options.selX64, hg] at hm
    · exact hg

end Millipede.Comp.X64
