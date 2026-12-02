module

public import Millipede.Link.SrcWords
public import Millipede.Link.SrcLin
public import Millipede.Link.OpenRenum
public import Millipede.Link.SrcPass
public import Millipede.Link.SrcImps

@[expose] public section

/-!
# The program an export's open lowering runs in

The lowering's facts about an export's body hold in the linearized table of the whole program with
the added functions, where every function the body calls is real code. That program, `openProg`,
also ends in the entry function, whose code ends in a jump to itself. A module's view numbers its
functions by the split, with a stub for each import, and the driver's check `Mod.openCheck` decides
per module that the view renumbers into `openProg` by name, with the number `openRenOf` gives each
function of the view. The imports of `openProg` are the view's, at their new numbers (`openImps`).

Theorem map:
- `Mod.openCheck_fn`: what the check states about one own function of the view.
- `openImps_import` and `openImps_kept`: the imports at the new numbers are the view's imports, and
  the number of a kept function is no import.
- `Mod.openCheck_renum`: a module that passes the check renumbers into the program, from the two
  lemmas above.
- `driverSplit_open`: the driver runs the check on every module it gives.
- `Mod.openEntryCheck_fn` and `Mod.openCheck_renumEntry`: a module that also passes
  `Mod.openEntryCheck` renumbers into the program with its entry function kept, sent to the
  program's entry function; `driverSplit_openEntry`: the driver runs that check on every module.
- `openProg_entry`: an export that is an added function is compiled in `openProg` at the new number
  of its module function, and `openProg` holds a self-jump, from `extrasHoist`, `Part.exportFn` and
  `nameFns_index`; `openLower_prog` adds the renumbering for a compiled module of the driver.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The whole program's linearized functions with the functions `extras` added to the lowered
program `l`: the table's functions, then the entry function. This is data. -/
def openFuns (extras : FnTable) (l : Compile.Lowered) : List Lin.Fn :=
  (Lin.linearizeTab (Mod.withExtras [] extras l).tab 0).funs

/-- The program in which an export's body runs open: the whole program's linearized functions with
the added functions `extras`, and a data region of `M` bytes. This is data. -/
def openProg (extras : FnTable) (l : Compile.Lowered) (M : Nat) : Lin.Prog :=
  { Lin.linearizeTab (Mod.withExtras [] extras l).tab 0 with mem := M }

/-- The number in `openProg` of each function of the view of module `s`, as the driver's check
`Mod.openCheck` reads it: by name, a private copy by the name of the function it copies. -/
def openRenOf (modOf : String → String) (top : String) (o : Compile.Options) (extras : FnTable)
    (l : Compile.Lowered) (s : Mod.Src) : Nat → Nat :=
  Mod.openRen (Mod.openIdx (openFuns extras l))
    (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).origOf s.imports s.lin

/-- The imports of the renumbered program: number `n` is the import `I g` of the first of the
`base` imports `g` that `renumbering` sends to `n`, and no import otherwise. This is data. -/
def openImps (renumbering : Nat → Nat) (base : Nat) (I : ImpMap) : ImpMap := fun n =>
  match (List.range base).find? (fun g => renumbering g == n) with
  | some g => I g
  | none => none

/-- The Flat body of an added function `f` as the table lowering hoists it: `f`'s body lowered in
the tail mode of a plain call, at the code position of a plain call's callee. This is data. -/
def exportBody (f : FnDef) : Stmt := lowerM f.body (calleeTm f.body) (calleePos f)

/-- What the check `Mod.openCheck` states about an own function `fn` at position `k` of a module
with `base` imports, other than the entry function: its new number is below `n` and no import's,
the function there has its name or the name it copies and is `fn` with its calls renumbered, and
it calls imports and kept functions only. This is proof-only evidence. -/
structure OpenFnFacts (funs : List Lin.Fn) (n : Nat) (origOf : String → String) (base : Nat)
    (keep : Nat → Bool) (renumbering : Nat → Nat) (k : Nat) (fn : Lin.Fn) : Prop where
  /-- the new number is one of the table's -/
  lt : renumbering (base + k) < n
  /-- no import has the new number -/
  notImport : ∀ g, g < base → renumbering g ≠ renumbering (base + k)
  /-- the function at the new number is `fn` renumbered, under its name or the name it copies -/
  fnAt : ∃ fn', funs[renumbering (base + k)]? = some fn' ∧ fn'.name = Mod.origName origOf fn.name ∧
    fn' = fn.renN renumbering fn'.name
  /-- every call goes to an import or a kept function -/
  calls : ∀ g args d, Lin.Instr.call g args d ∈ fn.code → g < base ∨ keep g = true

/-- A module that passes the check gives each of its own functions other than the entry function
the facts of `OpenFnFacts`, read off the check's clause for that function. -/
theorem Mod.openCheck_fn {funs : List Lin.Fn} {n : Nat} {idx : Std.HashMap String Nat}
    {origOf : String → String} {refs : List String} {s : Mod.Src}
    (h : Mod.openCheck funs n idx origOf refs s = true) {k : Nat}
    {fn : Lin.Fn} (hk : s.lin[k]? = some fn)
    (hkeep : Mod.openKeep s.imports.length s.lin (s.imports.length + k) = true) :
    OpenFnFacts funs n origOf s.imports.length (Mod.openKeep s.imports.length s.lin)
      (Mod.openRen idx origOf s.imports s.lin) k fn := by
  simp only [Mod.openCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hc := h.2 (fn, k) (List.mk_mem_zipIdx_iff_getElem?.2 hk)
  simp only [hkeep, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hlt, hni⟩, hm⟩ := hc
  -- the function at the new number
  split at hm
  · rename_i fn' hfn'
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
    obtain ⟨⟨⟨⟨hname, hfr⟩, hcode⟩, hret⟩, hcalls⟩ := hm
    refine ⟨hlt, hni, ⟨fn', by simpa using hfn', hname, ?_⟩, ?_⟩
    · cases fn'; cases fn; simp_all [Lin.Fn.renN]
    · intro g args d hcall
      have := hcalls _ hcall
      simpa using this
  · cases hm

/-- The new number of import `g` holds import `g`, when the imports have distinct new numbers. -/
theorem openImps_import {renumbering : Nat → Nat} {base : Nat} {I : ImpMap} {g : Nat}
    (hnd : ((List.range base).map renumbering).Nodup) (hg : g < base) :
    openImps renumbering base I (renumbering g) = I g := by
  unfold openImps
  cases hf : (List.range base).find? (fun g' => renumbering g' == renumbering g) with
  | none =>
    exact absurd (List.find?_eq_none.1 hf g (List.mem_range.2 hg)) (by simp)
  | some g' =>
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    simp only
    have hg' := List.mem_range.1 hm
    rw [hnd.eq_of_getElem?_eq (i := g') (j := g) (by simpa using hg')
      (by simp [hg', hg, he])]

/-- A number that no import has holds no import. -/
theorem openImps_kept {renumbering : Nat → Nat} {base : Nat} {I : ImpMap} {n : Nat}
    (hn : ∀ g, g < base → renumbering g ≠ n) : openImps renumbering base I n = none := by
  unfold openImps
  cases hf : (List.range base).find? (fun g' => renumbering g' == n) with
  | none => rfl
  | some g' =>
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    exact absurd he (hn g' (List.mem_range.1 (List.mem_of_find?_eq_some hf)))

/-- A kept function of a module's view is an own function other than the entry function. -/
theorem Mod.openKeep_spec {base : Nat} {own : List Lin.Fn} {g : Nat} (h : Mod.openKeep base own g = true) :
    base ≤ g ∧ ∃ fn, own[g - base]? = some fn := by
  simp only [Mod.openKeep, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  split at h
  · exact ⟨_, by assumption⟩
  · simp at h

/-- The view of a module that passes the check renumbers into a program whose functions are the
checked ones, with the imports `I` of the view at their new numbers, when exactly the module's
imports are imports of `I`. Each kept function is at its new number renumbered
(`Mod.openCheck_fn`), and a call of an import finds it at its new number because the imports have
distinct new numbers (`openImps_import`), while a call of a kept function finds no import there
(`openImps_kept`). -/
theorem Mod.openCheck_renum {funs : List Lin.Fn} {n : Nat} {idx : Std.HashMap String Nat}
    {origOf : String → String} {refs : List String} {s : Mod.Src}
    (h : Mod.openCheck funs n idx origOf refs s = true)
    {Q : Lin.Prog} (hQ : Q.funs = funs) {M : Nat} (hM : Q.mem = M) {stub : Nat → Lin.Fn} {I : ImpMap}
    (hI : ∀ g, (I g).isSome = decide (g < s.imports.length)) :
    OpenRenum { Mod.view s.imports.length stub s.lin with mem := M } Q I
      (openImps (Mod.openRen idx origOf s.imports s.lin) s.imports.length I)
      (Mod.openRen idx origOf s.imports s.lin) (Mod.openKeep s.imports.length s.lin) := by
  have hnd : ((List.range s.imports.length).map (Mod.openRen idx origOf s.imports s.lin)).Nodup := by
    simp only [Mod.openCheck, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  -- the facts of a kept function, by its number in the view
  have hfacts : ∀ i, Mod.openKeep s.imports.length s.lin i = true → ∃ fn,
      s.lin[i - s.imports.length]? = some fn ∧
      OpenFnFacts funs n origOf s.imports.length (Mod.openKeep s.imports.length s.lin)
        (Mod.openRen idx origOf s.imports s.lin) (i - s.imports.length) fn := by
    intro i hk
    obtain ⟨hle, fn, hfn⟩ := Mod.openKeep_spec hk
    refine ⟨fn, hfn, Mod.openCheck_fn h hfn ?_⟩
    rwa [Nat.add_sub_cancel' hle]
  have hview : ∀ i fn, Mod.openKeep s.imports.length s.lin i = true →
      ({ Mod.view s.imports.length stub s.lin with mem := M } : Lin.Prog).funs[i]? = some fn →
      s.lin[i - s.imports.length]? = some fn := by
    intro i fn hk hfn
    have hle := (Mod.openKeep_spec hk).1
    simpa [Mod.view_get, show ¬ i < s.imports.length by omega] using hfn
  refine ⟨fun i hk => ?_, fun i fn hk hfn => ?_, hM, fun i fn hk hfn g args d hc => ?_⟩
  · -- a kept function exists
    obtain ⟨hle, fn, hfn⟩ := Mod.openKeep_spec hk
    simp [Mod.view_get, show ¬ i < s.imports.length by omega, hfn]
  · -- a kept function sits at its new number renumbered
    obtain ⟨fn₀, hfn₀, F⟩ := hfacts i hk
    rw [hview i fn hk hfn] at hfn₀; cases hfn₀
    obtain ⟨fn', hq, -, heq⟩ := F.fnAt
    rw [Nat.add_sub_cancel' (Mod.openKeep_spec hk).1] at hq
    exact ⟨fn'.name, by rw [hQ, hq]; exact congrArg some heq⟩
  · -- a call goes to an import at its new number or to a kept function
    obtain ⟨fn₀, hfn₀, F⟩ := hfacts i hk
    rw [hview i fn hk hfn] at hfn₀; cases hfn₀
    rcases F.calls g args d hc with hg | hg
    · refine ⟨openImps_import hnd hg, fun hnone => ?_⟩
      have := hI g; rw [hnone] at this; simp at this; omega
    · obtain ⟨fng, hfng, Fg⟩ := hfacts g hg
      have hle := (Mod.openKeep_spec hg).1
      have hnot := Fg.notImport
      rw [Nat.add_sub_cancel' hle] at hnot
      refine ⟨?_, fun _ => hg⟩
      rw [openImps_kept hnot]
      have := hI g
      cases hIg : I g
      · rfl
      · rw [hIg] at this; simp at this; omega

/-- Renaming the calls of a function by two renumberings that agree on every function it calls
gives the same function. -/
theorem Lin.Fn.renN_congr {r r' : Nat → Nat} {fn : Lin.Fn} (n : String)
    (h : ∀ g args d, Lin.Instr.call g args d ∈ fn.code → r g = r' g) : fn.renN r n = fn.renN r' n := by
  simp only [Lin.Fn.renN, Lin.Fn.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun i hi => ?_, trivial⟩
  cases i with
  | call g args d => simp [Lin.Instr.ren, h _ _ _ hi]
  | _ => rfl

/-- What `Mod.openEntryCheck` states about the entry function `fn` of a module: function `n` of the
checked functions is `fn` with its calls renumbered, and `fn` calls only imports and kept
functions. -/
theorem Mod.openEntryCheck_fn {funs : List Lin.Fn} {n : Nat} {idx : Std.HashMap String Nat}
    {origOf : String → String} {s : Mod.Src} (h : Mod.openEntryCheck funs n idx origOf s = true)
    {fn : Lin.Fn} (hfn : fn ∈ s.lin) (hname : fn.name = Mod.entrySym) :
    ∃ fn', funs[n]? = some fn' ∧ fn' = fn.renN (Mod.openRen idx origOf s.imports s.lin) fn'.name ∧
      ∀ g args d, Lin.Instr.call g args d ∈ fn.code →
        g < s.imports.length ∨ Mod.openKeep s.imports.length s.lin g = true := by
  simp only [Mod.openEntryCheck, List.all_eq_true] at h
  have hc := h fn hfn
  simp only [hname, bne_self_eq_false, Bool.false_or] at hc
  split at hc
  · rename_i fn' hfn'
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hfr, hcode⟩, hret⟩, hcalls⟩ := hc
    refine ⟨fn', hfn', ?_, fun g args d hcall => by simpa using hcalls _ hcall⟩
    cases fn'; cases fn; simp_all [Lin.Fn.renN]
  · cases hc

/-- The renumbering `Mod.openRen` with the module's own function `e` sent to `n`. -/
def entryRen (renumbering : Nat → Nat) (e n : Nat) : Nat → Nat := fun g => if g = e then n else renumbering g

/-- The view of a module that passes both checks renumbers into a program whose functions are the
checked ones with its entry function kept too, sent to function `n`. A kept function calls no
entry function, because the check keeps none and the entry function is no import, so its calls are
renumbered as before (`Lin.Fn.renN_congr`); the entry function sits at `n` renumbered and calls
imports and kept functions only (`Mod.openEntryCheck_fn`). -/
theorem Mod.openCheck_renumEntry {funs : List Lin.Fn} {n : Nat} {idx : Std.HashMap String Nat}
    {origOf : String → String} {refs : List String} {s : Mod.Src}
    (h : Mod.openCheck funs n idx origOf refs s = true) (he : Mod.openEntryCheck funs n idx origOf s = true)
    {Q : Lin.Prog} (hQ : Q.funs = funs) {M : Nat} (hM : Q.mem = M) {stub : Nat → Lin.Fn} {I : ImpMap}
    (hI : ∀ g, (I g).isSome = decide (g < s.imports.length)) {kE : Nat} {fnE : Lin.Fn}
    (hkE : s.lin[kE]? = some fnE) (hname : fnE.name = Mod.entrySym) :
    OpenRenum { Mod.view s.imports.length stub s.lin with mem := M } Q I
      (openImps (Mod.openRen idx origOf s.imports s.lin) s.imports.length I)
      (entryRen (Mod.openRen idx origOf s.imports s.lin) (s.imports.length + kE) n)
      (fun g => Mod.openKeep s.imports.length s.lin g || g == s.imports.length + kE) := by
  have R := Mod.openCheck_renum h hQ hM (stub := stub) hI
  have hnd : ((List.range s.imports.length).map (Mod.openRen idx origOf s.imports s.lin)).Nodup := by
    simp only [Mod.openCheck, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  -- the entry function is not kept by the check
  have hkE0 : Mod.openKeep s.imports.length s.lin (s.imports.length + kE) = false := by
    simp [Mod.openKeep, hkE, hname]
  -- a function that is an import or kept by the check is not the entry function
  have hne : ∀ g, (g < s.imports.length ∨ Mod.openKeep s.imports.length s.lin g = true) →
      entryRen (Mod.openRen idx origOf s.imports s.lin) (s.imports.length + kE) n g =
        Mod.openRen idx origOf s.imports s.lin g := by
    intro g hg
    have : g ≠ s.imports.length + kE := by
      rintro rfl; rcases hg with hg | hg
      · omega
      · rw [hkE0] at hg; cases hg
    simp [entryRen, this]
  -- every call of a function kept by the check goes to an import or a kept function
  have hcallK : ∀ i fn, Mod.openKeep s.imports.length s.lin i = true →
      ({ Mod.view s.imports.length stub s.lin with mem := M } : Lin.Prog).funs[i]? = some fn →
      ∀ g args d, Lin.Instr.call g args d ∈ fn.code →
        g < s.imports.length ∨ Mod.openKeep s.imports.length s.lin g = true := by
    intro i fn hk hfn g args d hc
    obtain ⟨-, hk'⟩ := R.calls i fn hk hfn g args d hc
    cases hIg : I g with
    | none => exact .inr (hk' hIg)
    | some _ => have := hI g; rw [hIg] at this; simp at this; exact .inl this
  obtain ⟨fn', hfn', heq, hcalls⟩ := Mod.openEntryCheck_fn he (List.mem_of_getElem? hkE) hname
  have hview : ({ Mod.view s.imports.length stub s.lin with mem := M } : Lin.Prog).funs[s.imports.length + kE]? =
      some fnE := by
    show (Mod.view s.imports.length stub s.lin).funs[s.imports.length + kE]? = some fnE
    rw [Mod.view_get]; simpa [show ¬ s.imports.length + kE < s.imports.length by omega] using hkE
  -- the entry function's calls find imports at their new numbers, or no import at a kept function
  have hcallE : ∀ g, (g < s.imports.length ∨ Mod.openKeep s.imports.length s.lin g = true) →
      openImps (Mod.openRen idx origOf s.imports s.lin) s.imports.length I
        (Mod.openRen idx origOf s.imports s.lin g) = I g ∧
      (I g = none → Mod.openKeep s.imports.length s.lin g = true) := by
    intro g hg
    rcases hg with hg | hg
    · refine ⟨openImps_import hnd hg, fun hnone => ?_⟩
      have := hI g; rw [hnone] at this; simp at this; omega
    · obtain ⟨hle, fng, hfng⟩ := Mod.openKeep_spec hg
      have Fg := Mod.openCheck_fn h hfng (by rwa [Nat.add_sub_cancel' hle])
      have hnot := Fg.notImport
      rw [Nat.add_sub_cancel' hle] at hnot
      refine ⟨?_, fun _ => hg⟩
      rw [openImps_kept hnot]
      have := hI g
      cases hIg : I g
      · rfl
      · rw [hIg] at this; simp at this; omega
  refine ⟨fun i hk => ?_, fun i fn hk hfn => ?_, R.mem, fun i fn hk hfn g args d hc => ?_⟩
  · -- a kept function exists
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with hk | rfl
    · exact R.exists_fn i hk
    · rw [hview]; rfl
  · -- a kept function sits at its new number renumbered
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with hk | rfl
    · obtain ⟨nm, hq⟩ := R.funs i fn hk hfn
      refine ⟨nm, ?_⟩
      rw [hne i (.inr hk), hq, Lin.Fn.renN_congr nm fun g args d hc => (hne g (hcallK i fn hk hfn g args d hc)).symm]
    · rw [hview] at hfn; cases hfn
      refine ⟨fn'.name, ?_⟩
      rw [show entryRen (Mod.openRen idx origOf s.imports s.lin) (s.imports.length + kE) n
          (s.imports.length + kE) = n by simp [entryRen], hQ, hfn',
        Lin.Fn.renN_congr _ fun g args d hc => hne g (hcalls g args d hc)]
      exact congrArg some heq
  · -- a call goes to an import at its new number or to a kept function
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    have hg : g < s.imports.length ∨ Mod.openKeep s.imports.length s.lin g = true := by
      rcases hk with hk | rfl
      · exact hcallK i fn hk hfn g args d hc
      · rw [hview] at hfn; cases hfn; exact hcalls g args d hc
    rw [hne g hg]
    obtain ⟨h1, h2⟩ := hcallE g hg
    exact ⟨h1, fun hn => by simp [h2 hn]⟩

/-- The driver runs `Mod.openCheck` on every module it gives, against the whole program's
linearized functions with the added functions, from the lowered program `l`. -/
theorem driverSplit_open {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    ∃ l, Compile.lowerAt (Mod.optimized o t p) = .ok l ∧ ∀ s ∈ srcs,
      Mod.openCheck (openFuns extras l) (Mod.withExtras [] extras l).tab.funs.length
        (Mod.openIdx (openFuns extras l))
        (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).origOf
        (extras.flatMap fun f => f.body.refCallees extras) s = true := by
  unfold Mod.driverSplit at h
  obtain ⟨l, hl, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, -, hc, rfl⟩ := unless4_ok h
  exact ⟨l, hl, fun s hs => (Bool.and_eq_true _ _ ▸ List.all_eq_true.1 hc s hs).1⟩

/-- The driver's added functions leave the lowered program's functions at their numbers
(`Mod.keepsTab`), and the optimized program passes no references to an added function
(`Mod.extrasByValue`). -/
theorem driverSplit_keepsTab {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    ∃ l, Compile.lowerAt (Mod.optimized o t p) = .ok l ∧
      Mod.keepsTab l (Mod.withExtras [] extras l).tab = true ∧
      Mod.extrasByValue extras (Mod.optimized o t p) = true := by
  unfold Mod.driverSplit at h
  obtain ⟨l, hl, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, hk, -, rfl⟩ := unless4_ok h
  exact ⟨l, hl, (Bool.and_eq_true _ _ ▸ hk)⟩

/-- The driver runs `Mod.openEntryCheck` on every module it gives, against the whole program's
linearized functions with the added functions, from the lowered program `l`. -/
theorem driverSplit_openEntry {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    ∃ l, Compile.lowerAt (Mod.optimized o t p) = .ok l ∧ ∀ s ∈ srcs,
      Mod.openEntryCheck (openFuns extras l) (Mod.withExtras [] extras l).tab.funs.length
        (Mod.openIdx (openFuns extras l))
        (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).origOf s = true := by
  unfold Mod.driverSplit at h
  obtain ⟨l, hl, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, -, hc, rfl⟩ := unless4_ok h
  exact ⟨l, hl, fun s hs => (Bool.and_eq_true _ _ ▸ List.all_eq_true.1 hc s hs).2⟩

/-- The facts about `openProg` that an export's open lowering needs: the view renumbers into it,
the export's function is kept, `openProg` holds the export's body compiled at the function's new
number with the return operands `ret`, and it holds a self-jump. This is proof-only evidence. -/
structure OpenProgFacts (V Q : Lin.Prog) (I J : ImpMap) (renumbering : Nat → Nat) (keep : Nat → Bool)
    (g : Nat) (body : Stmt) (ret : List Operand) (frame : Nat) : Prop where
  /-- the view renumbers into the program -/
  renum : OpenRenum V Q I J renumbering keep
  /-- the export's function is kept -/
  kept : keep g = true
  /-- the program holds the body compiled at the function's new number -/
  entry : ∃ lfn, Lin.EntryCode Q (renumbering g) lfn body ∧ lfn.ret = ret
  /-- the program holds a self-jump -/
  selfJump : ∃ jf jpc, Lin.CodeAt Q jf jpc [.jmp jpc]
  /-- the function at the new number has the declared frame `frame` and exactly the hoisted body
  followed by `ret` as its code -/
  whole : ∃ (lfn : Lin.Fn) (fs : List Flat.Tab.Fn), Q.funs[renumbering g]? = some lfn ∧
    Lin.Agrees (Flat.Tab.hoistS body fs).2 Q ∧ lfn.frame = frame ∧
    lfn.code = Lin.linT (Flat.Tab.hoistS body fs).1 0 ++ [.ret]

/-- For an export of a compiled module of the driver that is an added function, the module's view
before the passes renumbers into `openProg`, which holds the export's body compiled at the new
number of the export's function and a self-jump. The table lowering adds the export's hoisted body
as table function `g` (`extrasHoist`); the module's function of the export is a table function of
the same name (`Part.exportFn`), and the driver's check finds a table function of that name at its
new number, which is `g` because the naming gives no other function that name (`nameFns_index`).
The entry function of `openProg` ends in a jump to itself. -/
theorem openLower_prog {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {sg : Mod.Sig} {l : Compile.Lowered} {M : Nat} {I : List Imp}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts)) (hP : P ∈ parts)
    (hC : P.Compiled) (hx : extras.get? src.fn.name = some src.fn) (hcoh : extras.Coh)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = src.fn.name)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p) = .ok l) (hlen : I.length = P.base) :
    OpenProgFacts (P.viewPre M) (openProg extras l M) (Imp.ofList (impsBefore P.passes.maps I))
      (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)))
      (openRenOf modOf top o extras l P.s) (Mod.openKeep P.s.imports.length P.s.lin) (P.base + j)
      (exportBody src.fn) (calleeRetOps src.fn.body) (calleeOf src.fn.name src.fn.body).frame := by
  -- the driver's check of the module
  obtain ⟨l', hl', hall⟩ := driverSplit_open hsplit
  rw [hl] at hl'; cases hl'
  have hck := hall P.s (by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hP)
  have hbase : P.base = P.s.imports.length := hC.run.base
  -- the added function's facts
  obtain ⟨hnamed, -⟩ := driverSplit_split hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  obtain ⟨hnodup, hallx⟩ := hnamed
  have hf : src.fn ∈ extras := List.mem_of_find?_eq_some hx
  obtain ⟨⟨⟨⟨hmem, -⟩, hent⟩, hhash⟩, hpct⟩ := hallx src.fn hf
  have hxall : ∀ f' ∈ extras, FnTable.get? ([] ++ extras) f'.name = some f' := fun f' hf' => by
    simpa using FnTable.get?_of_mem extras (List.pairwise_map.mp hnodup) f' hf'
  obtain ⟨g, fn, fs, hfs, hg, hfix, hbody, hfnname, hret, _hw, hfr⟩ :=
    extrasHoist [] extras l src.fn [] 0 (by simpa using hcoh) hxall hf hmem
  have hB : lowerM src.fn.body (calleeTm src.fn.body)
      ((exportShape src.fn.params src.fn.ret (wordKinds src.fn.params) src.fn.body.wordParam [] 0).code
        (kindFrame src.fn.params (wordKinds src.fn.params))) = exportBody src.fn := by
    simp only [exportBody, exportShape_code_callFrame, calleePos]
  rw [hB] at hfix hbody
  -- the table's functions agree with `openProg`
  have hA : Lin.Agrees fs (openProg extras l M) := by
    intro i e hi
    obtain ⟨n, hn, hname⟩ := Lin.nameFns_nameOf hi
    have hlt : i < (Flat.Tab.nameFns fs).length := (List.getElem?_eq_some_iff.1 hn).1
    refine ⟨Lin.linFn { e with name := n }, ?_, rfl, rfl, rfl, hname⟩
    simp only [openProg, Lin.linearizeTab, ← hfs]
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hn]; rfl
  -- the export's module function, kept, is at table function `g`
  obtain ⟨hj, hfname, hlin⟩ := Part.exportFn hC hexp hsrc (by simpa using hent)
  have hkeep : Mod.openKeep P.s.imports.length P.s.lin (P.s.imports.length + j) = true := by
    simp only [Mod.openKeep, Nat.add_sub_cancel_left, hlin]
    simpa [Lin.linFn, hfname] using hent
  have F := Mod.openCheck_fn hck hlin hkeep
  obtain ⟨fn', hq, hname', -⟩ := F.fnAt
  have hrg : openRenOf modOf top o extras l P.s (P.base + j) = g := by
    rw [hbase]
    show Mod.openRen (Mod.openIdx (openFuns extras l))
      (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).origOf P.s.imports P.s.lin
      (P.s.imports.length + j) = g
    have hlt := F.lt
    generalize Mod.openRen (Mod.openIdx (openFuns extras l))
      (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).origOf P.s.imports P.s.lin
      (P.s.imports.length + j) = r at hq hlt ⊢
    simp only [openFuns, Lin.linearizeTab] at hq
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, ← hfs] at hq
    cases hn : (Flat.Tab.nameFns fs)[r]? with
    | none => rw [hn] at hq; cases hq
    | some e =>
      rw [hn] at hq; cases hq
      refine nameFns_index hg (by rw [hfnname]; simpa using hhash) hn ?_
      rw [hfnname]
      have hpct' : '%' ∉ src.fn.name.toList := by simpa using hpct
      simpa [Lin.linFn, Mod.origName, hfname, hpct'] using hname'
  refine ⟨?_, by rw [hbase]; exact hkeep, ?_, ?_, ?_⟩
  · -- the renumbering, from the check
    have hv : P.viewPre M = { Mod.view P.s.imports.length
        (Mod.stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.s.lin with mem := M } := by
      simp only [Part.viewPre, Part.base, hbase]
    rw [hv]
    refine Mod.openCheck_renum (Q := openProg extras l M) (M := M) hck rfl rfl fun g' => ?_
    simp only [Imp.ofList, impsBefore, List.getElem?_mapIdx, Option.isSome_map]
    rw [← show I.length = P.s.imports.length from hlen.trans hbase]
    by_cases hg : g' < I.length <;> simp [hg]
  · -- the export's body at table function `g`
    rw [hrg]
    obtain ⟨lfn, hlfn, -, hcode, hlret, -⟩ := hA g fn hg
    refine ⟨lfn, ⟨hlfn, ⟨fs, by rw [hfix]; exact hA, lfn, hlfn, [.ret], by rw [hcode, hbody]; rfl⟩,
      lfn, hlfn, [], ?_⟩, by rw [hlret, hret]⟩
    rw [hcode, List.drop_left']
    · rfl
    · rw [Lin.linT_length, hbody, Lin.len_hoistS]
  · -- the entry function's self-jump
    generalize ht : (Mod.withExtras [] extras l).tab = tab
    refine ⟨tab.funs.length, tab.main.len,
      ⟨"main", tab.frame, Lin.linT tab.main 0 ++ [.jmp tab.main.len], []⟩, ?_, [], ?_⟩
    · simp [openProg, Lin.linearizeTab, ht]
    · simp [Lin.linT_length]
  · -- the export's function, whole
    rw [hrg]
    obtain ⟨lfn, hlfn, hlfr, hcode, -, -⟩ := hA g fn hg
    exact ⟨lfn, fs, hlfn, by rw [hfix]; exact hA, by rw [hlfr, hfr], by rw [hcode, hbody]⟩

/-- The callee map of the imports `J` of a Lin program with functions `funs`, keyed by name: a Flat
callee runs import `J n` for the first function `n` of `funs` with the callee's name, and no import
when no function has that name. This is data. -/
def openCalleeImps (funs : List Lin.Fn) (J : ImpMap) : Flat.Callee → Option Imp := fun c =>
  match funs.findIdx? (·.name == c.name) with
  | some n => J n
  | none => none

/-- Every import of `J` sits at a function of `funs` whose name holds no `#` and names no other
function of `funs` (`Lin.NameOf`), so a call compiled to an import's number is a call of a callee
of that name and of no other function's. This is proof-only evidence. -/
def ImpsNamed (funs : List Lin.Fn) (J : ImpMap) : Prop :=
  ∀ n im, J n = some im → ∃ fn, funs[n]? = some fn ∧ '#' ∉ fn.name.toList ∧
    ∀ i fi, i ≠ n → funs[i]? = some fi → ¬ Lin.NameOf fn.name fi.name

/-- A function `g` of `funs` whose name names the callee `c` (`Lin.NameOf`) has the import that the
name-keyed callee map gives `c`, when every import's function has a name no other function shares
(`ImpsNamed`): an import's function has exactly the callee's name, so it is the first of that name,
and a function that is not an import is not the first of its callee's name when that one is an
import's. -/
theorem openCalleeImps_named {funs : List Lin.Fn} {J : ImpMap} (hJ : ImpsNamed funs J) {g : Nat}
    {fn : Lin.Fn} {c : Flat.Callee} (hg : funs[g]? = some fn) (hno : Lin.NameOf c.name fn.name) :
    J g = openCalleeImps funs J c := by
  simp only [openCalleeImps]
  cases hJg : J g with
  | none =>
    -- the first function of the callee's name is no import's, or it would be `g`
    cases hf : funs.findIdx? (·.name == c.name) with
    | none => rfl
    | some n =>
      cases hJn : J n with
      | none => exact hJn.symm
      | some im =>
        exfalso
        obtain ⟨fnn, hfnn, -, hex⟩ := hJ n im hJn
        obtain ⟨hn, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
        have hnm : fnn.name = c.name := by
          rw [List.getElem?_eq_getElem hn] at hfnn; cases hfnn; simpa using hp
        by_cases hgn : g = n
        · subst hgn; rw [hJg] at hJn; cases hJn
        · exact hex g fn hgn hg (hnm ▸ hno)
  | some im =>
    -- the import's function has exactly the callee's name, so it is the first of that name
    obtain ⟨fn', hg', hhash, hex⟩ := hJ g im hJg
    rw [hg] at hg'; cases hg'
    have hnm : fn.name = c.name := by
      rcases hno with h | h
      · exact h
      · exact absurd (h.subset (by simp)) hhash
    cases hf : funs.findIdx? (·.name == c.name) with
    | none =>
      exfalso
      simpa [hnm] using List.findIdx?_eq_none_iff.1 hf fn (List.mem_of_getElem? hg)
    | some n =>
      obtain ⟨hn, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      by_cases hgn : n = g
      · subst hgn; exact hJg.symm
      · exfalso
        exact hex n _ hgn (List.getElem?_eq_getElem hn) (Or.inl (by simpa [hnm] using hp))

/-- The name-keyed callee map of a program's imports matches the calls of imports
(`Lin.ImpsMatch`), when every import's function has a name no other function shares (`ImpsNamed`),
because a compiled call's instruction calls a function whose name names the callee
(`Compiled.call_name`, `openCalleeImps_named`). -/
theorem impsMatch_named {P : Lin.Prog} {J : ImpMap} (hJ : ImpsNamed P.funs J) :
    Lin.ImpsMatch P (openCalleeImps P.funs J) J := by
  refine ⟨fun f pc name fr mem body ret args d g hcomp hcall => ?_⟩
  obtain ⟨fn, hg, hno⟩ := hcomp.call_name hcall
  exact openCalleeImps_named (c := ⟨name, fr, mem, body, ret⟩) hJ hg hno

/-- A module that passes `Mod.openCheck` has imports whose functions in the whole program have
names no other function shares (`ImpsNamed`), read off the check's part `Mod.openImpsNamed`. -/
theorem Mod.openCheck_named {funs : List Lin.Fn} {n : Nat} {idx : Std.HashMap String Nat}
    {origOf : String → String} {refs : List String} {s : Mod.Src}
    (h : Mod.openCheck funs n idx origOf refs s = true)
    (I : ImpMap) :
    ImpsNamed funs (openImps (Mod.openRen idx origOf s.imports s.lin) s.imports.length I) := by
  simp only [Mod.openCheck, Mod.openImpsNamed, Bool.and_eq_true, List.all_eq_true] at h
  intro m im hm
  unfold openImps at hm
  cases hf : (List.range s.imports.length).find?
      (fun g => Mod.openRen idx origOf s.imports s.lin g == m) with
  | none => rw [hf] at hm; cases hm
  | some g =>
    have hg := List.mem_of_find?_eq_some hf
    have hgm : Mod.openRen idx origOf s.imports s.lin g = m := by
      simpa using List.find?_some hf
    have hc := h.1.2 g hg
    rw [hgm] at hc
    split at hc
    · rename_i fn hfn
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hc
      refine ⟨fn, hfn, by simpa using hc.1.2, fun i fi hi hfi hno => ?_⟩
      have := hc.2 (fi, i) (List.mk_mem_zipIdx_iff_getElem?.2 hfi)
      rcases this with h1 | h1
      · exact hi h1
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h1
        rcases hno with h2 | h2
        · exact h1.1 h2
        · have hp := List.isPrefixOf_iff_prefix.2 h2
          rw [h1.2] at hp; cases hp
    · cases hc

/-- In a module that passes `Mod.openCheck`, the function at the new number of import `g` has the
import's name, which no call with reference arguments among `refs` calls. -/
theorem Mod.openCheck_import {funs : List Lin.Fn} {n : Nat} {idx : Std.HashMap String Nat}
    {origOf : String → String} {refs : List String} {s : Mod.Src}
    (h : Mod.openCheck funs n idx origOf refs s = true) {g : Nat} (hg : g < s.imports.length) :
    ∃ fn, funs[Mod.openRen idx origOf s.imports s.lin g]? = some fn ∧
      fn.name = s.imports.getD g "" ∧ fn.name ∉ refs := by
  simp only [Mod.openCheck, Mod.openImpsNamed, Bool.and_eq_true, List.all_eq_true] at h
  have hc := h.1.2 g (List.mem_range.2 hg)
  split at hc
  · rename_i fn hfn
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨fn, hfn, hc.1.1.1, by simpa using hc.1.1.2⟩
  · cases hc

/-- A hooked callee of the name-keyed callee map of the renumbered imports is an import `g`, whose
new number holds a function of the callee's name. -/
theorem openCalleeImps_some {funs : List Lin.Fn} {renumbering : Nat → Nat} {base : Nat}
    {I : ImpMap} {c : Flat.Callee} {im : Imp}
    (h : openCalleeImps funs (openImps renumbering base I) c = some im) :
    ∃ g fn, g < base ∧ I g = some im ∧ funs[renumbering g]? = some fn ∧ fn.name = c.name := by
  simp only [openCalleeImps] at h
  cases hf : funs.findIdx? (·.name == c.name) with
  | none => simp [hf] at h
  | some m =>
    simp only [hf] at h
    obtain ⟨hm, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
    unfold openImps at h
    cases hg : (List.range base).find? (fun g => renumbering g == m) with
    | none => rw [hg] at h; cases h
    | some g =>
      rw [hg] at h
      have hgm : renumbering g = m := by simpa using List.find?_some hg
      refine ⟨g, funs[m], List.mem_range.1 (List.mem_of_find?_eq_some hg), h, by
        rw [hgm, List.getElem?_eq_getElem hm], by simpa using hp⟩

/-- For a module of the driver's split, the name-keyed callee map of the imports of `openProg`, the
view's imports at their new numbers, matches the calls of imports in `openProg` (`Lin.ImpsMatch`),
from the driver's check `Mod.openCheck` (`Mod.openCheck_named`, `impsMatch_named`). -/
theorem openProg_impsMatch {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {l : Compile.Lowered} {M : Nat}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts)) (hP : P ∈ parts)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p) = .ok l) (I : ImpMap) :
    Lin.ImpsMatch (openProg extras l M)
      (openCalleeImps (openFuns extras l)
        (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length I))
      (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length I) := by
  obtain ⟨l', hl', hall⟩ := driverSplit_open hsplit
  rw [hl] at hl'; cases hl'
  have hck := hall P.s (by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hP)
  exact impsMatch_named (P := openProg extras l M) (Mod.openCheck_named hck I)

end Millipede.Comp.X64
