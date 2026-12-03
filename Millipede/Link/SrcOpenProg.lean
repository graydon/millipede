module

public import Millipede.Link.SrcLin
public import Millipede.Link.OpenRenum
public import Millipede.Link.SrcPass
public import Millipede.Link.SrcImps
public import Millipede.Link.SrcHoist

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
- `Mod.openEntryCheck_fn` and `Mod.openCheck_renumEntry`: a module that also passes
  `Mod.openEntryCheck` renumbers into the program with its entry function kept, sent to the
  program's entry function.
- `driverSplit_openChecked`: the driver runs both checks on every module it gives (`OpenChecked`).
  It, `driverSplit_named` and `driverSplit_keepsTab` read the driver's checks through `unless4_ok`.
- `Part.exportFn`: an export is its module's table function, from `expsOf_name`; `nameFns_index`
  finds a table function by a name without `#`, from `nameCounts_getD` and `two_le_countP`.
- `openLower_prog`: an export that is an added function is compiled in `openProg` at the new number
  of its module function, which the view renumbers into, and `openProg` holds a self-jump, from
  `extrasHoist`, `Part.exportFn` and `nameFns_index`.
- `exportWords`: an export that is an added function returning words takes the fixed words and one
  word per parameter, from `Part.exportFn`, `split_fns`, `privatize_fns`, `nameFns_words` and
  `extrasHoist`, with `driverSplit_split` reading the driver.
- `openProg_impsMatch`: the name-keyed callee map of `openProg`'s imports matches its calls of
  imports, from `Mod.openCheck_named` and `impsMatch_named`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The whole program's linearized functions with the functions `extras` added to the lowered
program `l`: the table's functions, then the entry function. This is data. -/
def openFuns (extras : FnTable) (l : Compile.Lowered) : List Lin.Fn :=
  (Lin.linearizeTab (Mod.withExtras [] extras l).tab l.mainData).funs

/-- The program in which an export's body runs open: the whole program's linearized functions with
the added functions `extras`, whose entry function has the lowered program's data block. This is
data. -/
def openProg (extras : FnTable) (l : Compile.Lowered) : Lin.Prog :=
  Lin.linearizeTab (Mod.withExtras [] extras l).tab l.mainData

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

/-- The Flat body of an added function `f` as the table lowering hoists it: the body of the callee
of a plain call of `f`, which puts its block's base in `BP` and runs `f`'s lowered body. This is
data. -/
def exportBody (f : FnDef) : Stmt := (calleeOf f.name f.body).body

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
    (h : Mod.openCheck funs n idx origOf refs s = true)
    {k : Nat} {fn : Lin.Fn} (hk : s.lin[k]? = some fn)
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
    obtain ⟨⟨⟨⟨⟨hname, hfr⟩, hd⟩, hcode⟩, hret⟩, hcalls⟩ := hm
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
    {Q : Lin.Prog} (hQ : Q.funs = funs) {stub : Nat → Lin.Fn} {I : ImpMap}
    (hI : ∀ g, (I g).isSome = decide (g < s.imports.length)) :
    OpenRenum (Mod.view s.imports.length stub s.lin) Q I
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
      (Mod.view s.imports.length stub s.lin).funs[i]? = some fn →
      s.lin[i - s.imports.length]? = some fn := by
    intro i fn hk hfn
    have hle := (Mod.openKeep_spec hk).1
    simpa [Mod.view_get, show ¬ i < s.imports.length by omega] using hfn
  refine ⟨fun i hk => ?_, fun i fn hk hfn => ?_, fun i fn hk hfn g args d hc => ?_⟩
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
    obtain ⟨⟨⟨⟨hfr, hd⟩, hcode⟩, hret⟩, hcalls⟩ := hc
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
    {Q : Lin.Prog} (hQ : Q.funs = funs) {stub : Nat → Lin.Fn} {I : ImpMap}
    (hI : ∀ g, (I g).isSome = decide (g < s.imports.length)) {kE : Nat} {fnE : Lin.Fn}
    (hkE : s.lin[kE]? = some fnE) (hname : fnE.name = Mod.entrySym) :
    OpenRenum (Mod.view s.imports.length stub s.lin) Q I
      (openImps (Mod.openRen idx origOf s.imports s.lin) s.imports.length I)
      (entryRen (Mod.openRen idx origOf s.imports s.lin) (s.imports.length + kE) n)
      (fun g => Mod.openKeep s.imports.length s.lin g || g == s.imports.length + kE) := by
  have R := Mod.openCheck_renum h hQ (stub := stub) hI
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
      (Mod.view s.imports.length stub s.lin).funs[i]? = some fn →
      ∀ g args d, Lin.Instr.call g args d ∈ fn.code →
        g < s.imports.length ∨ Mod.openKeep s.imports.length s.lin g = true := by
    intro i fn hk hfn g args d hc
    obtain ⟨-, hk'⟩ := R.calls i fn hk hfn g args d hc
    cases hIg : I g with
    | none => exact .inr (hk' hIg)
    | some _ => have := hI g; rw [hIg] at this; simp at this; exact .inl this
  obtain ⟨fn', hfn', heq, hcalls⟩ := Mod.openEntryCheck_fn he (List.mem_of_getElem? hkE) hname
  have hview : (Mod.view s.imports.length stub s.lin).funs[s.imports.length + kE]? = some fnE := by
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
  refine ⟨fun i hk => ?_, fun i fn hk hfn => ?_, fun i fn hk hfn g args d hc => ?_⟩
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

/-! ## What the driver checks -/

/-- Four checks followed by a result give that result only when all four hold. -/
theorem unless4_ok {α : Type} {a b c d : Bool} {e1 e2 e3 e4 : String} {x y : α}
    (h : (do
      unless a do throw e1
      unless b do throw e2
      unless c do throw e3
      unless d do throw e4
      pure x : Except String α) = .ok y) : a = true ∧ b = true ∧ c = true ∧ d = true ∧ x = y := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The driver accepts its added functions with `Mod.extrasNamed`. -/
theorem driverSplit_named {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) : Mod.extrasNamed extras = true := by
  unfold Mod.driverSplit at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  unfold Mod.checkExtras at hc
  split at hc
  · assumption
  · cases hc

/-- The driver's added functions leave the lowered program's functions at their numbers
(`Mod.keepsTab`), and the optimized program passes no references to an added function
(`Mod.extrasByValue`). -/
theorem driverSplit_keepsTab {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    ∃ l, Compile.lowerAt (Mod.optimized o t p (extras.map (·.name))) = .ok l ∧
      Mod.keepsTab l (Mod.withExtras [] extras l).tab = true ∧
      Mod.extrasByValue extras (Mod.optimized o t p (extras.map (·.name))) = true := by
  unfold Mod.driverSplit at h
  obtain ⟨l, hl, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, hk, -, rfl⟩ := unless4_ok h
  exact ⟨l, hl, (Bool.and_eq_true _ _ ▸ hk)⟩

/-- What the driver's checks give of a module `s` against the whole program's linearized functions
with the added functions `extras`, from the lowered program `l`: `Mod.openCheck` and
`Mod.openEntryCheck` hold. This is proof-only evidence. -/
structure OpenChecked (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (l : Compile.Lowered) (s : Mod.Src) : Prop where
  /-- the view renumbers into the program -/
  check : Mod.openCheck (openFuns extras l) (Mod.withExtras [] extras l).tab.funs.length
    (Mod.openIdx (openFuns extras l))
    (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).origOf
    (extras.flatMap fun f => f.body.refCallees extras) s = true
  /-- the entry function, when the module holds it, renumbers into the program's -/
  entry : Mod.openEntryCheck (openFuns extras l) (Mod.withExtras [] extras l).tab.funs.length
    (Mod.openIdx (openFuns extras l))
    (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).origOf s = true

/-- The driver checks every module it gives against the whole program's linearized functions with
the added functions, whose entry function has the lowered program's data block (`OpenChecked`).
The driver's last check gives it, through `unless4_ok`. -/
theorem driverSplit_openChecked {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    ∃ l, Compile.lowerAt (Mod.optimized o t p (extras.map (·.name))) = .ok l ∧ ∀ s ∈ srcs, OpenChecked o modOf top extras l s := by
  unfold Mod.driverSplit at h
  obtain ⟨l, hl, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, -, hc, rfl⟩ := unless4_ok h
  refine ⟨l, hl, fun s hs => ?_⟩
  have := List.all_eq_true.1 hc s hs
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1, this.2⟩

/-! ## The module function of an export -/

/-- A list counts at least two elements meeting `p` when two different positions hold such elements. -/
theorem two_le_countP {α : Type} (p : α → Bool) : ∀ (l : List α) (i g : Nat) (a b : α),
    l[i]? = some a → l[g]? = some b → p a = true → p b = true → i ≠ g → 2 ≤ l.countP p
  | [], _, _, _, _, ha, _, _, _, _ => by simp at ha
  | x :: xs, 0, 0, _, _, _, _, _, _, hne => absurd rfl hne
  | x :: xs, 0, g + 1, a, b, ha, hb, hpa, hpb, _ => by
    have : 0 < xs.countP p := List.countP_pos_iff.2 ⟨b, List.mem_of_getElem? hb, hpb⟩
    have hx : p x = true := by simp at ha; rw [ha]; exact hpa
    simp only [List.countP_cons, hx, ↓reduceIte]; omega
  | x :: xs, i + 1, 0, a, b, ha, hb, hpa, hpb, _ => by
    have : 0 < xs.countP p := List.countP_pos_iff.2 ⟨a, List.mem_of_getElem? ha, hpa⟩
    have hx : p x = true := by simp at hb; rw [hb]; exact hpb
    simp only [List.countP_cons, hx, ↓reduceIte]; omega
  | x :: xs, i + 1, g + 1, a, b, ha, hb, hpa, hpb, hne => by
    have := two_le_countP p xs i g a b (by simpa using ha) (by simpa using hb) hpa hpb (by omega)
    simp only [List.countP_cons]; omega

/-- The count of name `n` that `Tab.fnNames` computes is the number of functions named `n`, added to
the count it starts from. -/
theorem nameCounts_getD (n : String) : ∀ (fs : List Flat.Tab.Fn) (m : Std.HashMap String Nat),
    (fs.foldl (fun m f => m.insert f.name (m.getD f.name 0 + 1)) m).getD n 0 =
      m.getD n 0 + fs.countP (·.name == n)
  | [], _ => by simp
  | f :: fs, m => by
    rw [List.foldl_cons, nameCounts_getD n fs, Std.HashMap.getD_insert, List.countP_cons]
    by_cases h : f.name = n <;> simp [h] <;> omega

/-- The only function of the named table `Tab.nameFns fs` that has the name of function `g` of
`fs`, a name without `#`, is function `g`. The naming only adds a `#` suffix, and only to a name
that two functions share. -/
theorem nameFns_index {fs : List Flat.Tab.Fn} {g i : Nat} {fn fn' : Flat.Tab.Fn} (hg : fs[g]? = some fn)
    (hhash : '#' ∉ fn.name.toList) (hi : (Flat.Tab.nameFns fs)[i]? = some fn')
    (hname : fn'.name = fn.name) : i = g := by
  have hi' : i < fs.length := by simpa [Flat.Tab.nameFns] using (List.getElem?_eq_some_iff.1 hi).1
  simp only [Flat.Tab.nameFns, List.getElem?_mapIdx, List.getElem?_eq_getElem hi', Option.map_some,
    Option.some.injEq] at hi
  subst hi
  simp only [Flat.Tab.fnNames, Array.getElem?_mapIdx, List.getElem?_toArray, List.getElem?_eq_getElem hi',
    Option.map_some, Option.getD_some] at hname
  split at hname
  · exfalso; apply hhash; rw [← hname]; simp [String.toList_append]
  · rename_i hc
    by_cases hig : i = g
    · exact hig
    · exfalso; apply hc
      rw [nameCounts_getD]
      have := two_le_countP (·.name == fs[i].name) fs i g fs[i] fn (List.getElem?_eq_getElem hi') hg
        (by simp) (by simp [hname]) hig
      simp; omega

/-- Export `j` of a module has the name of the module's function `j`. -/
theorem expsOf_name {base : Nat} {own : List Lin.Fn} {ps : Mod.Passes} {N : Sel.Cert} {stk : List Nat}
    {j : Nat} {sg : Mod.Sig} (h : (Mod.expsOf base own ps N stk)[j]? = some sg) :
    ∃ fo, own[j]? = some fo ∧ sg.name = fo.name := by
  simp only [Mod.expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  exact ⟨_, rfl, by subst h; rfl⟩

/-- Export `j` of a compiled module, whose signature names a function other than the entry
function, is the module's table function `j`, and its Lin function is that function linearized.
The module's Lin functions are its table functions linearized, followed only by the entry
function, which is named `entrySym`. -/
theorem Part.exportFn {P : Part} (run : Mod.ModRun (Mod.x64Tgt P.o) P.o P.s P.out P.passes) {j : Nat}
    {sg : Mod.Sig} {name : String} (hexp : P.out.exports[j]? = some sg) (hsg : sg.name = name)
    (hent : name ≠ Mod.entrySym) :
    ∃ hj : j < P.s.fns.length, P.s.fns[j].name = name ∧ P.s.lin[j]? = some (Lin.linFn P.s.fns[j]) := by
  rw [run.exports] at hexp
  obtain ⟨fo, hfo, hname⟩ := expsOf_name hexp
  have hj : j < P.s.fns.length := by
    -- past the table's functions is only the entry function
    refine Nat.lt_of_not_le fun hj => ?_
    simp only [Mod.Src.lin] at hfo
    rw [List.getElem?_append_right (by simpa using hj)] at hfo
    split at hfo
    · simp only [List.getElem?_singleton] at hfo
      split at hfo
      · cases hfo
        exact hent (hsg ▸ hname)
      · cases hfo
    · simp at hfo
  have hfj : fo = Lin.linFn P.s.fns[j] := by
    simp [Mod.Src.lin, List.getElem?_append_left, hj] at hfo; exact hfo.symm
  subst hfj
  exact ⟨hj, by rw [← hsg, hname]; rfl, by simp [Mod.Src.lin, List.getElem?_append_left, hj]⟩

/-- The table functions `fs` whose naming gives the table of the added functions agree with
`openProg`, which linearizes that table function by function. -/
theorem openProg_agrees {extras : FnTable} {l : Compile.Lowered} {fs : List Flat.Tab.Fn}
    (hfs : Flat.Tab.nameFns fs = (Mod.withExtras [] extras l).tab.funs) :
    Lin.Agrees fs (openProg extras l) := by
  intro i e hi
  obtain ⟨n, hn, hname⟩ := Lin.nameFns_nameOf hi
  have hlt : i < (Flat.Tab.nameFns fs).length := (List.getElem?_eq_some_iff.1 hn).1
  refine ⟨Lin.linFn { e with name := n }, ?_, rfl, rfl, rfl, hname, rfl⟩
  simp only [openProg, Lin.linearizeTab, ← hfs]
  rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hn]; rfl

/-- An added function `f` that returns words, of a program the driver splits, is a table function
of the table lowering (`extrasHoist`): the driver checks that the added functions are named apart
and pass `memOk`. -/
theorem driverSplit_hoist {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src} {f : FnDef}
    (hsplit : Mod.driverSplit o modOf top extras p t = .ok srcs) (hcoh : extras.Coh)
    (hx : extras.get? f.name = some f) (hwr : f.body.wordRet = true) (l : Compile.Lowered) :
    ∃ (g : Nat) (fn : Flat.Tab.Fn) (fs : List Flat.Tab.Fn),
      Flat.Tab.nameFns fs = (Mod.withExtras [] extras l).tab.funs ∧ fs[g]? = some fn ∧
      (Flat.Tab.hoistS (calleeOf f.name f.body).body fs).2 = fs ∧
      fn.body = (Flat.Tab.hoistS (calleeOf f.name f.body).body fs).1 ∧
      fn.name = f.name ∧ fn.ret = (calleeOf f.name f.body).ret ∧
      fn.words = (callOpsB false f.params).length ∧ fn.frame = (calleeOf f.name f.body).frame ∧
      fn.data = (callFrame f.body).data := by
  have hnamed := driverSplit_named hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  obtain ⟨hnodup, hallx⟩ := hnamed
  have hf : f ∈ extras := List.mem_of_find?_eq_some hx
  obtain ⟨⟨⟨⟨hmem, -⟩, -⟩, -⟩, -⟩ := hallx f hf
  have hxall : ∀ f' ∈ extras, FnTable.get? ([] ++ extras) f'.name = some f' := fun f' hf' => by
    simpa using FnTable.get?_of_mem extras (List.pairwise_map.mp hnodup) f' hf'
  exact extrasHoist [] extras l f (by simpa using hcoh) hxall hf hmem hwr

/-! ## An export's argument words -/

/-- Every function of a module that `Mod.split` gives has the name and words of a function of the
split table, or of the default function, which the split reads for an index past the table. -/
theorem split_fns {modOf : String → String} {top prog : String} {info : Mod.Info}
    {l : Compile.Lowered} {T : FnTable} {srcs : List Mod.Src}
    (h : Mod.split modOf top prog info l T = .ok srcs) {s : Mod.Src} (hs : s ∈ srcs)
    {fn : Flat.Tab.Fn} (hfn : fn ∈ s.fns) :
    ∃ fn0 : Flat.Tab.Fn, (fn0 ∈ l.tab.funs ∨ fn0 = default) ∧ fn.name = fn0.name ∧
      fn.words = fn0.words := by
  have h := Mod.split_units h
  unfold Mod.splitUnits at h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨ord, -, h⟩ := Link.bind_ok h
  split at h
  · cases h
    simp only [List.mem_map] at hs
    obtain ⟨m, -, rfl⟩ := hs
    simp only [List.mem_map] at hfn
    obtain ⟨i, -, rfl⟩ := hfn
    refine ⟨l.tab.funs.toArray[i]!, ?_, rfl, rfl⟩
    by_cases hi : i < l.tab.funs.toArray.size
    · left; rw [getElem!_pos l.tab.funs.toArray i hi]; simp
    · right; rw [getElem!_neg l.tab.funs.toArray i hi]
  · cases h

/-- A function of the named table `Tab.nameFns fs` whose name is that of function `g` of `fs`, a
name without `#`, has the words of function `g`, because it is function `g` (`nameFns_index`). -/
theorem nameFns_words {fs : List Flat.Tab.Fn} {g : Nat} {fn fn' : Flat.Tab.Fn} (hg : fs[g]? = some fn)
    (hhash : '#' ∉ fn.name.toList) (h' : fn' ∈ Flat.Tab.nameFns fs) (hname : fn'.name = fn.name) :
    fn'.words = fn.words := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h'
  have hig := nameFns_index hg hhash (List.getElem?_eq_getElem hi) hname
  subst hig
  obtain ⟨n, hn⟩ := Flat.Tab.nameFns_get fs i fn hg
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hn
  rw [hn]

/-- Every function of the table with private copies whose name holds no `%` has the name and words
of a function of the table before the copies, because the copies' names hold `%` and the other
functions change only their bodies. -/
theorem privatize_fns {modOf : String → String} {top : String} {noInline : List String}
    {l : Compile.Lowered} {fn : Flat.Tab.Fn}
    (h : fn ∈ (Mod.privatize modOf top noInline l).lowered.tab.funs) (hpct : '%' ∉ fn.name.toList) :
    ∃ fn1 ∈ l.tab.funs, fn.name = fn1.name ∧ fn.words = fn1.words := by
  unfold Mod.privatize at h
  simp only [Id.run_bind, Id.run_pure, List.mem_append, List.mem_map, List.mem_filterMap] at h
  rcases h with ⟨a, ha, rfl⟩ | ⟨pr, -, hpr⟩
  · -- a function of the program keeps its name and words
    refine ⟨a.1, ?_, rfl, rfl⟩
    grind [List.mem_zipIdx]
  · -- a copy's name holds `%`
    cases hc : l.tab.funs.toArray[pr.1]? <;> simp only [hc, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hpr
    subst hpr
    exfalso; apply hpct; simp [Mod.copyName, String.toList_append]

/-- The driver's modules are the result of `Mod.split` on the lowered program with the added
functions and private copies. -/
theorem driverSplit_split {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    ∃ (l : Compile.Lowered) (mo : String → String) (info : Mod.Info) (T : FnTable),
      Mod.split mo top "program" info
        (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).lowered T = .ok srcs := by
  unfold Mod.driverSplit at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨u, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', hs, h⟩ := Link.bind_ok h
  obtain ⟨-, -, -, -, rfl⟩ := unless4_ok h
  exact ⟨l, _, _, _, hs⟩

/-- A module of the driver records for an export that is an added function `src.fn` returning words
the words of a call of that function, the fixed words `FR` and one per parameter. The export is the
module's function `j` (`Part.exportFn`), the split and the private copies keep its name and words
(`split_fns`, `privatize_fns`), and the named table's only function of that name is the one the
table lowering adds for the added function (`nameFns_words`, `extrasHoist`), because
`Mod.extrasNamed` holds. -/
theorem exportWords {o : Compile.Options} {modOf : String → String} {top : String} {extras : FnTable}
    {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat} {sg : Mod.Sig}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (parts.map (·.s))) (hP : P ∈ parts)
    (run : Mod.ModRun (Mod.x64Tgt P.o) P.o P.s P.out P.passes)
    (hx : extras.get? src.fn.name = some src.fn) (hcoh : extras.Coh)
    (hwr : src.fn.body.wordRet = true)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = src.fn.name) :
    Mod.argWordsAt P.s.words P.base (P.base + j) = FR + src.fn.params.length := by
  have hnamed := driverSplit_named hsplit
  obtain ⟨l, mo, info, T, hspl⟩ := driverSplit_split hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  obtain ⟨hnodup, hall⟩ := hnamed
  have hf : src.fn ∈ extras := List.mem_of_find?_eq_some hx
  obtain ⟨⟨⟨⟨hmem, hne⟩, hent⟩, hhash⟩, hpct⟩ := hall src.fn hf
  have hhash' : '#' ∉ src.fn.name.toList := by simpa using hhash
  have hpct' : '%' ∉ src.fn.name.toList := by simpa using hpct
  -- export `j` is the module's function `j`, which has the export's name
  obtain ⟨hj, hfname, -⟩ := Part.exportFn run hexp hsrc (by simpa using hent)
  have hw : Mod.argWordsAt P.s.words P.base (P.base + j) = P.s.fns[j].words := by
    simp only [Mod.argWordsAt, show ¬ P.base + j < P.base by omega, ↓reduceIte]
    simp [Mod.Src.words, hj]
  rw [hw]
  -- the split keeps the function's name and words from the table with private copies
  obtain ⟨fn0, hfn0, hn0, hw0⟩ := split_fns hspl (List.mem_map_of_mem (f := (·.s)) hP)
    (List.getElem_mem hj)
  rcases hfn0 with hfn0 | rfl
  · obtain ⟨fn1, hfn1, hn1, hw1⟩ := privatize_fns hfn0 (by rw [← hn0, hfname]; exact hpct')
    have hxall : ∀ f' ∈ extras, FnTable.get? ([] ++ extras) f'.name = some f' := fun f' hf' => by
      simpa using FnTable.get?_of_mem extras (List.pairwise_map.mp hnodup) f' hf'
    obtain ⟨g, fn, fs, hfs, hg, -, -, hfnname, -, hfnw, -⟩ :=
      extrasHoist [] extras l src.fn (by simpa using hcoh) hxall hf hmem hwr
    rw [← hfs] at hfn1
    rw [hw0, hw1, nameFns_words hg (by rw [hfnname]; exact hhash') hfn1
      (by rw [← hn1, ← hn0, hfname, hfnname]), hfnw, callOpsB_length]
    simp
  · exfalso
    rw [← hfname, hn0] at hne
    exact absurd hne (by decide)

/-- The facts about `openProg` that an export's open lowering needs: the view renumbers into it,
the export's function is kept, `openProg` holds the export's body compiled at the function's new
number with the return operands `ret` and block size `dataSize`, and it holds a self-jump. This is
proof-only evidence. -/
structure OpenProgFacts (V Q : Lin.Prog) (I J : ImpMap) (renumbering : Nat → Nat) (keep : Nat → Bool)
    (g : Nat) (body : Stmt) (ret : List Operand) (frame dataSize : Nat) : Prop where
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
  /-- the function at the new number has the block size `dataSize` -/
  data : ∃ lfn : Lin.Fn, Q.funs[renumbering g]? = some lfn ∧ lfn.data = dataSize

/-- The export's function in the view has the block size of its function in the program, because
renumbering keeps a function's block. -/
theorem OpenProgFacts.dataPre {V Q : Lin.Prog} {I J : ImpMap} {renumbering : Nat → Nat}
    {keep : Nat → Bool} {g : Nat} {body : Stmt} {ret : List Operand} {frame dataSize : Nat}
    (F : OpenProgFacts V Q I J renumbering keep g body ret frame dataSize) :
    (V.funs[g]?.map (·.data)).getD 0 = dataSize := by
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (F.renum.exists_fn _ F.kept)
  obtain ⟨n, hq⟩ := F.renum.funs _ _ F.kept hfn
  obtain ⟨lfn, hl, hd⟩ := F.data
  rw [hq] at hl; cases hl
  simpa [hfn, Lin.Fn.renN] using hd

/-- For an export of a compiled module of the driver that is an added function, the module's view
before the passes renumbers into `openProg`, which holds the export's body compiled at the new
number of the export's function and a self-jump. The table lowering adds the export's hoisted body
as table function `g` (`extrasHoist`); the module's function of the export is a table function of
the same name (`Part.exportFn`), and the driver's check finds a table function of that name at its
new number, which is `g` because the naming gives no other function that name (`nameFns_index`).
The entry function of `openProg` ends in a jump to itself. -/
theorem openLower_prog {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {sg : Mod.Sig} {l : Compile.Lowered} {I : List Imp}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (parts.map (·.s))) (hP : P ∈ parts)
    (run : Mod.ModRun (Mod.x64Tgt P.o) P.o P.s P.out P.passes) (hx : extras.get? src.fn.name = some src.fn)
    (hcoh : extras.Coh) (hwr : src.fn.body.wordRet = true)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = src.fn.name)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l) (hlen : I.length = P.base) :
    OpenProgFacts P.viewPre (openProg extras l) (Imp.ofList (impsBefore P.passes.maps I))
      (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)))
      (openRenOf modOf top o extras l P.s) (Mod.openKeep P.s.imports.length P.s.lin) (P.base + j)
      (exportBody src.fn) (calleeRetOps src.fn.body) (calleeOf src.fn.name src.fn.body).frame
      (callFrame src.fn.body).data := by
  -- the driver's checks of the module
  obtain ⟨l', hl', hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl'; cases hl'
  have C := hall P.s (List.mem_map_of_mem hP)
  have hbase : P.base = P.s.imports.length := run.base
  -- the added function's facts
  have hnamed := driverSplit_named hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  obtain ⟨hnodup, hallx⟩ := hnamed
  have hf : src.fn ∈ extras := List.mem_of_find?_eq_some hx
  obtain ⟨⟨⟨⟨hmem, -⟩, hent⟩, hhash⟩, hpct⟩ := hallx src.fn hf
  have hxall : ∀ f' ∈ extras, FnTable.get? ([] ++ extras) f'.name = some f' := fun f' hf' => by
    simpa using FnTable.get?_of_mem extras (List.pairwise_map.mp hnodup) f' hf'
  obtain ⟨g, fn, fs, hfs, hg, hfix, hbody, hfnname, hret, -, hfr, hdat⟩ :=
    extrasHoist [] extras l src.fn (by simpa using hcoh) hxall hf hmem hwr
  have hE : exportBody src.fn = (calleeOf src.fn.name src.fn.body).body := rfl
  rw [← hE] at hfix hbody
  -- the table's functions agree with `openProg`
  have hA : Lin.Agrees fs (openProg extras l) := openProg_agrees hfs
  -- the export's module function, kept, is at table function `g`
  obtain ⟨hj, hfname, hlin⟩ := Part.exportFn run hexp hsrc (by simpa using hent)
  have hkeep : Mod.openKeep P.s.imports.length P.s.lin (P.s.imports.length + j) = true := by
    simp only [Mod.openKeep, Nat.add_sub_cancel_left, hlin]
    simpa [Lin.linFn, hfname] using hent
  have F := Mod.openCheck_fn C.check hlin hkeep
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
  refine ⟨?_, by rw [hbase]; exact hkeep, ?_, ⟨_, _, Lin.jmpSelf_linearizeTab _ _⟩, ?_, ?_⟩
  · -- the renumbering, from the check
    have hv : P.viewPre = Mod.view P.s.imports.length
        (Mod.stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.s.lin := by
      simp only [Part.viewPre, Part.base, hbase]
    rw [hv]
    refine Mod.openCheck_renum (Q := openProg extras l) C.check rfl fun g' => ?_
    simp only [Imp.ofList, impsBefore, List.getElem?_mapIdx, Option.isSome_map]
    rw [← show I.length = P.s.imports.length from hlen.trans hbase]
    by_cases hg : g' < I.length <;> simp [hg]
  · -- the export's body at table function `g`
    rw [hrg]
    obtain ⟨lfn, hlfn, -, hcode, hlret, -, -⟩ := hA g fn hg
    refine ⟨lfn, ⟨hlfn, ⟨fs, by rw [hfix]; exact hA, lfn, hlfn, [.ret], by rw [hcode, hbody]; rfl⟩,
      lfn, hlfn, [], ?_⟩, by rw [hlret, hret]; simp [calleeOf, calleeRetOps, hwr]⟩
    rw [hcode, List.drop_left']
    · rfl
    · rw [Lin.linT_length, hbody, Lin.len_hoistS]
  · -- the export's function, whole
    rw [hrg]
    obtain ⟨lfn, hlfn, hlfr, hcode, -, -, -⟩ := hA g fn hg
    exact ⟨lfn, fs, hlfn, by rw [hfix]; exact hA, by rw [hlfr, hfr], by rw [hcode, hbody]⟩
  · -- the export's function's block
    rw [hrg]
    obtain ⟨lfn, hlfn, -, -, -, -, hld⟩ := hA g fn hg
    exact ⟨lfn, hlfn, hld.trans hdat⟩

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
  refine ⟨fun f pc name fr body ret args d data g hcomp hcall => ?_⟩
  obtain ⟨fn, hg, hno⟩ := hcomp.call_name hcall
  exact openCalleeImps_named (c := ⟨name, fr, body, ret⟩) hJ hg hno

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
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {l : Compile.Lowered}
   
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (parts.map (·.s))) (hP : P ∈ parts)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l) (I : ImpMap) :
    Lin.ImpsMatch (openProg extras l)
      (openCalleeImps (openFuns extras l)
        (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length I))
      (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length I) := by
  obtain ⟨l', hl', hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl'; cases hl'
  exact impsMatch_named (P := openProg extras l) (Mod.openCheck_named (hall P.s (List.mem_map_of_mem hP)).check I)

/-- In a module of the driver's split, a function `gf` of `openProg` that holds an import `im` of
the renumbered imports is the function at the new number of an import `g` of the module, and it
has the block size of the frame of each added function that returns words and that the import's
signature names. The function there has the import's name, which no other function of `openProg`
shares (`Mod.openCheck_import`, `Mod.openCheck_named`), and the added function's table function
has a name that names it (`driverSplit_hoist`, `openProg_agrees`), so they are one. -/
theorem openProg_impData {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {l : Compile.Lowered}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (parts.map (·.s))) (hP : P ∈ parts)
    (run : Mod.ModRun (Mod.x64Tgt P.o) P.o P.s P.out P.passes) (hcoh : extras.Coh)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l)
    {J : ImpMap} {n : Nat} {im : Imp} {gf : Lin.Fn}
    (hn : openImps (openRenOf modOf top o extras l P.s) P.s.imports.length J n = some im)
    (hgf : (openProg extras l).funs[n]? = some gf) :
    ∃ g sg, J g = some im ∧ P.out.imports[g]? = some sg ∧
      ∀ f : FnDef, extras.get? sg.name = some f → f.body.wordRet = true →
        gf.data = (callFrame f.body).data := by
  -- the driver's check of the module
  obtain ⟨l', hl', hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl'; cases hl'
  have C := hall P.s (List.mem_map_of_mem hP)
  -- the import at `n`, and the uniqueness of its function's name
  obtain ⟨fn₂, hfn₂, -, huniq⟩ := Mod.openCheck_named C.check J n im hn
  have hfn₂' : (openProg extras l).funs[n]? = some fn₂ := hfn₂
  rw [hfn₂'] at hgf; cases hgf
  unfold openImps at hn
  cases hfind : (List.range P.s.imports.length).find?
      (fun g' => openRenOf modOf top o extras l P.s g' == n) with
  | none => rw [hfind] at hn; cases hn
  | some g =>
  rw [hfind] at hn
  have hglt : g < P.s.imports.length := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
  have hgn : openRenOf modOf top o extras l P.s g = n := by simpa using List.find?_some hfind
  obtain ⟨sg, hg⟩ : ∃ sg, P.out.imports[g]? = some sg :=
    ⟨_, List.getElem?_eq_getElem (by rw [run.base]; exact hglt)⟩
  refine ⟨g, sg, hn, hg, fun f hx hwr => ?_⟩
  -- the function at the import's new number has the import's name
  obtain ⟨fn, hfn, hname, -⟩ := Mod.openCheck_import C.check hglt
  have hfn' : (openProg extras l).funs[n]? = some fn := by rw [← hgn]; exact hfn
  rw [hfn'] at hfn₂'; cases hfn₂'
  have hsg : P.s.imports.getD g "" = sg.name := by
    rw [← run.names]; simp [hg]
  -- the added function's table function, at the same number
  have hfname : f.name = sg.name := FnTable.get?_name hx
  obtain ⟨g', fn', fs, hfs, hg', -, -, hn', -, -, -, hd'⟩ :=
    driverSplit_hoist hsplit hcoh (hfname ▸ hx) hwr l
  obtain ⟨lfn, hlfn, -, -, -, hno, hld⟩ := openProg_agrees hfs g' fn' hg'
  by_cases heq : g' = n
  · rw [heq, hfn'] at hlfn; cases hlfn
    exact hld.trans hd'
  · exact absurd (by rw [hname, hsg, ← hfname, ← hn']; exact hno) (huniq g' lfn heq hlfn)

end Millipede.Comp.X64
