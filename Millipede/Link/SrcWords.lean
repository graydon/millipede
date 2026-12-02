module

public import Millipede.Link.SrcHoist
public import Millipede.Link.LinkCalls

@[expose] public section

/-!
# An export's argument words

A module that the driver splits from a program with added functions `extras` records for each of
its functions the number of argument words that every call of it passes. When an export is a
function of `extras` itself, that number is the number of words of `callOps` of the function, which
is what its C entry stub assumes. The driver's check `Mod.extrasNamed` makes this hold: the added
functions have distinct names, none of which holds the `#` of an instance name or the `%` of a
private copy's name, so the table's function of an extra's name is the function the table lowering
adds for that extra.

Theorem map:
- `split_fns`: every function of a module of `Mod.split` has the name and words of a function of
  the split table.
- `privatize_fns`: every function of the table with private copies whose name holds no `%` has the
  name and words of a function of the table before the copies.
- `nameCounts_getD` and `two_le_countP` count the names that `Tab.fnNames` sees, and feed
  `nameFns_words`: the named table's function of a name without `#` that some function of the
  unnamed table has is that function, with its words.
- `driverSplit_split` and `expsOf_name` read the driver and the module's exports.
- `exportWords`: an export that is a function of `extras` takes the words of `callOps` of that
  function, from the lemmas above and `extrasHoist`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- Every function of a module that `Mod.split` gives has the name and words of a function of the
split table, or of the default function, which the split reads for an index past the table. -/
theorem split_fns {modOf : String → String} {top prog : String} {info : Mod.Info} {form : MemForm}
    {l : Compile.Lowered} {T : FnTable} {srcs : List Mod.Src}
    (h : Mod.split modOf top prog info form l T = .ok srcs) {s : Mod.Src} (hs : s ∈ srcs)
    {fn : Tab.Fn} (hfn : fn ∈ s.fns) :
    ∃ fn0 : Tab.Fn, (fn0 ∈ l.tab.funs ∨ fn0 = default) ∧ fn.name = fn0.name ∧ fn.words = fn0.words := by
  unfold Mod.split at h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨ord, -, h⟩ := Link.bind_ok h
  split at h
  · obtain ⟨sites, -, h⟩ := Link.bind_ok h
    cases h
    simp only [List.mem_map] at hs
    obtain ⟨m, -, rfl⟩ := hs
    simp only [List.mem_map] at hfn
    obtain ⟨i, -, rfl⟩ := hfn
    refine ⟨l.tab.funs.toArray[i]!, ?_, rfl, rfl⟩
    by_cases hi : i < l.tab.funs.toArray.size
    · left; rw [getElem!_pos l.tab.funs.toArray i hi]; simp
    · right; rw [getElem!_neg l.tab.funs.toArray i hi]
  · cases h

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
theorem nameCounts_getD (n : String) : ∀ (fs : List Tab.Fn) (m : Std.HashMap String Nat),
    (fs.foldl (fun m f => m.insert f.name (m.getD f.name 0 + 1)) m).getD n 0 =
      m.getD n 0 + fs.countP (·.name == n)
  | [], _ => by simp
  | f :: fs, m => by
    rw [List.foldl_cons, nameCounts_getD n fs, Std.HashMap.getD_insert, List.countP_cons]
    by_cases h : f.name = n <;> simp [h] <;> omega

/-- The only function of the named table `Tab.nameFns fs` that has the name of function `g` of
`fs`, a name without `#`, is function `g`. The naming only adds a `#` suffix, and only to a name
that two functions share. -/
theorem nameFns_index {fs : List Tab.Fn} {g i : Nat} {fn fn' : Tab.Fn} (hg : fs[g]? = some fn)
    (hhash : '#' ∉ fn.name.toList) (hi : (Tab.nameFns fs)[i]? = some fn') (hname : fn'.name = fn.name) :
    i = g := by
  have hi' : i < fs.length := by simpa [Tab.nameFns] using (List.getElem?_eq_some_iff.1 hi).1
  simp only [Tab.nameFns, List.getElem?_mapIdx, List.getElem?_eq_getElem hi', Option.map_some,
    Option.some.injEq] at hi
  subst hi
  simp only [Tab.fnNames, Array.getElem?_mapIdx, List.getElem?_toArray, List.getElem?_eq_getElem hi',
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

/-- A function of the named table `Tab.nameFns fs` whose name is that of function `g` of `fs`, a
name without `#`, has the words of function `g`, because it is function `g` (`nameFns_index`). -/
theorem nameFns_words {fs : List Tab.Fn} {g : Nat} {fn fn' : Tab.Fn} (hg : fs[g]? = some fn)
    (hhash : '#' ∉ fn.name.toList) (h' : fn' ∈ Tab.nameFns fs) (hname : fn'.name = fn.name) :
    fn'.words = fn.words := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h'
  have hig := nameFns_index hg hhash (List.getElem?_eq_getElem hi) hname
  subst hig
  obtain ⟨n, hn⟩ := Tab.nameFns_get fs i fn hg
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hn
  rw [hn]

/-- Every function of the table with private copies whose name holds no `%` has the name and words
of a function of the table before the copies, because the copies' names hold `%` and the other
functions change only their bodies. -/
theorem privatize_fns {modOf : String → String} {top : String} {noInline : List String}
    {l : Compile.Lowered} {fn : Tab.Fn}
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

/-- The driver accepts its added functions with `Mod.extrasNamed`, and its modules are the result
of `Mod.split` on the lowered program with the added functions and private copies. -/
theorem driverSplit_split {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    Mod.extrasNamed extras = true ∧ ∃ (l : Compile.Lowered) (mo : String → String) (info : Mod.Info)
      (form : MemForm) (T : FnTable),
      Mod.split mo top "program" info form
        (Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)).lowered T = .ok srcs := by
  unfold Mod.driverSplit at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨u, hc, h⟩ := Link.bind_ok h
  obtain ⟨srcs', hs, h⟩ := Link.bind_ok h
  have hnamed : Mod.extrasNamed extras = true := by
    unfold Mod.checkExtras at hc
    split at hc
    · assumption
    · cases hc
  obtain ⟨-, -, -, -, rfl⟩ := unless4_ok h
  exact ⟨hnamed, l, _, _, _, _, hs⟩

/-- The driver accepts its added functions' bodies with `Mod.extrasChecked`. -/
theorem driverSplit_checked {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) : Mod.extrasChecked extras = true := by
  unfold Mod.driverSplit at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  unfold Mod.checkExtras at hc
  split at hc
  · split at hc
    · assumption
    · cases hc
  · cases hc

/-- Export `j` of a module has the name of the module's function `j`. -/
theorem expsOf_name {base : Nat} {own : List Lin.Fn} {mems : List Nat} {ps : Mod.Passes} {N : Sel.Cert}
    {j : Nat} {sg : Mod.Sig} (h : (Mod.expsOf base own mems ps N)[j]? = some sg) :
    ∃ fo, own[j]? = some fo ∧ sg.name = fo.name := by
  simp only [Mod.expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  exact ⟨_, rfl, by subst h; rfl⟩

/-- Export `j` of a compiled module, whose signature names a function other than the entry
function, is the module's table function `j`, and its Lin function is that function linearized.
The module's Lin functions are its table functions linearized, followed only by the entry
function, which is named `entrySym`. -/
theorem Part.exportFn {P : Part} (hC : P.Compiled) {j : Nat} {sg : Mod.Sig} {name : String}
    (hexp : P.out.exports[j]? = some sg) (hsg : sg.name = name) (hent : name ≠ Mod.entrySym) :
    ∃ hj : j < P.s.fns.length, P.s.fns[j].name = name ∧ P.s.lin[j]? = some (Lin.linFn P.s.fns[j]) := by
  rw [hC.run.exports] at hexp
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

/-- The module records for an export that is a function of `extras` itself the words of `callOps`
of that function, which is the number of words its C entry stub assumes. The export is the module's
function `j`, which is not the entry function because no extra has its name. The split and the
private copies keep the function's name and words (`split_fns`, `privatize_fns`), and the named
table's only function of that name is the one that the table lowering adds for the extra
(`nameFns_words`, `extrasHoist`), because the extras are coherent and `Mod.extrasNamed` holds. -/
theorem exportWords {o : Compile.Options} {modOf : String → String} {top : String} {extras : FnTable}
    {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat} {sg : Mod.Sig}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts)) (hP : P ∈ parts)
    (hC : P.Compiled) (hx : extras.get? src.fn.name = some src.fn) (hcoh : extras.Coh)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = src.fn.name) :
    Mod.argWordsAt P.s.words P.base (P.base + j) =
      (callOps src.fn.body.wordParam src.fn.params).length := by
  obtain ⟨hnamed, l, mo, info, form, T, hspl⟩ := driverSplit_split hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  obtain ⟨hnodup, hall⟩ := hnamed
  have hf : src.fn ∈ extras := List.mem_of_find?_eq_some hx
  have hok := hall src.fn hf
  obtain ⟨⟨⟨⟨hmem, hne⟩, hent⟩, hhash⟩, hpct⟩ := hok
  have hhash' : '#' ∉ src.fn.name.toList := by simpa using hhash
  have hpct' : '%' ∉ src.fn.name.toList := by simpa using hpct
  -- export `j` is the module's function `j`, which has the export's name
  obtain ⟨hj, hfname, -⟩ := Part.exportFn hC hexp hsrc (by simpa using hent)
  have hw : Mod.argWordsAt P.s.words P.base (P.base + j) = P.s.fns[j].words := by
    simp only [Mod.argWordsAt, show ¬ P.base + j < P.base by omega, ↓reduceIte]
    simp [Mod.Src.words, hj]
  rw [hw]
  -- the split keeps the function's name and words from the table with private copies
  obtain ⟨fn0, hfn0, hn0, hw0⟩ := split_fns hspl (by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hP)
    (List.getElem_mem hj)
  rcases hfn0 with hfn0 | rfl
  · obtain ⟨fn1, hfn1, hn1, hw1⟩ := privatize_fns hfn0 (by rw [← hn0, hfname]; exact hpct')
    have hxall : ∀ f' ∈ extras, FnTable.get? ([] ++ extras) f'.name = some f' := fun f' hf' => by
      simpa using FnTable.get?_of_mem extras (List.pairwise_map.mp hnodup) f' hf'
    obtain ⟨g, fn, fs, hfs, hg, -, -, hfnname, -, hfnw, -⟩ :=
      extrasHoist [] extras l src.fn [] 0 (by simpa using hcoh) hxall hf hmem
    rw [← hfs] at hfn1
    rw [hw0, hw1, nameFns_words hg (by rw [hfnname]; exact hhash') hfn1
      (by rw [← hn1, ← hn0, hfname, hfnname]), hfnw]
  · exfalso
    rw [← hfname, hn0] at hne
    exact absurd hne (by decide)

end Millipede.Comp.X64
