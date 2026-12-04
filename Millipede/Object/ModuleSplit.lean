module

public import Millipede.Top.Modules
public import Millipede.Object.ModuleBlocks
public import Millipede.Object.ModuleLink

@[expose] public section

/-!
# The split of a program into modules

The driver splits the lowered program into modules and checks, with `Mod.foldCheck`, that the
program the modules make together renumbers the linearized program. This file proves what that
check and the split give.

## Theorem map

- `Mod.foldCheck_spec` says that a passing check gives a renumbering of the linearized program into
  the program the modules make together, and that this program is well formed.
- `Mod.foldCheck_entry` says that the last module of a split holds the entry function, numbered as
  in the linearized program. It follows from `Mod.split_last`, `Mod.renumber_last`,
  `Mod.combined_entry`, `Mod.foldOf_entry` and `Mod.privatize_entry`.
- `Mod.Run.noCCalls` says that no function of the modules' allocated code calls a C function.
-/

namespace Millipede

open Millipede.Mod

/-! ## The checks of the driver -/

/-- When the check of the modules' numbering passes, the linearized program renumbers into the
program the modules make together read backwards, under a numbering whose covered functions exist,
and that program is well formed. -/
theorem Mod.foldCheck_spec {l : Compile.Lowered} {Q : Lin.Prog} {origOf : String → String}
    (h : Mod.foldCheck l Q origOf = true) :
    ∃ renumbering cov, Lin.Renum Q (Lin.linearizeTab l.tab l.mainData) renumbering cov ∧
      (∀ j, cov j = true → j < Q.funs.length) ∧ Q.Wf := by
  simp only [Mod.foldCheck, Bool.and_eq_true] at h
  exact ⟨_, _, Lin.Renum.of_check h.1,
    fun j hj => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1,
    RegAlloc.wfCheck_sound h.2⟩

/-! ## The entry function of the modules -/

/-- A successful split ends with the program's module, which holds the entry function with the
lowered program's frame and data block. -/
theorem Mod.split_last {modOf : String → String} {top prog : String} {info : Info}
    {l : Compile.Lowered} {T : FnTable} {srcs : List Src}
    (h : Mod.split modOf top prog info l T = .ok srcs) :
    ∃ s main, srcs.getLast? = some s ∧ s.top = some ⟨main, l.tab.frame, l.mainData⟩ := by
  replace h := Mod.split_units h
  simp only [Mod.splitUnits, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals first | (rename_i hl; simp only [beq_iff_eq] at hl; simp [List.getLast?_map, hl]) | simp_all [throw, throwThe, MonadExceptOf.throw]

/-- The last function that modules `srcs` renumber is the entry function of the last module,
renamed, when that module holds it. -/
theorem Mod.renumber_last {s : Src} {t : Top} (ht : s.top = some t) :
    ∀ (srcs : List Src) (L : List (Nat × (Nat → Nat))), L.length = srcs.length →
      srcs.getLast? = some s → ∃ fn,
        (((srcs.zip (srcs.map (·.lin))).zip L).flatMap fun ((s, own), (_, at_)) =>
          (own.zip (s.lin.map (·.name))).map fun (f, n) => f.renN at_ n).getLast? = some fn ∧
        fn.name = entrySym ∧ fn.frame = t.frame ∧ fn.data = t.data ∧ fn.ret = []
  | [], _, _, h => by cases h
  | [a], [x], _, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
    refine ⟨(⟨entrySym, t.frame, Lin.linT t.main 0 ++ [.jmp t.main.len], [], t.data⟩ : Lin.Fn).renN
      x.2 entrySym, ?_, rfl, rfl, rfl, rfl⟩
    simp [Src.lin, ht, List.zip_append, List.getLast?_append]
  | a :: b :: rest, _ :: L, hL, h => by
    obtain ⟨fn, h1, h2⟩ := Mod.renumber_last ht (b :: rest) L (by simpa using hL) (by simpa using h)
    refine ⟨fn, ?_, h2⟩
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons] at h1 ⊢
    rw [List.getLast?_append, h1]; rfl
  | [_], [], hL, _ | [_], _ :: _ :: _, hL, _ | _ :: _ :: _, [], hL, _ => by simp at hL

/-- The last function of the program that modules `srcs` make together, which is its entry, is
the entry function of the last module, when that module holds it. -/
theorem Mod.combined_entry {srcs : List Src} {s : Src} {t : Top}
    (hl : srcs.getLast? = some s) (ht : s.top = some t) :
    ∃ fn, (Mod.combined srcs).1.funs[(Mod.combined srcs).1.main]? = some fn ∧
      fn.name = entrySym ∧ fn.frame = t.frame ∧ fn.data = t.data ∧ fn.ret = [] := by
  obtain ⟨fn, h1, h2⟩ := Mod.renumber_last ht srcs _ (Mod.layout_length srcs 0 {}) hl
  refine ⟨fn, ?_, h2⟩
  simp only [Mod.combined, Mod.renumber]
  rw [← List.getLast?_eq_getElem?]
  exact h1

/-- The check's numbering sends a function of `Q` named as the entry function to the entry of
`P`, and covers it. -/
theorem Mod.foldOf_entry {P Q : Lin.Prog} {n : Nat} {origOf : String → String} {j : Nat}
    {fn : Lin.Fn} (hj : Q.funs[j]? = some fn) (hn : fn.name = entrySym) :
    (Mod.foldOf P Q n origOf).covered j = true ∧ (Mod.foldOf P Q n origOf).num j = P.main := by
  simp [Mod.foldOf, hj, hn]

/-- Private copies keep the lowered program's entry frame and data block. -/
theorem Mod.privatize_entry (modOf : String → String) (top : String) (noInline : List String)
    (l : Compile.Lowered) :
    (Mod.privatize modOf top noInline l).lowered.tab.frame = l.tab.frame ∧
      (Mod.privatize modOf top noInline l).lowered.mainData = l.mainData := ⟨rfl, rfl⟩

/-- The entry function of the program that the driver's modules make together passes the parts
of `Mod.foldCheck` that read only the entry: it exists, the check numbers it as the linearized
program's entry and covers it, and it has the frame, the results and the data block of the
linearized entry, which is `l.mainData` bytes. The rest of the check, which compares the code of
every function, is the open `Mod.foldCheck_complete.Statement`. The split ends with the program's module, whose entry function the
combined program puts last and the copies and added functions leave alone. -/
theorem Mod.foldCheck_entry {modOf : String → String} {top : String} {noInline : List String}
    {extras : FnTable} {info : Info} {T : FnTable} {l : Compile.Lowered} {srcs : List Src}
    (h : Mod.split ((Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).modOf modOf)
      top "program" info (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).lowered T
      = .ok srcs) :
    let Q := (Mod.combined srcs).1
    let P := Lin.linearizeTab l.tab l.mainData
    let fold := Mod.foldOf P Q l.tab.funs.length
      (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).origOf
    Q.main < Q.funs.length ∧ fold.covered Q.main = true ∧ fold.num Q.main = P.main ∧
      ∃ fn fn', Q.funs[Q.main]? = some fn ∧ P.funs[P.main]? = some fn' ∧
        fn.frame = fn'.frame ∧ fn.data = fn'.data ∧ fn.ret = fn'.ret ∧ fn.data = l.mainData := by
  obtain ⟨s, main, hl, ht⟩ := Mod.split_last h
  obtain ⟨fn, hq, hn, hf, hd, hr⟩ := Mod.combined_entry hl ht
  obtain ⟨hc, hnum⟩ := Mod.foldOf_entry (P := Lin.linearizeTab l.tab l.mainData)
    (n := l.tab.funs.length)
    (origOf := (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).origOf) hq hn
  refine ⟨(List.getElem?_eq_some_iff.1 hq).1, hc, hnum, fn,
    ⟨"main", l.tab.frame, Lin.linT l.tab.main 0 ++ [.jmp l.tab.main.len], [], l.mainData⟩, hq,
    by simp [Lin.linearizeTab], hf.trans rfl, hd.trans rfl, hr, hd.trans rfl⟩

/-! ## The modules' allocated code -/

namespace Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- No function of the modules' allocated code calls a C function, since each module refuses
one. -/
theorem Run.noCCalls (R : Run T o srcs outs pss) : noCCalls (funsP srcs pss) = true := by
  simp only [funsP, renumber, Mod.noCCalls, List.all_eq_true, List.mem_flatMap, List.mem_map]
  rintro _ ⟨⟨⟨s, own⟩, ⟨_, at_⟩⟩, hmem, ⟨g, n⟩, hg, rfl⟩
  have hown : (s, own) ∈ srcs.zip (pss.map (·.p)) := (List.of_mem_zip hmem).1
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hown
  rw [List.getElem?_zip_eq_some] at hm
  obtain ⟨hs, hp⟩ := hm
  rw [List.getElem?_map] at hp
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨out, ho⟩ : ∃ out, outs[m]? = some out := by
    have : m < srcs.length := (List.getElem?_eq_some_iff.1 hs).1
    exact ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.length]; exact this)⟩
  have hc := (R.run m s out ps hs ho hps).noC
  simp only [Mod.noCCalls, List.all_eq_true] at hc
  have hgc := hc g (List.of_mem_zip hg).1
  simp only [Lin.Fn.renN] at hgc ⊢
  intro ins hins
  obtain ⟨ins₀, h₀, rfl⟩ := List.mem_map.1 hins
  have := hgc ins₀ h₀
  cases ins₀ <;> simp_all [Lin.Instr.ren, Lin.Instr.isCCall]

end Mod

end Millipede
