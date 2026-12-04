module

public import Millipede.Link.EntryStack
public import Millipede.Object.Renumber

@[expose] public section

/-!
# The entry module of a link of separately compiled x64 modules

Modules compiled one at a time make, in link order, one allocated Lin program, which refines the
linearized source program when the modules are a split of it (`SplitOf`). `SnocLink` collects what
a link of modules and a last module that holds the entry function knows of its modules, and
`SnocLink.of` proves it from the facts the linker checks. `Run.linkRen_main` places the entry
function at that program's entry, and `SnocLink.openBound_le` shows that the entry function's open
bound, which the imports' contracts give, is at most that program's stack bound.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Modules `srcs` are a split of program `p` (proof-only): `p` passes the checks of the compiler
and is safe, the program the modules make together renumbers into `p`'s linearized program under
a numbering that covers only functions it holds, and that program is well formed. The renumbering
runs from the modules' program to the linearized one, so a module may hold a private copy of a
function of another module, which the numbering sends to the function it copies. `compileModular`
checks these facts of the program it optimises when it splits that program into modules, as
`compileModular_spec` shows. -/
structure SplitOf (p : Program) (srcs : List Src) : Prop where
  checks : Compile.checks p = true
  safe : p.Safe
  lower : ∃ fp ρ cov, Flat.lower p = .ok fp ∧
    Lin.Renum (combined srcs).1 (Lin.linearize fp p.mainData) ρ cov ∧
    ∀ j, cov j = true → j < (combined srcs).1.funs.length
  wf : (combined srcs).1.Wf

/-- In the program that modules make together after allocation, the entry function of the last
module, which holds it, is the program's entry. -/
theorem Run.linkRen_main {T' : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Mod.Out}
    {pss : List Passes} (R : Run T' o srcs outs pss) {s : Src} {out : Mod.Out}
    (hs : srcs[srcs.length - 1]? = some s) (ho : outs[srcs.length - 1]? = some out)
    (hp : ∃ ps, pss[srcs.length - 1]? = some ps) (ht : s.top.isSome = true) :
    linkRen srcs (srcs.length - 1) (out.imports.length + s.fns.length) =
      (linkProg srcs pss).main := by
  obtain ⟨ps, hp⟩ := hp
  have hlast : srcs.getLast? = some s := by rw [List.getLast?_eq_getElem?]; exact hs
  have hm := R.main_succ hlast ht
  have hn : srcs.length - 1 + 1 = srcs.length := by
    have := (List.getElem?_eq_some_iff.1 hs).1; omega
  have hoff := offAt_succ Src.len hs
  rw [hn, ← glob_length_eq R.pss_len R.lens_p] at hoff
  have hlen : s.len = s.fns.length + 1 := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
    simp [Src.len, Src.lin, ht]
  simp only [linkRen, hs, Option.getD_some, (R.run _ _ _ _ hs ho hp).base, atM_own]
  show _ = (combined srcs).1.main
  simp only [funsP] at hm
  omega

/-- The modules of a list with one more at the end are those of the list and the last one. -/
theorem mem_snoc {ps : List Part} {T P : Part} : P ∈ ps ++ [T] ↔ P ∈ T :: ps := by
  simp [or_comm]

/-- A module of a list with one more module at the end is a module of the list or the last one. -/
theorem snoc_get {ps : List Part} {T P : Part} {m : Nat} (h : (ps ++ [T])[m]? = some P) :
    (m < ps.length ∧ ps[m]? = some P) ∨ (m = ps.length ∧ P = T) := by
  rcases Nat.lt_or_ge m ps.length with hm | hm
  · rw [List.getElem?_append_left hm] at h; exact .inl ⟨hm, h⟩
  · rw [List.getElem?_append_right hm] at h
    have : m - ps.length = 0 := by
      have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
    rw [this] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact .inr ⟨by omega, h.symm⟩

/-- What a link of modules `ps` and a last module `T`, compiled one at a time under options `o`,
knows of its modules in link order (proof-only): each is compiled under `o`, their signatures
agree, each import names an export of a module before it, the modules are those of a run of the
module compiles, and they lie in the program they make together as `Layout` states. -/
structure SnocLink (ps : List Part) (T : Part) (o : Compile.Options) :
    Prop where
  /-- every module is compiled -/
  compiled : ∀ P ∈ ps ++ [T], P.CompiledI
  /-- every module is compiled under `o` -/
  opts : ∀ P ∈ ps ++ [T], P.o = o
  /-- the modules' signatures agree -/
  agree : SigsAgree (ps ++ [T])
  /-- each import names an export of a module before it -/
  resolves : ∀ (m : Nat) (P : Part), (ps ++ [T])[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] ((ps ++ [T]).take m), e.name = sg.name
  /-- the modules are those of a run of the module compiles -/
  run : Run (x64Tgt o) o (srcsOf (ps ++ [T])) (outsOf (ps ++ [T])) (pssOf (ps ++ [T]))
  /-- the modules lie in the program they make together -/
  layout : Layout (linkMods (ps ++ [T])) (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T])))
    (linkRen (srcsOf (ps ++ [T])))

/-- Modules `ps` and a last module `T`, compiled under one set of options, whose signatures agree,
whose imports resolve in link order and whose exported names are distinct, as the linker checks,
make a `SnocLink`. -/
theorem SnocLink.of {ps : List Part} {T : Part} {o : Compile.Options}
    (C : ∀ P ∈ T :: ps, P.CompiledI) (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hnd : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup) :
    SnocLink ps T o := by
  have C' : ∀ P ∈ ps ++ [T], P.CompiledI := fun P hP => C P (mem_snoc.1 hP)
  have ho' : ∀ P ∈ ps ++ [T], P.o = o := fun P hP => ho P (mem_snoc.1 hP)
  have hag' : SigsAgree (ps ++ [T]) := fun P hP P' hP' =>
    hag P (mem_snoc.1 hP) P' (mem_snoc.1 hP')
  have hres' : ∀ (m : Nat) (P : Part), (ps ++ [T])[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] ((ps ++ [T]).take m), e.name = sg.name := by
    intro m P hP
    rcases snoc_get hP with ⟨hm, hP⟩ | ⟨rfl, rfl⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hm)]
      exact hres.get m P hP
    · simpa using hT
  have R := Run.of_parts C' ho' hag' hres'
  exact ⟨C', ho', hag', hres', R, Layout.of_run R (partsOf_self _) hnd hres'⟩

/-- Each module of a link of modules compiled under options `o` is compiled under `o`. -/
theorem linkMods_opts {parts : List Part} {o : Compile.Options} (ho : ∀ P ∈ parts, P.o = o)
    {m : Nat} {P : Part} {imps : List Export} (h : (linkMods parts)[m]? = some (P, imps)) :
    P.o = o := by
  rw [linkMods_get] at h
  obtain ⟨P', hP', he⟩ := Option.map_eq_some_iff.1 h
  rw [← (Prod.mk.inj he).1]
  exact ho P' (List.mem_of_getElem? hP')

/-- The last module of a link imports the contracts available after the modules before it. -/
theorem linkMods_last (ps : List Part) (T : Part) :
    (linkMods (ps ++ [T]))[ps.length]? = some (T, topImps ps T) := by
  rw [linkMods_get, show (ps ++ [T])[ps.length]? = some T by simp]
  simp [topImps, List.take_left']

/-- The open bound of the entry function of the last module `T` of a link, which holds it, with
the contracts it imports, is at most the stack bound of the program the
modules make together, when the entry function's number in that program is the program's entry. -/
theorem SnocLink.openBound_le {ps : List Part} {T : Part} {o : Compile.Options}
    (S : SnocLink ps T o) (htop : T.s.top.isSome = true)
    (hmain : linkRen (srcsOf (ps ++ [T])) ps.length (T.base + T.s.fns.length) =
      (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).main) :
    openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) (topImps ps T) (viewP T.out T.passes).main ≤
      (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.frameModel := by
  have hTo : T.o = o := S.opts T (by simp)
  have h := S.layout.openBound_le (LinkOrder.of_run S.run (partsOf_self _)) (frameModel := T.frameModel)
    (fun m P imps hm => by
      show Millipede.X64.frameModel.words (Compile.x64K P.o) (Compile.x64C P.o) = _
      rw [linkMods_opts S.opts hm, ← hTo])
    (fun m P imps hm => by
      rw [linkMods_get, Option.map_eq_some_iff] at hm
      obtain ⟨P', hP, he⟩ := hm
      cases he
      have C := S.compiled P (List.mem_of_getElem? hP)
      exact ⟨by simp, Part.callsDown C.run (by simp), fun j fn hj => Part.open_words (by simp) hj⟩)
    (linkMods_last ps T) (S.compiled T (by simp)).run htop
  rw [hmain] at h
  exact h

end Millipede.Comp.X64
