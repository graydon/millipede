module

public import Millipede.Link.LinkLayout
public import Millipede.Link.LinkCalls
public import Millipede.Object.Renumber

@[expose] public section

/-!
# The entry module of a link of separately compiled x64 modules

Modules compiled one at a time make, in link order, one allocated Lin program, which refines the
linearized source program when the modules are a split of it. `EntryLin` collects what the Lin
side then knows of the last module, which holds the entry function: its open run from the entry
is that program's closed run renumbered, and that program refines the source program in lock
step. `EntryLin.of_parts` proves these facts from the link's hypotheses, and
`EntryLin.stackBytes_le` bounds that program's stack by the source program's. The entry function's
open bound, which the imports' contracts give, is at most that program's bound, by
`SnocLink.openBound_le`.

The machine side is stated as `EntryMachine.Statement`: an entry module of which `EntryLin` holds
meets `EntrySound`. Millipede/Link/EntryTrace.lean proves it and concludes `link_sound_compiled`,
the statement of `compile_sound` for the linked file.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

variable {D : UInt64} {M : Nat}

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
    Lin.Renum (combined srcs).1 (Lin.linearize fp p.memBytes) ρ cov ∧
    ∀ j, cov j = true → j < (combined srcs).1.funs.length
  wf : (combined srcs).1.Wf

/-- What the Lin side knows of the module `T` that holds the entry function of a link of program
`p`, with imports `imps` whose contracts name `Q`'s data region at `D`, in the allocated program `Q`
that the linked modules make together, where `renumbering` numbers `T`'s view in `Q` (proof-only).

- `p` passes the compiler's checks, is safe and lowers to a program whose linearization `Q`
  refines in lock step under the x64 backend's register locations.
- `T` is compiled, holds the entry function, imports one contract per signature and each can
  stand for its signature.
- The entry function is `Q`'s entry, and `Q`'s region is `p`'s by `EntryLin.memBytes`.
- With `Q`'s data region at `D`, every call of an import that the open run of `T`'s view makes
  from its initial state meets the import's precondition. That run follows `Q`'s closed run from
  its entry under `renumbering`, it never gets stuck when that closed run never does, and each of its states
  runs a function of the view that `Q` holds renumbered. -/
structure EntryLin (p : Program) (T : Part) (imps : List Export) (Q : Lin.Prog) (renumbering : Nat → Nat)
    (D : UInt64) : Prop where
  checks : Compile.checks p = true
  safe : p.Safe
  lock : ∃ fp, Flat.lower p = .ok fp ∧
    Nonempty (RegAlloc.Lock (Lin.linearize fp p.memBytes) Q T.k (Compile.x64C T.o))
  compiled : T.Compiled
  top : T.s.top.isSome = true
  len : imps.length = T.base
  shape : ∀ g e, imps[g]? = some e → ImpShape D Q.mem T.k (Compile.x64C T.o) T.out g e
  main : renumbering (T.base + T.s.fns.length) = Q.main
  calls : ∀ oracle : Oracle, CallsMeet Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k)) oracle
    (T.viewM Q.mem).init
  follows : ∀ oracle : Oracle,
    Follows Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k)) Q renumbering oracle
      (linEntry (T.base + T.s.fns.length) Flat.Frame.zero (fun _ => 0) World.init)
  neverStuck : ∀ oracle : Oracle,
    (Lin.sem Millipede.X64.costModel D Q).NeverStuck oracle Q.init →
    (osem Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k))).NeverStuck oracle
      (linEntry (T.base + T.s.fns.length) Flat.Frame.zero (fun _ => 0) World.init)
  funs : ∀ (oracle : Oracle) (n : Nat) (s : Lin.State),
    (osem Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k))).run oracle
      (linEntry (T.base + T.s.fns.length) Flat.Frame.zero (fun _ => 0) World.init) n = some s →
    ∃ fn m, (T.viewM Q.mem).funs[s.fn]? = some fn ∧ Q.funs[renumbering s.fn]? = some (fn.renN renumbering m)

/-- The program `Q` of an entry module has the source program's data region, because the
refinement of its linearization keeps the region's size. -/
theorem EntryLin.memBytes {p : Program} {T : Part} {imps : List Export} {Q : Lin.Prog}
    {renumbering : Nat → Nat} {D : UInt64} (E : EntryLin p T imps Q renumbering D) : Q.mem = p.memBytes := by
  obtain ⟨_, -, ⟨L⟩⟩ := E.lock
  exact L.mem

/-- The stack bound of the program `Q` that the modules make together is within the source
program's bound, because allocation keeps every frame within the frame of the function it
allocates and lowering keeps the linearized program's bound within the source's. -/
theorem EntryLin.stackBytes_le {p : Program} {T : Part} {imps : List Export} {Q : Lin.Prog}
    {renumbering : Nat → Nat} {D : UInt64} (E : EntryLin p T imps Q renumbering D) : Q.stackBytes T.frameModel ≤ p.stackBytes x64Linux.frameModel := by
  obtain ⟨fp, hl, ⟨L⟩⟩ := E.lock
  exact Nat.le_trans (L.stackBytes x64Linux.frameModel) (Lin.lower_linearize_stackBytes_le x64Linux.frameModel hl p.memBytes)

/-- The machine side of the entry module's run. An entry module of which `EntryLin` holds, entered
at its entry function's symbol with a data region of `Q`'s size at `D` and a stack that holds the
entry function's open bound, runs `p` when that bound is within `p`'s: it meets `EntrySound`. The
open bound is the one that the imports' contracts let the module prove. -/
def EntryMachine.Statement : Prop :=
  ∀ (p : Program) (T : Part) (imps : List Export) (Q : Lin.Prog) (renumbering : Nat → Nat) (entry : String)
    (sz : Nat) (D : UInt64), EntryLin p T imps Q renumbering D → T.name T.s.fns.length = entry →
    openBound T.k (Compile.x64C T.o) (T.viewM Q.mem) imps (T.viewM Q.mem).main ≤ sz →
    openBound T.k (Compile.x64C T.o) (T.viewM Q.mem) imps (T.viewM Q.mem).main ≤
      p.stackBytes x64Linux.frameModel →
    EntrySound p (entryModule T imps Q.mem) entry sz D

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
structure SnocLink (ps : List Part) (T : Part) (o : Compile.Options) (D : UInt64) (M : Nat) :
    Prop where
  /-- every module is compiled -/
  compiled : ∀ P ∈ ps ++ [T], P.Compiled
  /-- every module is compiled under `o` -/
  opts : ∀ P ∈ ps ++ [T], P.o = o
  /-- the modules' signatures agree -/
  agree : SigsAgree (ps ++ [T])
  /-- each import names an export of a module before it -/
  resolves : ∀ (m : Nat) (P : Part), (ps ++ [T])[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf D M [] ((ps ++ [T]).take m), e.name = sg.name
  /-- the modules are those of a run of the module compiles -/
  run : Run (x64Tgt o) o (srcsOf (ps ++ [T])) (outsOf (ps ++ [T])) (pssOf (ps ++ [T]))
  /-- the modules lie in the program they make together -/
  layout : Layout D M (linkMods D M (ps ++ [T])) (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T])))
    (linkRen (srcsOf (ps ++ [T])))

/-- Modules `ps` and a last module `T`, compiled under one set of options, whose signatures agree,
whose imports resolve in link order and whose exported names are distinct, as the linker checks,
make a `SnocLink`. -/
theorem SnocLink.of {ps : List Part} {T : Part} {o : Compile.Options}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves D M [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf D M [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hnd : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup) :
    SnocLink ps T o D M := by
  have C' : ∀ P ∈ ps ++ [T], P.Compiled := fun P hP => C P (mem_snoc.1 hP)
  have ho' : ∀ P ∈ ps ++ [T], P.o = o := fun P hP => ho P (mem_snoc.1 hP)
  have hag' : SigsAgree (ps ++ [T]) := fun P hP P' hP' =>
    hag P (mem_snoc.1 hP) P' (mem_snoc.1 hP')
  have hres' : ∀ (m : Nat) (P : Part), (ps ++ [T])[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf D M [] ((ps ++ [T]).take m), e.name = sg.name := by
    intro m P hP
    rcases snoc_get hP with ⟨hm, hP⟩ | ⟨rfl, rfl⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hm)]
      exact hres.get m P hP
    · simpa using hT
  have R := Run.of_parts C' ho' hag' hres'
  exact ⟨C', ho', hag', hres', R, Layout.of_run R (partsOf_self _) hnd hres'⟩

/-- Each module of a link of modules compiled under options `o` is compiled under `o`. -/
theorem linkMods_opts {parts : List Part} {o : Compile.Options} (ho : ∀ P ∈ parts, P.o = o)
    {m : Nat} {P : Part} {imps : List Export} (h : (linkMods D M parts)[m]? = some (P, imps)) :
    P.o = o := by
  rw [linkMods_get] at h
  obtain ⟨P', hP', he⟩ := Option.map_eq_some_iff.1 h
  rw [← (Prod.mk.inj he).1]
  exact ho P' (List.mem_of_getElem? hP')

/-- The last module of a link imports the contracts available after the modules before it. -/
theorem linkMods_last (D : UInt64) (M : Nat) (ps : List Part) (T : Part) :
    (linkMods D M (ps ++ [T]))[ps.length]? = some (T, topImps D M ps T) := by
  rw [linkMods_get, show (ps ++ [T])[ps.length]? = some T by simp]
  simp [topImps, List.take_left']

/-- The Lin side of a link of modules `ps` compiled one at a time and a last module `T` that holds
the entry function, which are a split of program `p`: `EntryLin` holds of `T` with the contracts
it imports, in the program the modules make together after allocation. The hypotheses are those
of `link_sound_entry` on the compiled modules, the split, and the distinct exported names that the
linker checks. Every call of an import that `T`'s open run makes lies in the callee's domain by
`Layout.callsMeet`, because `Q`'s closed run, which refines the source program, reaches a
reactor-step boundary after every call (`lock_boundaries`). -/
theorem EntryLin.of_parts {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    {D : UInt64}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (ho : ∀ P ∈ T :: ps, P.o = o)
    (hres : Resolves D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem
      [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hnd : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup)
    (hDM : D.toNat + (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem < 2 ^ 64)
    (hsp : SplitOf p (srcsOf (ps ++ [T]))) :
    EntryLin p T (topImps D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem ps T)
      (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))) (linkRen (srcsOf (ps ++ [T])) ps.length) D := by
  obtain ⟨C', ho', hag', hres', R, L⟩ := SnocLink.of C ho hres hT hag hnd
  have hlen : (ps ++ [T]).length = ps.length + 1 := by simp
  have hTs : (srcsOf (ps ++ [T]))[(srcsOf (ps ++ [T])).length - 1]? = some T.s := by simp
  have hTo : (outsOf (ps ++ [T]))[(srcsOf (ps ++ [T])).length - 1]? = some T.out := by simp
  have hTp : ∃ x, (pssOf (ps ++ [T]))[(srcsOf (ps ++ [T])).length - 1]? = some x := ⟨T.passes, by simp⟩
  have hmain := Run.linkRen_main R hTs hTo hTp htop
  simp only [srcsOf, List.length_map, hlen, Nat.add_sub_cancel] at hmain
  obtain ⟨hI, hshape⟩ := topImps_shape C ho hag hDM hres hT
  have hk : ∀ (m : Nat) (P : Part) (imps : List Export),
      (linkMods D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem (ps ++ [T]))[m]? = some (P, imps) →
      P.k = Compile.x64K o := fun m P imps h => congrArg Compile.x64K (linkMods_opts ho' h)
  have hok := linkMods_ok C' ho' hag' hDM hres'
    (fun m P hP hm => by
      rcases snoc_get hP with ⟨-, hP⟩ | ⟨rfl, -⟩
      · exact ht P (List.mem_of_getElem? hP)
      · omega)
  have htm := linkMods_last D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem ps T
  obtain ⟨fp, ρ, cov, hl, hR, hin⟩ := hsp.lower
  have L1 := (hR.lockBack hin hsp.wf).lock
  obtain ⟨L2⟩ := R.lock (R.main_lt (s := T.s) (by simp) htop)
  have LQ := L1.trans L2
  -- every call of an import in `T`'s open run lies in the callee's domain
  have hcalls : ∀ oracle : Oracle, CallsMeet Millipede.X64.costModel D
      (T.viewM (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem)
      ((topImps D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem ps T).map (Export.imp T.k)) oracle
      (linEntry (T.base + T.s.fns.length) Flat.Frame.zero (fun _ => 0) World.init) := fun oracle =>
    L.callsMeet hk hok htm hI (L.expsMeet hk hok oracle ps.length (by simp [linkMods]))
      (Nat.le_add_right _ _) (CallsEnd.of_boundaries fun N => by
        rw [hmain]
        exact lock_boundaries hsp.checks hsp.safe hl LQ hDM oracle N)
  have hO := fun (oracle : Oracle) =>
    L.entry_open hk hok htm (C T List.mem_cons_self).run htop hI oracle Flat.Frame.zero (fun _ => 0)
      World.init (hcalls oracle)
  refine ⟨hsp.checks, hsp.safe, ⟨fp, hl, ⟨?_⟩⟩, C T List.mem_cons_self, htop, hI, hshape,
    hmain, fun oracle => by rw [Part.view_init (C T List.mem_cons_self).run htop]; exact hcalls oracle,
    fun oracle => (hO oracle).1, fun oracle => ?_, fun oracle n s hn => ?_⟩
  · show RegAlloc.Lock _ { (combined (srcsOf (ps ++ [T]))).1 with
      funs := (renumber (srcsOf (ps ++ [T])) ((pssOf (ps ++ [T])).map (·.p))).1 }
      (Compile.x64K T.o) (Compile.x64C T.o)
    rw [ho T List.mem_cons_self]
    exact LQ
  · have hQ : (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).init =
        linEntry (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).main Flat.Frame.zero (fun _ => 0)
          World.init := rfl
    rw [hQ, ← hmain]
    exact (hO oracle).2.1
  · exact (hO oracle).2.2 n s hn

/-- The open bound of the entry function of the last module `T` of a link, which holds it, with
the contracts it imports and any data region, is at most the stack bound of the program the
modules make together, when the entry function's number in that program is the program's entry. -/
theorem SnocLink.openBound_le {ps : List Part} {T : Part} {o : Compile.Options} {D : UInt64}
    {M : Nat} (S : SnocLink ps T o D M) (htop : T.s.top.isSome = true)
    (hmain : linkRen (srcsOf (ps ++ [T])) ps.length (T.base + T.s.fns.length) =
      (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).main) (mm : Nat) :
    openBound T.k (Compile.x64C T.o) (T.viewM mm) (topImps D M ps T) (T.viewM mm).main ≤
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
      exact ⟨by simp, Part.callsDown C.run (by simp) 0, fun j fn hj => Part.open_words (by simp) hj⟩)
    (linkMods_last D M ps T) (S.compiled T (by simp)).run htop mm
  rw [hmain] at h
  exact h

end Millipede.Comp.X64
