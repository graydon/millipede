module

public import Millipede.Link.LinkLayout
public import Millipede.Object.Renumber

@[expose] public section

/-!
# The entry module of a link of separately compiled x64 modules

Modules compiled one at a time make, in link order, one allocated Lin program, which refines the
linearized source program when the modules are a split of it. `EntryLin` collects what the Lin
side then knows of the last module, which holds the entry function: its open run from the entry
is that program's closed run renumbered, and that program refines the source program in lock
step. `EntryLin.of_parts` proves these facts from the link's hypotheses.

What remains is the machine side, stated as `EntryMachine.Statement`: an entry module of which
`EntryLin` holds meets `EntrySound`. `link_sound_compiled` takes it as its one hypothesis about
the entry module's run and concludes the statement of `compile_sound` for the linked file.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Modules `srcs` are a split of program `p` (proof-only): `p` passes the checks of the compiler
and is safe, and the program the modules make together renumbers `p`'s linearized program and is
well formed. The driver checks the renumbering and the well-formedness when it splits a program
into modules, as `compileModular_spec` shows. -/
structure SplitOf (p : Program) (srcs : List Src) : Prop where
  checks : Compile.checks p = true
  safe : p.Safe
  lower : ∃ fp π, Flat.lower p = .ok fp ∧
    Lin.Renum (Lin.linearize fp p.memBytes) (combined srcs).1 π
  wf : (combined srcs).1.Wf

/-- What the Lin side knows of the module `T` that holds the entry function of a link of program
`p`, with imports `imps`, in the allocated program `Q` that the linked modules make together,
where `π` numbers `T`'s view in `Q` (proof-only).

- `p` passes the compiler's checks, is safe and lowers to a program whose linearization `Q`
  refines in lock step under the x64 backend's register locations.
- `T` is compiled, holds the entry function, imports one contract per signature and each can
  stand for its signature.
- The data region's size that `T`'s entry computes from its form lies within `Q`'s, and the entry
  function is `Q`'s entry.
- With its data region at any base `D` that leaves `Q`'s region inside the address space, and any
  region size `mm` within `Q`'s, each state of the open run of `T`'s entry function is, renumbered,
  a state of `Q`'s closed run from its entry, or both have halted alike. -/
structure EntryLin (p : Program) (T : Part) (imps : List Export) (Q : Lin.Prog) (π : Nat → Nat) :
    Prop where
  checks : Compile.checks p = true
  safe : p.Safe
  lock : ∃ fp, Flat.lower p = .ok fp ∧
    Nonempty (RegAlloc.Lock (Lin.linearize fp p.memBytes) Q T.k (Compile.x64C T.o))
  compiled : T.Compiled
  top : T.s.top.isSome = true
  len : imps.length = T.base
  shape : ∀ g e, imps[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e
  mem : T.topMem ≤ Q.mem
  main : π (T.base + T.s.fns.length) = Q.main
  closed : ∀ (D : UInt64), D.toNat + Q.mem < 2 ^ 64 → ∀ (mm : Nat), mm ≤ Q.mem →
    ∀ (ω : Oracle) (f : Flat.Frame) (h : Flat.Heap) (w : World) (n : Nat) (s : Lin.State),
      (osem Millipede.X64.κ D (T.viewM mm) (imps.map (Export.imp T.k))).run ω
        (linEntry (T.base + T.s.fns.length) f h w) n = some s →
      ∃ m u, (Lin.sem Millipede.X64.κ D Q).run ω (linEntry Q.main f h w) m = some u ∧
        Same (s.ren π) u

/-- The machine side of the entry module's run (open). An entry module of which `EntryLin` holds,
entered at its entry function's symbol with a stack of at least `Q`'s bound and a data region of
`Q`'s size, runs `p`: it meets `EntrySound`. -/
def EntryMachine.Statement : Prop :=
  ∀ (p : Program) (T : Part) (imps : List Export) (Q : Lin.Prog) (π : Nat → Nat) (entry : String)
    (sz : Nat), EntryLin p T imps Q π → T.name T.s.fns.length = entry → Q.stackBytes T.φ ≤ sz →
    EntrySound p (entryModule T imps Q.mem) entry sz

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

/-- The Lin side of a link of modules `ps` compiled one at a time and a last module `T` that holds
the entry function, which are a split of program `p`: `EntryLin` holds of `T` with the contracts
it imports, in the program the modules make together after allocation. The hypotheses are those
of `link_sound_entry` on the compiled modules, the split, and the distinct exported names that the
linker checks. -/
theorem EntryLin.of_parts {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hnd : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup)
    (hret : ∀ P ∈ ps, ∀ imps, P.Returns imps) (hsp : SplitOf p (srcsOf (ps ++ [T]))) :
    EntryLin p T (topImps ps T) (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T])))
      (linkRen (srcsOf (ps ++ [T])) ps.length) := by
  have C' : ∀ P ∈ ps ++ [T], P.Compiled := fun P hP => C P (mem_snoc.1 hP)
  have ho' : ∀ P ∈ ps ++ [T], P.o = o := fun P hP => ho P (mem_snoc.1 hP)
  have hag' : SigsAgree (ps ++ [T]) := fun P hP P' hP' =>
    hag P (mem_snoc.1 hP) P' (mem_snoc.1 hP')
  have hget : ∀ {m : Nat} {P : Part}, (ps ++ [T])[m]? = some P →
      (m < ps.length ∧ ps[m]? = some P) ∨ (m = ps.length ∧ P = T) := by
    intro m P h
    rcases Nat.lt_or_ge m ps.length with hm | hm
    · rw [List.getElem?_append_left hm] at h; exact .inl ⟨hm, h⟩
    · rw [List.getElem?_append_right hm] at h
      have : m - ps.length = 0 := by
        have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
      rw [this] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact .inr ⟨by omega, h.symm⟩
  have hres' : ∀ (m : Nat) (P : Part), (ps ++ [T])[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] ((ps ++ [T]).take m), e.name = sg.name := by
    intro m P hP
    rcases hget hP with ⟨hm, hP⟩ | ⟨rfl, rfl⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hm)]
      exact hres.get m P hP
    · simpa using hT
  have hlen : (ps ++ [T]).length = ps.length + 1 := by simp
  have R := Run.of_parts C' ho' hag' hres'
  have L := Layout.of_run R (partsOf_self _) hnd hres'
  have hT1 : (ps ++ [T])[ps.length]? = some T := by simp
  have hTs : (srcsOf (ps ++ [T]))[(srcsOf (ps ++ [T])).length - 1]? = some T.s := by simp
  have hTo : (outsOf (ps ++ [T]))[(srcsOf (ps ++ [T])).length - 1]? = some T.out := by simp
  have hTp : ∃ x, (pssOf (ps ++ [T]))[(srcsOf (ps ++ [T])).length - 1]? = some x := ⟨T.ps, by simp⟩
  have hmain := Run.linkRen_main R hTs hTo hTp htop
  simp only [srcsOf, List.length_map, hlen, Nat.add_sub_cancel] at hmain
  obtain ⟨hI, hshape⟩ := topImps_shape C ho hag ht hret hres hT
  have hk : ∀ (m : Nat) (P : Part) (imps : List Export), (linkMods (ps ++ [T]))[m]? = some (P, imps) →
      P.k = Compile.x64K o := by
    intro m P imps h
    rw [linkMods_get] at h
    obtain ⟨P', hP', he⟩ := Option.map_eq_some_iff.1 h
    rw [← (Prod.mk.inj he).1]
    exact congrArg Compile.x64K (ho' P' (List.mem_of_getElem? hP'))
  have hok := linkMods_ok C' ho' hag' hres'
    (fun m P hP hm => by
      rcases hget hP with ⟨-, hP⟩ | ⟨rfl, -⟩
      · exact ht P (List.mem_of_getElem? hP)
      · omega)
    (fun m P hP hm => by
      rcases hget hP with ⟨-, hP⟩ | ⟨rfl, -⟩
      · exact hret P (List.mem_of_getElem? hP)
      · omega)
  have htm : (linkMods (ps ++ [T]))[ps.length]? = some (T, topImps ps T) := by
    rw [linkMods_get, hT1]
    simp [topImps, List.take_left']
  have hTm := Part.topMem_le R hnd (by simp) htop
  obtain ⟨fp, π0, hl, hR⟩ := hsp.lower
  have L1 := hR.lock fun _ => hsp.wf
  obtain ⟨L2⟩ := R.lock (R.main_lt (s := T.s) (by simp) htop)
  refine ⟨hsp.checks, hsp.safe, ⟨fp, hl, ⟨?_⟩⟩, C T List.mem_cons_self, htop, hI, hshape, hTm,
    hmain, fun D hD mm hmm ω f h w n s hrun => ?_⟩
  · show RegAlloc.Lock _ { (combined (srcsOf (ps ++ [T]))).1 with
      funs := (renumber (srcsOf (ps ++ [T])) ((pssOf (ps ++ [T])).map (·.p))).1 }
      (Compile.x64K T.o) (Compile.x64C T.o)
    rw [ho T List.mem_cons_self]
    exact L1.trans L2
  · rw [← hmain]
    exact L.entry_run hk hok hD htm (C T List.mem_cons_self).run htop hI hshape hTm hmm hrun

/-- The link theorem for separately compiled x64 modules. Modules `ps` without the entry function,
compiled in link order, and a last module `T` that holds it, which are a split of program `p`,
linked by the linker into an ELF file, give a file with the conclusion of `compile_sound` for `p`,
given the machine side of the entry module's run.

The hypotheses fall into four classes.
- Compiled code: `C` (what each compile ran and the facts of its code that `Part.Compiled` lists)
  and `ht`, `htop` (only `T` holds the entry function).
- The split: `hsp`, the frontend's check that the modules' functions renumber `p`'s.
- Link level, each of which the linker checks or establishes: one set of options `ho`, imports that
  resolve (`hres`, `hT`), signatures that agree (`hag`), distinct exported names (`hnd`), the
  modules' code and a data region of the size the link evaluates among the program `A` that the
  objects `objs` assemble (`hfuns`, `hdata`, `hreg`), the entry symbol at `T`'s entry function
  (`hname`, `hmain`), a stack of at least the linked program's bound (`hsz`), and the linker and the
  ELF writer's runs (`hA`, `hk`, `hw`).
- Assumptions: every open call of an export returns (`hret`), and the machine side of the entry
  module's run (`hent`). -/
theorem link_sound_compiled {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (hsp : SplitOf p (srcsOf (ps ++ [T])))
    (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hnd : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup)
    (hfuns : ∀ M ∈ modulesOf [] ps ++
      [topModule ps T (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem],
      ∀ f ∈ M.asm.funs, f ∈ A.funs)
    (hdata : ∀ M ∈ modulesOf [] ps ++
      [topModule ps T (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem],
      ∀ d ∈ M.asm.data, d ∈ A.data)
    (hreg : (Sel.memSym, (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem) ∈ A.bss)
    (hname : T.name T.s.fns.length = entry) (hmain : ∃ f ∈ T.asm.funs, f.name = entry)
    (hsz : (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.φ ≤ sz)
    (hA : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (hret : ∀ P ∈ ps, ∀ imps, P.Returns imps) (hent : EntryMachine.Statement) :
    SoundFor x64Linux p bs :=
  link_sound_entry C ht ho hres hT hag hfuns hdata hreg hmain hA hk hw hret
    (hent _ _ _ _ _ _ _ (EntryLin.of_parts C ht htop ho hres hT hag hnd hret hsp) hname hsz)

end Millipede.Comp.X64
