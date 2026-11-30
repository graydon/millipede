module

public import Millipede.Link.LinkShape

@[expose] public section

/-!
# The link of separately compiled x64 modules

Modules compiled one at a time for x64 Linux under the standard convention, each against the
signatures that the modules before it export, are linked into an executable. `link_sound_entry`
states what the executable then does: it runs the program that the module holding the entry
function runs. Every module but the last meets its contract by `Part.moduleSound`, with imports
that can stand for its signatures by `modulesOf_shapes`. The last module holds the entry function
and meets `EntrySound` with the contracts of the functions it imports, and `link_sound` composes
the two.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The contracts available after the compiled modules `ps`, in link order after the contracts
`avail`, in a program whose data region is the `M` bytes at `D`: those of `avail` and the exports
of each module of `ps`, as `modulesOf` builds them. -/
noncomputable def availOf (D : UInt64) (M : Nat) : List Export → List Part → List Export
  | avail, [] => avail
  | avail, P :: ps => availOf D M (avail ++ (moduleOf P D M (P.out.imports.map (resolve avail))).exps) ps

/-- A module whose imports are among the contracts available after resolving compiled modules
comes after them in link order. -/
theorem ordered_append (D : UInt64) (M : Nat) : ∀ (avail : List Export) (ps : List Part)
    (N : Module), Resolves D M avail ps →
    (∀ e ∈ N.imps, e ∈ availOf D M avail ps) → Ordered avail (modulesOf D M avail ps ++ [N])
  | avail, [], N, _, h => ⟨h, trivial⟩
  | avail, P :: ps, N, ⟨hi, hr⟩, h => by
    refine ⟨fun e he => ?_, ordered_append D M _ ps N hr h⟩
    simp only [moduleOf, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hi sg hsg)).1

/-- Every contract available after compiled modules among `all` is an export of one of them, when
the contracts available before are, under the conditions of `modulesOf_shapes`. -/
theorem availOf_expOf {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) {D : UInt64} {M : Nat}
    (hDM : D.toNat + M < 2 ^ 64) :
    ∀ (avail : List Export) (ps : List Part), (∀ P ∈ ps, P ∈ all) →
      (∀ P ∈ ps, ∀ imps, P.Returns D M imps) → (∀ e ∈ avail, ExpOf D M all e) →
      Resolves D M avail ps → ∀ e ∈ availOf D M avail ps, ExpOf D M all e
  | _, [], _, _, hav, _ => hav
  | avail, P :: ps, hsub, hret, hav, ⟨hi, hr⟩ => by
    have hP := hsub P List.mem_cons_self
    have hlen : (P.out.imports.map (resolve avail)).length = P.base := by simp
    have hshape : ∀ g e, (P.out.imports.map (resolve avail))[g]? = some e →
        ImpShape D M P.k (Compile.x64C P.o) P.out g e := by
      intro g e he
      simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨sg, hsg, rfl⟩ := he
      obtain ⟨hmem, hn⟩ := resolve_mem (hi sg (List.mem_of_getElem? hsg))
      exact impShape_of_expOf C ho hag hDM hP hsg (hav _ hmem) hn
    refine availOf_expOf C ho hag hDM _ ps (fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ))
      (fun Q hQ => hret Q (List.mem_cons_of_mem _ hQ)) (fun e he => ?_) hr
    rcases List.mem_append.1 he with he | he
    · exact hav e he
    · simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
      obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
      have hj : P.ps.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
      exact ⟨P, hP, _, j, fn, hj, hex, hlen, rfl, exportsOnOwned P D M _ (C P hP) hlen hshape j fn hj hex,
        Part.exp_retsLen hj hex (hret P List.mem_cons_self _)⟩

/-- The contracts that the module holding the entry function imports, in a program whose data
region is the `M` bytes at `D`: for each signature it was compiled against, the contract of that
name available after the other modules. -/
noncomputable def topImps (D : UInt64) (M : Nat) (ps : List Part) (T : Part) : List Export :=
  T.out.imports.map (resolve (availOf D M [] ps))

/-- The module that holds the entry function, with imports `imps` and a data region of `M` bytes
at the region's symbol, which the link reserves. It exports nothing, because no module comes after
it. -/
def entryModule (T : Part) (imps : List Export) (M : Nat) : Module :=
  { asm := { T.asm with bss := [(Sel.memSym, M)] }, imps, exps := [] }

/-- The module that holds the entry function, with the contracts it imports after the other
modules and a data region of `M` bytes, at `D`. -/
noncomputable def topModule (D : UInt64) (M : Nat) (ps : List Part) (T : Part) : Module :=
  entryModule T (topImps D M ps T) M

/-- Each import of the module that holds the entry function can stand for the signature its
compile read, under the conditions of `modulesOf_shapes`, when each of its signatures names a
contract available after the other modules. -/
theorem topImps_shape {ps : List Part} {T : Part} {o : Compile.Options}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ho : ∀ P ∈ T :: ps, P.o = o) (hag : SigsAgree (T :: ps))
    {D : UInt64} {M : Nat} (hDM : D.toNat + M < 2 ^ 64)
    (hret : ∀ P ∈ ps, ∀ imps, P.Returns D M imps) (hres : Resolves D M [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf D M [] ps, e.name = sg.name) :
    (topImps D M ps T).length = T.base ∧
      ∀ g e, (topImps D M ps T)[g]? = some e → ImpShape D M T.k (Compile.x64C T.o) T.out g e := by
  refine ⟨by simp [topImps], fun g e he => ?_⟩
  simp only [topImps, List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨sg, hsg, rfl⟩ := he
  obtain ⟨hmem, hn⟩ := resolve_mem (hT sg (List.mem_of_getElem? hsg))
  exact impShape_of_expOf C ho hag hDM List.mem_cons_self hsg
    (availOf_expOf C ho hag hDM [] ps (fun P hP => List.mem_cons_of_mem _ hP) hret (by simp) hres _ hmem) hn

/-- Modules `ps` without the entry function, compiled in link order, and a last module `T` that
holds it and meets `EntrySound` for program `p`, linked by the linker into an ELF file, give a file
with the conclusion of `compile_sound` for `p`. `link_sound_compiled` derives `EntrySound` from
the machine side of the entry module's run. The modules' contracts name the data region of `rsz`
bytes at `D`, where the linker places the region's symbol.

The hypotheses fall into three classes.
- Compiled code: `C` (what each compile ran and the facts of its code that `Part.Compiled` lists,
  of which `live` and `ar` choose the contract's argument words and `cg` fixes each bound's
  constant) and `ht` (no module of `ps` holds the entry function).
- Link level: one set of options `ho`, imports that resolve (`hres`, `hT`), signatures that agree
  as the linker checks (`hag`), the modules' code and the data region of `rsz` bytes among the
  program `A` that the objects `objs` assemble (`hfuns`, `hdata`, `hreg`), the entry symbol among
  `T`'s functions (`hmain`), the linker and the ELF writer's runs (`hA`, `hk`, `hw`), and the
  region's address `D` that the linker gives it (`hD`).
- Assumptions: every open call of an export returns (`hret`), and `T`'s module meets `EntrySound`
  for `p` with the contracts it imports (`hent`). -/
theorem link_sound_entry {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8} {rsz : Nat} {D : UInt64}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves D rsz [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf D rsz [] ps, e.name = sg.name)
    (hag : SigsAgree (T :: ps))
    (hfuns : ∀ M ∈ modulesOf D rsz [] ps ++ [topModule D rsz ps T], ∀ f ∈ M.asm.funs, f ∈ A.funs)
    (hdata : ∀ M ∈ modulesOf D rsz [] ps ++ [topModule D rsz ps T], ∀ d ∈ M.asm.data, d ∈ A.data)
    (hreg : (Sel.memSym, rsz) ∈ A.bss) (hmain : ∃ f ∈ T.asm.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (hD : Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs Sel.memSym = some D)
    (hret : ∀ P ∈ ps, ∀ imps, P.Returns D rsz imps)
    (hent : EntrySound p (topModule D rsz ps T) entry sz D) :
    SoundFor x64Linux p bs := by
  have hDM : D.toNat + rsz < 2 ^ 64 := link_bss_fits hA hk hreg hD
  have Cps : ∀ P ∈ ps, P.Compiled := fun P hP => C P (List.mem_cons_of_mem _ hP)
  have hops : ∀ P ∈ ps, P.o = o := fun P hP => ho P (List.mem_cons_of_mem _ hP)
  have hagps : SigsAgree ps := fun P hP P' hP' =>
    hag P (List.mem_cons_of_mem _ hP) P' (List.mem_cons_of_mem _ hP')
  refine link_sound (ms := modulesOf D rsz [] ps ++ [topModule D rsz ps T])
    (E := topModule D rsz ps T) (by simp) hfuns hdata (by simpa [topModule, entryModule] using hreg)
    hmain hA hk hw (fun a ha => by rw [hD] at ha; cases ha; rfl)
    (ordered_append D rsz [] ps _ hres fun e he => ?_) (fun M hM => ?_) hent
  · simp only [topModule, entryModule, topImps, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hT sg hsg)).1
  · rcases List.mem_append.1 hM with hM | hM
    · obtain ⟨P, hP, hMP, hI, hshape⟩ :=
        modulesOf_shapes Cps hops hagps hDM [] ps (fun _ h => h) hret (by simp) hres M hM
      have CP := Cps P hP
      rw [hMP]
      exact Part.moduleSound CP.abi CP.run CP.sel (ht P hP) CP.cg CP.live hDM hI hshape
        CP.ar (hret P hP _)
    · rw [List.mem_singleton] at hM
      subst hM
      intro _ _ _ _ _ _ _ e he
      cases he

end Millipede.Comp.X64
