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
`avail`: those of `avail` and the exports of each module of `ps`, as `modulesOf` builds them. -/
noncomputable def availOf : List Export → List Part → List Export
  | avail, [] => avail
  | avail, P :: ps => availOf (avail ++ (moduleOf P (P.out.imports.map (resolve avail))).exps) ps

/-- A module whose imports are among the contracts available after resolving compiled modules
comes after them in link order. -/
theorem ordered_append : ∀ (avail : List Export) (ps : List Part) (M : Module), Resolves avail ps →
    (∀ e ∈ M.imps, e ∈ availOf avail ps) → Ordered avail (modulesOf avail ps ++ [M])
  | avail, [], M, _, h => ⟨h, trivial⟩
  | avail, P :: ps, M, ⟨hi, hr⟩, h => by
    refine ⟨fun e he => ?_, ordered_append _ ps M hr h⟩
    simp only [moduleOf, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hi sg hsg)).1

/-- Every contract available after compiled modules among `all` is an export of one of them, when
the contracts available before are, under the conditions of `modulesOf_shapes`. -/
theorem availOf_expOf {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) :
    ∀ (avail : List Export) (ps : List Part), (∀ P ∈ ps, P ∈ all) → (∀ P ∈ ps, P.s.top = none) →
      (∀ P ∈ ps, ∀ imps, P.Returns imps) → (∀ e ∈ avail, ExpOf all e) →
      Resolves avail ps → ∀ e ∈ availOf avail ps, ExpOf all e
  | _, [], _, _, _, hav, _ => hav
  | avail, P :: ps, hsub, htop, hret, hav, ⟨hi, hr⟩ => by
    have hP := hsub P List.mem_cons_self
    have hlen : (P.out.imports.map (resolve avail)).length = P.base := by simp
    have hshape : ∀ g e, (P.out.imports.map (resolve avail))[g]? = some e →
        ImpShape P.k (Compile.x64C P.o) P.out g e := by
      intro g e he
      simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨sg, hsg, rfl⟩ := he
      obtain ⟨hmem, hn⟩ := resolve_mem (hi sg (List.mem_of_getElem? hsg))
      exact impShape_of_expOf C ho hag hP hsg (hav _ hmem) hn
    refine availOf_expOf C ho hag _ ps (fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ))
      (fun Q hQ => htop Q (List.mem_cons_of_mem _ hQ))
      (fun Q hQ => hret Q (List.mem_cons_of_mem _ hQ)) (fun e he => ?_) hr
    rcases List.mem_append.1 he with he | he
    · exact hav e he
    · simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
      obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
      have hj : P.ps.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
      exact ⟨P, hP, _, j, fn, hj, hex, hlen, rfl, exportsOnOwned P _ (C P hP) (htop P List.mem_cons_self) hlen hshape j fn hj hex,
        Part.exp_retsLen hj hex (hret P List.mem_cons_self _)⟩

/-- The contracts that the module holding the entry function imports: for each signature it was
compiled against, the contract of that name available after the other modules. -/
noncomputable def topImps (ps : List Part) (T : Part) : List Export :=
  T.out.imports.map (resolve (availOf [] ps))

/-- The module that holds the entry function, with imports `imps` and a data region of `M` bytes
at the region's symbol, which the link reserves. It exports nothing, because no module comes after
it. -/
def entryModule (T : Part) (imps : List Export) (M : Nat) : Module :=
  { asm := { T.asm with bss := [(Sel.memSym, M)] }, imps, exps := [] }

/-- The module that holds the entry function, with the contracts it imports after the other
modules and a data region of `M` bytes. -/
noncomputable def topModule (ps : List Part) (T : Part) (M : Nat) : Module :=
  entryModule T (topImps ps T) M

/-- Each import of the module that holds the entry function can stand for the signature its
compile read, under the conditions of `modulesOf_shapes`, when each of its signatures names a
contract available after the other modules. -/
theorem topImps_shape {ps : List Part} {T : Part} {o : Compile.Options}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ho : ∀ P ∈ T :: ps, P.o = o) (hag : SigsAgree (T :: ps))
    (ht : ∀ P ∈ ps, P.s.top = none) (hret : ∀ P ∈ ps, ∀ imps, P.Returns imps)
    (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) :
    (topImps ps T).length = T.base ∧
      ∀ g e, (topImps ps T)[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e := by
  refine ⟨by simp [topImps], fun g e he => ?_⟩
  simp only [topImps, List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨sg, hsg, rfl⟩ := he
  obtain ⟨hmem, hn⟩ := resolve_mem (hT sg (List.mem_of_getElem? hsg))
  exact impShape_of_expOf C ho hag List.mem_cons_self hsg
    (availOf_expOf C ho hag [] ps (fun P hP => List.mem_cons_of_mem _ hP) ht hret (by simp) hres _ hmem) hn

/-- Modules `ps` without the entry function, compiled in link order, and a last module `T` that
holds it and meets `EntrySound` for program `p`, linked by the linker into an ELF file, give a file
with the conclusion of `compile_sound` for `p`. `link_sound_compiled` derives `EntrySound` from
the machine side of the entry module's run.

The hypotheses fall into three classes.
- Compiled code: `C` (what each compile ran and the facts of its code that `Part.Compiled` lists,
  of which `live`, `baseAt` and `ar` choose the contract's argument words and `cg` fixes each
  bound's constant) and `ht` (no module of `ps` holds the entry function).
- Link level: one set of options `ho`, imports that resolve (`hres`, `hT`), signatures that agree
  as the linker checks (`hag`), the modules' code and the data region of `rsz` bytes among the
  program `A` that the objects `objs` assemble (`hfuns`, `hdata`, `hreg`), the entry symbol among `T`'s functions (`hmain`), and the linker
  and the ELF writer's runs (`hA`, `hk`, `hw`).
- Assumptions: every open call of an export returns (`hret`), and `T`'s module meets `EntrySound`
  for `p` with the contracts it imports (`hent`). -/
theorem link_sound_entry {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8} {rsz : Nat}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hfuns : ∀ M ∈ modulesOf [] ps ++ [topModule ps T rsz], ∀ f ∈ M.asm.funs, f ∈ A.funs)
    (hdata : ∀ M ∈ modulesOf [] ps ++ [topModule ps T rsz], ∀ d ∈ M.asm.data, d ∈ A.data)
    (hreg : (Sel.memSym, rsz) ∈ A.bss) (hmain : ∃ f ∈ T.asm.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (hret : ∀ P ∈ ps, ∀ imps, P.Returns imps)
    (hent : EntrySound p (topModule ps T rsz) entry sz) :
    SoundFor x64Linux p bs := by
  have Cps : ∀ P ∈ ps, P.Compiled := fun P hP => C P (List.mem_cons_of_mem _ hP)
  have hops : ∀ P ∈ ps, P.o = o := fun P hP => ho P (List.mem_cons_of_mem _ hP)
  have hagps : SigsAgree ps := fun P hP P' hP' =>
    hag P (List.mem_cons_of_mem _ hP) P' (List.mem_cons_of_mem _ hP')
  refine link_sound (ms := modulesOf [] ps ++ [topModule ps T rsz]) (E := topModule ps T rsz)
    (by simp) hfuns hdata (by simpa [topModule, entryModule] using hreg) hmain hA hk hw
    (ordered_append [] ps _ hres fun e he => ?_) (fun M hM => ?_) hent
  · simp only [topModule, entryModule, topImps, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hT sg hsg)).1
  · rcases List.mem_append.1 hM with hM | hM
    · obtain ⟨P, hP, hMP, hI, hshape⟩ :=
        modulesOf_shapes Cps hops hagps [] ps (fun _ h => h) ht hret
          (by simp) hres M hM
      have CP := Cps P hP
      rw [hMP]
      exact Part.moduleSound CP.abi CP.run CP.sel (ht P hP) CP.cg CP.live hI hshape CP.baseAt
        CP.ar (hret P hP _)
    · rw [List.mem_singleton] at hM
      subst hM
      intro _ _ _ _ _ _ _ e he
      cases he

end Millipede.Comp.X64
