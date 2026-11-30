module

public import Millipede.Link.LinkShape

@[expose] public section

/-!
# The link of separately compiled x64 modules

Modules compiled one at a time for x64 Linux under the standard convention, each against the
signatures that the modules before it export, are linked into an executable. `link_sound_compiled`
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
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) (hon : ExportsOnOwned) :
    ∀ (avail : List Export) (ps : List Part), (∀ P ∈ ps, P ∈ all) → (∀ P ∈ ps, P.s.top = none) →
      (∀ e ∈ avail, ExpOf all e) →
      Resolves avail ps → ∀ e ∈ availOf avail ps, ExpOf all e
  | _, [], _, _, hav, _ => hav
  | avail, P :: ps, hsub, htop, hav, ⟨hi, hr⟩ => by
    have hP := hsub P List.mem_cons_self
    have hlen : (P.out.imports.map (resolve avail)).length = P.base := by simp
    have hshape : ∀ g e, (P.out.imports.map (resolve avail))[g]? = some e →
        ImpShape P.k (Compile.x64C P.o) P.out g e := by
      intro g e he
      simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨sg, hsg, rfl⟩ := he
      obtain ⟨hmem, hn⟩ := resolve_mem (hi sg (List.mem_of_getElem? hsg))
      exact impShape_of_expOf C ho hag hP hsg (hav _ hmem) hn
    refine availOf_expOf C ho hag hon _ ps (fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ))
      (fun Q hQ => htop Q (List.mem_cons_of_mem _ hQ))
      (fun e he => ?_) hr
    rcases List.mem_append.1 he with he | he
    · exact hav e he
    · simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
      obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
      have hj : P.ps.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
      exact ⟨P, hP, _, j, fn, hj, hex, hlen, rfl, hon P _ (C P hP) (htop P List.mem_cons_self) hlen hshape j fn hj hex⟩

/-- The contracts that the module holding the entry function imports: for each signature it was
compiled against, the contract of that name available after the other modules. -/
noncomputable def topImps (ps : List Part) (T : Part) : List Export :=
  T.out.imports.map (resolve (availOf [] ps))

/-- The module that holds the entry function, with the contracts it imports after the other
modules. It exports nothing, because no module comes after it. -/
noncomputable def topModule (ps : List Part) (T : Part) : Module :=
  { asm := T.asm, imps := topImps ps T, exps := [] }

/-- Each import of the module that holds the entry function can stand for the signature its
compile read, under the conditions of `modulesOf_shapes`, when each of its signatures names a
contract available after the other modules. -/
theorem topImps_shape {ps : List Part} {T : Part} {o : Compile.Options}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ho : ∀ P ∈ T :: ps, P.o = o) (hag : SigsAgree (T :: ps))
    (hon : ExportsOnOwned) (ht : ∀ P ∈ ps, P.s.top = none) (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) :
    (topImps ps T).length = T.base ∧
      ∀ g e, (topImps ps T)[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e := by
  refine ⟨by simp [topImps], fun g e he => ?_⟩
  simp only [topImps, List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨sg, hsg, rfl⟩ := he
  obtain ⟨hmem, hn⟩ := resolve_mem (hT sg (List.mem_of_getElem? hsg))
  exact impShape_of_expOf C ho hag List.mem_cons_self hsg
    (availOf_expOf C ho hag hon [] ps (fun P hP => List.mem_cons_of_mem _ hP) ht (by simp) hres _ hmem) hn

/-- The link theorem for separately compiled x64 modules. Modules `ps` without the entry function,
compiled in link order, and a last module `T` that holds it, linked by the linker into an ELF file,
give a file with the conclusion of `compile_sound` for the program `p` that `T` runs.

The hypotheses fall into three classes.
- Compiled code: `C` (what each compile ran and the facts of its code that `Part.Compiled` lists,
  of which `live`, `baseAt` and `ar` choose the contract's argument words and `cg` fixes each
  bound's constant) and `ht` (no module of `ps` holds the entry function).
- Link level: one set of options `ho`, imports that resolve (`hres`, `hT`), signatures that agree
  as the linker checks (`hag`), the modules' code among the program `A` that the objects `objs`
  assemble (`hfuns`, `hdata`), the entry symbol among `T`'s functions (`hmain`), and the linker
  and the ELF writer's runs (`hA`, `hk`, `hw`).
- Assumptions: every open call of an export returns (`hret`), each export's open call answers at
  most once (`ExportOne.Statement`, open) and reads only its memory need (`ExportLocal.Statement`,
  open), and `T`'s module meets `EntrySound` for `p` with
  the contracts it imports (`hent`, open for a module with imports). -/
theorem link_sound_compiled {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hfuns : ∀ M ∈ modulesOf [] ps ++ [topModule ps T], ∀ f ∈ M.asm.funs, f ∈ A.funs)
    (hdata : ∀ M ∈ modulesOf [] ps ++ [topModule ps T], ∀ d ∈ M.asm.data, d ∈ A.data)
    (hmain : ∃ f ∈ T.asm.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (hret : ∀ P ∈ ps, ∀ imps, P.Returns imps) (hone : ExportOne.Statement)
    (hloc : ExportLocal.Statement)
    (hent : EntrySound p (topModule ps T) entry sz) :
    SoundFor x64Linux p bs := by
  have Cps : ∀ P ∈ ps, P.Compiled := fun P hP => C P (List.mem_cons_of_mem _ hP)
  have hops : ∀ P ∈ ps, P.o = o := fun P hP => ho P (List.mem_cons_of_mem _ hP)
  have hagps : SigsAgree ps := fun P hP P' hP' =>
    hag P (List.mem_cons_of_mem _ hP) P' (List.mem_cons_of_mem _ hP')
  refine link_sound (ms := modulesOf [] ps ++ [topModule ps T]) (E := topModule ps T)
    (by simp) hfuns hdata (by simp [topModule, Part.asm, renP]) hmain hA hk hw
    (ordered_append [] ps _ hres fun e he => ?_) (fun M hM => ?_) hent
  · simp only [topModule, topImps, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hT sg hsg)).1
  · rcases List.mem_append.1 hM with hM | hM
    · obtain ⟨P, hP, hMP, hI, hshape⟩ :=
        modulesOf_shapes Cps hops hagps (exportOnOwned_of hone hloc) [] ps (fun _ h => h) ht (by simp)
          hres M hM
      have CP := Cps P hP
      rw [hMP]
      exact Part.moduleSound CP.abi CP.run CP.sel (ht P hP) CP.cg CP.live hI hshape CP.baseAt
        CP.ar (hret P hP _)
    · rw [List.mem_singleton] at hM
      subst hM
      intro _ _ _ _ _ _ _ e he
      cases he

end Millipede.Comp.X64
