module

public import Millipede.Top.ModFrontL
public import Millipede.Link.IfaceImp

@[expose] public section

/-!
# What the build that lowers by signature gives of a module

`Mod.build` compiles a module whose every call goes by signature and whose every own member is
compiled once at the convention its types give. `BuildLFacts` collects what a successful build
gives of the part `P` that its compile ran: the compile's run, the module's imports as the part's
imported signatures, each the one the signature map gives, the entry function exactly when the
module has a root, and the shape of the unit (`Mod.FrontShape`), which says that the table begins
with the imports' empty callees and that the unit's functions are the resolved table.

## Theorem map

- `Mod.tableL_top`: the table has an entry function exactly when the module has a root.
- `Mod.buildPart_facts` is the headline: every successful build gives a part with `BuildLFacts`. It
  reads `Mod.buildPart_run`, `Mod.front_ok` and `Mod.frontOf_shape` (Top/ModFrontL) for the unit and
  `ModRun.of_compile` for the compile, which stays a run when the output records the declarations.
- `BuildLFacts.names` and `BuildLFacts.ifaced` are the import conjuncts of `BuiltPartI`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The table of a module has an entry function exactly when the module has a root. -/
theorem Mod.tableL_top {m : ModSrcI} {tab : TableL} (h : tableL m = .ok tab) :
    tab.top.isSome = m.root.isSome := by
  unfold tableL at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  -- the members compiled, then the root's entry function when there is one
  cases hr : m.root with
  | none => simp only [hr] at h; cases h; rfl
  | some r =>
    simp only [hr] at h
    split at h
    · cases h; rfl
    · cases h

/-- What the build that lowers by signature gives of module `m` compiled against the signatures
`sigMap` under the options `o` as the output `output` and the part `P` (proof-only evidence). -/
structure BuildLFacts (o : Compile.Options) (m : ModSrcI) (sigMap : String → Option Mod.Sig)
    (output : Mod.Out) (P : Part) : Prop where
  /-- the part's output is the build's -/
  out : P.out = output
  /-- the part was compiled under `o` -/
  opts : P.o = o
  /-- the module calls no C function -/
  noC : m.cImports = []
  /-- the passes and the object ran on the module's functions -/
  run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes
  /-- the imported signatures are the module's imports, in order and by name -/
  importNames : P.out.imports.map (·.name) = m.imports.map (·.decl.name)
  /-- each signature the part was compiled against is the one `sigMap` gives its name -/
  sigs : ∀ sg ∈ output.imports, sigMap sg.name = some sg
  /-- the part holds the entry function exactly when the module holds a root -/
  top : P.s.top.isSome = m.root.isSome
  /-- the unit is the one the front made of the optimised or the source module, from its table -/
  shape : ∃ (m' : ModSrcI) (tab : TableL), (m' = m.optimize (libOptL o) ∨ m' = m) ∧ FrontShape m' P.s tab

/-- Each import of the module is a signature the part was compiled against. -/
theorem BuildLFacts.names {o : Compile.Options} {m : ModSrcI} {sigMap : String → Option Mod.Sig}
    {output : Mod.Out} {P : Part} (F : BuildLFacts o m sigMap output P) :
    ∀ x ∈ m.imports, ∃ sg ∈ output.imports, sg.name = x.decl.name := fun x hx => by
  have h : x.decl.name ∈ P.out.imports.map (·.name) := F.importNames ▸ List.mem_map_of_mem hx
  obtain ⟨sg, hsg, hn⟩ := List.mem_map.1 h
  exact ⟨sg, F.out ▸ hsg, hn⟩

/-- Each signature the part was compiled against is the signature of an import of the module. -/
theorem BuildLFacts.ifaced {o : Compile.Options} {m : ModSrcI} {sigMap : String → Option Mod.Sig}
    {output : Mod.Out} {P : Part} (F : BuildLFacts o m sigMap output P) :
    ∀ sg ∈ output.imports, ∃ x ∈ m.imports, x.decl.name = sg.name := fun sg hsg => by
  have h : sg.name ∈ m.imports.map (·.decl.name) := F.importNames ▸ List.mem_map_of_mem (F.out ▸ hsg)
  exact List.mem_map.1 h

/-- Every successful `Mod.buildPart` of a part without C functions gives a part with `BuildLFacts`: the unit of the front, the
output with the module's declarations recorded and the passes of the compile. The compile's run is
`ModRun.of_compile`; recording declarations changes no field the run reads. -/
theorem Mod.buildPart_facts {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig}
    {out : Mod.Out} (h : buildPart o m sigs = .ok out) (noC : m.cImports = []) :
    ∃ P : Part, BuildLFacts o m sigs out P := by
  obtain ⟨-, s, out₀, hf, hc, -, rfl⟩ := Mod.buildPart_run h noC
  obtain ⟨ps, M⟩ := ModRun.of_compile hc
  obtain ⟨m', hm', hf'⟩ := Mod.front_ok hf
  obtain ⟨tab, S⟩ := Mod.frontOf_shape hf'
  -- the optimised module has the source's imports, C functions and root
  have him : m'.imports = m.imports ∧ m'.cImports = m.cImports ∧ m'.root.isSome = m.root.isSome := by
    rcases hm' with rfl | rfl <;> simp [ModSrcI.optimize]
  have M' : ModRun (x64Tgt o) o s (out₀.recordDecls m.decls) ps :=
    ⟨M.passes, M.exports, M.stackLe, M.pins, M.base, M.names, M.noEntry, M.emit, M.guard, M.hasMain,
      M.noC, M.opts⟩
  refine ⟨⟨o, s, out₀.recordDecls m.decls, ps, [], fun _ => 0, fun _ => 0, fun _ => {}⟩,
    ⟨rfl, rfl, noC, M', ?_, ?_, ?_, ⟨m', tab, hm', S⟩⟩⟩
  · -- the imported signatures carry the unit's import names, the interfaces' names
    show out₀.imports.map (·.name) = _
    rw [M.names, S.imports, him.1]
  · obtain ⟨imps, -, hI, -, himp, -⟩ := Mod.compile_ok hc
    show ∀ sg ∈ out₀.imports, sigs sg.name = some sg
    rw [himp]; exact fun sg h => Mod.importSigs_name hI h
  · -- the unit's entry function is the table's, which the module has exactly when it has a root
    show s.top.isSome = _
    rw [S.top, Mod.tableL_top S.table, him.2.2]

end Millipede.Comp.X64
