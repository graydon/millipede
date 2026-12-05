module

public import Millipede.Top.Statement
public import Millipede.Top.Compile
public import Millipede.Link.SrcRefine
public import Millipede.Link.LinkShape
public import Millipede.Top.ModPlan

@[expose] public section

/-!
# The headline theorem of compiling module by module

A module is compiled alone from its own source, which is its own Core functions, the interface
definitions of the functions it imports and the signatures that the earlier modules' compiles
recorded. The last module may hold the root program, whose `init` and `step` the linked image runs.
This file states what the compiler of one module, `Mod.build`, must deliver, as two open
statements.

`ModulesSound.Statement` says that when every module compiled under `Mod.build`, every import
names a public function of an earlier module that refines the importer's interface definition,
the root program is safe and the link and the ELF writer succeed, the bytes are sound for the root
program (`SoundFor`). `ModuleExport.Statement` says what one compiled module gives on its
own: every public function meets the contract of its Core function in every link in which the
module's imports meet the contracts of their interface definitions. `LinkSrc.of_resolved` gives
the sources' part of these hypotheses, `LinkSrc`, for the module sources that `#mp_mod_srcs`
writes and proves to fit together.
-/

namespace Millipede

/-- The modules' sources fit together (proof-only evidence): every import resolves to an earlier
module's public function that refines its interface definition, and every module's calls agree
with its own functions and interface definitions. -/
structure LinkSrc (ms : List ModSrc) : Prop where
  /-- each import names a public function of an earlier module that refines the interface definition -/
  resolves : ∀ (i : Nat) (m : ModSrc) (f : FnDef), ms[i]? = some m → f ∈ m.imports →
    ∃ (j : Nat) (m' : ModSrc) (g : FnDef), j < i ∧ ms[j]? = some m' ∧ f.name ∈ m'.exports ∧ m'.own.get? f.name = some g ∧
      f.Refines g
  /-- each module's call sites carry the bodies of its own functions and interface definitions -/
  coh : ∀ m ∈ ms, (m.own ++ m.imports).Coh

/-- Module sources that fit together with each import the exporter's own function itself
(`Mod.Resolved`), as `#mp_mod_srcs` proves of the modules it writes, fit together, since a
function refines itself. -/
theorem LinkSrc.of_resolved {p : Program} {ms : List ModSrc} (h : Mod.Resolved p ms) : LinkSrc ms where
  resolves i m f hm hf := by
    obtain ⟨j, m', hj, hm', he, hg⟩ := h.same i m f hm hf
    exact ⟨j, m', f, hj, hm', he, hg, FnDef.Refines.refl f⟩
  coh := h.coh

/-- The modules `ms` compiled under `Mod.build` with options `o` to the outputs `outs`, in order, each
against the signatures of the modules before it, and their sources fit together without C calls
(proof-only evidence). -/
structure ModulesBuilt (o : Compile.Options) (ms : List ModSrc)
    (outs : List Mod.Out) : Prop where
  /-- module `i` compiled to output `i` against the signatures of the outputs before it -/
  built : ∀ (i : Nat) (m : ModSrc) (out : Mod.Out), ms[i]? = some m → outs[i]? = some out →
    Mod.build o m (Mod.sigsOf (outs.take i)) = .ok out
  /-- there is one output per module -/
  length : outs.length = ms.length
  /-- the sources fit together -/
  src : LinkSrc ms
  /-- no module calls a C function -/
  noC : ∀ m ∈ ms, m.cImports = []

/-- The last of the modules `ms` holds the safe root program `p`, whose call sites agree with that
module's functions and interface definitions (proof-only evidence). -/
structure RootOf (ms : List ModSrc) (p : Program) : Prop where
  /-- the last module holds `p` -/
  last : ∃ r, ms.getLast? = some r ∧ r.root = some p ∧ p.Coh (r.own ++ r.imports)
  /-- the root program's obligations hold -/
  safe : p.Safe

/-- The headline statement of compiling module by module on x64 Linux: modules compiled alone by
`Mod.build`, linked by `Mod.linkImage` and written as an ELF file, give bytes that are sound for
the root program. The hypotheses are met by a single module with no imports that holds a safe
program and its functions, when `Mod.build` and the link accept it, so they are satisfiable. -/
def ModulesSound.Statement : Prop :=
  ∀ (o : Compile.Options) (ms : List ModSrc) (outs : List Mod.Out) (p : Program) (img : Image)
    (bs : List UInt8), ModulesBuilt o ms outs → RootOf ms p →
    Mod.linkImage (Mod.x64Tgt o) outs = .ok img → x64Linux.fmt.write img = .ok bs →
    SoundFor x64Linux p bs

open Comp.X64 in
/-- The machine-level imports `imps` meet the interface definitions of module `m` under the
argument base `k`: each interface definition has an import of its name whose contract is the
contract of that definition (proof-only evidence). -/
def ImportsMeet (k : Nat) (m : ModSrc) (imps : List Export) : Prop :=
  ∀ g ∈ m.imports, ∃ e ∈ imps, e.name = g.name ∧
    ∃ src : ExportSrc, src.fn = g ∧ ImpSrc k src (e.imp k)

open Comp.X64 in
/-- The per-module companion of `ModulesSound.Statement`: a module that `Mod.build` compiled is a
compiled part whose output is the compile's output, and in every link where its imports meet the
contracts of its interface definitions the module meets its contract and every public function has
an export whose contract is that of a source function the public function refines to. The
hypotheses are met by every module with no imports that `Mod.build` accepts. -/
def ModuleExport.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrc) (sigs : String → Option Mod.Sig) (out : Mod.Out),
    Mod.build o m sigs = .ok out →
    ∃ P : Part, P.out = out ∧ P.Compiled ∧
      ∀ imps : List Export, ImportsMeet P.k m imps →
        ModuleSound (moduleOf P imps) ∧
        ∀ f, m.Public f → ∃ e ∈ (moduleOf P imps).exps, e.name = f.name ∧
          ∃ src : ExportSrc, f.Refines src.fn ∧ ImpSrc P.k src (e.imp P.k)

end Millipede
