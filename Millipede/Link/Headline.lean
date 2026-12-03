module

public import Millipede.Top.Statement
public import Millipede.Top.Compile
public import Millipede.Link.SrcRefine
public import Millipede.Link.LinkShape
public import Millipede.Extern.CExt

@[expose] public section

/-!
# The headline theorem of compiling module by module

A module is compiled alone from its own source, which is its own Core functions, the interface
definitions of the functions it imports and the signatures that the earlier modules' compiles
recorded. The last module may hold the root program, whose `init` and `step` the linked image runs.
This file states what the compiler must deliver once every module is compiled this way, as two
open statements over the compiler of one module, which is a parameter because it is not built yet.

`ModulesSound.Statement build` says that when every module compiled under `build`, every import
names a public function of an earlier module that refines the importer's interface definition,
the root program is safe and the link and the ELF writer succeed, the bytes are sound for the root
program (`SoundFor`). `ModuleExport.Statement build` says what one compiled module gives on its
own: every public function meets the contract of its Core function in every link in which the
module's imports meet the contracts of their interface definitions.
-/

namespace Millipede

/-- The source of one module as its compiler sees it. This is data. -/
structure ModSrc where
  /-- the module's name -/
  name : String
  /-- the module's own Core functions -/
  own : FnTable
  /-- the names of the own functions that other modules and C may call -/
  exports : List String
  /-- the interface definitions of the imported functions, whose bodies serve as specifications -/
  imports : FnTable
  /-- the C functions the module calls, with what it assumes of each -/
  cImports : List (String × CExt)
  /-- the root program, which only the last module of a link holds -/
  root : Option Program

/-- Function `f` is one of the module's own functions and is exported. -/
def ModSrc.Public (m : ModSrc) (f : FnDef) : Prop := f ∈ m.own ∧ f.name ∈ m.exports

/-- A compiler of one module: from the options, the module's source and the signatures of the
functions that earlier modules export, it gives the module's compiled output or refuses. -/
abbrev Mod.Build := Compile.Options → ModSrc → (String → Option Mod.Sig) → Except String Mod.Out

/-- The signature of each function that one of the compiled modules `outs` exports, from the first
module that exports it. -/
def Mod.sigsOf (outs : List Mod.Out) : String → Option Mod.Sig :=
  fun n => (outs.flatMap (·.exports)).find? (·.name == n)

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

/-- The modules `ms` compiled under `build` with options `o` to the outputs `outs`, in order, each
against the signatures of the modules before it, and their sources fit together without C calls
(proof-only evidence). -/
structure ModulesBuilt (build : Mod.Build) (o : Compile.Options) (ms : List ModSrc)
    (outs : List Mod.Out) : Prop where
  /-- module `i` compiled to output `i` against the signatures of the outputs before it -/
  built : ∀ (i : Nat) (m : ModSrc) (out : Mod.Out), ms[i]? = some m → outs[i]? = some out →
    build o m (Mod.sigsOf (outs.take i)) = .ok out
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
`build`, linked by `Mod.linkImage` and written as an ELF file, give bytes that are sound for the
root program. The hypotheses are met by a single module with no imports that holds a safe program
and its functions, when `build` and the link accept it, so they are satisfiable; the conclusion
fails for a `build` whose code does not run its source, so the statement is a claim about
`build`. -/
def ModulesSound.Statement (build : Mod.Build) : Prop :=
  ∀ (o : Compile.Options) (ms : List ModSrc) (outs : List Mod.Out) (p : Program) (img : Image)
    (bs : List UInt8), ModulesBuilt build o ms outs → RootOf ms p →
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
/-- The per-module companion of `ModulesSound.Statement`: a module that `build` compiled is a
compiled part whose output is the compile's output, and in every link where its imports meet the
contracts of its interface definitions the module meets its contract and every public function has
an export whose contract is that of a source function the public function refines to. The
hypotheses are met by every module with no imports that `build` accepts, and the conclusion is
false for a `build` that leaves a public function out of its exports. -/
def ModuleExport.Statement (build : Mod.Build) : Prop :=
  ∀ (o : Compile.Options) (m : ModSrc) (sigs : String → Option Mod.Sig) (out : Mod.Out),
    build o m sigs = .ok out →
    ∃ P : Part, P.out = out ∧ P.Compiled ∧
      ∀ imps : List Export, ImportsMeet P.k m imps →
        ModuleSound (moduleOf P imps) ∧
        ∀ f, m.Public f → ∃ e ∈ (moduleOf P imps).exps, e.name = f.name ∧
          ∃ src : ExportSrc, f.Refines src.fn ∧ ImpSrc P.k src (e.imp P.k)

end Millipede
