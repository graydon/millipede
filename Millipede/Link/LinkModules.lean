module

public import Millipede.Link.LinkSource
public import Millipede.Link.SrcLink
public import Millipede.Link.SrcMain
public import Millipede.Link.SrcStack

@[expose] public section

/-!
# The link of modules compiled from their own sources

`link_sound_source` links the modules of one source program's split. The statement here is the
link theorem for modules that are each compiled from their own source program: the entry module's
source calls the functions of the other modules through added functions, and each import of a
module resolves to an earlier module's export compiled from the same Core function (`SrcLink`).
The linked file then behaves as the entry module's source program, whose calls of imports run the
imported Core functions.

`LinkModules.Statement` has no proof yet. Each import meets its whole contract from the exporter's
own compile: its precondition, its Core function's result and a cost within that function's steps
(`SrcLink.impsFromSrc`), and a declared stack within that function's stack charge
(`SrcLink.impsStack`). Two steps are missing. The entry function is a reactor whose run does not
end, and `entryCalls_of_coh` shows that its calls of imports meet their preconditions only when the
optimized program's `init` and `step` call each added function with that function's body, which no
check gives (`EntryCalls.Statement`). The trace, stack and step bounds of the file are proved today
through the lock of the linked program to the linearization of one whole source program, and the
entry module's source alone has no such lock to the linked program.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Modules `ps`, each without the entry function, and a last module `T` that holds it, compiled
one at a time, linked into an x64 Linux ELF file with the linker's facts `LinkFacts`, give a file
with the conclusion of `compile_sound` for the source program `pT` that `T` was compiled from. `T`
is a module of the driver's split of `pT` with the added functions `extrasOf ps.length`, and every
import of every module resolves to an earlier module's export compiled from the Core function that
the importer's added functions name (`SrcLink`, over the link's modules with the imports the link
resolves). -/
def LinkModules.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extrasOf : Nat → FnTable)
    (pT : Program) (partsT : List Part) (ps : List Part) (T : Part)
    (A : Asm.Prog Millipede.X64.arch) (objs : List Obj) (entry : String) (sz : Nat) (img : Image)
    (bs : List UInt8) (D : UInt64),
    Mod.driverSplit o modOf top (extrasOf ps.length) pT x64Linux = .ok (srcsOf partsT) →
    T ∈ partsT → pT.Safe →
    (∀ P ∈ T :: ps, P.Compiled) → (∀ P ∈ ps, P.s.top = none) → T.s.top.isSome = true →
    SrcLink D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem
      (linkMods D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem (ps ++ [T])) extrasOf →
    LinkFacts ps T o A objs entry sz img bs D →
    SoundFor x64Linux pT bs

end Millipede.Comp.X64
