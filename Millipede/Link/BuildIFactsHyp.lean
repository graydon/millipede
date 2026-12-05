module

public import Millipede.Link.IfaceImp
public import Millipede.Top.ModFrontL

@[expose] public section

/-!
# What the body-free build gives of a module's functions

The body-free build (`Mod.buildL`) compiles a module from its `ModSrcI` without reading any
imported body. Its front lowers a table of functions in which each import takes one of the first
function numbers as the empty callee of a call by signature (`Flat.importFn`), and each member of
the module's library that has a body follows: a member without a reference view as the function
`Mod.addFnSigExit` makes of it, and a member with one as the function `Mod.addRefMember` makes of
it. A call of an own member names the member's symbol, so `Flat.resolveOwn` sends it to the
compiled function, and `Mod.nameL` gives each member's function the member's symbol. The passes
and the object then run as for every module (`ModRun`).

`BuildILayout` is the data of that table and `BuildIFacts` the facts about it and the part `P`
that the compile gives. `Mod.buildL_buildIFacts` (Link/BuildLIFacts) proves them of every
successful build; the export proofs take them as a hypothesis. This file proves nothing.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- The table that the body-free front lowers for a module whose library has the signatures
`ownSigs`, before the calls of own members are resolved. This is data. -/
structure BuildILayout (ownSigs : List FSig) where
  /-- the functions, the imports' empty callees at the first numbers -/
  funs : List Tab.Fn
  /-- the symbol and convention that a call of each member names, by member index -/
  targets : List CallTarget
  /-- the symbol of each own member and the number in `funs` of its function -/
  named : List (String × Nat)
  /-- the number in `funs` of the function compiled for each member with a body, by member index -/
  fnOf : Nat → Nat
  /-- how the function compiled for each member hands back its result, by member index -/
  hbOf : Nat → Hb

/-- The number, in the module's Lin view, of the function compiled for library member `i` of the
layout `L`: its number in the table once own calls are resolved, the imports counted first. -/
def BuildILayout.linIdx {ownSigs : List FSig} (L : BuildILayout ownSigs) (i : Nat) : Nat :=
  resolveIdx L.funs (L.fnOf i)

/-- The Lin program of a compiled part before register allocation, as the open runs see it: the
imports' stubs at the first numbers, as `viewP` places them after allocation, then the module's
functions before allocation. -/
abbrev linP (P : Part) : Lin.Prog :=
  view P.out.imports.length (stubAt (P.out.imports.toArray[·]?) (·.frame)) P.s.lin

/-- What the body-free build of module `m` against the signatures `sigMap` under the options `o`
gives as the output `output` and the part `P`, with the table `L`. This is proof-only evidence. -/
structure BuildIFacts (o : Compile.Options) (m : ModSrcI) (sigMap : String → Option Mod.Sig)
    (output : Mod.Out) (P : Part) (L : BuildILayout m.ownSigs) : Prop where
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
  /-- each signature the part was compiled against is the one `sigs` gives its name -/
  sigs : ∀ sg ∈ output.imports, sigMap sg.name = some sg
  /-- function `g` of the table is the empty callee of import `g`, at its interface's convention
  and with the interface's declared result, at which a call with reference arguments receives it -/
  imports : ∀ (g : Nat) (x : IfaceConv), m.imports[g]? = some x →
    L.funs[g]? = some (importFn ⟨x.decl.name, x.decl.conv⟩ x.decl.fsig.params x.res)
  /-- a member without a body is an import, and a call of it names that import's symbol and
  convention -/
  importTarget : ∀ {s : FSig} (n : FMem s m.ownSigs), m.own.body n = none →
    ∃ (g : Nat) (x : IfaceConv), m.imports[g]? = some x ∧ L.targets.getD n.idx default = ⟨x.decl.name, x.decl.conv⟩
  /-- each member with a body and without a reference view is compiled by `addFnSigExit` at its
  target, with the exit stores that zero the padding of a result through memory, and with each
  call of its body naming the target of the member it renames to -/
  value : ∀ {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s), m.own.body n = some B →
    m.refAt n.idx = none → ∃ st : LSt,
      L.funs[L.fnOf n.idx]? =
        (addFnSigExit (FRen.targets L.targets B.fnRen) (L.targets.getD n.idx default) B.body
          (resultExit (L.targets.getD n.idx default).conv.retPtr s.ret) st).2.t.fns[
        (addFnSigExit (FRen.targets L.targets B.fnRen) (L.targets.getD n.idx default) B.body
          (resultExit (L.targets.getD n.idx default).conv.retPtr s.ret) st).1]?
  /-- each member with a body and a reference view `v` is compiled by `addRefMember` under its
  symbol from the body of the view's member, which takes its reference parameters by address and
  writes its `&mut` referents in place -/
  ref : ∀ {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s), m.own.body n = some B →
    ∀ v, m.refAt n.idx = some v → ∃ (Bv : BodyAt m.ownSigs _) (st : LSt), m.own.body v.mem = some Bv ∧
      L.funs[L.fnOf n.idx]? =
        (addRefMember (FRen.targets L.targets Bv.fnRen) (L.targets.getD n.idx default).sym v.modes Bv.body
          st).2.t.fns[(addRefMember (FRen.targets L.targets Bv.fnRen) (L.targets.getD n.idx default).sym
          v.modes Bv.body st).1]?
  /-- the module's functions are the table with own calls resolved and each member's function named
  by its symbol, without the imports' callees -/
  fns : P.s.fns = (nameL (resolveOwn L.funs) (L.named.map fun (n, j) => (n, resolveIdx L.funs j))).drop
    m.imports.length
  /-- each export's member is called at the interface's symbol and convention, and hands back its
  result as the export's cost names -/
  exportTarget : ∀ e ∈ m.exports,
    L.targets.getD e.mem.idx default = ⟨e.conv.decl.name, e.conv.decl.conv⟩ ∧
      L.hbOf e.mem.idx = Hb.of !e.conv.outs.isEmpty
  /-- each export is a compiled function that the part exports, under the interface's name and
  convention, at the number its member's function has in the Lin view -/
  exports : ∀ e ∈ m.exports, ∃ j fn, P.passes.p[j]? = some fn ∧ P.exported j fn = true ∧
    P.name j = e.conv.decl.name ∧ P.conv j = e.conv.decl.conv ∧ L.linIdx e.mem.idx = P.base + j

end Millipede.Comp.X64
