module

public import Millipede.Top.ModFront
public import Millipede.Core.Iface
public import Millipede.Core.LibProgram

@[expose] public section

/-!
# The source of a module that knows its imports by their interfaces

`ModSrcI` is the source of one module as its compile receives it. The module's own functions form a
library `FLib` over the signatures of its imports, so each body calls an import by its position in
the signature list and holds no body of another module. Each import is an `IfaceConv`: an
`IfaceDecl`, which gives its name, signature, contract and calling convention, with the split of
its Core result into the declared result and the final values of its `&mut` parameters. Each export
is an `IfaceConv` with the member of the library that implements it. The last module of a link
also holds a root program, whose `init` and `step` call the module's functions in the same way.

The lowering of the module reads a closed form of the module, built by `ModSrcI.toModSrc`. Each
own function is closed under the closed bodies of the own functions before it, and each import under
a stub, a body that returns a value of the import's result type that the source gives and hands
back the `&mut` parameters unchanged. The stub is built from the interface's types alone, so the
closed form holds no body of another module. A call of an import in the closed form names the
import's symbol, and the lowering places its arguments by the stub's convention, which the front
checks equal to the interface's convention (`ModSrcI.firstStubOff`). The lowered stubs fall into
the split's module of imports, which the front drops, so no code of a stub reaches the module's
unit.
-/

namespace Millipede

/-! ## Interfaces with the split of their results -/

/-- An interface with the split of its Core result into the declared result, which the caller
receives, and the final values of the `&mut` parameters, which stay at their addresses. A function
without `&mut` parameters has no final values and its declared result is its whole Core result.
A parameter that is not a word and not a reference is passed as the address of a copy the caller
makes; the callee may write that copy, but it is not `&mut`, so its final value is not an output.
This is data. -/
structure IfaceConv where
  /-- the interface -/
  decl : IfaceDecl
  /-- the declared result type -/
  res : Ty
  /-- the types of the `&mut` parameters, in parameter order -/
  outs : List Ty
  /-- the declared result and the `&mut` parameters' final values of a Core result -/
  split : decl.fsig.ret.carrier → res.carrier × (Ty.tup outs).carrier
  /-- whether each parameter, in order, is `&mut`, so that its final value is one of `outs`; a
  parameter past the list's end is not -/
  muts : List Bool

namespace IfaceConv

/-- The convention of an interface whose function has no `&mut` parameter: the declared result is
the whole Core result. -/
def ofValue (d : IfaceDecl) : IfaceConv := ⟨d, d.fsig.ret, [], fun v => (v, ()), []⟩

/-- The convention of an interface of a function with parameter modes `modes`, whose Core result is
the pair of the declared result `r` and the tuple of the `&mut` parameters' final values of types
`os`. -/
def ofRef (d : IfaceDecl) {r : Ty} {os : List Ty} (modes : RModes d.fsig.params os)
    (hret : d.fsig.ret = .pair r (.tup os)) : IfaceConv :=
  ⟨d, r, os, fun v => cast (congrArg Ty.carrier hret) v, modes.kinds.map (· == .mut)⟩

/-- The signatures of a list of interfaces with their splits, in order. -/
def sigs : List IfaceConv → List FSig
  | [] => []
  | x :: xs => x.decl.fsig :: IfaceConv.sigs xs

/-- The postconditions of a list of interfaces with their splits, aligned with their signatures. -/
def posts : (xs : List IfaceConv) → PostEnv (IfaceConv.sigs xs)
  | [] => .nil
  | x :: xs => .cons x.decl.post (IfaceConv.posts xs)

end IfaceConv

/-! ## The source of a module -/

/-- The root program of a module whose functions form a library with signatures `ownSigs` over
imports `importSigs`: the root's type, `init`, and one reactor step with `&mut root`, both calling the
library's functions by name. This is data. -/
structure LibRootI (ownSigs : List FSig) where
  /-- the type of the root -/
  State : Ty
  /-- builds the root -/
  init : Exp ownSigs [] State
  /-- one reactor step with `&mut root` -/
  step : Exp ownSigs [State] State

/-- The root and the world after `init` and `n` steps, under oracle `oracle`, with every call read
from the function environment `sems`. -/
def LibRootI.run {ownSigs : List FSig} (r : LibRootI ownSigs) (oracle : Oracle) (sems : FEnv ownSigs) :
    Nat → RunState r.State
  | 0 => .ofPair (r.init.denote oracle sems .nil World.init)
  | n + 1 =>
    let s := r.run oracle sems n
    .ofPair (r.step.denote oracle sems (.cons s.root .nil) s.world)

/-- The event trace of the root after `init` and `n` steps, with every call read from `sems`. -/
def LibRootI.events {ownSigs : List FSig} (r : LibRootI ownSigs) (oracle : Oracle) (sems : FEnv ownSigs)
    (n : Nat) : List Event :=
  (r.run oracle sems n).world.events

/-- A function that a module exports: the interface it publishes for it, with the split of its
result, and the member of the module's library that implements it. This is data. -/
structure ExportI (ownSigs : List FSig) where
  /-- the published interface -/
  conv : IfaceConv
  /-- the library member with the interface's signature -/
  mem : FMem conv.decl.fsig ownSigs

/-- What the closed form of a module returns from the stub of import `x`: a value of its result
type for a function without `&mut` parameters, and for a function with reference parameters their
modes and a value of its declared result type. This is data built from the import's type alone. -/
inductive ImpStub (x : IfaceConv) : Type 1 where
  | val (v : x.decl.fsig.ret.carrier)
  | ref (modes : RModes x.decl.fsig.params x.outs) (v : x.res.carrier)
      (hret : x.decl.fsig.ret = .pair x.res (.tup x.outs))

/-- One stub for each interface of a list, aligned with it. This is data. -/
inductive ImpStubs : List IfaceConv → Type 1 where
  | nil : ImpStubs []
  | cons {x : IfaceConv} {xs : List IfaceConv} : ImpStub x → ImpStubs xs → ImpStubs (x :: xs)

/-- The reference view of a member of a module's signatures, a function with reference parameters:
the parameters' types and modes, the types of its `&mut` parameters, its declared result type and
precondition, and the member, whose signature returns the result with the final values of the
`&mut` parameters. This is data. -/
structure RefView (fnSigs : List FSig) where
  /-- the parameter types -/
  params : List Ty
  /-- the types of the `&mut` parameters, in order -/
  outs : List Ty
  /-- the declared result type -/
  ret : Ty
  /-- the precondition that call sites carry -/
  req : Env params → Prop
  /-- the mode of each parameter -/
  modes : RModes params outs
  /-- the member of the signatures that the view describes -/
  mem : FMem ⟨params, .pair ret (.tup outs), req⟩ fnSigs

/-- The source of one module, without any body of another module. The fields `refs` and `stubs`
serve the lowering of the closed form and go with it. This is data, except the contracts inside
the interfaces. -/
structure ModSrcI where
  /-- the module's name -/
  name : String
  /-- the interfaces of the imported functions, with the splits of their results -/
  imports : List IfaceConv
  /-- the signatures of the library's members, the imports last -/
  ownSigs : List FSig
  /-- the module's own functions, over the imports -/
  own : FLib (IfaceConv.sigs imports) ownSigs
  /-- the functions the module exports -/
  exports : List (ExportI ownSigs)
  /-- the root program, in the last module of a link -/
  root : Option (LibRootI ownSigs)
  /-- the C functions the module calls -/
  cImports : List (String × CExt)
  /-- the Lean declaration each own function was built from -/
  decls : List (String × Mod.Decl)
  /-- the reference view of each own function with reference parameters -/
  refs : List (RefView ownSigs) := []
  /-- the stub of each import, built from its type -/
  stubs : ImpStubs imports

namespace ModSrcI

/-- The signatures of the imports, in order. -/
abbrev importSigs (m : ModSrcI) : List FSig := IfaceConv.sigs m.imports

/-- The postconditions of a module's imports. -/
abbrev posts (m : ModSrcI) : PostEnv (IfaceConv.sigs m.imports) := IfaceConv.posts m.imports

/-- The interfaces a module publishes. -/
def ifaces (m : ModSrcI) : List IfaceConv := m.exports.map (·.conv)

/-- The names of the exports. -/
def exportNames (m : ModSrcI) : List String := m.exports.map (·.conv.decl.name)

/-- The interface of export `n`, the first in `m.ifaces` with that name. -/
def ifaceOf (m : ModSrcI) (n : String) : Option IfaceConv := m.ifaces.find? (·.decl.name == n)

end ModSrcI

/-! ## The closed form -/

/-- The arguments that hand back the parameters of modes `modes` that are `&mut`, each the variable
that `place` gives for its parameter. -/
def RModes.outArgs {varTypes : List Ty} : {ps os : List Ty} → RModes ps os →
    (∀ {t : Ty}, Mem t ps → Mem t varTypes) → Args varTypes os
  | _, _, .nil, _ => .nil
  | _, _, .own m, place => m.outArgs fun x => place (.there x)
  | _, _, .shr m, place => m.outArgs fun x => place (.there x)
  | _, _, .mut m, place => .cons (.var (place .here)) (m.outArgs fun x => place (.there x))

/-- The body of a reference function's stub, which returns the value `v` with its `&mut`
parameters handed back in place, as the body of a reference function does. -/
def RModes.stubBody {ps os : List Ty} {r : Ty} (modes : RModes ps os) (v : r.carrier) :
    Exp [] ps (.pair r (.tup os)) :=
  .let_ (.atom (.lit v)) (.mk (Ctor.tupMk r os) (.cons (.var .here) (modes.outArgs fun x => .there x)))

/-- The closed body of a stub of interface `x`. -/
def ImpStub.body {x : IfaceConv} : ImpStub x → Exp [] x.decl.fsig.params x.decl.fsig.ret
  | .val v => .atom (.lit v)
  | .ref modes v hret => hret ▸ modes.stubBody v

/-- The reference view of a stub of interface `x`, for a function with reference parameters. -/
def ImpStub.refDef {x : IfaceConv} : ImpStub x → Option RefDef
  | .val _ => none
  | .ref modes v _ => some ⟨x.decl.name, x.decl.fsig.params, x.outs, x.res, x.decl.fsig.req, modes, modes.stubBody v⟩

/-- The stub of each interface, as a closure. A stub depends on the interface's name and types alone. -/
def ImpStubs.closure : {xs : List IfaceConv} → ImpStubs xs → Closure (IfaceConv.sigs xs)
  | [], .nil => .nil
  | x :: _, .cons st sts => .cons x.decl.name st.body sts.closure

/-- The stub of each interface as a function of the table, in order. -/
def ImpStubs.defs : {xs : List IfaceConv} → ImpStubs xs → FnTable
  | [], .nil => []
  | x :: _, .cons st sts => ⟨x.decl.name, x.decl.fsig.params, x.decl.fsig.ret, st.body⟩ :: sts.defs

/-- The reference views of the stubs of interfaces with reference parameters. -/
def ImpStubs.refDefs : {xs : List IfaceConv} → ImpStubs xs → List RefDef
  | [], .nil => []
  | _ :: _, .cons st sts => st.refDef.toList ++ sts.refDefs

/-- The closed body of every member of a library over imports whose closed bodies are `K0`: each
function's body closed under the closed bodies of the functions before it. -/
def FLib.closureOn {importSigs : List FSig} (K0 : Closure importSigs) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → Closure fnSigs
  | _, .nil => K0
  | _, .cons L n _ ρ b => .cons n (b.close ((L.closureOn K0).pull ρ)) (L.closureOn K0)

/-- The library's own functions with their closed bodies, in definition order, over imports whose
closed bodies are `K0`. -/
def FLib.ownDefs {importSigs : List FSig} (K0 : Closure importSigs) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → FnTable
  | _, .nil => []
  | _, .cons L n s ρ b => L.ownDefs K0 ++ [⟨n, s.params, s.ret, b.close ((L.closureOn K0).pull ρ)⟩]

namespace ModSrcI

/-- The closed body of each member of the module's signatures, with each import's stub. -/
def closure (m : ModSrcI) : Closure m.ownSigs := m.own.closureOn m.stubs.closure

/-- The reference view `v` as a reference function with the closed body of its member. -/
def refDef (m : ModSrcI) (v : RefView m.ownSigs) : RefDef :=
  ⟨m.closure.name v.mem, v.params, v.outs, v.ret, v.req, v.modes, m.closure.body v.mem⟩

/-- The root program with every call closed under the module's closed bodies. -/
def rootProgram (m : ModSrcI) (r : LibRootI m.ownSigs) : Program :=
  ⟨r.State, r.init.close m.closure, r.step.close m.closure⟩

/-- The closed form of module `m`, which the existing lowering compiles: its own functions with
their closed bodies, the stubs of its imports, the reference views of both and the closed root
program. -/
def toModSrc (m : ModSrcI) : ModSrc where
  name := m.name
  own := m.own.ownDefs m.stubs.closure
  exports := m.exportNames
  imports := m.stubs.defs
  cImports := m.cImports
  root := m.root.map m.rootProgram
  decls := m.decls
  refs := m.refs.map m.refDef ++ m.stubs.refDefs

end ModSrcI

end Millipede
