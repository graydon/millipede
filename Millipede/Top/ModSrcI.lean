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
its Core result into the declared result and the final values of its `&mut` parameters. Each own
function has an `IfaceConv` too, its `f.iface`, and the module exports some of them. The last module of a link
also holds a root program, whose `init` and `step` call the module's functions in the same way.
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

/-- The reference shape of signature `s`, the signature of a function with reference parameters:
its declared result type, the types of its `&mut` parameters, the mode of each parameter, and that
its Core result pairs the declared result with the final values of the `&mut` parameters. This is
data, with the equation of the result types. -/
structure RefShape (s : FSig) where
  /-- the declared result type -/
  ret : Ty
  /-- the types of the `&mut` parameters, in order -/
  outs : List Ty
  /-- the mode of each parameter -/
  modes : RModes s.params outs
  /-- the Core result is the declared result with the `&mut` parameters' final values -/
  hret : s.ret = .pair ret (.tup outs)

/-- An own function of a module: the interface by which the module's other functions and, when the
module exports it, other modules call it, the member of the module's library that implements it,
the reference shape of its signature when it takes references, and whether the module exports it.
This is data, except the contract inside the interface. -/
structure MemberI (ownSigs : List FSig) where
  /-- the interface, with the split of the member's result -/
  conv : IfaceConv
  /-- the library member with the interface's signature -/
  mem : FMem conv.decl.fsig ownSigs
  /-- the modes of the parameters, when the function takes references -/
  ref? : Option (RefShape conv.decl.fsig) := none
  /-- whether the module exports the function -/
  exported : Bool := true

/-- The source of one module, without any body of another module except the bodies that the
interfaces of `inline` functions carry. This is data, except the contracts inside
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
  /-- the interface of each own function, which says whether the module exports it -/
  members : List (MemberI ownSigs)
  /-- the root program, in the last module of a link -/
  root : Option (LibRootI ownSigs)
  /-- the C functions the module calls -/
  cImports : List (String × CExt)
  /-- the Lean declaration each own function was built from -/
  decls : List (String × Mod.Decl)
  /-- the functions declared `inline` whose calls the module inlines, own or imported, each with
  its body placed among the module's functions -/
  inl : List (InlFn ownSigs) := []

namespace ModSrcI

/-- The signatures of the imports, in order. -/
abbrev importSigs (m : ModSrcI) : List FSig := IfaceConv.sigs m.imports

/-- The postconditions of a module's imports. -/
abbrev posts (m : ModSrcI) : PostEnv (IfaceConv.sigs m.imports) := IfaceConv.posts m.imports

/-- The own functions that the module exports. -/
def exports (m : ModSrcI) : List (MemberI m.ownSigs) := m.members.filter (·.exported)

/-- The interfaces a module publishes. -/
def ifaces (m : ModSrcI) : List IfaceConv := m.exports.map (·.conv)

/-- The names of the exports. -/
def exportNames (m : ModSrcI) : List String := m.exports.map (·.conv.decl.name)

/-- The interface of export `n`, the first in `m.ifaces` with that name. -/
def ifaceOf (m : ModSrcI) (n : String) : Option IfaceConv := m.ifaces.find? (·.decl.name == n)

end ModSrcI

/-! ## A program as one module -/

namespace ModSrcI

/-- The source of a program `p` without a library of named functions as one module named `name`
that imports and exports nothing, holds `p` as its root program and declares the C functions `p` calls. -/
def ofProgram (name : String) (p : Program) : ModSrcI where
  name := name
  imports := []
  ownSigs := []
  own := .nil
  members := []
  root := some ⟨p.State, p.init, p.step⟩
  cImports := p.cExts
  decls := []

/-- The source of the library program `lp` as one module named `name` that imports and exports
nothing: the library's functions are its own members, each known by its interface in `members`,
and `lp`'s `init` and `step` form its root program. -/
def ofLib (name : String) (lp : LibProgram) (members : List (MemberI lp.fnSigs)) : ModSrcI where
  name := name
  imports := []
  ownSigs := lp.fnSigs
  own := lp.lib
  members := members
  root := some ⟨lp.State, lp.init, lp.step⟩
  cImports := []
  decls := []

end ModSrcI

end Millipede
