module

public import Tests.Sep.Modular
meta import Tests.Sep.Modular

@[expose] public section

/-!
# Tests for the region bases a module passes

A module's compile refuses a `base` instruction in any function but the entry, and a call that
passes a region base whose memory need does not fit in the caller's. The entry function's region
base is the address its `base` instruction reads, and its memory need is the data region's size
that its form gives. The suite compiles the modules of Tests/Sep/C.lean on both targets. With the
memory needs the front end gives, every module compiles, the module `top` that holds the entry
function included, which a check that made no fact of `base` would refuse. Module A has a `base`
statement put in front of its first function, and the compile refuses A. The modules B and C call
functions of module A that use memory, and with the memory needs of their own functions lowered
to zero the compile refuses each of them. A base check that ignored the callee's memory need would
let B and C through, which that check catches. With the form of its data region lowered to zero
bytes, the compile refuses `top`, whose entry passes its callee a region at offset 8. The region
size that `top`'s entry computes from the signatures it was compiled against equals the size the
program the modules make together gives, and signatures that claimed 8 more bytes each would give
a larger one, which the link's region would not hold.
-/

namespace Millipede.Tests.ModuleBase

open Millipede Millipede.Tests.Sep.Modular

/-- The modules of Tests/Sep/C.lean. -/
def srcs : List Mod.Src :=
  match Compile.lowerAt Sep.C.prog with
  | .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ Sep.C.prog.memForm l with
    | .ok srcs => srcs
    | .error _ => []
  | .error _ => []

/-- Whether each module compiles after `f` changes the module named `n`, with the signatures of
the unchanged modules. -/
def compiles (t : Target) (n : String) (f : Mod.Src → Mod.Src) : List (String × Bool) :=
  match Mod.Tgt.of? t {} with
  | some T => match Mod.compileAll T {} srcs with
    | .ok outs =>
      let sigs := Mod.mapOfList (Mod.expList outs)
      srcs.map fun s =>
        let s' := if s.name = n then f s else s
        (s.name, (Mod.compile T {} s' fun m => (sigs[m]?).map (·.2)).toBool)
    | .error _ => []
  | none => []

/-- Module `s` with a `base` statement in front of its first function. -/
def withBase (s : Mod.Src) : Mod.Src :=
  { s with fns := match s.fns with
    | f :: fs => { f with body := .seq (.base 3) f.body } :: fs
    | [] => [] }

/-- Module `s` with every memory need of its own functions zero. -/
def zeroMem (s : Mod.Src) : Mod.Src := { s with fns := s.fns.map fun f => { f with mem := 0 } }

/-- Module `s` with the form of its data region's size zero, when it holds the entry function. -/
def zeroForm (s : Mod.Src) : Mod.Src :=
  { s with top := s.top.map fun (m, fr, _) => (m, fr, { base := 0, sites := [] }) }

/-- info: [[true, true, true, true], [true, true, true, true]] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t => (compiles t "" id).map (·.2)

/-- info: [[false, true, true, true], [false, true, true, true]] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t => (compiles t "Millipede.Tests.Sep.A" withBase).map (·.2)

/-- info: [[false, false], [false, false]] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t =>
  ["Millipede.Tests.Sep.B", "Millipede.Tests.Sep.C"].map fun n =>
    ((compiles t n zeroMem).lookup n).getD true

/-- info: [false, false] -/
#guard_msgs in
#eval [x64Linux, arm64Linux].map fun t => ((compiles t "top" zeroForm).lookup "top").getD true

/-- The data region's size that the module holding the entry function computes from its form, with
the memory needs of the signatures it was compiled against, each raised by `more`, and of its own
functions, next to the size that the program the modules make together gives its data region. -/
def topNeed (more : Nat) : Option (Nat × Nat) := do
  let outs ← (Mod.compileAll (Mod.x64Tgt {}) {} srcs).toOption
  let s ← srcs.getLast?
  let out ← outs.getLast?
  let (_, _, f) ← s.top
  pure (Mod.regionOf (Mod.mapOfList (out.imports.map (fun sg => (sg.name, sg.memNeed + more)) ++
    s.memList)) f, (Mod.combined srcs).1.mem)

/-- info: some (1105, 1105) -/
#guard_msgs in
#eval topNeed 0

/-- info: some (1113, 1105) -/
#guard_msgs in
#eval topNeed 8

end Millipede.Tests.ModuleBase
