module

public import Tests.Sep.Inline
public import Tests.Sep.Modular
meta import Tests.Sep.Inline
meta import Tests.Sep.Modular

@[expose] public section

/-!
# Private copies of `inline` functions

The program of Tests/Sep/C.lean calls `A.keep`, which is declared `inline`, from C's step. With
every Core pass off the inliner leaves that call in place, so module compilation gives C a private
copy of `keep`, named `Millipede.Tests.Sep.A.keep%Millipede.Tests.Sep.C`, and C's object calls the
copy instead of A's `keep`. No other function gets a copy, because every other function that a
module calls in another module is on the entry's `noInline` list. `Tests.splitCompile` compiles the
program on both targets, which runs the check that the program the modules make together, with
the copy, follows the linearized program. Two seeded bugs are caught. Copies whose callers still
call A's `keep` leave C importing `keep` and its object calling A's symbol, and a copy whose frame
differs from its original fails the check.
-/

namespace Millipede.Tests.Sep.Private

open Millipede

/-- The module of the program, which holds C's functions and the main statement. -/
def topMod : String := "Millipede.Tests.Sep.C"

/-- The options with every Core pass off, so the inliner inlines nothing, and the driver entry's
`noInline` list. -/
def noInl : Compile.Options :=
  { opt := { Opt.Config.none with noInline := Inline.entry.noInline } }

/-- The program lowered without Core passes. -/
def low : Compile.Lowered :=
  match Compile.lowerAt C.prog with
  | .ok l => l
  | .error _ => ⟨⟨[], .skip, 0⟩, 0⟩

/-- The lowered program with the private copies of module compilation. -/
def copies : Mod.Copies := Mod.privatize Modular.modOfName topMod Inline.entry.noInline low

/-- The table name of `keep`. -/
def keepName : String := "Millipede.Tests.Sep.A.keep"
/-- The table name of the copy of `keep` in C. -/
def keepCopy : String := Mod.copyName keepName topMod

/--
info: [("Millipede.Tests.Sep.A.keep%Millipede.Tests.Sep.C", "Millipede.Tests.Sep.C"),
  ("Millipede.Tests.Sep.A.big%Millipede.Tests.Sep.C", "Millipede.Tests.Sep.C"),
  ("Millipede.Tests.Sep.A.twist%Millipede.Tests.Sep.B", "Millipede.Tests.Sep.B")]
-/
#guard_msgs in
#eval copies.owner.toList

/-- The module units of a program with copies. -/
def unitsOf (c : Mod.Copies) : List Mod.Src :=
  (Mod.split (c.modOf Modular.modOfName) topMod "program" ⟨"", "", [], []⟩ c.lowered (Mod.coreDefs Sep.C.prog)).toOption.getD []

/-- Whether C's unit holds the copy of `keep` and does not import `keep`, and C's x64 object calls
the copy and not A's `keep`. -/
def callsCopy (c : Mod.Copies) : Bool :=
  let srcs := unitsOf c
  match srcs.find? (·.name == topMod), Mod.compileAll (Mod.x64Tgt noInl) noInl srcs with
  | some s, .ok outs =>
    let relocTo := fun (o : Mod.Out) (sym : String) => o.fobjs.any (·.relocs.any (·.sym == sym))
    s.fns.any (·.name == keepCopy) && !s.imports.contains keepName &&
      (outs.find? (·.name == topMod)).any fun o => relocTo o keepCopy && !relocTo o keepName
  | _, _ => false

#guard callsCopy copies

-- the seeded bug: the copies are made but C still calls A's `keep`
#guard !callsCopy { copies with lowered := low }

/-- Whether the check of `Tests.splitCompile` passes for the modules of a program with copies. -/
def foldOk (c : Mod.Copies) : Bool := Mod.foldCheck low (Mod.combined (unitsOf c)).1 c.origOf

#guard foldOk copies

-- the seeded bug: a copy whose frame is not its original's
#guard !foldOk { copies with lowered := { copies.lowered with tab := { copies.lowered.tab with
  funs := copies.lowered.tab.funs.map fun f =>
    if f.name == keepCopy then { f with frame := f.frame + 1 } else f } } }

/-- info: [true] -/
#guard_msgs in
#eval [x64Linux].map fun t =>
  (Tests.splitCompile noInl Modular.modOfName topMod [] C.prog t).toBool

end Millipede.Tests.Sep.Private
