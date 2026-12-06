module

public import Millipede.Core.Decl
public import Millipede.Object.Obj

/-!
# Compiled units

A compiled unit is what the compile of one module gives: its relocatable object, its
interface, the declarations of its exports, and the names of the C functions it calls. It is the only thing about a module that anything
after its own compile reads. The compile of an importing module reads the interfaces of the units
it imports, and the linker reads the objects of the units of a program and the declarations of the
program's entry functions. No stage reads the Core terms of a module other than the one it
compiles, apart from the bodies that `inline` functions publish in their declarations.
-/

@[expose] public section

namespace Millipede

/-- The result of compiling one module: its object, its interface and the C functions it calls.
This is data. -/
structure CompiledUnit where
  /-- the relocatable object of the module -/
  object : Obj.Object
  /-- the declarations of the module's exports -/
  interface : Core.Interface
  /-- the C functions the module calls, which the linker must find in C objects -/
  cImports : List String := []
  deriving Inhabited

/-- The declarations of the exports of a list of units, in order. -/
def CompiledUnit.exports (units : List CompiledUnit) : List Core.Decl :=
  units.flatMap (·.interface.exports)

end Millipede
