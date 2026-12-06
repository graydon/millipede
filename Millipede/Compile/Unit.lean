module

public import Millipede.Core.Decl
public import Millipede.Object.Obj

/-!
# Compiled units

A compiled unit is what the compile of one module gives, and the only thing about the module that
anything after its compile reads: its relocatable object, its interface of export declarations,
the C functions it calls, the instances of generic functions it calls, and the bodies of its own
generic functions, from which the driver compiles each instance once for a program. An importing
module reads only interfaces, and the linker reads objects and the entry functions' declarations.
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
  /-- the instances of generic functions that the module's functions call, which the driver
  compiles once each for a program -/
  instances : List Core.Instance := []
  /-- the generic functions of the module, from which the driver compiles their instances; like
  the object, they are not part of the interface -/
  generics : List Core.Fn := []
  deriving Inhabited

/-- The declarations of the exports of a list of units, in order. -/
def CompiledUnit.exports (units : List CompiledUnit) : List Core.Decl :=
  units.flatMap (·.interface.exports)

end Millipede
