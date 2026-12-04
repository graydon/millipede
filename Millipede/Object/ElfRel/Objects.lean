module

public import Millipede.Top.Compile
public import Millipede.Target.X64.SelectCall
public import Millipede.Object.ElfRel.Write
public import Millipede.Compile.CCheck

@[expose] public section

/-!
# Objects for the system linker

A program that calls a C function compiles only to an object, because Millipede's linker resolves
no symbol outside the program. `cPlat` is the x64 platform on which the selector accepts calls of C
functions, and a `SysObject` is the relocatable ELF file of an assembled object with its entry
symbol and stack bound. The system linker links the object with the C code, and nothing is proved
of what it makes.
-/

namespace Millipede.Compile

/-- The x64 platform that accepts calls of C functions in the programs that pass `align`, and
refuses a C call elsewhere with the message `alignErr`. -/
def cPlatOf (align : Lin.Prog → Bool) (alignErr : String) : X64.Plat :=
  { cCalls := true, align, alignErr }

/-- The x64 platform that accepts calls of C functions in a whole program that passes
`X64.alignOk`. -/
def cPlat : X64.Plat := cPlatOf X64.alignOk X64.alignMsg

/-- An object for the system linker, which is data: the bytes of the relocatable file, the symbol
where execution starts and the program's stack bound in bytes. -/
structure SysObject where
  bytes : ByteArray
  entry : String
  stack : Nat

/-- The object file for the system linker of an object with its linker settings. -/
def SysObject.ofLink (r : Obj × Link.Config) : Except String SysObject := do
  let bytes ← ElfRel.writeByteArray ElfRel.x64 r.1
  pure ⟨bytes, r.2.entry, r.2.stackSize⟩

end Millipede.Compile
