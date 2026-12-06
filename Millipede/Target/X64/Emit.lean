module

public import Millipede.Target.X64.Patterns
public import Millipede.Target.X64.Asm
public import Millipede.Backend.Emit

/-!
# Emitting an x86-64 object

`emitModule` gives the relocatable object of a Lin module after register allocation: it selects
and assembles each function on its own and places them with the generic `Backend.emitModule`,
each at a multiple of 16 bytes with `int3` bytes in the gaps. Every call becomes a `call rel32`
with a relocation against the called symbol.
-/

@[expose] public section

namespace Millipede.X64

/-- How x86-64 code is laid out in `.text`: each function at a multiple of 16 bytes, with `int3`,
which traps if it is ever run, in the gaps. -/
def textLayout : Backend.TextLayout := { machine := .x86_64, fnAlign := 16, padByte := 0xCC }

/-- The relocatable object of a Lin module after register allocation, with the selector given as
an argument, so that a test can seed a bug in it. -/
def emitModuleWith (selectFn : Lin.Fn (Lin.Loc Reg) → Except String (List Instr))
    (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object :=
  Backend.emitModule textLayout (fun fn => do assemble (← selectFn fn)) mod

/-- The relocatable object of a Lin module after register allocation. -/
def emitModule (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object :=
  emitModuleWith select mod

end Millipede.X64
