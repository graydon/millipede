module

public import Millipede.Target.X64.Kit
public import Millipede.Target.X64.Asm
public import Millipede.Backend.Emit

/-!
# Emitting an x86-64 object

`emitModule` selects and assembles each function of a Lin module on its own and places them with
the generic `Backend.emitModule`.
-/

namespace Millipede.X64

/-- How x86-64 code is laid out in `.text`: each function at a multiple of 16 bytes, with `int3`,
which traps if it is ever run, in the gaps. -/
@[expose]
public def textLayout : Backend.TextLayout :=
  { machine := .x86_64, fnAlign := 16, padByte := 0xCC }

/-- The relocatable object of a Lin module after register allocation, with the selector given as
an argument, so that a test can seed a bug in it. -/
@[expose]
public def emitModuleWith (selectFn : Lin.Fn (Lin.Loc Reg) → Except String (List Instr))
    (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object :=
  Backend.emitModule textLayout
    (fun fn => do
      assemble (← selectFn fn))
    mod

/-- The relocatable object of a Lin module after register allocation. -/
@[expose]
public def emitModule (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object :=
  emitModuleWith select mod

end Millipede.X64
