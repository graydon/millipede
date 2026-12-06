module

public import Millipede.Target.X64.Patterns
public import Millipede.Target.X64.Asm

/-!
# Emitting an x86-64 object

`emitModule` gives the relocatable object of a Lin module after register allocation. It selects
and assembles each function on its own and lays the functions out one after another in a single
`.text` section, each starting at a multiple of 16 bytes, with `int3` bytes in the gaps. Each
function gets a global symbol at its offset, and each extern gets an undefined symbol.

Every call becomes a `call rel32` with a relocation against the called symbol, a call of a
function of the same module included, so the parts of a module are joined by the linker exactly
as modules are. The code has no absolute addresses, so it is position independent, and its
section is never writable.
-/

@[expose] public section

namespace Millipede.X64

/-- The alignment of each function in `.text`. -/
def fnAlign : Nat := 16

/-- The byte that fills the gaps between functions, `int3`, which traps if it is ever run. -/
def padByte : UInt8 := 0xCC

/-- One assembled function placed in `.text`. This is data. -/
structure PlacedFn where
  /-- the function's symbol -/
  name : String
  /-- the offset of its first byte in `.text` -/
  offset : Nat
  /-- its assembled code -/
  asm : AsmOut

/-- Place assembled functions from offset `start` on, each at a multiple of `fnAlign`. -/
def placeFns : Nat → List (String × AsmOut) → List PlacedFn
  | _, [] => []
  | start, (name, asm) :: rest =>
    let offset := (start + fnAlign - 1) / fnAlign * fnAlign
    { name, offset, asm } :: placeFns (offset + asm.bytes.length) rest

/-- The bytes of `.text`: each function's bytes at its offset, padded with `padByte`. -/
def textBytes (placed : List PlacedFn) : List UInt8 :=
  placed.foldl (fun bytes fn =>
    bytes ++ List.replicate (fn.offset - bytes.length) padByte ++ fn.asm.bytes) []

/-- The symbols of a module: a global symbol for each function, then an undefined one for each
extern. -/
def moduleSymbols (placed : List PlacedFn) (externs : List String) : List Obj.Symbol :=
  placed.map (fun fn =>
      { name := fn.name, def? := some (0, fn.offset), global := true, size := fn.asm.bytes.length })
    ++ externs.map fun name => { name, def? := none, global := true }

/-- The relocations of one placed function, against the symbol of each call. A call of a symbol
that is neither a function of the module nor an extern is refused. -/
def fnRelocs (symbols : List Obj.Symbol) (fn : PlacedFn) : Except String (List Obj.Reloc) :=
  fn.asm.relocs.mapM fun reloc =>
    match symbols.findIdx? (·.name == reloc.symbol) with
    | some symbol =>
      .ok { sectionIdx := 0, offset := fn.offset + reloc.offset, symbol, kind := reloc.kind,
            addend := reloc.addend }
    | none =>
      .error s!"select: function {fn.name} calls {reloc.symbol}, which is neither defined nor \
        declared extern"

/-- The relocatable object of a Lin module after register allocation, with the selector given as
an argument, so that a test can seed a bug in it. -/
def emitModuleWith (selectFn : Lin.Fn (Lin.Loc Reg) → Except String (List Instr))
    (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object := do
  let assembled ← mod.fns.mapM fun fn => do
    let instrs ← selectFn fn
    let asm ← assemble instrs
    return (fn.name, asm)
  let names := mod.fns.map (·.name) ++ mod.externs
  if !allDistinct names then
    throw s!"select: module {mod.name} names a symbol twice"
  let placed := placeFns 0 assembled
  let symbols := moduleSymbols placed mod.externs
  let relocs ← placed.flatMapM (fnRelocs symbols)
  return {
    sections := [{ name := ".text", kind := .text, align := fnAlign, bytes := textBytes placed }]
    symbols, relocs }

/-- The relocatable object of a Lin module after register allocation. -/
def emitModule (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object :=
  emitModuleWith select mod

end Millipede.X64
