module

public import Millipede.Backend.Asm
public import Millipede.Compile.LinSyntax

/-!
# Emitting an object

`emitModule` gives the relocatable object of a Lin module after register allocation, given the
target's way of selecting and assembling one function. It assembles each function on its own and
lays the functions out one after another in a single `.text` section, each starting at a
multiple of the target's alignment, with the target's trapping byte in the gaps. Each function
gets a global symbol at its offset, and each extern gets an undefined symbol.

Every call is relocated against the called symbol, a call of a function of the same module
included, so the parts of a module are joined by the linker exactly as modules are. The code has
no absolute addresses, so it is position independent, and its section is never writable.
-/

@[expose] public section

namespace Millipede.Backend

/-- How a target lays out code in `.text`. This is data, one value per target. -/
structure TextLayout where
  /-- the machine the object is for -/
  machine : Obj.Machine
  /-- the alignment of each function, a power of two -/
  fnAlign : Nat
  /-- the byte that fills the gaps between functions, which traps if it is ever run -/
  padByte : UInt8

/-- One assembled function placed in `.text`. This is data. -/
structure PlacedFn where
  /-- the function's symbol -/
  name : String
  /-- the offset of its first byte in `.text` -/
  offset : Nat
  /-- its assembled code -/
  asm : AsmOut

/-- Place assembled functions from offset `start` on, each at a multiple of `fnAlign`. -/
def placeFns (fnAlign : Nat) : Nat → List (String × AsmOut) → List PlacedFn
  | _, [] => []
  | start, (name, asm) :: rest =>
    let offset := (start + fnAlign - 1) / fnAlign * fnAlign
    { name, offset, asm } :: placeFns fnAlign (offset + asm.bytes.length) rest

/-- The bytes of `.text`: each function's bytes at its offset, padded with `padByte`. -/
def textBytes (padByte : UInt8) (placed : List PlacedFn) : List UInt8 :=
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

/-- The object of assembled functions placed in one `.text` section, with an undefined symbol for
each extern. -/
def placeObject (layout : TextLayout) (assembled : List (String × AsmOut))
    (externs : List String) : Except String Obj.Object := do
  let placed := placeFns layout.fnAlign 0 assembled
  let symbols := moduleSymbols placed externs
  let relocs ← placed.flatMapM (fnRelocs symbols)
  return {
    sections := [{ name := ".text", kind := .text, align := layout.fnAlign,
                   bytes := textBytes layout.padByte placed }]
    symbols, relocs, machine := layout.machine }

/-- The relocatable object of a Lin module after register allocation, with the target's selection
and assembly of one function given as an argument. -/
def emitModule {L : Type} (layout : TextLayout) (assembleFn : Lin.Fn L → Except String AsmOut)
    (mod : Lin.Module L) : Except String Obj.Object := do
  let assembled ← mod.fns.mapM fun fn => do
    let asm ← assembleFn fn
    return (fn.name, asm)
  let names := mod.fns.map (·.name) ++ mod.externs
  if !allDistinct names then
    throw s!"select: module {mod.name} names a symbol twice"
  placeObject layout assembled mod.externs

end Millipede.Backend
