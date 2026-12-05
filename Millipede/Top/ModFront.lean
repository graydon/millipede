module

public import Millipede.Object.ModuleFile
public import Millipede.Extern.CExt
public import Millipede.Compile.RefDef
public import Millipede.Core.Iface
public import Millipede.Compile.PadStores
public import Millipede.Compile.LowerSig

@[expose] public section

/-!
# Checks and records shared by the module compiler

The module compiler `Mod.build` (Top/ModFrontL.lean) refuses an export that may leave padding in its
caller's memory that no exit store zeroes, which `referentCanon` and `resultCanon` decide from a
type. After the backend it records in its output the declaration that each export and import was
built from (`Mod.Out.recordDecls`), and a list of modules is compiled in order, each against the
signatures that the earlier modules export (`Mod.sigsOf`).
-/

namespace Millipede

/-- Whether a `&mut` referent of type `t` leaves its caller's memory with bytes Core fixes: its
shape has no padding, or it is laid out as cells of a shape without padding, whose viewed cells a
slice lends. -/
def referentPadFree (t : Ty) : Bool :=
  match t.data.shape with
  | .slots _ sh => sh.padFree
  | sh => sh.padFree

/-- Whether the export's exit stores leave a `&mut` referent of type `t` with bytes Core fixes: it
has no padding (`referentPadFree`), or its padding lies at fixed offsets (`Shape.padStatic`), which
`RModes.padExit` zeroes. An array or slice of padded elements is neither. -/
def referentCanon (t : Ty) : Bool := referentPadFree t || t.data.shape.padStatic

/-- Whether the export's exit stores leave the result of type `r` with bytes Core fixes: it has no
padding, or it goes through the result pointer and its padding lies at fixed offsets. A result in
words with padding would carry its padding bytes in registers. -/
def resultCanon (r : Ty) : Bool := r.data.shape.padFree || (Flat.resPtr r && r.data.shape.padStatic)

namespace Mod

/-- Output `out` with the declarations `decls` recorded for its exports and imports, each found by
its name, so that the link compares the declaration an importer was built against with the one its
exporter was built from. -/
def Out.recordDecls (out : Out) (decls : List (String × Decl)) : Out :=
  let declOf := fun n => (decls.find? (·.1 == n)).map (·.2)
  { out with expDecls := out.exports.map (declOf ·.name), impDecls := out.imports.map (declOf ·.name) }

/-- The signature of each function that one of the compiled modules `outs` exports, from the first
module that exports it. -/
def sigsOf (outs : List Out) : String → Option Sig :=
  fun n => (outs.flatMap (·.exports)).find? (·.name == n)

end Mod

end Millipede
