module

public import Millipede.Target.RV32.RoundTrip
public import Millipede.Target.RV.RoundTripReloc

/-!
# The field of a patched call (RV32)

`jal_field` says that the four bytes the linker writes for a `jal` relocation are the encoding
of `jal ra` to the symbol, so the machine fetches that `jal` at a patched call.
-/

namespace Millipede.RV32

open Millipede.Backend

/-- The field the linker writes for a `jal` relocation is the encoding of `jal ra` to the symbol's
offset from the field. -/
public theorem jal_field {callee site : Nat} {field : List UInt8}
    (h :
      Linker.relocField { kind := .jal, target := callee, place := site, addend := 0 } true =
        .ok field) :
    encodeBytes (.jalRel .ra ((callee : Int) - site)) = some field :=
  RV.jal_field_with false loadPattern storePattern h

end Millipede.RV32
