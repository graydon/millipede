module

public import Millipede.Core.Sem
public import Millipede.Core.Contract
public import Millipede.Core.Interval
public import Millipede.Meta.Ops

/-!
# Lean values as Core values

`Data α` says how a Lean type stands for a Core type: `Data.ty` is the Core type and
`Data.toVal` gives the Core value of a Lean value. The scalars, `Unit`, `Arr`, `Result` and pairs
have instances here, and `deriving Data` gives one to a structure.

`Agrees` relates the normal form of a function to a Core meaning. A meaning agrees with a normal
form when, for every argument on which the normal form gives a result, the meaning gives the same
result for the encoded arguments and leaves the world as it was. The statement `f.DenoteEq` that
`mp def` generates says that the meaning of `f.core` agrees with `f` whenever the meanings of the
callees agree with theirs.
-/

@[expose] public section

namespace Millipede

/-- A Lean type that stands for a Core type. This is data: the Core type and the encoding. -/
class Data (α : Type) where
  /-- the Core type the Lean type stands for -/
  ty : Core.Ty
  /-- the Core value of a Lean value -/
  toVal : α → Core.Val

instance : Data UInt64 := ⟨.u64, fun x => .u64 x.toNat⟩
instance : Data UInt8 := ⟨.u8, fun x => .u8 x.toNat⟩
instance : Data Bool := ⟨.bool, fun b => .bool b⟩
instance : Data usize := ⟨.usize, fun n => .usize n⟩
instance : Data Unit := ⟨.unit, fun _ => .unit⟩

instance {α : Type} {n : Nat} [Data α] : Data (Arr α n) :=
  ⟨.arr (Data.ty α) n, fun a => .agg (a.toList.map Data.toVal)⟩

instance {ε α : Type} [Data ε] [Data α] : Data (Result ε α) where
  ty := Core.Ty.result (Data.ty ε) (Data.ty α)
  toVal
    | .ok a => Core.Val.ok (Data.toVal a)
    | .err e => Core.Val.err (Data.toVal e)

instance {α β : Type} [Data α] [Data β] : Data (α × β) :=
  ⟨Core.Ty.pair (Data.ty α) (Data.ty β), fun p => .agg [Data.toVal p.1, Data.toVal p.2]⟩

/-- The outcome a Core meaning gives for a call whose normal form returns `r`: the encoded
result, no final values of references, and the world unchanged. -/
def Data.callResult {α : Type} [Data α] (r : α) (world : World) : Core.CallResult :=
  { result := Data.toVal r, finals := [], world }

end Millipede
