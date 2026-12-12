module

public import Millipede.Core.Sem
public import Millipede.Core.Contract
public import Millipede.Core.Interval
public import Millipede.Core.Cost
public import Millipede.Meta.Ops

/-!
# Lean values as Core values

`Data α` says how a Lean type stands for a Core type: `Data.ty` is the Core type and
`Data.toVal` gives the Core value of a Lean value. The scalars, `Unit`, `Arr`, `Result` and pairs
have instances here, and `deriving Data` gives one to a structure. `Linear α` marks a user type
declared linear.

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

/-- A user type declared linear, by `deriving Linear, Data`: each of its values is used exactly
once, and its Core type has the `linear` flag set. -/
class Linear (α : Type) : Prop

/-- The old value of a place that `let x := replace p e` binds to `x`, putting `e` in its place,
which is how a body takes a linear value out of a structure or a reference. `mp def` recognises a
call of this function on the right of a `let`. -/
def replace {α : Type} (old _new : α) : α := old

instance : Data UInt64 := ⟨.u64, fun x => .u64 x.toNat⟩
instance : Data UInt8 := ⟨.u8, fun x => .u8 x.toNat⟩
instance : Data Bool := ⟨.bool, fun b => .bool b⟩
instance : Data usize := ⟨.usize, fun n => .usize n⟩
instance : Data Unit := ⟨.unit, fun _ => .unit⟩

/-- `Empty` has no values; it is the type of what a loop without `return` returns. -/
instance : Data Empty := ⟨.unit, fun e => nomatch e⟩

instance {α : Type} {n : Nat} [Data α] : Data (Arr α n) :=
  ⟨.arr (Data.ty α) n, fun a => .agg (a.toList.map Data.toVal)⟩

instance {ε α : Type} [Data ε] [Data α] : Data (Result ε α) where
  ty := Core.Ty.result (Data.ty ε) (Data.ty α)
  toVal
    | .ok a => Core.Val.ok (Data.toVal a)
    | .err e => Core.Val.err (Data.toVal e)

instance {α β : Type} [Data α] [Data β] : Data (α × β) :=
  ⟨Core.Ty.pair (Data.ty α) (Data.ty β), fun p => .agg [Data.toVal p.1, Data.toVal p.2]⟩

@[simp] theorem Data.toVal_u64 (x : UInt64) : Data.toVal x = .u64 x.toNat := (rfl)
@[simp] theorem Data.toVal_u8 (x : UInt8) : Data.toVal x = .u8 x.toNat := (rfl)
@[simp] theorem Data.toVal_bool (b : Bool) : Data.toVal b = .bool b := (rfl)
@[simp] theorem Data.toVal_usize (n : usize) : Data.toVal n = .usize n := (rfl)
@[simp] theorem Data.toVal_unit (u : Unit) : Data.toVal u = .unit := (rfl)
@[simp] theorem Data.toVal_ok {ε α : Type} [Data ε] [Data α] (a : α) :
    Data.toVal (Result.ok a : Result ε α) = Core.Val.ok (Data.toVal a) := (rfl)
@[simp] theorem Data.toVal_err {ε α : Type} [Data ε] [Data α] (e : ε) :
    Data.toVal (Result.err e : Result ε α) = Core.Val.err (Data.toVal e) := (rfl)
@[simp] theorem Data.toVal_pair {α β : Type} [Data α] [Data β] (p : α × β) :
    Data.toVal p = .agg [Data.toVal p.1, Data.toVal p.2] := (rfl)
@[simp] theorem Data.toVal_arr {α : Type} {n : Nat} [Data α] (a : Arr α n) :
    Data.toVal a = .agg (a.toList.map Data.toVal) := (rfl)

/-- The cost model of declared bounds: a generous number of instructions for every node of a
Core term and for a function's entry and exit, so that the bound covers what the backend
emits for any node. The build checks the compiled code against the declared number. -/
def declaredCostModel : Core.CostModel := ⟨fun _ _ => 16, 64⟩

end Millipede
