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
declared linear. `Data.Inj` says an encoding loses nothing and `Data.Fits` that every value is
admitted at its Core type, two facts that a caller of an effectful function reads values through,
and `deriving Data` proves both of a structure or enum whose fields have them.

`Agrees` relates the normal form of a function to a Core meaning. A meaning agrees with a normal
form when, for every argument on which the normal form gives a result, the meaning gives the same
result for the encoded arguments and leaves the world as it was. The statement `f.DenoteEq` that
`mp def` generates says that the meaning of `f.core` agrees with `f` whenever the meanings of the
callees agree with theirs.
-/

namespace Millipede

/-- A Lean type that stands for a Core type. This is data: the Core type and the encoding. -/
public class Data (α : Type) where
  /-- the Core type the Lean type stands for -/
  ty : Core.Ty
  /-- the Core value of a Lean value -/
  toVal : α → Core.Val

/-- A user type declared linear, by `deriving Linear, Data`: each of its values is used exactly
once, and its Core type has the `linear` flag set. -/
public class Linear (α : Type) : Prop

/-- The old value of a place that `let x := replace p e` binds to `x`, putting `e` in its place,
which is how a body takes a linear value out of a structure or a reference. `mp def` recognises a
call of this function on the right of a `let`. -/
@[expose]
public def replace {α : Type} (old _new : α) : α :=
  old

public instance : Data UInt64 :=
  ⟨.u64, fun x => .u64 x.toNat⟩

public instance : Data UInt8 :=
  ⟨.u8, fun x => .u8 x.toNat⟩

public instance : Data Bool :=
  ⟨.bool, fun b => .bool b⟩

public instance : Data usize :=
  ⟨.usize, fun n => .usize n⟩

/-- An `Int64` is held as its two's-complement pattern. -/
public instance : Data Int64 :=
  ⟨.i64, fun x => .i64 x.toBitVec.toNat⟩

public instance : Data UInt32 :=
  ⟨.u32, fun x => .scalar .u32 x.toNat⟩

/-- An `Int32` is held as its two's-complement pattern. -/
public instance : Data Int32 :=
  ⟨.i32, fun x => .scalar .i32 x.toBitVec.toNat⟩

public instance : Data Unit :=
  ⟨.unit, fun _ => .unit⟩

/-- `Empty` has no values; it is the type of what a loop without `return` returns. -/
public instance : Data Empty :=
  ⟨.unit, fun e => nomatch e⟩

public instance {α : Type} {n : Nat} [Data α] : Data (Arr α n) :=
  ⟨.arr (Data.ty α) n, fun a => .agg (a.toList.map Data.toVal)⟩

public instance {ε α : Type} [Data ε] [Data α] : Data (Result ε α) where
  ty := Core.Ty.result (Data.ty ε) (Data.ty α)
  toVal
    | .ok a => Core.Val.ok (Data.toVal a)
    | .err e => Core.Val.err (Data.toVal e)

public instance {α β : Type} [Data α] [Data β] : Data (α × β) :=
  ⟨Core.Ty.pair (Data.ty α) (Data.ty β), fun p => .agg [Data.toVal p.1, Data.toVal p.2]⟩

@[simp]
public theorem Data.toVal_u64 (x : UInt64) : Data.toVal x = .u64 x.toNat :=
  (rfl)

@[simp]
public theorem Data.toVal_u8 (x : UInt8) : Data.toVal x = .u8 x.toNat :=
  (rfl)

@[simp]
public theorem Data.toVal_bool (b : Bool) : Data.toVal b = .bool b :=
  (rfl)

@[simp]
public theorem Data.toVal_usize (n : usize) : Data.toVal n = .usize n :=
  (rfl)

@[simp]
public theorem Data.toVal_i64 (x : Int64) : Data.toVal x = .i64 x.toBitVec.toNat :=
  (rfl)

@[simp]
public theorem Data.toVal_u32 (x : UInt32) : Data.toVal x = .scalar .u32 x.toNat :=
  (rfl)

@[simp]
public theorem Data.toVal_i32 (x : Int32) : Data.toVal x = .scalar .i32 x.toBitVec.toNat :=
  (rfl)

@[simp]
public theorem Data.toVal_unit (u : Unit) : Data.toVal u = .unit :=
  (rfl)

@[simp]
public theorem Data.toVal_ok {ε α : Type} [Data ε] [Data α] (a : α) :
    Data.toVal (Result.ok a : Result ε α) = Core.Val.ok (Data.toVal a) :=
  (rfl)

@[simp]
public theorem Data.toVal_err {ε α : Type} [Data ε] [Data α] (e : ε) :
    Data.toVal (Result.err e : Result ε α) = Core.Val.err (Data.toVal e) :=
  (rfl)

@[simp]
public theorem Data.toVal_pair {α β : Type} [Data α] [Data β] (p : α × β) :
    Data.toVal p = .agg [Data.toVal p.1, Data.toVal p.2] :=
  (rfl)

@[simp]
public theorem Data.toVal_arr {α : Type} {n : Nat} [Data α] (a : Arr α n) :
    Data.toVal a = .agg (a.toList.map Data.toVal) :=
  (rfl)

/-- An encoding that loses nothing: two Lean values with the same Core value are equal. A ghost
field is left out of the encoding, but it is a proof, so two values that differ only there are
equal too. A caller of an effectful function reads the values the call gives back through it, as
`Effect.Exact` asks. This is proof-only, and `deriving Data` gives an instance to each structure
and enum whose fields have one. -/
public class Data.Inj (α : Type) [Data α] : Prop where
  /-- two values with one encoding are equal -/
  inj : ∀ a b : α, Data.toVal a = Data.toVal b → a = b

@[simp]
public theorem Data.toVal_inj {α : Type} [Data α] [Data.Inj α] {a b : α} :
    Data.toVal a = Data.toVal b ↔ a = b :=
  ⟨Data.Inj.inj a b, congrArg _⟩

public instance : Data.Inj UInt64 :=
  ⟨fun _ _ h => UInt64.toNat_inj.mp (Core.Val.scalar.inj h).2⟩

public instance : Data.Inj UInt8 :=
  ⟨fun _ _ h => UInt8.toNat_inj.mp (Core.Val.scalar.inj h).2⟩

public instance : Data.Inj Bool :=
  ⟨fun a b h => by cases a <;> cases b <;> simp_all [Data.toVal]⟩

public instance : Data.Inj usize :=
  ⟨fun _ _ h => (Core.Val.scalar.inj h).2⟩

public instance : Data.Inj Int64 :=
  ⟨fun _ _ h => Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Core.Val.scalar.inj h).2)⟩

public instance : Data.Inj UInt32 :=
  ⟨fun _ _ h => UInt32.toNat_inj.mp (Core.Val.scalar.inj h).2⟩

public instance : Data.Inj Int32 :=
  ⟨fun _ _ h => Int32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Core.Val.scalar.inj h).2)⟩

public instance : Data.Inj Unit :=
  ⟨fun _ _ _ => rfl⟩

public instance {α : Type} {n : Nat} [Data α] [Data.Inj α] : Data.Inj (Arr α n) :=
  ⟨fun _ _ h => Vector.toList_inj.mp ((List.map_inj_right Data.Inj.inj).mp (Core.Val.agg.inj h))⟩

public instance {α β : Type} [Data α] [Data β] [Data.Inj α] [Data.Inj β] : Data.Inj (α × β) :=
  ⟨fun _ _ h => by simp_all [Prod.ext_iff]⟩

public instance {ε α : Type} [Data ε] [Data α] [Data.Inj ε] [Data.Inj α] : Data.Inj (Result ε α) :=
  ⟨fun a b h => by cases a <;> cases b <;> simp_all⟩

/-- A type each of whose values fits its Core type at every width, which holds of a type that
holds no `usize`, since a size fits only below the word's size. A call's arguments must fit its
signature, and the automation reads that of a value of such a type, whatever it was computed by.
This is proof-only, and `deriving Data` gives an instance to each structure and enum whose fields
have one. -/
public class Data.Fits (α : Type) [Data α] : Prop where
  /-- every value fits the type at every width -/
  fits : ∀ (width : Core.Width) (a : α), (Data.ty α).admits width (Data.toVal a) = true

/-- A value of a type that fits is admitted at the type's Core type, which the automation
rewrites with before it unfolds `Ty.admits`, discharging the equation of the types by `rfl`. -/
-- readability-allow: binders (public simp rewrite rule with typeclass instances; consumed by external proofs)
public theorem Data.admits_of_fits {α : Type} [Data α] [Data.Fits α] {width : Core.Width}
    {ty : Core.Ty} (a : α) (same : Data.ty α = ty) : ty.admits width (Data.toVal a) = true := by
  rw [← same]
  exact Data.Fits.fits width a

/-- The value `a` fits its Core type at the width `width`, which a caller knows of a value an
effectful call gave back, since the callee's signature admits it, and needs when it passes the
value to another call. It is a definition of its own, so the automation reads it only as a
hypothesis. This is proof-only. -/
@[expose]
public def Data.Admitted {α : Type} [Data α] (width : Core.Width) (a : α) : Prop :=
  (Data.ty α).admits width (Data.toVal a) = true

/-- A value admitted at a Core type equal to its own type is `Data.Admitted`. -/
-- readability-allow: binders (public rewrite rule with typeclass instance; consumed by Meta/Proofs.lean)
public theorem Data.admitted_of_same {α : Type} [Data α] {width : Core.Width} {ty : Core.Ty} {a : α}
    (same : Data.ty α = ty) (h : ty.admits width (Data.toVal a) = true) :
    Data.Admitted width a := by
  unfold Data.Admitted
  rw [same]
  exact h

/-- A value that is `Data.Admitted` is admitted at its type's Core type, which the automation
rewrites with before it unfolds `Ty.admits`, as it does with `admits_of_fits`. -/
-- readability-allow: binders (public simp rewrite rule with typeclass instance; consumed by Meta/Proofs.lean)
public theorem Data.admits_of_admitted {α : Type} [Data α] {width : Core.Width} {ty : Core.Ty}
    (a : α) (same : Data.ty α = ty) (h : Data.Admitted width a) :
    ty.admits width (Data.toVal a) = true := by
  rw [← same]
  exact h

/-! The admission of a structure's fields and of an enum's payload, one rule per shape, which the
proof of a derived `Data.Fits` reads without unfolding `Ty.admits` at its fields. -/

public theorem Data.admits_struct {width : Core.Width} {fields : Core.TyList} {linear : Bool}
    {elems : List Core.Val} :
    (Core.Ty.struct fields linear).admits width (.agg elems) = fields.admitsAll width elems :=
  rfl

public theorem Data.admitsAll_cons {width : Core.Width} {ty : Core.Ty} {tys : Core.TyList}
    {v : Core.Val} {vs : List Core.Val} :
    (Core.TyList.cons ty tys).admitsAll width (v :: vs) =
      (ty.admits width v && tys.admitsAll width vs) :=
  rfl

public theorem Data.admitsAll_nil {width : Core.Width} :
    Core.TyList.nil.admitsAll width [] = true :=
  rfl

public theorem Data.admits_enum {width : Core.Width} {payloads : Core.TyList} {linear : Bool}
    {tag : Nat} {payload : Core.Val} :
    (Core.Ty.enum payloads linear).admits width (.enum tag payload) =
      payloads.admitsAt width tag payload :=
  rfl

public theorem Data.admitsAt_zero {width : Core.Width} {ty : Core.Ty} {tys : Core.TyList}
    {v : Core.Val} : (Core.TyList.cons ty tys).admitsAt width 0 v = ty.admits width v :=
  rfl

public theorem Data.admitsAt_succ {width : Core.Width} {ty : Core.Ty} {tys : Core.TyList}
    {tag : Nat} {v : Core.Val} :
    (Core.TyList.cons ty tys).admitsAt width (tag + 1) v = tys.admitsAt width tag v :=
  rfl

public theorem Data.admits_unit {width : Core.Width} : Core.Ty.unit.admits width .unit = true :=
  rfl

public instance : Data.Fits UInt64 :=
  ⟨fun _ a => by
    have := a.toNat_lt; simp [Data.ty, Core.Ty.admits, Core.Scalar.size];
    exact decide_eq_true (by omega)⟩

public instance : Data.Fits UInt8 :=
  ⟨fun _ a => by
    have := a.toNat_lt; simp [Data.ty, Core.Ty.admits, Core.Scalar.size];
    exact decide_eq_true (by omega)⟩

public instance : Data.Fits Int64 :=
  ⟨fun _ a => by
    have := a.toBitVec.isLt; simp [Data.ty, Core.Ty.admits, Core.Scalar.size];
    exact decide_eq_true (by omega)⟩

public instance : Data.Fits UInt32 :=
  ⟨fun _ a => by
    have := a.toNat_lt; simp [Data.ty, Core.Ty.admits, Core.Scalar.size];
    exact decide_eq_true (by omega)⟩

public instance : Data.Fits Int32 :=
  ⟨fun _ a => by
    have := a.toBitVec.isLt; simp [Data.ty, Core.Ty.admits, Core.Scalar.size];
    exact decide_eq_true (by omega)⟩

public instance : Data.Fits Bool :=
  ⟨fun _ a => by cases a <;> simp [Data.ty, Core.Ty.admits, Core.Scalar.size]⟩

public instance : Data.Fits Unit :=
  ⟨fun _ _ => rfl⟩

public instance {α : Type} {n : Nat} [Data α] [Data.Fits α] : Data.Fits (Arr α n) :=
  ⟨fun w a => by simp [Data.ty, Core.Ty.admits, Data.Fits.fits]⟩

public instance {ε α : Type} [Data ε] [Data α] [Data.Fits ε] [Data.Fits α] :
    Data.Fits (Result ε α) :=
  ⟨fun w r => by
    cases r <;>
      simp [Data.ty, Core.Ty.admits, Data.admitsAt_zero, Data.admitsAt_succ, Data.Fits.fits]⟩

public instance {α β : Type} [Data α] [Data β] [Data.Fits α] [Data.Fits β] : Data.Fits (α × β) :=
  ⟨fun w p => by
    simp [Data.ty, Core.Ty.admits, Data.admitsAll_cons, Data.admitsAll_nil, Data.Fits.fits]⟩

/-- The cost model of declared bounds: a generous number of instructions for every node of a
Core term and for a function's entry and exit, so that the bound covers what the backend
emits for any node. The build checks the compiled code against the declared number. -/
@[expose]
public def declaredCostModel : Core.CostModel :=
  ⟨fun _ _ => 16, 64⟩

end Millipede
