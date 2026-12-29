module

public import Millipede.Meta.Data

/-!
# Proposition fields in normal forms

A structure field whose type is a proposition is ghost data: it takes no space, Core never sees
it, and a value of the structure always meets it. A refinement type is the same thing for one
scalar, an `abbrev` of a Lean `Subtype` such as `{p : UInt64 // 0 < p.toNat}`, whose proposition
is the field `property`.

Building a value of such a type in a normal form is therefore a partial operation, whose obligation
is the proposition. `Op.ghost p k` is defined when `p` holds and then continues with `k` and the
proof, so a structure's checked constructor `T.mk?`, which `deriving Data` makes, and `Op.refine`
for a refinement type return `none` when the proposition fails, and `vcgen` turns the failing
branch into a goal, as for the other partial operations of `Millipede.Op`. `Op.ghost_eq_some` reads
such a construction in the proof of `f.denote_eq`.

A refinement type stands for a Core structure of one field, its value, so it is a word-form
value wherever its scalar is.
-/

namespace Millipede

namespace Op

/-- Continue with `k` and a proof of `p`, defined when `p` holds. A ghost field's obligation. -/
@[spec, expose]
public def ghost {α : Type} (p : Prop) [Decidable p] (k : p → Option α) : Option α :=
  if h : p then k h else throw ()

/-- The value `a` of a refinement type, defined when `a` meets the refinement. -/
@[reducible, spec, expose]
public def refine {α : Type} {p : α → Prop} [DecidablePred p] (a : α) : Option (Subtype p) :=
  ghost (p a) fun h => pure ⟨a, h⟩

/-- A construction with a ghost field gives a value exactly when its proposition holds and the
rest gives that value. The decision of the proposition is found by unification, since a checked
constructor's instance need not be the one instance search finds where the lemma is used. -/
public theorem ghost_eq_some {α : Type} {p : Prop} {inst : Decidable p} {k : p → Option α} {c : α} :
    @ghost α p inst k = some c ↔ ∃ h : p, k h = some c := by
  unfold ghost
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw]

end Op

/-- A refinement type is laid out as a structure of one field, its value. -/
public instance {α : Type} [Data α] {p : α → Prop} : Data (Subtype p) :=
  ⟨.struct (Core.TyList.ofList [Data.ty α]) false, fun x => .agg [Data.toVal x.val]⟩

@[simp]
public theorem Data.toVal_subtype {α : Type} [Data α] {p : α → Prop} (x : Subtype p) :
    Data.toVal x = .agg [Data.toVal x.val] :=
  (rfl)

end Millipede
