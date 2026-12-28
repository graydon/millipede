module

public import Millipede.Meta
public import Millipede.Meta.Frame

open Millipede
open scoped Std.WP

/-!
# Tests and benchmark for $O(1)$ lens framing and $O(N)$ structure setters

`BigState` is a 40-field structure (`≥ 20` fields, so `structSetters` emits opaque `BigState.set_<f>`
setters). The tests exercise `setterProj` reduction in `mp def` specifications and `keeps`, and
`O(1)` invariant preservation across lens-scoped updates via `Lens`, `DisjointLens`,
`Independent`, `Modifies`, `frame_keeps`, `frame_triple`, and `Steps.frame`.
-/

set_option experimental.vcgen true

namespace MetaFrameTest

/-- A 40-field state structure exercising opaque setters and $O(1)$ frame preservation. -/
public structure BigState where
  f00 : UInt64
  f01 : UInt64
  f02 : UInt64
  f03 : UInt64
  f04 : UInt64
  f05 : UInt64
  f06 : UInt64
  f07 : UInt64
  f08 : UInt64
  f09 : UInt64
  f10 : UInt64
  f11 : UInt64
  f12 : UInt64
  f13 : UInt64
  f14 : UInt64
  f15 : UInt64
  f16 : UInt64
  f17 : UInt64
  f18 : UInt64
  f19 : UInt64
  f20 : UInt64
  f21 : UInt64
  f22 : UInt64
  f23 : UInt64
  f24 : UInt64
  f25 : UInt64
  f26 : UInt64
  f27 : UInt64
  f28 : UInt64
  f29 : UInt64
  f30 : UInt64
  f31 : UInt64
  f32 : UInt64
  f33 : UInt64
  f34 : UInt64
  f35 : UInt64
  f36 : UInt64
  f37 : UInt64
  f38 : UInt64
  f39 : UInt64
  deriving Data

mp guard BigState frozen [f39]

/- Mutates `f00` and `f01` on a 40-field state while leaving all other fields untouched. -/
mp def bumpPair (s : &mut BigState) (delta : UInt64)
    requires s.f00.toNat + delta < 2 ^ 64
    ensures s'.f00.toNat = s.f00.toNat + delta ∧ s'.f01.toNat = delta ∧ s'.f39 = s.f39 : UInt64 := do
  s.f00 := s.f00 +% delta
  s.f01 := delta
  s.f00

/- A sequential update touching three fields of `BigState`. -/
mp def stepThree (s : &mut BigState)
    requires s.f00.toNat < 100
    ensures s'.f00 = s.f00 +% 1 ∧ s'.f10 = s.f10 +% 2 ∧ s'.f20 = 7 : Unit := do
  s.f00 := s.f00 +% 1
  s.f10 := s.f10 +% 2
  s.f20 := 7

#check (bumpPair.spec : ∀ _ _, _)
#check (bumpPair.keeps : ∀ _ _ _ _, _)
#check (stepThree.spec : ∀ _, _)
#check (stepThree.keeps : ∀ _ _, _)

/-! ## Lens and $O(1)$ frame-rule checks -/

/-- Lens focusing on `f00` of `BigState`. -/
@[expose] public def lensF00 : Lens BigState UInt64 where
  get s := s.f00
  set := BigState.set_f00
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Lens focusing on `f39` of `BigState`. -/
@[expose] public def lensF39 : Lens BigState UInt64 where
  get s := s.f39
  set := BigState.set_f39
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- `lensF00` and `lensF39` are disjoint. -/
public theorem disjoint_f00_f39 : DisjointLens lensF00 lensF39 where
  get_set_left _ _ := rfl
  get_set_right _ _ := rfl
  set_comm _ _ _ := rfl

/-- Increment `f00` via `lensF00.set`. -/
@[expose] public def incF00 (s : BigState) : Option (Unit × BigState) :=
  some ((), lensF00.set s (s.f00 +% 1))

/-- `incF00` modifies only `lensF00`. -/
public theorem incF00_modifies : Modifies incF00 lensF00 := by
  intro s r s' h
  cases h
  exact ⟨_, rfl⟩

/-- Any invariant over `f39` is preserved by `incF00` in $O(1)$ without inspecting `f01`..`f38`. -/
public theorem incF00_preserves_f39 (P : UInt64 → Prop) :
    ∀ s r s', incF00 s = some (r, s') → P s.f39 → P s'.f39 :=
  frame_keeps incF00_modifies (Independent.of_disjoint disjoint_f00_f39 P)

/-- Total-correctness `Std.WP.Triple` framing via `frame_triple`. -/
public theorem incF00_triple_framed (P : UInt64 → Prop) :
    ∀ s, Std.WP.Triple (incF00 s) (True ∧ P s.f39)
      (fun r => r.2.f00 = s.f00 +% 1 ∧ P r.2.f39) Lean.Order.bot := by
  simpa [lensF39] using
    frame_triple (P := fun _ => True) (Q := fun s (_ : Unit) s' => s'.f00 = s.f00 +% 1)
      incF00_modifies (Independent.of_disjoint disjoint_f00_f39 P) fun s => by
      constructor
      intro _
      simp only [incF00, lensF00, BigState.set_f00]
      exact (rfl : s.f00 + 1 = s.f00 + 1)

/-- Multi-step reactor preservation via `Steps.frame`. -/
public theorem incF00_steps_f39 (P : UInt64 → Prop) {a b : BigState}
    (h : Steps incF00 a b) (ha : P a.f39) : P b.f39 :=
  Steps.frame incF00_modifies (Independent.of_disjoint disjoint_f00_f39 P) h ha

end MetaFrameTest
