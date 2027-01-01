module

public import Millipede.Meta
public import Millipede.Meta.ProofTactics
public import Millipede.Lib.Bytes
public import Millipede.Lib.Parser
public import Millipede.Lib.Codec

/-!
# User proof library for Millipede programs

This module provides shared helper lemmas for verifying Millipede programs over slices, vectors,
sticky writers and canonical byte encodings. Importing it alongside `Millipede.Meta.ProofTactics`
brings the `@[mp_slice]`, `@[mp_scalar]` and `@[mp_state]` simp sets and the `mp_vc`, `mp_step`,
`mp_bytes`, `mp_arith` and `mp_frame` tactics into scope together with the byte-order and
sticky-writer lemmas they reference.
-/

namespace Millipede.Lib.Proof

/-! ## Sticky-writer chaining -/

/-- Sticky-writer append transition from `(ok, out, lo, hi)` to `(ok', out', lo', hi')` appending
`bytes` when `need` bytes of room suffice, advancing `lo` by `adv`. -/
public abbrev StickyStep {α : Type} (ok ok' : Bool) (out out' bytes : List α)
    (lo lo' hi hi' need adv : Nat) : Prop :=
  (ok' = true → ok = true ∧ out' = out ++ bytes) ∧
    (ok = true → lo + need ≤ hi → ok' = true ∧ lo' = lo + adv) ∧ hi' = hi

/-- Compose two consecutive sticky-writer operations whose append/room postconditions follow the
`StickyStep` shape. -/
public theorem sticky_chain {α : Type} {ok ok₁ ok₂ : Bool} {out out₁ out₂ b₁ b₂ : List α}
    {lo lo₁ lo₂ hi hi₁ hi₂ : Nat}
    (h₁ : StickyStep ok ok₁ out out₁ b₁ lo lo₁ hi hi₁ b₁.length b₁.length)
    (h₂ : StickyStep ok₁ ok₂ out₁ out₂ b₂ lo₁ lo₂ hi₁ hi₂ b₂.length b₂.length) :
    StickyStep ok ok₂ out out₂ (b₁ ++ b₂) lo lo₂ hi hi₂ (b₁.length + b₂.length)
      (b₁.length + b₂.length) := by
  refine ⟨fun h => ?_, fun h hroom => ?_, h₂.2.2.trans h₁.2.2⟩
  · obtain ⟨h1, rfl⟩ := h₂.1 h
    obtain ⟨h0, rfl⟩ := h₁.1 h1
    exact ⟨h0, List.append_assoc _ _ _⟩
  · obtain ⟨h1, hl1⟩ := h₁.2.1 h (by omega)
    obtain ⟨h2, hl2⟩ := h₂.2.1 h1 (by omega)
    exact ⟨h2, by omega⟩

/-- Evidence for advancing a bounded sticky-writer loop invariant by one write step. This is
proof-only evidence. -/
public structure StickyLoopStepHyp {α : Type} (ok ok₁ ok₂ : Bool) (out out₁ out₂ b₁ b₂ : List α)
    (lo lo₁ lo₂ hi hi₁ hi₂ need len₁ : Nat) : Prop where
  /-- total advance fits within the loop's room requirement `need` -/
  fits : len₁ + b₂.length ≤ need
  /-- prior loop invariant -/
  prefixStep : StickyStep ok ok₁ out out₁ b₁ lo lo₁ hi hi₁ need len₁
  /-- next single write step -/
  nextStep : StickyStep ok₁ ok₂ out₁ out₂ b₂ lo₁ lo₂ hi₁ hi₂ b₂.length b₂.length

/-- Advance a sticky-writer loop invariant by one step with a bounded total requirement `need`. -/
public theorem sticky_loop_step {α : Type} {ok ok₁ ok₂ : Bool} {out out₁ out₂ b₁ b₂ : List α}
    {lo lo₁ lo₂ hi hi₁ hi₂ need len₁ : Nat}
    (h : StickyLoopStepHyp ok ok₁ ok₂ out out₁ out₂ b₁ b₂ lo lo₁ lo₂ hi hi₁ hi₂ need len₁) :
    StickyStep ok ok₂ out out₂ (b₁ ++ b₂) lo lo₂ hi hi₂ need (len₁ + b₂.length) := by
  have hle := h.fits
  refine ⟨fun hok => ?_, fun hok hroom => ?_, h.nextStep.2.2.trans h.prefixStep.2.2⟩
  · obtain ⟨h1, rfl⟩ := h.nextStep.1 hok
    obtain ⟨h0, rfl⟩ := h.prefixStep.1 h1
    exact ⟨h0, List.append_assoc _ _ _⟩
  · obtain ⟨h1, hl1⟩ := h.prefixStep.2.1 hok hroom
    have hhi₁ := h.prefixStep.2.2
    obtain ⟨h2, hl2⟩ := h.nextStep.2.1 h1 (by omega)
    exact ⟨h2, by omega⟩

/-! ## Byte-order and list helpers -/

/-- Two-byte little-endian formatting expands to low byte then high byte. -/
public theorem fmtLE_two_eq (v : Nat) :
    Lib.Parser.fmtLE 2 v = [(v % 256).toUInt8, (v / 256 % 256).toUInt8] := by
  simp only [Lib.Parser.fmtLE, Lib.encodeLE, Lib.encodeBE, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.cons.injEq, and_true]
  constructor
  · apply UInt8.toNat_inj.mp
    simp
  · apply UInt8.toNat_inj.mp
    simp

/-- Replicating `min (a + 1) q` elements when `a < q` appends one element to `min a q`. -/
public theorem replicate_min_succ {α : Type} {a q : Nat} {x : α} (h : a < q) :
    List.replicate (min (a + 1) q) x = List.replicate (min a q) x ++ [x] := by
  rw [show min (a + 1) q = min a q + 1 by omega, List.replicate_succ']

/-- Writing one element to a `Vector` at `pos < n` appends that element to `toList.take pos`. -/
public theorem take_set_succ {α : Type} {n pos : Nat} (v : Vector α n) (x : α) (h : pos < n) :
    (v.set pos x h).toList.take (pos + 1) = v.toList.take pos ++ [x] :=
  Codec.vector_take_set_succ v x h

/-- Simplify the conditional slice equality produced by `&l[a...<a + b]` calls. -/
public theorem ite_slice_eq {α : Type} (x l : List α) (a b : Nat) :
    (if a = 0 ∧ b = l.length then x = l else x = (l.drop a).take b) = (x = (l.drop a).take b) := by
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · rfl

/-! ## `Effect.Exact` arity combinators -/

/-- `Effect.Exact` for a `Unit` return type with no mutable outputs. Proved by `Subsingleton.elim`.
-/
public theorem exact_unit {f : Unit → Core.Val × List Core.Val} : Effect.Exact f := fun a b _ =>
  Subsingleton.elim a b

/-- `Effect.Exact` for a single `Data`-encoded return value with no mutable outputs. Proved by
injectivity of `Data.toVal`. -/
public theorem exact_nil {α : Type} [Data α] [Data.Inj α] :
    Effect.Exact (fun b : α => (Data.toVal b, ([] : List Core.Val))) := by
  intro a b h
  simp only [Prod.mk.injEq, and_true, Data.toVal_inj] at h
  exact h

/-- `Effect.Exact` for one `Data`-encoded return value and one mutable output. Proved by `Prod.ext`
and injectivity of `Data.toVal`. -/
public theorem exact_1 {α β : Type} [Data α] [Data.Inj α] [Data β] [Data.Inj β] :
    Effect.Exact (fun b : α × β => (Data.toVal b.1, [Data.toVal b.2])) := by
  intro a b h
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, Data.toVal_inj] at h
  exact Prod.ext h.1 h.2

/-- Prepending one `Data`-encoded mutable output preserves `Effect.Exact`. Proved by applying `hf`
to the tail and `Data.toVal_inj` to the head. -/
public theorem exact_pair {α β γ : Type} [Data β] [Data.Inj β]
    {f : α × γ → Core.Val × List Core.Val} (hf : Effect.Exact f) :
    Effect.Exact
      (fun b : α × β × γ => ((f (b.1, b.2.2)).1, Data.toVal b.2.1 :: (f (b.1, b.2.2)).2)) := by
  intro a b h
  simp only [Prod.mk.injEq, List.cons.injEq, Data.toVal_inj] at h
  have hfg : (a.1, a.2.2) = (b.1, b.2.2) := hf (a.1, a.2.2) (b.1, b.2.2) (Prod.ext h.1 h.2.2)
  exact Prod.ext (Prod.mk.inj hfg).1 (Prod.ext h.2.1 (Prod.mk.inj hfg).2)

/-! ## Vector-prefix copy loop step -/

/-- Preconditions for extending a vector-prefix copy invariant from index `i` to `i + 1` by writing
`x` into `dst[i]`. This is proof-only evidence. -/
public structure SliceCopyHyp {α : Type} {n : Nat} (dst : Vector α n) (src : List α) (i : Nat)
    (x : α) : Prop where
  /-- The target index lies within the destination vector. -/
  dstLt : i < n
  /-- The target index lies within the source list. -/
  srcLt : i < src.length
  /-- The written value matches the source element at index `i`. -/
  elemEq : x = src[i]
  /-- The prefix strictly before index `i` already matches `src`. -/
  prefixEq : dst.toList.take i = src.take i

/-- Advancing a byte-copy loop by one index appends `src[i]` to the copied prefix. Proved by
combining `take_set_succ` with `List.take_succ_eq_append_getElem`. -/
public theorem slice_copy_step {α : Type} {n i : Nat} {dst : Vector α n} {src : List α} {x : α}
    (h : SliceCopyHyp dst src i x) :
    (dst.set i x h.dstLt).toList.take (i + 1) = src.take (i + 1) := by
  rw [take_set_succ dst x h.dstLt, h.prefixEq, h.elemEq, List.take_succ_eq_append_getElem h.srcLt]

end Millipede.Lib.Proof
