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

/-- Compose two consecutive sticky-writer operations whose append/room postconditions follow the
standard `(ok' → ok ∧ out' = out ++ bs) ∧ (ok → lo + bs.length ≤ hi → ok' ∧ lo' = lo + bs.length) ∧ hi' = hi`
shape. -/
public theorem sticky_chain {α : Type} {ok ok₁ ok₂ : Bool} {out out₁ out₂ : List α}
    {lo lo₁ lo₂ hi hi₁ hi₂ : Nat} {b₁ b₂ : List α}
    (h₁ : (ok₁ = true → ok = true ∧ out₁ = out ++ b₁) ∧
      (ok = true → lo + b₁.length ≤ hi →
        ok₁ = true ∧ lo₁ = lo + b₁.length) ∧ hi₁ = hi)
    (h₂ : (ok₂ = true → ok₁ = true ∧ out₂ = out₁ ++ b₂) ∧
      (ok₁ = true → lo₁ + b₂.length ≤ hi₁ →
        ok₂ = true ∧ lo₂ = lo₁ + b₂.length) ∧ hi₂ = hi₁) :
    (ok₂ = true → ok = true ∧ out₂ = out ++ (b₁ ++ b₂)) ∧
      (ok = true → lo + (b₁.length + b₂.length) ≤ hi →
        ok₂ = true ∧ lo₂ = lo + (b₁.length + b₂.length)) ∧ hi₂ = hi := by
  refine ⟨fun h => ?_, fun h hroom => ?_, h₂.2.2.trans h₁.2.2⟩
  · obtain ⟨h1, rfl⟩ := h₂.1 h
    obtain ⟨h0, rfl⟩ := h₁.1 h1
    exact ⟨h0, List.append_assoc _ _ _⟩
  · obtain ⟨h1, hl1⟩ := h₁.2.1 h (by omega)
    obtain ⟨h2, hl2⟩ := h₂.2.1 h1 (by omega)
    exact ⟨h2, by omega⟩

/-- Advance a sticky-writer loop invariant by one step with a bounded total requirement `need`. -/
public theorem sticky_loop_step {α : Type} {ok ok₁ ok₂ : Bool} {out out₁ out₂ : List α}
    {lo lo₁ lo₂ hi hi₁ hi₂ need len₁ : Nat} {b₁ b₂ : List α}
    (hle : len₁ + b₂.length ≤ need)
    (h₁ : (ok₁ = true → ok = true ∧ out₁ = out ++ b₁) ∧
      (ok = true → lo + need ≤ hi → ok₁ = true ∧ lo₁ = lo + len₁) ∧ hi₁ = hi)
    (h₂ : (ok₂ = true → ok₁ = true ∧ out₂ = out₁ ++ b₂) ∧
      (ok₁ = true → lo₁ + b₂.length ≤ hi₁ →
        ok₂ = true ∧ lo₂ = lo₁ + b₂.length) ∧ hi₂ = hi₁) :
    (ok₂ = true → ok = true ∧ out₂ = out ++ (b₁ ++ b₂)) ∧
      (ok = true → lo + need ≤ hi →
        ok₂ = true ∧ lo₂ = lo + (len₁ + b₂.length)) ∧ hi₂ = hi := by
  refine ⟨fun h => ?_, fun h hroom => ?_, h₂.2.2.trans h₁.2.2⟩
  · obtain ⟨h1, rfl⟩ := h₂.1 h
    obtain ⟨h0, rfl⟩ := h₁.1 h1
    exact ⟨h0, List.append_assoc _ _ _⟩
  · obtain ⟨h1, hl1⟩ := h₁.2.1 h hroom
    obtain ⟨h2, hl2⟩ := h₂.2.1 h1 (by omega)
    exact ⟨h2, by omega⟩

/-! ## Byte-order and list helpers -/

/-- Two-byte little-endian formatting expands to low byte then high byte. -/
public theorem fmtLE_two_eq (v : Nat) :
    Lib.Parser.fmtLE 2 v = [(v % 256).toUInt8, (v / 256 % 256).toUInt8] := by
  simp only [Lib.Parser.fmtLE, Lib.encodeLE, Lib.encodeBE, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.cons.injEq, and_true]
  constructor
  · apply UInt8.toNat_inj.mp; simp
  · apply UInt8.toNat_inj.mp; simp

/-- Replicating `min (a + 1) q` elements when `a < q` appends one element to `min a q`. -/
public theorem replicate_min_succ {α : Type} {a q : Nat} {x : α} (h : a < q) :
    List.replicate (min (a + 1) q) x = List.replicate (min a q) x ++ [x] := by
  rw [show min (a + 1) q = min a q + 1 by omega, List.replicate_succ']

/-- Writing one element to a `Vector` at `pos < n` appends that element to `toList.take pos`. -/
public theorem take_set_succ {α : Type} {n pos : Nat} (v : Vector α n) (x : α) (h : pos < n) :
    (v.set pos x h).toList.take (pos + 1) = v.toList.take pos ++ [x] := by
  simp only [Vector.toList_set]
  rw [List.take_add_one, List.getElem?_set_self (by simpa using h), List.take_set,
    List.set_eq_of_length_le (by simp; omega)]
  rfl

/-- Simplify the conditional slice equality produced by `&l[a...<a + b]` calls. -/
public theorem ite_slice_eq {α : Type} (x l : List α) (a b : Nat) :
    (if a = 0 ∧ b = l.length then x = l else x = (l.drop a).take b) =
      (x = (l.drop a).take b) := by
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp
  · rfl

end Millipede.Lib.Proof
