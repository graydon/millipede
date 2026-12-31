module

public import Millipede.Lib.Codec
public import Millipede.Lib.Parser

/-!
# Composable Wire-Codec Combinators and Window/Slice Transport Helpers

This module extends `Millipede.Lib.Codec.WireCodec` with composable wire-format combinators and
provides `Parser`, `Window`, `Slice`, and `Reader` transport lemmas for verified protocol codecs.

The combinators construct `WireCodec` instances from fixed byte tags, length-prefixed byte strings,
sequential pairs, and bijective representation isomorphisms. The parser and window lemmas simplify
combinator reduction, inversion, sub-window bounds transfer, `takeReader` splitting, and slice
transport across equal backing buffers.

## Main definitions and theorems

- Combinators: `wireTag`, `wireLengthPrefixed`, `wireSeq`, `CodecIso`, `wireMapIso`
- `Parser` reduction and inversion: `bindP_some`, `bindP_guard_true`, `within_tag_eq`,
  `bindP_eq_some`, `seqRightP_eq_some`, `mapP_eq_some`, `guardP_eq_some`, `pureP_eq_some`
- `Window` and `Slice` transport bundles: `WindowBounds`, `WindowSpanEq`, `SliceWindowEq`,
  `TakeReaderOffsets`, `Be4TransportEq`, `ReaderEqWitness`
- `Window` and `Slice` transport lemmas: `slice_len_eq`, `window_bounds_eq`,
  `window_sub_bounds_eq`, `window_sub_bounds_via`, `window_sub_bounds_chain`, `window_vec_bounds`,
  `window_sub_vec_bounds`, `take_len_eq`, `take_reader_rest_raw`, `lp_err_none`,
  `lp_err_transport`, `parser_rest_transport`, `be4_rest_transport`, `readerEq_rest_eq`,
  `readerEq_rest_ne`
-/

namespace Millipede.Lib.WireCodec

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Lib.Codec

/-! ## Composable `WireCodec` combinators -/

/-- Fixed byte-literal `WireCodec`. -/
@[expose]
public def wireTag (lit : List UInt8) : WireCodec Unit where
  WellFormed _ := True
  encode := fmtTag lit
  parse := Parser.tag lit
  canonical := canonical_tag lit
  roundTrip _ tail _ := tag_append lit tail

/-- Length-prefixed byte-string `WireCodec` bounded by `maxLen < 2 ^ 32`. -/
@[expose]
public def wireLengthPrefixed (maxLen : Nat) (hmax : maxLen < 2 ^ 32) : WireCodec (List UInt8) where
  WellFormed bs := bs.length ≤ maxLen
  encode := fmtLengthPrefixed
  parse := Parser.lengthPrefixed maxLen
  canonical := canonical_lengthPrefixed maxLen
  roundTrip bs tail h := lengthPrefixed_fmt maxLen bs tail h (Nat.lt_of_le_of_lt h hmax)

/-- Sequential pair composition of two `WireCodec`s. -/
@[expose]
public def wireSeq {α β : Type} (c1 : WireCodec α) (c2 : WireCodec β) : WireCodec (α × β) where
  WellFormed p := c1.WellFormed p.1 ∧ c2.WellFormed p.2
  encode p := c1.encode p.1 ++ c2.encode p.2
  parse := bindP c1.parse fun a => mapP (a, ·) c2.parse
  canonical := canonical_pair c1.canonical (fun _ => c2.canonical)
  roundTrip p tail h := by
    simp only [bindP, mapP, List.append_assoc]
    rw [c1.roundTrip p.1 (c2.encode p.2 ++ tail) h.1]
    dsimp only
    rw [c2.roundTrip p.2 tail h.2]

/-- Bijective transport witness between two wire-coded representations. This is a mix of data and
proof-only evidence. -/
public structure CodecIso (α β : Type) (wfα : α → Prop) (wfβ : β → Prop) where
  /-- Forward map from decoded representation `α` to target type `β`. -/
  toVal : α → β
  /-- Inverse map from target type `β` to wire representation `α`. -/
  fromVal : β → α
  /-- Left inverse on all `α` values. -/
  leftInv : ∀ a, fromVal (toVal a) = a
  /-- Right inverse on well-formed `β` values. -/
  rightInv : ∀ b, wfβ b → toVal (fromVal b) = b
  /-- Inverse well-formedness preservation. -/
  wfFrom : ∀ b, wfβ b → wfα (fromVal b)

/-- Transport a `WireCodec α` to `WireCodec β` along a `CodecIso`. -/
@[expose]
public def wireMapIso {α β : Type} {wfβ : β → Prop} (c : WireCodec α)
    (iso : CodecIso α β c.WellFormed wfβ) : WireCodec β
    where
  WellFormed := wfβ
  encode b := c.encode (iso.fromVal b)
  parse := mapP iso.toVal c.parse
  canonical := by
    intro bs b tail h
    simp only [mapP] at h
    cases hc : c.parse bs with
    | none => simp [hc] at h
    | some r =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      dsimp only
      rw [iso.leftInv r.1]
      exact c.canonical bs r.1 r.2 hc
  roundTrip b tail hb := by
    simp only [mapP]
    rw [c.roundTrip (iso.fromVal b) tail (iso.wfFrom b hb)]
    simp [iso.rightInv b hb]

/-! ## `Parser` combinator reduction and inversion lemmas -/

/-- Step reduction for `bindP` when the first parser succeeds. -/
public theorem bindP_some {α β : Type} {p : Parser α} {f : α → Parser β} {bs tail : List UInt8}
    {a : α} (h : p bs = some (a, tail)) : bindP p f bs = f a tail := by simp [bindP, h]

/-- Step reduction for `bindP (guardP c)` when `c = true`. -/
public theorem bindP_guard_true {β : Type} {c : Bool} {f : Unit → Parser β} {bs : List UInt8}
    (hc : c = true) : bindP (guardP c) f bs = f () bs := by simp [bindP, guardP, hc]

/-- Derive `pfx ++ rest = expected` from `within rest p = some v` and step canonicity. -/
public theorem within_tag_eq {α : Type} {p : Parser α} {v : α} {pfx rest expected : List UInt8}
    (hwin : within rest p = some v)
    (hcan : ∀ bs t, p bs = some (v, t) → pfx ++ bs = expected ++ t) : pfx ++ rest = expected := by
  rw [within_some] at hwin
  have hres := hcan rest [] hwin
  rw [hres, List.append_nil]

/-- Inversion of `bindP p f bs = some (v, r)`. -/
public theorem bindP_eq_some {α β : Type} {p : Parser α} {f : α → Parser β} {bs r : List UInt8}
    {v : β} : bindP p f bs = some (v, r) ↔ ∃ a t, p bs = some (a, t) ∧ f a t = some (v, r) := by
  unfold bindP
  cases hp : p bs with
  | none => simp
  | some q =>
    rcases q with ⟨a, t⟩
    constructor
    · intro h
      exact ⟨a, t, rfl, h⟩
    · rintro ⟨a', t', hpair⟩
      obtain ⟨h1, h2⟩ := hpair
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact h2

/-- Inversion of `seqRightP p q bs = some (v, r)`. -/
public theorem seqRightP_eq_some {α β : Type} {p : Parser α} {q : Parser β} {bs r : List UInt8}
    {v : β} : seqRightP p q bs = some (v, r) ↔ ∃ a t, p bs = some (a, t) ∧ q t = some (v, r) := by
  unfold seqRightP
  cases hp : p bs with
  | none => simp
  | some q' =>
    rcases q' with ⟨a, t⟩
    constructor
    · intro h
      exact ⟨a, t, rfl, h⟩
    · rintro ⟨a', t', hpair⟩
      obtain ⟨h1, h2⟩ := hpair
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact h2

/-- Inversion of `mapP f p bs = some (v, r)`. -/
public theorem mapP_eq_some {α β : Type} {f : α → β} {p : Parser α} {bs r : List UInt8} {v : β} :
    mapP f p bs = some (v, r) ↔ ∃ a, p bs = some (a, r) ∧ f a = v := by
  unfold mapP
  cases hp : p bs with
  | none => simp
  | some q =>
    rcases q with ⟨a, t⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hf, rfl⟩
      exact ⟨a, ⟨rfl, rfl⟩, hf⟩
    · rintro ⟨a', hpair, hf⟩
      rcases hpair with ⟨rfl, rfl⟩
      exact ⟨hf, rfl⟩

/-- Inversion of `guardP c bs = some (u, r)`. -/
public theorem guardP_eq_some {c : Bool} {bs r : List UInt8} {u : Unit} :
    guardP c bs = some (u, r) ↔ c = true ∧ r = bs := by
  unfold guardP
  cases c <;> simp [eq_comm]

/-- Inversion of `pureP a bs = some (v, r)`. -/
public theorem pureP_eq_some {α : Type} {a v : α} {bs r : List UInt8} :
    pureP a bs = some (v, r) ↔ a = v ∧ bs = r := by simp [pureP]

/-! ## `Window`, `Slice`, and `Parser` transport lemmas -/

/-- Ordered sub-window bounds `lo ≤ uLo ≤ uHi ≤ hi ≤ 2^32 - 1`. This is proof-only evidence. -/
public structure WindowBounds (lo uLo uHi hi : Nat) : Prop where
  /-- Lower bound `lo ≤ uLo`. -/
  loLe : lo ≤ uLo
  /-- Interval ordering `uLo ≤ uHi`. -/
  leHi : uLo ≤ uHi
  /-- Upper bound `uHi ≤ hi`. -/
  hiLe : uHi ≤ hi
  /-- 32-bit `usize` ceiling `hi ≤ 2^32 - 1`. -/
  hiMax : hi ≤ 4294967295

/-- Equality of two window endpoint pairs `(wlo, whi) = (rlo, rhi)`. This is proof-only evidence. -/
public structure WindowSpanEq (wlo whi rlo rhi : Nat) : Prop where
  /-- Lower endpoints agree. -/
  loEq : wlo = rlo
  /-- Upper endpoints agree. -/
  hiEq : whi = rhi

/-- Equality of backing slices and window endpoints for parser transport. This is proof-only
evidence. -/
public structure SliceWindowEq (x rData : Slice UInt8) (wlo whi rlo rhi : Nat) : Prop where
  /-- Backing byte lists agree. -/
  listEq : x.toList = rData.toList
  /-- Lower window offsets agree. -/
  loEq : wlo = rlo
  /-- Upper window offsets agree. -/
  hiEq : whi = rhi

/-- Offset equations connecting `Reader.takeReader` sub-window and remainder offsets. This is
proof-only evidence. -/
public structure TakeReaderOffsets (n wlo whi slo shi rlo rhi : Nat) : Prop where
  /-- Sub-reader starts at offset `0`. -/
  sloEq : slo = 0
  /-- Sub-reader ends at `wlo + n - wlo`. -/
  shiEq : shi = wlo + n - wlo
  /-- Remainder starts at `wlo + n`. -/
  rloEq : rlo = wlo + n
  /-- Remainder preserves the original upper bound `whi`. -/
  rhiEq : rhi = whi
  /-- Requested prefix length fits within the window. -/
  nLe : n ≤ whi - wlo

/-- Equality bundle transporting a `be4` parse across equal slices, source offsets, remainder
offsets, and decoded scalar value. This is proof-only evidence. -/
public structure Be4TransportEq (s rData : Slice UInt8)
    (ulo uhi vlo vhi rlo rhi wlo whi k n : Nat) : Prop where
  /-- Decoded scalar values agree. -/
  valEq : k = n
  /-- Backing byte lists agree. -/
  listEq : s.toList = rData.toList
  /-- Source window lower offsets agree. -/
  srcLoEq : ulo = rlo
  /-- Source window upper offsets agree. -/
  srcHiEq : uhi = rhi
  /-- Remainder window lower offsets agree. -/
  remLoEq : wlo = vlo
  /-- Remainder window upper offsets agree. -/
  remHiEq : whi = vhi

/-- Witness bundle for `readerEq` comparison over equal window endpoints and literal bytes. This is
proof-only evidence. -/
public structure ReaderEqWitness (s lit : Slice UInt8) (ulo uhi vlo vhi : Nat) (target : List UInt8)
    (b : Bool) : Prop where
  /-- `readerEq` result matches `decide` on the window slice against `lit`. -/
  decideEq : b = decide ((s.toList.drop ulo).take (uhi - ulo) = lit.toList)
  /-- Lower window offsets agree. -/
  loEq : ulo = vlo
  /-- Upper window offsets agree. -/
  hiEq : uhi = vhi
  /-- Literal slice equals `target`. -/
  litEq : lit.toList = target

/-- Equal slice lists have equal lengths paired with `Nat.le_refl`. Delegates to
`Codec.slice_len_eq_pair`. -/
public theorem slice_len_eq {α : Type} {a b : Slice α} (h : a.toList = b.toList) :
    b.toList.length ≤ b.toList.length ∧ a.toList.length = b.toList.length :=
  slice_len_eq_pair h

/-- Transfer `Window 0 a.length` bounds to a slice `b` with `b.toList = a.toList`. -/
public theorem window_bounds_eq {α : Type} {a b : Slice α} (w : Window 0 a.toList.length)
    (h : b.toList = a.toList) : WindowBounds 0 w.lo w.hi b.toList.length := by
  have hw := w.inside
  have hlen : b.toList.length = a.toList.length := congrArg List.length h
  have hb := b.bounded
  simp only [sizeMax_eq] at hw hb
  exact ⟨Nat.zero_le _, hw.2.1, by omega, by omega⟩

/-- Transfer nested `Window r.lo r.hi` bounds to an equal slice `b`. -/
public theorem window_sub_bounds_eq {α : Type} {a b : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    WindowBounds 0 w.lo w.hi b.toList.length := by
  have hr := r.inside
  have hw := w.inside
  have hlen : b.toList.length = a.toList.length := congrArg List.length h
  have hb := b.bounded
  simp only [sizeMax_eq] at hr hw hb
  exact ⟨Nat.zero_le _, hw.2.1, by omega, by omega⟩

/-- Transfer sub-window `u : Window w.lo w.hi` bounds across equal endpoints `w = r`. -/
public theorem window_sub_bounds_via {α : Type} {a b : Slice α} (r : Window 0 a.toList.length)
    (w : Window 0 b.toList.length) (u : Window w.lo w.hi) (heq : WindowSpanEq w.lo w.hi r.lo r.hi) :
    WindowBounds r.lo u.lo u.hi r.hi := by
  have hr := r.inside
  have hu := u.inside
  have hlo := heq.loEq
  have hhi := heq.hiEq
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hu.2.1, by omega, by omega⟩

/-- Transfer sub-window `u : Window lo hi` bounds across a two-step chain `r → w' → [lo, hi]`. -/
public theorem window_sub_bounds_chain {a : Slice UInt8} {lo hi : Nat}
    (r : Window 0 a.toList.length) (u : Window lo hi) (w' : Window r.lo r.hi)
    (heq : WindowSpanEq lo hi w'.lo w'.hi) : WindowBounds r.lo u.lo u.hi r.hi := by
  have hr := r.inside
  have hw' := w'.inside
  have hu := u.inside
  have hlo := heq.loEq
  have hhi := heq.hiEq
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hu.2.1, by omega, by omega⟩

/-- Transfer `Window 0 s.length` bounds to a slice `x` backed by `Vector α s.length`. -/
public theorem window_vec_bounds {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    WindowBounds 0 w.lo w.hi x.toList.length := by
  have hw := w.inside
  have hlen : x.toList.length = s.toList.length := (congrArg List.length h).trans v.length_toList
  have hx := x.bounded
  simp only [sizeMax_eq] at hw hx
  exact ⟨Nat.zero_le _, hw.2.1, by omega, by omega⟩

/-- Transfer nested `Window r.lo r.hi` bounds to a slice `x` backed by `Vector α s.length`. -/
public theorem window_sub_vec_bounds {α : Type} {s x : Slice α} (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    WindowBounds 0 w.lo w.hi x.toList.length := by
  have hr := r.inside
  have hw := w.inside
  have hlen : x.toList.length = s.toList.length := (congrArg List.length h).trans v.length_toList
  have hx := x.bounded
  simp only [sizeMax_eq] at hr hw hx
  exact ⟨Nat.zero_le _, hw.2.1, by omega, by omega⟩

/-- Length of a sub-slice produced by `takeReader`. -/
public theorem take_len_eq {α : Type} {xs ys : List α} {lo n : Nat}
    (h : if lo = 0 ∧ lo + n - lo = ys.length then xs = ys else xs = (ys.drop lo).take (lo + n - lo))
    (hle : lo + n ≤ ys.length) : xs.length = n := by
  by_cases hc : lo = 0 ∧ lo + n - lo = ys.length
  · rw [ite_eq_left hc] at h
    rw [h]
    omega
  · rw [ite_eq_right hc] at h
    rw [h, List.length_take, List.length_drop]
    omega

/-- Split `Window.rest` across `Reader.takeReader` into `take n` and `drop n` on raw offsets. -/
public theorem take_reader_rest_raw {α : Type} {s x : Slice α} {n wlo whi slo shi rlo rhi : Nat}
    (ht :
      if wlo = 0 ∧ wlo + n - wlo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop wlo).take (wlo + n - wlo))
    (hoff : TakeReaderOffsets n wlo whi slo shi rlo rhi) :
    (x.toList.drop slo).take (shi - slo) = ((s.toList.drop wlo).take (whi - wlo)).take n ∧
      (s.toList.drop rlo).take (rhi - rlo) = ((s.toList.drop wlo).take (whi - wlo)).drop n := by
  have htake : x.toList = (s.toList.drop wlo).take n := by
    by_cases hc : wlo = 0 ∧ wlo + n - wlo = s.toList.length
    · rw [ite_eq_left hc] at ht
      simp [ht, hc.1, show n = s.toList.length by omega]
    · rw [ite_eq_right hc] at ht
      simpa using ht
  constructor
  · rw [htake, hoff.sloEq, hoff.shiEq, List.drop_zero, List.take_take, List.take_take]
    simp [Nat.min_eq_left hoff.nLe]
  · rw [hoff.rloEq, hoff.rhiEq, List.drop_take, List.drop_drop]
    simp [Nat.sub_sub]

/-- Any payload accepted by `lengthPrefixed maxLen` has length at most `maxLen`. -/
private theorem lp_len_le {maxLen : Nat} {bs payload tail : List UInt8}
    (h : lengthPrefixed maxLen bs = some (payload, tail)) : payload.length ≤ maxLen := by
  rcases (lengthPrefixed_eq_some maxLen bs payload tail).mp h with ⟨n, afterLen, hrest⟩
  rcases hrest with ⟨_, hm, hrest'⟩
  rcases hrest' with ⟨_, rfl, _⟩
  rw [List.length_take]
  omega

/-- Collapse a `readLengthPrefixed` error postcondition to `lengthPrefixed maxLen bs = none`
whenever `maxLen ≤ outLen`. -/
public theorem lp_err_none {maxLen outLen : Nat} {bs : List UInt8} (hle : maxLen ≤ outLen)
    (h :
      lengthPrefixed maxLen bs = none ∨
        ∃ payload tail, lengthPrefixed maxLen bs = some (payload, tail) ∧ outLen < payload.length) :
    lengthPrefixed maxLen bs = none := by
  rcases h with hnone | ⟨payload, tail, hsome, hgt⟩
  · exact hnone
  · have hm := lp_len_le hsome
    omega

/-- Transport a `readLengthPrefixed` error across an equal slice and window endpoint pair. -/
public theorem lp_err_transport {maxLen outLen wlo whi rlo rhi : Nat} {x rData : Slice UInt8}
    (hle : maxLen ≤ outLen)
    (h :
      lengthPrefixed maxLen ((x.toList.drop wlo).take (whi - wlo)) = none ∨
        ∃ payload tail,
          lengthPrefixed maxLen ((x.toList.drop wlo).take (whi - wlo)) = some (payload, tail) ∧
            outLen < payload.length)
    (heq : SliceWindowEq x rData wlo whi rlo rhi) :
    lengthPrefixed maxLen ((rData.toList.drop rlo).take (rhi - rlo)) = none := by
  have hn := lp_err_none hle h
  rw [heq.listEq, heq.loEq, heq.hiEq] at hn
  exact hn

/-- Transport any `Parser` evaluation across equal slice lists and window endpoints. -/
public theorem parser_rest_transport {α : Type} {p : Parser α} {x rData : Slice UInt8}
    {wlo whi rlo rhi : Nat} (heq : SliceWindowEq x rData wlo whi rlo rhi) :
    p ((x.toList.drop wlo).take (whi - wlo)) = p ((rData.toList.drop rlo).take (rhi - rlo)) := by
  rw [heq.listEq, heq.loEq, heq.hiEq]

/-- Transport a `be4` parse result across equal slices and both source and remainder offsets. -/
public theorem be4_rest_transport {s rData : Slice UInt8}
    {ulo uhi vlo vhi rlo rhi wlo whi k n : Nat}
    (h :
      be4 ((s.toList.drop ulo).take (uhi - ulo)) = some (k, (s.toList.drop vlo).take (vhi - vlo)))
    (heq : Be4TransportEq s rData ulo uhi vlo vhi rlo rhi wlo whi k n) :
    be4 ((rData.toList.drop rlo).take (rhi - rlo)) =
      some (n, (rData.toList.drop wlo).take (whi - wlo)) := by
  rw [heq.listEq, heq.srcLoEq, heq.srcHiEq, ← heq.remLoEq, ← heq.remHiEq, heq.valEq] at h
  exact h

/-- Extract byte equality from a passing `readerEq` postcondition over equal window bounds. -/
public theorem readerEq_rest_eq {s lit : Slice UInt8} {ulo uhi vlo vhi : Nat} {target : List UInt8}
    {b : Bool} (hw : ReaderEqWitness s lit ulo uhi vlo vhi target b) (hnt : ¬(!b) = true) :
    (s.toList.drop vlo).take (vhi - vlo) = target := by
  have hb := hw.decideEq
  rw [hw.loEq, hw.hiEq, hw.litEq] at hb
  cases b with
  | false => exact absurd rfl hnt
  | true => exact of_decide_eq_true hb.symm

/-- Extract byte inequality from a failing `readerEq` postcondition over equal window bounds. -/
public theorem readerEq_rest_ne {s lit : Slice UInt8} {ulo uhi vlo vhi : Nat} {target : List UInt8}
    {b : Bool} (hw : ReaderEqWitness s lit ulo uhi vlo vhi target b) (hnt : (!b) = true) :
    (s.toList.drop vlo).take (vhi - vlo) ≠ target := by
  have hb := hw.decideEq
  rw [hw.loEq, hw.hiEq, hw.litEq] at hb
  rw [Bool.not_eq_true', hb] at hnt
  exact of_decide_eq_false hnt

end Millipede.Lib.WireCodec
