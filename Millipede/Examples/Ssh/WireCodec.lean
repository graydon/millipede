module

public import Millipede.Lib.Codec
public import Millipede.Lib.Parser

/-!
# Shared SSH Wire-Codec Combinators and Window/Slice Proof Helpers

Extends `Millipede.Lib.Codec.WireCodec` with composable wire-format combinators (`wireTag`,
`wireLengthPrefixed`, `wireSeq`, `CodecIso`, `wireMapIso`) and provides shared `Window`, `Slice`,
`Reader`, `Writer`, and `Parser` transport lemmas eliminating duplicated proof boilerplate across
`Keys`, `Channel`, `Sftp`, `Transport`, and `KexAuth`.
-/

namespace Millipede.Examples.Ssh.WireCodec

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Lib.Codec

/-! ## Composable `WireCodec` Combinators (Extending `Millipede.Lib.Codec.WireCodec`) -/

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
public def wireLengthPrefixed (maxLen : Nat) (hmax : maxLen < 2 ^ 32) :
    WireCodec (List UInt8) where
  WellFormed bs := bs.length ≤ maxLen
  encode := fmtLengthPrefixed
  parse := Parser.lengthPrefixed maxLen
  canonical := canonical_lengthPrefixed maxLen
  roundTrip bs tail h := lengthPrefixed_fmt maxLen bs tail h (Nat.lt_of_le_of_lt h hmax)

/-- Sequential pair composition of two `WireCodec`s. -/
@[expose]
public def wireSeq {α β : Type} (c1 : WireCodec α) (c2 : WireCodec β) :
    WireCodec (α × β) where
  WellFormed p := c1.WellFormed p.1 ∧ c2.WellFormed p.2
  encode p := c1.encode p.1 ++ c2.encode p.2
  parse := bindP c1.parse fun a => mapP (a, ·) c2.parse
  canonical := canonical_pair c1.canonical (fun _ => c2.canonical)
  roundTrip p tail h := by
    simp only [bindP, mapP, List.append_assoc]
    rw [c1.roundTrip p.1 (c2.encode p.2 ++ tail) h.1]
    dsimp only
    rw [c2.roundTrip p.2 tail h.2]

/-- Bijective transport witness between two wire-coded representations. -/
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
    (iso : CodecIso α β c.WellFormed wfβ) : WireCodec β where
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

/-! ## Shared `Parser` Combinator Reduction Lemmas -/

/-- Step reduction for `bindP` when the first parser succeeds. -/
public theorem bindP_some {α β : Type} {p : Parser α} {f : α → Parser β}
    {bs tail : List UInt8} {a : α} (h : p bs = some (a, tail)) :
    bindP p f bs = f a tail := by
  simp [bindP, h]

/-- Step reduction for `bindP (guardP c)` when `c = true`. -/
public theorem bindP_guard_true {β : Type} {c : Bool} {f : Unit → Parser β}
    {bs : List UInt8} (hc : c = true) :
    bindP (guardP c) f bs = f () bs := by
  simp [bindP, guardP, hc]

/-- Derive `pktType :: rest = enc v` from `within rest p = some v` and step canonicity. -/
public theorem within_tag_eq {α : Type} {p : Parser α} {enc : Format α}
    {pktType tag : UInt8} {rest : List UInt8} :
    ∀ {v : α},
      (pktType.toNat = tag.toNat ∧ within rest p = some v ∧
        ∀ bs t, p bs = some (v, t) → tag :: bs = enc v ++ t) →
      pktType :: rest = enc v := by
  intro v ⟨htag, hwin, hcan⟩
  have htp : pktType = tag := UInt8.toNat_inj.mp htag
  rw [within_some] at hwin
  have hres := hcan rest [] hwin
  rw [htp, hres, List.append_nil]

/-- Inversion of `bindP p f bs = some (v, r)`. -/
public theorem bindP_eq_some {α β : Type} {p : Parser α} {f : α → Parser β}
    {bs r : List UInt8} {v : β} :
    bindP p f bs = some (v, r) ↔ ∃ a t, p bs = some (a, t) ∧ f a t = some (v, r) := by
  unfold bindP
  cases hp : p bs with
  | none => simp
  | some q =>
    rcases q with ⟨a, t⟩
    constructor
    · intro h
      exact ⟨a, t, rfl, h⟩
    · rintro ⟨a', t', h1, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact h2

/-- Inversion of `seqRightP p q bs = some (v, r)`. -/
public theorem seqRightP_eq_some {α β : Type} {p : Parser α} {q : Parser β}
    {bs r : List UInt8} {v : β} :
    seqRightP p q bs = some (v, r) ↔ ∃ a t, p bs = some (a, t) ∧ q t = some (v, r) := by
  unfold seqRightP
  cases hp : p bs with
  | none => simp
  | some q' =>
    rcases q' with ⟨a, t⟩
    constructor
    · intro h
      exact ⟨a, t, rfl, h⟩
    · rintro ⟨a', t', h1, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact h2

/-- Inversion of `mapP f p bs = some (v, r)`. -/
public theorem mapP_eq_some {α β : Type} {f : α → β} {p : Parser α}
    {bs r : List UInt8} {v : β} :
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
    · rintro ⟨a', ⟨rfl, rfl⟩, hf⟩
      exact ⟨hf, rfl⟩

/-- Inversion of `guardP c bs = some (u, r)`. -/
public theorem guardP_eq_some {c : Bool} {bs r : List UInt8} {u : Unit} :
    guardP c bs = some (u, r) ↔ c = true ∧ r = bs := by
  unfold guardP
  cases c <;> simp [eq_comm]

/-- Inversion of `pureP a bs = some (v, r)`. -/
public theorem pureP_eq_some {α : Type} {a v : α} {bs r : List UInt8} :
    pureP a bs = some (v, r) ↔ a = v ∧ bs = r := by
  simp [pureP]

/-! ## Additional `Window`, `Slice`, and `Parser` Transport Lemmas -/

/-- Equal slice lists have equal lengths (paired with `Nat.le_refl`). -/
public theorem slice_len_eq {α : Type} {a b : Slice α} (h : a.toList = b.toList) :
    b.toList.length ≤ b.toList.length ∧ a.toList.length = b.toList.length :=
  ⟨Nat.le_refl _, congrArg List.length h⟩

/-- Transfer `Window 0 a.length` bounds to a slice `b` with `b.toList = a.toList`. -/
public theorem window_bounds_eq {α : Type} {a b : Slice α} (w : Window 0 a.toList.length)
    (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 :=
  window_bounds_of_slice_eq w h

/-- Transfer nested `Window r.lo r.hi` bounds to an equal slice `b`. -/
public theorem window_sub_bounds_eq {α : Type} {a b : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 :=
  window_sub_bounds_of_slice_eq r w h

/-- Transfer sub-window `u : Window w.lo w.hi` bounds across equal endpoints `w = r`. -/
public theorem window_sub_bounds_via {α : Type} {a b : Slice α} (r : Window 0 a.toList.length)
    (w : Window 0 b.toList.length) (u : Window w.lo w.hi) (heq : w.lo = r.lo ∧ w.hi = r.hi) :
    r.lo ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hu := u.inside
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hu.2.1, by omega, by omega⟩

/-- Transfer sub-window `u : Window lo hi` bounds across a two-step chain `r → w' → [lo, hi]`. -/
public theorem window_sub_bounds_chain {α : Type} {a : Slice α} {lo hi : Nat}
    (r : Window 0 a.toList.length) (u : Window lo hi)
    (heq : ∃ w' : Window r.lo r.hi, lo = w'.lo ∧ hi = w'.hi) :
    r.lo ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  rcases heq with ⟨w', hlo, hhi⟩
  have hr := r.inside
  have hw' := w'.inside
  have hu := u.inside
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hu.2.1, by omega, by omega⟩

/-- Transfer `Window 0 s.length` bounds to a slice `x` backed by `Vector α s.length`. -/
public theorem window_vec_bounds {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 :=
  window_bounds_of_vec_eq w v h

/-- Transfer nested `Window r.lo r.hi` bounds to a slice `x` backed by `Vector α s.length`. -/
public theorem window_sub_vec_bounds {α : Type} {s x : Slice α} (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 :=
  window_sub_bounds_of_vec_eq r w v h

/-- Length of a sub-slice produced by `takeReader`. -/
public theorem take_len_eq {α : Type} {xs ys : List α} {lo n : Nat}
    (h : if lo = 0 ∧ lo + n - lo = ys.length then xs = ys
      else xs = (ys.drop lo).take (lo + n - lo))
    (hle : lo + n ≤ ys.length) : xs.length = n := by
  by_cases hc : lo = 0 ∧ lo + n - lo = ys.length
  · rw [ite_eq_left hc] at h
    rw [h]
    omega
  · rw [ite_eq_right hc] at h
    rw [h, List.length_take, List.length_drop]
    omega

/-- Split `Window.rest` across `Reader.takeReader` into `take n` and `drop n` (raw offsets). -/
public theorem take_reader_rest_raw {α : Type} {s x : Slice α} {n wlo whi slo shi rlo rhi : Nat}
    (ht : if wlo = 0 ∧ wlo + n - wlo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop wlo).take (wlo + n - wlo))
    (h : (slo = 0 ∧ shi = wlo + n - wlo) ∧ (rlo = wlo + n ∧ rhi = whi) ∧ n ≤ whi - wlo) :
    (x.toList.drop slo).take (shi - slo) = ((s.toList.drop wlo).take (whi - wlo)).take n ∧
      (s.toList.drop rlo).take (rhi - rlo) = ((s.toList.drop wlo).take (whi - wlo)).drop n := by
  rcases h with ⟨hsub, hrem, hn⟩
  have htake : x.toList = (s.toList.drop wlo).take n := by
    by_cases hc : wlo = 0 ∧ wlo + n - wlo = s.toList.length
    · rw [ite_eq_left hc] at ht
      simp [ht, hc.1, show n = s.toList.length by omega]
    · rw [ite_eq_right hc] at ht
      simpa using ht
  constructor
  · rw [htake, hsub.1, hsub.2, List.drop_zero, List.take_take, List.take_take]
    simp [Nat.min_eq_left hn]
  · rw [hrem.1, hrem.2, List.drop_take, List.drop_drop]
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
    (h : lengthPrefixed maxLen bs = none ∨
      ∃ payload tail, lengthPrefixed maxLen bs = some (payload, tail) ∧ outLen < payload.length) :
    lengthPrefixed maxLen bs = none := by
  rcases h with hnone | ⟨payload, tail, hsome, hgt⟩
  · exact hnone
  · have hm := lp_len_le hsome
    omega

/-- Transport a `readLengthPrefixed` error across an equal slice and window endpoint pair. -/
public theorem lp_err_transport {maxLen outLen wlo whi rlo rhi : Nat} {x rData : Slice UInt8}
    (hle : maxLen ≤ outLen)
    (h : lengthPrefixed maxLen ((x.toList.drop wlo).take (whi - wlo)) = none ∨
      ∃ payload tail,
        lengthPrefixed maxLen ((x.toList.drop wlo).take (whi - wlo)) = some (payload, tail) ∧
          outLen < payload.length)
    (heq : x.toList = rData.toList ∧ wlo = rlo ∧ whi = rhi) :
    lengthPrefixed maxLen ((rData.toList.drop rlo).take (rhi - rlo)) = none := by
  have hn := lp_err_none hle h
  rw [heq.1, heq.2.1, heq.2.2] at hn
  exact hn

/-- Transport any `Parser` evaluation result across equal slice lists and window endpoints. -/
public theorem parser_rest_transport {α : Type} {p : Parser α} {x rData : Slice UInt8}
    {wlo whi rlo rhi : Nat} {res : Option (α × List UInt8)}
    (h : p ((x.toList.drop wlo).take (whi - wlo)) = res ∧
      x.toList = rData.toList ∧ wlo = rlo ∧ whi = rhi) :
    p ((rData.toList.drop rlo).take (rhi - rlo)) = res := by
  rcases h with ⟨hp, heq⟩
  rw [heq.1, heq.2.1, heq.2.2] at hp
  exact hp

/-- Transport a `be4` parse result across equal slices and both source and remainder offsets. -/
public theorem be4_rest_transport {s rData : Slice UInt8} {ulo uhi vlo vhi rlo rhi wlo whi k n : Nat}
    (h : be4 ((s.toList.drop ulo).take (uhi - ulo)) =
      some (k, (s.toList.drop vlo).take (vhi - vlo)))
    (heq : (k = n ∧ s.toList = rData.toList) ∧
      (ulo = rlo ∧ uhi = rhi) ∧ (wlo = vlo ∧ whi = vhi)) :
    be4 ((rData.toList.drop rlo).take (rhi - rlo)) =
      some (n, (rData.toList.drop wlo).take (whi - wlo)) := by
  rcases heq with ⟨⟨hk, hs⟩, ⟨hlu, hhu⟩, ⟨hl, hh⟩⟩
  rw [hs, hlu, hhu, ← hl, ← hh, hk] at h
  exact h

/-- Extract byte equality from a passing `readerEq` postcondition over equal window bounds. -/
public theorem readerEq_rest_eq {s lit : Slice UInt8} {ulo uhi vlo vhi : Nat}
    {target : List UInt8} {b : Bool}
    (h : b = decide ((s.toList.drop ulo).take (uhi - ulo) = lit.toList) ∧
      ¬(!b) = true ∧ (ulo = vlo ∧ uhi = vhi) ∧ lit.toList = target) :
    (s.toList.drop vlo).take (vhi - vlo) = target := by
  rcases h with ⟨hb, hnt, ⟨hl, hh⟩, hlit⟩
  rw [hl, hh, hlit] at hb
  cases b with
  | false => exact absurd rfl hnt
  | true => exact of_decide_eq_true hb.symm

/-- Extract byte inequality from a failing `readerEq` postcondition over equal window bounds. -/
public theorem readerEq_rest_ne {s lit : Slice UInt8} {ulo uhi vlo vhi : Nat}
    {target : List UInt8} {b : Bool}
    (h : b = decide ((s.toList.drop ulo).take (uhi - ulo) = lit.toList) ∧
      (!b) = true ∧ (ulo = vlo ∧ uhi = vhi) ∧ lit.toList = target) :
    (s.toList.drop vlo).take (vhi - vlo) ≠ target := by
  rcases h with ⟨hb, hnt, ⟨hl, hh⟩, hlit⟩
  rw [hl, hh, hlit] at hb
  rw [Bool.not_eq_true', hb] at hnt
  exact of_decide_eq_false hnt

end Millipede.Examples.Ssh.WireCodec
