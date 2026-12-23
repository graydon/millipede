module

public import Millipede.Examples.Gzip.InflateFacts
public import Millipede.Examples.Gzip.GzipSpec
public import Millipede.Examples.Gzip.GzipEncodeProof
public import Millipede.Link.Traces

/-!
# The facts behind the proof of `gunzip`

This module connects `Gzip.lean` and `Inflate.lean` to the RFC 1952 `Spec.gunzip` specification
of `GzipSpec.lean`:
- bit, byte, window-slice, input-slice, and trailer bridges (`readBits_add_spec`,
  `readBits_32_to_readBytes_4`, `WindowMatches.slice_eq`, `TrailerPost`);
- `Spec.header`, `Spec.inflate`, `Spec.member`, and `Spec.members` append and fuel lemmas for
  buffered streams (`header_append`, `inflate_append`, `member_append`, `members_fuel_eq`);
- a step-by-step model `headerEval` of header states `0..17` matching `Spec.header`;
- `GzSnap`, `evalFromState`, `tailGunzip`, and the `ReadMemberLoopInv` / `ReadMemberPost`
  transition invariant for `Gzip.readMember`;
- `ExitEventsStatus`, `GunzipRunning`, and the prefix-closed trace invariant `GunzipTraceOk`.
-/

@[expose] public section

namespace Millipede.Examples.Deflate

open Millipede Millipede.Examples.Deflate.Spec Millipede.Examples.Udp Millipede.Lib

/-! ## Local phase aliases, snapshot, and slices -/

/-- Phase tag for reading the gzip header (matches `Gzip.phaseHeader`). -/
abbrev gPhaseHeader : UInt64 := 0
/-- Phase tag for decoding DEFLATE blocks (matches `Gzip.phaseData`). -/
abbrev gPhaseData : UInt64 := 1
/-- Phase tag for reading the gzip trailer (matches `Gzip.phaseTrailer`). -/
abbrev gPhaseTrailer : UInt64 := 2
/-- Phase tag for checking the gzip trailer (matches `Gzip.phaseCheck`). -/
abbrev gPhaseCheck : UInt64 := 3
/-- Phase tag for malformed or truncated input (matches `Gzip.phaseError`). -/
abbrev gPhaseError : UInt64 := 4

/-- Snapshot of the gunzip reader state for pure reasoning. -/
structure GzSnap where
  /-- current reader phase (`0..4`) -/
  phase : UInt64
  /-- header parser state (`0..17`) -/
  headState : UInt64
  /-- header flags byte -/
  headFlg : UInt64
  /-- remaining extra-field skip count -/
  headSkip : UInt64
  /-- DEFLATE decoder state -/
  z : Inflate
  /-- next unread byte index in `src` -/
  inPos : UInt64
  /-- number of valid bytes in `src` -/
  inLen : UInt64
  /-- whether standard input has reached EOF -/
  eof : Bool
  /-- next output position in `win` -/
  outPos : UInt64
  /-- window output limit -/
  limit : UInt64
  /-- trailer CRC-32 -/
  wantCrc : UInt64
  /-- trailer ISIZE -/
  wantSize : UInt64

/-- Slice `win[lo ..< hi]` of the 96 KiB output window. -/
def WindowSlice (win : Arr UInt8 98304) (lo hi : Nat) : List UInt8 :=
  (win.toList.drop lo).take (hi - lo)

theorem WindowMatches.slice_eq {cur added : List UInt8} {lo hi : Nat} {win : Arr UInt8 98304}
    (hw : WindowMatches (cur ++ added) hi win) (hle : lo ≤ cur.length)
    (hhi : hi = lo + added.length) :
    WindowSlice win lo hi = added := by
  have hb := hw.bytes
  simp only [List.length_append] at hb
  have hdrop : (cur.length + added.length - hi) + lo = cur.length := by omega
  have htake : lo + (hi - lo) = hi := by omega
  calc
    WindowSlice win lo hi = (win.toList.take hi).drop lo := by
      rw [WindowSlice, List.take_drop, htake]
    _ = ((cur ++ added).drop (cur.length + added.length - hi)).drop lo := by
      rw [hb]
    _ = (cur ++ added).drop cur.length := by
      rw [List.drop_drop, hdrop]
    _ = added := List.drop_left

/-- Unread input bytes currently held in `src[inPos ..< inLen)`. -/
def inBufSlice (src : Arr UInt8 65536) (inPos inLen : Nat) : List UInt8 :=
  (src.toList.drop inPos).take (inLen - inPos)

theorem inBufSlice_eq_of_shift {src0 src1 : Arr UInt8 65536} {base len : Nat}
    (hle : base + len ≤ 65536)
    (heq : ∀ i (hi : i < len), src1[i]'(by omega) = src0[base + i]'(by omega)) :
    inBufSlice src1 0 len = inBufSlice src0 base (base + len) := by
  have hlen1 : src1.toList.length = 65536 := by simp
  have hlen0 : src0.toList.length = 65536 := by simp
  simp only [inBufSlice, List.drop_zero, Nat.add_sub_cancel_left, Nat.sub_zero]
  refine List.ext_getElem ?_ ?_
  · simp [List.length_take, List.length_drop, hlen1, hlen0]
    omega
  · intro i hi1 hi2
    have hil : i < len := by
      simp only [List.length_take, hlen1] at hi1
      omega
    have hget1 : (src1.toList.take len)[i] = src1[i]'(by omega) := by
      rw [List.getElem_take, Vector.getElem_toList]
    have hget0 : ((src0.toList.drop base).take len)[i] = src0[base + i]'(by omega) := by
      rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [hget1, hget0]
    exact heq i hil

theorem inBufSlice_pushByte {src : Arr UInt8 65536} {inPos inLen : Nat}
    (hle : inPos ≤ inLen) (hlt : inLen < 65536) (b : UInt8) :
    inBufSlice (src.set inLen b hlt) inPos (inLen + 1) =
      inBufSlice src inPos inLen ++ [b] := by
  have hlen : src.toList.length = 65536 := by simp
  have hlen' : (src.set inLen b hlt).toList.length = 65536 := by simp
  simp only [inBufSlice]
  refine List.ext_getElem ?_ ?_
  · simp [List.length_take, List.length_drop, hlen, hlen']
    omega
  · intro i hi1 hi2
    have hi_lt : i < inLen - inPos + 1 := by
      simp only [List.length_take, List.length_drop, hlen'] at hi1
      omega
    have hget1 :
        (((src.set inLen b hlt).toList.drop inPos).take (inLen + 1 - inPos))[i] =
          (src.set inLen b hlt)[inPos + i]'(by omega) := by
      rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [hget1]
    have hlen_rhs : ((src.toList.drop inPos).take (inLen - inPos)).length = inLen - inPos := by
      simp [List.length_take, List.length_drop, hlen]
      omega
    by_cases hlast : i = inLen - inPos
    · have hid : inPos + i = inLen := by omega
      have hi_le : ((src.toList.drop inPos).take (inLen - inPos)).length ≤ i := by
        rw [hlen_rhs]
        omega
      simp only [hid, Vector.getElem_set_self]
      rw [List.getElem_append_right hi_le]
      simp [hlen_rhs, hlast]
    · have hi_old : i < inLen - inPos := by omega
      have hne : inLen ≠ inPos + i := by omega
      have hle_lt : i < ((src.toList.drop inPos).take (inLen - inPos)).length := by
        rw [hlen_rhs]
        omega
      rw [Vector.getElem_set_ne hlt (by omega) hne]
      rw [List.getElem_append_left hle_lt]
      rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList]

theorem append_ne_nil_iff {α : Type} {a b : List α} :
    a ++ b ≠ [] ↔ a ≠ [] ∨ b ≠ [] := by
  cases a <;> cases b <;> simp

/-! ## Bit-stream, byte, and trailer lemmas -/

theorem bitsOf_eq_nil_iff {bytes : List UInt8} :
    Spec.bitsOf bytes = [] ↔ bytes = [] := by
  cases bytes <;> simp [Spec.bitsOf, Spec.byteBits]

theorem length_bitsOf (bytes : List UInt8) :
    (Spec.bitsOf bytes).length = 8 * bytes.length := by
  rw [← bytesBits_eq_bitsOf, BitBuf.length_bytesBits]

theorem stream_append_bitsOf (bytes tail : List UInt8) (b : BitBuf) :
    BitBuf.stream (bytes ++ tail) b = BitBuf.stream bytes b ++ Spec.bitsOf tail := by
  rw [BitBuf.stream, BitBuf.stream, bytesBits_append, bytesBits_eq_bitsOf, bytesBits_eq_bitsOf,
    List.append_assoc]

theorem stream_eq_nil_iff {bytes : List UInt8} {b : BitBuf} :
    BitBuf.stream bytes b = [] ↔ bytes = [] ∧ b.count.toNat = 0 := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    rw [BitBuf.length_stream, List.length_nil] at hlen
    have hb : bytes.length = 0 := by omega
    have hc : b.count.toNat = 0 := by omega
    exact ⟨List.eq_nil_of_length_eq_zero hb, hc⟩
  · rintro ⟨rfl, hc⟩
    simp [BitBuf.stream, BitBuf.bytesBits, BitBuf.toBits, hc]

theorem length_stream_pos_of {bytes : List UInt8} {b : BitBuf}
    (h : bytes ≠ [] ∨ 8 ≤ b.count.toNat) : BitBuf.stream bytes b ≠ [] := by
  intro hnil
  rw [stream_eq_nil_iff] at hnil
  rcases h with hne | h8
  · exact hne hnil.1
  · omega

theorem readBits_add_spec : ∀ (m n : Nat) (bits : List Bool),
    Spec.readBits (m + n) bits = do
      let a ← Spec.readBits m bits
      let b ← Spec.readBits n a.rest
      some ⟨a.value + 2 ^ m * b.value, b.rest⟩
  | 0, n, bits => by
    simp only [Nat.zero_add, Spec.readBits, Option.bind_eq_bind, Option.bind_some,
      Nat.pow_zero, Nat.one_mul]
    cases Spec.readBits n bits <;> simp
  | m + 1, n, [] => by
    rw [show (m + 1) + n = (m + n) + 1 by omega]
    simp [Spec.readBits]
  | m + 1, n, b :: bits => by
    rw [show (m + 1) + n = (m + n) + 1 by omega, Spec.readBits, readBits_add_spec m n bits]
    simp only [Spec.readBits, Option.bind_eq_bind]
    cases h1 : Spec.readBits m bits with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.bind_some]
      cases h2 : Spec.readBits n a.rest with
      | none => simp
      | some c =>
        simp only [Option.map_some, Option.bind_some, Option.some.injEq,
          Spec.Taken.mk.injEq, and_true]
        rw [Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]
        omega

private theorem toNat_u8_ofNat_lt {n : Nat} (hn : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8]
  omega

theorem readBits_32_to_readBytes_4 {bits : List Bool} {v : Nat} {rest : List Bool}
    (h : Spec.readBits 32 bits = some ⟨v, rest⟩) :
    ∃ bs : List UInt8, bs.length = 4 ∧ Spec.readBytes 4 bits = some ⟨bs, rest⟩ ∧
      Spec.le32 bs = v := by
  rw [show (32 : Nat) = 8 + 24 from rfl, readBits_add_spec 8 24 bits] at h
  simp only [Option.bind_eq_bind] at h
  cases h0 : Spec.readBits 8 bits with
  | none => simp [h0] at h
  | some b0 =>
    simp only [h0, Option.bind_some] at h
    rw [show (24 : Nat) = 8 + 16 from rfl, readBits_add_spec 8 16 b0.rest] at h
    simp only [Option.bind_eq_bind] at h
    cases h1 : Spec.readBits 8 b0.rest with
    | none => simp [h1] at h
    | some b1 =>
      simp only [h1, Option.bind_some] at h
      rw [show (16 : Nat) = 8 + 8 from rfl, readBits_add_spec 8 8 b1.rest] at h
      simp only [Option.bind_eq_bind] at h
      cases h2 : Spec.readBits 8 b1.rest with
      | none => simp [h2] at h
      | some b2 =>
        simp only [h2, Option.bind_some] at h
        cases h3 : Spec.readBits 8 b2.rest with
        | none => simp [h3] at h
        | some b3 =>
          simp only [h3, Option.bind_some, Option.some.injEq, Spec.Taken.mk.injEq] at h
          rcases h with ⟨hv, hrest⟩
          subst hrest
          have lt0 := readBits_value_lt 8 bits h0
          have lt1 := readBits_value_lt 8 b0.rest h1
          have lt2 := readBits_value_lt 8 b1.rest h2
          have lt3 := readBits_value_lt 8 b2.rest h3
          refine ⟨[b0.value.toUInt8, b1.value.toUInt8, b2.value.toUInt8, b3.value.toUInt8],
            rfl, ?_, ?_⟩
          · simp only [Spec.readBytes, Option.bind_eq_bind, h0, h1, h2, h3, Option.bind_some]
          · simp only [Spec.le32, List.getD_cons_zero, List.getD_cons_succ,
              toNat_u8_ofNat_lt lt0, toNat_u8_ofNat_lt lt1, toNat_u8_ofNat_lt lt2,
              toNat_u8_ofNat_lt lt3]
            omega

private theorem le32_append_4 {bs₁ bs₂ : List UInt8} (h1 : bs₁.length = 4) :
    Spec.le32 (bs₁ ++ bs₂) = Spec.le32 bs₁ ∧ (bs₁ ++ bs₂).drop 4 = bs₂ := by
  match bs₁, h1 with
  | [a0, a1, a2, a3], _ => simp [Spec.le32]

private theorem tookAt_ok_iff_le {d : Slice UInt8} {lo₀ hi₀ : Nat} {c : Window lo₀ hi₀}
    {lo' hi' : Nat} {c' : Window lo' hi'} {b b' : BitBuf} {n v : Nat}
    (hw : b.Wf) (hbok : b.ok = true) (ht : TookAt d c b n v c' b') :
    b'.ok = true ↔ n ≤ (BitBuf.stream (Window.rest d c) b).length := by
  constructor <;> intro h
  · by_cases hge : n ≤ (BitBuf.stream (Window.rest d c) b).length
    · exact hge
    · have hf := (ht.takeShort hw (Nat.lt_of_not_ge hge)).1
      rw [h] at hf
      cases hf
  · exact (ht.takeOk hw h).1.trans hbok

/-- Postcondition of `Gzip.readTrailer`: aligns to a byte boundary and reads 8 bytes. -/
def TrailerPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (crc size : Nat) {lo' hi' : Nat} (c' : Window lo' hi') (b' : BitBuf) : Prop :=
  c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
  (b.Wf → b.ok = true →
    (b'.ok = true →
      b'.count.toNat % 8 = 0 ∧ crc < 2 ^ 32 ∧ size < 2 ^ 32 ∧
      ∀ more : List Bool, more.length % 8 = 0 →
        ∃ bs : List UInt8,
          Spec.readBytes 8 (Spec.align (BitBuf.stream (Window.rest d c) b ++ more)) =
            some ⟨bs, BitBuf.stream (Window.rest d c') b' ++ more⟩ ∧
          Spec.le32 bs = crc ∧ Spec.le32 (bs.drop 4) = size) ∧
    (b'.ok = false →
      (Spec.align (BitBuf.stream (Window.rest d c) b)).length < 64 ∧
      (BitBuf.stream (Window.rest d c) b).length < 72 ∧
      Spec.readBytes 8 (Spec.align (BitBuf.stream (Window.rest d c) b)) = none))

theorem trailerPost_of {d : Slice UInt8} {c : Window 0 d.len} {b b1 b2 b3 : BitBuf}
    {lo1 hi1 : Nat} {c1 : Window lo1 hi1} {c2 : Window c.lo c.hi} {crc size : Nat}
    (hal : BitBuf.Aligned b b1)
    (ht1 : TookAt d c b1 32 crc c1 b2) (hv1 : crc < 2 ^ 32)
    (ht2 : TookAt d c1 b2 32 size c2 b3) (hv2 : size < 2 ^ 32) :
    TrailerPost d c b crc size c2 b3 := by
  have hhi : c2.hi = c.hi := ht2.hi.trans ht1.hi
  have hwf3 : b.Wf → b3.Wf := fun hw => ht2.wf (ht1.wf (hal.wf hw))
  have hok3 : b3.ok = true → b.ok = true := fun h3 => by
    have h1 := ht1.okMono (ht2.okMono h3)
    rw [hal.ok] at h1
    exact h1
  refine ⟨hhi, hwf3, hok3, fun hwb hbok => ?_⟩
  have hw1 := hal.wf hwb
  have hbok1 : b1.ok = true := by
    rw [hal.ok]
    exact hbok
  have halEq : BitBuf.stream (Window.rest d c) b1 =
      Spec.align (BitBuf.stream (Window.rest d c) b) := stream_align hwb hal
  constructor
  · intro h3ok
    have hb2ok : b2.ok = true := ht2.okMono h3ok
    have h1ge := (tookAt_ok_iff_le hw1 hbok1 ht1).mp hb2ok
    have hr1 := readBits_of_tookAt hw1 hv1 ht1 h1ge
    have h2ge := (tookAt_ok_iff_le (ht1.wf hw1) hb2ok ht2).mp h3ok
    have hr2 := readBits_of_tookAt (ht1.wf hw1) hv2 ht2 h2ge
    have hl1 := readBits_rest_length 32 _ hr1
    have hl2 := readBits_rest_length 32 _ hr2
    dsimp only at hl1 hl2
    have hmod : b3.count.toNat % 8 = 0 := by
      rw [← length_stream_mod8 (Window.rest d c2) b3]
      have hmod1 : (BitBuf.stream (Window.rest d c) b1).length % 8 = 0 := by
        rw [length_stream_mod8]
        exact hal.mod8
      omega
    refine ⟨hmod, hv1, hv2, fun more hm => ?_⟩
    obtain ⟨bs1, hlen1, hrb1, hle1⟩ := readBits_32_to_readBytes_4 hr1
    obtain ⟨bs2, _, hrb2, hle2⟩ := readBits_32_to_readBytes_4 hr2
    have hrb8 : Spec.readBytes 8 (Spec.align (BitBuf.stream (Window.rest d c) b)) =
        some ⟨bs1 ++ bs2, BitBuf.stream (Window.rest d c2) b3⟩ := by
      rw [← halEq, show (8 : Nat) = 4 + 4 from rfl, readBytes_add 4 4, Option.bind_eq_bind,
        hrb1, Option.bind_some, hrb2, Option.bind_some]
    obtain ⟨hl, hd⟩ := le32_append_4 hlen1
    refine ⟨bs1 ++ bs2, ?_, hl.trans hle1, (congrArg Spec.le32 hd).trans hle2⟩
    rw [align_append hm]
    exact readBytes_append 8 hrb8
  · intro h3f
    have hshort : (Spec.align (BitBuf.stream (Window.rest d c) b)).length < 64 := by
      rw [← halEq]
      by_cases hge : 64 ≤ (BitBuf.stream (Window.rest d c) b1).length
      · exfalso
        have h1ge : 32 ≤ (BitBuf.stream (Window.rest d c) b1).length := by omega
        have hr1 := readBits_of_tookAt hw1 hv1 ht1 h1ge
        have hl1 := readBits_rest_length 32 _ hr1
        dsimp only at hl1
        have h2ge : 32 ≤ (BitBuf.stream (Window.rest d c1) b2).length := by omega
        have hb2ok := (tookAt_ok_iff_le hw1 hbok1 ht1).mpr h1ge
        have hb3ok := (tookAt_ok_iff_le (ht1.wf hw1) hb2ok ht2).mpr h2ge
        rw [h3f] at hb3ok
        cases hb3ok
      · exact Nat.lt_of_not_ge hge
    have hraw : (BitBuf.stream (Window.rest d c) b).length < 72 := by
      have ha : (Spec.align (BitBuf.stream (Window.rest d c) b)).length =
          (BitBuf.stream (Window.rest d c) b).length -
            (BitBuf.stream (Window.rest d c) b).length % 8 := by
        simp [Spec.align]
      omega
    have hnone : Spec.readBytes 8 (Spec.align (BitBuf.stream (Window.rest d c) b)) = none := by
      cases hrb : Spec.readBytes 8 (Spec.align (BitBuf.stream (Window.rest d c) b)) with
      | none => rfl
      | some r =>
        have hrlen := readBytes_rest_length 8 _ hrb
        omega
    exact ⟨hshort, hraw, hnone⟩

/-! ## Append and fuel lemmas for `Spec.header`, `Spec.inflate`, `Spec.member`, `Spec.members` -/

private theorem readBytes_succ {n : Nat} {bits : List Bool} :
    Spec.readBytes (n + 1) bits =
      (Spec.readBits 8 bits).bind fun b =>
        (Spec.readBytes n b.rest).bind fun more =>
          some ⟨b.value.toUInt8 :: more.value, more.rest⟩ := rfl

theorem readZeroEnded_fuel_mono :
    ∀ {f1 f2 : Nat} {bits : List Bool} {r : Spec.Taken (List UInt8)},
      f1 ≤ f2 → Spec.readZeroEnded f1 bits = some r → Spec.readZeroEnded f2 bits = some r
  | 0, _, _, _, _, h => by simp [Spec.readZeroEnded] at h
  | f1 + 1, f2, bits, r, hle, h => by
    obtain ⟨f, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by omega⟩
    simp only [Spec.readZeroEnded, Option.bind_eq_bind] at h ⊢
    cases hb : Spec.readBits 8 bits with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.bind_some] at h ⊢
      split at h <;> rename_i hz
      · simp [hz, h]
      · simp only [hz, ↓reduceIte]
        cases hm : Spec.readZeroEnded f1 b.rest with
        | none => simp [hm] at h
        | some more =>
          simp only [hm, Option.bind_some] at h
          rw [readZeroEnded_fuel_mono (by omega) hm, Option.bind_some]
          exact h

theorem readZeroEnded_rest_length :
    ∀ {f : Nat} {bits : List Bool} {r : Spec.Taken (List UInt8)},
      Spec.readZeroEnded f bits = some r → r.rest.length + 8 ≤ bits.length
  | 0, _, _, h => by simp [Spec.readZeroEnded] at h
  | f + 1, bits, r, h => by
    simp only [Spec.readZeroEnded, Option.bind_eq_bind] at h
    cases hb : Spec.readBits 8 bits with
    | none => simp [hb] at h
    | some b =>
      have hl := readBits_rest_length 8 bits hb
      simp only [hb, Option.bind_some] at h
      split at h
      · cases h
        dsimp only
        omega
      · cases hm : Spec.readZeroEnded f b.rest with
        | none => simp [hm] at h
        | some more =>
          simp only [hm, Option.bind_some] at h
          cases h
          have ih := readZeroEnded_rest_length hm
          dsimp only
          omega

theorem readZeroEnded_fuel_eq_aux :
    ∀ (k : Nat) (bits : List Bool) (f : Nat),
      bits.length ≤ k → bits.length + 1 ≤ f →
      Spec.readZeroEnded f bits = Spec.readZeroEnded (bits.length + 1) bits
  | 0, bits, f, hk, hf => by
    have hb : bits = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [Spec.readZeroEnded, Spec.readBits]
  | k + 1, bits, f, _hk, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [Spec.readZeroEnded, Option.bind_eq_bind]
    cases hb : Spec.readBits 8 bits with
    | none => simp
    | some b =>
      have hl := readBits_rest_length 8 bits hb
      simp only [Option.bind_some]
      split
      · rfl
      · rw [readZeroEnded_fuel_eq_aux k b.rest f' (by omega) (by omega),
          readZeroEnded_fuel_eq_aux k b.rest bits.length (by omega) (by omega)]

theorem readZeroEnded_fuel_eq {bits : List Bool} {f : Nat} (hf : bits.length + 1 ≤ f) :
    Spec.readZeroEnded f bits = Spec.readZeroEnded (bits.length + 1) bits :=
  readZeroEnded_fuel_eq_aux bits.length bits f (Nat.le_refl _) hf

theorem readZeroEnded_append (bits more : List Bool) {r : Spec.Taken (List UInt8)}
    (h : Spec.readZeroEnded (bits.length + 1) bits = some r) :
    Spec.readZeroEnded ((bits ++ more).length + 1) (bits ++ more) =
      some ⟨r.value, r.rest ++ more⟩ := by
  simp only [Spec.readZeroEnded, Option.bind_eq_bind] at h ⊢
  cases hb : Spec.readBits 8 bits with
  | none => simp [hb] at h
  | some b =>
    have hl := readBits_rest_length 8 bits hb
    simp only [hb, Option.bind_some] at h
    rw [readBits_append 8 hb, Option.bind_some]
    split at h <;> rename_i hz
    · simp only [hz, ↓reduceIte]
      cases h
      rfl
    · simp only [hz, ↓reduceIte]
      cases hm : Spec.readZeroEnded bits.length b.rest with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, Option.bind_some] at h
        cases h
        rw [readZeroEnded_fuel_eq (by omega)] at hm
        have hih := readZeroEnded_append b.rest more hm
        have hlapp : (b.rest ++ more).length + 1 ≤ (bits ++ more).length := by
          simp only [List.length_append]
          omega
        rw [readZeroEnded_fuel_eq hlapp, hih]
        rfl
termination_by bits.length
decreasing_by
  have := readBits_rest_length 8 bits hb
  omega

theorem optional_append {flg flag : Nat} {read : List Bool → Option (Spec.Taken (List UInt8))}
    {bits more : List Bool} {r : Spec.Taken (List UInt8)}
    (hread : ∀ b r', read b = some r' → read (b ++ more) = some ⟨r'.value, r'.rest ++ more⟩)
    (h : Spec.optional flg flag read bits = some r) :
    Spec.optional flg flag read (bits ++ more) = some ⟨r.value, r.rest ++ more⟩ := by
  unfold Spec.optional at h ⊢
  split at h
  · split
    · exact hread bits r h
    · contradiction
  · split
    · contradiction
    · cases h
      rfl

theorem optional_rest_length {flg flag : Nat}
    {read : List Bool → Option (Spec.Taken (List UInt8))}
    {bits : List Bool} {r : Spec.Taken (List UInt8)}
    (hread : ∀ b r', read b = some r' → r'.rest.length ≤ b.length)
    (h : Spec.optional flg flag read bits = some r) : r.rest.length ≤ bits.length := by
  unfold Spec.optional at h
  split at h
  · exact hread bits r h
  · cases h
    exact Nat.le_refl _

theorem readExtraField_append {bits more : List Bool} {r : Spec.Taken (List UInt8)}
    (h : Spec.readExtraField bits = some r) :
    Spec.readExtraField (bits ++ more) = some ⟨r.value, r.rest ++ more⟩ := by
  simp only [Spec.readExtraField, Option.bind_eq_bind, List.getD_eq_getElem?_getD] at h ⊢
  cases h1 : Spec.readBytes 2 bits with
  | none =>
    simp only [h1, Option.bind_none] at h
    cases h
  | some xlen =>
    simp only [h1, Option.bind_some] at h
    cases h2 : Spec.readBytes ((xlen.value[0]?.getD 0).toNat + 256 * (xlen.value[1]?.getD 0).toNat)
        xlen.rest with
    | none =>
      simp only [h2, Option.bind_none] at h
      cases h
    | some d =>
      simp only [h2, Option.bind_some] at h
      cases h
      rw [readBytes_append 2 h1, Option.bind_some, readBytes_append _ h2, Option.bind_some]

theorem readExtraField_rest_length {bits : List Bool} {r : Spec.Taken (List UInt8)}
    (h : Spec.readExtraField bits = some r) : r.rest.length + 16 ≤ bits.length := by
  simp only [Spec.readExtraField, Option.bind_eq_bind, List.getD_eq_getElem?_getD] at h
  cases h1 : Spec.readBytes 2 bits with
  | none =>
    simp only [h1, Option.bind_none] at h
    cases h
  | some xlen =>
    simp only [h1, Option.bind_some] at h
    cases h2 : Spec.readBytes ((xlen.value[0]?.getD 0).toNat + 256 * (xlen.value[1]?.getD 0).toNat)
        xlen.rest with
    | none =>
      simp only [h2, Option.bind_none] at h
      cases h
    | some d =>
      simp only [h2, Option.bind_some] at h
      cases h
      have l1 := readBytes_rest_length 2 bits h1
      have l2 := readBytes_rest_length _ xlen.rest h2
      dsimp only
      omega

theorem header_append {bits more : List Bool} {h : Spec.Taken (List UInt8)}
    (hh : Spec.header bits = some h) :
    Spec.header (bits ++ more) = some ⟨h.value, h.rest ++ more⟩ := by
  simp only [Spec.header, Option.bind_eq_bind, List.getD_eq_getElem?_getD] at hh ⊢
  cases h0 : Spec.readBytes 10 bits with
  | none =>
    simp only [h0, Option.bind_none] at hh
    cases hh
  | some fixed =>
    simp only [h0, Option.bind_some] at hh
    rw [readBytes_append 10 h0, Option.bind_some]
    split at hh <;> rename_i hcond
    · simp only [hcond, and_self, ↓reduceIte]
      cases h1 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagExtra
          Spec.readExtraField fixed.rest with
      | none =>
        simp only [h1, Option.bind_none] at hh
        cases hh
      | some extra =>
        simp only [h1, Option.bind_some] at hh
        rw [optional_append (fun _ _ => readExtraField_append) h1, Option.bind_some]
        cases h2 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagName
            (fun b => Spec.readZeroEnded (b.length + 1) b) extra.rest with
        | none =>
          simp only [h2, Option.bind_none] at hh
          cases hh
        | some name =>
          simp only [h2, Option.bind_some] at hh
          rw [optional_append (fun _ _ => readZeroEnded_append _ _) h2, Option.bind_some]
          cases h3 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagComment
              (fun b => Spec.readZeroEnded (b.length + 1) b) name.rest with
          | none =>
            simp only [h3, Option.bind_none] at hh
            cases hh
          | some comment =>
            simp only [h3, Option.bind_some] at hh
            rw [optional_append (fun _ _ => readZeroEnded_append _ _) h3, Option.bind_some]
            cases h4 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagHcrc
                (Spec.readBytes 2) comment.rest with
            | none =>
              simp only [h4, Option.bind_none] at hh
              cases hh
            | some hcrc =>
              simp only [h4, Option.bind_some] at hh
              cases hh
              rw [optional_append (fun _ _ => readBytes_append 2) h4, Option.bind_some]
    · cases hh

theorem header_rest_length {bits : List Bool} {h : Spec.Taken (List UInt8)}
    (hh : Spec.header bits = some h) : h.rest.length + 80 ≤ bits.length := by
  simp only [Spec.header, Option.bind_eq_bind, List.getD_eq_getElem?_getD] at hh
  cases h0 : Spec.readBytes 10 bits with
  | none =>
    simp only [h0, Option.bind_none] at hh
    cases hh
  | some fixed =>
    simp only [h0, Option.bind_some] at hh
    split at hh
    · cases h1 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagExtra
          Spec.readExtraField fixed.rest with
      | none =>
        simp only [h1, Option.bind_none] at hh
        cases hh
      | some extra =>
        simp only [h1, Option.bind_some] at hh
        cases h2 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagName
            (fun b => Spec.readZeroEnded (b.length + 1) b) extra.rest with
        | none =>
          simp only [h2, Option.bind_none] at hh
          cases hh
        | some name =>
          simp only [h2, Option.bind_some] at hh
          cases h3 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagComment
              (fun b => Spec.readZeroEnded (b.length + 1) b) name.rest with
          | none =>
            simp only [h3, Option.bind_none] at hh
            cases hh
          | some comment =>
            simp only [h3, Option.bind_some] at hh
            cases h4 : Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagHcrc
                (Spec.readBytes 2) comment.rest with
            | none =>
              simp only [h4, Option.bind_none] at hh
              cases hh
            | some hcrc =>
              simp only [h4, Option.bind_some] at hh
              cases hh
              have l0 := readBytes_rest_length 10 bits h0
              have l1 := optional_rest_length (fun _ _ hr => by
                have := readExtraField_rest_length hr
                omega) h1
              have l2 := optional_rest_length (fun _ _ hr => by
                have := readZeroEnded_rest_length hr
                omega) h2
              have l3 := optional_rest_length (fun _ _ hr => by
                have := readZeroEnded_rest_length hr
                omega) h3
              have l4 := optional_rest_length (fun _ _ hr => by
                have := readBytes_rest_length 2 _ hr
                omega) h4
              dsimp only
              omega
    · cases hh

theorem stored_append {bits more : List Bool} {out : List UInt8} {d : Spec.Decoded}
    (hm : more.length % 8 = 0) (hs : Spec.stored bits out = some d) :
    Spec.stored (bits ++ more) out = some ⟨d.out, d.rest ++ more⟩ := by
  simp only [Spec.stored, Option.bind_eq_bind] at hs ⊢
  cases h1 : Spec.readBits 16 (Spec.align bits) with
  | none => simp [h1] at hs
  | some len =>
    simp only [h1, Option.bind_some] at hs
    cases h2 : Spec.readBits 16 len.rest with
    | none => simp [h2] at hs
    | some nlen =>
      simp only [h2, Option.bind_some] at hs
      rw [align_append hm, readBits_append 16 h1, Option.bind_some, readBits_append 16 h2,
        Option.bind_some]
      split at hs <;> rename_i hsum
      · simp only [hsum, ↓reduceIte]
        cases h3 : Spec.readBytes len.value nlen.rest with
        | none => simp [h3] at hs
        | some data =>
          simp only [h3, Option.bind_some] at hs
          cases hs
          rw [readBytes_append _ h3, Option.bind_some]
      · cases hs

theorem codes_append (lit dist : List Nat) :
    ∀ (fuel : Nat) {bits more : List Bool} {out : List UInt8} {d : Spec.Decoded},
      Spec.codes lit dist fuel bits out = some d →
      Spec.codes lit dist (fuel + more.length) (bits ++ more) out = some ⟨d.out, d.rest ++ more⟩
  | 0, _, _, _, _, h => by simp [Spec.codes] at h
  | fuel + 1, bits, more, out, d, h => by
    rw [show fuel + 1 + more.length = (fuel + more.length) + 1 by omega]
    rw [Spec.codes.eq_2] at h
    rw [Spec.codes.eq_2]
    simp only [Option.bind_eq_bind, List.getD_eq_getElem?_getD] at h ⊢
    cases hsym : Spec.decodeSymbol lit bits with
    | none => simp [hsym] at h
    | some sym =>
      simp only [hsym, Option.bind_some] at h
      rw [decodeSymbol_append hsym, Option.bind_some]
      split at h <;> rename_i hlit
      · simp only [hlit, ↓reduceIte]
        exact codes_append lit dist fuel h
      · simp only [hlit, ↓reduceIte]
        split at h <;> rename_i heob
        · simp only [heob, ↓reduceIte]
          cases h
          rfl
        · simp only [heob, ↓reduceIte]
          split at h <;> rename_i hsub
          · simp only [hsub, ↓reduceIte]
            cases hre1 : Spec.readExtra (Spec.lengthBase[sym.value - 257]?.getD 0)
                (Spec.lengthExtra[sym.value - 257]?.getD 0) sym.rest with
            | none =>
              simp only [hre1, Option.bind_none] at h
              cases h
            | some len =>
              simp only [hre1, Option.bind_some] at h
              rw [readExtra_append hre1, Option.bind_some]
              cases hds : Spec.decodeSymbol dist len.rest with
              | none =>
                simp only [hds, Option.bind_none] at h
                cases h
              | some dsym =>
                simp only [hds, Option.bind_some] at h
                rw [decodeSymbol_append hds, Option.bind_some]
                split at h <;> rename_i hdist
                · simp only [hdist, ↓reduceIte]
                  cases hre2 : Spec.readExtra (Spec.distBase[dsym.value]?.getD 0)
                      (Spec.distExtra[dsym.value]?.getD 0) dsym.rest with
                  | none =>
                    simp only [hre2, Option.bind_none] at h
                    cases h
                  | some dv =>
                    simp only [hre2, Option.bind_some] at h
                    rw [readExtra_append hre2, Option.bind_some]
                    split at h <;> rename_i hle
                    · simp only [hle, ↓reduceIte]
                      exact codes_append lit dist fuel h
                    · cases h
                · cases h
          · cases h

theorem block_append {bits more : List Bool} {out : List UInt8} {d : Spec.Decoded}
    (hm : more.length % 8 = 0) (hb : Spec.block bits out = some d) :
    Spec.block (bits ++ more) out = some ⟨d.out, d.rest ++ more⟩ := by
  simp only [Spec.block, Option.bind_eq_bind] at hb ⊢
  cases hk : Spec.readBits 2 bits with
  | none => simp [hk] at hb
  | some kind =>
    simp only [hk, Option.bind_some] at hb
    rw [readBits_append 2 hk, Option.bind_some]
    split at hb <;> rename_i h0
    · simp only [h0, ↓reduceIte]
      exact stored_append hm hb
    · simp only [h0, ↓reduceIte]
      split at hb <;> rename_i h1
      · simp only [h1, ↓reduceIte]
        have hlen : (kind.rest ++ more).length + 1 = kind.rest.length + 1 + more.length := by
          simp only [List.length_append]
          omega
        rw [hlen]
        exact codes_append _ _ (kind.rest.length + 1) hb
      · simp only [h1, ↓reduceIte]
        split at hb <;> rename_i h2
        · simp only [h2, ↓reduceIte]
          cases hd : Spec.dynamicHeader kind.rest with
          | none => simp [hd] at hb
          | some k =>
            simp only [hd, Option.bind_some] at hb
            rw [dynamicHeader_append hd, Option.bind_some]
            have hlen : (k.rest ++ more).length + 1 = k.rest.length + 1 + more.length := by
              simp only [List.length_append]
              omega
            rw [hlen]
            exact codes_append _ _ (k.rest.length + 1) hb
        · cases hb

theorem blocks_append_aux :
    ∀ (fuel : Nat) {bits more : List Bool} {out : List UInt8} {d : Spec.Decoded},
      more.length % 8 = 0 →
      bits.length + 1 ≤ fuel →
      Spec.blocks fuel bits out = some d →
      Spec.blocks (fuel + more.length) (bits ++ more) out = some ⟨d.out, d.rest ++ more⟩
  | 0, _, _, _, _, _, _, h => by simp [Spec.blocks] at h
  | fuel + 1, bits, more, out, d, hm, hf, h => by
    rw [show fuel + 1 + more.length = (fuel + more.length) + 1 by omega]
    rw [Spec.blocks.eq_2] at h
    rw [Spec.blocks.eq_2]
    simp only [Option.bind_eq_bind] at h ⊢
    cases hbf : Spec.readBits 1 bits with
    | none => simp [hbf] at h
    | some final =>
      have hl1 := readBits_rest_length 1 bits hbf
      simp only [hbf, Option.bind_some] at h
      rw [readBits_append 1 hbf, Option.bind_some]
      cases hbk : Spec.block final.rest out with
      | none => simp [hbk] at h
      | some d1 =>
        have hlb := block_rest_length hbk
        simp only [hbk, Option.bind_some] at h
        rw [block_append hm hbk, Option.bind_some]
        split at h <;> rename_i hlast
        · simp only [hlast, ↓reduceIte]
          cases h
          rfl
        · simp only [hlast, ↓reduceIte]
          exact blocks_append_aux fuel hm (by omega) h

theorem inflate_append {bits more : List Bool} {d : Spec.Decoded}
    (hm : more.length % 8 = 0) (h : Spec.inflate bits = some d) :
    Spec.inflate (bits ++ more) = some ⟨d.out, d.rest ++ more⟩ := by
  unfold Spec.inflate at h ⊢
  have hlen : (bits ++ more).length + 1 = (bits.length + 1) + more.length := by
    simp only [List.length_append]
    omega
  rw [hlen]
  exact blocks_append_aux (bits.length + 1) hm (Nat.le_refl _) h

theorem Phase.eval_append {p : Phase} {bits more : List Bool} {d : Spec.Decoded}
    (hm : more.length % 8 = 0) (h : Phase.eval p bits = some d) :
    Phase.eval p (bits ++ more) = some ⟨d.out, d.rest ++ more⟩ := by
  cases p with
  | error => simp [Phase.eval] at h
  | done hist =>
    simp only [Phase.eval, Option.some.injEq] at h ⊢
    cases h
    rfl
  | header hist =>
    simp only [Phase.eval] at h ⊢
    have hlen : (bits ++ more).length + 1 = (bits.length + 1) + more.length := by
      simp only [List.length_append]
      omega
    rw [hlen]
    exact blocks_append_aux (bits.length + 1) hm (Nat.le_refl _) h
  | stored last left hist =>
    simp only [Phase.eval, Option.bind_eq_bind] at h ⊢
    cases hr : Spec.readBytes left bits with
    | none => simp [hr] at h
    | some data =>
      have hl := readBytes_rest_length left bits hr
      simp only [hr, Option.bind_some] at h
      rw [readBytes_append left hr, Option.bind_some]
      split at h <;> rename_i hlast
      · simp only [hlast, ↓reduceIte]
        cases h
        rfl
      · simp only [hlast]
        have hlen : (data.rest ++ more).length + 1 = (data.rest.length + 1) + more.length := by
          simp only [List.length_append]
          omega
        rw [hlen]
        exact blocks_append_aux (data.rest.length + 1) hm (Nat.le_refl _) h
  | codes last lit dist hist =>
    simp only [Phase.eval, Option.bind_eq_bind] at h ⊢
    have hlen : (bits ++ more).length + 1 = (bits.length + 1) + more.length := by
      simp only [List.length_append]
      omega
    cases hc : Spec.codes lit dist (bits.length + 1) bits hist with
    | none => simp [hc] at h
    | some dec =>
      have hlc := codes_rest_length lit dist hc
      simp only [hc, Option.bind_some] at h
      rw [hlen, codes_append lit dist (bits.length + 1) hc, Option.bind_some]
      split at h <;> rename_i hlast
      · simp only [hlast, ↓reduceIte]
        cases h
        rfl
      · simp only [hlast]
        have hlen2 : (dec.rest ++ more).length + 1 = (dec.rest.length + 1) + more.length := by
          simp only [List.length_append]
          omega
        rw [hlen2]
        exact blocks_append_aux (dec.rest.length + 1) hm (Nat.le_refl _) h

theorem member_append {bits more : List Bool} {m : Spec.Taken (List UInt8)}
    (hm : more.length % 8 = 0) (h : Spec.member bits = some m) :
    Spec.member (bits ++ more) = some ⟨m.value, m.rest ++ more⟩ := by
  simp only [Spec.member, Option.bind_eq_bind] at h ⊢
  cases hh : Spec.header bits with
  | none => simp [hh] at h
  | some hd =>
    simp only [hh, Option.bind_some] at h
    rw [header_append hh, Option.bind_some]
    cases hi : Spec.inflate hd.rest with
    | none => simp [hi] at h
    | some dec =>
      simp only [hi, Option.bind_some] at h
      rw [inflate_append hm hi, Option.bind_some]
      cases ht : Spec.readBytes 8 (Spec.align dec.rest) with
      | none => simp [ht] at h
      | some tr =>
        simp only [ht, Option.bind_some] at h
        rw [align_append hm, readBytes_append 8 ht, Option.bind_some]
        split at h <;> rename_i hok
        · cases h
          simp [hok]
        · cases h

private theorem blocks_rest_length :
    ∀ (fuel : Nat) {bits : List Bool} {out : List UInt8} {d : Spec.Decoded},
      Spec.blocks fuel bits out = some d → d.rest.length ≤ bits.length
  | 0, _, _, _, h => by simp [Spec.blocks] at h
  | fuel + 1, bits, out, d, h => by
    rw [Spec.blocks.eq_2] at h
    simp only [Option.bind_eq_bind] at h
    cases hbf : Spec.readBits 1 bits with
    | none => simp [hbf] at h
    | some bf =>
      have l1 := readBits_rest_length 1 bits hbf
      simp only [hbf, Option.bind_some] at h
      cases hbk : Spec.block bf.rest out with
      | none => simp [hbk] at h
      | some d1 =>
        have l2 := block_rest_length hbk
        simp only [hbk, Option.bind_some] at h
        split at h
        · cases h
          omega
        · have ih := blocks_rest_length fuel h
          omega

theorem member_rest_length {bits : List Bool} {m : Spec.Taken (List UInt8)}
    (h : Spec.member bits = some m) : m.rest.length + 80 ≤ bits.length := by
  simp only [Spec.member, Option.bind_eq_bind] at h
  cases hh : Spec.header bits with
  | none => simp [hh] at h
  | some hd =>
    have lh := header_rest_length hh
    simp only [hh, Option.bind_some] at h
    cases hi : Spec.inflate hd.rest with
    | none => simp [hi] at h
    | some dec =>
      have li := blocks_rest_length (hd.rest.length + 1) hi
      simp only [hi, Option.bind_some] at h
      cases ht : Spec.readBytes 8 (Spec.align dec.rest) with
      | none => simp [ht] at h
      | some tr =>
        have lt := readBytes_rest_length 8 _ ht
        have la := align_length_le dec.rest
        simp only [ht, Option.bind_some] at h
        split at h
        · cases h
          dsimp only
          omega
        · cases h

theorem members_fuel_mono :
    ∀ {f1 f2 : Nat} {bits : List Bool} {out : List UInt8},
      bits.length + 1 ≤ f1 → f1 ≤ f2 →
      Spec.members f1 bits out = Spec.members f2 bits out
  | 0, _, _, _, h1, _ => by omega
  | f1 + 1, f2, [], out, _, hle => by
    obtain ⟨f, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by omega⟩
    simp [Spec.members]
  | f1 + 1, f2, b :: bs, out, h1, hle => by
    obtain ⟨f, rfl⟩ : ∃ f, f2 = f + 1 := ⟨f2 - 1, by omega⟩
    simp only [Spec.members, Option.bind_eq_bind]
    cases hm : Spec.member (b :: bs) with
    | none => simp
    | some m =>
      have lm := member_rest_length hm
      simp only [Option.bind_some]
      exact members_fuel_mono (by omega) (by omega)

theorem members_fuel_eq {f1 f2 : Nat} {bits : List Bool} {out : List UInt8}
    (h1 : bits.length + 1 ≤ f1) (h2 : bits.length + 1 ≤ f2) :
    Spec.members f1 bits out = Spec.members f2 bits out := by
  rcases Nat.le_total f1 f2 with h | h
  · exact members_fuel_mono h1 h
  · exact (members_fuel_mono h2 h).symm

theorem members_unfold_ne {bits : List Bool} {out : List UInt8} (hne : bits ≠ []) :
    Spec.members (bits.length + 1) bits out =
      (Spec.member bits).bind fun m =>
        Spec.members (m.rest.length + 1) m.rest (out ++ m.value) := by
  cases bits with
  | nil => exact absurd rfl hne
  | cons b bs =>
    rw [Spec.members.eq_3]
    simp only [Option.bind_eq_bind]
    cases hm : Spec.member (b :: bs) with
    | none => simp
    | some m =>
      have lm := member_rest_length hm
      simp only [Option.bind_some]
      exact members_fuel_eq (by omega) (Nat.le_refl _)

/-! ## Header state machine and equivalence to `Spec.header` -/

/-- Pure specification of `Gzip.fieldFrom`. -/
def fieldFromSpec (flg s : Nat) : Nat :=
  if s ≤ 10 ∧ flg &&& 4 ≠ 0 then 10
  else if s ≤ 13 ∧ flg &&& 8 ≠ 0 then 13
  else if s ≤ 14 ∧ flg &&& 16 ≠ 0 then 14
  else if s ≤ 15 ∧ flg &&& 2 ≠ 0 then 15
  else 17

theorem fieldFromSpec_bounds (flg s : Nat) :
    fieldFromSpec flg s ≤ 17 ∧ fieldFromSpec flg s ≠ 11 ∧ fieldFromSpec flg s ≠ 12 := by
  unfold fieldFromSpec
  repeat
    split <;> first | exact ⟨by decide, by decide, by decide⟩ | skip

private theorem fieldFromSpec_toNat (flg s : Nat) :
    (UInt64.ofNat (fieldFromSpec flg s)).toNat = fieldFromSpec flg s := by
  have hle := (fieldFromSpec_bounds flg s).1
  simp [Nat.mod_eq_of_lt (by omega : fieldFromSpec flg s < 2 ^ 64)]

private theorem fieldFromSpec_ne_zero (flg s : Nat) : fieldFromSpec flg s ≠ 0 := by
  unfold fieldFromSpec
  repeat
    split <;> first | omega | skip

/-- Invariant on header parser fields `(s, flg, skip)`. -/
structure ValidHeaderState (s flg skip : UInt64) : Prop where
  /-- state lies in `0..17` -/
  stateLe : s.toNat ≤ 17
  /-- flags byte fits in 8 bits -/
  flgLt : flg.toNat < 256
  /-- remaining extra-field skip fits in 16 bits -/
  skipLt : skip.toNat < 65536
  /-- after byte 3, the reserved bits of `flg` are zero -/
  reserved : 4 ≤ s.toNat → flg.toNat &&& 224 = 0
  /-- in state 11, only the low byte of `XLEN` has been stored -/
  skip11 : s.toNat = 11 → skip.toNat < 256
  /-- in state 12, at least one extra byte remains -/
  skip12 : s.toNat = 12 → 0 < skip.toNat

theorem validHeaderState_init : ValidHeaderState 0 0 0 :=
  ⟨by decide, by decide, by decide, fun h => by simp at h,
   fun h => by simp at h, fun h => by simp at h⟩

/-- Optional `FHCRC` tail after comment. -/
def headerAfterComment (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagHcrc (Spec.readBytes 2) bits).map Spec.Taken.rest

/-- Optional `FCOMMENT` + `FHCRC` tail after name. -/
def headerAfterName (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagComment
    (fun b => Spec.readZeroEnded (b.length + 1) b) bits).bind
      fun c => headerAfterComment flg c.rest

/-- Optional `FNAME` + `FCOMMENT` + `FHCRC` tail after extra field. -/
def headerAfterExtra (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagName
    (fun b => Spec.readZeroEnded (b.length + 1) b) bits).bind
      fun n => headerAfterName flg n.rest

/-- Optional `FEXTRA` + `FNAME` + `FCOMMENT` + `FHCRC` tail after the 10 fixed bytes. -/
def headerAfterFixed (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagExtra Spec.readExtraField bits).bind
    fun e => headerAfterExtra flg e.rest

/-- Remaining bits of a gzip header starting from state `3` (`FLG` byte). -/
def headerFrom3 (bits : List Bool) : Option (List Bool) := do
  let b3 ← Spec.readBits 8 bits
  if b3.value &&& Spec.flagsReserved = 0 then do
    let rem ← Spec.readBytes 6 b3.rest
    headerAfterFixed b3.value rem.rest
  else none

/-- Remaining bits of a gzip header starting from state `2` (`CM` byte). -/
def headerFrom2 (bits : List Bool) : Option (List Bool) := do
  let b2 ← Spec.readBits 8 bits
  if b2.value = 8 then headerFrom3 b2.rest else none

/-- Remaining bits of a gzip header starting from state `1` (`ID2` byte). -/
def headerFrom1 (bits : List Bool) : Option (List Bool) := do
  let b1 ← Spec.readBits 8 bits
  if b1.value = 139 then headerFrom2 b1.rest else none

private theorem headerAfterComment_append {flg : Nat} {bits more r : List Bool}
    (h : headerAfterComment flg bits = some r) :
    headerAfterComment flg (bits ++ more) = some (r ++ more) := by
  simp only [headerAfterComment, Option.map_eq_some_iff] at h ⊢
  rcases h with ⟨t, ht, rfl⟩
  exact ⟨⟨t.value, t.rest ++ more⟩,
    optional_append (fun _ _ hr => readBytes_append 2 hr) ht, rfl⟩

private theorem headerAfterName_append {flg : Nat} {bits more r : List Bool}
    (h : headerAfterName flg bits = some r) :
    headerAfterName flg (bits ++ more) = some (r ++ more) := by
  simp only [headerAfterName] at h ⊢
  cases hc : Spec.optional flg Spec.flagComment
      (fun b => Spec.readZeroEnded (b.length + 1) b) bits with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_some] at h
    rw [optional_append (fun _ _ hr => readZeroEnded_append _ _ hr) hc, Option.bind_some]
    exact headerAfterComment_append h

private theorem headerAfterExtra_append {flg : Nat} {bits more r : List Bool}
    (h : headerAfterExtra flg bits = some r) :
    headerAfterExtra flg (bits ++ more) = some (r ++ more) := by
  simp only [headerAfterExtra] at h ⊢
  cases hn : Spec.optional flg Spec.flagName
      (fun b => Spec.readZeroEnded (b.length + 1) b) bits with
  | none => simp [hn] at h
  | some n =>
    simp only [hn, Option.bind_some] at h
    rw [optional_append (fun _ _ hr => readZeroEnded_append _ _ hr) hn, Option.bind_some]
    exact headerAfterName_append h

private theorem headerAfterFixed_append {flg : Nat} {bits more r : List Bool}
    (h : headerAfterFixed flg bits = some r) :
    headerAfterFixed flg (bits ++ more) = some (r ++ more) := by
  simp only [headerAfterFixed] at h ⊢
  cases he : Spec.optional flg Spec.flagExtra Spec.readExtraField bits with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.bind_some] at h
    rw [optional_append (fun _ _ hr => readExtraField_append hr) he, Option.bind_some]
    exact headerAfterExtra_append h

private theorem headerFrom3_append {bits more r : List Bool} (h : headerFrom3 bits = some r) :
    headerFrom3 (bits ++ more) = some (r ++ more) := by
  simp only [headerFrom3, Option.bind_eq_bind] at h ⊢
  cases hb3 : Spec.readBits 8 bits with
  | none => simp [hb3] at h
  | some b3 =>
    simp only [hb3, Option.bind_some] at h
    rw [readBits_append 8 hb3, Option.bind_some]
    split at h <;> rename_i hc3
    · simp only [hc3, ↓reduceIte]
      cases h6 : Spec.readBytes 6 b3.rest with
      | none => simp [h6] at h
      | some rem =>
        simp only [h6, Option.bind_some] at h
        rw [readBytes_append 6 h6, Option.bind_some]
        exact headerAfterFixed_append h
    · cases h

private theorem headerFrom2_append {bits more r : List Bool} (h : headerFrom2 bits = some r) :
    headerFrom2 (bits ++ more) = some (r ++ more) := by
  simp only [headerFrom2, Option.bind_eq_bind] at h ⊢
  cases hb2 : Spec.readBits 8 bits with
  | none => simp [hb2] at h
  | some b2 =>
    simp only [hb2, Option.bind_some] at h
    rw [readBits_append 8 hb2, Option.bind_some]
    split at h <;> rename_i hc2
    · simp only [hc2, ↓reduceIte]
      exact headerFrom3_append h
    · cases h

private theorem headerFrom1_append {bits more r : List Bool} (h : headerFrom1 bits = some r) :
    headerFrom1 (bits ++ more) = some (r ++ more) := by
  simp only [headerFrom1, Option.bind_eq_bind] at h ⊢
  cases hb1 : Spec.readBits 8 bits with
  | none => simp [hb1] at h
  | some b1 =>
    simp only [hb1, Option.bind_some] at h
    rw [readBits_append 8 hb1, Option.bind_some]
    split at h <;> rename_i hc1
    · simp only [hc1, ↓reduceIte]
      exact headerFrom2_append h
    · cases h

/-- Remaining bits after finishing the gzip header from state `(s, flg, skip)`. -/
def headerEval (s flg skip : Nat) (bits : List Bool) : Option (List Bool) :=
  match s with
  | 0 => (Spec.header bits).map Spec.Taken.rest
  | 1 => headerFrom1 bits
  | 2 => headerFrom2 bits
  | 3 => headerFrom3 bits
  | 4 | 5 | 6 | 7 | 8 | 9 =>
    (Spec.readBytes (10 - s) bits).bind fun rem => headerAfterFixed flg rem.rest
  | 10 =>
    (Spec.readExtraField bits).bind fun e => headerAfterExtra flg e.rest
  | 11 => do
    let b1 ← Spec.readBits 8 bits
    let d ← Spec.readBytes (skip % 256 + b1.value * 256) b1.rest
    headerAfterExtra flg d.rest
  | 12 =>
    (Spec.readBytes skip bits).bind fun d => headerAfterExtra flg d.rest
  | 13 =>
    (Spec.readZeroEnded (bits.length + 1) bits).bind fun n => headerAfterName flg n.rest
  | 14 =>
    (Spec.readZeroEnded (bits.length + 1) bits).bind fun c => headerAfterComment flg c.rest
  | 15 => (Spec.readBytes 2 bits).map Spec.Taken.rest
  | 16 => (Spec.readBits 8 bits).map Spec.Taken.rest
  | _ => some bits

private theorem headerEval_4_9 {s flg skip : Nat} {bits : List Bool} (h4 : 4 ≤ s) (h9 : s ≤ 9) :
    headerEval s flg skip bits =
      (Spec.readBytes (10 - s) bits).bind fun rem => headerAfterFixed flg rem.rest := by
  rcases (show s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem headerEval_ge17 {s flg skip : Nat} {bits : List Bool} (h : 17 ≤ s) :
    headerEval s flg skip bits = some bits := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 17 := ⟨s - 17, by omega⟩
  rfl

theorem headerEval_append {s flg skip : Nat} {bits more r : List Bool}
    (h : headerEval s flg skip bits = some r) :
    headerEval s flg skip (bits ++ more) = some (r ++ more) := by
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ (4 ≤ s ∧ s ≤ 9) ∨ s = 10 ∨
      s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ 17 ≤ s by omega) with
    rfl | rfl | rfl | rfl | ⟨h4, h9⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h17
  · simp only [headerEval, Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨hd, hh, rfl⟩
    exact ⟨⟨hd.value, hd.rest ++ more⟩, header_append hh, rfl⟩
  · exact headerFrom1_append h
  · exact headerFrom2_append h
  · exact headerFrom3_append h
  · rw [headerEval_4_9 h4 h9] at h ⊢
    cases hr : Spec.readBytes (10 - s) bits with
    | none => simp [hr] at h
    | some rem =>
      simp only [hr, Option.bind_some] at h
      rw [readBytes_append _ hr, Option.bind_some]
      exact headerAfterFixed_append h
  · simp only [headerEval] at h ⊢
    cases he : Spec.readExtraField bits with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.bind_some] at h
      rw [readExtraField_append he, Option.bind_some]
      exact headerAfterExtra_append h
  · simp only [headerEval, Option.bind_eq_bind] at h ⊢
    cases hb1 : Spec.readBits 8 bits with
    | none => simp [hb1] at h
    | some b1 =>
      simp only [hb1, Option.bind_some] at h
      rw [readBits_append 8 hb1, Option.bind_some]
      cases hd : Spec.readBytes (skip % 256 + b1.value * 256) b1.rest with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.bind_some] at h
        rw [readBytes_append _ hd, Option.bind_some]
        exact headerAfterExtra_append h
  · simp only [headerEval] at h ⊢
    cases hd : Spec.readBytes skip bits with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.bind_some] at h
      rw [readBytes_append _ hd, Option.bind_some]
      exact headerAfterExtra_append h
  · simp only [headerEval] at h ⊢
    cases hn : Spec.readZeroEnded (bits.length + 1) bits with
    | none => simp [hn] at h
    | some n =>
      simp only [hn, Option.bind_some] at h
      rw [readZeroEnded_append _ _ hn, Option.bind_some]
      exact headerAfterName_append h
  · simp only [headerEval] at h ⊢
    cases hc : Spec.readZeroEnded (bits.length + 1) bits with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      rw [readZeroEnded_append _ _ hc, Option.bind_some]
      exact headerAfterComment_append h
  · simp only [headerEval] at h ⊢
    cases ht : Spec.readBytes 2 bits with
    | none => simp [ht] at h
    | some t =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      simp [readBytes_append 2 ht]
  · simp only [headerEval] at h ⊢
    cases ht : Spec.readBits 8 bits with
    | none => simp [ht] at h
    | some t =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      simp [readBits_append 8 ht]
  · rw [headerEval_ge17 h17] at h ⊢
    simp only [Option.some.injEq] at h ⊢
    subst h
    rfl

theorem headerEval_afterComment {flg skip : Nat} {bits : List Bool} :
    headerAfterComment flg bits = headerEval (fieldFromSpec flg 15) flg skip bits := by
  simp only [headerAfterComment, fieldFromSpec]
  have h15 : ¬ (15 ≤ 10 ∧ flg &&& 4 ≠ 0) := by omega
  have h13 : ¬ (15 ≤ 13 ∧ flg &&& 8 ≠ 0) := by omega
  have h14 : ¬ (15 ≤ 14 ∧ flg &&& 16 ≠ 0) := by omega
  simp only [h15, h13, h14, ↓reduceIte, Spec.optional, Spec.flagHcrc]
  by_cases h2 : flg &&& 2 ≠ 0 <;> simp [h2, headerEval]

theorem headerEval_afterName {flg skip : Nat} {bits : List Bool} :
    headerAfterName flg bits = headerEval (fieldFromSpec flg 14) flg skip bits := by
  simp only [headerAfterName, fieldFromSpec]
  have h14a : ¬ (14 ≤ 10 ∧ flg &&& 4 ≠ 0) := by omega
  have h14b : ¬ (14 ≤ 13 ∧ flg &&& 8 ≠ 0) := by omega
  simp only [h14a, h14b, ↓reduceIte, Spec.optional, Spec.flagComment]
  by_cases h16 : flg &&& 16 ≠ 0
  · simp [h16, headerEval]
  · simp only [h16, ↓reduceIte, Option.bind_some]
    simpa [fieldFromSpec] using headerEval_afterComment (skip := skip)

theorem headerEval_afterExtra {flg skip : Nat} {bits : List Bool} :
    headerAfterExtra flg bits = headerEval (fieldFromSpec flg 13) flg skip bits := by
  simp only [headerAfterExtra, fieldFromSpec]
  have h13a : ¬ (13 ≤ 10 ∧ flg &&& 4 ≠ 0) := by omega
  simp only [h13a, ↓reduceIte, Spec.optional, Spec.flagName]
  by_cases h8 : flg &&& 8 ≠ 0
  · simp [h8, headerEval]
  · simp only [h8, ↓reduceIte, Option.bind_some]
    simpa [fieldFromSpec] using headerEval_afterName (skip := skip)

theorem headerEval_afterFixed {flg skip : Nat} {bits : List Bool} :
    headerAfterFixed flg bits = headerEval (fieldFromSpec flg 10) flg skip bits := by
  simp only [headerAfterFixed, fieldFromSpec]
  by_cases h4 : flg &&& 4 ≠ 0
  · simp [h4, Spec.optional, Spec.flagExtra, headerEval]
  · simp only [h4, and_false, ↓reduceIte, Spec.optional, Spec.flagExtra, Option.bind_some]
    simpa [fieldFromSpec] using headerEval_afterExtra (skip := skip)

/-- Pure one-byte step matching `Gzip.headerByte`. -/
def headerByteSpec (s flg skip x : UInt64) : Bool × UInt64 × UInt64 × UInt64 :=
  if s == 0 then (x == 31, 1, flg, skip)
  else if s == 1 then (x == 139, 2, flg, skip)
  else if s == 2 then (x == 8, 3, flg, skip)
  else if s == 3 then (x &&& 224 == 0, 4, x, skip)
  else if s < 9 then (true, s + 1, flg, skip)
  else if s == 9 then
    (true, UInt64.ofNat (fieldFromSpec flg.toNat 10), flg, skip)
  else if s == 10 then (true, 11, flg, x)
  else if s == 11 then
    let sk := skip % 256 + x % 256 * 256
    let ns := if sk == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 13) else 12
    (true, ns, flg, sk)
  else if s == 12 then
    let sk := skip -% 1
    let ns := if sk == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 13) else s
    (true, ns, flg, sk)
  else if s == 13 then
    let ns := if x == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 14) else s
    (true, ns, flg, skip)
  else if s == 14 then
    let ns := if x == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 15) else s
    (true, ns, flg, skip)
  else if s == 15 then (true, 16, flg, skip)
  else (true, 17, flg, skip)

/-- Postcondition of `Gzip.headerByte`. -/
def HeaderBytePost (s flg skip x : UInt64) (ok : Bool) (s' flg' skip' : UInt64) : Prop :=
  ValidHeaderState s flg skip → x.toNat < 256 →
    (ok, s', flg', skip') = headerByteSpec s flg skip x

theorem headerEval_short {s flg skip : Nat} {bits : List Bool}
    (hs : s < 17) (h12 : s = 12 → 0 < skip) (hlen : bits.length < 8) :
    headerEval s flg skip bits = none := by
  have hr0 : Spec.readBits 8 bits = none := (readBits_eq_none_iff 8 bits).mpr hlen
  have hb1 : Spec.readBytes 1 bits = none := by simp [Spec.readBytes, hr0]
  have hb2 : Spec.readBytes 2 bits = none := by simp [Spec.readBytes, hr0]
  have hb10 : Spec.readBytes 10 bits = none := by simp [Spec.readBytes, hr0]
  have hze : Spec.readZeroEnded (bits.length + 1) bits = none := by
    simp [Spec.readZeroEnded, hr0]
  have hef : Spec.readExtraField bits = none := by simp [Spec.readExtraField, hb2]
  have hhd : Spec.header bits = none := by simp [Spec.header, hb10]
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ (4 ≤ s ∧ s ≤ 9) ∨ s = 10 ∨
      s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 by omega) with
    rfl | rfl | rfl | rfl | ⟨h4, h9⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [headerEval, hhd]
  · simp [headerEval, headerFrom1, hr0]
  · simp [headerEval, headerFrom2, hr0]
  · simp [headerEval, headerFrom3, hr0]
  · rw [headerEval_4_9 h4 h9]
    have hk : 10 - s = (9 - s) + 1 := by omega
    rw [hk]
    simp [Spec.readBytes, hr0]
  · simp [headerEval, hef]
  · simp [headerEval, hr0]
  · have hpos := h12 rfl
    obtain ⟨m, rfl⟩ : ∃ m, skip = m + 1 := ⟨skip - 1, by omega⟩
    simp [headerEval, Spec.readBytes, hr0]
  · simp [headerEval, hze]
  · simp [headerEval, hze]
  · simp [headerEval, hb2]
  · simp [headerEval, hr0]

private theorem u64_sub1_eq {a : UInt64} (hpos : 0 < a.toNat) :
    (a - 1).toNat = a.toNat - 1 := by
  have hle : (1 : UInt64) ≤ a := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_one]
    omega)
  rw [UInt64.toNat_sub_of_le a 1 hle]
  rfl

private theorem headerEval_s0_unfold {flg skip : Nat} {bits : List Bool} {b0 : Spec.Taken Nat}
    (hb0 : Spec.readBits 8 bits = some b0) :
    headerEval 0 flg skip bits =
      if b0.value = 31 then headerFrom1 b0.rest else none := by
  simp only [headerEval, Spec.header, Option.bind_eq_bind]
  rw [show (10 : Nat) = 1 + 9 from rfl, readBytes_succ, hb0, Option.bind_some]
  cases h9 : Spec.readBytes 9 b0.rest with
  | none =>
    simp only [Option.bind_none, Option.map_none]
    split
    · simp only [headerFrom1, headerFrom2, headerFrom3, Option.bind_eq_bind]
      cases hb1 : Spec.readBits 8 b0.rest with
      | none => simp
      | some b1 =>
        simp only [Option.bind_some]
        split
        · cases hb2 : Spec.readBits 8 b1.rest with
          | none => simp
          | some b2 =>
            simp only [Option.bind_some]
            split
            · cases hb3 : Spec.readBits 8 b2.rest with
              | none => simp
              | some b3 =>
                simp only [Option.bind_some]
                split
                · cases h6 : Spec.readBytes 6 b3.rest with
                  | none => simp
                  | some rem =>
                    have h9' : Spec.readBytes 9 b0.rest = some
                        ⟨b1.value.toUInt8 :: b2.value.toUInt8 :: b3.value.toUInt8 :: rem.value,
                          rem.rest⟩ := by
                      rw [readBytes_succ (n := 8), hb1, Option.bind_some,
                        readBytes_succ (n := 7), hb2, Option.bind_some,
                        readBytes_succ (n := 6), hb3, Option.bind_some, h6]
                      rfl
                    rw [h9] at h9'
                    cases h9'
                · rfl
            · rfl
        · rfl
    · rfl
  | some rem9 =>
    have hlt0 := readBits_value_lt 8 bits hb0
    have e0 := toNat_u8_ofNat_lt hlt0
    rw [readBytes_succ (n := 8)] at h9
    cases hb1 : Spec.readBits 8 b0.rest with
    | none => simp [hb1] at h9
    | some b1 =>
      simp only [hb1, Option.bind_some] at h9
      rw [readBytes_succ (n := 7)] at h9
      cases hb2 : Spec.readBits 8 b1.rest with
      | none => simp [hb2] at h9
      | some b2 =>
        simp only [hb2, Option.bind_some] at h9
        rw [readBytes_succ (n := 6)] at h9
        cases hb3 : Spec.readBits 8 b2.rest with
        | none => simp [hb3] at h9
        | some b3 =>
          simp only [hb3, Option.bind_some] at h9
          cases h6 : Spec.readBytes 6 b3.rest with
          | none => simp [h6] at h9
          | some rem6 =>
            simp only [h6, Option.bind_some, Option.some.injEq] at h9
            subst h9
            have e1 := toNat_u8_ofNat_lt (readBits_value_lt 8 b0.rest hb1)
            have e2 := toNat_u8_ofNat_lt (readBits_value_lt 8 b1.rest hb2)
            have e3 := toNat_u8_ofNat_lt (readBits_value_lt 8 b2.rest hb3)
            have hu0 : b0.value.toUInt8 = 31 ↔ b0.value = 31 := by
              rw [← UInt8.toNat_inj, e0]
              rfl
            have hu1 : b1.value.toUInt8 = 139 ↔ b1.value = 139 := by
              rw [← UInt8.toNat_inj, e1]
              rfl
            have hu2 : b2.value.toUInt8 = 8 ↔ b2.value = 8 := by
              rw [← UInt8.toNat_inj, e2]
              rfl
            by_cases hc0 : b0.value = 31
            · by_cases hc1 : b1.value = 139
              · by_cases hc2 : b2.value = 8
                · by_cases hc3 : b3.value &&& Spec.flagsReserved = 0
                  · simp only [Option.bind_eq_bind, Option.bind_some, List.getD_cons_zero,
                      List.getD_cons_succ, e3, hc0, hc1, hc2, Spec.flagsReserved,
                      ↓reduceIte, headerFrom1, headerFrom2, headerFrom3, hb1, hb2, hb3, h6,
                      headerAfterFixed, headerAfterExtra, headerAfterName, headerAfterComment]
                    cases Spec.optional b3.value Spec.flagExtra
                        Spec.readExtraField rem6.rest with
                    | none => simp
                    | some e =>
                      simp only [Option.bind_some]
                      cases Spec.optional b3.value Spec.flagName
                          (fun b => Spec.readZeroEnded (b.length + 1) b) e.rest with
                      | none => simp
                      | some n =>
                        simp only [Option.bind_some]
                        cases Spec.optional b3.value Spec.flagComment
                            (fun b => Spec.readZeroEnded (b.length + 1) b) n.rest with
                        | none => simp
                        | some c =>
                          simp only [Option.bind_some]
                          cases Spec.optional b3.value Spec.flagHcrc
                              (Spec.readBytes 2) c.rest <;> simp
                  · rw [Spec.flagsReserved] at hc3
                    simp only [Option.bind_eq_bind, Option.bind_some, List.getD_cons_zero,
                      List.getD_cons_succ, e3, hc0, hc1, hc2, hc3,
                      Spec.flagsReserved, and_false, ↓reduceIte, Option.map_none,
                      headerFrom1, headerFrom2, headerFrom3, hb1, hb2, hb3]
                · simp [Option.bind_eq_bind, Option.bind_some,
                    hu2, hc0, hc1, hc2, headerFrom1, headerFrom2, hb1, hb2]
              · simp [Option.bind_eq_bind, Option.bind_some,
                  hu1, hc0, hc1, headerFrom1, hb1]
            · simp [Option.bind_some, hu0, hc0]

private theorem validHeaderState_of_fieldFrom {flg skip : UInt64} {k : Nat}
    (hfl : flg.toNat < 256) (hsl : skip.toNat < 65536) (hres : flg.toNat &&& 224 = 0) :
    ValidHeaderState (UInt64.ofNat (fieldFromSpec flg.toNat k)) flg skip := by
  have hb := fieldFromSpec_bounds flg.toNat k
  have hu := fieldFromSpec_toNat flg.toNat k
  refine ⟨by omega, hfl, hsl, fun _ => hres, ?_, ?_⟩
  · intro h11
    rw [hu] at h11
    exact absurd h11 hb.2.1
  · intro h12
    rw [hu] at h12
    exact absurd h12 hb.2.2

theorem headerStep_sound {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {c' : Window c.lo c.hi} {b' : BitBuf} {s flg skip x s' flg' skip' : UInt64} {ok : Bool}
    (hv : ValidHeaderState s flg skip) (hlt : s.toNat < 17)
    (ht : TookAt d c b 8 x.toNat c' b') (hx : x.toNat < 256)
    (hbp : HeaderBytePost s flg skip x ok s' flg' skip') (hw : b.Wf) (hbok : b.ok = true) :
    (b'.ok = true ∧ ok = true →
      ValidHeaderState s' flg' skip' ∧
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat (BitBuf.stream (Window.rest d c) b ++ more) =
        headerEval s'.toNat flg'.toNat skip'.toNat
          (BitBuf.stream (Window.rest d c') b' ++ more)) ∧
    (b'.ok = true → ok = false →
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat
          (BitBuf.stream (Window.rest d c) b ++ more) = none) ∧
    (b'.ok = false →
      (BitBuf.stream (Window.rest d c) b).length < 8 ∧
      headerEval s.toNat flg.toNat skip.toNat (BitBuf.stream (Window.rest d c) b) = none) := by
  have heq := hbp hv hx
  unfold headerByteSpec at heq
  have h1 : ∀ more : List Bool,
      8 ≤ (BitBuf.stream (Window.rest d c) b).length →
      Spec.readBits 8 (BitBuf.stream (Window.rest d c) b ++ more) =
        some ⟨x.toNat, BitBuf.stream (Window.rest d c') b' ++ more⟩ :=
    fun more hge => readBits_append 8 (readBits_of_tookAt hw hx ht hge)
  have hshort_ok : b'.ok = true → 8 ≤ (BitBuf.stream (Window.rest d c) b).length :=
    (tookAt_ok_iff_le hw hbok ht).mp
  have hshort_bad : b'.ok = false → (BitBuf.stream (Window.rest d c) b).length < 8 := by
    intro hb'f
    by_cases hge : 8 ≤ (BitBuf.stream (Window.rest d c) b).length
    · exfalso
      have hb't := (tookAt_ok_iff_le hw hbok ht).mpr hge
      rw [hb'f] at hb't
      cases hb't
    · exact Nat.lt_of_not_ge hge
  have hfl := hv.flgLt
  have hsl := hv.skipLt
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hb'ok, hok⟩
    have h8 := hshort_ok hb'ok
    have s_cases : s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 ∨
        (4 ≤ s.toNat ∧ s.toNat < 9) ∨ s.toNat = 9 ∨ s.toNat = 10 ∨
        s.toNat = 11 ∨ s.toNat = 12 ∨ s.toNat = 13 ∨ s.toNat = 14 ∨
        s.toNat = 15 ∨ s.toNat = 16 := by omega
    rcases s_cases with hs0 | hs1 | hs2 | hs3 | ⟨hs4, hs9⟩ | hs9 | hs10 | hs11 | hs12 | hs13 |
        hs14 | hs15 | hs16
    · have hs : s = 0 := UInt64.toNat_inj.mp (by simpa using hs0)
      simp [hs] at heq
      rcases heq with ⟨hx31, hs', hflg', hskip'⟩
      have hxval : x.toNat = 31 := by simpa [← UInt64.toNat_inj, hok] using hx31
      refine ⟨⟨hs' ▸ (by decide : (1 : UInt64).toNat ≤ 17), hflg' ▸ hfl, hskip' ▸ hsl,
        fun h4 => by simp [hs'] at h4, fun h11 => by simp [hs'] at h11,
        fun h12 => by simp [hs'] at h12⟩, fun more => ?_⟩
      rw [hs0, hs', hflg', hskip', headerEval_s0_unfold (h1 more h8)]
      simp [hxval]
      rfl
    · have hs : s = 1 := UInt64.toNat_inj.mp (by simpa using hs1)
      simp [hs] at heq
      rcases heq with ⟨hx139, hs', hflg', hskip'⟩
      have hxval : x.toNat = 139 := by simpa [← UInt64.toNat_inj, hok] using hx139
      refine ⟨⟨hs' ▸ (by decide : (2 : UInt64).toNat ≤ 17), hflg' ▸ hfl, hskip' ▸ hsl,
        fun h4 => by simp [hs'] at h4, fun h11 => by simp [hs'] at h11,
        fun h12 => by simp [hs'] at h12⟩, fun more => ?_⟩
      simp [hs1, hs', headerEval, headerFrom1, h1 more h8, hxval]
    · have hs : s = 2 := UInt64.toNat_inj.mp (by simpa using hs2)
      simp [hs] at heq
      rcases heq with ⟨hx8, hs', hflg', hskip'⟩
      have hxval : x.toNat = 8 := by simpa [← UInt64.toNat_inj, hok] using hx8
      refine ⟨⟨hs' ▸ (by decide : (3 : UInt64).toNat ≤ 17), hflg' ▸ hfl, hskip' ▸ hsl,
        fun h4 => by simp [hs'] at h4, fun h11 => by simp [hs'] at h11,
        fun h12 => by simp [hs'] at h12⟩, fun more => ?_⟩
      simp [hs2, hs', headerEval, headerFrom2, h1 more h8, hxval]
    · have hs : s = 3 := UInt64.toNat_inj.mp (by simpa using hs3)
      simp [hs] at heq
      rcases heq with ⟨hx224, hs', hflg', hskip'⟩
      have hzero : x.toNat &&& 224 = 0 := by
        have hx0 : x &&& 224 = 0 := by simpa [hok] using hx224
        simpa [UInt64.toNat_and] using congrArg UInt64.toNat hx0
      refine ⟨⟨hs' ▸ (by decide : (4 : UInt64).toNat ≤ 17), hflg' ▸ hx, hskip' ▸ hsl,
        fun _ => hflg' ▸ hzero, fun h11 => by simp [hs'] at h11,
        fun h12 => by simp [hs'] at h12⟩, fun more => ?_⟩
      simp [hs3, hs', hflg', headerEval, headerFrom3, h1 more h8, Spec.flagsReserved, hzero]
    · have hneq : s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 3 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> simp [e] at hs4
      have hs_lt : s < 9 := UInt64.lt_iff_toNat_lt.mpr hs9
      simp only [beq_iff_eq, hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2, hs_lt, ↓reduceIte,
        Prod.mk.injEq] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      have hsadd : (s + 1).toNat = s.toNat + 1 := by
        rw [UInt64.toNat_add]
        simp only [UInt64.toNat_one]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨(by
          rw [hs', hsadd]
          exact Nat.le_trans (Nat.succ_le_of_lt hs9) (by omega)),
        hflg' ▸ hfl, hskip' ▸ hsl, fun _ => hflg' ▸ hv.reserved hs4,
        fun h11 => by
          rw [hs', hsadd] at h11
          omega,
        fun h12 => by
          rw [hs', hsadd] at h12
          omega⟩, fun more => ?_⟩
      have hk : 10 - s.toNat = (10 - (s.toNat + 1)) + 1 := by omega
      rw [headerEval_4_9 hs4 (by omega), hs', hsadd, hflg',
        headerEval_4_9 (by omega) (by omega), hk, readBytes_succ, h1 more h8, Option.bind_some]
      simp only
      cases Spec.readBytes (10 - (s.toNat + 1))
          (BitBuf.stream (Window.rest d c') b' ++ more) <;> rfl
    · have hs : s = 9 := UInt64.toNat_inj.mp (by simpa using hs9)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      have hu := fieldFromSpec_toNat flg.toNat 10
      refine ⟨by
        rw [hs', hflg', hskip']
        exact validHeaderState_of_fieldFrom hfl hsl (hv.reserved (by omega)), fun more => ?_⟩
      rw [hs9, hs', hflg', hu, headerEval_4_9 (by decide) (by decide)]
      rw [show 10 - 9 = 1 from rfl, readBytes_succ, h1 more h8, Option.bind_some]
      simp only [Spec.readBytes, Option.bind_some]
      exact headerEval_afterFixed
    · have hs : s = 10 := UInt64.toNat_inj.mp (by simpa using hs10)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      refine ⟨⟨hs' ▸ (by decide : (11 : UInt64).toNat ≤ 17), hflg' ▸ hfl,
        hskip' ▸ (by omega : x.toNat < 65536), fun _ => hflg' ▸ hv.reserved (by omega),
        fun _ => hskip' ▸ hx, fun h12 => by simp [hs'] at h12⟩, fun more => ?_⟩
      rw [hs10, hs', hflg', hskip']
      simp only [headerEval, UInt64.toNat_ofNat, Spec.readExtraField, Option.bind_eq_bind,
        List.getD_eq_getElem?_getD]
      rw [show (2 : Nat) = 1 + 1 from rfl, readBytes_succ, h1 more h8, Option.bind_some,
        readBytes_succ]
      cases h1b : Spec.readBits 8 (BitBuf.stream (Window.rest d c') b' ++ more) with
      | none => simp [Spec.readBytes]
      | some b1 =>
        have hlt1 := readBits_value_lt 8 _ h1b
        simp only [Spec.readBytes, Option.bind_some,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          toNat_u8_ofNat_lt hx, toNat_u8_ofNat_lt hlt1, Nat.mod_eq_of_lt hx,
          Nat.mul_comm 256 b1.value]
        cases Spec.readBytes (x.toNat + b1.value * 256) b1.rest <;> rfl
    · have hs : s = 11 := UInt64.toNat_inj.mp (by simpa using hs11)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      have hsk11 := hv.skip11 hs11
      have hskv : (skip % 256 + x % 256 * 256).toNat = skip.toNat % 256 + x.toNat * 256 := by
        have h256 : (256 : UInt64).toNat = 256 := by decide
        rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_mod, h256,
          Nat.mod_eq_of_lt (by omega : x.toNat < 256),
          Nat.mod_eq_of_lt (by omega : x.toNat * 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : skip.toNat % 256 + x.toNat * 256 < 2 ^ 64)]
      have hsk : skip % 256 + x % 256 * 256 =
          UInt64.ofNat (skip.toNat % 256 + x.toNat * 256) := by
        apply UInt64.toNat_inj.mp
        rw [hskv]
        simp [Nat.mod_eq_of_lt (by omega : skip.toNat % 256 + x.toNat * 256 < 2 ^ 64)]
      by_cases hz : skip.toNat % 256 + x.toNat * 256 = 0
      · have hzero : skip % 256 + x % 256 * 256 = 0 :=
          UInt64.toNat_inj.mp (hskv.trans hz)
        have hu := fieldFromSpec_toNat flg.toNat 13
        refine ⟨?_, fun more => ?_⟩
        · rw [hs', hflg', hskip', hzero]
          simpa [hzero] using
            validHeaderState_of_fieldFrom hfl (by decide : (0 : UInt64).toNat < 65536)
              (hv.reserved (by omega))
        · rw [hs11, hs', hflg', hzero]
          simp only [↓reduceIte, hu, headerEval, Option.bind_eq_bind, h1 more h8,
            Option.bind_some, hz, Spec.readBytes]
          exact headerEval_afterExtra
      · have hnz : skip % 256 + x % 256 * 256 ≠ 0 := fun e => hz (by
          rw [← hskv, e]
          rfl)
        refine ⟨⟨by
          rw [hs']
          simp [hnz], hflg' ▸ hfl,
          by
            rw [hskip']
            omega,
          fun _ => hflg' ▸ hv.reserved (by omega),
          fun h11' => by
            rw [hs'] at h11'
            simp [hnz] at h11',
          ?_⟩, fun more => ?_⟩
        · intro _
          rw [hskip', hskv]
          omega
        · rw [hs11, hs', hflg', hskip']
          simp only [hnz, ↓reduceIte, headerEval, Option.bind_eq_bind, h1 more h8,
            Option.bind_some, hskv]
          rfl
    · have hs : s = 12 := UInt64.toNat_inj.mp (by simpa using hs12)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      have hpos := hv.skip12 hs12
      have hsub : (skip - 1).toNat = skip.toNat - 1 := u64_sub1_eq hpos
      by_cases h1sk : skip.toNat = 1
      · have hzero : skip - 1 = 0 := UInt64.toNat_inj.mp (by
          rw [hsub, h1sk]
          rfl)
        have hu := fieldFromSpec_toNat flg.toNat 13
        refine ⟨?_, fun more => ?_⟩
        · rw [hs', hflg', hskip', hzero]
          simpa [hzero] using
            validHeaderState_of_fieldFrom hfl (by decide : (0 : UInt64).toNat < 65536)
              (hv.reserved (by omega))
        · rw [hs12, hs', hflg', hzero]
          simp only [↓reduceIte, hu, headerEval, h1sk, Spec.readBytes,
            Option.bind_eq_bind, h1 more h8, Option.bind_some]
          exact headerEval_afterExtra
      · have hnz : skip - 1 ≠ 0 := fun e => h1sk (by
          have := congrArg UInt64.toNat e
          rw [hsub] at this
          simp only [UInt64.toNat_zero] at this
          omega)
        have hk : skip.toNat = (skip.toNat - 1) + 1 := by omega
        refine ⟨⟨by
          rw [hs']
          simp [hnz], hflg' ▸ hfl,
          by
            rw [hskip', hsub]
            omega,
          fun _ => hflg' ▸ hv.reserved (by omega),
          fun h11' => by
            rw [hs'] at h11'
            simp [hnz] at h11',
          ?_⟩, fun more => ?_⟩
        · intro _
          rw [hskip', hsub]
          omega
        · rw [hs12, hs', hflg', hskip']
          simp only [hnz, ↓reduceIte, show (12 : UInt64).toNat = 12 from rfl, headerEval, hsub]
          rw [hk, readBytes_succ]
          simp only [h1 more h8, Option.bind_some]
          simp only [Nat.add_sub_cancel]
          cases Spec.readBytes (skip.toNat - 1)
              (BitBuf.stream (Window.rest d c') b' ++ more) <;> rfl
    · have hs : s = 13 := UInt64.toNat_inj.mp (by simpa using hs13)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      by_cases hx0 : x = 0
      · have hu := fieldFromSpec_toNat flg.toNat 14
        refine ⟨?_, fun more => ?_⟩
        · rw [hs', hflg', hskip']
          simpa [hx0] using validHeaderState_of_fieldFrom hfl hsl (hv.reserved (by omega))
        · have hxn : x.toNat = 0 := by simp [hx0]
          rw [hs13, hs', hflg']
          simp only [hx0, ↓reduceIte, hu, headerEval, Option.bind_eq_bind]
          rw [Spec.readZeroEnded.eq_2]
          simp only [Option.bind_eq_bind, h1 more h8, Option.bind_some, hxn, ↓reduceIte]
          exact headerEval_afterName
      · have hxn : x.toNat ≠ 0 := fun e => hx0 (UInt64.toNat_inj.mp e)
        refine ⟨⟨by
          rw [hs']
          simp [hx0], hflg' ▸ hfl, hskip' ▸ hsl,
          fun _ => hflg' ▸ hv.reserved (by omega),
          fun h11' => by
            rw [hs'] at h11'
            simp [hx0] at h11',
          fun h12' => by
            rw [hs'] at h12'
            simp [hx0] at h12'⟩,
          fun more => ?_⟩
        rw [hs13, hs', hflg']
        simp only [hx0, ↓reduceIte, show (13 : UInt64).toNat = 13 from rfl, headerEval]
        rw [Spec.readZeroEnded.eq_2]
        simp only [Option.bind_eq_bind, h1 more h8, Option.bind_some, hxn, ↓reduceIte]
        have hlr := readBits_rest_length 8 _ (h1 more h8)
        dsimp only at hlr
        rw [readZeroEnded_fuel_eq (by omega)]
        cases Spec.readZeroEnded
            ((BitBuf.stream (Window.rest d c') b' ++ more).length + 1)
            (BitBuf.stream (Window.rest d c') b' ++ more) <;> rfl
    · have hs : s = 14 := UInt64.toNat_inj.mp (by simpa using hs14)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      by_cases hx0 : x = 0
      · have hu := fieldFromSpec_toNat flg.toNat 15
        refine ⟨?_, fun more => ?_⟩
        · rw [hs', hflg', hskip']
          simpa [hx0] using validHeaderState_of_fieldFrom hfl hsl (hv.reserved (by omega))
        · have hxn : x.toNat = 0 := by simp [hx0]
          rw [hs14, hs', hflg']
          simp only [hx0, ↓reduceIte, hu, headerEval, Option.bind_eq_bind]
          rw [Spec.readZeroEnded.eq_2]
          simp only [Option.bind_eq_bind, h1 more h8, Option.bind_some, hxn, ↓reduceIte]
          exact headerEval_afterComment
      · have hxn : x.toNat ≠ 0 := fun e => hx0 (UInt64.toNat_inj.mp e)
        refine ⟨⟨by
          rw [hs']
          simp [hx0], hflg' ▸ hfl, hskip' ▸ hsl,
          fun _ => hflg' ▸ hv.reserved (by omega),
          fun h11' => by
            rw [hs'] at h11'
            simp [hx0] at h11',
          fun h12' => by
            rw [hs'] at h12'
            simp [hx0] at h12'⟩,
          fun more => ?_⟩
        rw [hs14, hs', hflg']
        simp only [hx0, ↓reduceIte, show (14 : UInt64).toNat = 14 from rfl, headerEval]
        rw [Spec.readZeroEnded.eq_2]
        simp only [Option.bind_eq_bind, h1 more h8, Option.bind_some, hxn, ↓reduceIte]
        have hlr := readBits_rest_length 8 _ (h1 more h8)
        dsimp only at hlr
        rw [readZeroEnded_fuel_eq (by omega)]
        cases Spec.readZeroEnded
            ((BitBuf.stream (Window.rest d c') b' ++ more).length + 1)
            (BitBuf.stream (Window.rest d c') b' ++ more) <;> rfl
    · have hs : s = 15 := UInt64.toNat_inj.mp (by simpa using hs15)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      refine ⟨⟨hs' ▸ (by decide : (16 : UInt64).toNat ≤ 17), hflg' ▸ hfl, hskip' ▸ hsl,
        fun _ => hflg' ▸ hv.reserved (by omega), fun h11 => by simp [hs'] at h11,
        fun h12 => by simp [hs'] at h12⟩, fun more => ?_⟩
      rw [hs15, hs']
      simp only [headerEval, show (16 : UInt64).toNat = 16 from rfl,
        show (2 : Nat) = 1 + 1 from rfl, readBytes_succ, h1 more h8, Option.bind_some]
      cases Spec.readBits 8 (BitBuf.stream (Window.rest d c') b' ++ more) <;>
        simp [Spec.readBytes]
    · have hs : s = 16 := UInt64.toNat_inj.mp (by simpa using hs16)
      simp [hs] at heq
      rcases heq with ⟨_, hs', hflg', hskip'⟩
      refine ⟨⟨hs' ▸ (by decide : (17 : UInt64).toNat ≤ 17), hflg' ▸ hfl, hskip' ▸ hsl,
        fun _ => hflg' ▸ hv.reserved (by omega), fun h11 => by simp [hs'] at h11,
        fun h12 => by simp [hs'] at h12⟩, fun more => ?_⟩
      simp [hs16, hs', headerEval, h1 more h8]
  · intro hb'ok hbad more
    have h8 := hshort_ok hb'ok
    have hlt4 : s.toNat ≤ 3 := by
      by_cases hle3 : s.toNat ≤ 3
      · exact hle3
      · exfalso
        have hn0 : s ≠ 0 := fun e => by simp [e] at hle3
        have hn1 : s ≠ 1 := fun e => by simp [e] at hle3
        have hn2 : s ≠ 2 := fun e => by simp [e] at hle3
        have hn3 : s ≠ 3 := fun e => by simp [e] at hle3
        simp only [hn0, hn1, hn2, hn3, beq_iff_eq, ↓reduceIte] at heq
        have hf := congrArg Prod.fst heq
        simp only [hbad] at hf
        repeat
          first
          | cases hf
          | split at hf
    rcases (show s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 by omega) with
        hs0 | hs1 | hs2 | hs3
    · have hs : s = 0 := UInt64.toNat_inj.mp (by simpa using hs0)
      simp [hs] at heq
      have hne : x.toNat ≠ 31 := by
        intro e
        have hx31 : x = 31 := UInt64.toNat_inj.mp (by simpa using e)
        simp [hx31, hbad] at heq
      rw [hs0, headerEval_s0_unfold (h1 more h8)]
      simp [hne]
    · have hs : s = 1 := UInt64.toNat_inj.mp (by simpa using hs1)
      simp [hs] at heq
      have hne : x.toNat ≠ 139 := by
        intro e
        have hx139 : x = 139 := UInt64.toNat_inj.mp (by simpa using e)
        simp [hx139, hbad] at heq
      simp [hs1, headerEval, headerFrom1, h1 more h8, hne]
    · have hs : s = 2 := UInt64.toNat_inj.mp (by simpa using hs2)
      simp [hs] at heq
      have hne : x.toNat ≠ 8 := by
        intro e
        have hx8 : x = 8 := UInt64.toNat_inj.mp (by simpa using e)
        simp [hx8, hbad] at heq
      simp [hs2, headerEval, headerFrom2, h1 more h8, hne]
    · have hs : s = 3 := UInt64.toNat_inj.mp (by simpa using hs3)
      simp [hs] at heq
      have hnz : x.toNat &&& Spec.flagsReserved ≠ 0 := by
        intro e
        have hx0 : x &&& 224 = 0 := UInt64.toNat_inj.mp (by
          simpa [UInt64.toNat_and, Spec.flagsReserved] using e)
        simp [hx0, hbad] at heq
      simp [hs3, headerEval, headerFrom3, h1 more h8, hnz]
  · intro hb'f
    have hlt8 := hshort_bad hb'f
    exact ⟨hlt8, headerEval_short hlt hv.skip12 hlt8⟩

/-! ## Multi-member evaluation and `readMember` loop invariant -/

/-- Full remaining bit stream buffered across `src[inPos ..< inLen)` and `z.bits`. -/
def unseenBits (src : Arr UInt8 65536) (st : GzSnap) : List Bool :=
  BitBuf.stream (inBufSlice src st.inPos.toNat st.inLen.toNat) st.z.bits

/-- Evaluate a single member's remaining bits from a valid `GzSnap` and `Phase` state. -/
def evalFromState (st : GzSnap) (p : Phase) (bits : List Bool) :
    Option (Spec.Taken (List UInt8)) :=
  if st.phase = gPhaseHeader then do
    let hrest ← headerEval st.headState.toNat st.headFlg.toNat st.headSkip.toNat bits
    let dec ← Phase.eval (.header []) hrest
    let tr ← Spec.readBytes 8 (Spec.align dec.rest)
    if Spec.le32 tr.value = Spec.crc32 dec.out ∧
        Spec.le32 (tr.value.drop 4) = dec.out.length % 2 ^ 32 then
      some ⟨dec.out, tr.rest⟩
    else none
  else if st.phase = gPhaseData then do
    let dec ← Phase.eval p bits
    let tr ← Spec.readBytes 8 (Spec.align dec.rest)
    if Spec.le32 tr.value = Spec.crc32 dec.out ∧
        Spec.le32 (tr.value.drop 4) = dec.out.length % 2 ^ 32 then
      some ⟨dec.out, tr.rest⟩
    else none
  else if st.phase = gPhaseTrailer then do
    let tr ← Spec.readBytes 8 (Spec.align bits)
    if Spec.le32 tr.value = Spec.crc32 p.hist ∧
        Spec.le32 (tr.value.drop 4) = p.hist.length % 2 ^ 32 then
      some ⟨p.hist, tr.rest⟩
    else none
  else if st.phase = gPhaseCheck then
    if st.wantCrc.toNat = Spec.crc32 p.hist ∧
        st.wantSize.toNat = p.hist.length % 2 ^ 32 then
      some ⟨p.hist, bits⟩
    else none
  else none

theorem evalFromState_init {st : GzSnap} {bits : List Bool}
    (hp : st.phase = gPhaseHeader) (h0 : st.headState = 0) :
    evalFromState st (.header []) bits = Spec.member bits := by
  simp only [evalFromState, hp, ↓reduceIte, h0, UInt64.toNat_zero, headerEval,
    Option.bind_eq_bind, Spec.member, Phase.eval, Spec.inflate]
  cases Spec.header bits <;> simp

theorem evalFromState_append {st : GzSnap} {p : Phase} {bits more : List Bool}
    {m : Spec.Taken (List UInt8)} (hm : more.length % 8 = 0) (_hne : st.phase ≠ gPhaseError)
    (he : evalFromState st p bits = some m) :
    evalFromState st p (bits ++ more) = some ⟨m.value, m.rest ++ more⟩ := by
  have hd0 : gPhaseData ≠ gPhaseHeader := by decide
  have ht0 : gPhaseTrailer ≠ gPhaseHeader := by decide
  have ht1 : gPhaseTrailer ≠ gPhaseData := by decide
  have hc0 : gPhaseCheck ≠ gPhaseHeader := by decide
  have hc1 : gPhaseCheck ≠ gPhaseData := by decide
  have hc2 : gPhaseCheck ≠ gPhaseTrailer := by decide
  unfold evalFromState at he ⊢
  split at he <;> rename_i h0
  · simp only [h0, ↓reduceIte, Option.bind_eq_bind] at he ⊢
    cases hh : headerEval st.headState.toNat st.headFlg.toNat st.headSkip.toNat bits with
    | none => simp [hh] at he
    | some hrest =>
      simp only [hh, Option.bind_some] at he
      rw [headerEval_append hh, Option.bind_some]
      cases hd : Phase.eval (.header []) hrest with
      | none => simp [hd] at he
      | some dec =>
        simp only [hd, Option.bind_some] at he
        rw [Phase.eval_append hm hd, Option.bind_some]
        cases ht : Spec.readBytes 8 (Spec.align dec.rest) with
        | none => simp [ht] at he
        | some tr =>
          simp only [ht, Option.bind_some] at he
          rw [align_append hm, readBytes_append 8 ht, Option.bind_some]
          split at he <;> rename_i hchk
          · cases he
            simp [hchk]
          · cases he
  · split at he <;> rename_i h1
    · simp only [h1, hd0, ↓reduceIte, Option.bind_eq_bind] at he ⊢
      cases hd : Phase.eval p bits with
      | none => simp [hd] at he
      | some dec =>
        simp only [hd, Option.bind_some] at he
        rw [Phase.eval_append hm hd, Option.bind_some]
        cases ht : Spec.readBytes 8 (Spec.align dec.rest) with
        | none => simp [ht] at he
        | some tr =>
          simp only [ht, Option.bind_some] at he
          rw [align_append hm, readBytes_append 8 ht, Option.bind_some]
          split at he <;> rename_i hchk
          · cases he
            simp [hchk]
          · cases he
    · split at he <;> rename_i h2
      · simp only [h2, ht0, ht1, ↓reduceIte, Option.bind_eq_bind] at he ⊢
        cases ht : Spec.readBytes 8 (Spec.align bits) with
        | none => simp [ht] at he
        | some tr =>
          simp only [ht, Option.bind_some] at he
          rw [align_append hm, readBytes_append 8 ht, Option.bind_some]
          split at he <;> rename_i hchk
          · cases he
            simp [hchk]
          · cases he
      · split at he <;> rename_i h3
        · simp only [h3, hc0, hc1, hc2, ↓reduceIte] at he ⊢
          split at he <;> rename_i hchk
          · cases he
            simp [hchk]
          · cases he
        · cases he

/-- Continuation of `Spec.gunzip` after completed output `prefixOut`, from snapshot `st`. -/
def tailGunzip (prefixOut : List UInt8) (st : GzSnap) (p : Phase) (bits : List Bool) :
    Option (List UInt8) :=
  if st.phase = gPhaseHeader ∧ st.headState.toNat = 0 ∧ bits = [] then
    some prefixOut
  else do
    let m ← evalFromState st p bits
    Spec.members (m.rest.length + 1) m.rest (prefixOut ++ m.value)

theorem tailGunzip_init (prefixOut : List UInt8) {st : GzSnap} (bits : List Bool)
    (hp : st.phase = gPhaseHeader) (h0 : st.headState = 0) :
    tailGunzip prefixOut st (.header []) bits = Spec.members (bits.length + 1) bits prefixOut := by
  by_cases hb : bits = []
  · subst hb
    simp [tailGunzip, hp, h0, Spec.members]
  · simp only [tailGunzip, hp, h0, UInt64.toNat_zero, hb, and_false, ↓reduceIte,
      Option.bind_eq_bind, evalFromState_init hp h0]
    exact (members_unfold_ne hb).symm

theorem tailGunzip_of_eval_none {prefixOut : List UInt8} {st : GzSnap} {p : Phase}
    {bits : List Bool}
    (hne : bits ≠ [] ∨ st.phase ≠ gPhaseHeader ∨ st.headState.toNat ≠ 0)
    (hnone : evalFromState st p bits = none) :
    tailGunzip prefixOut st p bits = none := by
  have hcond : ¬ (st.phase = gPhaseHeader ∧ st.headState.toNat = 0 ∧ bits = []) := by
    rintro ⟨hp, hs, rfl⟩
    rcases hne with h | h | h
    · exact h rfl
    · exact h hp
    · exact h hs
  simp [tailGunzip, hcond, hnone]

theorem tailGunzip_of_eval_eq {prefixOut : List UInt8} {st1 st2 : GzSnap} {p1 p2 : Phase}
    {b1 b2 : List Bool}
    (h1 : b1 ≠ [] ∨ st1.phase ≠ gPhaseHeader ∨ st1.headState.toNat ≠ 0)
    (h2 : b2 ≠ [] ∨ st2.phase ≠ gPhaseHeader ∨ st2.headState.toNat ≠ 0)
    (heq : evalFromState st1 p1 b1 = evalFromState st2 p2 b2) :
    tailGunzip prefixOut st1 p1 b1 = tailGunzip prefixOut st2 p2 b2 := by
  have hc1 : ¬ (st1.phase = gPhaseHeader ∧ st1.headState.toNat = 0 ∧ b1 = []) := by
    rintro ⟨a, b, rfl⟩
    rcases h1 with h | h | h
    · exact h rfl
    · exact h a
    · exact h b
  have hc2 : ¬ (st2.phase = gPhaseHeader ∧ st2.headState.toNat = 0 ∧ b2 = []) := by
    rintro ⟨a, b, rfl⟩
    rcases h2 with h | h | h
    · exact h rfl
    · exact h a
    · exact h b
  simp only [tailGunzip, hc1, hc2, ↓reduceIte, heq]

theorem tailGunzip_finish_empty {prefixOut : List UInt8} {st : GzSnap} {p : Phase}
    (hp : st.phase = gPhaseCheck)
    (hcrc : st.wantCrc.toNat = Spec.crc32 p.hist)
    (hsz : st.wantSize.toNat = p.hist.length % 2 ^ 32) :
    tailGunzip prefixOut st p [] = some (prefixOut ++ p.hist) := by
  have h0 : gPhaseCheck ≠ gPhaseHeader := by decide
  have h1 : gPhaseCheck ≠ gPhaseData := by decide
  have h2 : gPhaseCheck ≠ gPhaseTrailer := by decide
  simp [tailGunzip, evalFromState, hp, h0, h1, h2, hcrc, hsz, Spec.members]

theorem tailGunzip_finish_next {prefixOut : List UInt8} {st stNext : GzSnap} {p : Phase}
    {bits : List Bool} (hp : st.phase = gPhaseCheck)
    (hcrc : st.wantCrc.toNat = Spec.crc32 p.hist)
    (hsz : st.wantSize.toNat = p.hist.length % 2 ^ 32)
    (hn : stNext.phase = gPhaseHeader) (h0 : stNext.headState = 0) (_hb : bits ≠ []) :
    tailGunzip prefixOut st p bits =
      tailGunzip (prefixOut ++ p.hist) stNext (.header []) bits := by
  have hc0 : gPhaseCheck ≠ gPhaseHeader := by decide
  have hc1 : gPhaseCheck ≠ gPhaseData := by decide
  have hc2 : gPhaseCheck ≠ gPhaseTrailer := by decide
  rw [tailGunzip_init (prefixOut ++ p.hist) bits hn h0]
  simp [tailGunzip, evalFromState, hp, hc0, hc1, hc2, hcrc, hsz]

/-- State invariant connecting snapshot `st` and window `win` to abstract `Phase` `p`. -/
def MemberStateInv (st : GzSnap) (win : Arr UInt8 98304) (p : Phase) : Prop :=
  st.phase.toNat ≤ 4 ∧
  if st.phase = gPhaseHeader then
    ValidHeaderState st.headState st.headFlg st.headSkip ∧ st.headState.toNat < 17 ∧
      st.z.block = ⟨modeHeader, false, 0⟩ ∧ CodesInv st.z.codes ∧
      st.outPos.toNat = 0 ∧ p = .header [] ∧ WindowMatches [] 0 win ∧
      st.z.bits.Wf ∧ st.z.bits.ok = true
  else if st.phase = gPhaseData then
    st.z.block.mode ≠ modeEnd ∧ st.z.block.mode ≠ modeError ∧ p ≠ .error ∧
      (∀ h, p ≠ .done h) ∧ StateInv st.z.bits st.z.block st.z.codes win st.outPos.toNat p
  else if st.phase = gPhaseTrailer then
    ∃ hist, p = .done hist ∧
      StateInv st.z.bits st.z.block st.z.codes win st.outPos.toNat (.done hist)
  else if st.phase = gPhaseCheck then
    ∃ hist, p = .done hist ∧
      StateInv st.z.bits st.z.block st.z.codes win st.outPos.toNat (.done hist) ∧
      st.z.bits.count.toNat % 8 = 0 ∧ st.wantCrc.toNat < 2 ^ 32 ∧ st.wantSize.toNat < 2 ^ 32
  else
    st.phase = gPhaseError ∧ st.z.bits.Wf ∧ CodesInv st.z.codes

theorem memberStateInv_wf {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (h : MemberStateInv st win p) : st.z.bits.Wf := by
  rcases h with ⟨_, h⟩
  split at h
  · obtain ⟨_, _, _, _, _, _, _, hwf, _⟩ := h
    exact hwf
  · split at h
    · obtain ⟨_, _, _, _, hsi⟩ := h
      exact hsi.wf
    · split at h
      · obtain ⟨_, _, hs⟩ := h
        exact hs.wf
      · split at h
        · obtain ⟨_, _, hs, _⟩ := h
          exact hs.wf
        · exact h.2.1

theorem memberStateInv_bits_ok {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (h : MemberStateInv st win p) (hle : st.phase.toNat ≤ 3) : st.z.bits.ok = true := by
  rcases h with ⟨_, h⟩
  split at h
  · obtain ⟨_, _, _, _, _, _, _, _, hok⟩ := h
    exact hok
  · split at h
    · obtain ⟨_, _, _, _, hsi⟩ := h
      cases hsi <;> simp_all
    · split at h
      · obtain ⟨_, _, hs⟩ := h
        cases hs
        assumption
      · split at h
        · obtain ⟨_, _, hs, _⟩ := h
          cases hs
          assumption
        · exfalso
          have h4 : st.phase = gPhaseError := h.1
          rw [h4] at hle
          simp [gPhaseError] at hle

theorem memberStateInv_window {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (h : MemberStateInv st win p) (hne : st.phase ≠ gPhaseError) :
    WindowMatches p.hist st.outPos.toNat win := by
  rcases h with ⟨_, h⟩
  split at h
  · obtain ⟨_, _, _, _, hout, hp, hw, _⟩ := h
    rw [hp, hout]
    exact hw
  · split at h
    · obtain ⟨_, _, hpne, _, hsi⟩ := h
      cases hsi with
      | header _ _ _ _ _ hw => simpa [Phase.hist] using hw
      | stored _ _ _ _ _ _ _ hw => simpa [Phase.hist] using hw
      | codes _ _ _ _ _ _ _ hw => simpa [Phase.hist] using hw
      | done _ _ _ _ _ hw => simpa [Phase.hist] using hw
      | error => exact absurd rfl hpne
    · split at h
      · obtain ⟨_, hp, hs⟩ := h
        cases hs with
        | done _ _ _ _ _ hw => simpa [hp, Phase.hist] using hw
      · split at h
        · obtain ⟨_, hp, hs, _⟩ := h
          cases hs with
          | done _ _ _ _ _ hw => simpa [hp, Phase.hist] using hw
        · exact absurd h.1 hne

private theorem memberStateInv_ne_error_of_phase {st : GzSnap} {win : Arr UInt8 98304}
    {p : Phase} (h : MemberStateInv st win p) (hne : st.phase ≠ gPhaseError) : p ≠ .error := by
  intro rfl
  rcases h with ⟨_, hm⟩
  split at hm
  · obtain ⟨_, _, _, _, _, hc, _⟩ := hm
    cases hc
  · split at hm
    · exact absurd rfl hm.2.2.1
    · split at hm
      · obtain ⟨_, hc, _⟩ := hm
        cases hc
      · split at hm
        · obtain ⟨_, hc, _⟩ := hm
          cases hc
        · exact hne hm.1

/-- Termination measure for `readMember` loop iterations in phases `0..2`. -/
def readMemberMeasure (phase : UInt64) (p : Phase) (bits : List Bool) : Nat :=
  if phase = gPhaseHeader then 2 * bits.length + 4
  else if phase = gPhaseData then Phase.measure p bits + 1
  else 2 * bits.length

theorem readMemberMeasure_le {phase : UInt64} {p : Phase} {bits : List Bool} :
    readMemberMeasure phase p bits ≤ 2 * bits.length + 4 := by
  unfold readMemberMeasure
  split
  · omega
  · split
    · cases p <;> simp [Phase.measure] <;> omega
    · omega

/-- Stop condition of the `readMember` loop. -/
def ReadMemberStopped (eof : Bool) (cLen : Nat) (phase : UInt64) (out limit : Nat) : Prop :=
  2 < phase.toNat ∨ (!eof = true ∧ cLen < 1024) ∨ limit - out < 258

/-- Loop invariant of `Gzip.readMember`. -/
def ReadMemberLoopInv (d : Slice UInt8) (src : Arr UInt8 65536) (st0 : GzSnap)
    (p0 : Phase) (pref suff : List Nat) (out : Nat) (c : Window 0 d.len)
    (st : GzSnap) (win : Arr UInt8 98304) : Prop :=
  d.toList = src.toList ∧ st0.inLen.toNat ≤ 65536 ∧
  st0.inPos.toNat ≤ st0.inLen.toNat ∧ st0.z.bits.Wf ∧
  c.hi = st0.inLen.toNat ∧ st0.inPos.toNat ≤ c.lo ∧ c.lo ≤ c.hi ∧
  st.inPos = st0.inPos ∧ st.inLen = st0.inLen ∧ st.eof = st0.eof ∧ st.limit = st0.limit ∧
  st0.outPos.toNat ≤ out ∧ out ≤ st0.limit.toNat ∧ st.outPos.toNat = out ∧
  st.phase.toNat ≤ 4 ∧
  ∃ p : Phase,
    MemberStateInv st win p ∧
    (st.phase ≠ gPhaseError → Phase.StepOut p0 p st0.outPos.toNat out) ∧
    ((!st0.eof = true ∧ st.phase = gPhaseError) →
      ∀ tail : List UInt8,
        evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) = none) ∧
    (st.phase ≠ gPhaseError →
      ∀ tail : List UInt8,
        evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) =
          evalFromState st p (BitBuf.stream (Window.rest d c) st.z.bits ++ Spec.bitsOf tail)) ∧
    (st.phase = gPhaseError →
      evalFromState st0 p0 (unseenBits src st0) = none) ∧
    (st.phase = gPhaseHeader → st.headState.toNat = 0 →
      c.lo = st0.inPos.toNat ∧ st.z.bits = st0.z.bits ∧
      st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0) ∧
    (st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0 ∧ unseenBits src st0 = [] →
      st.phase ≠ gPhaseError →
      st.phase = gPhaseHeader ∧ st.headState.toNat = 0 ∧
      BitBuf.stream (Window.rest d c) st.z.bits = []) ∧
    (ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat ∨
      (suff ≠ [] ∧
        readMemberMeasure st.phase p (BitBuf.stream (Window.rest d c) st.z.bits) + pref.length ≤
          readMemberMeasure st0.phase p0 (unseenBits src st0)))

/-- Relational postcondition body of `Gzip.readMember` for concrete `p0` and `p1`. -/
def ReadMemberPostOf (st0 st1 : GzSnap) (src : Arr UInt8 65536) (win1 : Arr UInt8 98304)
    (p0 p1 : Phase) : Prop :=
  st1.eof = st0.eof ∧ st1.inLen = st0.inLen ∧ st1.limit = st0.limit ∧
  st1.inPos.toNat ≤ st1.inLen.toNat ∧
  st0.inPos.toNat ≤ st1.inPos.toNat ∧
  st0.outPos.toNat ≤ st1.outPos.toNat ∧
  st1.outPos.toNat ≤ st1.limit.toNat ∧
  MemberStateInv st1 win1 p1 ∧
  (st1.phase ≠ gPhaseError → Phase.StepOut p0 p1 st0.outPos.toNat st1.outPos.toNat) ∧
  ReadMemberStopped st0.eof (inBufSlice src st1.inPos.toNat st1.inLen.toNat).length
    st1.phase st1.outPos.toNat st1.limit.toNat ∧
  ((!st0.eof = true ∧ st1.phase = gPhaseError) →
    ∀ tail : List UInt8,
      evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) = none) ∧
  (st1.phase ≠ gPhaseError →
    ∀ tail : List UInt8,
      evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) =
        evalFromState st1 p1 (unseenBits src st1 ++ Spec.bitsOf tail)) ∧
  (st1.phase = gPhaseError → evalFromState st0 p0 (unseenBits src st0) = none) ∧
  (st1.phase = gPhaseHeader → st1.headState.toNat = 0 →
    st1.inPos = st0.inPos ∧ st1.z.bits = st0.z.bits ∧
    st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0) ∧
  (st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0 ∧ unseenBits src st0 = [] →
    st1.phase ≠ gPhaseError →
    st1.phase = gPhaseHeader ∧ st1.headState.toNat = 0 ∧ unseenBits src st1 = [])

/-- Postcondition of `Gzip.readMember`. -/
def ReadMemberPost (st0 : GzSnap) (src : Arr UInt8 65536) (win0 : Arr UInt8 98304)
    (st1 : GzSnap) (win1 : Arr UInt8 98304) : Prop :=
  st0.inLen.toNat ≤ 65536 → st0.inPos.toNat ≤ st0.inLen.toNat →
  st0.limit.toNat ≤ 98304 → st0.outPos.toNat ≤ st0.limit.toNat →
  st0.phase.toNat ≤ 2 →
  ∀ p0 : Phase, MemberStateInv st0 win0 p0 →
    ∃ p1 : Phase, ReadMemberPostOf st0 st1 src win1 p0 p1

private theorem phase_stepOut_trans {p0 p1 p2 : Phase} {o0 o1 o2 : Nat}
    (h1 : Phase.StepOut p0 p1 o0 o1) (h2 : Phase.StepOut p1 p2 o1 o2)
    (hne1 : p1 ≠ .error) (hne2 : p2 ≠ .error) :
    Phase.StepOut p0 p2 o0 o2 := by
  cases p1 with
  | error => exact absurd rfl hne1
  | header _ | stored _ _ _ | codes _ _ _ _ | done _ =>
    rcases h1 with ⟨a1, ha1, ho1⟩
    cases p2 with
    | error => exact absurd rfl hne2
    | header _ | stored _ _ _ | codes _ _ _ _ | done _ =>
      rcases h2 with ⟨a2, ha2, ho2⟩
      refine ⟨a1 ++ a2, by simp [ha2, ha1], ?_⟩
      simp [ho2, ho1]
      omega

private theorem evalFromState_of_headerEval_none {st : GzSnap} {p : Phase} {bits : List Bool}
    (hp : st.phase = gPhaseHeader)
    (hn : headerEval st.headState.toNat st.headFlg.toNat st.headSkip.toNat bits = none) :
    evalFromState st p bits = none := by
  simp [evalFromState, hp, hn]

private theorem evalFromState_of_phase_none {st : GzSnap} {p : Phase} {bits : List Bool}
    (hp : st.phase = gPhaseData) (hn : Phase.eval p bits = none) :
    evalFromState st p bits = none := by
  have hne : gPhaseData ≠ gPhaseHeader := by decide
  simp [evalFromState, hp, hne, hn]

private theorem evalFromState_of_trailer_none {st : GzSnap} {p : Phase} {bits : List Bool}
    (hp : st.phase = gPhaseTrailer)
    (hn : Spec.readBytes 8 (Spec.align bits) = none) :
    evalFromState st p bits = none := by
  have h1 : gPhaseTrailer ≠ gPhaseHeader := by decide
  have h2 : gPhaseTrailer ≠ gPhaseData := by decide
  simp [evalFromState, hp, h1, h2, hn]

private theorem measure_header_to_data {s0 s1 : List Bool}
    (hlen : s1.length + 8 = s0.length) :
    readMemberMeasure gPhaseData (.header []) s1 <
      readMemberMeasure gPhaseHeader (.header []) s0 := by
  have hne : gPhaseData ≠ gPhaseHeader := by decide
  simp only [readMemberMeasure, ↓reduceIte, hne, Phase.measure]
  omega

private theorem budget_lt_absurd {src : Arr UInt8 65536} {st0 : GzSnap} {p0 : Phase}
    {prefLen : Nat} {m : Nat} (hw : st0.z.bits.Wf)
    (hle : st0.inLen.toNat ≤ 65536) (hp : st0.inPos.toNat ≤ st0.inLen.toNat)
    (hm : m + prefLen ≤ readMemberMeasure st0.phase p0 (unseenBits src st0))
    (hfull : prefLen = (st0.inLen.toNat - st0.inPos.toNat) * 16 + 256) : False := by
  have hlen : (unseenBits src st0).length =
      st0.z.bits.count.toNat + 8 * (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length :=
    BitBuf.length_stream _ _
  have hslen : (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length =
      st0.inLen.toNat - st0.inPos.toNat := by
    simp [inBufSlice, List.length_take, List.length_drop, Vector.length_toList]
    omega
  have hc64 := hw.1
  have hmeas : readMemberMeasure st0.phase p0 (unseenBits src st0) ≤
      2 * (unseenBits src st0).length + 4 := readMemberMeasure_le
  omega

private theorem rest_length_bits {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    (hle : 1024 ≤ (Window.rest d c).length) :
    8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
  rw [BitBuf.length_stream]
  omega

private theorem headerByteSpec_pos {s flg skip x hs1 hf1 hk1 : UInt64} {ok : Bool}
    (hv : ValidHeaderState s flg skip) (hlt : s.toNat < 17) (hx : x.toNat < 256)
    (hbp : HeaderBytePost s flg skip x ok hs1 hf1 hk1) :
    hs1.toNat ≠ 0 := by
  have heq := hbp hv hx
  unfold headerByteSpec at heq
  rcases (show s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 ∨
      (4 ≤ s.toNat ∧ s.toNat < 9) ∨ s.toNat = 9 ∨ s.toNat = 10 ∨ s.toNat = 11 ∨
      s.toNat = 12 ∨ s.toNat = 13 ∨ s.toNat = 14 ∨ s.toNat = 15 ∨ s.toNat = 16
      by omega) with
    e | e | e | e | ⟨e4, e9⟩ | e | e | e | e | e | e | e | e
  · have hs : s = 0 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    decide
  · have hs : s = 1 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    decide
  · have hs : s = 2 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    decide
  · have hs : s = 3 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    decide
  · have hneq : s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [h] at e4
    have hlt9 : s < 9 := UInt64.lt_iff_toNat_lt.mpr e9
    simp [hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2, hlt9] at heq
    rcases heq with ⟨_, rfl, _⟩
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hs : s = 9 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    rw [fieldFromSpec_toNat]
    exact fieldFromSpec_ne_zero flg.toNat 10
  · have hs : s = 10 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    decide
  · have hs : s = 11 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    split
    · rw [fieldFromSpec_toNat]
      exact fieldFromSpec_ne_zero flg.toNat 13
    · decide
  · have hs : s = 12 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    split
    · rw [fieldFromSpec_toNat]
      exact fieldFromSpec_ne_zero flg.toNat 13
    · decide
  · have hs : s = 13 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    split
    · rw [fieldFromSpec_toNat]
      exact fieldFromSpec_ne_zero flg.toNat 14
    · decide
  · have hs : s = 14 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    split
    · rw [fieldFromSpec_toNat]
      exact fieldFromSpec_ne_zero flg.toNat 15
    · decide
  · have hs : s = 15 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    decide
  · have hs : s = 16 := UInt64.toNat_inj.mp (by simpa using e)
    simp [hs] at heq
    rcases heq with ⟨_, rfl, _⟩
    decide

theorem readMemberStep_header {d : Slice UInt8} {src : Arr UInt8 65536} {st0 : GzSnap}
    {p0 : Phase} {pref suff : List Nat} {cur out : Nat} {c : Window 0 d.len}
    {c1 : Window c.lo c.hi} {st : GzSnap} {win : Arr UInt8 98304} {b1 : BitBuf} {x : UInt64}
    {ok : Bool} {hs1 hf1 hk1 : UInt64}
    (hinv : ReadMemberLoopInv d src st0 p0 pref (cur :: suff) out c st win)
    (hnot : ¬ ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat)
    (hp : st.phase = gPhaseHeader)
    (ht : TookAt d c st.z.bits 8 x.toNat c1 b1) (hx : x.toNat < 256)
    (hbp : HeaderBytePost st.headState st.headFlg st.headSkip x ok hs1 hf1 hk1)
    (hsuff : suff = [] → pref.length + 1 = (st0.inLen.toNat - st0.inPos.toNat) * 16 + 256) :
    let phase' :=
      if !b1.ok then gPhaseError
      else if !ok then gPhaseError
      else if hs1 == 17 then gPhaseData
      else gPhaseHeader
    let st' := GzSnap.mk phase' hs1 hf1 hk1 { block := st.z.block, bits := b1, codes := st.z.codes }
      st.inPos st.inLen st.eof st.outPos st.limit st.wantCrc st.wantSize
    ReadMemberLoopInv d src st0 p0 (pref ++ [cur]) suff out
      ⟨c1.lo, c1.hi, by
        have := c.inside
        have := c1.inside
        omega⟩ st' win := by
  intro phase' st'
  rcases hinv with ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0,
    houtl, hout, hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, hstop⟩
  have hm0 : readMemberMeasure st.phase p (BitBuf.stream (Window.rest d c) st.z.bits) +
      pref.length ≤ readMemberMeasure st0.phase p0 (unseenBits src st0) := by
    rcases hstop with hs | ⟨_, hm⟩
    · exact absurd hs hnot
    · exact hm
  have hc1_hi : c1.hi = st0.inLen.toNat := ht.hi.trans hchi
  have hc1_lo : st0.inPos.toNat ≤ c1.lo := Nat.le_trans hclo c1.inside.1
  have h1024 : !st0.eof = true → 1024 ≤ (Window.rest d c).length := by
    intro hne
    by_cases hge : 1024 ≤ (Window.rest d c).length
    · exact hge
    · exact absurd (Or.inr (Or.inl ⟨hne, Nat.lt_of_not_ge hge⟩)) hnot
  rcases hminv with ⟨_, hmh⟩
  simp only [hp, ↓reduceIte] at hmh
  obtain ⟨hvh, hhs17, hzblk, hzk, hout_eq, rfl, hwm, hbwf, hbok⟩ := hmh
  have hsound := headerStep_sound hvh hhs17 ht hx hbp hbwf hbok
  let c1' : Window 0 d.len := ⟨c1.lo, c1.hi, by
    have := c.inside
    have := c1.inside
    omega⟩
  have hrest_eq : Window.rest d c1' = Window.rest d c1 := rfl
  have hzbwf : b1.Wf := ht.wf hbwf
  have hc1_lohi : c1'.lo ≤ c1'.hi := c1.inside.2.1
  have hst_base : st'.inPos = st0.inPos ∧ st'.inLen = st0.inLen ∧ st'.eof = st0.eof ∧
      st'.limit = st0.limit := ⟨hinp, hinl, heof, hlim⟩
  have hp_ne : st.phase ≠ gPhaseError := hp ▸ (by decide : gPhaseHeader ≠ gPhaseError)
  by_cases hb1ok : b1.ok = true
  · by_cases hok1 : ok = true
    · obtain ⟨hvh1, hheval⟩ := hsound.1 ⟨hb1ok, hok1⟩
      have hlen8 := (tookAt_ok_iff_le hbwf hbok ht).mp hb1ok
      have hstr1 : BitBuf.stream (Window.rest d c1') b1 =
          (BitBuf.stream (Window.rest d c) st.z.bits).drop 8 :=
        (ht.takeOk hbwf hlen8).2.2
      have hlen_drop : (BitBuf.stream (Window.rest d c1') b1).length + 8 =
          (BitBuf.stream (Window.rest d c) st.z.bits).length := by
        rw [hstr1, List.length_drop]
        omega
      by_cases hs17 : hs1 == 17
      · have hph : phase' = gPhaseData := by simp [phase', hb1ok, hok1, hs17]
        have hs17_eq : hs1 = 17 := by simpa [beq_iff_eq] using hs17
        have hph' : st'.phase = gPhaseData := hph
        have hle4' : st'.phase.toNat ≤ 4 := hph' ▸ (by decide : gPhaseData.toNat ≤ 4)
        have hne_err : st'.phase ≠ gPhaseError :=
          hph' ▸ (by decide : gPhaseData ≠ gPhaseError)
        have hne_hdr : st'.phase ≠ gPhaseHeader :=
          hph' ▸ (by decide : gPhaseData ≠ gPhaseHeader)
        have hst'inv : MemberStateInv st' win (.header []) := by
          refine ⟨hle4', ?_⟩
          simp only [st', hph, show gPhaseData ≠ gPhaseHeader by decide, ↓reduceIte,
            hzblk, hout_eq]
          exact ⟨by simp [modeHeader, modeEnd], by simp [modeHeader, modeError],
            by simp, fun _ => by simp, StateInv.header hzbwf hb1ok hzk (by omega) rfl hwm⟩
        have heq_eval : ∀ tail : List UInt8,
            evalFromState st' (.header [])
              (BitBuf.stream (Window.rest d c1') b1 ++ Spec.bitsOf tail) =
            evalFromState st (.header [])
              (BitBuf.stream (Window.rest d c) st.z.bits ++ Spec.bitsOf tail) := by
          intro tail
          have hne0 : gPhaseData ≠ gPhaseHeader := by decide
          have hs17n : hs1.toNat = 17 := by simp [hs17_eq]
          simp only [evalFromState, hph, st', hne0, hp, ↓reduceIte, Option.bind_eq_bind]
          rw [hheval (Spec.bitsOf tail), hs17n, headerEval_ge17 (Nat.le_refl 17), Option.bind_some]
        have hmeas' : readMemberMeasure st'.phase (.header [])
            (BitBuf.stream (Window.rest d c1') b1) + (pref ++ [cur]).length ≤
            readMemberMeasure st0.phase p0 (unseenBits src st0) := by
          have hdec := measure_header_to_data hlen_drop
          simp only [st', hph, List.length_append, List.length_singleton] at *
          simp only [hp] at hm0
          omega
        have hsuff_ne : suff ≠ [] := fun hnil =>
          budget_lt_absurd hbwf0 h65 hin0 hmeas' (by
            simpa [List.length_append] using hsuff hnil)
        refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
          hst_base.2.2.1, hst_base.2.2.2, hout0, houtl, hout, hle4', .header [], hst'inv,
          (fun _ => hstep hp_ne), (fun h => absurd h.2 hne_err), ?_, (fun h => absurd h hne_err),
          (fun h => absurd h hne_hdr), ?_, Or.inr ⟨hsuff_ne, hmeas'⟩⟩
        · intro _ tail
          rw [hcont hp_ne tail, heq_eval tail]
        · intro hzero _
          obtain ⟨_, _, hnil⟩ := hznil hzero hp_ne
          rw [hnil] at hlen8
          simp at hlen8
      · have hph : phase' = gPhaseHeader := by simp [phase', hb1ok, hok1, hs17]
        have hs17_lt : hs1.toNat < 17 := by
          have := hvh1.stateLe
          have hne : hs1 ≠ 17 := by simpa [beq_iff_eq] using hs17
          have hneN : hs1.toNat ≠ 17 := fun e => hne (UInt64.toNat_inj.mp e)
          omega
        have hph' : st'.phase = gPhaseHeader := hph
        have hle4' : st'.phase.toNat ≤ 4 := hph' ▸ (by decide : gPhaseHeader.toNat ≤ 4)
        have hne_err : st'.phase ≠ gPhaseError :=
          hph' ▸ (by decide : gPhaseHeader ≠ gPhaseError)
        have hst'inv : MemberStateInv st' win (.header []) := by
          refine ⟨hle4', ?_⟩
          simp only [st', hph, ↓reduceIte]
          exact ⟨hvh1, hs17_lt, hzblk, hzk, hout_eq, trivial, hwm, hzbwf, hb1ok⟩
        have heq_eval : ∀ tail : List UInt8,
            evalFromState st' (.header [])
              (BitBuf.stream (Window.rest d c1') b1 ++ Spec.bitsOf tail) =
            evalFromState st (.header [])
              (BitBuf.stream (Window.rest d c) st.z.bits ++ Spec.bitsOf tail) := by
          intro tail
          simp only [evalFromState, hph, st', hp, ↓reduceIte, hheval (Spec.bitsOf tail)]
          rfl
        have hmeas' : readMemberMeasure st'.phase (.header [])
            (BitBuf.stream (Window.rest d c1') b1) + (pref ++ [cur]).length ≤
            readMemberMeasure st0.phase p0 (unseenBits src st0) := by
          simp only [st', hph, hp, readMemberMeasure, ↓reduceIte, List.length_append,
            List.length_singleton] at *
          omega
        have hsuff_ne : suff ≠ [] := fun hnil =>
          budget_lt_absurd hbwf0 h65 hin0 hmeas' (by
            simpa [List.length_append] using hsuff hnil)
        have hpos1 : hs1.toNat ≠ 0 := headerByteSpec_pos hvh hhs17 hx hbp
        refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
          hst_base.2.2.1, hst_base.2.2.2, hout0, houtl, hout, hle4', .header [], hst'inv,
          (fun _ => hstep hp_ne), (fun h => absurd h.2 hne_err), ?_, (fun h => absurd h hne_err),
          (fun _ h0 => absurd h0 hpos1), ?_, Or.inr ⟨hsuff_ne, hmeas'⟩⟩
        · intro _ tail
          rw [hcont hp_ne tail, heq_eval tail]
        · intro hzero _
          obtain ⟨_, _, hnil⟩ := hznil hzero hp_ne
          rw [hnil] at hlen8
          simp at hlen8
    · have hokf : ok = false := Bool.eq_false_iff.mpr hok1
      have hph : phase' = gPhaseError := by simp [phase', hb1ok, hokf]
      have h_err : st'.phase = gPhaseError := hph
      have hle4' : st'.phase.toNat ≤ 4 := h_err ▸ (by decide : gPhaseError.toNat ≤ 4)
      have hne_hdr : st'.phase ≠ gPhaseHeader :=
        h_err ▸ (by decide : gPhaseError ≠ gPhaseHeader)
      have hst'inv : MemberStateInv st' win .error := by
        have hne0 : gPhaseError ≠ gPhaseHeader := by decide
        have hne1 : gPhaseError ≠ gPhaseData := by decide
        have hne2 : gPhaseError ≠ gPhaseTrailer := by decide
        have hne3 : gPhaseError ≠ gPhaseCheck := by decide
        refine ⟨hle4', ?_⟩
        simp only [st', hph, hne0, hne1, hne2, hne3, ↓reduceIte]
        exact ⟨trivial, hzbwf, hzk⟩
      have hnone : ∀ tail : List UInt8,
          evalFromState st (.header [])
            (BitBuf.stream (Window.rest d c) st.z.bits ++ Spec.bitsOf tail) = none := by
        intro tail
        exact evalFromState_of_headerEval_none hp (hsound.2.1 hb1ok hokf (Spec.bitsOf tail))
      refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
        hst_base.2.2.1, hst_base.2.2.2, hout0, houtl, hout, hle4', .error, hst'inv,
        (fun h => absurd h_err h), ?_, (fun h => absurd h_err h), ?_,
        (fun h => absurd h hne_hdr), (fun _ h => absurd h_err h),
        Or.inl (Or.inl (h_err ▸ (by decide : 2 < gPhaseError.toNat)))⟩
      · intro _ tail
        rw [hcont hp_ne tail, hnone tail]
      · intro _
        have hnil := hcont hp_ne []
        simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hnil
        rw [hnil]
        simpa [Spec.bitsOf] using hnone []
  · have hb1f : b1.ok = false := Bool.eq_false_iff.mpr hb1ok
    have hph : phase' = gPhaseError := by simp [phase', hb1f]
    have h_err : st'.phase = gPhaseError := hph
    have hle4' : st'.phase.toNat ≤ 4 := h_err ▸ (by decide : gPhaseError.toNat ≤ 4)
    have hne_hdr : st'.phase ≠ gPhaseHeader :=
        h_err ▸ (by decide : gPhaseError ≠ gPhaseHeader)
    have hst'inv : MemberStateInv st' win .error := by
      have hne0 : gPhaseError ≠ gPhaseHeader := by decide
      have hne1 : gPhaseError ≠ gPhaseData := by decide
      have hne2 : gPhaseError ≠ gPhaseTrailer := by decide
      have hne3 : gPhaseError ≠ gPhaseCheck := by decide
      refine ⟨hle4', ?_⟩
      simp only [st', hph, hne0, hne1, hne2, hne3, ↓reduceIte]
      exact ⟨trivial, hzbwf, hzk⟩
    obtain ⟨hlt8, hhe_none⟩ := hsound.2.2 hb1f
    refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
      hst_base.2.2.1, hst_base.2.2.2, hout0, houtl, hout, hle4', .error, hst'inv,
      (fun h => absurd h_err h), ?_, (fun h => absurd h_err h), ?_,
      (fun h => absurd h hne_hdr), (fun _ h => absurd h_err h),
      Or.inl (Or.inl (h_err ▸ (by decide : 2 < gPhaseError.toNat)))⟩
    · rintro ⟨hne, _⟩
      exfalso
      have hbig := rest_length_bits (b := st.z.bits) (h1024 hne)
      omega
    · intro _
      have hnil := hcont hp_ne []
      simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hnil
      rw [hnil]
      exact evalFromState_of_headerEval_none hp hhe_none

private theorem stateInv_data_block_ne {b : BitBuf} {blk : Block} {k : Codes}
    {win : Arr UInt8 98304} {out : Nat} {p : Phase}
    (hs : StateInv b blk k win out p) (hpne : p ≠ .error) (hpnd : ∀ h, p ≠ .done h) :
    blk.mode ≠ modeEnd ∧ blk.mode ≠ modeError ∧ b.ok = true := by
  cases hs with
  | header _ hok _ _ hb _ =>
    refine ⟨?_, ?_, hok⟩
    · rw [hb, modeHeader, modeEnd]
      decide
    · rw [hb, modeHeader, modeError]
      decide
  | stored _ hok _ _ hb _ _ _ =>
    refine ⟨?_, ?_, hok⟩
    · rw [hb, modeStored, modeEnd]
      decide
    · rw [hb, modeStored, modeError]
      decide
  | codes _ hok _ _ hb _ _ _ =>
    refine ⟨?_, ?_, hok⟩
    · rw [hb, modeCodes, modeEnd]
      decide
    · rw [hb, modeCodes, modeError]
      decide
  | done _ _ _ _ _ _ => exact absurd rfl (hpnd _)
  | error _ _ _ _ => exact absurd rfl hpne

theorem readMemberStep_data {d : Slice UInt8} {src : Arr UInt8 65536} {st0 : GzSnap}
    {p0 : Phase} {pref suff : List Nat} {cur out out1 : Nat} {c : Window 0 d.len}
    {c1 : Window c.lo c.hi} {st : GzSnap} {win win1 : Arr UInt8 98304} {b1 : BitBuf}
    {blk1 : Block} {k1 : Codes}
    (hinv : ReadMemberLoopInv d src st0 p0 pref (cur :: suff) out c st win)
    (hnot : ¬ ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat)
    (hp : st.phase = gPhaseData) (hout1 : out1 ≤ 98304) (hle1 : out1 ≤ st0.limit.toNat)
    (histep : InflateStepPost d c st.z.bits st.z.block st.z.codes win out out1 c1 b1 blk1 k1 win1)
    (hsuff : suff = [] → pref.length + 1 = (st0.inLen.toNat - st0.inPos.toNat) * 16 + 256) :
    let phase1 :=
      if blk1.mode == modeEnd then gPhaseTrailer
      else if blk1.mode == modeError then gPhaseError
      else gPhaseData
    let phase' := if !b1.ok then gPhaseError else phase1
    let st' := GzSnap.mk phase' st.headState st.headFlg st.headSkip
      { block := blk1, bits := b1, codes := k1 }
      st.inPos st.inLen st.eof (UInt64.ofNat out1) st.limit st.wantCrc st.wantSize
    ReadMemberLoopInv d src st0 p0 (pref ++ [cur]) suff out1
      ⟨c1.lo, c1.hi, by
        have := c.inside
        have := c1.inside
        omega⟩ st' win1 := by
  intro phase1 phase' st'
  rcases hinv with ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0,
    houtl, hout, hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, hstop⟩
  have hm0 : readMemberMeasure st.phase p (BitBuf.stream (Window.rest d c) st.z.bits) +
      pref.length ≤ readMemberMeasure st0.phase p0 (unseenBits src st0) := by
    rcases hstop with hs | ⟨_, hm⟩
    · exact absurd hs hnot
    · exact hm
  have h1024 : !st0.eof = true → 1024 ≤ (Window.rest d c).length := by
    intro hne
    by_cases hge : 1024 ≤ (Window.rest d c).length
    · exact hge
    · exact absurd (Or.inr (Or.inl ⟨hne, Nat.lt_of_not_ge hge⟩)) hnot
  rcases hminv with ⟨_, hmd⟩
  have hne_hd : gPhaseData ≠ gPhaseHeader := by decide
  simp only [hp, hne_hd, ↓reduceIte] at hmd
  obtain ⟨hbm1, hbm2, hpne, hpndone, hstinv⟩ := hmd
  rw [InflateStepPost] at histep
  obtain ⟨p1, hstinv1, hc1hi, hstepOut, hev, hmeas, hevMore⟩ := histep p hpne (hout ▸ hstinv)
  have hc1_hi : c1.hi = st0.inLen.toNat := hc1hi.trans hchi
  have hc1_lo : st0.inPos.toNat ≤ c1.lo := Nat.le_trans hclo c1.inside.1
  let c1' : Window 0 d.len := ⟨c1.lo, c1.hi, by
    have := c.inside
    have := c1.inside
    omega⟩
  have hc1_lohi : c1'.lo ≤ c1'.hi := c1.inside.2.1
  have hrest_eq : Window.rest d c1' = Window.rest d c1 := rfl
  have hout1_toNat : (UInt64.ofNat out1).toNat = out1 := by
    simp [Nat.mod_eq_of_lt (by omega : out1 < 2 ^ 64)]
  have hst_base : st'.inPos = st0.inPos ∧ st'.inLen = st0.inLen ∧ st'.eof = st0.eof ∧
      st'.limit = st0.limit := ⟨hinp, hinl, heof, hlim⟩
  have hp_ne : st.phase ≠ gPhaseError := hp ▸ (by decide : gPhaseData ≠ gPhaseError)
  have hp_nhdr : st.phase ≠ gPhaseHeader := hp ▸ (by decide : gPhaseData ≠ gPhaseHeader)
  by_cases hp1_err : p1 = .error
  · subst hp1_err
    cases hstinv1 with
    | error hbwf1 hzk1 _ herrCond =>
      have hph : phase' = gPhaseError := by
        rcases herrCond with hbf | hme
        · simp [phase', hbf]
        · have hneEnd : blk1.mode ≠ modeEnd := by
            rw [hme, modeError, modeEnd]
            decide
          by_cases hb1 : b1.ok = true
          · have hnb : (!b1.ok) = false := by simp [hb1]
            have hneEndB : (blk1.mode == modeEnd) = false := beq_false_of_ne hneEnd
            have hmeB : (blk1.mode == modeError) = true := beq_iff_eq.mpr hme
            simp [phase', phase1, hnb, hneEndB, hmeB]
          · have hbf : b1.ok = false := Bool.eq_false_iff.mpr hb1
            simp [phase', hbf]
      have h_err : st'.phase = gPhaseError := hph
      have hle4' : st'.phase.toNat ≤ 4 := h_err ▸ (by decide : gPhaseError.toNat ≤ 4)
      have hne_hdr : st'.phase ≠ gPhaseHeader :=
        h_err ▸ (by decide : gPhaseError ≠ gPhaseHeader)
      have hst'inv : MemberStateInv st' win1 .error := by
        have hne0 : gPhaseError ≠ gPhaseHeader := by decide
        have hne1 : gPhaseError ≠ gPhaseData := by decide
        have hne2 : gPhaseError ≠ gPhaseTrailer := by decide
        have hne3 : gPhaseError ≠ gPhaseCheck := by decide
        refine ⟨hle4', ?_⟩
        simp only [st', hph, hne0, hne1, hne2, hne3, ↓reduceIte]
        exact ⟨trivial, hbwf1, hzk1⟩
      have hout_eq1 : out1 = out := hstepOut
      refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
        hst_base.2.2.1, hst_base.2.2.2, hout_eq1 ▸ hout0, hle1, hout1_toNat,
        hle4', .error, hst'inv, (fun h => absurd h_err h), ?_, (fun h => absurd h_err h), ?_,
        (fun h => absurd h hne_hdr), (fun _ h => absurd h_err h),
        Or.inl (Or.inl (h_err ▸ (by decide : 2 < gPhaseError.toNat)))⟩
      · rintro ⟨hne, _⟩ tail
        have hbig := rest_length_bits (b := st.z.bits) (h1024 hne)
        have hev1 := hevMore (Or.inr hbig) (Spec.bitsOf tail) (by simp)
        rw [hcont hp_ne tail]
        exact evalFromState_of_phase_none hp (by simpa [Phase.eval] using hev1)
      · intro _
        have hnil := hcont hp_ne []
        simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hnil
        rw [hnil]
        exact evalFromState_of_phase_none hp (by simpa [Phase.eval] using hev)
  · by_cases hp1_done : ∃ hist, p1 = .done hist
    · obtain ⟨hist, rfl⟩ := hp1_done
      cases hstinv1 with
      | done hbwf1 hbok1 hzk1 ho91 hbmd1 hwm1 =>
        have hph : phase' = gPhaseTrailer := by simp [phase', phase1, hbok1, hbmd1]
        have hout_step : out ≤ out1 := by
          rcases hstepOut with ⟨added, _, ho⟩
          omega
        have hph' : st'.phase = gPhaseTrailer := hph
        have hle4' : st'.phase.toNat ≤ 4 := hph' ▸ (by decide : gPhaseTrailer.toNat ≤ 4)
        have hne_err : st'.phase ≠ gPhaseError :=
          hph' ▸ (by decide : gPhaseTrailer ≠ gPhaseError)
        have hne_hdr : st'.phase ≠ gPhaseHeader :=
          hph' ▸ (by decide : gPhaseTrailer ≠ gPhaseHeader)
        have hst'inv : MemberStateInv st' win1 (.done hist) := by
          have hne0 : gPhaseTrailer ≠ gPhaseHeader := by decide
          have hne1 : gPhaseTrailer ≠ gPhaseData := by decide
          refine ⟨hle4', ?_⟩
          simp only [st', hph, hne0, hne1, ↓reduceIte, hout1_toNat]
          exact ⟨hist, rfl, .done hbwf1 hbok1 hzk1 ho91 hbmd1 hwm1⟩
        have hstep' : Phase.StepOut p0 (.done hist) st0.outPos.toNat out1 :=
          phase_stepOut_trans (hstep hp_ne) hstepOut hpne (by simp)
        have hcont' : ∀ tail : List UInt8,
            evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) =
              evalFromState st' (.done hist)
                (BitBuf.stream (Window.rest d c1') b1 ++ Spec.bitsOf tail) := by
          intro tail
          rw [hcont hp_ne tail]
          have hev1 := hevMore (Or.inl (by simp)) (Spec.bitsOf tail) (by simp)
          have h0 : gPhaseTrailer ≠ gPhaseHeader := by decide
          have h1 : gPhaseTrailer ≠ gPhaseData := by decide
          simp only [evalFromState, hp, hne_hd, ↓reduceIte, st', hph, h0, h1, hrest_eq]
          rw [hev1]
          simp only [Phase.eval, Option.bind_eq_bind, Option.bind_some, Phase.hist]
          rfl
        have hmeas' : readMemberMeasure st'.phase (.done hist)
            (BitBuf.stream (Window.rest d c1') b1) + (pref ++ [cur]).length ≤
            readMemberMeasure st0.phase p0 (unseenBits src st0) := by
          have hdec := hmeas hpndone (by simp)
          have h0 : gPhaseTrailer ≠ gPhaseHeader := by decide
          have h1 : gPhaseTrailer ≠ gPhaseData := by decide
          simp only [readMemberMeasure, st', hph, h0, h1, ↓reduceIte, Phase.measure, hrest_eq,
            hp, hne_hd, List.length_append, List.length_singleton] at *
          omega
        have hsuff_ne : suff ≠ [] := fun hnil =>
          budget_lt_absurd hbwf0 h65 hin0 hmeas' (by
            simpa [List.length_append] using hsuff hnil)
        refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
          hst_base.2.2.1, hst_base.2.2.2, by omega, hle1, hout1_toNat, hle4', .done hist, hst'inv,
          (fun _ => hstep'), (fun h => absurd h.2 hne_err), (fun _ => hcont'),
          (fun h => absurd h hne_err), (fun h => absurd h hne_hdr),
          (fun hzero _ => absurd (hznil hzero hp_ne).1 hp_nhdr), Or.inr ⟨hsuff_ne, hmeas'⟩⟩
    · have hp1_ndone : ∀ h, p1 ≠ .done h := fun h e => hp1_done ⟨h, e⟩
      obtain ⟨hbne1, hbne2, hbok1⟩ := stateInv_data_block_ne hstinv1 hp1_err hp1_ndone
      have hph : phase' = gPhaseData := by simp [phase', phase1, hbok1, hbne1, hbne2]
      have hout_step : out ≤ out1 := by
        cases p1 with
        | error => exact absurd rfl hp1_err
        | header _ | stored _ _ _ | codes _ _ _ _ | done _ =>
          rcases hstepOut with ⟨_, _, ho⟩
          omega
      have hph' : st'.phase = gPhaseData := hph
      have hle4' : st'.phase.toNat ≤ 4 := hph' ▸ (by decide : gPhaseData.toNat ≤ 4)
      have hne_err : st'.phase ≠ gPhaseError := hph' ▸ (by decide : gPhaseData ≠ gPhaseError)
      have hne_hdr : st'.phase ≠ gPhaseHeader :=
          hph' ▸ (by decide : gPhaseData ≠ gPhaseHeader)
      have hst'inv : MemberStateInv st' win1 p1 := by
        refine ⟨hle4', ?_⟩
        simp only [st', hph, hne_hd, ↓reduceIte, hout1_toNat]
        exact ⟨hbne1, hbne2, hp1_err, hp1_ndone, hstinv1⟩
      have hstep' := phase_stepOut_trans (hstep hp_ne) hstepOut hpne hp1_err
      have hcont' : ∀ tail : List UInt8,
          evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) =
            evalFromState st' p1 (BitBuf.stream (Window.rest d c1') b1 ++ Spec.bitsOf tail) := by
        intro tail
        rw [hcont hp_ne tail]
        have hev1 := hevMore (Or.inl hp1_err) (Spec.bitsOf tail) (by simp)
        simp only [evalFromState, hp, hne_hd, ↓reduceIte, st', hph, hrest_eq, hev1]
      have hmeas' : readMemberMeasure st'.phase p1
          (BitBuf.stream (Window.rest d c1') b1) + (pref ++ [cur]).length ≤
          readMemberMeasure st0.phase p0 (unseenBits src st0) := by
        have hdec := hmeas hpndone hp1_err
        simp only [readMemberMeasure, st', hph, hne_hd, ↓reduceIte, hrest_eq, hp,
          List.length_append, List.length_singleton] at *
        omega
      have hsuff_ne : suff ≠ [] := fun hnil =>
        budget_lt_absurd hbwf0 h65 hin0 hmeas' (by
          simpa [List.length_append] using hsuff hnil)
      refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
        hst_base.2.2.1, hst_base.2.2.2, by omega, hle1, hout1_toNat, hle4', p1, hst'inv,
        (fun _ => hstep'), (fun h => absurd h.2 hne_err), (fun _ => hcont'),
        (fun h => absurd h hne_err), (fun h => absurd h hne_hdr),
        (fun hzero _ => absurd (hznil hzero hp_ne).1 hp_nhdr), Or.inr ⟨hsuff_ne, hmeas'⟩⟩

theorem readMemberStep_trailer {d : Slice UInt8} {src : Arr UInt8 65536} {st0 : GzSnap}
    {p0 : Phase} {pref suff : List Nat} {cur out : Nat} {c : Window 0 d.len}
    {c1 : Window c.lo c.hi} {st : GzSnap} {win : Arr UInt8 98304} {b1 : BitBuf} {vc vs : UInt64}
    (hinv : ReadMemberLoopInv d src st0 p0 pref (cur :: suff) out c st win)
    (hnot : ¬ ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat)
    (hp : st.phase = gPhaseTrailer)
    (htp : TrailerPost d c st.z.bits vc.toNat vs.toNat c1 b1) :
    let phase' := if !b1.ok then gPhaseError else gPhaseCheck
    let st' := GzSnap.mk phase' st.headState st.headFlg st.headSkip
      { block := st.z.block, bits := b1, codes := st.z.codes }
      st.inPos st.inLen st.eof st.outPos st.limit vc vs
    ReadMemberLoopInv d src st0 p0 (pref ++ [cur]) suff out
      ⟨c1.lo, c1.hi, by
        have := c.inside
        have := c1.inside
        omega⟩ st' win := by
  intro phase' st'
  rcases hinv with ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0,
    houtl, hout, hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, hstop⟩
  have h1024 : !st0.eof = true → 1024 ≤ (Window.rest d c).length := by
    intro hne
    by_cases hge : 1024 ≤ (Window.rest d c).length
    · exact hge
    · exact absurd (Or.inr (Or.inl ⟨hne, Nat.lt_of_not_ge hge⟩)) hnot
  rcases hminv with ⟨_, hmt⟩
  have h0 : gPhaseTrailer ≠ gPhaseHeader := by decide
  have h1 : gPhaseTrailer ≠ gPhaseData := by decide
  simp only [hp, h0, h1, ↓reduceIte] at hmt
  obtain ⟨hist, rfl, hstinv⟩ := hmt
  have hp_ne : st.phase ≠ gPhaseError := hp ▸ (by decide : gPhaseTrailer ≠ gPhaseError)
  have hp_nhdr : st.phase ≠ gPhaseHeader := hp ▸ (by decide : gPhaseTrailer ≠ gPhaseHeader)
  cases hstinv with
  | done hbwf hbok hzk ho9 hbmd hwm =>
    rcases htp with ⟨hc1hi, hbwf', _, htr⟩
    obtain ⟨htr_ok, htr_bad⟩ := htr hbwf hbok
    have hc1_hi : c1.hi = st0.inLen.toNat := hc1hi.trans hchi
    have hc1_lo : st0.inPos.toNat ≤ c1.lo := Nat.le_trans hclo c1.inside.1
    let c1' : Window 0 d.len := ⟨c1.lo, c1.hi, by
      have := c.inside
      have := c1.inside
      omega⟩
    have hc1_lohi : c1'.lo ≤ c1'.hi := c1.inside.2.1
    have hrest_eq : Window.rest d c1' = Window.rest d c1 := rfl
    have hst_base : st'.inPos = st0.inPos ∧ st'.inLen = st0.inLen ∧ st'.eof = st0.eof ∧
        st'.limit = st0.limit := ⟨hinp, hinl, heof, hlim⟩
    by_cases hb1ok : b1.ok = true
    · obtain ⟨hmod8, hvc, hvs, htr_more⟩ := htr_ok hb1ok
      have hph : phase' = gPhaseCheck := by simp [phase', hb1ok]
      have hph' : st'.phase = gPhaseCheck := hph
      have hle4' : st'.phase.toNat ≤ 4 := hph' ▸ (by decide : gPhaseCheck.toNat ≤ 4)
      have hne_err : st'.phase ≠ gPhaseError := hph' ▸ (by decide : gPhaseCheck ≠ gPhaseError)
      have hne_hdr : st'.phase ≠ gPhaseHeader :=
        hph' ▸ (by decide : gPhaseCheck ≠ gPhaseHeader)
      have hst'inv : MemberStateInv st' win (.done hist) := by
        have hc0 : gPhaseCheck ≠ gPhaseHeader := by decide
        have hc1 : gPhaseCheck ≠ gPhaseData := by decide
        have hc2 : gPhaseCheck ≠ gPhaseTrailer := by decide
        refine ⟨hle4', ?_⟩
        simp only [st', hph, hc0, hc1, hc2, ↓reduceIte]
        exact ⟨hist, rfl, .done (hbwf' hbwf) hb1ok hzk ho9 hbmd hwm, hmod8, hvc, hvs⟩
      have hcont' : ∀ tail : List UInt8,
          evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) =
            evalFromState st' (.done hist)
              (BitBuf.stream (Window.rest d c1') b1 ++ Spec.bitsOf tail) := by
        intro tail
        rw [hcont hp_ne tail]
        obtain ⟨bs, hbs, hle0, hle4⟩ := htr_more (Spec.bitsOf tail) (by simp)
        have hc0 : gPhaseCheck ≠ gPhaseHeader := by decide
        have hc1 : gPhaseCheck ≠ gPhaseData := by decide
        have hc2 : gPhaseCheck ≠ gPhaseTrailer := by decide
        simp only [evalFromState, hp, h0, h1, ↓reduceIte, st', hph, hc0, hc1, hc2, hrest_eq,
          Option.bind_eq_bind, hbs, Option.bind_some, hle0, hle4, Phase.hist]
      refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
        hst_base.2.2.1, hst_base.2.2.2, hout0, houtl, hout, hle4', .done hist, hst'inv,
        (fun _ => hstep hp_ne), (fun h => absurd h.2 hne_err), (fun _ => hcont'),
        (fun h => absurd h hne_err), (fun h => absurd h hne_hdr),
        (fun hzero _ => absurd (hznil hzero hp_ne).1 hp_nhdr),
        Or.inl (Or.inl (hph' ▸ (by decide : 2 < gPhaseCheck.toNat)))⟩
    · have hb1f : b1.ok = false := Bool.eq_false_iff.mpr hb1ok
      obtain ⟨_, hraw72, hnone_tr⟩ := htr_bad hb1f
      have hph : phase' = gPhaseError := by simp [phase', hb1f]
      have h_err : st'.phase = gPhaseError := hph
      have hle4' : st'.phase.toNat ≤ 4 := h_err ▸ (by decide : gPhaseError.toNat ≤ 4)
      have hne_hdr : st'.phase ≠ gPhaseHeader :=
        h_err ▸ (by decide : gPhaseError ≠ gPhaseHeader)
      have hst'inv : MemberStateInv st' win .error := by
        have hc0 : gPhaseError ≠ gPhaseHeader := by decide
        have hc1 : gPhaseError ≠ gPhaseData := by decide
        have hc2 : gPhaseError ≠ gPhaseTrailer := by decide
        have hc3 : gPhaseError ≠ gPhaseCheck := by decide
        refine ⟨hle4', ?_⟩
        simp only [st', hph, hc0, hc1, hc2, hc3, ↓reduceIte]
        exact ⟨trivial, hbwf' hbwf, hzk⟩
      refine ⟨hd, h65, hin0, hbwf0, hc1_hi, hc1_lo, hc1_lohi, hst_base.1, hst_base.2.1,
        hst_base.2.2.1, hst_base.2.2.2, hout0, houtl, hout, hle4', .error, hst'inv,
        (fun h => absurd h_err h), ?_, (fun h => absurd h_err h), ?_,
        (fun h => absurd h hne_hdr), (fun _ h => absurd h_err h),
        Or.inl (Or.inl (h_err ▸ (by decide : 2 < gPhaseError.toNat)))⟩
      · rintro ⟨hne, _⟩
        exfalso
        have hbig := rest_length_bits (b := st.z.bits) (h1024 hne)
        omega
      · intro _
        have hnil := hcont hp_ne []
        simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hnil
        rw [hnil]
        exact evalFromState_of_trailer_none hp hnone_tr

theorem readMemberLoop_break {d : Slice UInt8} {src : Arr UInt8 65536} {st0 : GzSnap}
    {p0 : Phase} {pref suff : List Nat} {out : Nat} {c : Window 0 d.len}
    {st : GzSnap} {win : Arr UInt8 98304}
    (hinv : ReadMemberLoopInv d src st0 p0 pref suff out c st win)
    (hstop : ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat) :
    ReadMemberLoopInv d src st0 p0 pref [] out c st win := by
  rcases hinv with ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0,
    houtl, hout, hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, _⟩
  exact ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0, houtl, hout,
    hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, Or.inl hstop⟩

theorem readMember_post_of {d : Slice UInt8} {src : Arr UInt8 65536} {st0 st1 : GzSnap}
    {_win0 win1 : Arr UInt8 98304} {p0 : Phase} {pref : List Nat} {out : Nat}
    {c : Window 0 d.len}
    (hinv : ReadMemberLoopInv d src st0 p0 pref [] out c st1 win1)
    (hin1 : st1.inPos.toNat = c.lo) (hout1 : st1.outPos.toNat = out)
    (hinL1 : st1.inLen = st0.inLen) (heof1 : st1.eof = st0.eof) (hlim1 : st1.limit = st0.limit)
    (_hlim0 : st0.limit.toNat ≤ 98304) :
    ∃ p1 : Phase, ReadMemberPostOf st0 st1 src win1 p0 p1 := by
  rcases hinv with ⟨hd, _, _, _, hchi, hclo, hlohi, _, _, _, _, hout0, houtl, _, _, p1,
    hminv, hstep, herrN, hcont, herrE, hs0, hznil, hstop⟩
  have hstop' :
      ReadMemberStopped st0.eof (Window.rest d c).length st1.phase out st0.limit.toNat := by
    rcases hstop with hs | ⟨hne, _⟩
    · exact hs
    · exact absurd rfl hne
  have hrest : Window.rest d c = inBufSlice src st1.inPos.toNat st1.inLen.toNat := by
    simp only [Window.rest, hd, hchi, hin1, hinL1, inBufSlice]
  have hlen1 : st1.inLen.toNat = c.hi := by
    rw [hinL1, hchi]
  refine ⟨p1, heof1, hinL1, hlim1,
    (by
      rw [hin1, hlen1]
      exact hlohi),
    (by
      rw [hin1]
      exact hclo),
    (by
      rw [hout1]
      exact hout0),
    (by
      rw [hout1, congrArg UInt64.toNat hlim1]
      exact houtl),
    hminv,
    (fun hne => hout1 ▸ hstep hne), ?_, herrN, ?_, herrE, fun hp hh => ?_, fun hz hne => ?_⟩
  · simpa [hrest, hout1, hlim1] using hstop'
  · intro hne tail
    have heq := hcont hne tail
    simpa [unseenBits, hrest] using heq
  · rcases hs0 hp hh with ⟨hc, hz, hp0, hh0⟩
    exact ⟨UInt64.toNat_inj.mp (by rw [hin1, hc]), hz, hp0, hh0⟩
  · rcases hznil hz hne with ⟨hp, hs, hnil⟩
    exact ⟨hp, hs, by simpa [unseenBits, hrest] using hnil⟩

/-! ## `GunzipTraceOk`, `GunzipRunning`, and step/exit theorems -/

/-- Whether a `syscall 60` exit event has status zero on 64-bit (`[0]`) or 32-bit (`[0, 0]`). -/
def exitZero (e : Event) : Prop :=
  e.call.args = [0] ∨ e.call.args = [0, 0]

/-- `ExitEvents` extended with the exact `status = 0` check on the exit syscall. -/
def ExitEventsStatus (status : UInt64) (events : List Event) (w r : List UInt8) : Prop :=
  ExitEvents events w r ∧
  ∀ e ∈ events, e.call.name = .syscall 60 → (exitZero e ↔ status = 0)

theorem exitEvents_of_status {status : UInt64} {events : List Event} {w r : List UInt8}
    (h : ExitEventsStatus status events w r) : ExitEvents events w r := h.1

theorem exitEventsStatus_finish {e₁ e₂ : Event} {status : UInt64}
    (h₁ : e₁.call.name = .cfn "mp_flush") (h₂ : e₂.call.name = .syscall 60)
    (hargs : e₂.call.args = [status.toNat] ∨ e₂.call.args = [status.toNat, 0]) :
    ExitEventsStatus status [e₁, e₂] [] [] := by
  refine ⟨exitEvents_finish h₁ h₂, fun e he hcall => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simp [h₁] at hcall
  · rcases hargs with ha | ha <;> simp [exitZero, ha, ← UInt64.toNat_inj]

theorem exitEventsStatus_append_left {status : UInt64} {a b : List Event}
    {w₁ w₂ r₁ r₂ : List UInt8}
    (ha : PureEvents a w₁ r₁) (hb : ExitEventsStatus status b w₂ r₂) :
    ExitEventsStatus status (a ++ b) (w₁ ++ w₂) (r₁ ++ r₂) := by
  refine ⟨exitEvents_append_left ha hb.1, fun e he hcall => ?_⟩
  rcases List.mem_append.mp he with h | h
  · exact absurd hcall (ha.1 e h)
  · exact hb.2 e h hcall

/-- **The prefix-closed trace property of `gunzip` under RFC 1952.** No event occurs after
`exit`, `exit` with status `0` guarantees non-empty input decoding via `Spec.gunzip` to `writes`,
and any non-zero `exit` guarantees either empty input or `Spec.gunzip` returning `none`. -/
def GunzipTraceOk (trace : List Event) : Prop :=
  (∀ before e after,
    trace = before ++ e :: after → e.call.name = .syscall 60 → after = []) ∧
  (∀ e ∈ trace, e.call.name = .syscall 60 →
    (exitZero e → reads trace ≠ [] ∧ Spec.gunzip (reads trace) = some (writes trace)) ∧
    (¬ exitZero e → reads trace = [] ∨ Spec.gunzip (reads trace) = none))

theorem gunzipTraceOk_nil : GunzipTraceOk [] := by
  constructor
  · intro before e after heq _
    cases before <;> cases heq
  · intro _ he
    cases he

theorem gunzipTraceOk_prefixClosed : Trace.PrefixClosed GunzipTraceOk := by
  rintro trace trace' ⟨suf, rfl⟩ ⟨hnoAfter, hdone⟩
  refine ⟨fun before e after heq hex => ?_, fun e hemem hex => ?_⟩
  · have := hnoAfter before e (after ++ suf) (by simp [heq]) hex
    simp_all
  · obtain ⟨before, after, hsplit⟩ := List.mem_iff_append.mp hemem
    have hnil := hnoAfter before e (after ++ suf) (by simp [hsplit]) hex
    have hsuf : suf = [] := (List.append_eq_nil_iff.mp hnil).2
    subst hsuf
    simpa using hdone e (by simpa using hemem) hex

/-- Witness payload of `GunzipRunning` at fixed `(pastMember, prefixOut, curOut, p)`. -/
def GunzipRunningAt (st : GzSnap) (inbuf : Arr UInt8 65536) (win : Arr UInt8 98304)
    (crc size : UInt64) (trace : List Event)
    (pastMember : Bool) (prefixOut curOut : List UInt8) (p : Phase) : Prop :=
  writes trace = prefixOut ++ curOut ∧
  p.hist = curOut ∧
  crc = crcFold 0xFFFFFFFF curOut ∧
  size.toNat = curOut.length % 2 ^ 64 ∧
  MemberStateInv st win p ∧
  (reads trace ≠ [] ↔
    pastMember = true ∨ st.phase ≠ gPhaseHeader ∨ st.headState.toNat ≠ 0 ∨
      unseenBits inbuf st ≠ []) ∧
  (pastMember = true → st.phase = gPhaseHeader → st.headState.toNat = 0 →
    unseenBits inbuf st ≠ []) ∧
  (∀ tail : List UInt8,
    Spec.gunzip (reads trace ++ tail) =
      tailGunzip prefixOut st p (unseenBits inbuf st ++ Spec.bitsOf tail))

/-- **The decompressor's running invariant between steps.** -/
def GunzipRunning (st : GzSnap) (inbuf : Arr UInt8 65536) (win : Arr UInt8 98304)
    (crc size : UInt64) (trace : List Event) : Prop :=
  NoExit trace ∧
  st.inLen.toNat ≤ 65536 ∧ st.inPos.toNat ≤ st.inLen.toNat ∧
  st.outPos.toNat ≤ 32768 ∧ st.limit.toNat = st.outPos.toNat + 65536 ∧
  st.phase.toNat ≤ 2 ∧
  ∃ (pastMember : Bool) (prefixOut curOut : List UInt8) (p : Phase),
    GunzipRunningAt st inbuf win crc size trace pastMember prefixOut curOut p

theorem gunzipTraceOk_of_running {st : GzSnap} {inbuf : Arr UInt8 65536}
    {win : Arr UInt8 98304} {crc size : UInt64} {trace : List Event}
    (hr : GunzipRunning st inbuf win crc size trace) : GunzipTraceOk trace := by
  have hno := hr.1
  refine ⟨fun before e after heq hex => ?_, fun e he hex => ?_⟩
  · have hmem : e ∈ trace := by
      rw [heq]
      simp
    exact absurd hex (hno e hmem)
  · exact absurd hex (hno e he)

theorem gunzipRunning_init {st : GzSnap} {inbuf : Arr UInt8 65536} {win : Arr UInt8 98304}
    {crc size : UInt64} {events : List Event}
    (hp : st.phase = gPhaseHeader) (hhs : st.headState = 0) (hhf : st.headFlg = 0)
    (hhk : st.headSkip = 0) (hblk : st.z.block = ⟨modeHeader, false, 0⟩)
    (hk : CodesInv st.z.codes) (hb : st.z.bits = ⟨0, 0, true⟩)
    (hinp : st.inPos = 0) (hinl : st.inLen = 0)
    (hout : st.outPos = 0) (hlim : st.limit = 65536)
    (hcrc : crc = 4294967295) (hsz : size = 0)
    (hpe : PureEvents events [] []) :
    GunzipRunning st inbuf win crc size events := by
  have hus : unseenBits inbuf st = [] := by
    simp [unseenBits, inBufSlice, hinp, hinl, hb, BitBuf.stream, BitBuf.bytesBits, BitBuf.toBits]
  have hminv : MemberStateInv st win (.header []) := by
    refine ⟨hp ▸ (by decide : gPhaseHeader.toNat ≤ 4), ?_⟩
    simp only [hp, ↓reduceIte]
    refine ⟨?_, ?_, hblk, hk, ?_, trivial, WindowMatches.init win, ?_, ?_⟩
    · rw [hhs, hhf, hhk]
      exact validHeaderState_init
    · simp [hhs]
    · simp [hout]
    · rw [hb]
      exact ⟨by decide, by decide⟩
    · simp [hb]
  refine ⟨hpe.1, by simp [hinl], by simp [hinp, hinl], by simp [hout],
    by simp [hout, hlim], hp ▸ (by decide : gPhaseHeader.toNat ≤ 2),
    false, [], [], .header [], by simp [hpe.2.1], rfl, ?_, by simp [hsz], hminv, ?_,
    (fun h => by cases h), fun tail => ?_⟩
  · simp [hcrc, crcFold]
  · refine ⟨fun hr => absurd hpe.2.2 hr, ?_⟩
    rintro (h | h | h | h)
    · cases h
    · exact absurd hp h
    · simp [hhs] at h
    · exact absurd hus h
  · simp only [Spec.gunzip, hpe.2.2, List.nil_append, tailGunzip_init [] _ hp hhs, hus,
      List.nil_append]

private theorem gunzip_append_reads {readsTrace : List UInt8}
    {prefixOut : List UInt8} {st : GzSnap} {p : Phase} {uBits : List Bool}
    (hgun : ∀ tail : List UInt8,
      Spec.gunzip (readsTrace ++ tail) = tailGunzip prefixOut st p (uBits ++ Spec.bitsOf tail))
    (newlyRead : List UInt8) :
    ∀ tail : List UInt8,
      Spec.gunzip ((readsTrace ++ newlyRead) ++ tail) =
        tailGunzip prefixOut st p ((uBits ++ Spec.bitsOf newlyRead) ++ Spec.bitsOf tail) := by
  intro tail
  rw [List.append_assoc, hgun (newlyRead ++ tail), Spec.bitsOf, List.flatMap_append,
    ← Spec.bitsOf, ← Spec.bitsOf, List.append_assoc]

private theorem exitEvents_noAfter {trace events : List Event} {w r : List UInt8}
    (hno : NoExit trace) (hex : ExitEvents events w r) :
    ∀ before e after, trace ++ events = before ++ e :: after → e.call.name = .syscall 60 →
      after = [] := by
  intro before e after heq hcall
  rcases List.append_eq_append_iff.mp heq with ⟨s, -, heveq⟩ | ⟨s, hteq, heveq⟩
  · exact hex.1 s e after heveq hcall
  · cases s with
    | nil =>
      simp only [List.nil_append] at heveq
      exact hex.1 [] e after heveq.symm hcall
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heveq
      have hmem : e ∈ trace := by
        rw [hteq, heveq.1]
        simp
      exact absurd hcall (hno e hmem)

/-- Transition after reading `newlyRead` input bytes into `inbuf1` and `st_in` (preserving
non-input fields of `st0`). -/
def SameNonInput (st0 st1 : GzSnap) : Prop :=
  st1.phase = st0.phase ∧ st1.headState = st0.headState ∧ st1.headFlg = st0.headFlg ∧
  st1.headSkip = st0.headSkip ∧ st1.z = st0.z ∧ st1.outPos = st0.outPos ∧
  st1.limit = st0.limit ∧ st1.wantCrc = st0.wantCrc ∧ st1.wantSize = st0.wantSize

private theorem evalFromState_sameNonInput {st0 st1 : GzSnap} (hs : SameNonInput st0 st1) :
    evalFromState st1 = evalFromState st0 := by
  funext p bits
  rcases hs with ⟨hp, hhs, hhf, hhk, _, _, _, hwc, hws⟩
  simp only [evalFromState, hp, hhs, hhf, hhk, hwc, hws]

private theorem tailGunzip_sameNonInput {prefixOut : List UInt8} {st0 st1 : GzSnap}
    (hs : SameNonInput st0 st1) :
    tailGunzip prefixOut st1 = tailGunzip prefixOut st0 := by
  funext p bits
  have hev := evalFromState_sameNonInput hs
  rcases hs with ⟨hp, hhs, _, _, _, _, _, _, _⟩
  simp only [tailGunzip, hp, hhs, hev]

theorem memberStateInv_sameNonInput {st0 st1 : GzSnap} {win : Arr UInt8 98304}
    {p : Phase} (hs : SameNonInput st0 st1) (hm : MemberStateInv st0 win p) :
    MemberStateInv st1 win p := by
  rcases hs with ⟨hp, hhs, hhf, hhk, hz, ho, _, hwc, hws⟩
  simpa [MemberStateInv, hp, hhs, hhf, hhk, hz, ho, hwc, hws] using hm

private theorem stepOut_added_of {st0 st1 : GzSnap} {win1 : Arr UInt8 98304}
    {p0 p1 : Phase} {curOut : List UInt8}
    (hminv1 : MemberStateInv st1 win1 p1) (hne : st1.phase ≠ gPhaseError)
    (hp0hist : p0.hist = curOut)
    (hstep : st1.phase ≠ gPhaseError → Phase.StepOut p0 p1 st0.outPos.toNat st1.outPos.toNat) :
    ∃ add', p1.hist = curOut ++ add' ∧ st1.outPos.toNat = st0.outPos.toNat + add'.length := by
  have hp1ne : p1 ≠ .error := memberStateInv_ne_error_of_phase hminv1 hne
  have hs := hstep hne
  cases p1 with
  | error => exact absurd rfl hp1ne
  | header _ | stored _ _ _ | codes _ _ _ _ | done _ =>
    simp only [Phase.StepOut, hp0hist] at hs
    exact hs

private theorem reads_of_st1_nonempty {st_in st1 : GzSnap} {inbuf0 inbuf1 : Arr UInt8 65536}
    {st0 : GzSnap} {trace : List Event} {newlyRead1 : List UInt8} {pastMember : Bool}
    (hsame : SameNonInput st0 st_in)
    (hus1 : unseenBits inbuf1 st_in = unseenBits inbuf0 st0 ++ Spec.bitsOf newlyRead1)
    (hinl : st1.inLen = st_in.inLen)
    (hne_err : st1.phase ≠ gPhaseError)
    (hrreads : reads trace ≠ [] ↔
      pastMember = true ∨ st0.phase ≠ gPhaseHeader ∨ st0.headState.toNat ≠ 0 ∨
        unseenBits inbuf0 st0 ≠ [])
    (hstay0 : st1.phase = gPhaseHeader → st1.headState.toNat = 0 →
      st1.inPos = st_in.inPos ∧ st1.z.bits = st_in.z.bits ∧
      st_in.phase = gPhaseHeader ∧ st_in.headState.toNat = 0)
    (hznil1 : st_in.phase = gPhaseHeader ∧ st_in.headState.toNat = 0 ∧
      unseenBits inbuf1 st_in = [] →
      st1.phase ≠ gPhaseError →
      st1.phase = gPhaseHeader ∧ st1.headState.toNat = 0 ∧ unseenBits inbuf1 st1 = []) :
    reads trace ++ newlyRead1 ≠ [] ↔
      pastMember = true ∨ st1.phase ≠ gPhaseHeader ∨ st1.headState.toNat ≠ 0 ∨
        unseenBits inbuf1 st1 ≠ [] := by
  constructor
  · intro hne
    by_cases hp1 : st1.phase = gPhaseHeader
    · by_cases hhs1 : st1.headState.toNat = 0
      · obtain ⟨hin_eq, hb_eq, hp_eq, hhs_eq⟩ := hstay0 hp1 hhs1
        have hus_eq : unseenBits inbuf1 st1 = unseenBits inbuf1 st_in := by
          simp only [unseenBits, hin_eq, hinl, hb_eq]
        rw [hus_eq, hus1]
        rcases append_ne_nil_iff.mp hne with htr | hnr
        · rcases hrreads.mp htr with h | h | h | h
          · exact Or.inl h
          · exact absurd (hsame.1 ▸ hp_eq) h
          · exact absurd (hsame.2.1 ▸ hhs_eq) h
          · exact Or.inr (Or.inr (Or.inr fun e => h (List.append_eq_nil_iff.mp e).1))
        · exact Or.inr (Or.inr (Or.inr fun e =>
            hnr (bitsOf_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).2)))
      · exact Or.inr (Or.inr (Or.inl hhs1))
    · exact Or.inr (Or.inl hp1)
  · intro hcond
    by_cases hnil : reads trace ++ newlyRead1 = []
    · exfalso
      have hrt : reads trace = [] := (List.append_eq_nil_iff.mp hnil).1
      have hnr : newlyRead1 = [] := (List.append_eq_nil_iff.mp hnil).2
      have hnr0 : ¬ (pastMember = true ∨ st0.phase ≠ gPhaseHeader ∨
          st0.headState.toNat ≠ 0 ∨ unseenBits inbuf0 st0 ≠ []) :=
        fun h => hrreads.mpr h hrt
      have hpm : pastMember = false := Bool.eq_false_iff.mpr fun h => hnr0 (Or.inl h)
      have hph0 : st0.phase = gPhaseHeader :=
        Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inl h))
      have hhs0 : st0.headState.toNat = 0 :=
        Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inr (Or.inl h)))
      have hus0 : unseenBits inbuf0 st0 = [] :=
        Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inr (Or.inr h)))
      have hus_in : unseenBits inbuf1 st_in = [] := by
        simp [hus1, hus0, hnr, Spec.bitsOf]
      obtain ⟨h1, h2, h3⟩ :=
        hznil1 ⟨hsame.1.symm ▸ hph0, hsame.2.1.symm ▸ hhs0, hus_in⟩ hne_err
      rcases hcond with h | h | h | h
      · rw [hpm] at h
        cases h
      · exact h h1
      · exact h h2
      · exact h h3
    · exact hnil

private theorem unseenBits_in_ne_of_reads {st0 st_in : GzSnap} {inbuf0 inbuf1 : Arr UInt8 65536}
    {trace : List Event} {newlyRead1 : List UInt8} {pastMember : Bool}
    (hsame : SameNonInput st0 st_in)
    (hus1 : unseenBits inbuf1 st_in = unseenBits inbuf0 st0 ++ Spec.bitsOf newlyRead1)
    (hrreads : reads trace ≠ [] ↔
      pastMember = true ∨ st0.phase ≠ gPhaseHeader ∨ st0.headState.toNat ≠ 0 ∨
        unseenBits inbuf0 st0 ≠ [])
    (hpastne : pastMember = true → st0.phase = gPhaseHeader → st0.headState.toNat = 0 →
      unseenBits inbuf0 st0 ≠ [])
    (hne : reads trace ++ newlyRead1 ≠ []) :
    unseenBits inbuf1 st_in ≠ [] ∨ st_in.phase ≠ gPhaseHeader ∨
      st_in.headState.toNat ≠ 0 := by
  by_cases hp_in : st_in.phase = gPhaseHeader
  · by_cases hs_in : st_in.headState.toNat = 0
    · rcases append_ne_nil_iff.mp hne with htr | hnr
      · rcases hrreads.mp htr with h | h | h | h
        · left
          rw [hus1]
          have := hpastne h (hsame.1 ▸ hp_in) (hsame.2.1 ▸ hs_in)
          intro e
          exact this (List.append_eq_nil_iff.mp e).1
        · exact Or.inr (Or.inl (hsame.1.symm ▸ h))
        · exact Or.inr (Or.inr (hsame.2.1.symm ▸ h))
        · left
          rw [hus1]
          intro e
          exact h (List.append_eq_nil_iff.mp e).1
      · left
        rw [hus1]
        intro e
        exact hnr (bitsOf_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).2)
    · exact Or.inr (Or.inr hs_in)
  · exact Or.inr (Or.inl hp_in)

/-- Advance `GunzipRunning` after `readMember`, `crcRange`, `stage`, `putByte`s, `slide`, and an
optional 1-byte EOF peek when `status ≥ 256` (no exit). -/
theorem gunzipRunning_step_continue {st0 st_in st1 st2 : GzSnap}
    {inbuf0 inbuf1 inbuf2 : Arr UInt8 65536} {win0 win1 win2 : Arr UInt8 98304}
    {crc0 crc1 size0 size1 : UInt64} {trace events1 events2 events3 : List Event}
    {newlyRead1 newlyRead2 added : List UInt8} {p0 p1 : Phase}
    {pastMember : Bool} {prefixOut curOut : List UInt8}
    (hr : GunzipRunning st0 inbuf0 win0 crc0 size0 trace)
    (hpast : GunzipRunningAt st0 inbuf0 win0 crc0 size0 trace pastMember prefixOut curOut p0)
    (hsame : SameNonInput st0 st_in)
    (h1len : st_in.inLen.toNat ≤ 65536) (_h1pos : st_in.inPos.toNat ≤ st_in.inLen.toNat)
    (hus1 : unseenBits inbuf1 st_in = unseenBits inbuf0 st0 ++ Spec.bitsOf newlyRead1)
    (hpe1 : PureEvents events1 [] newlyRead1)
    (hrm : ReadMemberPostOf st_in st1 inbuf1 win1 p0 p1)
    (hne_err : st1.phase ≠ gPhaseError)
    (hadded : added = WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat)
    (hpe2 : PureEvents events2 added [])
    (hcrc1 : crc1.toNat = (crcFold crc0 added).toNat)
    (hsize1 : size1.toNat = (size0.toNat + added.length) % 2 ^ 64)
    (hpe3 : PureEvents events3 [] newlyRead2)
    (hcont_branch :
      (st1.phase = gPhaseCheck ∧
        st1.wantCrc.toNat = (crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
        st1.wantSize.toNat = size1.toNat % 2 ^ 32 ∧
        unseenBits inbuf2 st2 ≠ [] ∧
        st2.inLen.toNat ≤ 65536 ∧ st2.inPos.toNat ≤ st2.inLen.toNat ∧
        st2.phase = gPhaseHeader ∧ st2.headState = 0 ∧ st2.headFlg = 0 ∧ st2.headSkip = 0 ∧
        st2.z.block = ⟨modeHeader, false, 0⟩ ∧ CodesInv st2.z.codes ∧
        st2.z.bits = st1.z.bits ∧
        st2.outPos = 0 ∧ st2.limit = 65536 ∧
        ∀ tail : List UInt8,
          unseenBits inbuf2 st2 ++ Spec.bitsOf tail =
            unseenBits inbuf1 st1 ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail) ∨
      (st1.phase.toNat ≤ 2 ∧
        st2.phase = st1.phase ∧ st2.headState = st1.headState ∧ st2.headFlg = st1.headFlg ∧
        st2.headSkip = st1.headSkip ∧ st2.z = st1.z ∧
        st2.inPos = st1.inPos ∧ st2.inLen = st1.inLen ∧ st2.eof = st1.eof ∧
        st2.wantCrc = st1.wantCrc ∧ st2.wantSize = st1.wantSize ∧
        st2.outPos.toNat ≤ 32768 ∧ st2.limit.toNat = st2.outPos.toNat + 65536 ∧
        inbuf2 = inbuf1 ∧ newlyRead2 = [] ∧ events3 = [] ∧
        WindowMatches p1.hist st2.outPos.toNat win2)) :
    GunzipRunning st2 inbuf2 win2
      (if st1.phase = gPhaseCheck then 4294967295 else crc1)
      (if st1.phase = gPhaseCheck then 0 else size1)
      (trace ++ events1 ++ events2 ++ events3) := by
  rcases hr with ⟨hno, _, _, _, _, hple2, _⟩
  rcases hpast with ⟨hwtr, hp0hist, hcrc0, hsz0, hminv0, hrreads, hpastne, hgun⟩
  rcases hrm with ⟨_, hinL1, _, h1pos1, _, _, _, hminv1, hstep1, _, _, hcont1,
    _, hstay0, hznil1⟩
  have hno' : NoExit (trace ++ events1 ++ events2 ++ events3) := by
    simp only [List.append_assoc]
    exact noExit_append.mpr
      ⟨hno, noExit_append.mpr ⟨hpe1.1, noExit_append.mpr ⟨hpe2.1, hpe3.1⟩⟩⟩
  have hreads_ev : reads (trace ++ events1 ++ events2 ++ events3) =
      reads trace ++ newlyRead1 ++ newlyRead2 := by
    simp [reads_append, hpe1.2.2, hpe2.2.2, hpe3.2.2, List.append_assoc]
  have hwrites_ev : writes (trace ++ events1 ++ events2 ++ events3) =
      prefixOut ++ curOut ++ added := by
    simp [writes_append, hwtr, hpe1.2.1, hpe2.2.1, hpe3.2.1, List.append_assoc]
  rcases stepOut_added_of hminv1 hne_err hp0hist hstep1 with ⟨add', hp1hist, hout_eq1⟩
  have hwm1 : WindowMatches (curOut ++ add') st1.outPos.toNat win1 := by
    simpa [hp1hist] using memberStateInv_window hminv1 hne_err
  have hwm0_len : st_in.outPos.toNat ≤ curOut.length := by
    have hne0 : st0.phase ≠ gPhaseError := by
      intro e
      rw [e] at hple2
      simp [gPhaseError] at hple2
    have hw0 := memberStateInv_window hminv0 hne0
    simpa [hsame.2.2.2.2.2.1, hp0hist] using hw0.leLen
  have hadd_eq : added = add' := by
    rw [hadded]
    exact hwm1.slice_eq hwm0_len hout_eq1
  subst hadd_eq
  have hcrc1_eq : crc1 = crcFold 0xFFFFFFFF (curOut ++ added) := by
    apply UInt64.toNat_inj.mp
    rw [hcrc1, crcFold_append, hcrc0]
  have hsz1_eq : size1.toNat = (curOut ++ added).length % 2 ^ 64 := by
    rw [hsize1, hsz0, List.length_append, Nat.mod_add_mod]
  have hreads_ne_st1 := reads_of_st1_nonempty hsame hus1 hinL1 hne_err hrreads hstay0 hznil1
  rcases hcont_branch with
      ⟨hchk, hcrc_match, hsz_match, hus2_ne, h2len, h2pos, h2ph, h2hs, h2hf, h2hk, h2blk, h2k,
        h2b, h2out, h2lim, hus2_eq⟩ |
      ⟨hle2, h2ph, h2hs, h2hf, h2hk, h2z, h2inp, h2inl, h2eof, h2wc, h2ws, h2out, h2lim,
        hinbuf2, hnr2, hev3, hwm2⟩
  · have hinv2 : MemberStateInv st2 win2 (.header []) := by
      refine ⟨h2ph ▸ (by decide : gPhaseHeader.toNat ≤ 4), ?_⟩
      simp only [h2ph, ↓reduceIte, h2hs, h2hf, h2hk, h2blk, h2out]
      have hbwf1 : st1.z.bits.Wf := memberStateInv_wf hminv1
      have hbok1 : st1.z.bits.ok = true :=
        memberStateInv_bits_ok hminv1 (hchk ▸ (by decide : gPhaseCheck.toNat ≤ 3))
      exact ⟨validHeaderState_init, by decide, trivial, h2k, by simp, trivial,
        WindowMatches.init win2, h2b ▸ hbwf1, h2b ▸ hbok1⟩
    refine ⟨hno', h2len, h2pos, by simp [h2out], by simp [h2out, h2lim],
      h2ph ▸ (by decide : gPhaseHeader.toNat ≤ 2), true, prefixOut ++ curOut ++ added, [],
      .header [], ?_, rfl, ?_, by simp [hchk], hinv2, ?_, (fun _ _ _ => hus2_ne), fun tail => ?_⟩
    · simpa [List.append_assoc] using hwrites_ev
    · simp [hchk, crcFold]
    · have hne1 : reads trace ++ newlyRead1 ≠ [] := by
        apply hreads_ne_st1.mpr
        right
        left
        rw [hchk]
        decide
      have hne12 : reads (trace ++ events1 ++ events2 ++ events3) ≠ [] := by
        rw [hreads_ev]
        intro hnil
        exact hne1 (List.append_eq_nil_iff.mp hnil).1
      exact ⟨fun _ => Or.inl rfl, fun _ => hne12⟩
    · have hreads_cat : reads (trace ++ events1 ++ events2 ++ events3) ++ tail =
          (reads trace ++ (newlyRead1 ++ newlyRead2)) ++ tail := by
        rw [hreads_ev]
        simp only [List.append_assoc]
      rw [hreads_cat, gunzip_append_reads hgun (newlyRead1 ++ newlyRead2) tail, List.append_assoc]
      have hs0 := tailGunzip_sameNonInput (prefixOut := prefixOut) hsame
      rw [← hs0]
      have hne1 : reads trace ++ newlyRead1 ≠ [] := by
        apply hreads_ne_st1.mpr
        right
        left
        rw [hchk]
        decide
      have hus1_ne := unseenBits_in_ne_of_reads hsame hus1 hrreads hpastne hne1
      have hn_cond :
          unseenBits inbuf1 st_in ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail ≠ [] ∨
            st_in.phase ≠ gPhaseHeader ∨ st_in.headState.toNat ≠ 0 := by
        rcases hus1_ne with h | h | h
        · left
          intro e
          exact h (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).1
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hcrc32 : st1.wantCrc.toNat = Spec.crc32 (curOut ++ added) := by
        rw [hcrc_match, hcrc1_eq]
        exact crc32_of_crcFold (curOut ++ added)
      have hsz32 : st1.wantSize.toNat = (curOut ++ added).length % 2 ^ 32 := by
        rw [hsz_match, hsz1_eq]
        exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩
      have hbits_cat :
          unseenBits inbuf0 st0 ++ (Spec.bitsOf (newlyRead1 ++ newlyRead2) ++ Spec.bitsOf tail) =
            unseenBits inbuf1 st_in ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail := by
        rw [hus1, Spec.bitsOf, List.flatMap_append, ← Spec.bitsOf, ← Spec.bitsOf]
        simp only [List.append_assoc]
      have hev_eq :
          evalFromState st_in p0
              (unseenBits inbuf1 st_in ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail) =
            evalFromState st1 p1 (unseenBits inbuf2 st2 ++ Spec.bitsOf tail) := by
        have hev0 := hcont1 hne_err (newlyRead2 ++ tail)
        rw [Spec.bitsOf, List.flatMap_append, ← Spec.bitsOf, ← Spec.bitsOf] at hev0
        have hevL :
            unseenBits inbuf1 st_in ++ (Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail) =
              unseenBits inbuf1 st_in ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail := by
          simp only [List.append_assoc]
        have hevR :
            unseenBits inbuf1 st1 ++ (Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail) =
              unseenBits inbuf2 st2 ++ Spec.bitsOf tail := by
          simp only [hus2_eq, List.append_assoc]
        rw [hevL, hevR] at hev0
        exact hev0
      rw [hbits_cat]
      have hchk_nhdr : st1.phase ≠ gPhaseHeader :=
      hchk ▸ (by decide : gPhaseCheck ≠ gPhaseHeader)
      rw [tailGunzip_of_eval_eq hn_cond (Or.inr (Or.inl hchk_nhdr)) hev_eq]
      simpa [List.append_assoc, hp1hist] using
        tailGunzip_finish_next (p := p1) hchk (by simpa [hp1hist] using hcrc32)
          (by simpa [hp1hist] using hsz32) h2ph h2hs
          (fun e => hus2_ne (List.append_eq_nil_iff.mp e).1)
  · have hne_chk : st1.phase ≠ gPhaseCheck := by
      intro e
      rw [e] at hle2
      simp [gPhaseCheck] at hle2
    simp only [hne_chk, ↓reduceIte]
    have hinv2 : MemberStateInv st2 win2 p1 := by
      rcases hminv1 with ⟨_, h1⟩
      refine ⟨?_, ?_⟩
      · rw [h2ph]
        omega
      · simp only [h2ph]
        split at h1 <;> rename_i hc0
        · simp only [hc0, ↓reduceIte]
          obtain ⟨hvh1, hs17, hzblk1, hzk1, hout1, hp1, _, hbwf1, hbok1⟩ := h1
          have hout2 : st2.outPos.toNat = 0 := by
            have : p1.hist.length = 0 := by simp [hp1, Phase.hist]
            have hle_out := hwm2.leLen
            omega
          exact ⟨by simpa [h2hs, h2hf, h2hk] using hvh1,
            by simpa [h2hs] using hs17,
            by simpa [h2z] using hzblk1,
            by simpa [h2z] using hzk1, hout2, hp1, by simpa [hp1, Phase.hist, hout2] using hwm2,
            by simpa [h2z] using hbwf1, by simpa [h2z] using hbok1⟩
        · split at h1 <;> rename_i hc1
          · simp only [hc1, ↓reduceIte]
            obtain ⟨hb1, hb2, hpne1, hpd1, hstinv1⟩ := h1
            have h2o9 : st2.outPos.toNat ≤ 98304 := by omega
            have hstinv2 :
                StateInv st2.z.bits st2.z.block st2.z.codes win2 st2.outPos.toNat p1 := by
              cases hstinv1 with
              | header a b c _ e _ =>
                simpa [h2z] using StateInv.header a b c h2o9 e (by simpa [Phase.hist] using hwm2)
              | stored a b c _ e f g _ =>
                have hwm2' := hwm2
                dsimp only [Phase.hist] at hwm2'
                simpa [h2z] using StateInv.stored a b c h2o9 e f g hwm2'
              | codes a b c _ e f g _ =>
                have hwm2' := hwm2
                dsimp only [Phase.hist] at hwm2'
                simpa [h2z] using StateInv.codes a b c h2o9 e f g hwm2'
              | done a b c _ e _ =>
                simpa [h2z] using StateInv.done a b c h2o9 e (by simpa [Phase.hist] using hwm2)
              | error => exact absurd rfl hpne1
            exact ⟨by simpa [h2z] using hb1, by simpa [h2z] using hb2, hpne1, hpd1, hstinv2⟩
          · split at h1 <;> rename_i hc2
            · simp only [hc2, ↓reduceIte]
              obtain ⟨hist, rfl, hstinv1⟩ := h1
              have h2o9 : st2.outPos.toNat ≤ 98304 := by omega
              refine ⟨hist, rfl, ?_⟩
              cases hstinv1 with
              | done a b c _ e _ =>
                simpa [h2z] using StateInv.done a b c h2o9 e (by simpa [Phase.hist] using hwm2)
            · exact absurd h1.1 hne_err
    refine ⟨hno',
      (by
        rw [h2inl, hinL1]
        exact h1len),
      (by
        rw [h2inp, h2inl]
        exact h1pos1),
      h2out, h2lim, ?_, pastMember, prefixOut, curOut ++ added, p1,
      (by simpa [List.append_assoc] using hwrites_ev), hp1hist, hcrc1_eq, hsz1_eq, hinv2,
      ?_, ?_, ?_⟩
    · rw [h2ph]
      exact hle2
    · simp only [hreads_ev, hnr2, List.append_nil, unseenBits, h2ph, h2hs, h2inp, h2inl, h2z,
        hinbuf2]
      simpa [unseenBits] using hreads_ne_st1
    · intro hp hph hhs
      rw [h2ph] at hph
      rw [h2hs] at hhs
      obtain ⟨hin, hb, hp0, hh0⟩ := hstay0 hph hhs
      have hus_eq : unseenBits inbuf2 st2 = unseenBits inbuf1 st_in := by
        simp only [unseenBits, hinbuf2, h2inp, hin, h2inl, hinL1, h2z, hb]
      rw [hus_eq, hus1]
      have hus0 := hpastne hp (hsame.1 ▸ hp0) (hsame.2.1 ▸ hh0)
      intro hnil
      exact hus0 (List.append_eq_nil_iff.mp hnil).1
    · intro tail
      rw [hreads_ev, hnr2, List.append_nil, gunzip_append_reads hgun newlyRead1 tail]
      have hs0 := tailGunzip_sameNonInput (prefixOut := prefixOut) hsame
      have hst2_eq : evalFromState st2 = evalFromState st1 := by
        funext p' bits'
        simp only [evalFromState, h2ph, h2hs, h2hf, h2hk, h2wc, h2ws]
      have ht2_eq : tailGunzip prefixOut st2 = tailGunzip prefixOut st1 := by
        funext p' bits'
        simp only [tailGunzip, h2ph, h2hs, hst2_eq]
      have hus2_eq : unseenBits inbuf2 st2 = unseenBits inbuf1 st1 := by
        simp only [unseenBits, hinbuf2, h2inp, h2inl, h2z]
      rw [← hus1, ← hs0, ht2_eq, hus2_eq]
      by_cases hshort : st1.phase = gPhaseHeader ∧ st1.headState.toNat = 0 ∧
          unseenBits inbuf1 st1 ++ Spec.bitsOf tail = []
      · obtain ⟨hp1, hs1, hnil1⟩ := hshort
        have hus1_nil := (List.append_eq_nil_iff.mp hnil1).1
        have htail_nil := bitsOf_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil1).2
        obtain ⟨hin_eq, hb_eq, hp0, hs0'⟩ := hstay0 hp1 hs1
        have hus_in_nil : unseenBits inbuf1 st_in = [] := by
          simpa [unseenBits, hin_eq, hinL1, hb_eq] using hus1_nil
        simp [tailGunzip, hp1, hs1, hus1_nil, htail_nil, hp0, hs0', hus_in_nil, Spec.bitsOf]
      · have hshort0 : ¬ (st_in.phase = gPhaseHeader ∧ st_in.headState.toNat = 0 ∧
            unseenBits inbuf1 st_in ++ Spec.bitsOf tail = []) := by
          rintro ⟨hp_in, hs_in, hnil_in⟩
          have hus_in := (List.append_eq_nil_iff.mp hnil_in).1
          have htail := (List.append_eq_nil_iff.mp hnil_in).2
          obtain ⟨hp1, hs1, hus1_nil⟩ := hznil1 ⟨hp_in, hs_in, hus_in⟩ hne_err
          exact hshort ⟨hp1, hs1, by simp [hus1_nil, htail]⟩
        simp only [tailGunzip, hshort, hshort0, ↓reduceIte, hcont1 hne_err tail]

/-- Finish `GunzipTraceOk` when `gunzipStep` terminates with `finish status`. -/
theorem gunzipRunning_step_exit {st0 st_in st1 : GzSnap}
    {inbuf0 inbuf1 : Arr UInt8 65536} {win0 win1 : Arr UInt8 98304}
    {crc0 crc1 size0 size1 status : UInt64}
    {trace events1 events2 events3 events4 : List Event}
    {newlyRead1 w2 : List UInt8} {p0 p1 : Phase}
    {pastMember : Bool} {prefixOut curOut : List UInt8}
    (hr : GunzipRunning st0 inbuf0 win0 crc0 size0 trace)
    (hpast : GunzipRunningAt st0 inbuf0 win0 crc0 size0 trace pastMember prefixOut curOut p0)
    (hsame : SameNonInput st0 st_in)
    (hus1 : unseenBits inbuf1 st_in = unseenBits inbuf0 st0 ++ Spec.bitsOf newlyRead1)
    (hpe1 : PureEvents events1 [] newlyRead1)
    (hrm : ReadMemberPostOf st_in st1 inbuf1 win1 p0 p1)
    (hpe2 : PureEvents events2 w2 [])
    (hcrc1 : st1.phase ≠ gPhaseError →
      crc1.toNat = (crcFold crc0 (WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat)).toNat ∧
      size1.toNat =
        (size0.toNat + (WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat).length) % 2 ^ 64)
    (hpe3 : PureEvents events3 [] [])
    (hex4 : ExitEventsStatus status events4 [] [])
    (hexit_branch :
      (st1.phase = gPhaseError ∧ status = 1) ∨
      (st1.phase = gPhaseCheck ∧
        ¬ (st1.wantCrc.toNat = (crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
           st1.wantSize.toNat = size1.toNat % 2 ^ 32) ∧
        status = 2) ∨
      (st1.phase = gPhaseCheck ∧
        st1.wantCrc.toNat = (crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
        st1.wantSize.toNat = size1.toNat % 2 ^ 32 ∧
        status = 0 ∧ st1.inPos = st1.inLen ∧ st1.z.bits.count.toNat < 8 ∧
        w2 = WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat)) :
    GunzipTraceOk (trace ++ events1 ++ events2 ++ events3 ++ events4) := by
  rcases hr with ⟨hno, _, _, _, _, hple2, _⟩
  rcases hpast with ⟨hwtr, hp0hist, hcrc0, hsz0, hminv0, hrreads, hpastne, hgun⟩
  rcases hrm with ⟨_, _, _, _, _, _, _, hminv1, hstep1, _, _, hcont1, herrE1, _, hznil1⟩
  have hpure123 : PureEvents (events1 ++ events2 ++ events3) w2 newlyRead1 := by
    simpa only [List.nil_append, List.append_nil] using
      pureEvents_append (pureEvents_append hpe1 hpe2) hpe3
  have hex_all : ExitEventsStatus status (events1 ++ events2 ++ events3 ++ events4) w2 newlyRead1 :=
    by
      have := exitEventsStatus_append_left hpure123 hex4
      simpa [List.append_assoc] using this
  have hnoAfter : ∀ before e after,
      trace ++ events1 ++ events2 ++ events3 ++ events4 = before ++ e :: after →
      e.call.name = .syscall 60 → after = [] := by
    have := exitEvents_noAfter hno hex_all.1
    simpa [List.append_assoc] using this
  have hreads_all : reads (trace ++ events1 ++ events2 ++ events3 ++ events4) =
      reads trace ++ newlyRead1 := by
    simp [reads_append, hpe1.2.2, hpe2.2.2, hpe3.2.2, hex4.1.2.2.2, List.append_assoc]
  have hwrites_all : writes (trace ++ events1 ++ events2 ++ events3 ++ events4) =
      prefixOut ++ curOut ++ w2 := by
    simp [writes_append, hwtr, hpe1.2.1, hpe2.2.1, hpe3.2.1, hex4.1.2.2.1, List.append_assoc]
  have hgun_in := gunzip_append_reads hgun newlyRead1 []
  rw [List.append_nil, show Spec.bitsOf ([] : List UInt8) = [] from rfl, List.append_nil,
    ← hus1, ← tailGunzip_sameNonInput hsame] at hgun_in
  have hus1_of_reads := unseenBits_in_ne_of_reads hsame hus1 hrreads hpastne
  refine ⟨hnoAfter, fun e he hcall => ?_⟩
  have hmem : e ∈ events1 ++ events2 ++ events3 ++ events4 := by
    have hmem' : e ∈ trace ++ (events1 ++ events2 ++ events3 ++ events4) := by
      simpa [List.append_assoc] using he
    rcases List.mem_append.mp hmem' with htr | hev
    · exact absurd hcall (hno e htr)
    · exact hev
  have hzero_iff := hex_all.2 e hmem hcall
  rcases hexit_branch with ⟨herr, rfl⟩ | ⟨hchk, hbad, rfl⟩ |
      ⟨hchk, hcrc_ok, hsz_ok, rfl, hin_eq, hcnt8, hw2⟩
  · have hnz : ¬ exitZero e := fun hz => by
      have h10 : (1 : UInt64) = 0 := hzero_iff.mp hz
      simp at h10
    refine ⟨fun hz => absurd hz hnz, fun _ => ?_⟩
    by_cases hrem : reads trace ++ newlyRead1 = []
    · left
      rw [hreads_all, hrem]
    · right
      rw [hreads_all, hgun_in]
      exact tailGunzip_of_eval_none (hus1_of_reads hrem) (herrE1 herr)
  · have hnz : ¬ exitZero e := fun hz => by
      have h20 : (2 : UInt64) = 0 := hzero_iff.mp hz
      simp at h20
    refine ⟨fun hz => absurd hz hnz, fun _ => ?_⟩
    have hne_err : st1.phase ≠ gPhaseError := by
      rw [hchk]
      decide
    obtain ⟨hcrc_eq1, hsz_eq1⟩ := hcrc1 hne_err
    rcases stepOut_added_of hminv1 hne_err hp0hist hstep1 with ⟨add', hp1hist, hout_eq1⟩
    have hwm1 : WindowMatches (curOut ++ add') st1.outPos.toNat win1 := by
      simpa [hp1hist] using memberStateInv_window hminv1 hne_err
    have hwm0_len : st_in.outPos.toNat ≤ curOut.length := by
      have hne0 : st0.phase ≠ gPhaseError := by
        intro e0
        rw [e0] at hple2
        simp [gPhaseError] at hple2
      simpa [hsame.2.2.2.2.2.1, hp0hist] using (memberStateInv_window hminv0 hne0).leLen
    have hadd_eq : WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat = add' :=
      hwm1.slice_eq hwm0_len hout_eq1
    have hcrc_fold : (crc1.toNat ^^^ 4294967295) % 2 ^ 32 = Spec.crc32 (curOut ++ add') := by
      have hcu : crc1 = crcFold 0xFFFFFFFF (curOut ++ add') := by
        apply UInt64.toNat_inj.mp
        rw [hcrc_eq1, hadd_eq, crcFold_append, hcrc0]
      rw [hcu]
      exact crc32_of_crcFold (curOut ++ add')
    have hsz_mod : size1.toNat % 2 ^ 32 = (curOut ++ add').length % 2 ^ 32 := by
      rw [hsz_eq1, hadd_eq, hsz0, List.length_append, Nat.mod_add_mod]
      exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩
    have hev_none : evalFromState st1 p1 (unseenBits inbuf1 st1) = none := by
      have h0 : gPhaseCheck ≠ gPhaseHeader := by decide
      have h1 : gPhaseCheck ≠ gPhaseData := by decide
      have h2 : gPhaseCheck ≠ gPhaseTrailer := by decide
      simp only [evalFromState, hchk, h0, h1, h2, ↓reduceIte, hp1hist]
      rw [hcrc_fold, hsz_mod] at hbad
      simp only [eq_false hbad, ↓reduceIte]
    by_cases hrem : reads trace ++ newlyRead1 = []
    · left
      rw [hreads_all, hrem]
    · right
      rw [hreads_all, hgun_in]
      have hev1 := hcont1 hne_err []
      simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hev1
      exact tailGunzip_of_eval_none (hus1_of_reads hrem) (hev1.trans hev_none)
  · have hze : exitZero e := hzero_iff.mpr rfl
    refine ⟨fun _ => ?_, fun hnz => absurd hze hnz⟩
    have hne_err : st1.phase ≠ gPhaseError := by
      rw [hchk]
      decide
    obtain ⟨hcrc_eq1, hsz_eq1⟩ := hcrc1 hne_err
    rcases stepOut_added_of hminv1 hne_err hp0hist hstep1 with ⟨add', hp1hist, hout_eq1⟩
    have hwm1 : WindowMatches (curOut ++ add') st1.outPos.toNat win1 := by
      simpa [hp1hist] using memberStateInv_window hminv1 hne_err
    have hwm0_len : st_in.outPos.toNat ≤ curOut.length := by
      have hne0 : st0.phase ≠ gPhaseError := by
        intro e0
        rw [e0] at hple2
        simp [gPhaseError] at hple2
      simpa [hsame.2.2.2.2.2.1, hp0hist] using (memberStateInv_window hminv0 hne0).leLen
    have hadd_eq : w2 = add' := by
      rw [hw2]
      exact hwm1.slice_eq hwm0_len hout_eq1
    have hcrc_fold : st1.wantCrc.toNat = Spec.crc32 (curOut ++ add') := by
      have hcu : crc1 = crcFold 0xFFFFFFFF (curOut ++ add') := by
        apply UInt64.toNat_inj.mp
        rw [hcrc_eq1, ← hw2, hadd_eq, crcFold_append, hcrc0]
      rw [hcrc_ok, hcu]
      exact crc32_of_crcFold (curOut ++ add')
    have hsz_mod : st1.wantSize.toNat = (curOut ++ add').length % 2 ^ 32 := by
      rw [hsz_ok, hsz_eq1, ← hw2, hadd_eq, hsz0, List.length_append, Nat.mod_add_mod]
      exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩
    have hus1_empty : unseenBits inbuf1 st1 = [] := by
      have hmod8 : st1.z.bits.count.toNat % 8 = 0 := by
        rcases hminv1 with ⟨_, h⟩
        have h0 : gPhaseCheck ≠ gPhaseHeader := by decide
        have h1 : gPhaseCheck ≠ gPhaseData := by decide
        have h2 : gPhaseCheck ≠ gPhaseTrailer := by decide
        simp only [hchk, h0, h1, h2, ↓reduceIte] at h
        obtain ⟨_, _, _, hmod8, _⟩ := h
        exact hmod8
      have hc0 : st1.z.bits.count.toNat = 0 := by omega
      have hsl_nil : inBufSlice inbuf1 st1.inPos.toNat st1.inLen.toNat = [] := by
        simp [inBufSlice, hin_eq]
      rw [unseenBits, stream_eq_nil_iff]
      exact ⟨hsl_nil, hc0⟩
    have hreads_ne : reads trace ++ newlyRead1 ≠ [] := by
      intro hnil
      have hrt := (List.append_eq_nil_iff.mp hnil).1
      have hnr := (List.append_eq_nil_iff.mp hnil).2
      have hnr0 : ¬ (pastMember = true ∨ st0.phase ≠ gPhaseHeader ∨
          st0.headState.toNat ≠ 0 ∨ unseenBits inbuf0 st0 ≠ []) :=
        fun h => hrreads.mpr h hrt
      have hph0 : st0.phase = gPhaseHeader :=
        Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inl h))
      have hhs0 : st0.headState.toNat = 0 :=
        Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inr (Or.inl h)))
      have hus0 : unseenBits inbuf0 st0 = [] :=
        Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inr (Or.inr h)))
      have hus_in : unseenBits inbuf1 st_in = [] := by simp [hus1, hus0, hnr, Spec.bitsOf]
      have hph1 := (hznil1 ⟨hsame.1.symm ▸ hph0, hsame.2.1.symm ▸ hhs0, hus_in⟩ hne_err).1
      rw [hchk] at hph1
      simp [gPhaseCheck, gPhaseHeader] at hph1
    refine ⟨(by
      rw [hreads_all]
      exact hreads_ne), ?_⟩
    rw [hreads_all, hwrites_all, hgun_in]
    have hev1 := hcont1 hne_err []
    simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hev1
    have hchk_nhdr : st1.phase ≠ gPhaseHeader :=
      hchk ▸ (by decide : gPhaseCheck ≠ gPhaseHeader)
    rw [tailGunzip_of_eval_eq (hus1_of_reads hreads_ne) (Or.inr (Or.inl hchk_nhdr)) hev1,
      hus1_empty]
    simpa [hadd_eq, List.append_assoc, hp1hist] using
      tailGunzip_finish_empty (p := p1) hchk (by simpa [hp1hist] using hcrc_fold)
        (by simpa [hp1hist] using hsz_mod)

/-! ## Helpers for `Gzip.readMember` and `Gzip.slide` -/

/-- `ReadMemberLoopInv` at loop entry before iteration `0`. -/
theorem readMember_init {d : Slice UInt8} {src : Arr UInt8 65536} {st0 : GzSnap} {p0 : Phase}
    {win : Arr UInt8 98304} (hd : d.toList = src.toList)
    (h65 : st0.inLen.toNat ≤ 65536) (hin0 : st0.inPos.toNat ≤ st0.inLen.toNat)
    (houtl : st0.outPos.toNat ≤ st0.limit.toNat) (hple2 : st0.phase.toNat ≤ 2)
    (hminv : MemberStateInv st0 win p0) {c : Window 0 d.len}
    (hclo : c.lo = st0.inPos.toNat) (hchi : c.hi = st0.inLen.toNat)
    {suff : List Nat} (hne : suff ≠ []) :
    ReadMemberLoopInv d src st0 p0 [] suff st0.outPos.toNat c st0 win := by
  have hbwf := memberStateInv_wf hminv
  have hne_err : st0.phase ≠ gPhaseError := by
    intro e
    rw [e] at hple2
    simp [gPhaseError] at hple2
  have hrest : Window.rest d c = inBufSlice src st0.inPos.toNat st0.inLen.toNat := by
    simp [Window.rest, hd, hclo, hchi, inBufSlice]
  have hstep0 : Phase.StepOut p0 p0 st0.outPos.toNat st0.outPos.toNat := by
    cases p0 <;> simp [Phase.StepOut]
  refine ⟨hd, h65, hin0, hbwf, hchi, (by omega), c.inside.2.1, rfl, rfl, rfl, rfl, Nat.le_refl _,
    houtl, rfl, Nat.le_trans hple2 (by decide), p0, hminv, (fun _ => hstep0),
    (fun h => absurd h.2 hne_err), (fun _ tail => by simp [unseenBits, hrest]),
    (fun h => absurd h hne_err), (fun hp hh => ⟨hclo, rfl, hp, hh⟩), ?_, Or.inr ⟨hne, ?_⟩⟩
  · intro ⟨hp, hs, hus⟩ _
    refine ⟨hp, hs, ?_⟩
    simpa [unseenBits, hrest] using hus
  · simp [unseenBits, hrest]

/-- `Gzip.slide` preserves `WindowMatches hist out win` when `32768 < out`. -/
theorem windowMatches_of_slide {hist : List UInt8} {out : Nat} {win0 win1 : Arr UInt8 98304}
    (hw : WindowMatches hist out win0) (hout : 32768 < out) (h9 : out ≤ 98304)
    (heq : ∀ j (hj : j < 32768), win1[j]'(by omega) = win0[out - 32768 + j]'(by omega)) :
    WindowMatches hist 32768 win1 := by
  have hle := hw.leLen
  have hwin0 : win0.toList.length = 98304 := by simp
  have hwin1 : win1.toList.length = 98304 := by simp
  refine ⟨by omega, Or.inr (Nat.le_refl 32768), List.ext_getElem? fun i => ?_⟩
  by_cases hi : i < 32768
  · have hb := congrArg (fun l : List UInt8 => l[out - 32768 + i]?) hw.bytes
    have hget1 : (win1.toList.take 32768)[i]? = some (win1[i]'(by omega)) := by
      rw [List.getElem?_take_of_lt hi,
        List.getElem?_eq_getElem (by
          rw [hwin1]
          omega),
        Vector.getElem_toList]
    have hget0 :
        (win0.toList.take out)[out - 32768 + i]? = some (win0[out - 32768 + i]'(by omega)) := by
      rw [List.getElem?_take_of_lt (by omega : out - 32768 + i < out),
        List.getElem?_eq_getElem (by
          rw [hwin0]
          omega),
        Vector.getElem_toList]
    rw [hget1, heq i hi, ← hget0, hb, List.getElem?_drop, List.getElem?_drop,
      show hist.length - out + (out - 32768 + i) = hist.length - 32768 + i by omega]
  · rw [List.getElem?_eq_none (by
        rw [List.length_take, hwin1]
        omega),
      List.getElem?_eq_none (by
        rw [List.length_drop]
        omega)]

end Millipede.Examples.Deflate
