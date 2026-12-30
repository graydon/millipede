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

open Millipede Millipede.Examples.Deflate.Spec Millipede.Lib Millipede.Lib.Io

/-! ## Local phase aliases, snapshot, and slices -/

/-- Phase tag for reading the gzip header (matches `Gzip.phaseHeader`). -/
abbrev gPhaseHeader : UInt64 :=
  0

/-- Phase tag for decoding DEFLATE blocks (matches `Gzip.phaseData`). -/
abbrev gPhaseData : UInt64 :=
  1

/-- Phase tag for reading the gzip trailer (matches `Gzip.phaseTrailer`). -/
abbrev gPhaseTrailer : UInt64 :=
  2

/-- Phase tag for checking the gzip trailer (matches `Gzip.phaseCheck`). -/
abbrev gPhaseCheck : UInt64 :=
  3

/-- Phase tag for malformed or truncated input (matches `Gzip.phaseError`). -/
abbrev gPhaseError : UInt64 :=
  4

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
    (hhi : hi = lo + added.length) : WindowSlice win lo hi = added := by
  have hb := hw.bytes
  simp only [List.length_append] at hb
  have hdrop : (cur.length + added.length - hi) + lo = cur.length := by omega
  have htake : lo + (hi - lo) = hi := by omega
  calc
    WindowSlice win lo hi = (win.toList.take hi).drop lo := by
      rw [WindowSlice, List.take_drop, htake]
    _ = ((cur ++ added).drop (cur.length + added.length - hi)).drop lo := by rw [hb]
    _ = (cur ++ added).drop cur.length := by rw [List.drop_drop, hdrop]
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

theorem inBufSlice_pushByte {src : Arr UInt8 65536} {inPos inLen : Nat} (hle : inPos ≤ inLen)
    (hlt : inLen < 65536) (b : UInt8) :
    inBufSlice (src.set inLen b hlt) inPos (inLen + 1) = inBufSlice src inPos inLen ++ [b] := by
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

theorem append_ne_nil_iff {α : Type} {a b : List α} : a ++ b ≠ [] ↔ a ≠ [] ∨ b ≠ [] := by
  cases a <;> cases b <;> simp

/-! ## Bit-stream, byte, and trailer lemmas -/

theorem bitsOf_eq_nil_iff {bytes : List UInt8} : Spec.bitsOf bytes = [] ↔ bytes = [] := by
  cases bytes <;> simp [Spec.bitsOf, Spec.byteBits]

theorem length_bitsOf (bytes : List UInt8) : (Spec.bitsOf bytes).length = 8 * bytes.length := by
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

theorem readBits_add_spec :
    ∀ (m n : Nat) (bits : List Bool),
      Spec.readBits (m + n) bits = do
        let a ← Spec.readBits m bits
        let b ← Spec.readBits n a.rest
        some ⟨a.value + 2 ^ m * b.value, b.rest⟩
  | 0, n, bits => by
    simp only [Nat.zero_add, Spec.readBits, Option.bind_eq_bind, Option.bind_some, Nat.pow_zero,
      Nat.one_mul]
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
      | some
        c =>
        simp only [Option.map_some, Option.bind_some, Option.some.injEq, Spec.Taken.mk.injEq,
          and_true]
        rw [Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]
        omega

private theorem toNat_u8_ofNat_lt {n : Nat} (hn : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8]
  omega

theorem readBits_32_to_readBytes_4 {bits : List Bool} {v : Nat} {rest : List Bool}
    (h : Spec.readBits 32 bits = some ⟨v, rest⟩) :
    ∃ bs : List UInt8,
      bs.length = 4 ∧ (Spec.readBytes 4 bits = some ⟨bs, rest⟩ ∧ Spec.le32 bs = v) := by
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
        | some
          b3 =>
          simp only [h3, Option.bind_some, Option.some.injEq, Spec.Taken.mk.injEq] at h
          rcases h with ⟨hv, hrest⟩
          subst hrest
          have lt0 := readBits_value_lt 8 bits h0
          have lt1 := readBits_value_lt 8 b0.rest h1
          have lt2 := readBits_value_lt 8 b1.rest h2
          have lt3 := readBits_value_lt 8 b2.rest h3
          refine
            ⟨[b0.value.toUInt8, b1.value.toUInt8, b2.value.toUInt8, b3.value.toUInt8], rfl, ?_, ?_⟩
          · simp only [Spec.readBytes, Option.bind_eq_bind, h0, h1, h2, h3, Option.bind_some]
          · simp only [Spec.le32, List.getD_cons_zero, List.getD_cons_succ, toNat_u8_ofNat_lt lt0,
              toNat_u8_ofNat_lt lt1, toNat_u8_ofNat_lt lt2, toNat_u8_ofNat_lt lt3]
            omega

private theorem le32_append_4 {bs₁ bs₂ : List UInt8} (h1 : bs₁.length = 4) :
    Spec.le32 (bs₁ ++ bs₂) = Spec.le32 bs₁ ∧ (bs₁ ++ bs₂).drop 4 = bs₂ := by
  match bs₁, h1 with
  | [a0, a1, a2, a3], _ => simp [Spec.le32]

private theorem tookAt_ok_iff_le {d n v} {p q : BitPos d} (ht : TookAt p q n v) (hwf : p.buf.Wf)
    (hok : p.buf.ok = true) : q.buf.ok = true ↔ n ≤ p.stream.length := by
  constructor <;> intro hg
  · by_cases hge : n ≤ p.stream.length
    · exact hge
    · have hf := ht.takeShort_ok hwf (Nat.lt_of_not_ge hge)
      rw [hg] at hf
      cases hf
  · exact (ht.takeOk_ok hwf hg).trans hok

/-- Eight decoded trailer bytes matching `Spec.readBytes 8`, `crc`, and `size`.
This is proof-only evidence. -/
structure TrailerBytesHit (bits rest : List Bool) (crc size : Nat) : Prop where
  /-- there exist 8 bytes matching `Spec.readBytes 8` and both trailer fields -/
  exists_bytes :
    ∃ bs : List UInt8,
      Spec.readBytes 8 bits = some ⟨bs, rest⟩ ∧ Spec.le32 bs = crc ∧ Spec.le32 (bs.drop 4) = size

/-- Successful 8-byte trailer decode payload for `TrailerPost`. This is proof-only evidence. -/
structure TrailerOkInfo (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (crc size : Nat)
    {lo' hi' : Nat} (c' : Window lo' hi') (b' : BitBuf) : Prop where
  /-- remaining bit count is byte-aligned -/
  mod8 : b'.count.toNat % 8 = 0
  /-- decoded CRC fits in 32 bits -/
  crcLt : crc < 2 ^ 32
  /-- decoded ISIZE fits in 32 bits -/
  sizeLt : size < 2 ^ 32
  /-- aligned stream matches 8 trailer bytes under any byte-aligned extension -/
  bytes :
    ∀ more : List Bool,
      more.length % 8 = 0 →
        TrailerBytesHit (Spec.align (BitBuf.stream (Window.rest d c) b ++ more))
          (BitBuf.stream (Window.rest d c') b' ++ more) crc size

/-- Short-input failure payload for `TrailerPost`. This is proof-only evidence. -/
structure TrailerBadInfo (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) : Prop where
  /-- fewer than 64 aligned bits remain -/
  alignLt : (Spec.align (BitBuf.stream (Window.rest d c) b)).length < 64
  /-- fewer than 72 raw bits remain -/
  rawLt : (BitBuf.stream (Window.rest d c) b).length < 72
  /-- `Spec.readBytes 8` fails on the aligned stream -/
  readNone : Spec.readBytes 8 (Spec.align (BitBuf.stream (Window.rest d c) b)) = none

/-- Postcondition of `Gzip.readTrailer` after aligning to a byte boundary and reading 8 bytes.
This is proof-only evidence. -/
structure TrailerPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (crc size : Nat)
    {lo' hi' : Nat} (c' : Window lo' hi') (b' : BitBuf) : Prop where
  /-- window upper bound stays unchanged -/
  hi : c'.hi = c.hi
  /-- bit-buffer well-formedness is preserved -/
  wf : b.Wf → b'.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : b'.ok = true → b.ok = true
  /-- when `b'.ok = true`, both values fit in 32 bits and match `Spec.readBytes 8` -/
  onOk : b.Wf → b.ok = true → b'.ok = true → TrailerOkInfo d c b crc size c' b'
  /-- when `b'.ok = false`, fewer than 64 aligned bits remained and `Spec.readBytes 8` fails -/
  onBad : b.Wf → b.ok = true → b'.ok = false → TrailerBadInfo d c b

/-- Byte alignment followed by two 32-bit trailer reads in `Gzip.readTrailer`.
This is proof-only evidence. -/
structure TrailerReads {d : Slice UInt8} (c : Window 0 d.len) (b b1 : BitBuf) (p1 p2 : BitPos d)
    (crc size : Nat) : Prop where
  /-- bit buffer aligned to byte boundary -/
  aligned : BitBuf.Aligned b b1
  /-- 32-bit read for CRC-32 -/
  tCrc : TookAt (BitPos.of d c b1) p1 32 crc
  /-- CRC-32 fits in 32 bits -/
  crcLt : crc < 2 ^ 32
  /-- 32-bit read for ISIZE -/
  tSize : TookAt p1 p2 32 size
  /-- ISIZE fits in 32 bits -/
  sizeLt : size < 2 ^ 32

/-- Success branch of `trailerPost_of`. -/
private theorem trailerPost_onOk {d c b b1 p1 p2 crc size}
    (hok : TrailerReads (d := d) c b b1 p1 p2 crc size) (hwf : b.Wf) (_hbok : b.ok = true)
    (h2ok : p2.buf.ok = true) : TrailerOkInfo d c b crc size p2.win p2.buf := by
  have hal := hok.aligned
  have ht1 := hok.tCrc
  have ht2 := hok.tSize
  have hw1 := hal.wf hwf
  have halEq : (BitPos.of d c b1).stream = Spec.align (BitBuf.stream (Window.rest d c) b) :=
    stream_align hwf hal
  have hb2ok : p1.buf.ok = true := ht2.okMono h2ok
  have hr1 := ht1.readBits_of_ok hw1 hok.crcLt hb2ok
  have hr2 := ht2.readBits_of_ok (ht1.wf hw1) hok.sizeLt h2ok
  have hl1 := readBits_rest_length 32 _ hr1
  have hl2 := readBits_rest_length 32 _ hr2
  dsimp only at hl1 hl2
  have hmod : p2.buf.count.toNat % 8 = 0 := by
    rw [← length_stream_mod8 (Window.rest d p2.win) p2.buf]
    have hmod1 : (BitPos.of d c b1).stream.length % 8 = 0 := by
      rw [BitPos.stream, length_stream_mod8]
      exact hal.mod8
    dsimp only [BitPos.stream] at hl1 hl2 hmod1
    omega
  refine ⟨hmod, hok.crcLt, hok.sizeLt, fun more hm => ?_⟩
  obtain ⟨bs1, hlen1, hr1b⟩ := readBits_32_to_readBytes_4 hr1
  obtain ⟨bs2, _, hr2b⟩ := readBits_32_to_readBytes_4 hr2
  have hrb8 :
    Spec.readBytes 8 (Spec.align (BitBuf.stream (Window.rest d c) b)) =
      some ⟨bs1 ++ bs2, p2.stream⟩ := by
    rw [← halEq, show (8 : Nat) = 4 + 4 from rfl, readBytes_add 4 4, Option.bind_eq_bind, hr1b.1,
      Option.bind_some, hr2b.1, Option.bind_some]
  obtain ⟨hl, hd⟩ := le32_append_4 hlen1
  refine ⟨⟨bs1 ++ bs2, ?_, hl.trans hr1b.2, (congrArg Spec.le32 hd).trans hr2b.2⟩⟩
  rw [align_append hm]
  exact readBytes_append 8 hrb8

/-- Failure branch of `trailerPost_of`. -/
private theorem trailerPost_onBad {d c b b1 p1 p2 crc size}
    (hok : TrailerReads (d := d) c b b1 p1 p2 crc size) (hwf : b.Wf) (hbok : b.ok = true)
    (h2bad : p2.buf.ok = false) : TrailerBadInfo d c b := by
  have hal := hok.aligned
  have ht1 := hok.tCrc
  have ht2 := hok.tSize
  have hw1 := hal.wf hwf
  have hbok1 : b1.ok = true := hal.ok.trans hbok
  have halEq : (BitPos.of d c b1).stream = Spec.align (BitBuf.stream (Window.rest d c) b) :=
    stream_align hwf hal
  have hshort : (Spec.align (BitBuf.stream (Window.rest d c) b)).length < 64 := by
    rw [← halEq]
    by_cases hge : 64 ≤ (BitPos.of d c b1).stream.length
    · exfalso
      have h1ge : 32 ≤ (BitPos.of d c b1).stream.length := by omega
      have hr1 := ht1.readBits hw1 hok.crcLt h1ge
      have hl1 := readBits_rest_length 32 _ hr1
      dsimp only at hl1
      have hb2ok := (tookAt_ok_iff_le ht1 hw1 hbok1).mpr h1ge
      have hb3ok := (tookAt_ok_iff_le ht2 (ht1.wf hw1) hb2ok).mpr (by omega)
      rw [h2bad] at hb3ok
      cases hb3ok
    · exact Nat.lt_of_not_ge hge
  have hraw : (BitBuf.stream (Window.rest d c) b).length < 72 := by
    have ha :
      (Spec.align (BitBuf.stream (Window.rest d c) b)).length =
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

theorem trailerPost_of {d : Slice UInt8} {c : Window 0 d.len} {b b1 p1 p2 crc size}
    (hok : TrailerReads c b b1 p1 p2 crc size) : TrailerPost d c b crc size p2.win p2.buf :=
  ⟨hok.tSize.hi.trans hok.tCrc.hi, fun hw => hok.tSize.wf (hok.tCrc.wf (hok.aligned.wf hw)),
    fun h3 => by
    have h1 := hok.tCrc.okMono (hok.tSize.okMono h3)
    rw [hok.aligned.ok] at h1
    exact h1, fun hw hbok h3 => trailerPost_onOk hok hw hbok h3, fun hw hbok h3 =>
    trailerPost_onBad hok hw hbok h3⟩

/-! ## Append and fuel lemmas for `Spec.header`, `Spec.inflate`, `Spec.member`, `Spec.members` -/

private theorem readBytes_succ {n : Nat} {bits : List Bool} :
    Spec.readBytes (n + 1) bits =
      (Spec.readBits 8 bits).bind fun b =>
        (Spec.readBytes n b.rest).bind fun more =>
          some ⟨b.value.toUInt8 :: more.value, more.rest⟩ :=
  rfl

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
      bits.length ≤ k →
        bits.length + 1 ≤ f → Spec.readZeroEnded f bits = Spec.readZeroEnded (bits.length + 1) bits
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

theorem optional_rest_length {flg flag : Nat} {read : List Bool → Option (Spec.Taken (List UInt8))}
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
    cases h2 :
      Spec.readBytes ((xlen.value[0]?.getD 0).toNat + 256 * (xlen.value[1]?.getD 0).toNat)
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
    cases h2 :
      Spec.readBytes ((xlen.value[0]?.getD 0).toNat + 256 * (xlen.value[1]?.getD 0).toNat)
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
      cases h1 :
        Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagExtra Spec.readExtraField
          fixed.rest with
      | none =>
        simp only [h1, Option.bind_none] at hh
        cases hh
      | some extra =>
        simp only [h1, Option.bind_some] at hh
        rw [optional_append (fun _ _ => readExtraField_append) h1, Option.bind_some]
        cases h2 :
          Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagName
            (fun b => Spec.readZeroEnded (b.length + 1) b) extra.rest with
        | none =>
          simp only [h2, Option.bind_none] at hh
          cases hh
        | some name =>
          simp only [h2, Option.bind_some] at hh
          rw [optional_append (fun _ _ => readZeroEnded_append _ _) h2, Option.bind_some]
          cases h3 :
            Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagComment
              (fun b => Spec.readZeroEnded (b.length + 1) b) name.rest with
          | none =>
            simp only [h3, Option.bind_none] at hh
            cases hh
          | some comment =>
            simp only [h3, Option.bind_some] at hh
            rw [optional_append (fun _ _ => readZeroEnded_append _ _) h3, Option.bind_some]
            cases h4 :
              Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagHcrc (Spec.readBytes 2)
                comment.rest with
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
  | none => simp [h0] at hh
  | some fixed =>
    simp only [h0, Option.bind_some] at hh
    split at hh
    · cases h1 :
        Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagExtra Spec.readExtraField
          fixed.rest with
      | none => simp [h1] at hh
      | some extra =>
        simp only [h1, Option.bind_some] at hh
        cases h2 :
          Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagName
            (fun b => Spec.readZeroEnded (b.length + 1) b) extra.rest with
        | none => simp [h2] at hh
        | some name =>
          simp only [h2, Option.bind_some] at hh
          cases h3 :
            Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagComment
              (fun b => Spec.readZeroEnded (b.length + 1) b) name.rest with
          | none => simp [h3] at hh
          | some comment =>
            simp only [h3, Option.bind_some] at hh
            cases h4 :
              Spec.optional (fixed.value[3]?.getD 0).toNat Spec.flagHcrc (Spec.readBytes 2)
                comment.rest with
            | none => simp [h4] at hh
            | some hcrc =>
              simp only [h4, Option.bind_some] at hh
              cases hh
              have l0 := readBytes_rest_length 10 bits h0
              have l1 :=
                optional_rest_length
                  (fun _ _ hr =>
                    Nat.le_trans (Nat.le_add_right _ _) (readExtraField_rest_length hr))
                  h1
              have l2 :=
                optional_rest_length
                  (fun _ _ hr => Nat.le_trans (Nat.le_add_right _ _) (readZeroEnded_rest_length hr))
                  h2
              have l3 :=
                optional_rest_length
                  (fun _ _ hr => Nat.le_trans (Nat.le_add_right _ _) (readZeroEnded_rest_length hr))
                  h3
              have l4 :=
                optional_rest_length
                  (fun _ _ hr =>
                    Nat.le_trans (Nat.le_add_right _ _)
                      (Nat.le_of_eq (readBytes_rest_length 2 _ hr)))
                  h4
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
            cases hre1 :
              Spec.readExtra (Spec.lengthBase[sym.value - 257]?.getD 0)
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
                  cases hre2 :
                    Spec.readExtra (Spec.distBase[dsym.value]?.getD 0)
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

theorem inflate_append {bits more : List Bool} {d : Spec.Decoded} (hm : more.length % 8 = 0)
    (h : Spec.inflate bits = some d) :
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
      bits.length + 1 ≤ f1 → f1 ≤ f2 → Spec.members f1 bits out = Spec.members f2 bits out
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
  else
    if s ≤ 13 ∧ flg &&& 8 ≠ 0 then 13
    else if s ≤ 14 ∧ flg &&& 16 ≠ 0 then 14 else if s ≤ 15 ∧ flg &&& 2 ≠ 0 then 15 else 17

theorem fieldFromSpec_bounds (flg s : Nat) :
    fieldFromSpec flg s ≤ 17 ∧ fieldFromSpec flg s ≠ 11 ∧ fieldFromSpec flg s ≠ 12 := by
  unfold fieldFromSpec
  repeat
    split <;>
      first
      | exact ⟨by decide, by decide, by decide⟩
      | skip

private theorem fieldFromSpec_toNat (flg s : Nat) :
    (UInt64.ofNat (fieldFromSpec flg s)).toNat = fieldFromSpec flg s := by
  have hle := (fieldFromSpec_bounds flg s).1
  simp [Nat.mod_eq_of_lt (by omega : fieldFromSpec flg s < 2 ^ 64)]

private theorem fieldFromSpec_ne_zero (flg s : Nat) : fieldFromSpec flg s ≠ 0 := by
  unfold fieldFromSpec
  repeat
    split <;>
      first
      | omega
      | skip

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
  ⟨by decide, by decide, by decide, fun h => by simp at h, fun h => by simp at h, fun h => by
    simp at h⟩

/-- Optional `FHCRC` tail after comment. -/
def headerAfterComment (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagHcrc (Spec.readBytes 2) bits).map Spec.Taken.rest

/-- Optional `FCOMMENT` + `FHCRC` tail after name. -/
def headerAfterName (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagComment (fun b => Spec.readZeroEnded (b.length + 1) b) bits).bind
    fun c => headerAfterComment flg c.rest

/-- Optional `FNAME` + `FCOMMENT` + `FHCRC` tail after extra field. -/
def headerAfterExtra (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagName (fun b => Spec.readZeroEnded (b.length + 1) b) bits).bind
    fun n => headerAfterName flg n.rest

/-- Optional `FEXTRA` + `FNAME` + `FCOMMENT` + `FHCRC` tail after the 10 fixed bytes. -/
def headerAfterFixed (flg : Nat) (bits : List Bool) : Option (List Bool) :=
  (Spec.optional flg Spec.flagExtra Spec.readExtraField bits).bind fun e =>
    headerAfterExtra flg e.rest

/-- Remaining bits of a gzip header starting from state `3` (`FLG` byte). -/
def headerFrom3 (bits : List Bool) : Option (List Bool) := do
  let b3 ← Spec.readBits 8 bits
  if b3.value &&& Spec.flagsReserved = 0 then
    do
      let rem ← Spec.readBytes 6 b3.rest
      headerAfterFixed b3.value rem.rest
  else
    none

/-- Remaining bits of a gzip header starting from state `2` (`CM` byte). -/
def headerFrom2 (bits : List Bool) : Option (List Bool) := do
  let b2 ← Spec.readBits 8 bits
  if b2.value = 8 then
    headerFrom3 b2.rest
  else
    none

/-- Remaining bits of a gzip header starting from state `1` (`ID2` byte). -/
def headerFrom1 (bits : List Bool) : Option (List Bool) := do
  let b1 ← Spec.readBits 8 bits
  if b1.value = 139 then
    headerFrom2 b1.rest
  else
    none

private theorem headerAfterComment_append {flg : Nat} {bits more r : List Bool}
    (h : headerAfterComment flg bits = some r) :
    headerAfterComment flg (bits ++ more) = some (r ++ more) := by
  simp only [headerAfterComment, Option.map_eq_some_iff] at h ⊢
  rcases h with ⟨t, ht, rfl⟩
  exact ⟨⟨t.value, t.rest ++ more⟩, optional_append (fun _ _ hr => readBytes_append 2 hr) ht, rfl⟩

private theorem headerAfterName_append {flg : Nat} {bits more r : List Bool}
    (h : headerAfterName flg bits = some r) :
    headerAfterName flg (bits ++ more) = some (r ++ more) := by
  simp only [headerAfterName] at h ⊢
  cases hc :
    Spec.optional flg Spec.flagComment (fun b => Spec.readZeroEnded (b.length + 1) b) bits with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_some] at h
    rw [optional_append (fun _ _ hr => readZeroEnded_append _ _ hr) hc, Option.bind_some]
    exact headerAfterComment_append h

private theorem headerAfterExtra_append {flg : Nat} {bits more r : List Bool}
    (h : headerAfterExtra flg bits = some r) :
    headerAfterExtra flg (bits ++ more) = some (r ++ more) := by
  simp only [headerAfterExtra] at h ⊢
  cases hn :
    Spec.optional flg Spec.flagName (fun b => Spec.readZeroEnded (b.length + 1) b) bits with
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
  | 10 => (Spec.readExtraField bits).bind fun e => headerAfterExtra flg e.rest
  | 11 => do
    let b1 ← Spec.readBits 8 bits
    let d ← Spec.readBytes (skip % 256 + b1.value * 256) b1.rest
    headerAfterExtra flg d.rest
  | 12 => (Spec.readBytes skip bits).bind fun d => headerAfterExtra flg d.rest
  | 13 => (Spec.readZeroEnded (bits.length + 1) bits).bind fun n => headerAfterName flg n.rest
  | 14 => (Spec.readZeroEnded (bits.length + 1) bits).bind fun c => headerAfterComment flg c.rest
  | 15 => (Spec.readBytes 2 bits).map Spec.Taken.rest
  | 16 => (Spec.readBits 8 bits).map Spec.Taken.rest
  | _ => some bits

private theorem headerEval_4_9 {s flg skip : Nat} {bits : List Bool} (h4 : 4 ≤ s) (h9 : s ≤ 9) :
    headerEval s flg skip bits =
      (Spec.readBytes (10 - s) bits).bind fun rem => headerAfterFixed flg rem.rest := by
  rcases (show s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 by omega) with rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    rfl

private theorem headerEval_ge17 {s flg skip : Nat} {bits : List Bool} (h : 17 ≤ s) :
    headerEval s flg skip bits = some bits := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 17 := ⟨s - 17, by omega⟩
  rfl

/-- Append lemma for `headerEval` in extra-field states `10..12`. -/
private theorem headerEval_append_extra {s flg skip : Nat} {bits more r : List Bool}
    (hs : s = 10 ∨ s = 11 ∨ s = 12) (h : headerEval s flg skip bits = some r) :
    headerEval s flg skip (bits ++ more) = some (r ++ more) := by
  rcases hs with rfl | rfl | rfl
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

/-- Append lemma for `headerEval` in optional-field states `13..16`. -/
private theorem headerEval_append_tail {s flg skip : Nat} {bits more r : List Bool}
    (hs : s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16) (h : headerEval s flg skip bits = some r) :
    headerEval s flg skip (bits ++ more) = some (r ++ more) := by
  rcases hs with rfl | rfl | rfl | rfl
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

theorem headerEval_append {s flg skip : Nat} {bits more r : List Bool}
    (h : headerEval s flg skip bits = some r) :
    headerEval s flg skip (bits ++ more) = some (r ++ more) := by
  rcases
    (show
      s = 0 ∨
        s = 1 ∨
        s = 2 ∨
        s = 3 ∨
        (4 ≤ s ∧ s ≤ 9) ∨ (s = 10 ∨ s = 11 ∨ s = 12) ∨ (s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16) ∨ 17 ≤ s
      by omega) with
    rfl | rfl | rfl | rfl | ⟨h4, h9⟩ | hex | htl | h17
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
  · exact headerEval_append_extra hex h
  · exact headerEval_append_tail htl h
  · rw [headerEval_ge17 h17] at h ⊢
    simp only [Option.some.injEq] at h ⊢
    subst h
    rfl

theorem headerEval_afterComment {flg skip : Nat} {bits : List Bool} :
    headerAfterComment flg bits = headerEval (fieldFromSpec flg 15) flg skip bits := by
  simp only [headerAfterComment, fieldFromSpec]
  have h15 : ¬(15 ≤ 10 ∧ flg &&& 4 ≠ 0) := by omega
  have h13 : ¬(15 ≤ 13 ∧ flg &&& 8 ≠ 0) := by omega
  have h14 : ¬(15 ≤ 14 ∧ flg &&& 16 ≠ 0) := by omega
  simp only [h15, h13, h14, ↓reduceIte, Spec.optional, Spec.flagHcrc]
  by_cases h2 : flg &&& 2 ≠ 0 <;> simp [h2, headerEval]

theorem headerEval_afterName {flg skip : Nat} {bits : List Bool} :
    headerAfterName flg bits = headerEval (fieldFromSpec flg 14) flg skip bits := by
  simp only [headerAfterName, fieldFromSpec]
  have h14a : ¬(14 ≤ 10 ∧ flg &&& 4 ≠ 0) := by omega
  have h14b : ¬(14 ≤ 13 ∧ flg &&& 8 ≠ 0) := by omega
  simp only [h14a, h14b, ↓reduceIte, Spec.optional, Spec.flagComment]
  by_cases h16 : flg &&& 16 ≠ 0
  · simp [h16, headerEval]
  · simp only [h16, ↓reduceIte, Option.bind_some]
    simpa [fieldFromSpec] using headerEval_afterComment (skip := skip)

theorem headerEval_afterExtra {flg skip : Nat} {bits : List Bool} :
    headerAfterExtra flg bits = headerEval (fieldFromSpec flg 13) flg skip bits := by
  simp only [headerAfterExtra, fieldFromSpec]
  have h13a : ¬(13 ≤ 10 ∧ flg &&& 4 ≠ 0) := by omega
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
  else
    if s == 1 then (x == 139, 2, flg, skip)
    else
      if s == 2 then (x == 8, 3, flg, skip)
      else
        if s == 3 then (x &&& 224 == 0, 4, x, skip)
        else
          if s < 9 then (true, s + 1, flg, skip)
          else
            if s == 9 then (true, UInt64.ofNat (fieldFromSpec flg.toNat 10), flg, skip)
            else
              if s == 10 then (true, 11, flg, x)
              else
                if s == 11 then
                  let sk := skip % 256 + x % 256 * 256
                  let ns := if sk == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 13) else 12
                  (true, ns, flg, sk)
                else
                  if s == 12 then
                    let sk := skip -% 1
                    let ns := if sk == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 13) else s
                    (true, ns, flg, sk)
                  else
                    if s == 13 then
                      let ns := if x == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 14) else s
                      (true, ns, flg, skip)
                    else
                      if s == 14 then
                        let ns := if x == 0 then UInt64.ofNat (fieldFromSpec flg.toNat 15) else s
                        (true, ns, flg, skip)
                      else if s == 15 then (true, 16, flg, skip) else (true, 17, flg, skip)

/-- Postcondition of `Gzip.headerByte`. -/
def HeaderBytePost (s flg skip x : UInt64) (ok : Bool) (s' flg' skip' : UInt64) : Prop :=
  ValidHeaderState s flg skip → x.toNat < 256 → (ok, s', flg', skip') = headerByteSpec s flg skip x

theorem headerEval_short {s flg skip : Nat} {bits : List Bool} (hs : s < 17)
    (h12 : s = 12 → 0 < skip) (hlen : bits.length < 8) : headerEval s flg skip bits = none := by
  have hr0 : Spec.readBits 8 bits = none := (readBits_eq_none_iff 8 bits).mpr hlen
  have hb1 : Spec.readBytes 1 bits = none := by simp [Spec.readBytes, hr0]
  have hb2 : Spec.readBytes 2 bits = none := by simp [Spec.readBytes, hr0]
  have hb10 : Spec.readBytes 10 bits = none := by simp [Spec.readBytes, hr0]
  have hze : Spec.readZeroEnded (bits.length + 1) bits = none := by simp [Spec.readZeroEnded, hr0]
  have hef : Spec.readExtraField bits = none := by simp [Spec.readExtraField, hb2]
  have hhd : Spec.header bits = none := by simp [Spec.header, hb10]
  rcases
    (show
      s = 0 ∨
        s = 1 ∨
        s = 2 ∨
        s = 3 ∨ (4 ≤ s ∧ s ≤ 9) ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16
      by omega) with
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

private theorem u64_sub1_eq {a : UInt64} (hpos : 0 < a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  have hle : (1 : UInt64) ≤ a :=
    UInt64.le_iff_toNat_le.mpr
      (by
        rw [UInt64.toNat_one]
        omega)
  rw [UInt64.toNat_sub_of_le a 1 hle]
  rfl

/-- When fewer than 9 bytes remain after `ID1`, `headerFrom1` returns `none`. -/
private theorem headerFrom1_of_readBytes9_none {bits : List Bool}
    (h9 : Spec.readBytes 9 bits = none) : headerFrom1 bits = none := by
  simp only [headerFrom1, headerFrom2, headerFrom3, Option.bind_eq_bind]
  cases hb1 : Spec.readBits 8 bits with
  | none => rfl
  | some b1 =>
    simp only [Option.bind_some]
    split
    · cases hb2 : Spec.readBits 8 b1.rest with
      | none => rfl
      | some b2 =>
        simp only [Option.bind_some]
        split
        · cases hb3 : Spec.readBits 8 b2.rest with
          | none => rfl
          | some b3 =>
            simp only [Option.bind_some]
            split
            · cases h6 : Spec.readBytes 6 b3.rest with
              | none => rfl
              | some
                rem =>
                have h9' :
                  Spec.readBytes 9 bits =
                    some
                      ⟨b1.value.toUInt8 :: b2.value.toUInt8 :: b3.value.toUInt8 :: rem.value,
                        rem.rest⟩ := by
                  rw [readBytes_succ (n := 8), hb1, Option.bind_some, readBytes_succ (n := 7), hb2,
                    Option.bind_some, readBytes_succ (n := 6), hb3, Option.bind_some, h6]
                  rfl
                rw [h9] at h9'
                cases h9'
            · rfl
        · rfl
    · rfl

/-- Compare the optional-field tail of `Spec.header` against `headerAfterFixed`. -/
private theorem header_optionals_map_rest (flg : Nat) (rest : List Bool)
    (mkVal : List UInt8 → List UInt8 → List UInt8 → List UInt8) :
    ((Spec.optional flg Spec.flagExtra Spec.readExtraField rest >>= fun e =>
            Spec.optional flg Spec.flagName (fun b => Spec.readZeroEnded (b.length + 1) b)
                e.rest >>=
              fun n =>
              Spec.optional flg Spec.flagComment (fun b => Spec.readZeroEnded (b.length + 1) b)
                  n.rest >>=
                fun c =>
                Spec.optional flg Spec.flagHcrc (Spec.readBytes 2) c.rest >>= fun h =>
                  some ⟨mkVal e.value n.value c.value, h.rest⟩).map
        Spec.Taken.rest) =
      headerAfterFixed flg rest := by
  simp only [Option.bind_eq_bind, headerAfterFixed, headerAfterExtra, headerAfterName,
    headerAfterComment]
  cases Spec.optional flg Spec.flagExtra Spec.readExtraField rest with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    cases Spec.optional flg Spec.flagName (fun b => Spec.readZeroEnded (b.length + 1) b) e.rest with
    | none => rfl
    | some n =>
      simp only [Option.bind_some]
      cases
        Spec.optional flg Spec.flagComment (fun b => Spec.readZeroEnded (b.length + 1) b)
          n.rest with
      | none => rfl
      | some c =>
        simp only [Option.bind_some]
        cases Spec.optional flg Spec.flagHcrc (Spec.readBytes 2) c.rest <;> rfl

/-- Byte bounds for the first four header bytes `ID1`, `ID2`, `CM`, and `FLG`.
This is proof-only evidence. -/
private structure MagicBytesLt (b0 b1 b2 b3 : Spec.Taken Nat) : Prop where
  /-- `ID1 < 256` -/
  b0Lt : b0.value < 256
  /-- `ID2 < 256` -/
  b1Lt : b1.value < 256
  /-- `CM < 256` -/
  b2Lt : b2.value < 256
  /-- `FLG < 256` -/
  b3Lt : b3.value < 256

/-- Byte reads following `ID1` in the 10-byte fixed gzip header. This is proof-only evidence. -/
private structure MagicReads (b0 b1 b2 b3 : Spec.Taken Nat) (rem6 : Spec.Taken (List UInt8)) :
    Prop where
  /-- reading `ID2` -/
  r1 : Spec.readBits 8 b0.rest = some b1
  /-- reading `CM` -/
  r2 : Spec.readBits 8 b1.rest = some b2
  /-- reading `FLG` -/
  r3 : Spec.readBits 8 b2.rest = some b3
  /-- reading `MTIME`, `XFL`, and `OS` -/
  r6 : Spec.readBytes 6 b3.rest = some rem6

/-- Unfold `headerEval 0` when 9 bytes follow `b0`. -/
private theorem headerEval_s0_some9 {b0 b1 b2 b3 : Spec.Taken Nat} {rem6 : Spec.Taken (List UInt8)}
    (h1 : MagicBytesLt b0 b1 b2 b3) (h2 : MagicReads b0 b1 b2 b3 rem6) :
    ((if
              b0.value.toUInt8 = 31 ∧
                b1.value.toUInt8 = 139 ∧
                b2.value.toUInt8 = 8 ∧ b3.value.toUInt8.toNat &&& Spec.flagsReserved = 0 then
            Spec.optional b3.value.toUInt8.toNat Spec.flagExtra Spec.readExtraField rem6.rest >>=
              fun e =>
              Spec.optional b3.value.toUInt8.toNat Spec.flagName
                  (fun b => Spec.readZeroEnded (b.length + 1) b) e.rest >>=
                fun n =>
                Spec.optional b3.value.toUInt8.toNat Spec.flagComment
                    (fun b => Spec.readZeroEnded (b.length + 1) b) n.rest >>=
                  fun c =>
                  Spec.optional b3.value.toUInt8.toNat Spec.flagHcrc (Spec.readBytes 2) c.rest >>=
                    fun h =>
                    some
                      ⟨(b0.value.toUInt8 ::
                            b1.value.toUInt8 ::
                            b2.value.toUInt8 :: b3.value.toUInt8 :: rem6.value) ++
                          e.value ++
                          n.value ++
                          c.value,
                        h.rest⟩
          else none).map
        Spec.Taken.rest) =
      if b0.value = 31 then headerFrom1 b0.rest else none := by
  have e0 := toNat_u8_ofNat_lt h1.b0Lt
  have e1 := toNat_u8_ofNat_lt h1.b1Lt
  have e2 := toNat_u8_ofNat_lt h1.b2Lt
  have e3 := toNat_u8_ofNat_lt h1.b3Lt
  have hu0 : b0.value.toUInt8 = 31 ↔ b0.value = 31 := by
    rw [← UInt8.toNat_inj, e0]
    rfl
  have hu1 : b1.value.toUInt8 = 139 ↔ b1.value = 139 := by
    rw [← UInt8.toNat_inj, e1]
    rfl
  have hu2 : b2.value.toUInt8 = 8 ↔ b2.value = 8 := by
    rw [← UInt8.toNat_inj, e2]
    rfl
  simp only [hu0, hu1, hu2, e3]
  by_cases hc0 : b0.value = 31
  · by_cases hc1 : b1.value = 139
    · by_cases hc2 : b2.value = 8
      · by_cases hc3 : b3.value &&& Spec.flagsReserved = 0
        · simp only [hc0, hc1, hc2, hc3, and_self, ↓reduceIte, headerFrom1, headerFrom2,
            headerFrom3, h2.r1, h2.r2, h2.r3, h2.r6, Option.bind_eq_bind, Option.bind_some]
          simpa only [Option.bind_eq_bind, hc0, hc1, hc2] using
            header_optionals_map_rest b3.value rem6.rest
              (fun ev nv cv =>
                (b0.value.toUInt8 ::
                    b1.value.toUInt8 :: b2.value.toUInt8 :: b3.value.toUInt8 :: rem6.value) ++
                  ev ++
                  nv ++
                  cv)
        · simp [hc0, hc1, hc2, hc3, headerFrom1, headerFrom2, headerFrom3, h2.r1, h2.r2, h2.r3]
      · simp [hc0, hc1, hc2, headerFrom1, headerFrom2, h2.r1, h2.r2]
    · simp [hc0, hc1, headerFrom1, h2.r1]
  · simp [hc0]

private theorem headerEval_s0_unfold {flg skip : Nat} {bits : List Bool} {b0 : Spec.Taken Nat}
    (hb0 : Spec.readBits 8 bits = some b0) :
    headerEval 0 flg skip bits = if b0.value = 31 then headerFrom1 b0.rest else none := by
  simp only [headerEval, Spec.header, Option.bind_eq_bind]
  rw [show (10 : Nat) = 1 + 9 from rfl, readBytes_succ, hb0, Option.bind_some]
  cases h9 : Spec.readBytes 9 b0.rest with
  | none =>
    simp only [Option.bind_none, Option.map_none]
    split
    · exact (headerFrom1_of_readBytes9_none h9).symm
    · rfl
  | some rem9 =>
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
            simpa only [Option.bind_eq_bind, Option.bind_some, List.getD_eq_getElem?_getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] using
              headerEval_s0_some9
                ⟨readBits_value_lt 8 bits hb0, readBits_value_lt 8 b0.rest hb1,
                  readBits_value_lt 8 b1.rest hb2, readBits_value_lt 8 b2.rest hb3⟩
                ⟨hb1, hb2, hb3, h6⟩

private theorem validHeaderState_of_fieldFrom {flg skip : UInt64} {k : Nat} (hfl : flg.toNat < 256)
    (hsl : skip.toNat < 65536) (hres : flg.toNat &&& 224 = 0) :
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

/-- Accepted header byte transition and matching 8-bit read for `headerStep_sound`.
This is proof-only evidence. -/
private structure HeaderByteStep (s flg skip x s' flg' skip' : UInt64) (bits bits' : List Bool) :
    Prop where
  /-- `headerByteSpec` accepted `x` and stepped to `(s', flg', skip')` -/
  eqSpec : (true, s', flg', skip') = headerByteSpec s flg skip x
  /-- reading 8 bits from `bits ++ more` produces `x` and `bits' ++ more` -/
  read : ∀ more : List Bool, Spec.readBits 8 (bits ++ more) = some ⟨x.toNat, bits' ++ more⟩

/-- Soundness for header states `0..3` covering `ID1`, `ID2`, `CM`, and `FLG`. -/
private theorem headerPhase_magic_ok {s flg skip x s' flg' skip' bits bits'}
    (hv : ValidHeaderState s flg skip) (hx : x.toNat < 256) (hle : s.toNat ≤ 3)
    (hstep : HeaderByteStep s flg skip x s' flg' skip' bits bits') :
    ValidHeaderState s' flg' skip' ∧
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat (bits ++ more) =
          headerEval s'.toNat flg'.toNat skip'.toNat (bits' ++ more) := by
  have hfl := hv.flgLt
  have hsl := hv.skipLt
  have heq := hstep.eqSpec
  have hr := hstep.read
  unfold headerByteSpec at heq
  rcases show s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 by omega with hs0 | hs1 | hs2 |
    hs3
  · have hs : s = 0 := UInt64.toNat_inj.mp (by simpa using hs0)
    simp [hs] at heq
    rcases heq with ⟨hx31, rfl, rfl, rfl⟩
    have hxval : x.toNat = 31 := by simpa [← UInt64.toNat_inj] using hx31
    refine
      ⟨⟨by decide, hfl, hsl, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩,
        fun more => ?_⟩
    rw [hs0, headerEval_s0_unfold (hr more)]
    simp [hxval]
    rfl
  · have hs : s = 1 := UInt64.toNat_inj.mp (by simpa using hs1)
    simp [hs] at heq
    rcases heq with ⟨hx139, rfl, rfl, rfl⟩
    have hxval : x.toNat = 139 := by simpa [← UInt64.toNat_inj] using hx139
    exact
      ⟨⟨by decide, hfl, hsl, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩,
        fun more => by simp [hs1, headerEval, headerFrom1, hr more, hxval]⟩
  · have hs : s = 2 := UInt64.toNat_inj.mp (by simpa using hs2)
    simp [hs] at heq
    rcases heq with ⟨hx8, rfl, rfl, rfl⟩
    have hxval : x.toNat = 8 := by simpa [← UInt64.toNat_inj] using hx8
    exact
      ⟨⟨by decide, hfl, hsl, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩,
        fun more => by simp [hs2, headerEval, headerFrom2, hr more, hxval]⟩
  · have hs : s = 3 := UInt64.toNat_inj.mp (by simpa using hs3)
    simp [hs] at heq
    rcases heq with ⟨hx224, rfl, hflg', rfl⟩
    have hzero : x.toNat &&& 224 = 0 := by
      simpa [UInt64.toNat_and] using congrArg UInt64.toNat hx224
    subst hflg'
    exact
      ⟨⟨by decide, hx, hsl, fun _ => hzero, fun h => by simp at h, fun h => by simp at h⟩,
        fun more => by simp [hs3, headerEval, headerFrom3, hr more, Spec.flagsReserved, hzero]⟩

/-- Soundness for header states `4..9` covering `MTIME`, `XFL`, and `OS`. -/
private theorem headerPhase_fixed_ok {s flg skip x s' flg' skip' bits bits'}
    (hv : ValidHeaderState s flg skip) (hs4 : 4 ≤ s.toNat) (hs9le : s.toNat ≤ 9)
    (hstep : HeaderByteStep s flg skip x s' flg' skip' bits bits') :
    ValidHeaderState s' flg' skip' ∧
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat (bits ++ more) =
          headerEval s'.toNat flg'.toNat skip'.toNat (bits' ++ more) := by
  have hfl := hv.flgLt
  have hsl := hv.skipLt
  have heq := hstep.eqSpec
  have hr := hstep.read
  unfold headerByteSpec at heq
  rcases Nat.lt_or_eq_of_le hs9le with hs9 | hs9
  · have hn0 : s ≠ 0 := fun e => by simp [e] at hs4
    have hn1 : s ≠ 1 := fun e => by simp [e] at hs4
    have hn2 : s ≠ 2 := fun e => by simp [e] at hs4
    have hn3 : s ≠ 3 := fun e => by simp [e] at hs4
    have hs_lt : s < 9 := UInt64.lt_iff_toNat_lt.mpr hs9
    simp only [beq_iff_eq, hn0, hn1, hn2, hn3, hs_lt, ↓reduceIte, Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl, rfl⟩
    have hsadd : (s + 1).toNat = s.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    refine
      ⟨⟨by omega, hfl, hsl, fun _ => hv.reserved hs4, fun h => by omega, fun h => by omega⟩,
        fun more => ?_⟩
    have hk : 10 - s.toNat = (10 - (s.toNat + 1)) + 1 := by omega
    rw [headerEval_4_9 hs4 (by omega), hsadd, headerEval_4_9 (by omega) (by omega), hk,
      readBytes_succ, hr more, Option.bind_some]
    cases Spec.readBytes (10 - (s.toNat + 1)) (bits' ++ more) <;> rfl
  · have hs : s = 9 := UInt64.toNat_inj.mp (by simpa using hs9)
    simp [hs] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨validHeaderState_of_fieldFrom hfl hsl (hv.reserved (by omega)), fun more => ?_⟩
    rw [hs9, fieldFromSpec_toNat, headerEval_4_9 (by decide) (by decide), show 10 - 9 = 1 from rfl,
      readBytes_succ, hr more, Option.bind_some]
    simp only [Spec.readBytes, Option.bind_some]
    exact headerEval_afterFixed

/-- Soundness for header states `10..11` covering the two `XLEN` length bytes. -/
private theorem headerPhase_xlen_ok {s flg skip x s' flg' skip' bits bits'}
    (hv : ValidHeaderState s flg skip) (hx : x.toNat < 256) (hxl : s.toNat = 10 ∨ s.toNat = 11)
    (hstep : HeaderByteStep s flg skip x s' flg' skip' bits bits') :
    ValidHeaderState s' flg' skip' ∧
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat (bits ++ more) =
          headerEval s'.toNat flg'.toNat skip'.toNat (bits' ++ more) := by
  have hfl := hv.flgLt
  have heq := hstep.eqSpec
  have hr := hstep.read
  unfold headerByteSpec at heq
  rcases hxl with hs10 | hs11
  · have hs : s = 10 := UInt64.toNat_inj.mp (by simpa using hs10)
    simp [hs] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    refine
      ⟨⟨by decide, hfl, by omega, fun _ => hv.reserved (by omega), fun _ => hx, fun h => by
          simp at h⟩,
        fun more => ?_⟩
    rw [hs10]
    simp only [headerEval, UInt64.toNat_ofNat, Spec.readExtraField, Option.bind_eq_bind,
      List.getD_eq_getElem?_getD]
    rw [show (2 : Nat) = 1 + 1 from rfl, readBytes_succ, hr more, Option.bind_some, readBytes_succ]
    cases h1b : Spec.readBits 8 (bits' ++ more) with
    | none => simp [Spec.readBytes]
    | some b1 =>
      have hlt1 := readBits_value_lt 8 _ h1b
      simp only [Spec.readBytes, Option.bind_some, Option.bind_assoc, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, toNat_u8_ofNat_lt hx, toNat_u8_ofNat_lt hlt1,
        Nat.mod_eq_of_lt hx, Nat.mul_comm 256 b1.value]
  · have hs : s = 11 := UInt64.toNat_inj.mp (by simpa using hs11)
    simp [hs] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hsk11 := hv.skip11 hs11
    have hskv : (skip % 256 + x % 256 * 256).toNat = skip.toNat % 256 + x.toNat * 256 := by
      have h256 : (256 : UInt64).toNat = 256 := by decide
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_mod, h256,
        Nat.mod_eq_of_lt (by omega : x.toNat < 256),
        Nat.mod_eq_of_lt (by omega : x.toNat * 256 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : skip.toNat % 256 + x.toNat * 256 < 2 ^ 64)]
    by_cases hz : skip.toNat % 256 + x.toNat * 256 = 0
    · have hzero : skip % 256 + x % 256 * 256 = 0 := UInt64.toNat_inj.mp (hskv.trans hz)
      refine
        ⟨(by
            simpa [hzero] using
              validHeaderState_of_fieldFrom hfl (by decide : (0 : UInt64).toNat < 65536)
                (hv.reserved (by omega))),
          fun more => ?_⟩
      rw [hs11, hzero]
      simp only [↓reduceIte, fieldFromSpec_toNat, headerEval, Option.bind_eq_bind, hr more,
        Option.bind_some, hz, Spec.readBytes]
      exact headerEval_afterExtra
    · have hnz : skip % 256 + x % 256 * 256 ≠ 0 := fun e =>
        hz
          (by
            rw [← hskv, e]
            rfl)
      refine
        ⟨⟨by simp [hnz], hfl, by omega, fun _ => hv.reserved (by omega), fun h => by
            simp [hnz] at h, fun _ => by omega⟩,
          fun more => ?_⟩
      rw [hs11]
      simp only [hnz, ↓reduceIte, headerEval, Option.bind_eq_bind, hr more, Option.bind_some, hskv]
      rfl

/-- Soundness for header state `12` covering `FEXTRA` payload bytes. -/
private theorem headerPhase_extra_ok {s flg skip x s' flg' skip' bits bits'}
    (hv : ValidHeaderState s flg skip) (hs12 : s.toNat = 12)
    (hstep : HeaderByteStep s flg skip x s' flg' skip' bits bits') :
    ValidHeaderState s' flg' skip' ∧
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat (bits ++ more) =
          headerEval s'.toNat flg'.toNat skip'.toNat (bits' ++ more) := by
  have hfl := hv.flgLt
  have hsl := hv.skipLt
  have heq := hstep.eqSpec
  have hr := hstep.read
  have hs : s = 12 := UInt64.toNat_inj.mp (by simpa using hs12)
  unfold headerByteSpec at heq
  simp [hs] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  have hpos := hv.skip12 hs12
  have hsub : (skip - 1).toNat = skip.toNat - 1 := u64_sub1_eq hpos
  by_cases h1sk : skip.toNat = 1
  · have hzero : skip - 1 = 0 :=
      UInt64.toNat_inj.mp
        (by
          rw [hsub, h1sk]
          rfl)
    refine
      ⟨(by
          simpa [hzero] using
            validHeaderState_of_fieldFrom hfl (by decide : (0 : UInt64).toNat < 65536)
              (hv.reserved (by omega))),
        fun more => ?_⟩
    rw [hs12, hzero]
    simp only [↓reduceIte, fieldFromSpec_toNat, headerEval, h1sk, Spec.readBytes,
      Option.bind_eq_bind, hr more, Option.bind_some]
    exact headerEval_afterExtra
  · have hnz : skip - 1 ≠ 0 := fun e =>
      h1sk
        (by
          have := congrArg UInt64.toNat e
          rw [hsub] at this
          simp only [UInt64.toNat_zero] at this
          omega)
    have hk : skip.toNat = (skip.toNat - 1) + 1 := by omega
    refine
      ⟨⟨by simp [hnz], hfl, by omega, fun _ => hv.reserved (by omega), fun h => by simp [hnz] at h,
          fun _ => by omega⟩,
        fun more => ?_⟩
    rw [hs12]
    simp only [hnz, ↓reduceIte, show (12 : UInt64).toNat = 12 from rfl, headerEval, hsub]
    rw [hk, readBytes_succ]
    simp only [hr more, Option.bind_some, Nat.add_sub_cancel]
    cases Spec.readBytes (skip.toNat - 1) (bits' ++ more) <;> rfl

/-- Next header state after reading one byte in a NUL-terminated string phase `n`. -/
private abbrev zeroNextState (flg x : UInt64) (n nextS : Nat) : UInt64 :=
  if x = 0 then UInt64.ofNat (fieldFromSpec flg.toNat nextS) else UInt64.ofNat n

/-- Preconditions for a NUL-terminated string header byte step (`FNAME` or `FCOMMENT`).
This is proof-only evidence. -/
private structure HeaderZeroPre (flg skip x : UInt64) (n : Nat) : Prop where
  /-- read byte fits in 8 bits -/
  xLt : x.toNat < 256
  /-- flags byte fits in 8 bits -/
  flgLt : flg.toNat < 256
  /-- skip counter fits in 16 bits -/
  skipLt : skip.toNat < 65536
  /-- reserved flag bits are zero -/
  reserved : flg.toNat &&& 224 = 0
  /-- state is either `13` (`FNAME`) or `14` (`FCOMMENT`) -/
  nCases : n = 13 ∨ n = 14

/-- Shared soundness for NUL-terminated string phases `13` and `14`. -/
private theorem headerPhase_zero_step {cont : List Bool → Option (List Bool)}
    {flg skip x n nextS bits bits'} (h1 : HeaderZeroPre flg skip x n)
    (hafter : ∀ b, cont b = headerEval (fieldFromSpec flg.toNat nextS) flg.toNat skip.toNat b)
    (heval :
      ∀ b,
        headerEval n flg.toNat skip.toNat b =
          (Spec.readZeroEnded (b.length + 1) b).bind fun r => cont r.rest)
    (hr : ∀ more : List Bool, Spec.readBits 8 (bits ++ more) = some ⟨x.toNat, bits' ++ more⟩) :
    ValidHeaderState (zeroNextState flg x n nextS) flg skip ∧
      ∀ more : List Bool,
        headerEval n flg.toNat skip.toNat (bits ++ more) =
          headerEval (zeroNextState flg x n nextS).toNat flg.toNat skip.toNat (bits' ++ more) := by
  by_cases hx0 : x = 0
  · refine
      ⟨by
        simpa [zeroNextState, hx0] using
          validHeaderState_of_fieldFrom h1.flgLt h1.skipLt h1.reserved,
        fun more => ?_⟩
    have hxn : x.toNat = 0 := by simp [hx0]
    simp only [zeroNextState, hx0, ↓reduceIte, fieldFromSpec_toNat, heval]
    rw [Spec.readZeroEnded.eq_2]
    simp only [Option.bind_eq_bind, hr more, Option.bind_some, hxn, ↓reduceIte, hafter]
  · have hxn : x.toNat ≠ 0 := fun e => hx0 (UInt64.toNat_inj.mp e)
    have hsn : (UInt64.ofNat n).toNat = n := by rcases h1.nCases with rfl | rfl <;> rfl
    have hnc := h1.nCases
    refine
      ⟨⟨by
          simp [zeroNextState, hx0, hsn]
          omega, h1.flgLt, h1.skipLt, fun _ => h1.reserved, fun h => by
          simp [zeroNextState, hx0, hsn] at h
          omega, fun h => by
          simp [zeroNextState, hx0, hsn] at h
          omega⟩,
        fun more => ?_⟩
    simp only [zeroNextState, hx0, ↓reduceIte, hsn, heval]
    rw [Spec.readZeroEnded.eq_2]
    simp only [Option.bind_eq_bind, hr more, Option.bind_some, hxn, ↓reduceIte]
    have hlr := readBits_rest_length 8 _ (hr more)
    dsimp only at hlr
    rw [readZeroEnded_fuel_eq (by omega)]
    cases Spec.readZeroEnded ((bits' ++ more).length + 1) (bits' ++ more) <;> rfl

private theorem headerPhase_zero_ok {s flg skip x s' flg' skip' bits bits'}
    (hv : ValidHeaderState s flg skip) (hx : x.toNat < 256) (hz : s.toNat = 13 ∨ s.toNat = 14)
    (hstep : HeaderByteStep s flg skip x s' flg' skip' bits bits') :
    ValidHeaderState s' flg' skip' ∧
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat (bits ++ more) =
          headerEval s'.toNat flg'.toNat skip'.toNat (bits' ++ more) := by
  have heq := hstep.eqSpec
  unfold headerByteSpec at heq
  rcases hz with hs13 | hs14
  · have hs : s = 13 := UInt64.toNat_inj.mp (by simpa using hs13)
    simp [hs] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rw [hs13]
    exact
      headerPhase_zero_step (nextS := 14)
        ⟨hx, hv.flgLt, hv.skipLt, hv.reserved (by omega), Or.inl rfl⟩
        (fun _ => headerEval_afterName) (fun _ => rfl) hstep.read
  · have hs : s = 14 := UInt64.toNat_inj.mp (by simpa using hs14)
    simp [hs] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rw [hs14]
    exact
      headerPhase_zero_step (nextS := 15)
        ⟨hx, hv.flgLt, hv.skipLt, hv.reserved (by omega), Or.inr rfl⟩
        (fun _ => headerEval_afterComment) (fun _ => rfl) hstep.read

/-- Soundness for header states `15..16` covering the two `FHCRC` bytes. -/
private theorem headerPhase_hcrc_ok {s flg skip x s' flg' skip' bits bits'}
    (hv : ValidHeaderState s flg skip) (hh : s.toNat = 15 ∨ s.toNat = 16)
    (hstep : HeaderByteStep s flg skip x s' flg' skip' bits bits') :
    ValidHeaderState s' flg' skip' ∧
      ∀ more : List Bool,
        headerEval s.toNat flg.toNat skip.toNat (bits ++ more) =
          headerEval s'.toNat flg'.toNat skip'.toNat (bits' ++ more) := by
  have hfl := hv.flgLt
  have hsl := hv.skipLt
  have heq := hstep.eqSpec
  have hr := hstep.read
  unfold headerByteSpec at heq
  rcases hh with hs15 | hs16
  · have hs : s = 15 := UInt64.toNat_inj.mp (by simpa using hs15)
    simp [hs] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    refine
      ⟨⟨by decide, hfl, hsl, fun _ => hv.reserved (by omega), fun h => by simp at h, fun h => by
          simp at h⟩,
        fun more => ?_⟩
    rw [hs15]
    simp only [headerEval, show (16 : UInt64).toNat = 16 from rfl, show (2 : Nat) = 1 + 1 from rfl,
      readBytes_succ, hr more, Option.bind_some]
    cases Spec.readBits 8 (bits' ++ more) <;> simp [Spec.readBytes]
  · have hs : s = 16 := UInt64.toNat_inj.mp (by simpa using hs16)
    simp [hs] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact
      ⟨⟨by decide, hfl, hsl, fun _ => hv.reserved (by omega), fun h => by simp at h, fun h => by
          simp at h⟩,
        fun more => by simp [hs16, headerEval, hr more]⟩

/-- Failure branch of `headerStep_sound` when `headerByte` rejects `x`. -/
private theorem headerPhase_bad {s flg skip x s' flg' skip' : UInt64} {bits bits' : List Bool}
    (heq : (false, s', flg', skip') = headerByteSpec s flg skip x)
    (hr : ∀ more : List Bool, Spec.readBits 8 (bits ++ more) = some ⟨x.toNat, bits' ++ more⟩) :
    ∀ more : List Bool, headerEval s.toNat flg.toNat skip.toNat (bits ++ more) = none := by
  intro more
  unfold headerByteSpec at heq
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
      repeat
        first
        | cases hf
        | split at hf
  rcases show s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 by omega with hs0 | hs1 | hs2 |
    hs3
  · have hs : s = 0 := UInt64.toNat_inj.mp (by simpa using hs0)
    simp [hs] at heq
    have hne : x.toNat ≠ 31 := fun e => by
      have hx31 : x = 31 := UInt64.toNat_inj.mp (by simpa using e)
      simp [hx31] at heq
    rw [hs0, headerEval_s0_unfold (hr more)]
    simp [hne]
  · have hs : s = 1 := UInt64.toNat_inj.mp (by simpa using hs1)
    simp [hs] at heq
    have hne : x.toNat ≠ 139 := fun e => by
      have hx139 : x = 139 := UInt64.toNat_inj.mp (by simpa using e)
      simp [hx139] at heq
    simp [hs1, headerEval, headerFrom1, hr more, hne]
  · have hs : s = 2 := UInt64.toNat_inj.mp (by simpa using hs2)
    simp [hs] at heq
    have hne : x.toNat ≠ 8 := fun e => by
      have hx8 : x = 8 := UInt64.toNat_inj.mp (by simpa using e)
      simp [hx8] at heq
    simp [hs2, headerEval, headerFrom2, hr more, hne]
  · have hs : s = 3 := UInt64.toNat_inj.mp (by simpa using hs3)
    simp [hs] at heq
    have hnz : x.toNat &&& Spec.flagsReserved ≠ 0 := fun e => by
      have hx0 : x &&& 224 = 0 :=
        UInt64.toNat_inj.mp (by simpa [UInt64.toNat_and, Spec.flagsReserved] using e)
      simp [hx0] at heq
    simp [hs3, headerEval, headerFrom3, hr more, hnz]

/-- Input state and 8-bit read for `headerStep_sound`. This is proof-only evidence. -/
private structure HeaderStepInput {d : Slice UInt8} (c : Window 0 d.len) (c' : Window c.lo c.hi)
    (b b' : BitBuf) (s flg skip x : UInt64) : Prop where
  /-- current header state is valid -/
  vh : ValidHeaderState s flg skip
  /-- header has not finished yet -/
  hs17 : s.toNat < 17
  /-- 8-bit read advancing `(c, b)` to `(c', b')` -/
  took : TookAt (BitPos.of d c b) (BitPos.of d c' b') 8 x.toNat
  /-- read byte fits in 8 bits -/
  xLt : x.toNat < 256

/-- Postcondition and valid-buffer precondition for `headerStep_sound`.
This is proof-only evidence. -/
private structure HeaderStepBuf (b : BitBuf) (s flg skip x s' flg' skip' : UInt64) (ok : Bool) :
    Prop where
  /-- `headerByte` postcondition -/
  post : HeaderBytePost s flg skip x ok s' flg' skip'
  /-- starting bit buffer is well-formed -/
  wf : b.Wf
  /-- starting bit buffer is `ok` -/
  ok : b.ok = true

private theorem headerStep_sound {d c c' b b' s flg skip x s' flg' skip' ok}
    (h1 : HeaderStepInput (d := d) c c' b b' s flg skip x)
    (h2 : HeaderStepBuf b s flg skip x s' flg' skip' ok) :
    (b'.ok = true ∧ ok = true →
        ValidHeaderState s' flg' skip' ∧
          ∀ more : List Bool,
            headerEval s.toNat flg.toNat skip.toNat (BitBuf.stream (Window.rest d c) b ++ more) =
              headerEval s'.toNat flg'.toNat skip'.toNat
                (BitBuf.stream (Window.rest d c') b' ++ more)) ∧
      (b'.ok = true →
        ok = false →
        ∀ more : List Bool,
          headerEval s.toNat flg.toNat skip.toNat (BitBuf.stream (Window.rest d c) b ++ more) =
            none) ∧
      (b'.ok = false →
        (BitBuf.stream (Window.rest d c) b).length < 8 ∧
          headerEval s.toNat flg.toNat skip.toNat (BitBuf.stream (Window.rest d c) b) = none) := by
  have hv := h1.vh
  have hlt := h1.hs17
  have ht := h1.took
  have hx := h1.xLt
  have heq := h2.post hv hx
  have hrOf :
    b'.ok = true →
      ∀ more : List Bool,
        Spec.readBits 8 (BitBuf.stream (Window.rest d c) b ++ more) =
          some ⟨x.toNat, BitBuf.stream (Window.rest d c') b' ++ more⟩ :=
    fun hb' more => readBits_append 8 (ht.readBits_of_ok h2.wf hx hb')
  refine
    ⟨?_, fun hb' hbad =>
      headerPhase_bad
        (by
          rw [← hbad]
          exact heq)
        (hrOf hb'),
      fun hb'f => ?_⟩
  · rintro ⟨hb', hok1⟩
    have heq' : (true, s', flg', skip') = headerByteSpec s flg skip x := by
      rw [← hok1]
      exact heq
    have hst : HeaderByteStep s flg skip x s' flg' skip' _ _ := ⟨heq', hrOf hb'⟩
    rcases
      show
        s.toNat ≤ 3 ∨
          (4 ≤ s.toNat ∧ s.toNat ≤ 9) ∨
          (s.toNat = 10 ∨ s.toNat = 11) ∨
          s.toNat = 12 ∨ (s.toNat = 13 ∨ s.toNat = 14) ∨ (s.toNat = 15 ∨ s.toNat = 16)
        by omega with
      hm | ⟨hf4, hf9⟩ | hxl | hx12 | hz | hh
    · exact headerPhase_magic_ok hv hx hm hst
    · exact headerPhase_fixed_ok hv hf4 hf9 hst
    · exact headerPhase_xlen_ok hv hx hxl hst
    · exact headerPhase_extra_ok hv hx12 hst
    · exact headerPhase_zero_ok hv hx hz hst
    · exact headerPhase_hcrc_ok hv hh hst
  · have hlt8 : (BitBuf.stream (Window.rest d c) b).length < 8 := by
      by_cases hge : 8 ≤ (BitBuf.stream (Window.rest d c) b).length
      · exfalso
        have hb't := (tookAt_ok_iff_le ht h2.wf h2.ok).mpr hge
        rw [hb'f] at hb't
        cases hb't
      · exact Nat.lt_of_not_ge hge
    exact ⟨hlt8, headerEval_short hlt hv.skip12 hlt8⟩

/-! ## Multi-member evaluation and `readMember` loop invariant -/

/-- Full remaining bit stream buffered across `src[inPos ..< inLen)` and `z.bits`. -/
def unseenBits (src : Arr UInt8 65536) (st : GzSnap) : List Bool :=
  BitBuf.stream (inBufSlice src st.inPos.toNat st.inLen.toNat) st.z.bits

/-- Evaluate a single member's remaining bits from a valid `GzSnap` and `Phase` state. -/
def evalFromState (st : GzSnap) (p : Phase) (bits : List Bool) : Option (Spec.Taken (List UInt8)) :=
  if st.phase = gPhaseHeader then do
    let hrest ← headerEval st.headState.toNat st.headFlg.toNat st.headSkip.toNat bits
    let dec ← Phase.eval (.header []) hrest
    let tr ← Spec.readBytes 8 (Spec.align dec.rest)
    if
        Spec.le32 tr.value = Spec.crc32 dec.out ∧
          Spec.le32 (tr.value.drop 4) = dec.out.length % 2 ^ 32 then
      some ⟨dec.out, tr.rest⟩
    else
      none
  else
    if st.phase = gPhaseData then do
      let dec ← Phase.eval p bits
      let tr ← Spec.readBytes 8 (Spec.align dec.rest)
      if
          Spec.le32 tr.value = Spec.crc32 dec.out ∧
            Spec.le32 (tr.value.drop 4) = dec.out.length % 2 ^ 32 then
        some ⟨dec.out, tr.rest⟩
      else
        none
    else
      if st.phase = gPhaseTrailer then do
        let tr ← Spec.readBytes 8 (Spec.align bits)
        if
            Spec.le32 tr.value = Spec.crc32 p.hist ∧
              Spec.le32 (tr.value.drop 4) = p.hist.length % 2 ^ 32 then
          some ⟨p.hist, tr.rest⟩
        else
          none
      else
        if st.phase = gPhaseCheck then
          if st.wantCrc.toNat = Spec.crc32 p.hist ∧ st.wantSize.toNat = p.hist.length % 2 ^ 32 then
            some ⟨p.hist, bits⟩
          else none
        else none

theorem evalFromState_init {st : GzSnap} {bits : List Bool} (hp : st.phase = gPhaseHeader)
    (h0 : st.headState = 0) : evalFromState st (.header []) bits = Spec.member bits := by
  simp only [evalFromState, hp, ↓reduceIte, h0, UInt64.toNat_zero, headerEval, Option.bind_eq_bind,
    Spec.member, Phase.eval, Spec.inflate]
  cases Spec.header bits <;> simp

/-- Append lemma for the trailer check tail shared by phases `0`, `1`, and `2`. -/
private theorem evalFromState_trailer_append {out : List UInt8} {bits more : List Bool}
    {m : Spec.Taken (List UInt8)} (hm : more.length % 8 = 0)
    (he :
      (Spec.readBytes 8 (Spec.align bits) >>= fun tr =>
          if
              Spec.le32 tr.value = Spec.crc32 out ∧
                Spec.le32 (tr.value.drop 4) = out.length % 2 ^ 32 then
            some (Spec.Taken.mk out tr.rest)
          else none) =
        some m) :
    (Spec.readBytes 8 (Spec.align (bits ++ more)) >>= fun tr =>
        if
            Spec.le32 tr.value = Spec.crc32 out ∧
              Spec.le32 (tr.value.drop 4) = out.length % 2 ^ 32 then
          some (Spec.Taken.mk out tr.rest)
        else none) =
      some ⟨m.value, m.rest ++ more⟩ := by
  simp only [Option.bind_eq_bind] at he ⊢
  cases ht : Spec.readBytes 8 (Spec.align bits) with
  | none => simp [ht] at he
  | some tr =>
    simp only [ht, Option.bind_some] at he
    rw [align_append hm, readBytes_append 8 ht, Option.bind_some]
    split at he <;> rename_i hchk
    · cases he
      simp [hchk]
    · cases he

theorem evalFromState_append {st p bits more m} (hm : more.length % 8 = 0)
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
        exact evalFromState_trailer_append hm he
  · split at he <;> rename_i h1
    · simp only [h1, hd0, ↓reduceIte, Option.bind_eq_bind] at he ⊢
      cases hd : Phase.eval p bits with
      | none => simp [hd] at he
      | some dec =>
        simp only [hd, Option.bind_some] at he
        rw [Phase.eval_append hm hd, Option.bind_some]
        exact evalFromState_trailer_append hm he
    · split at he <;> rename_i h2
      · simp only [h2, ht0, ht1, ↓reduceIte] at he ⊢
        exact evalFromState_trailer_append hm he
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
  if st.phase = gPhaseHeader ∧ st.headState.toNat = 0 ∧ bits = [] then some prefixOut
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
    {bits : List Bool} (hne : bits ≠ [] ∨ st.phase ≠ gPhaseHeader ∨ st.headState.toNat ≠ 0)
    (hnone : evalFromState st p bits = none) : tailGunzip prefixOut st p bits = none := by
  have hcond : ¬(st.phase = gPhaseHeader ∧ st.headState.toNat = 0 ∧ bits = []) := by
    rintro ⟨hp, hs, rfl⟩
    rcases hne with h | h | h
    · exact h rfl
    · exact h hp
    · exact h hs
  simp [tailGunzip, hcond, hnone]

theorem tailGunzip_of_eval_eq {prefixOut st1 st2 p1 p2 b1 b2}
    (h1 : b1 ≠ [] ∨ st1.phase ≠ gPhaseHeader ∨ st1.headState.toNat ≠ 0)
    (h2 : b2 ≠ [] ∨ st2.phase ≠ gPhaseHeader ∨ st2.headState.toNat ≠ 0)
    (heq : evalFromState st1 p1 b1 = evalFromState st2 p2 b2) :
    tailGunzip prefixOut st1 p1 b1 = tailGunzip prefixOut st2 p2 b2 := by
  have hc1 : ¬(st1.phase = gPhaseHeader ∧ st1.headState.toNat = 0 ∧ b1 = []) := by
    rintro ⟨a, b, rfl⟩
    rcases h1 with h | h | h
    · exact h rfl
    · exact h a
    · exact h b
  have hc2 : ¬(st2.phase = gPhaseHeader ∧ st2.headState.toNat = 0 ∧ b2 = []) := by
    rintro ⟨a, b, rfl⟩
    rcases h2 with h | h | h
    · exact h rfl
    · exact h a
    · exact h b
  simp only [tailGunzip, hc1, hc2, ↓reduceIte, heq]

theorem tailGunzip_finish_empty {prefixOut : List UInt8} {st : GzSnap} {p : Phase}
    (hp : st.phase = gPhaseCheck) (hcrc : st.wantCrc.toNat = Spec.crc32 p.hist)
    (hsz : st.wantSize.toNat = p.hist.length % 2 ^ 32) :
    tailGunzip prefixOut st p [] = some (prefixOut ++ p.hist) := by
  have h0 : gPhaseCheck ≠ gPhaseHeader := by decide
  have h1 : gPhaseCheck ≠ gPhaseData := by decide
  have h2 : gPhaseCheck ≠ gPhaseTrailer := by decide
  simp [tailGunzip, evalFromState, hp, h0, h1, h2, hcrc, hsz, Spec.members]

/-- Verified trailer check state for advancing to the next gzip member.
This is proof-only evidence. -/
private structure CheckTrailerReady (st : GzSnap) (p : Phase) : Prop where
  /-- snapshot is in `gPhaseCheck` -/
  phase : st.phase = gPhaseCheck
  /-- expected CRC matches `Spec.crc32 p.hist` -/
  crc : st.wantCrc.toNat = Spec.crc32 p.hist
  /-- expected ISIZE matches `p.hist.length % 2 ^ 32` -/
  size : st.wantSize.toNat = p.hist.length % 2 ^ 32

private theorem tailGunzip_finish_next {prefixOut st stNext p bits} (h1 : CheckTrailerReady st p)
    (hnextPhase : stNext.phase = gPhaseHeader) (hnextHead : stNext.headState = 0) :
    tailGunzip prefixOut st p bits = tailGunzip (prefixOut ++ p.hist) stNext (.header []) bits := by
  have hc0 : gPhaseCheck ≠ gPhaseHeader := by decide
  have hc1 : gPhaseCheck ≠ gPhaseData := by decide
  have hc2 : gPhaseCheck ≠ gPhaseTrailer := by decide
  rw [tailGunzip_init (prefixOut ++ p.hist) bits hnextPhase hnextHead]
  simp [tailGunzip, evalFromState, h1.phase, hc0, hc1, hc2, h1.crc, h1.size]

/-- Header-phase payload of `MemberStateInv`. This is proof-only evidence. -/
structure MemberHeaderInv (st : GzSnap) (win : Arr UInt8 98304) (p : Phase) : Prop where
  /-- header state invariant -/
  vh : ValidHeaderState st.headState st.headFlg st.headSkip
  /-- header is not yet complete -/
  hs17 : st.headState.toNat < 17
  /-- DEFLATE block is freshly initialized -/
  blk : st.z.block = ⟨modeHeader, false, 0⟩
  /-- DEFLATE tables are valid -/
  codes : CodesInv st.z.codes
  /-- no output bytes written yet -/
  out0 : st.outPos.toNat = 0
  /-- abstract phase is `.header []` -/
  phase : p = .header []
  /-- window matches empty history -/
  wm : WindowMatches [] 0 win
  /-- bit buffer is well-formed -/
  wf : st.z.bits.Wf
  /-- bit buffer is valid -/
  ok : st.z.bits.ok = true

/-- Data-phase payload of `MemberStateInv`. This is proof-only evidence. -/
structure MemberDataInv (st : GzSnap) (win : Arr UInt8 98304) (p : Phase) : Prop where
  /-- block mode is not `modeEnd` -/
  neEnd : st.z.block.mode ≠ modeEnd
  /-- block mode is not `modeError` -/
  neErr : st.z.block.mode ≠ modeError
  /-- abstract phase is not `.error` -/
  pNeErr : p ≠ .error
  /-- abstract phase is not `.done` -/
  pNeDone : ∀ h, p ≠ .done h
  /-- DEFLATE state invariant holds -/
  state : StateInv st.z.bits st.z.block st.z.codes win st.outPos.toNat p

/-- Trailer-check-phase payload of `MemberStateInv`. This is proof-only evidence. -/
structure MemberCheckInv (st : GzSnap) (win : Arr UInt8 98304) (p : Phase) : Prop where
  /-- abstract phase is `.done` with matching `StateInv` -/
  doneState :
    ∃ hist,
      p = .done hist ∧ StateInv st.z.bits st.z.block st.z.codes win st.outPos.toNat (.done hist)
  /-- bit buffer is byte-aligned -/
  mod8 : st.z.bits.count.toNat % 8 = 0
  /-- expected CRC fits in 32 bits -/
  crcLt : st.wantCrc.toNat < 2 ^ 32
  /-- expected size fits in 32 bits -/
  sizeLt : st.wantSize.toNat < 2 ^ 32

/-- State invariant connecting snapshot `st` and window `win` to abstract `Phase` `p`. -/
def MemberStateInv (st : GzSnap) (win : Arr UInt8 98304) (p : Phase) : Prop :=
  st.phase.toNat ≤ 4 ∧
    if st.phase = gPhaseHeader then MemberHeaderInv st win p
    else
      if st.phase = gPhaseData then MemberDataInv st win p
      else
        if st.phase = gPhaseTrailer then
          ∃ hist,
            p = .done hist ∧
              StateInv st.z.bits st.z.block st.z.codes win st.outPos.toNat (.done hist)
        else
          if st.phase = gPhaseCheck then MemberCheckInv st win p
          else st.phase = gPhaseError ∧ st.z.bits.Wf ∧ CodesInv st.z.codes

theorem memberStateInv_wf {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (h : MemberStateInv st win p) : st.z.bits.Wf := by
  rcases h with ⟨_, h⟩
  split at h
  · exact h.wf
  · split at h
    · exact h.state.wf
    · split at h
      · obtain ⟨_, _, hs⟩ := h
        exact hs.wf
      · split at h
        · obtain ⟨_, _, hs⟩ := h.doneState
          exact hs.wf
        · exact h.2.1

theorem memberStateInv_bits_ok {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (h : MemberStateInv st win p) (hle : st.phase.toNat ≤ 3) : st.z.bits.ok = true := by
  rcases h with ⟨_, h⟩
  split at h
  · exact h.ok
  · split at h
    · have hne := h.pNeErr
      cases h.state <;> simp_all
    · split at h
      · obtain ⟨_, _, hs⟩ := h
        cases hs
        assumption
      · split at h
        · obtain ⟨_, _, hs⟩ := h.doneState
          cases hs
          assumption
        · exfalso
          have h4 : st.phase = gPhaseError := h.1
          rw [h4] at hle
          simp [gPhaseError] at hle

/-- Extract `WindowMatches` from a non-error `StateInv`. -/
private theorem stateInv_windowMatches {b blk k win out p} (hs : StateInv b blk k win out p)
    (hne : p ≠ .error) : WindowMatches p.hist out win := by
  cases hs with
  | header hw _ hk _ _ hwm => simpa [Phase.hist] using hwm
  | stored hw _ hk _ hm _ _ hwm => simpa [Phase.hist] using hwm
  | codes hw _ hk _ hm _ _ hwm => simpa [Phase.hist] using hwm
  | done hw _ hk _ _ hwm => simpa [Phase.hist] using hwm
  | error => exact absurd rfl hne

theorem memberStateInv_window {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (h : MemberStateInv st win p) (hne : st.phase ≠ gPhaseError) :
    WindowMatches p.hist st.outPos.toNat win := by
  rcases h with ⟨_, h⟩
  split at h
  · rw [h.phase, h.out0]
    exact h.wm
  · split at h
    · exact stateInv_windowMatches h.state h.pNeErr
    · split at h
      · obtain ⟨_, hp, hs⟩ := h
        rw [hp]
        exact stateInv_windowMatches hs (by simp)
      · split at h
        · obtain ⟨_, hp, hs⟩ := h.doneState
          rw [hp]
          exact stateInv_windowMatches hs (by simp)
        · exact absurd h.1 hne

private theorem memberStateInv_ne_error_of_phase {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (h : MemberStateInv st win p) (hne : st.phase ≠ gPhaseError) : p ≠ .error := by
  intro rfl
  rcases h with ⟨_, hm⟩
  split at hm
  · exact absurd hm.phase (by simp)
  · split at hm
    · exact absurd rfl hm.pNeErr
    · split at hm
      · obtain ⟨_, hc, _⟩ := hm
        cases hc
      · split at hm
        · obtain ⟨_, hc, _⟩ := hm.doneState
          cases hc
        · exact hne hm.1

/-- Termination measure for `readMember` loop iterations in phases `0..2`. -/
def readMemberMeasure (phase : UInt64) (p : Phase) (bits : List Bool) : Nat :=
  if phase = gPhaseHeader then 2 * bits.length + 4
  else if phase = gPhaseData then Phase.measure p bits + 1 else 2 * bits.length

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

/-- Structural frame of `ReadMemberLoopInv` recording buffer bounds and preserved fields.
This is proof-only evidence. -/
structure ReadMemberLoopFrame (d : Slice UInt8) (src : Arr UInt8 65536) (st0 : GzSnap) (out : Nat)
    (c : Window 0 d.len) (st : GzSnap) : Prop where
  /-- slice carries the same bytes as `src` -/
  hd : d.toList = src.toList
  /-- initial `inLen ≤ 65536` -/
  h65 : st0.inLen.toNat ≤ 65536
  /-- initial `inPos ≤ inLen` -/
  hin0 : st0.inPos.toNat ≤ st0.inLen.toNat
  /-- initial bit buffer is well-formed -/
  hbwf0 : st0.z.bits.Wf
  /-- window upper bound equals `st0.inLen` -/
  hchi : c.hi = st0.inLen.toNat
  /-- cursor only moves forward from `st0.inPos` -/
  hclo : st0.inPos.toNat ≤ c.lo
  /-- cursor stays within bounds -/
  hlohi : c.lo ≤ c.hi
  /-- snapshot `inPos` unchanged during loop -/
  inPos : st.inPos = st0.inPos
  /-- snapshot `inLen` unchanged during loop -/
  inLen : st.inLen = st0.inLen
  /-- snapshot `eof` unchanged during loop -/
  eof : st.eof = st0.eof
  /-- snapshot `limit` unchanged during loop -/
  limit : st.limit = st0.limit
  /-- output position only moves forward -/
  out0 : st0.outPos.toNat ≤ out
  /-- output position stays within `limit` -/
  outLim : out ≤ st0.limit.toNat
  /-- snapshot `outPos` matches `out` -/
  outEq : st.outPos.toNat = out
  /-- phase tag stays in `0..4` -/
  phaseLe : st.phase.toNat ≤ 4

/-- Phase-specific semantic payload of `ReadMemberLoopInv` at abstract phase `p`.
This is proof-only evidence. -/
structure ReadMemberLoopAt (d : Slice UInt8) (src : Arr UInt8 65536) (st0 : GzSnap) (p0 : Phase)
    (pref suff : List Nat) (out : Nat) (c : Window 0 d.len) (st : GzSnap) (win : Arr UInt8 98304)
    (p : Phase) : Prop where
  /-- state invariant at `p` -/
  minv : MemberStateInv st win p
  /-- output bytes agree with `p0 → p` when non-error -/
  step : st.phase ≠ gPhaseError → Phase.StepOut p0 p st0.outPos.toNat out
  /-- before EOF, an error rules out every extension -/
  errN :
    (!st0.eof = true ∧ st.phase = gPhaseError) →
      ∀ tail : List UInt8, evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) = none
  /-- non-error state preserves `evalFromState` on every extension -/
  cont :
    st.phase ≠ gPhaseError →
      ∀ tail : List UInt8,
        evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) =
          evalFromState st p (BitBuf.stream (Window.rest d c) st.z.bits ++ Spec.bitsOf tail)
  /-- error state means current buffer fails `evalFromState` -/
  errE : st.phase = gPhaseError → evalFromState st0 p0 (unseenBits src st0) = none
  /-- staying at header byte 0 means no input was consumed -/
  stay0 :
    st.phase = gPhaseHeader →
      st.headState.toNat = 0 →
      c.lo = st0.inPos.toNat ∧
        st.z.bits = st0.z.bits ∧ st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0
  /-- empty initial header stream remains empty if non-error -/
  znil :
    st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0 ∧ unseenBits src st0 = [] →
      st.phase ≠ gPhaseError →
      st.phase = gPhaseHeader ∧
        st.headState.toNat = 0 ∧ BitBuf.stream (Window.rest d c) st.z.bits = []
  /-- either the loop has stopped or the termination measure strictly tracks `pref.length` -/
  stop :
    ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat ∨
      (suff ≠ [] ∧
        readMemberMeasure st.phase p (BitBuf.stream (Window.rest d c) st.z.bits) + pref.length ≤
          readMemberMeasure st0.phase p0 (unseenBits src st0))

/-- Loop invariant of `Gzip.readMember`. This is proof-only evidence. -/
structure ReadMemberLoopInv (d : Slice UInt8) (src : Arr UInt8 65536) (st0 : GzSnap) (p0 : Phase)
    (pref suff : List Nat) (out : Nat) (c : Window 0 d.len) (st : GzSnap) (win : Arr UInt8 98304) :
    Prop where
  /-- buffer and snapshot frame invariants -/
  frame : ReadMemberLoopFrame d src st0 out c st
  /-- abstract phase witness and semantic agreement -/
  atPhase : ∃ p : Phase, ReadMemberLoopAt d src st0 p0 pref suff out c st win p

/-- Relational postcondition body of `Gzip.readMember` for concrete `p0` and `p1`.
This is proof-only evidence. -/
structure ReadMemberPostOf (st0 st1 : GzSnap) (src : Arr UInt8 65536) (win1 : Arr UInt8 98304)
    (p0 p1 : Phase) : Prop where
  /-- `eof` preserved -/
  eof : st1.eof = st0.eof
  /-- `inLen` preserved -/
  inLen : st1.inLen = st0.inLen
  /-- `limit` preserved -/
  limit : st1.limit = st0.limit
  /-- final `inPos ≤ inLen` -/
  inPosLe : st1.inPos.toNat ≤ st1.inLen.toNat
  /-- `inPos` only advances -/
  inPosGe : st0.inPos.toNat ≤ st1.inPos.toNat
  /-- `outPos` only advances -/
  outPosGe : st0.outPos.toNat ≤ st1.outPos.toNat
  /-- `outPos` stays within `limit` -/
  outPosLe : st1.outPos.toNat ≤ st1.limit.toNat
  /-- state invariant at `p1` -/
  minv : MemberStateInv st1 win1 p1
  /-- output bytes agree with `p0 → p1` when non-error -/
  step : st1.phase ≠ gPhaseError → Phase.StepOut p0 p1 st0.outPos.toNat st1.outPos.toNat
  /-- loop stop condition holds -/
  stopped :
    ReadMemberStopped st0.eof (inBufSlice src st1.inPos.toNat st1.inLen.toNat).length st1.phase
      st1.outPos.toNat st1.limit.toNat
  /-- before EOF, error rules out every extension -/
  errN :
    (!st0.eof = true ∧ st1.phase = gPhaseError) →
      ∀ tail : List UInt8, evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) = none
  /-- non-error state preserves `evalFromState` on every extension -/
  cont :
    st1.phase ≠ gPhaseError →
      ∀ tail : List UInt8,
        evalFromState st0 p0 (unseenBits src st0 ++ Spec.bitsOf tail) =
          evalFromState st1 p1 (unseenBits src st1 ++ Spec.bitsOf tail)
  /-- error state means current buffer fails `evalFromState` -/
  errE : st1.phase = gPhaseError → evalFromState st0 p0 (unseenBits src st0) = none
  /-- staying at header byte 0 means no input was consumed -/
  stay0 :
    st1.phase = gPhaseHeader →
      st1.headState.toNat = 0 →
      st1.inPos = st0.inPos ∧
        st1.z.bits = st0.z.bits ∧ st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0
  /-- empty initial header stream remains empty if non-error -/
  znil :
    st0.phase = gPhaseHeader ∧ st0.headState.toNat = 0 ∧ unseenBits src st0 = [] →
      st1.phase ≠ gPhaseError →
      st1.phase = gPhaseHeader ∧ st1.headState.toNat = 0 ∧ unseenBits src st1 = []

/-- Postcondition of `Gzip.readMember`. -/
def ReadMemberPost (st0 : GzSnap) (src : Arr UInt8 65536) (win0 : Arr UInt8 98304) (st1 : GzSnap)
    (win1 : Arr UInt8 98304) : Prop :=
  st0.inLen.toNat ≤ 65536 →
    st0.inPos.toNat ≤ st0.inLen.toNat →
    st0.limit.toNat ≤ 98304 →
    st0.outPos.toNat ≤ st0.limit.toNat →
    st0.phase.toNat ≤ 2 →
    ∀ p0 : Phase, MemberStateInv st0 win0 p0 → ∃ p1 : Phase, ReadMemberPostOf st0 st1 src win1 p0 p1

private theorem phase_stepOut_trans {p0 p1 p2 : Phase} {o0 o1 o2 : Nat}
    (h1 : Phase.StepOut p0 p1 o0 o1) (h2 : Phase.StepOut p1 p2 o1 o2) (hne1 : p1 ≠ .error)
    (hne2 : p2 ≠ .error) : Phase.StepOut p0 p2 o0 o2 := by
  cases p1 with
  | error => exact absurd rfl hne1
  | header _
  | stored _ _ _
  | codes a b c d
  | done _ =>
    rcases h1 with ⟨a1, ha1, ho1⟩
    cases p2 with
    | error => exact absurd rfl hne2
    | header _
    | stored _ _ _
    | codes a b c d
    | done _ =>
      rcases h2 with ⟨a2, ha2, ho2⟩
      refine ⟨a1 ++ a2, by simp [ha2, ha1], ?_⟩
      simp [ho2, ho1]
      omega

private theorem evalFromState_of_headerEval_none {st : GzSnap} {p : Phase} {bits : List Bool}
    (hp : st.phase = gPhaseHeader)
    (hn : headerEval st.headState.toNat st.headFlg.toNat st.headSkip.toNat bits = none) :
    evalFromState st p bits = none := by simp [evalFromState, hp, hn]

private theorem evalFromState_of_phase_none {st : GzSnap} {p : Phase} {bits : List Bool}
    (hp : st.phase = gPhaseData) (hn : Phase.eval p bits = none) :
    evalFromState st p bits = none := by
  have hne : gPhaseData ≠ gPhaseHeader := by decide
  simp [evalFromState, hp, hne, hn]

private theorem evalFromState_of_trailer_none {st : GzSnap} {p : Phase} {bits : List Bool}
    (hp : st.phase = gPhaseTrailer) (hn : Spec.readBytes 8 (Spec.align bits) = none) :
    evalFromState st p bits = none := by
  have h1 : gPhaseTrailer ≠ gPhaseHeader := by decide
  have h2 : gPhaseTrailer ≠ gPhaseData := by decide
  simp [evalFromState, hp, h1, h2, hn]

private theorem measure_header_to_data {s0 s1 : List Bool} (hlen : s1.length + 8 = s0.length) :
    readMemberMeasure gPhaseData (.header []) s1 <
      readMemberMeasure gPhaseHeader (.header []) s0 := by
  have hne : gPhaseData ≠ gPhaseHeader := by decide
  simp only [readMemberMeasure, ↓reduceIte, hne, Phase.measure]
  omega

/-- Initial input bounds used to prove `budget_lt_absurd`. This is proof-only evidence. -/
private structure BudgetInputBounds (st0 : GzSnap) : Prop where
  /-- bit buffer is well-formed -/
  wf : st0.z.bits.Wf
  /-- buffered length fits in 64 KiB -/
  lenLe : st0.inLen.toNat ≤ 65536
  /-- cursor does not exceed `inLen` -/
  posLe : st0.inPos.toNat ≤ st0.inLen.toNat

private theorem budget_lt_absurd {src st0 p0 prefLen m} (h1 : BudgetInputBounds st0)
    (hm : m + prefLen ≤ readMemberMeasure st0.phase p0 (unseenBits src st0))
    (hfull : prefLen = (st0.inLen.toNat - st0.inPos.toNat) * 16 + 256) : False := by
  have hlen :
    (unseenBits src st0).length =
      st0.z.bits.count.toNat + 8 * (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length :=
    BitBuf.length_stream _ _
  have hslen :
    (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length =
      st0.inLen.toNat - st0.inPos.toNat := by
    have := h1.lenLe
    have := h1.posLe
    simp [inBufSlice, List.length_take, List.length_drop, Vector.length_toList]
    omega
  have hc64 := h1.wf.1
  have hmeas :
    readMemberMeasure st0.phase p0 (unseenBits src st0) ≤ 2 * (unseenBits src st0).length + 4 :=
    readMemberMeasure_le
  omega

private theorem rest_length_bits {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    (hle : 1024 ≤ (Window.rest d c).length) :
    8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
  rw [BitBuf.length_stream]
  omega

private theorem headerByteSpec_pos {s flg skip x hs1 hf1 hk1 : UInt64} {ok : Bool}
    (hv : ValidHeaderState s flg skip) (hx : x.toNat < 256)
    (hbp : HeaderBytePost s flg skip x ok hs1 hf1 hk1) : hs1.toNat ≠ 0 := by
  have heq := hbp hv hx
  unfold headerByteSpec at heq
  simp only [beq_iff_eq] at heq
  by_cases h0 : s = 0
  · simp [h0] at heq
    rcases heq with ⟨_, rfl, _, _⟩
    decide
  by_cases h1 : s = 1
  · simp [h1] at heq
    rcases heq with ⟨_, rfl, _, _⟩
    decide
  by_cases h2 : s = 2
  · simp [h2] at heq
    rcases heq with ⟨_, rfl, _, _⟩
    decide
  by_cases h3 : s = 3
  · simp [h3] at heq
    rcases heq with ⟨_, rfl, _, _⟩
    decide
  by_cases h9lt : s < 9
  · simp only [h0, h1, h2, h3, h9lt, ↓reduceIte, Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _, _⟩
    have hlt : s.toNat < 9 := UInt64.lt_iff_toNat_lt.mp h9lt
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [h0, h1, h2, h3, h9lt, ↓reduceIte] at heq
  repeat
    first
    | ( split at heq
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl, _, _⟩
          first
          | decide
          | ( rw [fieldFromSpec_toNat]
              exact fieldFromSpec_ne_zero flg.toNat _)
          | ( split
              · rw [fieldFromSpec_toNat]
                exact fieldFromSpec_ne_zero flg.toNat _
              · first
                | decide
                | simp [‹s = _›]))
    | ( simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨_, rfl, _, _⟩
        decide)

/-- Shared context for one loop iteration of `Gzip.readMember`. This is data. -/
structure ReadMemberCtx where
  /-- input byte slice -/
  d : Slice UInt8
  /-- input buffer array -/
  src : Arr UInt8 65536
  /-- initial snapshot before `readMember` -/
  st0 : GzSnap
  /-- initial abstract phase -/
  p0 : Phase
  /-- completed loop prefix -/
  pref : List Nat
  /-- remaining loop suffix after `cur` -/
  suff : List Nat
  /-- current loop index -/
  cur : Nat
  /-- current output position -/
  out : Nat
  /-- current input cursor window -/
  c : Window 0 d.len
  /-- current reader snapshot -/
  st : GzSnap
  /-- current output window -/
  win : Arr UInt8 98304

/-- Repack a subwindow `c1 : Window ctx.c.lo ctx.c.hi` back into `Window 0 ctx.d.len`. -/
def ReadMemberCtx.repack (ctx : ReadMemberCtx) (c1 : Window ctx.c.lo ctx.c.hi) :
    Window 0 ctx.d.len :=
  ⟨c1.lo, c1.hi, by
    have := ctx.c.inside
    have := c1.inside
    omega⟩

/-- Header-phase step data for `readMemberStep_header`. This is data. -/
structure HeaderLoopStep (ctx : ReadMemberCtx) where
  /-- cursor after reading 1 byte -/
  c1 : Window ctx.c.lo ctx.c.hi
  /-- bit buffer after reading 1 byte -/
  b1 : BitBuf
  /-- byte read -/
  x : UInt64
  /-- whether `headerByte` accepted `x` -/
  ok : Bool
  /-- next header state -/
  hs1 : UInt64
  /-- next header flags -/
  hf1 : UInt64
  /-- next header skip counter -/
  hk1 : UInt64

/-- Next phase computed by `readMember` after one header byte. -/
def HeaderLoopStep.nextPhase {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx) : UInt64 :=
  if !s.b1.ok then gPhaseError
  else if !s.ok then gPhaseError else if s.hs1 == 17 then gPhaseData else gPhaseHeader

/-- Next snapshot computed by `readMember` after one header byte. -/
def HeaderLoopStep.nextSnap {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx) : GzSnap :=
  ⟨s.nextPhase, s.hs1, s.hf1, s.hk1,
    { block := ctx.st.z.block, bits := s.b1, codes := ctx.st.z.codes }, ctx.st.inPos, ctx.st.inLen,
    ctx.st.eof, ctx.st.outPos, ctx.st.limit, ctx.st.wantCrc, ctx.st.wantSize⟩

/-- Hypotheses for `readMemberStep_header`. This is proof-only evidence. -/
structure HeaderLoopStep.Ok {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx) : Prop where
  /-- loop invariant holds before the step -/
  inv :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
      ctx.st ctx.win
  /-- loop has not stopped -/
  notStopped :
    ¬ReadMemberStopped ctx.st0.eof (Window.rest ctx.d ctx.c).length ctx.st.phase ctx.out
        ctx.st0.limit.toNat
  /-- currently in header phase -/
  hp : ctx.st.phase = gPhaseHeader
  /-- reading 8 bits produced `s.x` -/
  ht : TookAt (BitPos.of ctx.d ctx.c ctx.st.z.bits) (BitPos.of ctx.d s.c1 s.b1) 8 s.x.toNat
  /-- `x < 256` -/
  hx : s.x.toNat < 256
  /-- `headerByte` postcondition -/
  hbp : HeaderBytePost ctx.st.headState ctx.st.headFlg ctx.st.headSkip s.x s.ok s.hs1 s.hf1 s.hk1
  /-- suffix empty implies full budget used -/
  hsuff :
    ctx.suff = [] → ctx.pref.length + 1 = (ctx.st0.inLen.toNat - ctx.st0.inPos.toNat) * 16 + 256

/-- Updated cursor and snapshot fields for `readMemberFrame_step`.
This is proof-only evidence. -/
private structure ReadMemberFrameStep (ctx : ReadMemberCtx) (c1 : Window ctx.c.lo ctx.c.hi)
    (st' : GzSnap) (out1 : Nat) : Prop where
  /-- window upper bound stays unchanged -/
  hi : c1.hi = ctx.c.hi
  /-- snapshot `inPos` unchanged -/
  inPos : st'.inPos = ctx.st.inPos
  /-- snapshot `inLen` unchanged -/
  inLen : st'.inLen = ctx.st.inLen
  /-- snapshot `eof` unchanged -/
  eof : st'.eof = ctx.st.eof
  /-- snapshot `limit` unchanged -/
  limit : st'.limit = ctx.st.limit
  /-- output cursor did not go below `st0.outPos` -/
  out0 : ctx.st0.outPos.toNat ≤ out1
  /-- output cursor stays within `st0.limit` -/
  outLim : out1 ≤ ctx.st0.limit.toNat
  /-- snapshot `outPos` matches `out1` -/
  outEq : st'.outPos.toNat = out1
  /-- phase code stays in `0..4` -/
  phaseLe : st'.phase.toNat ≤ 4

/-- Build the updated `ReadMemberLoopFrame` after one cursor step. -/
private theorem readMemberFrame_step {ctx : ReadMemberCtx} {c1 : Window ctx.c.lo ctx.c.hi}
    {st' : GzSnap} {out1 : Nat} (f : ReadMemberLoopFrame ctx.d ctx.src ctx.st0 ctx.out ctx.c ctx.st)
    (h : ReadMemberFrameStep ctx c1 st' out1) :
    ReadMemberLoopFrame ctx.d ctx.src ctx.st0 out1 (ctx.repack c1) st' :=
  ⟨f.hd, f.h65, f.hin0, f.hbwf0, h.hi.trans f.hchi, Nat.le_trans f.hclo c1.inside.1, c1.inside.2.1,
    h.inPos.trans f.inPos, h.inLen.trans f.inLen, h.eof.trans f.eof, h.limit.trans f.limit, h.out0,
    h.outLim, h.outEq, h.phaseLe⟩

/-- Error-snapshot validity for `memberStateInv_error` and `readMemberLoop_step_error`.
This is proof-only evidence. -/
private structure ErrorSnapOk (st : GzSnap) : Prop where
  /-- snapshot is in `gPhaseError` -/
  phase : st.phase = gPhaseError
  /-- bit buffer is well-formed -/
  wf : st.z.bits.Wf
  /-- code tables satisfy `CodesInv` -/
  codes : CodesInv st.z.codes

/-- Build a `MemberStateInv` in `gPhaseError`. -/
private theorem memberStateInv_error {st : GzSnap} {win : Arr UInt8 98304} (h : ErrorSnapOk st) :
    MemberStateInv st win .error := by
  have h0 : gPhaseError ≠ gPhaseHeader := by decide
  have h1 : gPhaseError ≠ gPhaseData := by decide
  have h2 : gPhaseError ≠ gPhaseTrailer := by decide
  have h3 : gPhaseError ≠ gPhaseCheck := by decide
  refine
    ⟨by
      rw [h.phase]
      decide, ?_⟩
  simp only [h.phase, h0, h1, h2, h3, ↓reduceIte]
  exact ⟨trivial, h.wf, h.codes⟩

/-- Shared error-transition builder for `readMemberStep_{header,data,trailer}`. -/
private theorem readMemberLoop_step_error {ctx : ReadMemberCtx} {c1 st' out1 win1}
    (hframe : ReadMemberLoopFrame ctx.d ctx.src ctx.st0 out1 (ctx.repack c1) st')
    (hinv : ErrorSnapOk st')
    (herrN :
      !ctx.st0.eof = true →
        ∀ tail : List UInt8,
          evalFromState ctx.st0 ctx.p0 (unseenBits ctx.src ctx.st0 ++ Spec.bitsOf tail) = none)
    (herrE : evalFromState ctx.st0 ctx.p0 (unseenBits ctx.src ctx.st0) = none) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff out1
      (ctx.repack c1) st' win1 := by
  have hne_hdr : st'.phase ≠ gPhaseHeader := by
    rw [hinv.phase]
    decide
  exact
    ⟨hframe, .error, memberStateInv_error hinv, (fun h => absurd hinv.phase h),
      (fun h => herrN h.1), (fun h => absurd hinv.phase h), (fun _ => herrE),
      (fun h => absurd h hne_hdr), (fun _ h => absurd hinv.phase h),
      Or.inl
        (Or.inl
          (by
            rw [hinv.phase]
            decide))⟩

/-- Header-phase error branch of `readMemberStep_header` on a bad byte or short input. -/
private theorem readMemberStep_header_err {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx)
    (hok : s.Ok) {p : Phase}
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win p)
    (herr : s.nextPhase = gPhaseError ∧ (s.b1.ok = true ∧ s.ok = false ∨ s.b1.ok = false)) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff ctx.out
      (ctx.repack s.c1) s.nextSnap ctx.win := by
  have f := hok.inv.frame
  have hmh : MemberHeaderInv ctx.st ctx.win p := by
    have hm := ha.minv.2
    simp only [hok.hp, ↓reduceIte] at hm
    exact hm
  have hsound := headerStep_sound ⟨hmh.vh, hmh.hs17, hok.ht, hok.hx⟩ ⟨hok.hbp, hmh.wf, hmh.ok⟩
  have hph : s.nextSnap.phase = gPhaseError := herr.1
  have hp_ne : ctx.st.phase ≠ gPhaseError := by
    rw [hok.hp]
    decide
  have h1024 : !ctx.st0.eof = true → 1024 ≤ (Window.rest ctx.d ctx.c).length := fun hne =>
    Classical.byCases (fun hge : 1024 ≤ (Window.rest ctx.d ctx.c).length => hge)
      (fun hlt => absurd (Or.inr (Or.inl ⟨hne, Nat.lt_of_not_ge hlt⟩)) hok.notStopped)
  refine
    readMemberLoop_step_error
      (readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) f
        ⟨hok.ht.hi, rfl, rfl, rfl, rfl, f.out0, f.outLim, f.outEq, by
          rw [hph]
          decide⟩)
      ⟨hph, hok.ht.wf hmh.wf, hmh.codes⟩ ?_ ?_
  · rcases herr.2 with ⟨hb1ok, hokf⟩ | hb1f
    · intro _ tail
      rw [ha.cont hp_ne tail]
      exact evalFromState_of_headerEval_none hok.hp (hsound.2.1 hb1ok hokf (Spec.bitsOf tail))
    · intro hne
      exfalso
      have hlt8 := (hsound.2.2 hb1f).1
      have hbig := rest_length_bits (b := ctx.st.z.bits) (h1024 hne)
      omega
  · have hnil := ha.cont hp_ne []
    simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hnil
    rw [hnil]
    rcases herr.2 with ⟨hb1ok, hokf⟩ | hb1f
    · exact
        evalFromState_of_headerEval_none hok.hp
          (by simpa [Spec.bitsOf] using hsound.2.1 hb1ok hokf [])
    · exact evalFromState_of_headerEval_none hok.hp (hsound.2.2 hb1f).2

/-- Accepted header-byte facts shared by the to-data and stay-in-header branches.
This is proof-only evidence. -/
private structure HeaderStepOkFacts {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx) (p : Phase) :
    Prop where
  /-- measure bound before this iteration -/
  measLe :
    readMemberMeasure ctx.st.phase p (BitBuf.stream (Window.rest ctx.d ctx.c) ctx.st.z.bits) +
        ctx.pref.length ≤
      readMemberMeasure ctx.st0.phase ctx.p0 (unseenBits ctx.src ctx.st0)
  /-- header-phase invariant before the step -/
  mh : MemberHeaderInv ctx.st ctx.win p
  /-- updated header state invariant -/
  vh1 : ValidHeaderState s.hs1 s.hf1 s.hk1
  /-- `headerEval` preserved across the 8-bit read for any extension -/
  evalEq :
    ∀ more,
      headerEval ctx.st.headState.toNat ctx.st.headFlg.toNat ctx.st.headSkip.toNat
          ((BitPos.of ctx.d ctx.c ctx.st.z.bits).stream ++ more) =
        headerEval s.hs1.toNat s.hf1.toNat s.hk1.toNat ((BitPos.of ctx.d s.c1 s.b1).stream ++ more)
  /-- at least 8 bits remained before the read -/
  lenGe8 : 8 ≤ (BitPos.of ctx.d ctx.c ctx.st.z.bits).stream.length
  /-- reading one byte shortened the remaining stream by 8 bits -/
  dropLen :
    (BitBuf.stream (Window.rest ctx.d (ctx.repack s.c1)) s.b1).length + 8 =
      (BitBuf.stream (Window.rest ctx.d ctx.c) ctx.st.z.bits).length

private theorem headerStep_ok_setup {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx) (hok : s.Ok)
    {p : Phase}
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win p)
    (h1 : s.b1.ok = true ∧ s.ok = true) : HeaderStepOkFacts s p := by
  have hm0 := (ha.stop.resolve_left hok.notStopped).2
  have hmh : MemberHeaderInv ctx.st ctx.win p := by
    have hm := ha.minv.2
    simp only [hok.hp, ↓reduceIte] at hm
    exact hm
  have hsound := headerStep_sound ⟨hmh.vh, hmh.hs17, hok.ht, hok.hx⟩ ⟨hok.hbp, hmh.wf, hmh.ok⟩
  obtain ⟨hvh1, hheval⟩ := hsound.1 h1
  have hlen8 := (tookAt_ok_iff_le hok.ht hmh.wf hmh.ok).mp h1.1
  have hdrop :
    (BitBuf.stream (Window.rest ctx.d (ctx.repack s.c1)) s.b1).length + 8 =
      (BitBuf.stream (Window.rest ctx.d ctx.c) ctx.st.z.bits).length := by
    have hstr := hok.ht.takeOk_stream hmh.wf hlen8
    dsimp only [BitPos.stream, BitPos.of] at hstr hlen8 ⊢
    rw [show Window.rest ctx.d (ctx.repack s.c1) = Window.rest ctx.d s.c1 from rfl, hstr,
      List.length_drop]
    omega
  exact ⟨hm0, hmh, hvh1, hheval, hlen8, hdrop⟩

/-- Branch condition for transitioning from header to DEFLATE data (`s.hs1 = 17`).
This is proof-only evidence. -/
private structure HeaderToDataCond {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx) : Prop where
  /-- bit buffer stayed `ok` -/
  b1Ok : s.b1.ok = true
  /-- `headerByte` accepted the byte -/
  ok : s.ok = true
  /-- header parser reached terminal state `17` -/
  hs1Eq : s.hs1 = 17

/-- Header-to-data transition of `readMemberStep_header` when `s.hs1 = 17`. -/
private theorem readMemberStep_header_toData {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx)
    (hok : s.Ok) {p : Phase}
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win p)
    (h1 : HeaderToDataCond s) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff ctx.out
      (ctx.repack s.c1) s.nextSnap ctx.win := by
  have f := hok.inv.frame
  have hs := headerStep_ok_setup s hok ha ⟨h1.b1Ok, h1.ok⟩
  have hmh := hs.mh
  have hp_ne : ctx.st.phase ≠ gPhaseError := by simp [hok.hp, gPhaseHeader, gPhaseError]
  have hph : s.nextSnap.phase = gPhaseData := by
    simp [HeaderLoopStep.nextSnap, HeaderLoopStep.nextPhase, h1.b1Ok, h1.ok, h1.hs1Eq]
  have hs17n : s.hs1.toNat = 17 := by simp [h1.hs1Eq]
  have hne_err : s.nextSnap.phase ≠ gPhaseError := by simp [hph, gPhaseData, gPhaseError]
  have hne_hdr : s.nextSnap.phase ≠ gPhaseHeader := by simp [hph, gPhaseData, gPhaseHeader]
  have hframe :=
    readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) f
      ⟨hok.ht.hi, rfl, rfl, rfl, rfl, f.out0, f.outLim, f.outEq, by simp [hph, gPhaseData]⟩
  have hst'inv : MemberStateInv s.nextSnap ctx.win (.header []) := by
    refine ⟨by simp [hph, gPhaseData], ?_⟩
    simp only [hph, show gPhaseData ≠ gPhaseHeader by decide, ↓reduceIte]
    exact
      ⟨by simp [HeaderLoopStep.nextSnap, hmh.blk, modeHeader, modeEnd], by
        simp [HeaderLoopStep.nextSnap, hmh.blk, modeHeader, modeError], by simp, fun _ => by simp,
        StateInv.header (hok.ht.wf hmh.wf) h1.b1Ok hmh.codes
          (by simp [HeaderLoopStep.nextSnap, hmh.out0]) (by simp [HeaderLoopStep.nextSnap, hmh.blk])
          (by simpa [HeaderLoopStep.nextSnap, hmh.out0] using hmh.wm)⟩
  have hmeas' :
    readMemberMeasure s.nextSnap.phase (.header [])
          (BitBuf.stream (Window.rest ctx.d (ctx.repack s.c1)) s.b1) +
        (ctx.pref ++ [ctx.cur]).length ≤
      readMemberMeasure ctx.st0.phase ctx.p0 (unseenBits ctx.src ctx.st0) := by
    have hdec := measure_header_to_data hs.dropLen
    have hm0 := hs.measLe
    rw [hmh.phase, hok.hp] at hm0
    rw [hph, List.length_append, List.length_singleton]
    omega
  have hsuff_ne : ctx.suff ≠ [] := fun hnil =>
    budget_lt_absurd ⟨f.hbwf0, f.h65, f.hin0⟩ hmeas'
      (by simpa [List.length_append] using hok.hsuff hnil)
  refine
    ⟨hframe, .header [], hst'inv, (fun _ => by simpa [hmh.phase] using ha.step hp_ne),
      (fun h => absurd h.2 hne_err), fun _ tail => ?_, (fun h => absurd h hne_err),
      (fun h => absurd h hne_hdr), fun hzero _ => ?_, Or.inr ⟨hsuff_ne, hmeas'⟩⟩
  · rw [ha.cont hp_ne tail]
    simp only [evalFromState, hph, show gPhaseData ≠ gPhaseHeader by decide, hok.hp, ↓reduceIte,
      Option.bind_eq_bind]
    dsimp only [HeaderLoopStep.nextSnap]
    rw [hs.evalEq (Spec.bitsOf tail), hs17n, headerEval_ge17 (Nat.le_refl 17), Option.bind_some]
    rfl
  · have hlen8 := hs.lenGe8
    simp [BitPos.stream, BitPos.of, (ha.znil hzero hp_ne).2.2] at hlen8

/-- Branch condition for staying in header phase (`s.hs1 ≠ 17`). This is proof-only evidence. -/
private structure HeaderStayCond {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx) : Prop where
  /-- bit buffer stayed `ok` -/
  b1Ok : s.b1.ok = true
  /-- `headerByte` accepted the byte -/
  ok : s.ok = true
  /-- header parser has not finished yet -/
  hs1Ne : s.hs1 ≠ 17

/-- Stay-in-header transition of `readMemberStep_header` when `s.hs1 ≠ 17`. -/
private theorem readMemberStep_header_stay {ctx : ReadMemberCtx} (s : HeaderLoopStep ctx)
    (hok : s.Ok) {p : Phase}
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win p)
    (h1 : HeaderStayCond s) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff ctx.out
      (ctx.repack s.c1) s.nextSnap ctx.win := by
  have f := hok.inv.frame
  have hs := headerStep_ok_setup s hok ha ⟨h1.b1Ok, h1.ok⟩
  have hmh := hs.mh
  have hp_ne : ctx.st.phase ≠ gPhaseError := by
    rw [hok.hp]
    decide
  have hph : s.nextSnap.phase = gPhaseHeader := by
    simp [HeaderLoopStep.nextSnap, HeaderLoopStep.nextPhase, h1.b1Ok, h1.ok, h1.hs1Ne]
  have hne_err : s.nextSnap.phase ≠ gPhaseError := by
    rw [hph]
    decide
  have hframe :=
    readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) f
      ⟨hok.ht.hi, rfl, rfl, rfl, rfl, f.out0, f.outLim, f.outEq, by
        rw [hph]
        decide⟩
  have hs17_lt : s.hs1.toNat < 17 := by
    have := hs.vh1.stateLe
    have hneN : s.hs1.toNat ≠ 17 := fun e => h1.hs1Ne (UInt64.toNat_inj.mp e)
    omega
  have hst'inv : MemberStateInv s.nextSnap ctx.win (.header []) := by
    refine
      ⟨by
        rw [hph]
        decide, ?_⟩
    simp only [hph, ↓reduceIte]
    exact ⟨hs.vh1, hs17_lt, hmh.blk, hmh.codes, hmh.out0, rfl, hmh.wm, hok.ht.wf hmh.wf, h1.b1Ok⟩
  have hmeas' :
    readMemberMeasure s.nextSnap.phase (.header [])
          (BitBuf.stream (Window.rest ctx.d (ctx.repack s.c1)) s.b1) +
        (ctx.pref ++ [ctx.cur]).length ≤
      readMemberMeasure ctx.st0.phase ctx.p0 (unseenBits ctx.src ctx.st0) := by
    have hm0 := hs.measLe
    have hdrop := hs.dropLen
    rw [hmh.phase, hok.hp] at hm0
    simp only [hph, readMemberMeasure, ↓reduceIte, List.length_append, List.length_singleton] at *
    omega
  have hsuff_ne : ctx.suff ≠ [] := fun hnil =>
    budget_lt_absurd ⟨f.hbwf0, f.h65, f.hin0⟩ hmeas'
      (by simpa [List.length_append] using hok.hsuff hnil)
  have hpos1 : s.hs1.toNat ≠ 0 := headerByteSpec_pos hmh.vh hok.hx hok.hbp
  refine
    ⟨hframe, .header [], hst'inv, (fun _ => by simpa [hmh.phase] using ha.step hp_ne),
      (fun h => absurd h.2 hne_err), fun _ tail => ?_, (fun h => absurd h hne_err),
      (fun _ h0 => absurd h0 hpos1), fun hzero _ => ?_, Or.inr ⟨hsuff_ne, hmeas'⟩⟩
  · rw [ha.cont hp_ne tail]
    simp only [evalFromState, hph, hok.hp, ↓reduceIte]
    dsimp only [HeaderLoopStep.nextSnap]
    rw [hs.evalEq (Spec.bitsOf tail)]
    rfl
  · have hnil := (ha.znil hzero hp_ne).2.2
    have hlen8 := hs.lenGe8
    dsimp only [BitPos.stream, BitPos.of] at hlen8
    rw [hnil] at hlen8
    simp at hlen8

theorem readMemberStep_header (ctx : ReadMemberCtx) (s : HeaderLoopStep ctx) (hok : s.Ok) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff ctx.out
      (ctx.repack s.c1) s.nextSnap ctx.win := by
  obtain ⟨p, ha⟩ := hok.inv.atPhase
  by_cases hb1 : s.b1.ok = true
  · by_cases hok1 : s.ok = true
    · by_cases hs17 : s.hs1 = 17
      · exact readMemberStep_header_toData s hok ha ⟨hb1, hok1, hs17⟩
      · exact readMemberStep_header_stay s hok ha ⟨hb1, hok1, hs17⟩
    · have hokf : s.ok = false := Bool.eq_false_iff.mpr hok1
      exact
        readMemberStep_header_err s hok ha
          ⟨by simp [HeaderLoopStep.nextPhase, hb1, hokf], Or.inl ⟨hb1, hokf⟩⟩
  · have hb1f : s.b1.ok = false := Bool.eq_false_iff.mpr hb1
    exact readMemberStep_header_err s hok ha ⟨by simp [HeaderLoopStep.nextPhase, hb1f], Or.inr hb1f⟩

private theorem stateInv_data_block_ne {b blk k win out p} (hs : StateInv b blk k win out p)
    (hpne : p ≠ .error) (hpnd : ∀ h, p ≠ .done h) :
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
  | done _ _ hk _ _ _ => exact absurd rfl (hpnd _)
  | error _ _ hk _ => exact absurd rfl hpne

/-- Data-phase step data for `readMemberStep_data`. This is data. -/
structure DataLoopStep (ctx : ReadMemberCtx) where
  /-- new output position -/
  out1 : Nat
  /-- new cursor window -/
  c1 : Window ctx.c.lo ctx.c.hi
  /-- new output window -/
  win1 : Arr UInt8 98304
  /-- new bit buffer -/
  b1 : BitBuf
  /-- new block state -/
  blk1 : Block
  /-- new Huffman codes -/
  k1 : Codes

/-- Next phase computed by `readMember` after one `inflate` step. -/
def DataLoopStep.nextPhase {ctx : ReadMemberCtx} (s : DataLoopStep ctx) : UInt64 :=
  if !s.b1.ok then gPhaseError
  else
    if s.blk1.mode == modeEnd then gPhaseTrailer
    else if s.blk1.mode == modeError then gPhaseError else gPhaseData

/-- Next snapshot computed by `readMember` after one `inflate` step. -/
def DataLoopStep.nextSnap {ctx : ReadMemberCtx} (s : DataLoopStep ctx) : GzSnap :=
  ⟨s.nextPhase, ctx.st.headState, ctx.st.headFlg, ctx.st.headSkip,
    { block := s.blk1, bits := s.b1, codes := s.k1 }, ctx.st.inPos, ctx.st.inLen, ctx.st.eof,
    UInt64.ofNat s.out1, ctx.st.limit, ctx.st.wantCrc, ctx.st.wantSize⟩

/-- Hypotheses for `readMemberStep_data`. This is proof-only evidence. -/
structure DataLoopStep.Ok {ctx : ReadMemberCtx} (s : DataLoopStep ctx) : Prop where
  /-- loop invariant holds before the step -/
  inv :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
      ctx.st ctx.win
  /-- loop has not stopped -/
  notStopped :
    ¬ReadMemberStopped ctx.st0.eof (Window.rest ctx.d ctx.c).length ctx.st.phase ctx.out
        ctx.st0.limit.toNat
  /-- currently in data phase -/
  hp : ctx.st.phase = gPhaseData
  /-- `out1 ≤ 98304` -/
  hout1 : s.out1 ≤ 98304
  /-- `out1 ≤ limit` -/
  hle1 : s.out1 ≤ ctx.st0.limit.toNat
  /-- `inflate` postcondition -/
  histep :
    InflateStepPost ctx.d ctx.c ctx.st.z.bits ctx.st.z.block ctx.st.z.codes ctx.win ctx.out s.out1
      s.c1 s.b1 s.blk1 s.k1 s.win1
  /-- suffix empty implies full budget used -/
  hsuff :
    ctx.suff = [] → ctx.pref.length + 1 = (ctx.st0.inLen.toNat - ctx.st0.inPos.toNat) * 16 + 256

/-- Outcome of unpacking `InflateStepPost` in `readMemberStep_data`.
This is proof-only evidence. -/
private structure DataStepHit {ctx : ReadMemberCtx} (s : DataLoopStep ctx) (p p1 : Phase) :
    Prop where
  /-- new `StateInv` -/
  state : StateInv s.b1 s.blk1 s.k1 s.win1 s.out1 p1
  /-- window upper bound unchanged -/
  hi : s.c1.hi = ctx.c.hi
  /-- output step matches `p → p1` -/
  stepOut : Phase.StepOut p p1 ctx.out s.out1
  /-- plain-stream evaluation matches -/
  evalEq :
    Phase.eval p (BitBuf.stream (Window.rest ctx.d ctx.c) ctx.st.z.bits) =
      Phase.eval p1 (BitBuf.stream (Window.rest ctx.d s.c1) s.b1)
  /-- non-error step strictly decreases measure -/
  meas :
    (∀ h, p ≠ .done h) →
      p1 ≠ .error →
      Phase.measure p1 (BitBuf.stream (Window.rest ctx.d s.c1) s.b1) <
        Phase.measure p (BitBuf.stream (Window.rest ctx.d ctx.c) ctx.st.z.bits)
  /-- extension evaluation matches -/
  evalMore :
    (p1 ≠ .error ∨ 8192 ≤ (BitBuf.stream (Window.rest ctx.d ctx.c) ctx.st.z.bits).length) →
      ∀ more : List Bool,
        more.length % 8 = 0 →
          Phase.eval p (BitBuf.stream (Window.rest ctx.d ctx.c) ctx.st.z.bits ++ more) =
            Phase.eval p1 (BitBuf.stream (Window.rest ctx.d s.c1) s.b1 ++ more)

/-- Error branch (`p1 = .error`) of `readMemberStep_data`. -/
private theorem readMemberStep_data_err {ctx : ReadMemberCtx} (s : DataLoopStep ctx) (hok : s.Ok)
    {p : Phase}
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win p)
    (hit : DataStepHit s p .error) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff s.out1
      (ctx.repack s.c1) s.nextSnap s.win1 := by
  have f := hok.inv.frame
  have hp_ne : ctx.st.phase ≠ gPhaseError := by
    rw [hok.hp]
    decide
  have h1024 : !ctx.st0.eof = true → 1024 ≤ (Window.rest ctx.d ctx.c).length := fun hne =>
    Classical.byCases (fun hge : 1024 ≤ (Window.rest ctx.d ctx.c).length => hge)
      (fun hlt => absurd (Or.inr (Or.inl ⟨hne, Nat.lt_of_not_ge hlt⟩)) hok.notStopped)
  cases hit.state with
  | error hbwf1 hzk1 _
    herrCond =>
    have hph : s.nextSnap.phase = gPhaseError := by
      rcases herrCond with hbf | hme
      · simp [DataLoopStep.nextSnap, DataLoopStep.nextPhase, hbf]
      · have hneEnd : s.blk1.mode ≠ modeEnd := by
          rw [hme, modeError, modeEnd]
          decide
        cases hb1 : s.b1.ok
        · simp [DataLoopStep.nextSnap, DataLoopStep.nextPhase, hb1]
        · simp [DataLoopStep.nextSnap, DataLoopStep.nextPhase, hb1, beq_false_of_ne hneEnd,
            beq_iff_eq.mpr hme]
    have hout_eq1 : s.out1 = ctx.out := hit.stepOut
    have hout1_toNat : (UInt64.ofNat s.out1).toNat = s.out1 :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hok.hout1 (by decide))
    refine
      readMemberLoop_step_error
        (readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) (out1 := s.out1) f
          ⟨hit.hi, rfl, rfl, rfl, rfl, by
            have := f.out0
            omega, hok.hle1, hout1_toNat, by
            rw [hph]
            decide⟩)
        ⟨hph, hbwf1, hzk1⟩ ?_ ?_
    · intro hne tail
      have hbig := rest_length_bits (b := ctx.st.z.bits) (h1024 hne)
      have hev1 := hit.evalMore (Or.inr hbig) (Spec.bitsOf tail) (by simp)
      rw [ha.cont hp_ne tail]
      exact evalFromState_of_phase_none hok.hp (by simpa [Phase.eval] using hev1)
    · have hnil := ha.cont hp_ne []
      simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hnil
      rw [hnil]
      exact evalFromState_of_phase_none hok.hp (by simpa [Phase.eval] using hit.evalEq)

private theorem dataStep_out_bounds {ctx : ReadMemberCtx} {s : DataLoopStep ctx} {p p1 : Phase}
    (hok : s.Ok) (hit : DataStepHit s p p1) (hp1_err : p1 ≠ .error) :
    ctx.out ≤ s.out1 ∧ (UInt64.ofNat s.out1).toNat = s.out1 := by
  have hout_step : ctx.out ≤ s.out1 := by
    cases p1 with
    | error => exact absurd rfl hp1_err
    | header _
    | stored _ _ _
    | codes a b c d
    | done _ =>
      rcases hit.stepOut with ⟨_, _, ho⟩
      omega
  exact ⟨hout_step, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hok.hout1 (by decide))⟩

/-- End-of-DEFLATE-stream branch (`p1 = .done hist`) of `readMemberStep_data`. -/
private theorem readMemberStep_data_done {ctx p hist} (s : DataLoopStep ctx) (hok : s.Ok)
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win p)
    (h1 : MemberDataInv ctx.st ctx.win p ∧ DataStepHit s p (.done hist)) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff s.out1
      (ctx.repack s.c1) s.nextSnap s.win1 := by
  have f := hok.inv.frame
  have hm0 := (ha.stop.resolve_left hok.notStopped).2
  have hne_hd : gPhaseData ≠ gPhaseHeader := by decide
  have hp_ne : ctx.st.phase ≠ gPhaseError := by simp [hok.hp, gPhaseData, gPhaseError]
  have hp_nhdr : ctx.st.phase ≠ gPhaseHeader := by simp [hok.hp, gPhaseData, gPhaseHeader]
  obtain ⟨hout_step, hout1_toNat⟩ := dataStep_out_bounds hok h1.2 (by simp)
  have hstep' := phase_stepOut_trans (ha.step hp_ne) h1.2.stepOut h1.1.pNeErr (by simp)
  have hdec := h1.2.meas h1.1.pNeDone (by simp)
  cases h1.2.state with
  | done hbwf1 hbok1 hzk1 ho91 hbmd1
    hwm1 =>
    have hph : s.nextSnap.phase = gPhaseTrailer := by
      simp [DataLoopStep.nextSnap, DataLoopStep.nextPhase, hbok1, hbmd1]
    have hne_err : s.nextSnap.phase ≠ gPhaseError := by simp [hph, gPhaseTrailer, gPhaseError]
    have hne_hdr : s.nextSnap.phase ≠ gPhaseHeader := by simp [hph, gPhaseTrailer, gPhaseHeader]
    have hframe :=
      readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) (out1 := s.out1) f
        ⟨h1.2.hi, rfl, rfl, rfl, rfl, Nat.le_trans f.out0 hout_step, hok.hle1, hout1_toNat, by
          simp [hph, gPhaseTrailer]⟩
    have hst'inv : MemberStateInv s.nextSnap s.win1 (.done hist) := by
      refine ⟨by simp [hph, gPhaseTrailer], ?_⟩
      simp only [hph, show gPhaseTrailer ≠ gPhaseHeader by decide,
        show gPhaseTrailer ≠ gPhaseData by decide, ↓reduceIte]
      dsimp only [DataLoopStep.nextSnap]
      rw [hout1_toNat]
      exact ⟨hist, rfl, .done hbwf1 hbok1 hzk1 ho91 hbmd1 hwm1⟩
    have hmeas' :
      readMemberMeasure s.nextSnap.phase (.done hist)
            (BitBuf.stream (Window.rest ctx.d (ctx.repack s.c1)) s.b1) +
          (ctx.pref ++ [ctx.cur]).length ≤
        readMemberMeasure ctx.st0.phase ctx.p0 (unseenBits ctx.src ctx.st0) := by
      simp only [readMemberMeasure, hph, show gPhaseTrailer ≠ gPhaseHeader by decide,
        show gPhaseTrailer ≠ gPhaseData by decide, ↓reduceIte, Phase.measure, hok.hp, hne_hd,
        List.length_append, List.length_singleton,
        show Window.rest ctx.d (ctx.repack s.c1) = Window.rest ctx.d s.c1 from rfl] at *
      exact Nat.le_trans (by omega) hm0
    have hsuff_ne : ctx.suff ≠ [] := fun hnil =>
      budget_lt_absurd ⟨f.hbwf0, f.h65, f.hin0⟩ hmeas'
        (by simpa [List.length_append] using hok.hsuff hnil)
    refine
      ⟨hframe, .done hist, hst'inv, (fun _ => hstep'), (fun h => absurd h.2 hne_err), fun _ tail =>
        ?_, (fun h => absurd h hne_err), (fun h => absurd h hne_hdr),
        (fun hzero _ => absurd (ha.znil hzero hp_ne).1 hp_nhdr), Or.inr ⟨hsuff_ne, hmeas'⟩⟩
    rw [ha.cont hp_ne tail]
    have hev1 := h1.2.evalMore (Or.inl (by simp)) (Spec.bitsOf tail) (by simp)
    simp only [evalFromState, hok.hp, hne_hd, ↓reduceIte, hph,
      show gPhaseTrailer ≠ gPhaseHeader by decide, show gPhaseTrailer ≠ gPhaseData by decide]
    dsimp only [DataLoopStep.nextSnap]
    rw [hev1]
    simp only [show Window.rest ctx.d (ctx.repack s.c1) = Window.rest ctx.d s.c1 from rfl,
      Phase.eval, Phase.hist, Option.bind_eq_bind, Option.bind_some]
    rfl

/-- Continuing-data branch preconditions for `readMemberStep_data_cont`.
This is proof-only evidence. -/
private structure DataContHit {ctx : ReadMemberCtx} (s : DataLoopStep ctx) (p p1 : Phase) :
    Prop where
  /-- data-phase invariant before the step -/
  md : MemberDataInv ctx.st ctx.win p
  /-- resulting phase is not `.error` -/
  neErr : p1 ≠ .error
  /-- resulting phase is not `.done` -/
  neDone : ∀ h, p1 ≠ .done h
  /-- inflate step transition witness -/
  hit : DataStepHit s p p1

/-- Continuing-data branch of `readMemberStep_data` when `p1` stays active. -/
private theorem readMemberStep_data_cont {ctx : ReadMemberCtx} {p p1 : Phase} (s : DataLoopStep ctx)
    (hok : s.Ok)
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win p)
    (h1 : DataContHit s p p1) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff s.out1
      (ctx.repack s.c1) s.nextSnap s.win1 := by
  have f := hok.inv.frame
  have hm0 := (ha.stop.resolve_left hok.notStopped).2
  have hne_hd : gPhaseData ≠ gPhaseHeader := by decide
  have hp_ne : ctx.st.phase ≠ gPhaseError := by
    rw [hok.hp]
    decide
  have hp_nhdr : ctx.st.phase ≠ gPhaseHeader := by
    rw [hok.hp]
    decide
  obtain ⟨hbne1, hbne2, hbok1⟩ := stateInv_data_block_ne h1.hit.state h1.neErr h1.neDone
  have hph : s.nextSnap.phase = gPhaseData := by
    simp [DataLoopStep.nextSnap, DataLoopStep.nextPhase, hbok1, hbne1, hbne2]
  obtain ⟨hout_step, hout1_toNat⟩ := dataStep_out_bounds hok h1.hit h1.neErr
  have hne_err : s.nextSnap.phase ≠ gPhaseError := by
    rw [hph]
    decide
  have hne_hdr : s.nextSnap.phase ≠ gPhaseHeader := by
    rw [hph]
    decide
  have hframe :=
    readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) (out1 := s.out1) f
      ⟨h1.hit.hi, rfl, rfl, rfl, rfl, by
        have := f.out0
        omega, hok.hle1, hout1_toNat, by
        rw [hph]
        decide⟩
  have hst'inv : MemberStateInv s.nextSnap s.win1 p1 := by
    refine
      ⟨by
        rw [hph]
        decide, ?_⟩
    simp only [hph, hne_hd, ↓reduceIte]
    exact
      ⟨hbne1, hbne2, h1.neErr, h1.neDone, by
        simpa [DataLoopStep.nextSnap, hout1_toNat] using h1.hit.state⟩
  have hstep' := phase_stepOut_trans (ha.step hp_ne) h1.hit.stepOut h1.md.pNeErr h1.neErr
  have hdec := h1.hit.meas h1.md.pNeDone h1.neErr
  have hmeas' :
    readMemberMeasure s.nextSnap.phase p1
          (BitBuf.stream (Window.rest ctx.d (ctx.repack s.c1)) s.b1) +
        (ctx.pref ++ [ctx.cur]).length ≤
      readMemberMeasure ctx.st0.phase ctx.p0 (unseenBits ctx.src ctx.st0) := by
    simp only [readMemberMeasure, hph, hne_hd, ↓reduceIte, hok.hp, List.length_append,
      List.length_singleton] at *
    have hrest_eq : Window.rest ctx.d (ctx.repack s.c1) = Window.rest ctx.d s.c1 := rfl
    rw [hrest_eq]
    exact Nat.le_trans (by omega) hm0
  have hsuff_ne : ctx.suff ≠ [] := fun hnil =>
    budget_lt_absurd ⟨f.hbwf0, f.h65, f.hin0⟩ hmeas'
      (by simpa [List.length_append] using hok.hsuff hnil)
  refine
    ⟨hframe, p1, hst'inv, (fun _ => hstep'), (fun h => absurd h.2 hne_err), fun _ tail => ?_,
      (fun h => absurd h hne_err), (fun h => absurd h hne_hdr),
      (fun hzero _ => absurd (ha.znil hzero hp_ne).1 hp_nhdr), Or.inr ⟨hsuff_ne, hmeas'⟩⟩
  rw [ha.cont hp_ne tail]
  have hev1 := h1.hit.evalMore (Or.inl h1.neErr) (Spec.bitsOf tail) (by simp)
  simp only [evalFromState, hok.hp, hne_hd, ↓reduceIte, hph]
  dsimp only [DataLoopStep.nextSnap]
  rw [show Window.rest ctx.d (ctx.repack s.c1) = Window.rest ctx.d s.c1 from rfl, hev1]

theorem readMemberStep_data (ctx : ReadMemberCtx) (s : DataLoopStep ctx) (hok : s.Ok) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff s.out1
      (ctx.repack s.c1) s.nextSnap s.win1 := by
  obtain ⟨p, ha⟩ := hok.inv.atPhase
  have hmd : MemberDataInv ctx.st ctx.win p := by
    have hm := ha.minv.2
    simp only [hok.hp, show gPhaseData ≠ gPhaseHeader by decide, ↓reduceIte] at hm
    exact hm
  have histep := hok.histep
  rw [InflateStepPost] at histep
  have hst0 : StateInv ctx.st.z.bits ctx.st.z.block ctx.st.z.codes ctx.win ctx.out p := by
    rw [← hok.inv.frame.outEq]
    exact hmd.state
  obtain ⟨p1, hs1, htail1⟩ := histep p hmd.pNeErr hst0
  obtain ⟨hhi1, hso1, hrest1⟩ := htail1
  obtain ⟨hev1, hm1, hmore1⟩ := hrest1
  have hit : DataStepHit s p p1 := ⟨hs1, hhi1, hso1, hev1, hm1, hmore1⟩
  by_cases hp1_err : p1 = .error
  · subst hp1_err
    exact readMemberStep_data_err s hok ha hit
  · by_cases hp1_done : ∃ hist, p1 = .done hist
    · obtain ⟨hist, rfl⟩ := hp1_done
      exact readMemberStep_data_done s hok ha ⟨hmd, hit⟩
    · exact readMemberStep_data_cont s hok ha ⟨hmd, hp1_err, fun h e => hp1_done ⟨h, e⟩, hit⟩

/-- Trailer-phase step data for `readMemberStep_trailer`. This is data. -/
structure TrailerLoopStep (ctx : ReadMemberCtx) where
  /-- cursor window after reading trailer -/
  c1 : Window ctx.c.lo ctx.c.hi
  /-- bit buffer after reading trailer -/
  b1 : BitBuf
  /-- trailer CRC-32 -/
  vc : UInt64
  /-- trailer ISIZE -/
  vs : UInt64

/-- Next phase computed by `readMember` after reading a trailer. -/
def TrailerLoopStep.nextPhase {ctx : ReadMemberCtx} (s : TrailerLoopStep ctx) : UInt64 :=
  if !s.b1.ok then gPhaseError else gPhaseCheck

/-- Next snapshot computed by `readMember` after reading a trailer. -/
def TrailerLoopStep.nextSnap {ctx : ReadMemberCtx} (s : TrailerLoopStep ctx) : GzSnap :=
  ⟨s.nextPhase, ctx.st.headState, ctx.st.headFlg, ctx.st.headSkip,
    { block := ctx.st.z.block, bits := s.b1, codes := ctx.st.z.codes }, ctx.st.inPos, ctx.st.inLen,
    ctx.st.eof, ctx.st.outPos, ctx.st.limit, s.vc, s.vs⟩

/-- Hypotheses for `readMemberStep_trailer`. This is proof-only evidence. -/
structure TrailerLoopStep.Ok {ctx : ReadMemberCtx} (s : TrailerLoopStep ctx) : Prop where
  /-- loop invariant holds before the step -/
  inv :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
      ctx.st ctx.win
  /-- loop has not stopped -/
  notStopped :
    ¬ReadMemberStopped ctx.st0.eof (Window.rest ctx.d ctx.c).length ctx.st.phase ctx.out
        ctx.st0.limit.toNat
  /-- currently in trailer phase -/
  hp : ctx.st.phase = gPhaseTrailer
  /-- `readTrailer` postcondition -/
  htp : TrailerPost ctx.d ctx.c ctx.st.z.bits s.vc.toNat s.vs.toNat s.c1 s.b1

/-- Success branch (`b1.ok = true`) of `readMemberStep_trailer`. -/
private theorem readMemberStep_trailer_ok {ctx : ReadMemberCtx} (s : TrailerLoopStep ctx)
    (hok : s.Ok) {hist : List UInt8}
    (ha :
      ReadMemberLoopAt ctx.d ctx.src ctx.st0 ctx.p0 ctx.pref (ctx.cur :: ctx.suff) ctx.out ctx.c
        ctx.st ctx.win (.done hist))
    (h1 :
      StateInv ctx.st.z.bits ctx.st.z.block ctx.st.z.codes ctx.win ctx.st.outPos.toNat
          (.done hist) ∧
        s.b1.ok = true) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff ctx.out
      (ctx.repack s.c1) s.nextSnap ctx.win := by
  have f := hok.inv.frame
  have h0 : gPhaseTrailer ≠ gPhaseHeader := by decide
  have h1' : gPhaseTrailer ≠ gPhaseData := by decide
  have hp_ne : ctx.st.phase ≠ gPhaseError := by
    rw [hok.hp]
    decide
  have hp_nhdr : ctx.st.phase ≠ gPhaseHeader := by
    rw [hok.hp]
    decide
  cases h1.1 with
  | done hbwf hbok hzk ho9 hbmd
    hwm =>
    have htr := hok.htp.onOk hbwf hbok h1.2
    have hph : s.nextSnap.phase = gPhaseCheck := by
      simp [TrailerLoopStep.nextSnap, TrailerLoopStep.nextPhase, h1.2]
    have hne_err : s.nextSnap.phase ≠ gPhaseError := by
      rw [hph]
      decide
    have hne_hdr : s.nextSnap.phase ≠ gPhaseHeader := by
      rw [hph]
      decide
    have hframe :=
      readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) f
        ⟨hok.htp.hi, rfl, rfl, rfl, rfl, f.out0, f.outLim, f.outEq, by
          rw [hph]
          decide⟩
    have hst'inv : MemberStateInv s.nextSnap ctx.win (.done hist) := by
      refine
        ⟨by
          rw [hph]
          decide, ?_⟩
      simp only [hph, show gPhaseCheck ≠ gPhaseHeader by decide,
        show gPhaseCheck ≠ gPhaseData by decide, show gPhaseCheck ≠ gPhaseTrailer by decide,
        ↓reduceIte]
      exact
        ⟨⟨hist, rfl, .done (hok.htp.wf hbwf) h1.2 hzk ho9 hbmd hwm⟩, htr.mod8, htr.crcLt,
          htr.sizeLt⟩
    refine
      ⟨hframe, .done hist, hst'inv, (fun _ => ha.step hp_ne), (fun h => absurd h.2 hne_err),
        fun _ tail => ?_, (fun h => absurd h hne_err), (fun h => absurd h hne_hdr),
        (fun hzero _ => absurd (ha.znil hzero hp_ne).1 hp_nhdr),
        Or.inl
          (Or.inl
            (by
              rw [hph]
              decide))⟩
    rw [ha.cont hp_ne tail]
    obtain ⟨bs, hbs, hle⟩ := (htr.bytes (Spec.bitsOf tail) (by simp)).exists_bytes
    obtain ⟨hle0, hle4⟩ := hle
    simp only [evalFromState, hok.hp, h0, h1', ↓reduceIte, hph,
      show gPhaseCheck ≠ gPhaseHeader by decide, show gPhaseCheck ≠ gPhaseData by decide,
      show gPhaseCheck ≠ gPhaseTrailer by decide, Option.bind_eq_bind, hbs, Option.bind_some, hle0,
      hle4, Phase.hist]
    rfl

theorem readMemberStep_trailer (ctx : ReadMemberCtx) (s : TrailerLoopStep ctx) (hok : s.Ok) :
    ReadMemberLoopInv ctx.d ctx.src ctx.st0 ctx.p0 (ctx.pref ++ [ctx.cur]) ctx.suff ctx.out
      (ctx.repack s.c1) s.nextSnap ctx.win := by
  have f := hok.inv.frame
  obtain ⟨p, ha⟩ := hok.inv.atPhase
  have h1024 : !ctx.st0.eof = true → 1024 ≤ (Window.rest ctx.d ctx.c).length := fun hne =>
    Classical.byCases (fun hge : 1024 ≤ (Window.rest ctx.d ctx.c).length => hge)
      (fun hlt => absurd (Or.inr (Or.inl ⟨hne, Nat.lt_of_not_ge hlt⟩)) hok.notStopped)
  have h0 : gPhaseTrailer ≠ gPhaseHeader := by decide
  have h1 : gPhaseTrailer ≠ gPhaseData := by decide
  have hmt :
    ∃ hist,
      p = .done hist ∧
        StateInv ctx.st.z.bits ctx.st.z.block ctx.st.z.codes ctx.win ctx.st.outPos.toNat
          (.done hist) := by
    have hm := ha.minv.2
    simp only [hok.hp, h0, h1, ↓reduceIte] at hm
    exact hm
  obtain ⟨hist, rfl, hstinv⟩ := hmt
  by_cases hb1ok : s.b1.ok = true
  · exact readMemberStep_trailer_ok s hok ha ⟨hstinv, hb1ok⟩
  · have hb1f : s.b1.ok = false := Bool.eq_false_iff.mpr hb1ok
    have hp_ne : ctx.st.phase ≠ gPhaseError := by
      rw [hok.hp]
      decide
    cases hstinv with
    | done hbwf hbok hzk _ _ _ =>
      have hbad := hok.htp.onBad hbwf hbok hb1f
      have hraw72 := hbad.rawLt
      have hph : s.nextSnap.phase = gPhaseError := by
        simp [TrailerLoopStep.nextSnap, TrailerLoopStep.nextPhase, hb1f]
      refine
        readMemberLoop_step_error
          (readMemberFrame_step (c1 := s.c1) (st' := s.nextSnap) f
            ⟨hok.htp.hi, rfl, rfl, rfl, rfl, f.out0, f.outLim, f.outEq, by
              rw [hph]
              decide⟩)
          ⟨hph, hok.htp.wf hbwf, hzk⟩ ?_ ?_
      · intro hne
        exfalso
        have hbig := rest_length_bits (b := ctx.st.z.bits) (h1024 hne)
        omega
      · have hnil := ha.cont hp_ne []
        simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hnil
        rw [hnil]
        exact evalFromState_of_trailer_none hok.hp hbad.readNone

theorem readMemberLoop_break {d src st0 p0 pref suff pref' out c st win}
    (hinv : ReadMemberLoopInv d src st0 p0 pref suff out c st win)
    (hstop : ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat) :
    ReadMemberLoopInv d src st0 p0 pref' [] out c st win := by
  obtain ⟨p, ha⟩ := hinv.atPhase
  exact ⟨hinv.frame, p, { ha with stop := Or.inl hstop }⟩

/-- Updating only `inPos` preserves `MemberStateInv`. -/
private theorem memberStateInv_with_inPos {st win p inPos1} (h : MemberStateInv st win p) :
    MemberStateInv { st with inPos := inPos1 } win p := by
  refine ⟨h.1, ?_⟩
  have hb := h.2
  dsimp only at hb ⊢
  split at hb <;> rename_i h0
  · simp only [h0, ↓reduceIte]
    exact ⟨hb.vh, hb.hs17, hb.blk, hb.codes, hb.out0, hb.phase, hb.wm, hb.wf, hb.ok⟩
  · simp only [h0, ↓reduceIte]
    split at hb <;> rename_i h1
    · simp only [h1, ↓reduceIte]
      exact ⟨hb.neEnd, hb.neErr, hb.pNeErr, hb.pNeDone, hb.state⟩
    · simp only [h1, ↓reduceIte]
      split at hb <;> rename_i h2
      · simp only [h2, ↓reduceIte]
        exact hb
      · simp only [h2, ↓reduceIte]
        split at hb <;> rename_i h3
        · simp only [h3, ↓reduceIte]
          exact ⟨hb.doneState, hb.mod8, hb.crcLt, hb.sizeLt⟩
        · simp only [h3, ↓reduceIte]
          exact hb

/-- Exit equalities for `readMember_post_of`. This is proof-only evidence. -/
structure ReadMemberExitArgs {d : Slice UInt8} (st0 st1 : GzSnap) (out : Nat) (c : Window 0 d.len)
    (inPos1 : UInt64) : Prop where
  /-- final `inPos` matches `c.lo` -/
  inPosEq : inPos1.toNat = c.lo
  /-- snapshot `outPos` matches `out` -/
  outEq : st1.outPos.toNat = out
  /-- `inLen` preserved -/
  inLenEq : st1.inLen = st0.inLen
  /-- `eof` flag preserved -/
  eofEq : st1.eof = st0.eof
  /-- `limit` preserved -/
  limitEq : st1.limit = st0.limit

theorem readMember_post_of {d src st0 st1 win1 p0 pref out c inPos1}
    (hinv : ReadMemberLoopInv d src st0 p0 pref [] out c st1 win1)
    (h1 : ReadMemberExitArgs st0 st1 out c inPos1) :
    ∃ p1 : Phase, ReadMemberPostOf st0 { st1 with inPos := inPos1 } src win1 p0 p1 := by
  have f := hinv.frame
  obtain ⟨p1, ha⟩ := hinv.atPhase
  have hstop' :
    ReadMemberStopped st0.eof (Window.rest d c).length st1.phase out st0.limit.toNat := by
    rcases ha.stop with hs | ⟨hne, _⟩
    · exact hs
    · exact absurd rfl hne
  have hrest : Window.rest d c = inBufSlice src inPos1.toNat st1.inLen.toNat := by
    simp only [Window.rest, f.hd, f.hchi, h1.inPosEq, h1.inLenEq, inBufSlice]
  refine
    ⟨p1, h1.eofEq, h1.inLenEq, h1.limitEq,
      (by
        dsimp only
        rw [h1.inPosEq, h1.inLenEq, ← f.hchi]
        exact f.hlohi),
      (by
        dsimp only
        rw [h1.inPosEq]
        exact f.hclo),
      (by
        dsimp only
        rw [h1.outEq]
        exact f.out0),
      (by
        dsimp only
        rw [h1.outEq, congrArg UInt64.toNat h1.limitEq]
        exact f.outLim),
      memberStateInv_with_inPos ha.minv,
      (fun hne => by
        dsimp only
        rw [h1.outEq]
        exact ha.step hne),
      (by simpa [hrest, h1.outEq, h1.limitEq] using hstop'), ha.errN,
      (fun hne tail => by simpa [unseenBits, hrest, evalFromState] using ha.cont hne tail), ha.errE,
      fun hp hh => ?_, fun hz hne => ?_⟩
  · rcases ha.stay0 hp hh with ⟨hc, hz, hp0, hh0⟩
    exact
      ⟨UInt64.toNat_inj.mp
          (by
            dsimp only
            rw [h1.inPosEq, hc]),
        hz, hp0, hh0⟩
  · rcases ha.znil hz hne with ⟨hp, hs, hnil⟩
    exact ⟨hp, hs, by simpa [unseenBits, hrest] using hnil⟩

/-! ## `GunzipTraceOk`, `GunzipRunning`, and step/exit theorems -/

/-- Whether a `syscall 60` exit event has status zero. -/
def exitZero (e : Event) : Prop :=
  Io.StdioEvent.ofEvent e = some (.exit 0)

private theorem exitZero_iff_of_exitEventsStatus {status events w r e}
    (h : ExitEventsStatus status events w r) (he : e ∈ events) (hcall : e.call.name = .syscall 60) :
    exitZero e ↔ status = 0 := by
  obtain ⟨e0, he0_mem, he0_rest⟩ := h.2.1
  obtain ⟨he0_name, he0_of⟩ := he0_rest
  obtain ⟨b0, a0, rfl⟩ := List.mem_iff_append.mp he0_mem
  obtain ⟨b, a, he_eq⟩ := List.mem_iff_append.mp he
  have ha0 : a0 = [] := h.1 b0 e0 a0 rfl he0_name
  have ha : a = [] := h.1 b e a he_eq hcall
  subst ha0 ha
  have heq : e = e0 := by simpa using congrArg List.getLast? he_eq.symm
  subst heq
  simp [exitZero, he0_of]

/-- The prefix-closed trace property of `gunzip` under RFC 1952. No event occurs after
`exit`, `exit` with status `0` guarantees non-empty input decoding via `Spec.gunzip` to `writes`,
and any non-zero `exit` guarantees either empty input or `Spec.gunzip` returning `none`. -/
def GunzipTraceOk (trace : List Event) : Prop :=
  (∀ before e after, trace = before ++ e :: after → e.call.name = .syscall 60 → after = []) ∧
    (∀ e ∈ trace,
      e.call.name = .syscall 60 →
        (exitZero e → reads trace ≠ [] ∧ Spec.gunzip (reads trace) = some (writes trace)) ∧
          (¬exitZero e → reads trace = [] ∨ Spec.gunzip (reads trace) = none))

/-- The empty trace satisfies `GunzipTraceOk`. -/
theorem gunzipTraceOk_nil : GunzipTraceOk [] := by
  constructor
  · intro before e after heq _
    cases before <;> cases heq
  · intro _ he
    cases he

/-- `GunzipTraceOk` is closed under taking prefixes. -/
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

/-- Witness payload of `GunzipRunning` at fixed `(pastMember, prefixOut, curOut, p)`.
This is proof-only evidence. -/
structure GunzipRunningAt (st : GzSnap) (inbuf : Arr UInt8 65536) (win : Arr UInt8 98304)
    (crc size : UInt64) (trace : List Event) (pastMember : Bool) (prefixOut curOut : List UInt8)
    (p : Phase) : Prop where
  /-- written bytes equal `prefixOut ++ curOut` -/
  writes : writes trace = prefixOut ++ curOut
  /-- active phase history equals `curOut` -/
  hist : p.hist = curOut
  /-- running CRC register equals `crcFold 0xFFFFFFFF curOut` -/
  crc : crc = crcFold 0xFFFFFFFF curOut
  /-- running size register equals `curOut.length % 2 ^ 64` -/
  size : size.toNat = curOut.length % 2 ^ 64
  /-- member state matches the active phase -/
  minv : MemberStateInv st win p
  /-- non-empty input iff decoding moved past the initial empty state -/
  readsNe :
    reads trace ≠ [] ↔
      pastMember = true ∨
        st.phase ≠ gPhaseHeader ∨ st.headState.toNat ≠ 0 ∨ unseenBits inbuf st ≠ []
  /-- after a completed member at a fresh header, some unseen bit remains -/
  pastNe :
    pastMember = true → st.phase = gPhaseHeader → st.headState.toNat = 0 → unseenBits inbuf st ≠ []
  /-- extending `reads trace` with any `tail` agrees with `tailGunzip` -/
  spec :
    ∀ tail : List UInt8,
      Spec.gunzip (reads trace ++ tail) =
        tailGunzip prefixOut st p (unseenBits inbuf st ++ Spec.bitsOf tail)

/-- The decompressor's running invariant between steps. This is proof-only evidence. -/
structure GunzipRunning (st : GzSnap) (inbuf : Arr UInt8 65536) (win : Arr UInt8 98304)
    (crc size : UInt64) (trace : List Event) : Prop where
  /-- no `exit` event has occurred in `trace` -/
  noExit : NoExit trace
  /-- buffered input length fits in `inbuf` -/
  inLen : st.inLen.toNat ≤ 65536
  /-- input cursor does not exceed `inLen` -/
  inPos : st.inPos.toNat ≤ st.inLen.toNat
  /-- output cursor fits in the 32 KiB sliding history -/
  outPos : st.outPos.toNat ≤ 32768
  /-- step output limit leaves 64 KiB of headroom -/
  limit : st.limit.toNat = st.outPos.toNat + 65536
  /-- active phase is header, data, or trailer -/
  phaseLe : st.phase.toNat ≤ 2
  /-- witness payload for the current member and history -/
  atState :
    ∃ (pastMember : Bool) (prefixOut curOut : List UInt8) (p : Phase),
      GunzipRunningAt st inbuf win crc size trace pastMember prefixOut curOut p

/-- Any trace satisfying `GunzipRunning` satisfies `GunzipTraceOk`. -/
theorem gunzipTraceOk_of_running {st inbuf win crc size trace}
    (hr : GunzipRunning st inbuf win crc size trace) : GunzipTraceOk trace := by
  have hno := hr.noExit
  refine ⟨fun before e after heq hex => ?_, fun e he hex => ?_⟩
  · have hmem : e ∈ trace := by
      rw [heq]
      simp
    exact absurd hex (hno e hmem)
  · exact absurd hex (hno e he)

/-- Initial state assumptions establishing `GunzipRunning`. This is proof-only evidence. -/
structure GunzipInitOk (st : GzSnap) (crc size : UInt64) (events : List Event) : Prop where
  /-- initial phase is `gPhaseHeader` -/
  phase : st.phase = gPhaseHeader
  /-- initial header state is `0` -/
  headState : st.headState = 0
  /-- initial header flags are `0` -/
  headFlg : st.headFlg = 0
  /-- initial header skip counter is `0` -/
  headSkip : st.headSkip = 0
  /-- DEFLATE block is freshly initialized -/
  block : st.z.block = ⟨modeHeader, false, 0⟩
  /-- DEFLATE lookup tables satisfy `CodesInv` -/
  codes : CodesInv st.z.codes
  /-- bit buffer is empty and `ok` -/
  bits : st.z.bits = ⟨0, 0, true⟩
  /-- input cursor starts at `0` -/
  inPos : st.inPos = 0
  /-- buffered input length starts at `0` -/
  inLen : st.inLen = 0
  /-- output cursor starts at `0` -/
  outPos : st.outPos = 0
  /-- initial step limit is `65536` -/
  limit : st.limit = 65536
  /-- initial running CRC is `0xFFFFFFFF` -/
  crc : crc = 4294967295
  /-- initial running byte counter is `0` -/
  size : size = 0
  /-- initialization performs no stdio I/O or exit -/
  pure : PureEvents events [] []

/-- Establish `GunzipRunning` from initial decompressor state assumptions. -/
theorem gunzipRunning_init {st : GzSnap} {inbuf win crc size events}
    (h : GunzipInitOk st crc size events) : GunzipRunning st inbuf win crc size events := by
  have hus : unseenBits inbuf st = [] := by
    simp [unseenBits, inBufSlice, h.inPos, h.inLen, h.bits, BitBuf.stream, BitBuf.bytesBits,
      BitBuf.toBits]
  have hminv : MemberStateInv st win (.header []) := by
    refine
      ⟨by
        rw [h.phase]
        decide, ?_⟩
    simp only [h.phase, ↓reduceIte]
    refine
      ⟨?_, by simp [h.headState], h.block, h.codes, by simp [h.outPos], rfl, WindowMatches.init win,
        ?_, by simp [h.bits]⟩
    · rw [h.headState, h.headFlg, h.headSkip]
      exact validHeaderState_init
    · rw [h.bits]
      exact ⟨by decide, by decide⟩
  refine
    ⟨h.pure.1, by simp [h.inLen], by simp [h.inPos, h.inLen], by simp [h.outPos], by
      simp [h.outPos, h.limit], by
      rw [h.phase]
      decide, false, [], [], .header [],
      ⟨by simp [h.pure.2.1], rfl, by simp [h.crc, crcFold], by simp [h.size], hminv, ?_,
        (fun hfalse => by cases hfalse), fun tail => ?_⟩⟩
  · refine ⟨fun hr => absurd h.pure.2.2 hr, ?_⟩
    rintro (hf | hp | hs | hu)
    · cases hf
    · exact absurd h.phase hp
    · simp [h.headState] at hs
    · exact absurd hus hu
  · simp only [Spec.gunzip, h.pure.2.2, List.nil_append, tailGunzip_init [] _ h.phase h.headState,
      hus, List.nil_append]

private theorem gunzip_append_reads {readsTrace prefixOut : List UInt8} {st : GzSnap} {p : Phase}
    {uBits : List Bool}
    (hgun :
      ∀ tail : List UInt8,
        Spec.gunzip (readsTrace ++ tail) = tailGunzip prefixOut st p (uBits ++ Spec.bitsOf tail))
    (newlyRead : List UInt8) :
    ∀ tail : List UInt8,
      Spec.gunzip ((readsTrace ++ newlyRead) ++ tail) =
        tailGunzip prefixOut st p ((uBits ++ Spec.bitsOf newlyRead) ++ Spec.bitsOf tail) := by
  intro tail
  rw [List.append_assoc, hgun (newlyRead ++ tail), Spec.bitsOf, List.flatMap_append, ← Spec.bitsOf,
    ← Spec.bitsOf, List.append_assoc]

private theorem exitEvents_noAfter {trace events : List Event} {w r : List UInt8}
    (hno : NoExit trace) (hex : ExitEvents events w r) :
    ∀ before e after,
      trace ++ events = before ++ e :: after → e.call.name = .syscall 60 → after = [] := by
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

/-- Non-input fields preserved across refilling `inbuf`. This is proof-only evidence. -/
structure SameNonInput (st0 st1 : GzSnap) : Prop where
  /-- member phase unchanged -/
  phase : st1.phase = st0.phase
  /-- header parser state unchanged -/
  headState : st1.headState = st0.headState
  /-- header flags unchanged -/
  headFlg : st1.headFlg = st0.headFlg
  /-- header skip counter unchanged -/
  headSkip : st1.headSkip = st0.headSkip
  /-- DEFLATE state unchanged -/
  z : st1.z = st0.z
  /-- output cursor unchanged -/
  outPos : st1.outPos = st0.outPos
  /-- output limit unchanged -/
  limit : st1.limit = st0.limit
  /-- expected CRC unchanged -/
  wantCrc : st1.wantCrc = st0.wantCrc
  /-- expected size unchanged -/
  wantSize : st1.wantSize = st0.wantSize

private theorem evalFromState_sameNonInput {st0 st1 : GzSnap} (hs : SameNonInput st0 st1) :
    evalFromState st1 = evalFromState st0 := by
  funext p bits
  simp only [evalFromState, hs.phase, hs.headState, hs.headFlg, hs.headSkip, hs.wantCrc,
    hs.wantSize]

private theorem tailGunzip_sameNonInput {prefixOut : List UInt8} {st0 st1 : GzSnap}
    (hs : SameNonInput st0 st1) : tailGunzip prefixOut st1 = tailGunzip prefixOut st0 := by
  funext p bits
  simp only [tailGunzip, hs.phase, hs.headState, evalFromState_sameNonInput hs]

/-- `MemberStateInv` is preserved across `SameNonInput`. -/
theorem memberStateInv_sameNonInput {st0 st1 win p} (hs : SameNonInput st0 st1)
    (hm : MemberStateInv st0 win p) : MemberStateInv st1 win p := by
  rcases hm with ⟨h1, h2⟩
  refine
    ⟨by
      rw [hs.phase]
      exact h1, ?_⟩
  rw [hs.phase]
  split at h2 <;> rename_i hc0
  · simp only [hc0, ↓reduceIte]
    exact
      ⟨by simpa [hs.headState, hs.headFlg, hs.headSkip] using h2.vh, by
        simpa [hs.headState] using h2.hs17, by simpa [hs.z] using h2.blk, by
        simpa [hs.z] using h2.codes, by simpa [hs.outPos] using h2.out0, h2.phase, h2.wm, by
        simpa [hs.z] using h2.wf, by simpa [hs.z] using h2.ok⟩
  · simp only [hc0, ↓reduceIte]
    split at h2 <;> rename_i hc1
    · simp only [hc1, ↓reduceIte]
      exact
        ⟨by simpa [hs.z] using h2.neEnd, by simpa [hs.z] using h2.neErr, h2.pNeErr, h2.pNeDone, by
          simpa [hs.z, hs.outPos] using h2.state⟩
    · simp only [hc1, ↓reduceIte]
      split at h2 <;> rename_i hc2
      · simp only [hc2, ↓reduceIte]
        simpa [hs.z, hs.outPos] using h2
      · simp only [hc2, ↓reduceIte]
        split at h2 <;> rename_i hc3
        · simp only [hc3, ↓reduceIte]
          exact
            ⟨by simpa [hs.z, hs.outPos] using h2.doneState, by simpa [hs.z] using h2.mod8, by
              simpa [hs.wantCrc] using h2.crcLt, by simpa [hs.wantSize] using h2.sizeLt⟩
        · simp only [hc3, ↓reduceIte]
          simpa [hs.phase, hs.z] using h2

private theorem stepOut_added_of {st0 st1 : GzSnap} {win1 p0 p1 curOut}
    (hminv1 : MemberStateInv st1 win1 p1) (hne : st1.phase ≠ gPhaseError)
    (hp0hist : p0.hist = curOut)
    (hstep : st1.phase ≠ gPhaseError → Phase.StepOut p0 p1 st0.outPos.toNat st1.outPos.toNat) :
    ∃ add', p1.hist = curOut ++ add' ∧ st1.outPos.toNat = st0.outPos.toNat + add'.length := by
  have hp1ne : p1 ≠ .error := memberStateInv_ne_error_of_phase hminv1 hne
  have hs := hstep hne
  cases p1 with
  | error => exact absurd rfl hp1ne
  | header _
  | stored _ _ _
  | codes a b c d
  | done _ =>
    simp only [Phase.StepOut, hp0hist] at hs
    exact hs

/-- Common pre- and mid-step state for one `gunzipStep` iteration. This is data. -/
structure GunzipStepCtx where
  /-- state at step entry -/
  st0 : GzSnap
  /-- state after refilling input -/
  stIn : GzSnap
  /-- state after `readMember` -/
  st1 : GzSnap
  /-- input buffer at step entry -/
  inbuf0 : Arr UInt8 65536
  /-- input buffer after refill -/
  inbuf1 : Arr UInt8 65536
  /-- output window at step entry -/
  win0 : Arr UInt8 98304
  /-- output window after `readMember` -/
  win1 : Arr UInt8 98304
  /-- CRC register at step entry -/
  crc0 : UInt64
  /-- CRC register after `stepOut` -/
  crc1 : UInt64
  /-- size register at step entry -/
  size0 : UInt64
  /-- size register after `stepOut` -/
  size1 : UInt64
  /-- trace before this step -/
  trace : List Event
  /-- events emitted while refilling input -/
  events1 : List Event
  /-- events emitted while flushing output -/
  events2 : List Event
  /-- bytes read from stdin during refill -/
  newlyRead1 : List UInt8
  /-- bytes written to stdout during `stepOut` -/
  w2 : List UInt8
  /-- phase before `readMember` -/
  p0 : Phase
  /-- phase after `readMember` -/
  p1 : Phase
  /-- whether at least one member has already completed -/
  pastMember : Bool
  /-- output of all completed earlier members -/
  prefixOut : List UInt8
  /-- output of the current member before this step -/
  curOut : List UInt8

/-- Hypotheses holding at the midpoint of one `gunzipStep` after `stepOut`.
This is proof-only evidence. -/
structure GunzipStepCtx.Ok (c : GunzipStepCtx) : Prop where
  /-- running invariant at step entry -/
  hr : GunzipRunning c.st0 c.inbuf0 c.win0 c.crc0 c.size0 c.trace
  /-- active member witness at step entry -/
  hpast :
    GunzipRunningAt c.st0 c.inbuf0 c.win0 c.crc0 c.size0 c.trace c.pastMember c.prefixOut c.curOut
      c.p0
  /-- refill preserved non-input state -/
  hsame : SameNonInput c.st0 c.stIn
  /-- refilled input length fits in `inbuf1` -/
  h1len : c.stIn.inLen.toNat ≤ 65536
  /-- refill appended `newlyRead1` to unseen bits -/
  hus1 : unseenBits c.inbuf1 c.stIn = unseenBits c.inbuf0 c.st0 ++ Spec.bitsOf c.newlyRead1
  /-- refill events are pure reads of `newlyRead1` -/
  hpe1 : PureEvents c.events1 [] c.newlyRead1
  /-- `readMember` postcondition -/
  hrm : ReadMemberPostOf c.stIn c.st1 c.inbuf1 c.win1 c.p0 c.p1
  /-- `stepOut` events are pure writes of `w2` -/
  hpe2 : PureEvents c.events2 c.w2 []
  /-- when not in error, `w2` equals the newly produced window slice -/
  hw2 : c.st1.phase ≠ gPhaseError → c.w2 = WindowSlice c.win1 c.stIn.outPos.toNat c.st1.outPos.toNat
  /-- when not in error, `crc1` updates `crc0` with `w2` -/
  hcrc1 : c.st1.phase ≠ gPhaseError → c.crc1.toNat = (crcFold c.crc0 c.w2).toNat
  /-- when not in error, `size1` advances `size0` by `w2.length` -/
  hsize1 : c.st1.phase ≠ gPhaseError → c.size1.toNat = (c.size0.toNat + c.w2.length) % 2 ^ 64

/-- Post-`stepOut` witness when starting the next concatenated gzip member.
This is proof-only evidence. -/
structure GunzipNextMember (c : GunzipStepCtx) (st2 : GzSnap) (inbuf2 : Arr UInt8 65536)
    (events3 : List Event) (newlyRead2 : List UInt8) : Prop where
  /-- peek events are pure reads of `newlyRead2` -/
  pure3 : PureEvents events3 [] newlyRead2
  /-- `readMember` finished in `gPhaseCheck` -/
  check : c.st1.phase = gPhaseCheck
  /-- CRC-32 trailer field matches -/
  crcMatch : c.st1.wantCrc.toNat = (c.crc1.toNat ^^^ 4294967295) % 2 ^ 32
  /-- ISIZE trailer field matches -/
  sizeMatch : c.st1.wantSize.toNat = c.size1.toNat % 2 ^ 32
  /-- at least one unseen bit remains for the next member -/
  unseenNe : unseenBits inbuf2 st2 ≠ []
  /-- buffered input length fits in `inbuf2` -/
  inLen : st2.inLen.toNat ≤ 65536
  /-- input cursor does not exceed `inLen` -/
  inPos : st2.inPos.toNat ≤ st2.inLen.toNat
  /-- next member starts in `gPhaseHeader` -/
  phase : st2.phase = gPhaseHeader
  /-- next header state is `0` -/
  headState : st2.headState = 0
  /-- next header flags are `0` -/
  headFlg : st2.headFlg = 0
  /-- next header skip count is `0` -/
  headSkip : st2.headSkip = 0
  /-- next DEFLATE block starts in `modeHeader` -/
  block : st2.z.block = ⟨modeHeader, false, 0⟩
  /-- next Huffman tables satisfy `CodesInv` -/
  codes : CodesInv st2.z.codes
  /-- bit buffer is preserved across member reset -/
  bits : st2.z.bits = c.st1.z.bits
  /-- next output cursor is `0` -/
  outPos : st2.outPos = 0
  /-- next output limit is `65536` -/
  limit : st2.limit = 65536
  /-- unseen bits after peek extend `c.st1` by `newlyRead2` -/
  unseenEq :
    ∀ tail : List UInt8,
      unseenBits inbuf2 st2 ++ Spec.bitsOf tail =
        unseenBits c.inbuf1 c.st1 ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail

/-- Post-`stepOut` witness when continuing the same gzip member after sliding the window.
This is proof-only evidence. -/
structure GunzipStayMember (c : GunzipStepCtx) (st2 : GzSnap) (inbuf2 : Arr UInt8 65536)
    (win2 : Arr UInt8 98304) (events3 : List Event) : Prop where
  /-- active phase stays in header, data, or trailer -/
  phaseLe : c.st1.phase.toNat ≤ 2
  /-- phase unchanged -/
  phase : st2.phase = c.st1.phase
  /-- header state unchanged -/
  headState : st2.headState = c.st1.headState
  /-- header flags unchanged -/
  headFlg : st2.headFlg = c.st1.headFlg
  /-- header skip count unchanged -/
  headSkip : st2.headSkip = c.st1.headSkip
  /-- DEFLATE state unchanged -/
  z : st2.z = c.st1.z
  /-- input cursor unchanged -/
  inPos : st2.inPos = c.st1.inPos
  /-- input length unchanged -/
  inLen : st2.inLen = c.st1.inLen
  /-- EOF flag unchanged -/
  eof : st2.eof = c.st1.eof
  /-- expected CRC unchanged -/
  wantCrc : st2.wantCrc = c.st1.wantCrc
  /-- expected size unchanged -/
  wantSize : st2.wantSize = c.st1.wantSize
  /-- slid output cursor fits in 32 KiB -/
  outPos : st2.outPos.toNat ≤ 32768
  /-- slid output limit has 64 KiB headroom -/
  limit : st2.limit.toNat = st2.outPos.toNat + 65536
  /-- input buffer unchanged -/
  inbufEq : inbuf2 = c.inbuf1
  /-- no additional stdio events occurred -/
  eventsNil : events3 = []
  /-- slid window matches `c.p1.hist` -/
  window : WindowMatches c.p1.hist st2.outPos.toNat win2

/-- Continuation outcomes for `gunzipRunning_step_continue`. This is proof-only evidence. -/
inductive GunzipContinueOutcome (c : GunzipStepCtx) (st2 : GzSnap) (inbuf2 : Arr UInt8 65536)
    (win2 : Arr UInt8 98304) (crc2 size2 : UInt64) (events3 : List Event) : Prop where
  /-- completed a member with more input remaining and reset for the next member -/
  |
  nextMember {newlyRead2} (h : GunzipNextMember c st2 inbuf2 events3 newlyRead2)
    (hcrc : crc2 = 4294967295) (hsize : size2 = 0)
  /-- stayed in the same member after sliding the output window -/
  |
  stayMember (h : GunzipStayMember c st2 inbuf2 win2 events3) (hcrc : crc2 = c.crc1)
    (hsize : size2 = c.size1)

/-- Termination outcomes for `gunzipRunning_step_exit`. This is proof-only evidence. -/
inductive GunzipExitOutcome (c : GunzipStepCtx) (events3 events4 : List Event) : Prop where
  /-- decode or truncated-member error exiting with status `1` -/
  |
  error (hpe3 : PureEvents events3 [] []) (hex4 : ExitEventsStatus 1 events4 [] [])
    (herr : c.st1.phase = gPhaseError)
  /-- CRC-32 or ISIZE mismatch exiting with status `2` -/
  |
  badTrailer (hpe3 : PureEvents events3 [] []) (hex4 : ExitEventsStatus 2 events4 [] [])
    (hchk : c.st1.phase = gPhaseCheck)
    (hbad :
      ¬(c.st1.wantCrc.toNat = (c.crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
          c.st1.wantSize.toNat = c.size1.toNat % 2 ^ 32))
  /-- valid member finished at EOF exiting with status `0` -/
  |
  done (hpe3 : PureEvents events3 [] []) (hex4 : ExitEventsStatus 0 events4 [] [])
    (hchk : c.st1.phase = gPhaseCheck)
    (hcrc : c.st1.wantCrc.toNat = (c.crc1.toNat ^^^ 4294967295) % 2 ^ 32)
    (hsz : c.st1.wantSize.toNat = c.size1.toNat % 2 ^ 32) (hin : c.st1.inPos = c.st1.inLen)
    (hcnt : c.st1.z.bits.count.toNat < 8)

private theorem reads_of_st1_nonempty {c : GunzipStepCtx} (hok : c.Ok)
    (hne : c.st1.phase ≠ gPhaseError) :
    reads c.trace ++ c.newlyRead1 ≠ [] ↔
      c.pastMember = true ∨
        c.st1.phase ≠ gPhaseHeader ∨
        c.st1.headState.toNat ≠ 0 ∨ unseenBits c.inbuf1 c.st1 ≠ [] := by
  constructor
  · intro hne_r
    by_cases hp1 : c.st1.phase = gPhaseHeader
    · by_cases hhs1 : c.st1.headState.toNat = 0
      · obtain ⟨hin_eq, hb_eq, hp_hs⟩ := hok.hrm.stay0 hp1 hhs1
        obtain ⟨hp_eq, hhs_eq⟩ := hp_hs
        have hus_eq : unseenBits c.inbuf1 c.st1 = unseenBits c.inbuf1 c.stIn := by
          simp only [unseenBits, hin_eq, hok.hrm.inLen, hb_eq]
        rw [hus_eq, hok.hus1]
        rcases append_ne_nil_iff.mp hne_r with htr | hnr
        · rcases hok.hpast.readsNe.mp htr with h | h | h | h
          · exact Or.inl h
          · exact
              absurd
                (by
                  rw [← hok.hsame.phase]
                  exact hp_eq)
                h
          · exact
              absurd
                (by
                  rw [← hok.hsame.headState]
                  exact hhs_eq)
                h
          · exact Or.inr (Or.inr (Or.inr fun e => h (List.append_eq_nil_iff.mp e).1))
        · exact
            Or.inr
              (Or.inr (Or.inr fun e => hnr (bitsOf_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).2)))
      · exact Or.inr (Or.inr (Or.inl hhs1))
    · exact Or.inr (Or.inl hp1)
  · intro hcond hnil
    have hrt := (List.append_eq_nil_iff.mp hnil).1
    have hnr := (List.append_eq_nil_iff.mp hnil).2
    have hnr0 :
      ¬(c.pastMember = true ∨
          c.st0.phase ≠ gPhaseHeader ∨
          c.st0.headState.toNat ≠ 0 ∨ unseenBits c.inbuf0 c.st0 ≠ []) :=
      fun h => hok.hpast.readsNe.mpr h hrt
    have hpm : c.pastMember = false := Bool.eq_false_iff.mpr fun h => hnr0 (Or.inl h)
    have hph0 : c.st0.phase = gPhaseHeader := Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inl h))
    have hhs0 : c.st0.headState.toNat = 0 :=
      Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inr (Or.inl h)))
    have hus0 : unseenBits c.inbuf0 c.st0 = [] :=
      Classical.not_not.mp fun h => hnr0 (Or.inr (Or.inr (Or.inr h)))
    have hus_in : unseenBits c.inbuf1 c.stIn = [] := by simp [hok.hus1, hus0, hnr, Spec.bitsOf]
    obtain ⟨h1, h2, h3⟩ :=
      hok.hrm.znil ⟨by rw [hok.hsame.phase, hph0], by rw [hok.hsame.headState, hhs0], hus_in⟩ hne
    rcases hcond with h | h | h | h
    · rw [hpm] at h
      cases h
    · exact h h1
    · exact h h2
    · exact h h3

private theorem unseenBits_in_ne_of_reads {c : GunzipStepCtx} (hok : c.Ok)
    (hne : reads c.trace ++ c.newlyRead1 ≠ []) :
    unseenBits c.inbuf1 c.stIn ≠ [] ∨ c.stIn.phase ≠ gPhaseHeader ∨ c.stIn.headState.toNat ≠ 0 := by
  by_cases hp_in : c.stIn.phase = gPhaseHeader
  · by_cases hs_in : c.stIn.headState.toNat = 0
    · rcases append_ne_nil_iff.mp hne with htr | hnr
      · rcases hok.hpast.readsNe.mp htr with h | h | h | h
        · left
          rw [hok.hus1]
          have :=
            hok.hpast.pastNe h
              (by
                rw [← hok.hsame.phase]
                exact hp_in)
              (by
                rw [← hok.hsame.headState]
                exact hs_in)
          exact fun e => this (List.append_eq_nil_iff.mp e).1
        · exact
            Or.inr
              (Or.inl
                (by
                  rw [hok.hsame.phase]
                  exact h))
        · exact
            Or.inr
              (Or.inr
                (by
                  rw [hok.hsame.headState]
                  exact h))
        · left
          rw [hok.hus1]
          exact fun e => h (List.append_eq_nil_iff.mp e).1
      · left
        rw [hok.hus1]
        exact fun e => hnr (bitsOf_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).2)
    · exact Or.inr (Or.inr hs_in)
  · exact Or.inr (Or.inl hp_in)

/-- Shared CRC/size/history facts after `stepOut` when `c.st1.phase ≠ gPhaseError`.
This is proof-only evidence. -/
private structure StepAdded (c : GunzipStepCtx) : Prop where
  /-- phase history grew by `c.w2` -/
  hist : c.p1.hist = c.curOut ++ c.w2
  /-- CRC register equals `crcFold 0xFFFFFFFF (c.curOut ++ c.w2)` -/
  crc : c.crc1 = crcFold 0xFFFFFFFF (c.curOut ++ c.w2)
  /-- size register equals `(c.curOut ++ c.w2).length % 2 ^ 64` -/
  size : c.size1.toNat = (c.curOut ++ c.w2).length % 2 ^ 64

private theorem gunzipStep_added {c : GunzipStepCtx} (hok : c.Ok)
    (hne : c.st1.phase ≠ gPhaseError) : StepAdded c := by
  rcases stepOut_added_of hok.hrm.minv hne hok.hpast.hist hok.hrm.step with
    ⟨add', hp1hist, hout_eq1⟩
  have hwm1 : WindowMatches (c.curOut ++ add') c.st1.outPos.toNat c.win1 := by
    simpa [hp1hist] using memberStateInv_window hok.hrm.minv hne
  have hne0 : c.st0.phase ≠ gPhaseError := by
    intro e
    have hp := hok.hr.phaseLe
    rw [e] at hp
    simp [gPhaseError] at hp
  have hwm0_len : c.stIn.outPos.toNat ≤ c.curOut.length := by
    have hw0 := memberStateInv_window hok.hpast.minv hne0
    simpa [hok.hsame.outPos, hok.hpast.hist] using hw0.leLen
  have hadd_eq : c.w2 = add' := by
    rw [hok.hw2 hne]
    exact hwm1.slice_eq hwm0_len hout_eq1
  refine
    ⟨by
      rw [hadd_eq]
      exact hp1hist, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [hok.hcrc1 hne, crcFold_append, hok.hpast.crc]
  · rw [hok.hsize1 hne, hok.hpast.size, List.length_append, Nat.mod_add_mod]

private theorem gunzipStep_next_spec {c : GunzipStepCtx} {st2 inbuf2 events3 newlyRead2}
    (hok : c.Ok) (h : GunzipNextMember c st2 inbuf2 events3 newlyRead2) (hadd : StepAdded c)
    (hne1 : reads c.trace ++ c.newlyRead1 ≠ []) :
    ∀ tail : List UInt8,
      Spec.gunzip (reads (c.trace ++ c.events1 ++ c.events2 ++ events3) ++ tail) =
        tailGunzip (c.prefixOut ++ c.curOut ++ c.w2) st2 (.header [])
          (unseenBits inbuf2 st2 ++ Spec.bitsOf tail) := by
  intro tail
  have hne : c.st1.phase ≠ gPhaseError := by
    rw [h.check]
    decide
  have hreads_ev :
    reads (c.trace ++ c.events1 ++ c.events2 ++ events3) =
      reads c.trace ++ c.newlyRead1 ++ newlyRead2 := by
    simp [hok.hpe1.2.2, hok.hpe2.2.2, h.pure3.2.2, List.append_assoc]
  rw [hreads_ev,
    show
      reads c.trace ++ c.newlyRead1 ++ newlyRead2 ++ tail =
        (reads c.trace ++ (c.newlyRead1 ++ newlyRead2)) ++ tail
      by simp [List.append_assoc],
    gunzip_append_reads hok.hpast.spec (c.newlyRead1 ++ newlyRead2) tail, List.append_assoc, ←
    tailGunzip_sameNonInput (prefixOut := c.prefixOut) hok.hsame]
  have hbits_cat :
    unseenBits c.inbuf0 c.st0 ++ (Spec.bitsOf (c.newlyRead1 ++ newlyRead2) ++ Spec.bitsOf tail) =
      unseenBits c.inbuf1 c.stIn ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail := by
    rw [hok.hus1, Spec.bitsOf, List.flatMap_append, ← Spec.bitsOf, ← Spec.bitsOf]
    simp only [List.append_assoc]
  have hn_cond :
    unseenBits c.inbuf1 c.stIn ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail ≠ [] ∨
      c.stIn.phase ≠ gPhaseHeader ∨ c.stIn.headState.toNat ≠ 0 := by
    rcases unseenBits_in_ne_of_reads hok hne1 with hu | hp | hs
    · exact Or.inl fun e => hu (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).1
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hs)
  have hev_eq :
    evalFromState c.stIn c.p0
        (unseenBits c.inbuf1 c.stIn ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail) =
      evalFromState c.st1 c.p1 (unseenBits inbuf2 st2 ++ Spec.bitsOf tail) := by
    have hev0 := hok.hrm.cont hne (newlyRead2 ++ tail)
    rw [Spec.bitsOf, List.flatMap_append, ← Spec.bitsOf, ← Spec.bitsOf] at hev0
    simpa only [List.append_assoc, h.unseenEq] using hev0
  have hcrc32 : c.st1.wantCrc.toNat = Spec.crc32 (c.curOut ++ c.w2) := by
    rw [h.crcMatch, hadd.crc]
    exact crc32_of_crcFold (c.curOut ++ c.w2)
  have hsz32 : c.st1.wantSize.toNat = (c.curOut ++ c.w2).length % 2 ^ 32 := by
    rw [h.sizeMatch, hadd.size]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩
  have hchk_nhdr : c.st1.phase ≠ gPhaseHeader := by
    rw [h.check]
    decide
  rw [hbits_cat, tailGunzip_of_eval_eq hn_cond (Or.inr (Or.inl hchk_nhdr)) hev_eq]
  simpa [List.append_assoc, hadd.hist] using
    tailGunzip_finish_next (p := c.p1)
      ⟨h.check, by simpa [hadd.hist] using hcrc32, by simpa [hadd.hist] using hsz32⟩ h.phase
      h.headState

private theorem gunzipStep_continue_next {c : GunzipStepCtx} {st2 inbuf2 win2 events3 newlyRead2}
    (hok : c.Ok) (h : GunzipNextMember c st2 inbuf2 events3 newlyRead2) :
    GunzipRunning st2 inbuf2 win2 4294967295 0 (c.trace ++ c.events1 ++ c.events2 ++ events3) := by
  have hne : c.st1.phase ≠ gPhaseError := by
    rw [h.check]
    decide
  have hadd := gunzipStep_added hok hne
  have hno' : NoExit (c.trace ++ c.events1 ++ c.events2 ++ events3) := by
    simp only [List.append_assoc]
    exact
      noExit_append.mpr
        ⟨hok.hr.noExit, noExit_append.mpr ⟨hok.hpe1.1, noExit_append.mpr ⟨hok.hpe2.1, h.pure3.1⟩⟩⟩
  have hwrites_ev :
    writes (c.trace ++ c.events1 ++ c.events2 ++ events3) = c.prefixOut ++ c.curOut ++ c.w2 := by
    simp [hok.hpast.writes, hok.hpe1.2.1, hok.hpe2.2.1, h.pure3.2.1, List.append_assoc]
  have hreads_ev :
    reads (c.trace ++ c.events1 ++ c.events2 ++ events3) =
      reads c.trace ++ c.newlyRead1 ++ newlyRead2 := by
    simp [hok.hpe1.2.2, hok.hpe2.2.2, h.pure3.2.2, List.append_assoc]
  have hinv2 : MemberStateInv st2 win2 (.header []) := by
    refine
      ⟨by
        rw [h.phase]
        decide, ?_⟩
    simp only [h.phase, ↓reduceIte]
    have hbwf1 := memberStateInv_wf hok.hrm.minv
    have hbok1 :=
      memberStateInv_bits_ok hok.hrm.minv
        (by
          rw [h.check]
          decide)
    exact
      ⟨by
        rw [h.headState, h.headFlg, h.headSkip]
        exact validHeaderState_init, by simp [h.headState], h.block, h.codes, by simp [h.outPos],
        rfl, WindowMatches.init win2, by
        rw [h.bits]
        exact hbwf1, by
        rw [h.bits]
        exact hbok1⟩
  have hne1 : reads c.trace ++ c.newlyRead1 ≠ [] := by
    apply (reads_of_st1_nonempty hok hne).mpr
    right
    left
    rw [h.check]
    decide
  have hne12 : reads (c.trace ++ c.events1 ++ c.events2 ++ events3) ≠ [] := by
    rw [hreads_ev]
    exact fun hnil => hne1 (List.append_eq_nil_iff.mp hnil).1
  refine
    ⟨hno', h.inLen, h.inPos, by simp [h.outPos], by simp [h.outPos, h.limit], by
      rw [h.phase]
      decide, true, c.prefixOut ++ c.curOut ++ c.w2, [], .header [],
      ⟨by simpa [List.append_assoc] using hwrites_ev, rfl, by simp [crcFold], by simp, hinv2,
        ⟨fun _ => Or.inl rfl, fun _ => hne12⟩, (fun _ _ _ => h.unseenNe),
        gunzipStep_next_spec hok h hadd hne1⟩⟩

/-- Re-windowing a non-error `StateInv` preserves it for the new window and `outPos`. -/
private theorem stateInv_rewindow {b blk codes win win2 o1 o2 p}
    (hst : StateInv b blk codes win o1 p) (hne : p ≠ .error) (ho2 : o2 ≤ 98304)
    (hwm2 : WindowMatches p.hist o2 win2) : StateInv b blk codes win2 o2 p := by
  cases hst with
  | header a b c _ e _ => exact .header a b c ho2 e (by simpa [Phase.hist] using hwm2)
  | stored a b c _ e f g _ =>
    dsimp only [Phase.hist] at hwm2
    exact .stored a b c ho2 e f g hwm2
  | codes a b c _ e f g _ =>
    dsimp only [Phase.hist] at hwm2
    exact .codes a b c ho2 e f g hwm2
  | done a b c _ e _ => exact .done a b c ho2 e (by simpa [Phase.hist] using hwm2)
  | error => exact absurd rfl hne

private theorem gunzipStep_stay_inv {c : GunzipStepCtx} {st2 inbuf2 win2 events3} (hok : c.Ok)
    (h : GunzipStayMember c st2 inbuf2 win2 events3) : MemberStateInv st2 win2 c.p1 := by
  rcases hok.hrm.minv with ⟨_, h1⟩
  refine
    ⟨by
      rw [h.phase]
      have := h.phaseLe
      omega, ?_⟩
  simp only [h.phase]
  split at h1 <;> rename_i hc0
  · simp only [hc0, ↓reduceIte]
    have hout2 : st2.outPos.toNat = 0 := by
      have hlen0 : c.p1.hist.length = 0 := by simp [h1.phase, Phase.hist]
      have := h.window.leLen
      omega
    exact
      ⟨by simpa [h.headState, h.headFlg, h.headSkip] using h1.vh, by
        simpa [h.headState] using h1.hs17, by simpa [h.z] using h1.blk, by
        simpa [h.z] using h1.codes, hout2, h1.phase, by
        simpa [h1.phase, Phase.hist, hout2] using h.window, by simpa [h.z] using h1.wf, by
        simpa [h.z] using h1.ok⟩
  · simp only [hc0, ↓reduceIte]
    split at h1 <;> rename_i hc1
    · simp only [hc1, ↓reduceIte]
      have h2o9 : st2.outPos.toNat ≤ 98304 := by
        have := h.outPos
        omega
      have hstinv2 : StateInv st2.z.bits st2.z.block st2.z.codes win2 st2.outPos.toNat c.p1 := by
        simpa [h.z] using stateInv_rewindow h1.state h1.pNeErr h2o9 h.window
      exact
        ⟨by simpa [h.z] using h1.neEnd, by simpa [h.z] using h1.neErr, h1.pNeErr, h1.pNeDone,
          hstinv2⟩
    · simp only [hc1, ↓reduceIte]
      split at h1 <;> rename_i hc2
      · simp only [hc2, ↓reduceIte]
        obtain ⟨hist, hp1_eq, hstinv1⟩ := h1
        have h2o9 : st2.outPos.toNat ≤ 98304 := by
          have := h.outPos
          omega
        refine ⟨hist, hp1_eq, ?_⟩
        cases hstinv1 with
        | done a b c' _ e _ =>
          have hwm2 := h.window
          rw [hp1_eq] at hwm2
          simpa [h.z] using StateInv.done a b c' h2o9 e (by simpa [Phase.hist] using hwm2)
      · exfalso
        have hp := h.phaseLe
        have hn0 : c.st1.phase.toNat ≠ 0 := fun e => hc0 (UInt64.toNat_inj.mp e)
        have hn1 : c.st1.phase.toNat ≠ 1 := fun e => hc1 (UInt64.toNat_inj.mp e)
        have hn2 : c.st1.phase.toNat ≠ 2 := fun e => hc2 (UInt64.toNat_inj.mp e)
        omega

private theorem gunzipStep_stay_spec {c : GunzipStepCtx} {st2 inbuf2 win2 events3} (hok : c.Ok)
    (h : GunzipStayMember c st2 inbuf2 win2 events3) :
    ∀ tail : List UInt8,
      Spec.gunzip (reads (c.trace ++ c.events1 ++ c.events2 ++ events3) ++ tail) =
        tailGunzip c.prefixOut st2 c.p1 (unseenBits inbuf2 st2 ++ Spec.bitsOf tail) := by
  intro tail
  have hne : c.st1.phase ≠ gPhaseError := by
    intro e
    have hp := h.phaseLe
    rw [e] at hp
    simp [gPhaseError] at hp
  have hreads_ev :
    reads (c.trace ++ c.events1 ++ c.events2 ++ events3) = reads c.trace ++ c.newlyRead1 := by
    simp [hok.hpe1.2.2, hok.hpe2.2.2, h.eventsNil, List.append_assoc]
  rw [hreads_ev, gunzip_append_reads hok.hpast.spec c.newlyRead1 tail]
  have hst2_eq : evalFromState st2 = evalFromState c.st1 := by
    funext p' bits'
    simp only [evalFromState, h.phase, h.headState, h.headFlg, h.headSkip, h.wantCrc, h.wantSize]
  have ht2_eq : tailGunzip c.prefixOut st2 = tailGunzip c.prefixOut c.st1 := by
    funext p' bits'
    simp only [tailGunzip, h.phase, h.headState, hst2_eq]
  have hus2_eq : unseenBits inbuf2 st2 = unseenBits c.inbuf1 c.st1 := by
    simp only [unseenBits, h.inbufEq, h.inPos, h.inLen, h.z]
  rw [← hok.hus1, ← tailGunzip_sameNonInput (prefixOut := c.prefixOut) hok.hsame, ht2_eq, hus2_eq]
  by_cases hshort :
    c.st1.phase = gPhaseHeader ∧
      c.st1.headState.toNat = 0 ∧ unseenBits c.inbuf1 c.st1 ++ Spec.bitsOf tail = []
  · obtain ⟨hp1, hs1, hnil1⟩ := hshort
    have hus1_nil := (List.append_eq_nil_iff.mp hnil1).1
    have htail_nil := bitsOf_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil1).2
    obtain ⟨hin_eq, hb_eq, hp_hs⟩ := hok.hrm.stay0 hp1 hs1
    obtain ⟨hp0, hs0'⟩ := hp_hs
    have hus_in_nil : unseenBits c.inbuf1 c.stIn = [] := by
      simpa [unseenBits, hin_eq, hok.hrm.inLen, hb_eq] using hus1_nil
    simp [tailGunzip, hp1, hs1, hus1_nil, htail_nil, hp0, hs0', hus_in_nil, Spec.bitsOf]
  · have hshort0 :
      ¬(c.stIn.phase = gPhaseHeader ∧
          c.stIn.headState.toNat = 0 ∧ unseenBits c.inbuf1 c.stIn ++ Spec.bitsOf tail = []) := by
      rintro ⟨hp_in, hs_in, hnil_in⟩
      obtain ⟨hp1, hs1, hus1_nil⟩ :=
        hok.hrm.znil ⟨hp_in, hs_in, (List.append_eq_nil_iff.mp hnil_in).1⟩ hne
      exact hshort ⟨hp1, hs1, by simp [hus1_nil, (List.append_eq_nil_iff.mp hnil_in).2]⟩
    simp only [tailGunzip, hshort, hshort0, ↓reduceIte, hok.hrm.cont hne tail]

private theorem gunzipStep_continue_same {c : GunzipStepCtx} {st2 inbuf2 win2 events3} (hok : c.Ok)
    (h : GunzipStayMember c st2 inbuf2 win2 events3) :
    GunzipRunning st2 inbuf2 win2 c.crc1 c.size1
      (c.trace ++ c.events1 ++ c.events2 ++ events3) := by
  have hne : c.st1.phase ≠ gPhaseError := by
    intro e
    have hp := h.phaseLe
    rw [e] at hp
    simp [gPhaseError] at hp
  have hadd := gunzipStep_added hok hne
  have hno' : NoExit (c.trace ++ c.events1 ++ c.events2 ++ events3) := by
    simp only [h.eventsNil, List.append_nil, List.append_assoc]
    exact noExit_append.mpr ⟨hok.hr.noExit, noExit_append.mpr ⟨hok.hpe1.1, hok.hpe2.1⟩⟩
  have hwrites_ev :
    writes (c.trace ++ c.events1 ++ c.events2 ++ events3) = c.prefixOut ++ c.curOut ++ c.w2 := by
    simp [hok.hpast.writes, hok.hpe1.2.1, hok.hpe2.2.1, h.eventsNil, List.append_assoc]
  have hreads_ev :
    reads (c.trace ++ c.events1 ++ c.events2 ++ events3) = reads c.trace ++ c.newlyRead1 := by
    simp [hok.hpe1.2.2, hok.hpe2.2.2, h.eventsNil, List.append_assoc]
  refine
    ⟨hno', by
      rw [h.inLen, hok.hrm.inLen]
      exact hok.h1len, by
      rw [h.inPos, h.inLen]
      exact hok.hrm.inPosLe, h.outPos, h.limit, by
      rw [h.phase]
      exact h.phaseLe, c.pastMember, c.prefixOut, c.curOut ++ c.w2, c.p1,
      ⟨by simpa [List.append_assoc] using hwrites_ev, hadd.hist, hadd.crc, hadd.size,
        gunzipStep_stay_inv hok h, ?_, ?_, gunzipStep_stay_spec hok h⟩⟩
  · simp only [hreads_ev, unseenBits, h.phase, h.headState, h.inPos, h.inLen, h.z, h.inbufEq]
    simpa [unseenBits] using reads_of_st1_nonempty hok hne
  · intro hp hph hhs
    rw [h.phase] at hph
    rw [h.headState] at hhs
    obtain ⟨hin, hb, hp_hh⟩ := hok.hrm.stay0 hph hhs
    obtain ⟨hp0, hh0⟩ := hp_hh
    have hus_eq : unseenBits inbuf2 st2 = unseenBits c.inbuf1 c.stIn := by
      simp only [unseenBits, h.inbufEq, h.inPos, hin, h.inLen, hok.hrm.inLen, h.z, hb]
    rw [hus_eq, hok.hus1]
    have hus0 :=
      hok.hpast.pastNe hp
        (by
          rw [← hok.hsame.phase]
          exact hp0)
        (by
          rw [← hok.hsame.headState]
          exact hh0)
    exact fun hnil => hus0 (List.append_eq_nil_iff.mp hnil).1

/-- Advance `GunzipRunning` after `readMember`, `stepOut`, and post-step dispatch without exit. -/
theorem gunzipRunning_step_continue {st2 inbuf2 win2 crc2 size2 events3} (c : GunzipStepCtx)
    (hok : c.Ok) (hout : GunzipContinueOutcome c st2 inbuf2 win2 crc2 size2 events3) :
    GunzipRunning st2 inbuf2 win2 crc2 size2 (c.trace ++ c.events1 ++ c.events2 ++ events3) := by
  cases hout with
  | nextMember h hcrc hsz =>
    subst hcrc hsz
    exact gunzipStep_continue_next hok h
  | stayMember h hcrc hsz =>
    subst hcrc hsz
    exact gunzipStep_continue_same hok h

/-- Common exit-frame facts shared by all three `GunzipExitOutcome` arms.
This is proof-only evidence. -/
private structure ExitFrame (c : GunzipStepCtx) (status : UInt64) (events3 events4 : List Event) :
    Prop where
  /-- no event occurs after `exit` -/
  noAfter :
    ∀ before e after,
      c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4 = before ++ e :: after →
        e.call.name = .syscall 60 → after = []
  /-- total reads across the completed trace -/
  readsAll :
    reads (c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4) = reads c.trace ++ c.newlyRead1
  /-- total writes across the completed trace -/
  writesAll :
    writes (c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4) =
      c.prefixOut ++ c.curOut ++ c.w2
  /-- `Spec.gunzip` of total reads equals `tailGunzip` at `c.stIn` -/
  gunIn :
    Spec.gunzip (reads c.trace ++ c.newlyRead1) =
      tailGunzip c.prefixOut c.stIn c.p0 (unseenBits c.inbuf1 c.stIn)
  /-- any `syscall 60` event in the combined trace has `exitZero e ↔ status = 0` -/
  zeroIff :
    ∀ e ∈ c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4,
      e.call.name = .syscall 60 → (exitZero e ↔ status = 0)

private theorem gunzipStep_exit_frame {c : GunzipStepCtx} {status events3 events4} (hok : c.Ok)
    (hpe3 : PureEvents events3 [] []) (hex4 : ExitEventsStatus status events4 [] []) :
    ExitFrame c status events3 events4 := by
  have hpure123 : PureEvents (c.events1 ++ c.events2 ++ events3) c.w2 c.newlyRead1 := by
    simpa only [List.nil_append, List.append_nil] using
      pureEvents_append (pureEvents_append hok.hpe1 hok.hpe2) hpe3
  have hex_all :
    ExitEventsStatus status (c.events1 ++ c.events2 ++ events3 ++ events4) c.w2 c.newlyRead1 := by
    simpa [List.append_assoc] using exitEventsStatus_append_left hpure123 hex4
  have hgun_in := gunzip_append_reads hok.hpast.spec c.newlyRead1 []
  rw [List.append_nil, show Spec.bitsOf ([] : List UInt8) = [] from rfl, List.append_nil, ←
    hok.hus1, ← tailGunzip_sameNonInput hok.hsame] at hgun_in
  obtain ⟨_, hex4_w, hex4_r⟩ := hex4.2
  refine
    ⟨by
      simpa [List.append_assoc] using
        exitEvents_noAfter hok.hr.noExit (exitEvents_of_status hex_all),
      by simp [hok.hpe1.2.2, hok.hpe2.2.2, hpe3.2.2, hex4_r, List.append_assoc], by
      simp [hok.hpast.writes, hok.hpe1.2.1, hok.hpe2.2.1, hpe3.2.1, hex4_w, List.append_assoc],
      hgun_in, fun e he hcall => ?_⟩
  have hmem' : e ∈ c.trace ++ (c.events1 ++ c.events2 ++ events3 ++ events4) := by
    simpa [List.append_assoc] using he
  rcases List.mem_append.mp hmem' with htr | hev
  · exact absurd hcall (hok.hr.noExit e htr)
  · exact exitZero_iff_of_exitEventsStatus hex_all hev hcall

private theorem gunzipStep_exit_err {c : GunzipStepCtx} {events3 events4} (hok : c.Ok)
    (hf : ExitFrame c 1 events3 events4) (herr : c.st1.phase = gPhaseError) :
    GunzipTraceOk (c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4) := by
  refine ⟨hf.noAfter, fun e he hcall => ?_⟩
  have hnz : ¬exitZero e := fun hz => by
    have h10 : (1 : UInt64) = 0 := (hf.zeroIff e he hcall).mp hz
    simp at h10
  refine ⟨fun hz => absurd hz hnz, fun _ => ?_⟩
  by_cases hrem : reads c.trace ++ c.newlyRead1 = []
  · left
    rw [hf.readsAll, hrem]
  · right
    rw [hf.readsAll, hf.gunIn]
    exact tailGunzip_of_eval_none (unseenBits_in_ne_of_reads hok hrem) (hok.hrm.errE herr)

private theorem gunzipStep_exit_bad_trailer {c : GunzipStepCtx} {events3 events4} (hok : c.Ok)
    (hf : ExitFrame c 2 events3 events4) (hchk : c.st1.phase = gPhaseCheck)
    (hbad :
      ¬(c.st1.wantCrc.toNat = (c.crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
          c.st1.wantSize.toNat = c.size1.toNat % 2 ^ 32)) :
    GunzipTraceOk (c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4) := by
  have hne : c.st1.phase ≠ gPhaseError := by
    rw [hchk]
    decide
  have hadd := gunzipStep_added hok hne
  have hcrc_fold : (c.crc1.toNat ^^^ 4294967295) % 2 ^ 32 = Spec.crc32 (c.curOut ++ c.w2) := by
    rw [hadd.crc]
    exact crc32_of_crcFold (c.curOut ++ c.w2)
  have hsz_mod : c.size1.toNat % 2 ^ 32 = (c.curOut ++ c.w2).length % 2 ^ 32 := by
    rw [hadd.size]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩
  have hev_none : evalFromState c.st1 c.p1 (unseenBits c.inbuf1 c.st1) = none := by
    have h0 : gPhaseCheck ≠ gPhaseHeader := by decide
    have h1 : gPhaseCheck ≠ gPhaseData := by decide
    have h2 : gPhaseCheck ≠ gPhaseTrailer := by decide
    simp only [evalFromState, hchk, h0, h1, h2, ↓reduceIte, hadd.hist]
    rw [hcrc_fold, hsz_mod] at hbad
    simp only [eq_false hbad, ↓reduceIte]
  refine ⟨hf.noAfter, fun e he hcall => ?_⟩
  have hnz : ¬exitZero e := fun hz => by
    have h20 : (2 : UInt64) = 0 := (hf.zeroIff e he hcall).mp hz
    simp at h20
  refine ⟨fun hz => absurd hz hnz, fun _ => ?_⟩
  by_cases hrem : reads c.trace ++ c.newlyRead1 = []
  · left
    rw [hf.readsAll, hrem]
  · right
    rw [hf.readsAll, hf.gunIn]
    have hev1 := hok.hrm.cont hne []
    simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hev1
    exact tailGunzip_of_eval_none (unseenBits_in_ne_of_reads hok hrem) (hev1.trans hev_none)

/-- Trailer match and EOF-input conditions for clean exit `0` in `gunzipStep_exit_ok`.
This is proof-only evidence. -/
private structure ExitOkMatch (c : GunzipStepCtx) : Prop where
  /-- expected CRC matches computed CRC -/
  crcEq : c.st1.wantCrc.toNat = (c.crc1.toNat ^^^ 4294967295) % 2 ^ 32
  /-- expected ISIZE matches computed byte count -/
  sizeEq : c.st1.wantSize.toNat = c.size1.toNat % 2 ^ 32
  /-- input buffer is completely drained -/
  inEmpty : c.st1.inPos = c.st1.inLen
  /-- fewer than 8 residual bits remain -/
  cntLt8 : c.st1.z.bits.count.toNat < 8

private theorem gunzipStep_exit_ok {c : GunzipStepCtx} {events3 events4} (hok : c.Ok)
    (hf : ExitFrame c 0 events3 events4) (hchk : c.st1.phase = gPhaseCheck)
    (hmatch : ExitOkMatch c) :
    GunzipTraceOk (c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4) := by
  have hne : c.st1.phase ≠ gPhaseError := by
    rw [hchk]
    decide
  have hadd := gunzipStep_added hok hne
  have hcrc_fold : c.st1.wantCrc.toNat = Spec.crc32 (c.curOut ++ c.w2) := by
    rw [hmatch.crcEq, hadd.crc]
    exact crc32_of_crcFold (c.curOut ++ c.w2)
  have hsz_mod : c.st1.wantSize.toNat = (c.curOut ++ c.w2).length % 2 ^ 32 := by
    rw [hmatch.sizeEq, hadd.size]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩
  have hus1_empty : unseenBits c.inbuf1 c.st1 = [] := by
    have hmod8 : c.st1.z.bits.count.toNat % 8 = 0 := by
      rcases hok.hrm.minv with ⟨_, h⟩
      have h0 : gPhaseCheck ≠ gPhaseHeader := by decide
      have h1 : gPhaseCheck ≠ gPhaseData := by decide
      have h2 : gPhaseCheck ≠ gPhaseTrailer := by decide
      simp only [hchk, h0, h1, h2, ↓reduceIte] at h
      exact h.mod8
    have hc0 : c.st1.z.bits.count.toNat = 0 := by
      have := hmatch.cntLt8
      omega
    have hsl_nil : inBufSlice c.inbuf1 c.st1.inPos.toNat c.st1.inLen.toNat = [] := by
      simp [inBufSlice, hmatch.inEmpty]
    rw [unseenBits, stream_eq_nil_iff]
    exact ⟨hsl_nil, hc0⟩
  have hreads_ne : reads c.trace ++ c.newlyRead1 ≠ [] := by
    apply (reads_of_st1_nonempty hok hne).mpr
    right
    left
    rw [hchk]
    decide
  refine ⟨hf.noAfter, fun e he hcall => ?_⟩
  have hze : exitZero e := (hf.zeroIff e he hcall).mpr rfl
  refine
    ⟨fun _ =>
      ⟨by
        rw [hf.readsAll]
        exact hreads_ne, ?_⟩,
      fun hnz => absurd hze hnz⟩
  rw [hf.readsAll, hf.writesAll, hf.gunIn]
  have hev1 := hok.hrm.cont hne []
  simp only [Spec.bitsOf, List.flatMap_nil, List.append_nil] at hev1
  have hchk_nhdr : c.st1.phase ≠ gPhaseHeader := by
    rw [hchk]
    decide
  rw [tailGunzip_of_eval_eq (unseenBits_in_ne_of_reads hok hreads_ne) (Or.inr (Or.inl hchk_nhdr))
      hev1,
    hus1_empty]
  simpa [List.append_assoc, hadd.hist] using
    tailGunzip_finish_empty (p := c.p1) hchk (by simpa [hadd.hist] using hcrc_fold)
      (by simpa [hadd.hist] using hsz_mod)

/-- Finish `GunzipTraceOk` when `gunzipStep` terminates with `finish status`. -/
theorem gunzipRunning_step_exit {events3 events4} (c : GunzipStepCtx) (hok : c.Ok)
    (hout : GunzipExitOutcome c events3 events4) :
    GunzipTraceOk (c.trace ++ c.events1 ++ c.events2 ++ events3 ++ events4) := by
  cases hout with
  | error hpe3 hex4 herr => exact gunzipStep_exit_err hok (gunzipStep_exit_frame hok hpe3 hex4) herr
  | badTrailer hpe3 hex4 hchk hbad =>
    exact gunzipStep_exit_bad_trailer hok (gunzipStep_exit_frame hok hpe3 hex4) hchk hbad
  | done hpe3 hex4 hchk hcrc hsz hin hcnt =>
    exact gunzipStep_exit_ok hok (gunzipStep_exit_frame hok hpe3 hex4) hchk ⟨hcrc, hsz, hin, hcnt⟩

/-! ## Helpers for `Gzip.readMember` and `Gzip.slide` -/

/-- Loop-entry preconditions for `readMember_init`. This is proof-only evidence. -/
structure ReadMemberInitOk (d : Slice UInt8) (st0 : GzSnap) (c : Window 0 d.len)
    (src : Arr UInt8 65536) (win : Arr UInt8 98304) (p0 : Phase) : Prop where
  /-- slice carries the same bytes as `src` -/
  hd : d.toList = src.toList
  /-- buffered length fits in 64 KiB -/
  h65 : st0.inLen.toNat ≤ 65536
  /-- cursor does not exceed `inLen` -/
  hin0 : st0.inPos.toNat ≤ st0.inLen.toNat
  /-- output cursor does not exceed `limit` -/
  houtl : st0.outPos.toNat ≤ st0.limit.toNat
  /-- active phase is header, data, or trailer -/
  hple2 : st0.phase.toNat ≤ 2
  /-- member state invariant holds at `p0` -/
  minv : MemberStateInv st0 win p0
  /-- window lower bound equals `st0.inPos` -/
  clo : c.lo = st0.inPos.toNat
  /-- window upper bound equals `st0.inLen` -/
  chi : c.hi = st0.inLen.toNat

/-- `ReadMemberLoopInv` at loop entry before iteration `0`. -/
theorem readMember_init {d : Slice UInt8} {st0 : GzSnap} {c : Window 0 d.len} {src win p0 suff}
    (h : ReadMemberInitOk d st0 c src win p0) (hne : suff ≠ []) :
    ReadMemberLoopInv d src st0 p0 [] suff st0.outPos.toNat c st0 win := by
  have hbwf := memberStateInv_wf h.minv
  have hne_err : st0.phase ≠ gPhaseError := by
    intro e
    have := h.hple2
    rw [e] at this
    simp [gPhaseError] at this
  have hrest : Window.rest d c = inBufSlice src st0.inPos.toNat st0.inLen.toNat := by
    simp [Window.rest, h.hd, h.clo, h.chi, inBufSlice]
  have hstep0 : Phase.StepOut p0 p0 st0.outPos.toNat st0.outPos.toNat := by
    cases p0 <;> simp [Phase.StepOut]
  have hclo_le : st0.inPos.toNat ≤ c.lo := by
    have := h.clo
    omega
  refine
    ⟨⟨h.hd, h.h65, h.hin0, hbwf, h.chi, hclo_le, c.inside.2.1, rfl, rfl, rfl, rfl, Nat.le_refl _,
        h.houtl, rfl, Nat.le_trans h.hple2 (by decide)⟩,
      p0,
      ⟨h.minv, (fun _ => hstep0), (fun hf => absurd hf.2 hne_err),
        (fun _ tail => by simp [unseenBits, hrest]), (fun hf => absurd hf hne_err),
        (fun hp hh => ⟨h.clo, rfl, hp, hh⟩), ?_, Or.inr ⟨hne, by simp [unseenBits, hrest]⟩⟩⟩
  intro ⟨hp, hs, hus⟩ _
  refine ⟨hp, hs, ?_⟩
  simpa [unseenBits, hrest] using hus

/-- `Gzip.slide` preserves `WindowMatches hist out win` when `32768 < out`. -/
theorem windowMatches_of_slide {hist out win0 win1} (hw : WindowMatches hist out win0)
    (hout : 32768 < out) (h9 : out ≤ 98304)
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
        List.getElem?_eq_getElem
          (by
            rw [hwin1]
            omega),
        Vector.getElem_toList]
    have hget0 :
      (win0.toList.take out)[out - 32768 + i]? = some (win0[out - 32768 + i]'(by omega)) := by
      rw [List.getElem?_take_of_lt (by omega : out - 32768 + i < out),
        List.getElem?_eq_getElem
          (by
            rw [hwin0]
            omega),
        Vector.getElem_toList]
    rw [hget1, heq i hi, ← hget0, hb, List.getElem?_drop, List.getElem?_drop,
      show hist.length - out + (out - 32768 + i) = hist.length - 32768 + i by omega]
  · rw [List.getElem?_eq_none
        (by
          rw [List.length_take, hwin1]
          omega),
      List.getElem?_eq_none
        (by
          rw [List.length_drop]
          omega)]

end Millipede.Examples.Deflate
