module

public import Millipede.Examples.Gzip.GzipSpec
public import Millipede.Examples.Gzip.DeflateWriteProof
public import Millipede.Examples.Net.Udp

/-!
# The facts behind the proof of the gzip encoder

This module connects the compressor of `Deflate.lean` and the CRC-32 of `Udp.lean` to the RFC
1952 specification of `GzipSpec.lean`.

`crc32_of_crcFold` proves that the table-driven `Udp.crcFold` starting from `0xFFFFFFFF` matches
the bit-by-bit `Spec.crc32` of RFC 1952 section 8, because one CRC bit step is linear over XOR and
shifting an eight-bit multiple eight times clears its low byte. `member_of_gzipStream` then shows
that the ten-byte gzip header, a `BodyOk` run of DEFLATE blocks ended by an empty fixed block and
byte-aligned padding, and the eight-byte trailer decode by `Spec.member` and `Spec.gunzip` to the
input bytes and meet `Spec.MemberWellFormed`.

`GzipTraceOk` is the prefix-closed trace property that `GzipTool.lean` carries to the compiled
program: while running, the bytes written so far extend to a gzip file decoding to an extension of
the input read so far; once `exit` occurs at the end, the emitted bytes decode to the input bytes.
-/

@[expose] public section

namespace Millipede.Examples.Deflate

open Millipede.Examples.Deflate.Spec Millipede.Examples.Udp Millipede.Lib

/-! ## Equivalence of table-driven CRC-32 and RFC 1952 -/

theorem crcBit_lt {c : Nat} (hc : c < 2 ^ 32) : Spec.crcBit c < 2 ^ 32 := by
  unfold Spec.crcBit
  have hhalf : c / 2 < 2 ^ 32 := by omega
  have hpoly : (0xEDB88320 : Nat) < 2 ^ 32 := by decide
  split
  · exact Nat.xor_lt_two_pow hhalf hpoly
  · exact hhalf

theorem crcBit_xor (x y : Nat) : Spec.crcBit (x ^^^ y) = Spec.crcBit x ^^^ Spec.crcBit y := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold Spec.crcBit
  have hxy : (x ^^^ y) % 2 = 1 ↔ (x.testBit 0 ^^ y.testBit 0) = true := by
    have h0 : (x ^^^ y) % 2 = 1 ↔ (x ^^^ y).testBit 0 = true := by simp [Nat.testBit_zero]
    rwa [Nat.testBit_xor] at h0
  have hx : x % 2 = 1 ↔ x.testBit 0 = true := by simp [Nat.testBit_zero]
  have hy : y % 2 = 1 ↔ y.testBit 0 = true := by simp [Nat.testBit_zero]
  simp only [hx, hy, hxy]
  cases x.testBit 0 <;> cases y.testBit 0 <;>
    simp [Nat.testBit_xor, Nat.testBit_div_two] <;>
    cases Nat.testBit 3988292384 k <;> cases y.testBit (k + 1) <;> rfl

theorem repeat_crcBit_xor (k x y : Nat) :
    Nat.repeat Spec.crcBit k (x ^^^ y) = Nat.repeat Spec.crcBit k x ^^^ Nat.repeat Spec.crcBit k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.repeat, ih, crcBit_xor]

theorem repeat_crcBit_lt {k c : Nat} (hc : c < 2 ^ 32) : Nat.repeat Spec.crcBit k c < 2 ^ 32 := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    simp only [Nat.repeat]
    exact crcBit_lt ih

theorem crcBit_two_mul (k : Nat) : Spec.crcBit (2 * k) = k := by
  simp [Spec.crcBit]

theorem repeat_crcBit_8_mul_256 (k : Nat) : Nat.repeat Spec.crcBit 8 (256 * k) = k := by
  have h1 : 256 * k = 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * k))))))) := by omega
  rw [h1]
  simp only [Nat.repeat, crcBit_two_mul]

theorem crcRound_toNat {c : UInt64} (_hc : c.toNat < 2 ^ 32) :
    (crcRound c).toNat = Spec.crcBit c.toNat := by
  unfold crcRound Spec.crcBit
  have hand : (c &&& 1).toNat = c.toNat % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_ofNat, Nat.and_one_is_mod]
  have hsh : (c >>> 1).toNat = c.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hpoly : crcPoly.toNat = 0xEDB88320 := rfl
  have hne : ((c &&& 1 != 0) = true) ↔ c.toNat % 2 = 1 := by
    rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, hand]
    simp only [UInt64.reduceToNat]
    omega
  split <;> rename_i h
  · have h1 := hne.mp h
    simp only [h1, ↓reduceIte, UInt64.toNat_xor, hsh, hpoly]
  · have h1 : c.toNat % 2 ≠ 1 := fun _hc => h (hne.mpr _hc)
    simp only [h1, ↓reduceIte, hsh]

theorem crcStep_toNat {i : Nat} (hi : i < 256) :
    (crcStep i).toNat = Nat.repeat Spec.crcBit 8 i := by
  have go : ∀ k (x : UInt64), x.toNat < 2 ^ 32 →
      (Nat.repeat crcRound k x).toNat = Nat.repeat Spec.crcBit k x.toNat ∧
        (Nat.repeat crcRound k x).toNat < 2 ^ 32 := by
    intro k x hx
    induction k with
    | zero => exact ⟨rfl, hx⟩
    | succ k ih =>
      obtain ⟨heq, hlt⟩ := ih
      simp only [Nat.repeat]
      exact ⟨by rw [crcRound_toNat hlt, heq], by rw [crcRound_toNat hlt]; exact crcBit_lt hlt⟩
  have hi0 : (i.toUInt64).toNat = i := by simp [Nat.toUInt64]; omega
  simpa [crcStep, hi0] using (go 8 i.toUInt64 (by omega)).1

theorem xor_split_byte (c : Nat) (b : UInt8) :
    c ^^^ b.toNat = (c % 256 ^^^ b.toNat) ^^^ (256 * (c / 256)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  by_cases hk : k < 8
  · have hm : (c % 256).testBit k = c.testBit k := by
      simpa [show (2 : Nat) ^ 8 = 256 by rfl, hk] using Nat.testBit_mod_two_pow c 8 k
    have hd : (256 * (c / 256)).testBit k = false := by
      rw [show 256 * (c / 256) = (c / 256) <<< 8 by rw [Nat.shiftLeft_eq]; omega,
        Nat.testBit_shiftLeft]
      simp [show ¬k ≥ 8 by omega]
    simp [hm, hd]
  · have hm : (c % 256).testBit k = false := by
      have h0 := Nat.testBit_mod_two_pow c 8 k
      simp [show (2 : Nat) ^ 8 = 256 by rfl, hk] at h0
      exact h0
    have hb : b.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hd : (256 * (c / 256)).testBit k = c.testBit k := by
      rw [show 256 * (c / 256) = (c / 256) <<< 8 by rw [Nat.shiftLeft_eq]; omega,
        Nat.testBit_shiftLeft, show c / 256 = c >>> 8 by rw [Nat.shiftRight_eq_div_pow],
        Nat.testBit_shiftRight]
      simp [show k ≥ 8 by omega, show 8 + (k - 8) = k by omega]
    simp [hm, hb, hd]

/-- One table-driven CRC update agrees with one byte step of RFC 1952. -/
theorem crcUpdate_toNat {c : UInt64} (hc : c.toNat < 2 ^ 32) (b : UInt8) :
    (crcUpdate c b).toNat = Spec.crcByte c.toNat b ∧ (crcUpdate c b).toNat < 2 ^ 32 := by
  have hxlt : (c.toUInt8 ^^^ b).toNat < 256 := (c.toUInt8 ^^^ b).toNat_lt
  have hidx : (c.toUInt8 ^^^ b).toNat = c.toNat % 256 ^^^ b.toNat := by
    simp [UInt8.toNat_xor, UInt64.toNat_toUInt8]
  have hsh : (c >>> 8).toNat = c.toNat / 256 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hbyte : Spec.crcByte c.toNat b = (crcUpdate c b).toNat := by
    unfold Spec.crcByte crcUpdate
    rw [xor_split_byte c.toNat b, repeat_crcBit_xor, repeat_crcBit_8_mul_256,
      ← hidx, ← crcStep_toNat hxlt, ← hsh, UInt64.toNat_xor]
  refine ⟨hbyte.symm, ?_⟩
  rw [← hbyte]
  exact repeat_crcBit_lt (Nat.xor_lt_two_pow hc (by have := b.toNat_lt; omega))

theorem crcFold_toNat (bytes : List UInt8) :
    ∀ (init : UInt64), init.toNat < 2 ^ 32 →
      (crcFold init bytes).toNat = bytes.foldl Spec.crcByte init.toNat ∧
        (crcFold init bytes).toNat < 2 ^ 32 := by
  induction bytes with
  | nil => intro init hi; exact ⟨rfl, hi⟩
  | cons b rest ih =>
    intro init hi
    obtain ⟨hupd, hlt⟩ := crcUpdate_toNat hi b
    obtain ⟨hrest, hlt'⟩ := ih (crcUpdate init b) hlt
    exact ⟨by simpa [crcFold, hupd] using hrest, hlt'⟩

/-- The complemented `crcFold` from `0xFFFFFFFF` is RFC 1952's `Spec.crc32`. -/
theorem crc32_of_crcFold (bytes : List UInt8) :
    ((crcFold 0xFFFFFFFF bytes).toNat ^^^ 0xFFFFFFFF) % 2 ^ 32 = Spec.crc32 bytes := by
  obtain ⟨hfold, hlt⟩ := crcFold_toNat bytes 0xFFFFFFFF (by decide)
  unfold Spec.crc32
  have h1 : (0xFFFFFFFF : UInt64).toNat = 0xFFFFFFFF := rfl
  rw [hfold, h1, Nat.mod_eq_of_lt]
  exact Nat.xor_lt_two_pow (hfold ▸ hlt) (by decide)

/-! ## Gzip header, trailer, and member decoding -/

/-- The ten-byte gzip header written by `gzipInit`: magic `1f 8b`, method 8, no flags, zero
time, zero extra flags, Unix OS `3`. -/
def gzipHeaderBytes : List UInt8 := [31, 139, 8, 0, 0, 0, 0, 0, 0, 3]

theorem header_gzipHeader (rest : List Bool) :
    Spec.header (bitsOf gzipHeaderBytes ++ rest) = some ⟨gzipHeaderBytes, rest⟩ := by
  unfold Spec.header
  have hr : Spec.readBytes 10 (bitsOf gzipHeaderBytes ++ rest) = some ⟨gzipHeaderBytes, rest⟩ :=
    readBytes_bitsOf rest gzipHeaderBytes
  rw [hr]
  simp [gzipHeaderBytes, Spec.optional, Spec.flagExtra, Spec.flagName, Spec.flagComment,
    Spec.flagHcrc, Spec.flagsReserved]

/-- A byte made of eight bits, lowest bit first. -/
def byteOfBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat +
    32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat).toUInt8

theorem byteBits_byteOfBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    byteBits (byteOfBits b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl

/-- Converting a bit list whose length is a multiple of eight into bytes. -/
def bytesOfBits : List Bool → List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    byteOfBits b0 b1 b2 b3 b4 b5 b6 b7 :: bytesOfBits rest
  | _ => []

theorem bitsOf_bytesOfBits (bits : List Bool) (h : bits.length % 8 = 0) :
    bitsOf (bytesOfBits bits) = bits := by
  match bits with
  | [] => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    simp only [List.length_cons] at h
    have hrest : rest.length % 8 = 0 := by omega
    simp only [bytesOfBits, bitsOf, List.flatMap_cons, byteBits_byteOfBits, List.cons_append,
      List.nil_append]
    congr 8
    exact bitsOf_bytesOfBits rest hrest
  | [ _ ] | [ _, _ ] | [ _, _, _ ] | [ _, _, _, _ ]
  | [ _, _, _, _, _ ] | [ _, _, _, _, _, _ ] | [ _, _, _, _, _, _, _ ] =>
    simp at h

/-- A 32-bit little-endian trailer of `crc` and `size` as eight bytes. -/
def trailerBytes (crc size : Nat) : List UInt8 :=
  [(crc % 256).toUInt8, (crc / 256 % 256).toUInt8, (crc / 65536 % 256).toUInt8,
    (crc / 16777216 % 256).toUInt8,
   (size % 256).toUInt8, (size / 256 % 256).toUInt8, (size / 65536 % 256).toUInt8,
    (size / 16777216 % 256).toUInt8]

theorem bitsOf_trailerBytes (crc size : Nat) :
    bitsOf (trailerBytes crc size) =
      numBits (crc % 2 ^ 32) 32 ++ numBits (size % 2 ^ 32) 32 := by
  have h1 := bitsOf_u32 crc
  have h2 := bitsOf_u32 size
  rw [← h1, ← h2]
  simp only [bitsOf, trailerBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

theorem le32_trailerBytes (crc size : Nat) :
    le32 (trailerBytes crc size) = crc % 2 ^ 32 ∧
      le32 ((trailerBytes crc size).drop 4) = size % 2 ^ 32 := by
  simp only [trailerBytes, le32, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero,
    List.getD_cons_succ, Nat.toUInt8, UInt8.toNat_ofNat']
  constructor <;> omega

theorem crc32_lt (bytes : List UInt8) : Spec.crc32 bytes < 2 ^ 32 := by
  unfold Spec.crc32
  have go : ∀ (l : List UInt8) (init : Nat), init < 2 ^ 32 → l.foldl Spec.crcByte init < 2 ^ 32 := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons b rest ih =>
      intro init hi
      apply ih
      exact repeat_crcBit_lt (Nat.xor_lt_two_pow hi (by have := b.toNat_lt; omega))
  exact Nat.xor_lt_two_pow (go bytes 0xFFFFFFFF (by decide)) (by decide)

/-- **A complete gzip stream decodes under RFC 1952.** When a `BodyOk` run of DEFLATE blocks
expanding to `input` is followed by the held bits `o`, an empty final fixed block, byte-aligned
padding, and the CRC-32 and length trailer of `input`, preceded by the ten-byte gzip header,
`Spec.member`, `Spec.MemberWellFormed`, and `Spec.gunzip` all hold of the emitted bytes. -/
theorem member_of_gzipStream {body : List Written} {input deflateBytes finishBytes : List UInt8}
    {o : BitOut} {pad : Nat} (hpad : pad < 8)
    (hbody : BodyOk 0 body input)
    (hdef : bitsOf deflateBytes ++ numBits o.bits.toNat o.count.toNat =
      body.flatMap (Written.bits false))
    (hfin : bitsOf finishBytes =
      numBits o.bits.toNat o.count.toNat ++ fixedBlockBits true [] ++
        List.replicate pad false ++ numBits (Spec.crc32 input) 32 ++
        numBits (input.length % 2 ^ 32) 32) :
    let stream := gzipHeaderBytes ++ deflateBytes ++ finishBytes
    Spec.member (bitsOf stream) = some ⟨input, []⟩ ∧
      Spec.MemberWellFormed (bitsOf stream) ∧
      Spec.gunzip stream = some input := by
  intro stream
  have htr : bitsOf (trailerBytes (Spec.crc32 input) input.length) =
      numBits (Spec.crc32 input) 32 ++ numBits (input.length % 2 ^ 32) 32 := by
    simpa [Nat.mod_eq_of_lt (crc32_lt input)] using
      bitsOf_trailerBytes (Spec.crc32 input) input.length
  let rest : List Bool :=
    List.replicate pad false ++ bitsOf (trailerBytes (Spec.crc32 input) input.length)
  have hstreamBits : bitsOf (deflateBytes ++ finishBytes) =
      streamBits body (.fixed []) ++ rest := by
    rw [show bitsOf (deflateBytes ++ finishBytes) = bitsOf deflateBytes ++ bitsOf finishBytes from by
        simp [bitsOf],
      hfin]
    simp only [streamBits, rest, htr, Written.bits]
    simp only [← List.append_assoc, hdef]
  have halign : (streamBits body (.fixed []) ++ rest).length % 8 = 0 := by
    rw [← hstreamBits, length_bitsOf]
    omega
  have hst : StreamOk [] rest body (.fixed []) :=
    BodyOk.toStreamOk rest [] input 0 body hbody (by simpa using halign)
  have hinf : Spec.inflate (streamBits body (.fixed []) ++ rest) = some ⟨input, rest⟩ := by
    simpa [streamExpand_of_BodyOk hbody] using Spec.inflate_stream body (.fixed []) rest hst
  have hmemBits : bitsOf stream =
      bitsOf gzipHeaderBytes ++ (streamBits body (.fixed []) ++ rest) := by
    simp only [stream, List.append_assoc, bitsOf, List.flatMap_append]
    rw [← hstreamBits]
    simp [bitsOf]
  have halignRest : Spec.align rest = bitsOf (trailerBytes (Spec.crc32 input) input.length) := by
    unfold Spec.align
    simp only [rest, List.length_append, List.length_replicate, length_bitsOf]
    rw [show (pad + 8 * (trailerBytes (Spec.crc32 input) input.length).length) % 8 = pad by omega]
    simp [List.drop_left' (List.length_replicate (n := pad) (a := false))]
  have htrLen : (trailerBytes (Spec.crc32 input) input.length).length = 8 := rfl
  have htr8 := readBytes_bitsOf [] (trailerBytes (Spec.crc32 input) input.length)
  rw [htrLen, List.append_nil] at htr8
  have hmem : Spec.member (bitsOf stream) = some ⟨input, []⟩ := by
    unfold Spec.member
    rw [hmemBits, header_gzipHeader]
    dsimp only [bind, Option.bind]
    rw [hinf]
    dsimp only [bind, Option.bind]
    rw [halignRest, htr8]
    dsimp only [bind, Option.bind]
    have hle := le32_trailerBytes (Spec.crc32 input) input.length
    rw [hle.1, hle.2, Nat.mod_eq_of_lt (crc32_lt input)]
    simp
  refine ⟨hmem, ⟨by simp [hmem], fun h hhdr => ?_⟩, ?_⟩
  · rw [hmemBits, header_gzipHeader] at hhdr
    cases hhdr
    intro hc
    simp [gzipHeaderBytes, Spec.flagHcrc] at hc
  · unfold Spec.gunzip
    have hne : bitsOf stream ≠ [] := by
      rw [hmemBits]
      simp [gzipHeaderBytes, bitsOf, byteBits]
    cases hbits : bitsOf stream with
    | nil => exact absurd hbits hne
    | cons b bs =>
      unfold Spec.members
      rw [← hbits, hmem]
      dsimp only [bind, Option.bind]
      have hlen : 0 < stream.length := by simp [stream, gzipHeaderBytes]
      have hfuel : (bitsOf stream).length = (bitsOf stream).length - 1 + 1 := by
        rw [length_bitsOf]; omega
      rw [hfuel]
      simp [Spec.members]

/-! ## Event streams -/

/-- The byte written to standard output by an event, read from its two words on 64-bit targets or
four words on 32-bit targets. -/
def wroteOf (e : Event) : List UInt8 :=
  if e.call.name = .cfn "mp_putbyte" then
    match e.call.args with
    | [1, b] => [b.toUInt8]
    | [1, 0, b, 0] => [b.toUInt8]
    | _ => []
  else []

/-- The byte read from standard input by an event, when the call did not reach end of input. -/
def readOf (e : Event) : List UInt8 :=
  if e.call.name = .cfn "mp_getbyte" ∧ e.answer.result % 2 ^ 64 < 256 then
    [(e.answer.result % 2 ^ 64).toUInt8]
  else []

/-- The bytes written to standard output along a trace. -/
def writes (t : List Event) : List UInt8 := t.flatMap wroteOf

/-- The bytes read from standard input along a trace before end of input. -/
def reads (t : List Event) : List UInt8 := t.flatMap readOf

@[simp] theorem writes_nil : writes [] = [] := rfl
@[simp] theorem writes_append (a b : List Event) : writes (a ++ b) = writes a ++ writes b := by
  simp [writes]

@[simp] theorem reads_nil : reads [] = [] := rfl
@[simp] theorem reads_append (a b : List Event) : reads (a ++ b) = reads a ++ reads b := by
  simp [reads]

/-- **The prefix-closed property of the gzip reactor's traces.** No event follows `exit`; once
`exit` has occurred, the bytes written to standard output form a well-formed RFC 1952 member that
decodes to the bytes read from standard input; and at every prefix before or at `exit`, the bytes
written extend to a gzip file decoding to an extension of the bytes read. This is proof-only
evidence. -/
def GzipTraceOk (trace : List Event) : Prop :=
  (∀ before e after, trace = before ++ e :: after → e.call.name = .syscall 60 → after = []) ∧
  (Trace.Eventually (Trace.Calls (.syscall 60)) trace →
    Spec.member (bitsOf (writes trace)) = some ⟨reads trace, []⟩ ∧
      Spec.MemberWellFormed (bitsOf (writes trace)) ∧
      Spec.gunzip (writes trace) = some (reads trace)) ∧
  (∃ moreInput moreOutput, Spec.gunzip (writes trace ++ moreOutput) = some (reads trace ++ moreInput))

/-- The empty trace trivially satisfies `GzipTraceOk`: appending the twenty-byte empty gzip file
decodes to the empty input. -/
theorem gzipTraceOk_nil : GzipTraceOk [] := by
  refine ⟨fun before e after h _ => (by cases before <;> cases h),
    fun h => (by rcases h with ⟨_, he, -⟩; cases he), ?_⟩
  refine ⟨[], gzipHeaderBytes ++ [3, 0, 0, 0, 0, 0, 0, 0, 0, 0], ?_⟩
  decide +kernel

/-- `GzipTraceOk` is closed under prefixes. -/
theorem gzipTraceOk_prefixClosed : Trace.PrefixClosed GzipTraceOk := by
  rintro trace trace' ⟨suf, rfl⟩ ⟨hnoAfter, hdone, hext⟩
  refine ⟨fun before e after heq hex => ?_, fun hev => ?_, ?_⟩
  · have := hnoAfter before e (after ++ suf) (by simp [heq]) hex
    simp_all
  · obtain ⟨e, hemem, hex⟩ := hev
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hemem
    have ha := hnoAfter before e (after ++ suf) (by simp) hex
    simp only [List.append_eq_nil_iff] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simpa using hdone ⟨e, by simp, hex⟩
  · obtain ⟨moreIn, moreOut, hgun⟩ := hext
    exact ⟨reads suf ++ moreIn, writes suf ++ moreOut, by simpa [List.append_assoc] using hgun⟩

/-- An empty-output prefix extending a running state with `body` and `o` completes to a valid
gzip stream decoding to `reads t`. -/
theorem running_can_complete {body : List Written} {input deflateBytes : List UInt8} {o : BitOut}
    (hbody : BodyOk 0 body input)
    (hdef : bitsOf deflateBytes ++ numBits o.bits.toNat o.count.toNat =
      body.flatMap (Written.bits false)) :
    ∃ moreOutput, Spec.gunzip ((gzipHeaderBytes ++ deflateBytes) ++ moreOutput) = some input := by
  let pad := (8 - (o.count.toNat + 10) % 8) % 8
  let finBits := numBits o.bits.toNat o.count.toNat ++ fixedBlockBits true [] ++
    List.replicate pad false ++ numBits (Spec.crc32 input) 32 ++
    numBits (input.length % 2 ^ 32) 32
  have hlen : finBits.length % 8 = 0 := by
    have hfb : (fixedBlockBits true []).length = 10 := by decide
    simp only [finBits, List.length_append, length_numBits, hfb, List.length_replicate]
    omega
  let finishBytes := bytesOfBits finBits
  have hfin : bitsOf finishBytes =
      numBits o.bits.toNat o.count.toNat ++ fixedBlockBits true [] ++
        List.replicate pad false ++ numBits (Spec.crc32 input) 32 ++
        numBits (input.length % 2 ^ 32) 32 :=
    bitsOf_bytesOfBits finBits hlen
  have hm := member_of_gzipStream (pad := pad) (by omega) hbody hdef hfin
  exact ⟨finishBytes, by simpa [List.append_assoc] using hm.2.2⟩

/-- Appending bytes folds the CRC-32 state across the lists. -/
theorem crcFold_append (c : UInt64) (a b : List UInt8) :
    crcFold c (a ++ b) = crcFold (crcFold c a) b := by
  simp [crcFold, List.foldl_append]

/-- No event of `trace` calls the exit syscall. -/
def NoExit (trace : List Event) : Prop :=
  Trace.Always (fun e => e.call.name ≠ .syscall 60) trace

@[simp] theorem noExit_nil : NoExit [] := by simp [NoExit]

@[simp] theorem noExit_cons {e : Event} {t : List Event} :
    NoExit (e :: t) ↔ e.call.name ≠ .syscall 60 ∧ NoExit t := by simp [NoExit]

@[simp] theorem noExit_append {a b : List Event} : NoExit (a ++ b) ↔ NoExit a ∧ NoExit b := by
  simp [NoExit]

/-- `events` makes no exit call, writes `w` to standard output, and reads `r` from standard
input. -/
def PureEvents (events : List Event) (w r : List UInt8) : Prop :=
  NoExit events ∧ writes events = w ∧ reads events = r

theorem pureEvents_nil : PureEvents [] [] [] := ⟨noExit_nil, rfl, rfl⟩

theorem pureEvents_append {a b : List Event} {wa wb ra rb : List UInt8}
    (ha : PureEvents a wa ra) (hb : PureEvents b wb rb) :
    PureEvents (a ++ b) (wa ++ wb) (ra ++ rb) :=
  ⟨noExit_append.mpr ⟨ha.1, hb.1⟩, by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩

theorem pureEvents_putByte {e : Event} {b : UInt8}
    (hname : e.call.name = .cfn "mp_putbyte")
    (hargs : e.call.args = [1, b.toNat] ∨ e.call.args = [1, 0, b.toNat, 0]) :
    PureEvents [e] [b] [] := by
  refine ⟨by simp [NoExit, hname], ?_, ?_⟩
  · have hb : b.toNat.toUInt8 = b := UInt8.ofNat_toNat
    rcases hargs with h | h <;> simp [writes, wroteOf, hname, h, hb]
  · simp [reads, readOf, hname]

theorem pureEvents_getByte_byte {e : Event}
    (hname : e.call.name = .cfn "mp_getbyte")
    (hlt : e.answer.result % 2 ^ 64 < 256) :
    PureEvents [e] [] [(e.answer.result % 2 ^ 64).toUInt8] := by
  refine ⟨by simp [NoExit, hname], ?_, ?_⟩
  · simp [writes, wroteOf, hname]
  · simp [reads, readOf, hname, hlt]

theorem pureEvents_getByte_eof {e : Event}
    (hname : e.call.name = .cfn "mp_getbyte")
    (hnlt : ¬ e.answer.result % 2 ^ 64 < 256) :
    PureEvents [e] [] [] := by
  refine ⟨by simp [NoExit, hname], ?_, ?_⟩
  · simp [writes, wroteOf, hname]
  · simp [reads, readOf, hname, hnlt]

/-- `events` ends with an exit call, writes `w` to standard output, and reads `r` from standard
input. -/
def ExitEvents (events : List Event) (w r : List UInt8) : Prop :=
  (∀ before e after, events = before ++ e :: after → e.call.name = .syscall 60 → after = []) ∧
  Trace.Eventually (Trace.Calls (.syscall 60)) events ∧
  writes events = w ∧ reads events = r

theorem exitEvents_finish {e₁ e₂ : Event}
    (h₁ : e₁.call.name = .cfn "mp_flush") (h₂ : e₂.call.name = .syscall 60) :
    ExitEvents [e₁, e₂] [] [] := by
  refine ⟨?_, ⟨e₂, by simp, h₂⟩, ?_, ?_⟩
  · intro before e after h heq
    cases before with
    | nil => cases h; simp [h₁] at heq
    | cons x before' =>
      cases before' with
      | nil => cases h; rfl
      | cons y before'' => simp at h
  · simp [writes, wroteOf, h₁, h₂]
  · simp [reads, readOf, h₁, h₂]

theorem exitEvents_append_left {a b : List Event} {w₁ w₂ r₁ r₂ : List UInt8}
    (ha : PureEvents a w₁ r₁) (hb : ExitEvents b w₂ r₂) :
    ExitEvents (a ++ b) (w₁ ++ w₂) (r₁ ++ r₂) := by
  refine ⟨?_, ?_, by simp [ha.2.1, hb.2.2.1], by simp [ha.2.2, hb.2.2.2]⟩
  · intro before e after heq hex
    rcases List.append_eq_append_iff.mp heq with ⟨s, -, hbeq⟩ | ⟨s, haeq, hbeq⟩
    · exact hb.1 s e after hbeq hex
    · cases s with
      | nil =>
        simp only [List.nil_append] at hbeq
        exact hb.1 [] e after hbeq.symm hex
      | cons y s' =>
        simp only [List.cons_append, List.cons.injEq] at hbeq
        have hmem : e ∈ a := by rw [haeq, hbeq.1]; simp
        exact absurd hex (ha.1 e hmem)
  · obtain ⟨e, he, hex⟩ := hb.2.1
    exact ⟨e, List.mem_append_right a he, hex⟩

/-- Taking one more element after updating index `i` of a vector. -/
theorem take_set_succ_vec {α : Type} {n : Nat} (v : Vector α n) {i : Nat} (hi : i < n) (b : α) :
    (v.set i b).toList.take (i + 1) = v.toList.take i ++ [b] := by
  rw [Vector.toList_set, List.take_add_one, List.take_set,
    List.set_eq_of_length_le (by simp; omega)]
  simp [hi]

/-- **The compressor's running invariant between blocks.** `tabsOk` holds of the Huffman tables, no
exit has occurred, the bytes written so far are the ten-byte gzip header and a `BodyOk` stream
followed by `bits`, `crc` equals the running table-driven fold over the bytes read so far, and
`size` equals their count modulo `2 ^ 64`. -/
def GzipRunning (tabsOk : Prop) (bits : BitOut) (crc size : UInt64) (trace : List Event) : Prop :=
  tabsOk ∧ NoExit trace ∧
  ∃ body deflateBytes,
    writes trace = gzipHeaderBytes ++ deflateBytes ∧
    BodyOk 0 body (reads trace) ∧
    bitsOf deflateBytes ++ numBits bits.bits.toNat bits.count.toNat =
      body.flatMap (Written.bits false) ∧
    bits.bits.toNat < 2 ^ bits.count.toNat ∧
    crc.toNat = (crcFold 0xFFFFFFFF (reads trace)).toNat ∧
    size.toNat = (reads trace).length % 2 ^ 64

/-- **The trace invariant of `gzip`.** When `done` is `false`, `GzipRunning` holds; when `done` is
`true`, the trace has ended and meets `GzipTraceOk`. -/
def GzipStateOk (done : Bool) (tabsOk : Prop) (bits : BitOut) (crc size : UInt64)
    (trace : List Event) : Prop :=
  if done then GzipTraceOk trace else GzipRunning tabsOk bits crc size trace

theorem gzipRunning_init {tabsOk : Prop} (ht : tabsOk) {events : List Event}
    (hp : PureEvents events gzipHeaderBytes []) :
    GzipRunning tabsOk ⟨0, 0, by decide⟩ 0xFFFFFFFF 0 events := by
  refine ⟨ht, hp.1, [], [], by simpa using hp.2.1, ?_, by simp [bitsOf, numBits], by decide, ?_, ?_⟩
  · simp [hp.2.2, BodyOk]
  · simp [hp.2.2, crcFold]
  · simp [hp.2.2]

private theorem running_add_block {body : List Written}
    {input deflateBytes chunk deflateChunk : List UInt8}
    {bits bits' : BitOut} {b : Written}
    (hbody : BodyOk 0 body input)
    (hdef : bitsOf deflateBytes ++ numBits bits.bits.toNat bits.count.toNat =
      body.flatMap (Written.bits false))
    (hb : bits.bits.toNat < 2 ^ bits.count.toNat)
    (hval : BlockValid chunk bits'.count.toNat b)
    (happ : BitAppends ⟨true, [], 0, bits.bits.toNat, bits.count.toNat⟩ 81920 (b.bits false)
      ⟨true, deflateChunk.map UInt8.toNat, deflateChunk.length, bits'.bits.toNat,
        bits'.count.toNat⟩) :
    BodyOk 0 (body ++ [b]) (input ++ chunk) ∧
    bitsOf (deflateBytes ++ deflateChunk) ++ numBits bits'.bits.toNat bits'.count.toNat =
      (body ++ [b]).flatMap (Written.bits false) ∧
    bits'.bits.toNat < 2 ^ bits'.count.toNat := by
  obtain ⟨hb', hstr⟩ := BitAppends.stream_eq happ hb
  have hlen := congrArg List.length hdef
  simp only [List.length_append, length_bitsOf, length_numBits] at hlen
  have hsmall := bits.small
  have hcnt : bits.count.toNat = (body.flatMap (Written.bits false)).length % 8 := by omega
  have hcnt' : bits'.count.toNat = (0 + (body.flatMap (Written.bits false)).length +
      (b.bits false).length) % 8 := by
    have := happ.2.1
    dsimp only at this
    rw [this, hcnt, Nat.mod_add_mod, Nat.zero_add]
  refine ⟨BodyOk.append hbody hcnt' hval, ?_, hb'⟩
  have hbo : bitsOf (deflateBytes ++ deflateChunk) = bitsOf deflateBytes ++ bitsOf deflateChunk := by
    simp [bitsOf]
  rw [hbo, List.append_assoc, hstr, ← List.append_assoc, hdef,
    List.flatMap_append, List.flatMap_singleton]

theorem gzipRunning_step {tabsOk : Prop} {bits bits' : BitOut}
    {crc crc' size size' : UInt64} {trace events : List Event}
    {chunk deflateChunk : List UInt8} {b : Written}
    (hr : GzipRunning tabsOk bits crc size trace)
    (hp : PureEvents events deflateChunk chunk)
    (hcrc : crc'.toNat = (crcFold crc chunk).toNat)
    (hsize : size'.toNat = (size.toNat + chunk.length) % 2 ^ 64)
    (hval : BlockValid chunk bits'.count.toNat b)
    (happ : BitAppends ⟨true, [], 0, bits.bits.toNat, bits.count.toNat⟩ 81920 (b.bits false)
      ⟨true, deflateChunk.map UInt8.toNat, deflateChunk.length, bits'.bits.toNat,
        bits'.count.toNat⟩) :
    GzipRunning tabsOk bits' crc' size' (trace ++ events) := by
  obtain ⟨ht, hno, body, deflateBytes, hw, hbody, hdef, hb, hfold, hsz⟩ := hr
  obtain ⟨hbody', hdef', hb'⟩ := running_add_block hbody hdef hb hval happ
  have hcrcEq : crc = crcFold 0xFFFFFFFF (reads trace) := UInt64.toNat_inj.mp hfold
  refine ⟨ht, noExit_append.mpr ⟨hno, hp.1⟩, body ++ [b], deflateBytes ++ deflateChunk,
    ?_, ?_, ?_, hb', ?_, ?_⟩
  · simp [writes_append, hw, hp.2.1, List.append_assoc]
  · simpa [reads_append, hp.2.2] using hbody'
  · exact hdef'
  · simp only [reads_append, hp.2.2, crcFold_append, ← hcrcEq]
    exact hcrc
  · simp only [reads_append, hp.2.2, List.length_append, hsize, hsz, Nat.mod_add_mod]

theorem gzipRunning_step_empty {tabsOk : Prop} {bits : BitOut}
    {crc size : UInt64} {trace events : List Event}
    (hr : GzipRunning tabsOk bits crc size trace)
    (hp : PureEvents events [] []) :
    GzipRunning tabsOk bits crc size (trace ++ events) := by
  obtain ⟨ht, hno, body, deflateBytes, hw, hbody, hdef, hb, hfold, hsz⟩ := hr
  refine ⟨ht, noExit_append.mpr ⟨hno, hp.1⟩, body, deflateBytes, ?_, ?_, hdef, hb, ?_, ?_⟩
  · simp [writes_append, hw, hp.2.1]
  · simpa [reads_append, hp.2.2] using hbody
  · simpa [reads_append, hp.2.2] using hfold
  · simpa [reads_append, hp.2.2] using hsz

theorem gzipRunning_finish {tabsOk : Prop} {bits : BitOut}
    {crc size : UInt64} {trace events : List Event}
    {finBytes : List UInt8}
    (hr : GzipRunning tabsOk bits crc size trace)
    (hex : ExitEvents events finBytes [])
    (hfinApp : BitAppends ⟨true, [], 0, bits.bits.toNat, bits.count.toNat⟩ 81920
      (fixedBlockBits true [] ++ List.replicate ((8 - (bits.count.toNat + 10) % 8) % 8) false ++
        numBits ((crc.toNat ^^^ 4294967295) % 2 ^ 32) 32 ++ numBits (size.toNat % 2 ^ 32) 32)
      ⟨true, finBytes.map UInt8.toNat, finBytes.length, 0, 0⟩) :
    GzipTraceOk (trace ++ events) := by
  obtain ⟨-, hno, body, deflateBytes, hw, hbody, hdef, hb, hfold, hsz⟩ := hr
  have hstr := (BitAppends.stream_eq (o' := ⟨0, 0, by decide⟩) (by simpa using hfinApp) hb).2
  have hcrcEq : crc = crcFold 0xFFFFFFFF (reads trace) := UInt64.toNat_inj.mp hfold
  have hcrc32 : (crc.toNat ^^^ 4294967295) % 2 ^ 32 = Spec.crc32 (reads trace) := by
    rw [hcrcEq]
    exact crc32_of_crcFold (reads trace)
  have hsz32 : size.toNat % 2 ^ 32 = (reads trace).length % 2 ^ 32 := by
    rw [hsz]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩
  have hfinBits : bitsOf finBytes =
      numBits bits.bits.toNat bits.count.toNat ++ fixedBlockBits true [] ++
        List.replicate ((8 - (bits.count.toNat + 10) % 8) % 8) false ++
        numBits (Spec.crc32 (reads trace)) 32 ++
        numBits ((reads trace).length % 2 ^ 32) 32 := by
    simpa [numBits, hcrc32, hsz32, List.append_assoc] using hstr
  have hm := member_of_gzipStream (pad := (8 - (bits.count.toNat + 10) % 8) % 8)
    (by omega) hbody hdef hfinBits
  have hw' : writes (trace ++ events) = gzipHeaderBytes ++ deflateBytes ++ finBytes := by
    simp [writes_append, hw, hex.2.2.1, List.append_assoc]
  have hr' : reads (trace ++ events) = reads trace := by
    simp [reads_append, hex.2.2.2]
  have hnoAfter : ∀ before e after,
      trace ++ events = before ++ e :: after → e.call.name = .syscall 60 → after = [] := by
    intro before e after heq hcall
    rcases List.append_eq_append_iff.mp heq with ⟨s, -, heveq⟩ | ⟨s, hteq, heveq⟩
    · exact hex.1 s e after heveq hcall
    · cases s with
      | nil =>
        simp only [List.nil_append] at heveq
        exact hex.1 [] e after heveq.symm hcall
      | cons y s' =>
        simp only [List.cons_append, List.cons.injEq] at heveq
        have hmem : e ∈ trace := by rw [hteq, heveq.1]; simp
        exact absurd hcall (hno e hmem)
  have hev : Trace.Eventually (Trace.Calls (.syscall 60)) (trace ++ events) := by
    obtain ⟨e, he, hcall⟩ := hex.2.1
    exact ⟨e, List.mem_append_right trace he, hcall⟩
  refine ⟨hnoAfter, fun _ => ?_, [], [], ?_⟩
  · simpa [hw', hr'] using hm
  · simpa [hw', hr'] using hm.2.2

theorem gzipTraceOk_of_running {tabsOk : Prop} {bits : BitOut} {crc size : UInt64}
    {trace : List Event} (hr : GzipRunning tabsOk bits crc size trace) :
    GzipTraceOk trace := by
  obtain ⟨-, hno, body, deflateBytes, hw, hbody, hdef, -, -, -⟩ := hr
  refine ⟨fun before e after heq hcall => ?_, fun hev => ?_, ?_⟩
  · have hmem : e ∈ trace := by rw [heq]; simp
    exact absurd hcall (hno e hmem)
  · obtain ⟨e, he, hcall⟩ := hev
    exact absurd hcall (hno e he)
  · obtain ⟨moreOut, hgun⟩ := running_can_complete hbody hdef
    exact ⟨[], moreOut, by simpa [hw] using hgun⟩

end Millipede.Examples.Deflate