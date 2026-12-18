module

public import Millipede.Examples.Gzip.DeflateEncodeProof
public import Millipede.Lib.BitReader

/-!
# The bits the compressor's writes append

The compressor of `Deflate` writes bits through a sticky writer of bytes and a `BitOut` that holds
the bits not yet filling a byte, so the bits written so far are the bits of the bytes written,
each byte's lowest bit first, followed by the bits held. `BitState` is a view of the two as plain
numbers and lists, and `BitAppends` says that a run of writes appends a list of bits to that
stream: while the flag holds, the bytes written and the bits held afterwards are the ones before
followed by the bits, and a writer with room for the bytes the bits complete keeps its flag.

`BitAppends.put` turns the contract of `BitOut.put` into this form, and `BitAppends.trans`
composes two runs, so the contracts of the compressor's parts are each one `BitAppends`.
`numBits_reverseBits` says that a code reversed by `reverseBits` and sent lowest bit first is the
code sent from its most significant bit, as RFC 1951 sends a Huffman code.
-/

@[expose] public section

namespace Millipede.Examples.Deflate

open Millipede.Examples.Deflate.Spec Millipede.Lib Millipede.Lib.BitOut

/-! ## Bits of bytes -/

/-- The bits of bytes given as numbers, each byte's lowest bit first. -/
def bitsOfNats (bytes : List Nat) : List Bool := bytes.flatMap fun b => numBits b 8

theorem bitsOfNats_append (a b : List Nat) : bitsOfNats (a ++ b) = bitsOfNats a ++ bitsOfNats b := by
  simp [bitsOfNats]

theorem bitsOfNats_map (bytes : List UInt8) : bitsOfNats (bytes.map UInt8.toNat) = bitsOf bytes := by
  unfold bitsOfNats bitsOf
  rw [List.flatMap_map]
  congr 1
  funext b
  exact (byteBits_eq b).symm

theorem numBits_mod (v : Nat) : ∀ n, numBits (v % 2 ^ n) n = numBits v n := by
  intro n
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [numBits]
    rw [← ih (v / 2), ← ih (v % 2 ^ (n + 1) / 2)]
    congr 2
    · rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    · rw [Nat.pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- A number made of bits `b` below `2 ^ c` and then the number `x` has the bits of both. -/
theorem numBits_add_mul {b c x : Nat} (n : Nat) (hb : b < 2 ^ c) :
    numBits (b + 2 ^ c * x) (c + n) = numBits b c ++ numBits x n := by
  rw [numBits_add, ← numBits_mod (b + 2 ^ c * x) c, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb,
    Nat.zero_add]

/-- Bytes followed by bits held above them, as one number, have the bytes' bits and then the
bits held. -/
theorem numBits_leValue (b' c' : Nat) : ∀ bytes : List UInt8,
    numBits (leValue bytes + 2 ^ (8 * bytes.length) * b') (8 * bytes.length + c') =
      bitsOf bytes ++ numBits b' c' := by
  intro bytes
  induction bytes with
  | nil => simp [leValue, bitsOf]
  | cons a rest ih =>
    have ha := a.toNat_lt
    have hsplit : leValue (a :: rest) + 2 ^ (8 * (rest.length + 1)) * b' =
        a.toNat + 2 ^ 8 * (leValue rest + 2 ^ (8 * rest.length) * b') := by
      simp only [leValue, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_assoc]
      rw [show (2 : Nat) ^ 8 = 256 by rfl]
      rw [Nat.mul_left_comm 256 (2 ^ (8 * rest.length))]; omega
    rw [List.length_cons, hsplit, show 8 * (rest.length + 1) + c' = 8 + (8 * rest.length + c') by
      omega, numBits_add_mul _ (by omega), ih]
    simp [bitsOf, byteBits_eq]

/-! ## Appending bits -/

/-- A view of a bit writer as numbers: the writer's flag, the bytes it has written, its position,
and the bits a `BitOut` holds and their count. This is proof-only evidence. -/
structure BitState where
  /-- the writer's flag -/
  ok : Bool
  /-- the bytes written -/
  out : List Nat
  /-- the position of the next byte -/
  pos : Nat
  /-- the bits held, the first one lowest -/
  bits : Nat
  /-- how many bits are held -/
  count : Nat

/-- The bits written through a writer: the bytes' bits, then the bits held. -/
def BitState.stream (s : BitState) : List Bool := bitsOfNats s.out ++ numBits s.bits s.count

/-- A run of writes through a writer whose end is `wend` appends `bits`: when the bits held fit
their count before, they do after, and while the flag holds afterwards it held before and the
bytes and bits written are those before followed by `bits`; the count of bits held moves on by the
bits; and a writer with room for the bytes the bits complete keeps its flag and moves past them.
This is the contract of each of the compressor's parts. -/
def BitAppends (s : BitState) (wend : Nat) (bits : List Bool) (s' : BitState) : Prop :=
  (s.bits < 2 ^ s.count → s'.bits < 2 ^ s'.count ∧
    (s'.ok → s.ok ∧ ∃ more, s'.out = s.out ++ more ∧ s'.stream = s.stream ++ bits)) ∧
  s'.count = (s.count + bits.length) % 8 ∧
  (s.ok → s.pos + (s.count + bits.length) / 8 ≤ wend →
    s'.ok ∧ s'.pos = s.pos + (s.count + bits.length) / 8)

/-- The states and end of an append may be restated as equal ones. -/
theorem BitAppends.congr {s t s' t' : BitState} {wend wend' : Nat} {bits : List Bool}
    (h : BitAppends s wend bits s') (hs : s = t) (he : wend = wend') (hs' : s' = t') :
    BitAppends t wend' bits t' := hs ▸ he ▸ hs' ▸ h

theorem BitAppends.trans {s s₁ s₂ : BitState} {wend : Nat} {b₁ b₂ : List Bool}
    (h₁ : BitAppends s wend b₁ s₁) (h₂ : BitAppends s₁ wend b₂ s₂) :
    BitAppends s wend (b₁ ++ b₂) s₂ := by
  obtain ⟨e₁, c₁, r₁⟩ := h₁
  obtain ⟨e₂, c₂, r₂⟩ := h₂
  refine ⟨fun hs => ?_, ?_, fun hok hroom => ?_⟩
  · obtain ⟨hs₁, a₁⟩ := e₁ hs
    obtain ⟨hs₂, a₂⟩ := e₂ hs₁
    refine ⟨hs₂, fun hok₂ => ?_⟩
    obtain ⟨hok₁, more₂, ho₂, hst₂⟩ := a₂ hok₂
    obtain ⟨hok, more₁, ho₁, hst₁⟩ := a₁ hok₁
    exact ⟨hok, more₁ ++ more₂, by rw [ho₂, ho₁, List.append_assoc], by
      rw [hst₂, hst₁, List.append_assoc]⟩
  · rw [c₂, c₁, List.length_append]; omega
  · simp only [List.length_append] at hroom ⊢
    obtain ⟨hok₁, hpos₁⟩ := r₁ hok (by omega)
    obtain ⟨hok₂, hpos₂⟩ := r₂ hok₁ (by rw [c₁, hpos₁]; omega)
    exact ⟨hok₂, by rw [hpos₂, hpos₁, c₁]; omega⟩

/-- The contract of `BitOut.put` of the low `n` bits of `v` is an append of `numBits v n`. -/
theorem BitAppends.put {s s' : BitState} {wend v n : Nat}
    (hcount : s'.count = (s.count + n) % 8)
    (hval : s.bits < 2 ^ s.count → s'.bits < 2 ^ s'.count ∧
      (s'.ok → s.ok ∧ ∃ bytes : List UInt8, s'.out = s.out ++ bytes.map UInt8.toNat ∧
        bytes.length = (s.count + n) / 8 ∧
        leValue bytes + 2 ^ (8 * bytes.length) * s'.bits = s.bits + 2 ^ s.count * (v % 2 ^ n)))
    (hroom : s.ok → s.pos + (s.count + n) / 8 ≤ wend → s'.ok ∧ s'.pos = s.pos + (s.count + n) / 8) :
    BitAppends s wend (numBits v n) s' := by
  refine ⟨fun hs => ?_, by simpa using hcount, by simpa using hroom⟩
  obtain ⟨hs', hw⟩ := hval hs
  refine ⟨hs', fun hok => ?_⟩
  obtain ⟨hok, bytes, hout, hlen, hv⟩ := hw hok
  refine ⟨hok, _, hout, ?_⟩
  unfold BitState.stream
  rw [hout, bitsOfNats_append, bitsOfNats_map, List.append_assoc, ← numBits_leValue,
    show 8 * bytes.length + s'.count = s.count + n by omega, hv, numBits_add_mul _ hs,
    numBits_mod, List.append_assoc]

/-- The contract of `BitOut.flush` is an append of the zeros that pad the bits held to a byte. -/
theorem BitAppends.flush {s s' : BitState} {wend : Nat} (hc : s.count < 8)
    (hval : s.bits < 2 ^ s.count → (s'.ok → s.ok ∧ ∃ bytes : List UInt8,
      s'.out = s.out ++ bytes.map UInt8.toNat ∧ bytes.length = (s.count + 7) / 8 ∧
      leValue bytes = s.bits))
    (hbits : s'.bits = 0) (hcount : s'.count = 0)
    (hroom : s.ok → s.pos + (s.count + 7) / 8 ≤ wend →
      s'.ok ∧ s'.pos = s.pos + (s.count + 7) / 8) :
    BitAppends s wend (List.replicate ((8 - s.count) % 8) false) s' := by
  have hpad : s.count + (8 - s.count) % 8 = 8 * ((s.count + 7) / 8) := by omega
  refine ⟨fun hs => ⟨by simp [hbits, hcount], fun hok => ?_⟩, by simp [hcount]; omega,
    fun hok hr => ?_⟩
  · obtain ⟨hok, bytes, hout, hlen, hv⟩ := hval hs hok
    refine ⟨hok, _, hout, ?_⟩
    have hz : ∀ k, numBits 0 k = List.replicate k false := by
      intro k; induction k <;> simp_all [numBits, List.replicate_succ]
    have hb := numBits_leValue 0 0 bytes
    simp only [Nat.mul_zero, Nat.add_zero, numBits, List.append_nil] at hb
    unfold BitState.stream
    rw [hout, bitsOfNats_append, bitsOfNats_map, ← hb, hv, hbits, hcount, hlen, ← hpad,
      numBits_add, Nat.div_eq_of_lt hs, hz]
    simp [numBits]
  · have heq : (s.count + (8 - s.count) % 8) / 8 = (s.count + 7) / 8 := by omega
    simp only [List.length_replicate, heq] at hr ⊢
    exact hroom hok hr

/-! ## Codes sent from their last bit -/

/-- The low `n` bits of `c` in the reverse order. A Huffman code is sent from its most significant
bit, and the bit writer sends the lowest bit first. -/
def reverseBits : Nat → Nat → Nat
  | _, 0 => 0
  | c, n + 1 => (c % 2) * 2 ^ n + reverseBits (c / 2) n

theorem reverseBits_lt (c : Nat) : ∀ n, reverseBits c n < 2 ^ n := by
  intro n
  induction n generalizing c with
  | zero => simp [reverseBits]
  | succ n ih =>
    have := ih (c / 2); have : c % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [reverseBits, Nat.pow_succ]
    have : c % 2 * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

/-- A code reversed by `reverseBits` and sent lowest bit first is the code sent from its most
significant bit. -/
theorem numBits_reverseBits (c : Nat) : ∀ n, numBits (reverseBits c n) n = codeBits c n := by
  intro n
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hlt := reverseBits_lt (c / 2) n
    have : c % 2 < 2 := Nat.mod_lt _ (by omega)
    rw [reverseBits, Nat.add_comm, Nat.mul_comm, numBits_add_mul 1 hlt, ih]
    unfold codeBits
    simp only [numBits, List.reverse_cons]
    congr 2
    cases h : c % 2 == 1 <;> simp at h <;> simp <;> omega

/-! ## Distance symbols past 256 -/

/-- Above 256, every distance symbol's range starts one past a multiple of 128, so a distance's
symbol depends only on its distance less one divided by 128. -/
theorem slotOf_distBase_high {d : Nat} (h1 : 256 ≤ d) :
    slotOf distBase (d / 128 * 128 + 1) = slotOf distBase (d + 1) := by
  unfold slotOf
  congr 2
  apply List.filter_congr
  intro b hb
  simp only [distBase, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [decide_eq_decide] <;> omega

/-- The contract of `BitOut.put`, read as an append of the low `n` bits of `v`. -/
theorem BitAppends.ofPut {x : Millipede.Slice UInt8} {w : Millipede.Window 0 x.toList.length}
    {ok : Bool} {o : BitOut} {v n : UInt64} {u : Unit} {d' : Vector UInt8 x.toList.length}
    {w' : Millipede.Window w.lo w.hi} {ok' : Bool} {o' : BitOut}
    (h : BitOut.put.Post x w ok o v n u d' w' ok' o') :
    BitAppends ⟨ok, Millipede.written (x.toList.map UInt8.toNat) w.lo, w.lo, o.bits.toNat,
      o.count.toNat⟩ w.hi (numBits v.toNat n.toNat)
      ⟨ok', Millipede.written (d'.toList.map UInt8.toNat) w'.lo, w'.lo, o'.bits.toNat,
        o'.count.toNat⟩ := by
  obtain ⟨hcount, hval, hroom, -⟩ := h
  exact BitAppends.put hcount hval hroom

/-- A number below `2 ^ 64` as a word is itself. -/
theorem toNat_ofNat_small {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  exact UInt64.toNat_ofNat_of_lt' h

/-- A table entry of a base below `2 ^ 16` with its extra bits above bit 16 gives both back. -/
theorem entry_parts {base extra : Nat} (hb : base < 65536) (he : extra < 32) :
    (UInt64.ofNat (base + extra * 65536) % 65536).toNat = base ∧
      (UInt64.ofNat (base + extra * 65536) / 65536 % 32).toNat = extra := by
  have hx := toNat_ofNat_small (x := base + extra * 65536) (by omega)
  simp only [UInt64.toNat_mod, UInt64.toNat_div, hx, UInt64.reduceToNat]
  constructor <;> omega

/-- An empty write leaves the bit state as it was. -/
theorem BitAppends.refl {s : BitState} {wend : Nat} (hc : s.count < 8) :
    BitAppends s wend [] s := by
  refine ⟨fun hs => ⟨hs, fun hok => ⟨hok, [], by simp, by simp⟩⟩, by simp; omega,
    fun hok _ => ⟨hok, by simp; omega⟩⟩

/-- The contract of `BitOut.flush`, read as appending zeros to the next byte boundary. -/
theorem BitAppends.ofFlush {x : Millipede.Slice UInt8} {w : Millipede.Window 0 x.toList.length}
    {ok : Bool} {o : BitOut} {u : Unit} {d' : Vector UInt8 x.toList.length}
    {w' : Millipede.Window w.lo w.hi} {ok' : Bool} {o' : BitOut}
    (h : BitOut.flush.Post x w ok o u d' w' ok' o') :
    BitAppends ⟨ok, Millipede.written (x.toList.map UInt8.toNat) w.lo, w.lo, o.bits.toNat,
      o.count.toNat⟩ w.hi (List.replicate ((8 - o.count.toNat) % 8) false)
      ⟨ok', Millipede.written (d'.toList.map UInt8.toNat) w'.lo, w'.lo, o'.bits.toNat,
        o'.count.toNat⟩ := by
  obtain ⟨hval, hbits, hcount, hroom, -⟩ := h
  exact BitAppends.flush o.small hval hbits hcount hroom

/-- Writing whole bytes when no partial byte is held appends their bits. -/
theorem BitAppends.ofBytes {s s' : BitState} {wend : Nat} {bytes : List UInt8}
    (hb : s.bits = 0) (hc : s.count = 0) (hb' : s'.bits = 0) (hc' : s'.count = 0)
    (hout : s'.ok → s.ok ∧ s'.out = s.out ++ bytes.map UInt8.toNat)
    (hroom : s.ok → s.pos + bytes.length ≤ wend → s'.ok ∧ s'.pos = s.pos + bytes.length) :
    BitAppends s wend (bitsOf bytes) s' := by
  refine ⟨fun _ => ⟨by simp [hb', hc'], fun hok => ?_⟩, ?_, ?_⟩
  · obtain ⟨hok0, hw⟩ := hout hok
    refine ⟨hok0, bytes.map UInt8.toNat, hw, ?_⟩
    simp only [BitState.stream, hw, bitsOfNats_append, bitsOfNats_map, hb, hc, hb', hc', numBits,
      List.append_nil]
  · simp [hc, hc', length_bitsOf]
  · simpa [hc, length_bitsOf] using hroom

/-- A successful `BitAppends` from an empty byte list writes the bytes' bits after the held bits. -/
theorem BitAppends.stream_eq {o o' : BitOut} {wend pos : Nat} {bits : List Bool}
    {bytes : List UInt8}
    (h : BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ wend bits
      ⟨true, bytes.map UInt8.toNat, pos, o'.bits.toNat, o'.count.toNat⟩)
    (hb : o.bits.toNat < 2 ^ o.count.toNat) :
    o'.bits.toNat < 2 ^ o'.count.toNat ∧
      bitsOf bytes ++ numBits o'.bits.toNat o'.count.toNat =
        numBits o.bits.toNat o.count.toNat ++ bits := by
  obtain ⟨hval, -, -⟩ := h
  obtain ⟨hb', a⟩ := hval hb
  obtain ⟨-, -, -, hst⟩ := a rfl
  refine ⟨hb', ?_⟩
  simp only [BitState.stream] at hst
  rwa [bitsOfNats_map] at hst

/-- Complementing a 16-bit number with `65535` gives `65535 - n`. -/
theorem xor_65535 {n : Nat} (h : n < 65536) : n ^^^ 65535 = 65535 - n := by
  have h1 := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 16 n))
  simp [Nat.mod_eq_of_lt h] at h1
  exact h1

/-- Two little-endian bytes of a 16-bit number hold its 16 bits. -/
theorem bitsOf_u16 {n : Nat} (h : n < 65536) :
    bitsOf [(n % 256).toUInt8, (n / 256).toUInt8] = numBits n 16 := by
  have h0 : ((n % 256).toUInt8).toNat = n % 256 := by simp [Nat.toUInt8]
  have h1 : ((n / 256).toUInt8).toNat = n / 256 := by simp [Nat.toUInt8]; omega
  have heq : n % 256 + 2 ^ 8 * (n / 256) = n := by omega
  simp only [bitsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, byteBits_eq, h0, h1]
  rw [← numBits_add_mul 8 (by omega), heq]

/-- Two little-endian bytes of a 16-bit number, masked mod 256, hold its 16 bits. -/
theorem bitsOf_u16_mod {n : Nat} (h : n < 65536) :
    bitsOf [(n % 256).toUInt8, (n / 256 % 256).toUInt8] = numBits n 16 := by
  rw [show n / 256 % 256 = n / 256 by omega]
  exact bitsOf_u16 h

/-- Four little-endian bytes of a word hold its low 32 bits. -/
theorem bitsOf_u32 (n : Nat) :
    bitsOf [(n % 256).toUInt8, (n / 256 % 256).toUInt8, (n / 65536 % 256).toUInt8,
      (n / 16777216 % 256).toUInt8] = numBits (n % 2 ^ 32) 32 := by
  have h0 : ((n % 256).toUInt8).toNat = n % 256 := by simp [Nat.toUInt8]
  have h1 : ((n / 256 % 256).toUInt8).toNat = n / 256 % 256 := by simp [Nat.toUInt8]
  have h2 : ((n / 65536 % 256).toUInt8).toNat = n / 65536 % 256 := by simp [Nat.toUInt8]
  have h3 : ((n / 16777216 % 256).toUInt8).toNat = n / 16777216 % 256 := by simp [Nat.toUInt8]
  simp only [bitsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, byteBits_eq,
    h0, h1, h2, h3]
  rw [← numBits_add_mul 8 (by omega), ← numBits_add_mul 16 (by omega),
    ← numBits_add_mul 24 (by omega)]
  congr 1
  omega

theorem numBits_if_last_3 (last : Bool) :
    numBits (if last then 1 else 0) 3 = [last, false, false] := by
  cases last <;> rfl

theorem numBits_2_3 : numBits 2 3 = [false, true, false] := rfl

theorem numBits_3_3 : numBits 3 3 = [true, true, false] := rfl

theorem numBits_0_7 : numBits 0 7 = symbolBits fixedLit 256 := by decide +kernel

end Millipede.Examples.Deflate
