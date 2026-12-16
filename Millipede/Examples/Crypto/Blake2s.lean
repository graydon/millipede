module

public import Millipede.Meta
public import Millipede.Examples.Crypto.CtA
public import Millipede.Examples.Crypto.Rfc7693
import Millipede.Examples.Crypto.AeadFacts

/-!
# BLAKE2s

This module computes BLAKE2s, the hash of RFC 7693 with 32-bit words, in constant-time mode. A
word is held in a `UInt64` below `2^32`, as in ChaCha20 of `Examples/Crypto/CtA.lean`, whose rotation
`rotl32` it calls. The functions are generic over a label of secrecy, so one hash serves public
data, such as a transcript, and secret data, such as a key.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Blake2s

open Millipede Millipede.Examples.Ct

variable {ℓ : Secrecy}

/-- The longest message the hash takes from a slice, the largest datagram of UDP. -/
public abbrev maxLen : Nat := 65536

/-- The bytes of WireGuard's MAC, a hash cut to its first 16 bytes. -/
public abbrev macLen : Nat := 16

/-- The bytes of a block, which the compression function takes as sixteen words. -/
public abbrev blockLen : Nat := 64

/-- The bytes of a full hash, the eight words of the state, and of the longest key. -/
public abbrev hashLen : Nat := 32

/-- The bytes of the head of a message, room for a key's block and a block of the message. -/
public abbrev headCap : Nat := 128

/-- The most blocks of a message: a head and `maxLen` bytes of data, with one to spare. -/
public abbrev maxBlocks : Nat := 1027

/-- The rounds of the compression function, one per row of the message schedule. -/
public abbrev roundCount : Nat := 10

/-- The entries of the message schedule, a row of sixteen word indices per round. -/
public abbrev schedLen : Nat := 160

/-- The words of section 2.6's initialisation vector, which `Rfc7693.iv` lists. -/
public abbrev iv0 : UInt64 := 0x6A09E667
@[inherit_doc iv0] public abbrev iv1 : UInt64 := 0xBB67AE85
@[inherit_doc iv0] public abbrev iv2 : UInt64 := 0x3C6EF372
@[inherit_doc iv0] public abbrev iv3 : UInt64 := 0xA54FF53A
@[inherit_doc iv0] public abbrev iv4 : UInt64 := 0x510E527F
@[inherit_doc iv0] public abbrev iv5 : UInt64 := 0x9B05688C
@[inherit_doc iv0] public abbrev iv6 : UInt64 := 0x1F83D9AB
@[inherit_doc iv0] public abbrev iv7 : UInt64 := 0x5BE0CD19

/-- The first word of the parameter block of section 2.5 without its key and output lengths:
fanout 1 and depth 1, the sequential mode. The key's length goes in at bit 8 and the output's at
bit 0. -/
public abbrev seqParam : UInt64 := 0x01010000

/-- The parameter word of a hash of 32 bytes without a key. -/
public abbrev hashParam : UInt64 := 0x01010020

/-- The parameter word of a MAC of 16 bytes under a key of 32 bytes. -/
public abbrev macParam : UInt64 := 0x01012010

/-- The bits of a word that BLAKE2s computes in, 32 of the `UInt64` that holds it. -/
public abbrev wordMask : UInt64 := 0xffffffff

/-- The rotations of G, right by R1 to R4 of section 2.1, 16, 12, 8 and 7 bits, written as
rotations left by 32 less, which `rotl32` makes. -/
public abbrev rotL1 : UInt64 := 16
@[inherit_doc rotL1] public abbrev rotL2 : UInt64 := 20
@[inherit_doc rotL1] public abbrev rotL3 : UInt64 := 24
@[inherit_doc rotL1] public abbrev rotL4 : UInt64 := 25

/-- A byte masked to its low four bits is below 16, the obligation of an index into a block. -/
@[grind .] public theorem toNat_and_15_lt (x : UInt8) : (x &&& 15).toNat < 16 :=
  Nat.lt_of_le_of_lt (UInt8.toNat_and x 15 ▸ Nat.and_le_right) (by decide)

/-- The message schedule of RFC 7693, row after row, computed at elaboration. -/
mp table sigmaTab : Arr UInt8 schedLen :=
  Arr.ofFn fun i => (Rfc7693.sched (i / 16) (i % 16)).toUInt8

/-! ## Words as numbers -/

open Rfc8439 (word add rotl)

/-- A rotation right by `n` bits is a rotation left by `32 - n`. -/
public theorem rotr_eq (x n : Nat) (h : n ≤ 32) : Rfc7693.rotr x n = rotl x (32 - n) := by
  rw [Rfc7693.rotr, rotl, Nat.sub_sub_self h, Nat.add_comm]

/-! ## The compression function -/

set_option mp.autoProve false in
-- The mixing function G on the words `a`, `b`, `c` and `d` of `v` with the message words `x` and
-- `y`, which reads the four words, computes, and writes them back in that order.
mp def mix (v : &mut Arr (Labeled ℓ UInt64) 16) (a b c d : usize) (x y : Labeled ℓ UInt64)
    requires a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16
    ensures Words (nats v) → Words (nats v') ∧ nats v' = Rfc7693.mix (nats v) a b c d x y :
    Unit := do
  let mut va := v[a]
  let mut vb := v[b]
  let mut vc := v[c]
  let mut vd := v[d]
  va := (((va +% vb) &&& wordMask) +% x) &&& wordMask
  vd := rotl32 (vd ^^^ va) rotL1
  vc := (vc +% vd) &&& wordMask
  vb := rotl32 (vb ^^^ vc) rotL2
  va := (((va +% vb) &&& wordMask) +% y) &&& wordMask
  vd := rotl32 (vd ^^^ va) rotL3
  vc := (vc +% vd) &&& wordMask
  vb := rotl32 (vb ^^^ vc) rotL4
  v[a] := va
  v[b] := vb
  v[c] := vc
  v[d] := vd

mp prove mix by
  intro v a b c d x y
  vcgen [mix]
  -- each word read as a number of the list, each masked sum as `add`, and each rotation through
  -- the contract of `rotl32`, a rotation right by `n` being one left by `32 - n`
  all_goals try simp only [mix.Pre, mix.Post, rotl32.Pre, rotl32.Post, toNat_add_mask,
    UInt64.toNat_xor, toNat_getElem, nats_set] at *
  all_goals try decide
  all_goals first
    | (simp_all; done)
    | (intro hw; have := word_lt hw
       grind [Rfc7693.mix, rotr_eq, add_lt, xor_lt, Words.set])

/-- Every entry of the message schedule is a word index below 16, so it reads back from its
byte. -/
public theorem sched_bytes : ∀ r < 10, ∀ k < 16,
    ((Rfc7693.sched ((r * 16 + k) / 16) ((r * 16 + k) % 16)).toUInt8 &&& 15).toNat =
      Rfc7693.sched r k := by
  decide

/-- The entry `k` of row `r` of the table, masked as `round` masks it, is the specification's. -/
public theorem sigmaTab_entry (r k : Nat) (hr : r < 10) (hk : k < 16) (h : r * 16 + k < 160) :
    (sigmaTab[r * 16 + k] &&& 15).toNat = Rfc7693.sched r k := by
  rw [sigmaTab.get _ h]; exact sched_bytes r hr k hk

/-- The first entry of row `r`, where the index has no `+ 0`. -/
public theorem sigmaTab_entry0 (r : Nat) (hr : r < 10) (h : r * 16 < 160) :
    (sigmaTab[r * 16] &&& 15).toNat = Rfc7693.sched r 0 :=
  sigmaTab_entry r 0 hr (by decide) h

set_option mp.autoProve false in
-- Round `r` of the compression of the block `m` into the working vector `v`, which reads the
-- message words in the order of row `r` of the schedule `sig`.
mp def round (v : &mut Arr (Labeled ℓ UInt64) 16) (m : &Arr (Labeled ℓ UInt64) 16)
    (sig : &Arr UInt8 schedLen) (r : usize) requires r < roundCount
    ensures sig = sigmaTab → Words (nats v) →
      Words (nats v') ∧ nats v' = Rfc7693.round (nats m) r (nats v) : Unit := do
  let s := r * 16
  mix (&mut v) 0 4 8 12 m[(sig[s] &&& 15).toUsize] m[(sig[s + 1] &&& 15).toUsize]
  mix (&mut v) 1 5 9 13 m[(sig[s + 2] &&& 15).toUsize] m[(sig[s + 3] &&& 15).toUsize]
  mix (&mut v) 2 6 10 14 m[(sig[s + 4] &&& 15).toUsize] m[(sig[s + 5] &&& 15).toUsize]
  mix (&mut v) 3 7 11 15 m[(sig[s + 6] &&& 15).toUsize] m[(sig[s + 7] &&& 15).toUsize]
  mix (&mut v) 0 5 10 15 m[(sig[s + 8] &&& 15).toUsize] m[(sig[s + 9] &&& 15).toUsize]
  mix (&mut v) 1 6 11 12 m[(sig[s + 10] &&& 15).toUsize] m[(sig[s + 11] &&& 15).toUsize]
  mix (&mut v) 2 7 8 13 m[(sig[s + 12] &&& 15).toUsize] m[(sig[s + 13] &&& 15).toUsize]
  mix (&mut v) 3 4 9 14 m[(sig[s + 14] &&& 15).toUsize] m[(sig[s + 15] &&& 15).toUsize]

mp prove round by
  mp_vcgen
  -- the eight calls are the eight steps of the round, each word index read from the table
  mp_case post =>
    intro hsig hw
    subst hsig
    simp only [round.Pre, mix.Post, toNat_getElem] at *
    simp (disch := omega) only [sigmaTab_entry0, sigmaTab_entry] at *
    simp only [Rfc7693.round]
    grind
  -- each index into the block is masked below 16, and the rest is arithmetic on `r`
  all_goals first
    | exact toNat_and_15_lt _
    | (rename_i h; exact absurd (toNat_and_15_lt _) h)
    | (simp_all [mix.Pre, round.Pre, Scalar.toNat, Scalar.bound, sizeMax]; try omega)

/-- An array whose every word is the exclusive or of the word of `h` and the two words of `v` at
its index and eight above holds the numbers the compression function gives. -/
public theorem nats_xor_halves {h' h : Vector UInt64 8} {v : Vector UInt64 16}
    (H : ∀ j (hj : j < 8), h'[j] = h[j] ^^^ v[j] ^^^ v[j + 8]) :
    nats h' = (List.range 8).map fun i => word (nats h) i ^^^ word (nats v) i ^^^
      word (nats v) (i + 8) := by
  apply List.ext_getElem (by simp [nats])
  intro j h1 h2
  simp only [nats, List.length_map, Vector.length_toList] at h1
  rw [List.getElem_map, List.getElem_range, ← toNat_getElem h j h1, ← toNat_getElem v j (by omega),
    ← toNat_getElem v (j + 8) (by omega), ← UInt64.toNat_xor, ← UInt64.toNat_xor, ← H j h1]
  simp [nats]

/-- A word added by exclusive or to words of 32 bits keeps them words. -/
public theorem Words.xor_halves (h v : List Nat) (hh : Words h) (hv : Words v) :
    Words ((List.range 8).map fun i => word h i ^^^ word v i ^^^ word v (i + 8)) := by
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact xor_lt (xor_lt (word_lt hh i) (word_lt hv i)) (word_lt hv (i + 8))

/-- The numbers of an array of eight words, one by one. -/
public theorem nats_eight (h : Vector UInt64 8) :
    nats h = [h[0].toNat, h[1].toNat, h[2].toNat, h[3].toNat, h[4].toNat, h[5].toNat, h[6].toNat,
      h[7].toNat] := by
  apply List.ext_getElem (by simp [nats])
  intro j h1 _
  simp only [nats, List.length_map, Vector.length_toList] at h1
  simp only [nats, List.getElem_map, Vector.getElem_toList]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega

/-- The low word of a count is the count modulo `2^32`. -/
public theorem toNat_and_mask32 (t : UInt64) : (t &&& 4294967295).toNat = t.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (4294967295 : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The high word of a count is the count over `2^32`, a word since the count has 64 bits. -/
public theorem toNat_shift32 (t : UInt64) : (t >>> 32).toNat = t.toNat / 2 ^ 32 % 2 ^ 32 := by
  have := t.toNat_lt
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.mod_eq_of_lt (a := t.toNat / 2 ^ 32) (by omega)]

/-- The working vector that `compress` lays out holds the numbers of RFC 7693's, with the word 14
given. -/
public theorem nats_init (h : Vector UInt64 8) (t w14 : UInt64) :
    nats (#v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], 1779033703, 3144134277, 1013904242,
      2773480762, 1359893119 ^^^ t &&& 4294967295, (2600822924 : UInt64) ^^^ t >>> 32, w14,
      1541459225] : Vector UInt64 16) =
    nats h ++ [word Rfc7693.iv 0, word Rfc7693.iv 1, word Rfc7693.iv 2, word Rfc7693.iv 3,
      word Rfc7693.iv 4 ^^^ (t.toNat % 2 ^ 32), word Rfc7693.iv 5 ^^^ (t.toNat / 2 ^ 32 % 2 ^ 32),
      w14.toNat, word Rfc7693.iv 7] := by
  rw [nats_eight h]
  simp only [nats, Vector.toList_mk, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, UInt64.toNat_xor, toNat_and_mask32, toNat_shift32]
  rfl

/-- The working vector of the last block. -/
public theorem nats_init_last (h : Vector UInt64 8) (t : UInt64) :
    nats (#v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], 1779033703, 3144134277, 1013904242,
      2773480762, 1359893119 ^^^ t &&& 4294967295, (2600822924 : UInt64) ^^^ t >>> 32,
      3766232660, 1541459225] : Vector UInt64 16) =
    Rfc7693.initVec (nats h) t.toNat true := by
  rw [nats_init]; rfl

/-- The working vector of a block before the last. -/
public theorem nats_init_more (h : Vector UInt64 8) (t : UInt64) :
    nats (#v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], 1779033703, 3144134277, 1013904242,
      2773480762, 1359893119 ^^^ t &&& 4294967295, (2600822924 : UInt64) ^^^ t >>> 32, 528734635,
      1541459225] : Vector UInt64 16) =
    Rfc7693.initVec (nats h) t.toNat false := by
  rw [nats_init]; rfl

/-- A loop over `0...<n` runs `n` times. -/
public theorem range_length (n : Nat) : ({ lo := 0, hi := n } : Range usize).toList.length = n := by
  simp [Range.toList]

/-- The working vector of words of 32 bits is words of 32 bits. -/
public theorem Words.initVec {h : List Nat} (hh : Words h) (t : Nat) (last : Bool) :
    Words (Rfc7693.initVec h t last) := by
  have hiv : ∀ k, word Rfc7693.iv k < 2 ^ 32 := word_lt (by unfold Words; decide)
  intro x hx
  simp only [Rfc7693.initVec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh x hx
  all_goals first
    | exact hiv _
    | exact xor_lt (hiv _) (Nat.mod_lt _ (by decide))
    | (split <;> first | exact hiv _ | exact xor_lt (hiv _) (by decide))

set_option mp.autoProve false in
-- The compression function F of the state `h` with the block `m`, after `t` bytes in all, the
-- last block when `last` holds.
mp def compress (h : &mut Arr (Labeled ℓ UInt64) 8) (m : &Arr (Labeled ℓ UInt64) 16)
    (sig : &Arr UInt8 schedLen) (t : UInt64) (last : Bool)
    ensures sig = sigmaTab → Words (nats h) →
      Words (nats h') ∧ nats h' = Rfc7693.compress (nats h) (nats m) t last : Unit := do
  -- the state, the initialisation vector, the count of bytes and the flag of the last block
  let mut v : Arr (Labeled ℓ UInt64) 16 := #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
    iv0, iv1, iv2, iv3, iv4 ^^^ (t &&& wordMask), iv5 ^^^ (t >>> 32),
    if last then iv6 ^^^ wordMask else iv6, iv7]
  for r in 0...<roundCount invariant pref _ => sig = sigmaTab → Words (nats v) →
      Words (nats v') ∧ nats v' = Rfc7693.rounds (nats m) pref.length (nats v) do
    round (&mut v) (&m) (&sig) r
  for i in 0...<8 invariant pref _ =>
      ∀ j (hj : j < 8), h'[j] = if j < pref.length then h[j] ^^^ v[j] ^^^ v[j + 8] else h[j] do
    h[i] := h[i] ^^^ v[i] ^^^ v[i + 8]

mp prove compress by
  mp_vcgen
  -- the rounds start from the working vector, and the state is unchanged before the second loop
  mp_case loop_entry.r => exact ⟨‹_›, rfl⟩
  mp_case loop_entry.i => simp
  -- a round's number is the loop's counter
  mp_case pre =>
    simp only [round.Pre]; have := Range.split_usize ‹_ = _ ++ _ :: _›; omega
  -- one round more
  mp_case loop_step.r =>
    intro hs hw
    obtain ⟨hr, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    obtain ⟨hw', he⟩ := ‹sig = sigmaTab → _ → _ ∧ _› hs hw
    obtain ⟨hb, hb'⟩ := ‹round.Post _ _ _ _ _ _› hs hw'
    refine ⟨hb, ?_⟩
    rw [hb', he, hr, List.length_append, List.length_singleton]
    rfl
  -- one word of the state more
  mp_case loop_step.i =>
    intro j hj
    obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    have := hinv j hj
    have := hinv _ ‹_ < 8›
    simp only [Vector.getElem_set, List.length_append, List.length_singleton]
    grind
  -- the state after both loops is the specification's
  mp_case loop_exit =>
    subst_vars
    intro hs hw
    have hr := ‹sig = sigmaTab → _ → _ ∧ _›
    simp only [range_length, nats_init_last, nats_init_more] at hr hinv
    obtain ⟨hwv, hev⟩ := hr hs (Words.initVec hw _ _)
    have H : ∀ j (hj : j < 8), h'[j] = h[j] ^^^ v'[j] ^^^ v'[j + 8] := fun j hj => by
      simpa [hj] using hinv j hj
    rw [nats_xor_halves H]
    refine ⟨Words.xor_halves _ _ hw hwv, ?_⟩
    rw [hev]
    simp only [Rfc7693.compress]
    -- the branch on `last` leaves its value as a hypothesis
    all_goals cases last <;> simp_all
  -- the counter is below its bound, and a shift below 64
  all_goals exfalso
  all_goals first
    | omega
    | (have := Range.split_usize hsplit
       try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
       omega)
    | simp_all

/-- Four bytes packed little-endian into a word stand for their number. -/
private theorem toNat_pack4 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24)).toNat =
      Rfc8439.leNum [b0.toNat, b1.toNat, b2.toNat, b3.toNat] := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mul_comm b1.toNat (2 ^ 8), Nat.or_comm b0.toNat, ← Nat.two_pow_add_eq_or_of_lt h0]
  rw [Nat.mul_comm b2.toNat (2 ^ 16), Nat.or_comm (2 ^ 8 * b1.toNat + b0.toNat),
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  rw [Nat.mul_comm b3.toNat (2 ^ 24),
    Nat.or_comm (2 ^ 16 * b2.toNat + (2 ^ 8 * b1.toNat + b0.toNat)),
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  simp only [Rfc8439.leNum, List.foldr_cons, List.foldr_nil]
  omega

/-- Each word of `leWords` over a list whose length is a multiple of four is the little-endian
number of its four bytes. -/
private theorem leWords_getElem (l : List Nat) (n j : Nat) (hl : l.length = 4 * n)
    (hj : j < (Rfc8439.leWords l).length) :
    (Rfc8439.leWords l)[j] =
      Rfc8439.leNum [l.getD (4 * j) 0, l.getD (4 * j + 1) 0, l.getD (4 * j + 2) 0,
        l.getD (4 * j + 3) 0] := by
  induction n generalizing l j with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this; simp [Rfc8439.leWords] at hj
  | succ n ih =>
    match l, hl with
    | b0 :: b1 :: b2 :: b3 :: rest, h =>
      have hrest : rest.length = 4 * n := by simp at h; omega
      cases j with
      | zero => rfl
      | succ j =>
        simp only [Rfc8439.leWords, List.getElem_cons_succ] at hj ⊢
        rw [ih rest j hrest (by simpa [Rfc8439.leWords] using hj)]
        simp [Nat.mul_add, Nat.add_assoc]

/-- Any of the 64 bytes of a block padded to 64 bytes reads as the message, and zero past the end. -/
private theorem getD_pad64 (d : List Nat) {k : Nat} (hk : k < 64) :
    ((d.take 64) ++ List.replicate (64 - (d.take 64).length) 0).getD k 0 = d.getD k 0 := by
  by_cases h : k < (d.take 64).length
  · rw [Rfc8439.getD_append_left h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    split <;> first | rfl | omega
  · rw [Rfc8439.getD_append_right (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.length_take] at h ⊢
    rw [List.getElem?_eq_none (by omega)]
    split <;> rfl

/-- Sixteen words whose values are the padded words of `msg` from `off` are words below `2^32` and
equal `leWords` of the padded 64-byte block. -/
private theorem nats_loadBlock (m : Vector UInt64 16) (msg : List Nat) (off : Nat)
    (hm : ∀ x ∈ msg, x < 256)
    (H : ∀ j (hj : j < 16), m[j].toNat = Rfc8439.padWord msg (off + 4 * j)) :
    Words (nats m) ∧ nats m = Rfc8439.leWords (((msg.drop off).take 64) ++
      List.replicate (64 - ((msg.drop off).take 64).length) 0) := by
  have hpad : ∀ j (hj : j < 16), m[j].toNat < 2 ^ 32 := fun j hj => by
    rw [H j hj]; exact Rfc8439.padWord_lt msg hm _
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold nats at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    simp only [Vector.getElem_toList]
    exact hpad j (by simpa using hj)
  · let blk := ((msg.drop off).take 64) ++ List.replicate (64 - ((msg.drop off).take 64).length) 0
    have hblk : blk.length = 64 := by simp [blk]; omega
    have hlen : (Rfc8439.leWords blk).length = 16 := by
      rw [Rfc8439.length_leWords, hblk]
    apply List.ext_getElem (by rw [nats, List.length_map, Vector.length_toList, hlen])
    intro j hj1 hj2
    have hj16 : j < 16 := by simpa [nats] using hj1
    have hgetm : (nats m)[j] = m[j].toNat := by simp [nats]
    change j < (Rfc8439.leWords blk).length at hj2
    rw [hgetm, H j hj16, leWords_getElem blk 16 j hblk hj2]
    have hg : ∀ r < 4, blk.getD (4 * j + r) 0 = msg.getD (off + 4 * j + r) 0 := fun r hr => by
      dsimp only [blk]
      rw [getD_pad64 _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, Nat.add_assoc]
    have h0 : blk.getD (4 * j) 0 = msg.getD (off + 4 * j) 0 := by
      simpa using hg 0 (by decide)
    simp only [Rfc8439.padWord, h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]

/-- The parameter word of `blake2s` fits in 32 bits and equals the RFC's XORed parameter word. -/
private theorem blake2s_param_eq (kk nn : Nat) (hk : kk ≤ 32) (hn : nn ≤ 32) :
    (seqParam ||| (kk.toUInt64 <<< 8) ||| nn.toUInt64).toNat =
      0x01010000 ^^^ (kk * 256) ^^^ nn ∧
    (seqParam ||| (kk.toUInt64 <<< 8) ||| nn.toUInt64).toNat < 2 ^ 32 := by
  have hk8 : (kk.toUInt64 <<< 8).toNat = kk * 256 := by
    simp [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.shiftLeft_eq]; omega
  have hn' : nn.toUInt64.toNat = nn := by simp [UInt64.toNat_ofNat']; omega
  simp only [seqParam, UInt64.toNat_or, hk8, hn', UInt64.reduceToNat]
  have hor : 16842752 ||| kk * 256 ||| nn = 16842752 ^^^ (kk * 256) ^^^ nn := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_xor]
    have ht1 : ∀ k < 14, (16842752 : Nat).testBit k = false := by decide
    have ht2 : ∀ k, k < 8 → (kk * 256).testBit k = false := fun k hklt => by
      rw [show kk * 256 = kk <<< 8 from (Nat.shiftLeft_eq _ 8).symm,
        Nat.testBit_shiftLeft]
      simp [show ¬(8 ≤ k) by omega]
    have ht2' : ∀ k, 14 ≤ k → (kk * 256).testBit k = false := fun k hkge =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega)
        (Nat.pow_le_pow_right (by decide) hkge))
    have ht3 : ∀ k, 6 ≤ k → nn.testBit k = false := fun k hkge =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega)
        (Nat.pow_le_pow_right (by decide) hkge))
    by_cases h6 : i < 6
    · simp [ht1 i (by omega), ht2 i (by omega)]
    · by_cases h14 : i < 14
      · simp [ht1 i h14, ht3 i (by omega)]
      · simp [ht2' i (by omega), ht3 i (by omega)]
  rw [hor]
  refine ⟨rfl, ?_⟩
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (by decide) (by omega)) (by omega)

/-- The initial state from the parameter word of `blake2s` is `Rfc7693.initState`. -/
private theorem initState_param (kk nn : Nat) (hk : kk ≤ 32) (hn : nn ≤ 32) :
    (word Rfc7693.iv 0 ^^^ (seqParam ||| (kk.toUInt64 <<< 8) ||| nn.toUInt64).toNat) ::
      Rfc7693.iv.drop 1 = Rfc7693.initState kk nn := by
  rw [(blake2s_param_eq kk nn hk hn).1]
  simp only [Rfc7693.initState, Nat.xor_assoc]

/-- The initial state array written by `hashInto` matches `iv` with `param` XORed into word 0. -/
private theorem nats_hash_init (h : Vector UInt64 8) (param : UInt64) :
    nats ((((((((h.set 0 (iv0 ^^^ param)).set 1 iv1).set 2 iv2).set 3 iv3).set 4 iv4).set
      5 iv5).set 6 iv6).set 7 iv7) =
    (word Rfc7693.iv 0 ^^^ param.toNat) :: Rfc7693.iv.drop 1 := by
  simp only [nats_set]
  rw [nats_eight h]
  simp only [List.set_cons_zero, List.set_cons_succ, UInt64.toNat_xor]
  rfl

-- The byte at position `p` of the message that is `head` followed by `tail`, or zero past its end.
set_option mp.autoProve false in
mp def msgByte (head : &[Labeled ℓ UInt8]) (tail : &[Labeled ℓ UInt8]) (p : usize)
    ensures result = ((head.toList ++ tail.toList).map UInt8.toNat).getD p 0 :
      Labeled ℓ UInt8 :=
  if p < head.len then head[p] else if p - head.len < tail.len then tail[p - head.len] else 0

mp prove msgByte by
  mp_vcgen
  mp_case post.then =>
    simp only [msgByte.Post, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_append_left (by omega : p < head.toList.length),
      List.getElem?_eq_getElem (by omega : p < head.toList.length)]
    simp only [← Slice.toList_toVector, Vector.getElem_toList]; simp
  mp_case post.else.then =>
    have hge : head.toList.length ≤ p := by simp [Scalar.toNat_usize] at *; omega
    have hlt : p - head.toList.length < tail.toList.length := by
      simp [Scalar.toNat_usize] at *; omega
    simp only [msgByte.Post, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_append_right hge, List.getElem?_eq_getElem hlt]
    simp only [← Slice.toList_toVector, Vector.getElem_toList]; simp
  mp_case post.else.else =>
    have hge : (head.toList ++ tail.toList).length ≤ p := by
      simp [Scalar.toNat_usize] at *; omega
    simp only [msgByte.Post, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none hge]
    rfl
  all_goals (simp_all [Scalar.toNat_usize]; try omega)

-- The sixteen little-endian words of the block of the message from byte `off`.
set_option mp.autoProve false in
mp def loadBlock (m : &mut Arr (Labeled ℓ UInt64) 16) (head : &[Labeled ℓ UInt8])
    (tail : &[Labeled ℓ UInt8]) (off : usize) requires off ≤ 2 ^ 20
    ensures Words (nats m') ∧
      nats m' = Rfc8439.leWords (((((head.toList ++ tail.toList).map UInt8.toNat).drop off).take 64) ++
        List.replicate (64 - ((((head.toList ++ tail.toList).map UInt8.toNat).drop off).take 64).length)
          0) : Unit := do
  for k in 0...<16 invariant pref _ => ∀ j (hj : j < 16), j < pref.length →
      m'[j].toNat = Rfc8439.padWord ((head.toList ++ tail.toList).map UInt8.toNat) (off + 4 * j) do
    let p := off + k * 4
    let b0 := msgByte head tail p
    let b1 := msgByte head tail (p + 1)
    let b2 := msgByte head tail (p + 2)
    let b3 := msgByte head tail (p + 3)
    m[k] := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)

mp prove loadBlock by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_exit =>
    simp only [loadBlock.Post, length_range_usize] at *
    exact nats_loadBlock _ _ off (fun x hx => let ⟨a, _, ha⟩ := List.mem_map.mp hx; ha ▸ a.toNat_lt)
      fun j hj => hinv j hj hj
  all_goals try (
    have := head.bounded
    have := tail.bounded
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [loadBlock.Pre, msgByte.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] <;>
      omega)
  obtain ⟨rfl, _⟩ := Range.split_usize hsplit
  intro j hj hl
  simp only [List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq] at hl
  rw [Vector.getElem_set]
  split
  · subst_vars
    simp only [msgByte.Post, Slice.toList_toVector] at *
    simp only [and_self, ↓reduceIte] at *
    rw [toNat_pack4, h_msgByte, h_msgByte_2, h_msgByte_3, h_msgByte_4]
    simp [Rfc8439.padWord, Nat.mul_comm, Nat.add_assoc]
    clear hinv h_msgByte h_msgByte_2 h_msgByte_3 h_msgByte_4
    simp_all only
  · exact hinv j hj (by omega)

/-- Two Booleans are equal when their truth conditions match. -/
private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

-- The state after BLAKE2s of the message that is `head` followed by `tail`, from the
-- initialisation vector with the parameter word `param` added into its first word. The output is
-- the state's words, and the caller cuts as many bytes from them as it asks.
set_option mp.autoProve false in
public mp def hashInto (param : UInt64) (head : &[Labeled ℓ UInt8]) (tail : &[Labeled ℓ UInt8])
    (h : &mut Arr (Labeled ℓ UInt64) 8) requires head.len ≤ headCap ∧ tail.len ≤ maxLen
    ensures param < 2 ^ 32 →
      let msg := (head.toList ++ tail.toList).map UInt8.toNat
      let h0 := (word Rfc7693.iv 0 ^^^ param) :: Rfc7693.iv.drop 1
      Words (nats h') ∧
      nats h' = Rfc7693.blocks msg.length (max 1 ((msg.length + 63) / 64)) 0 msg h0 : Unit := do
  h[0] := iv0 ^^^ param
  h[1] := iv1
  h[2] := iv2
  h[3] := iv3
  h[4] := iv4
  h[5] := iv5
  h[6] := iv6
  h[7] := iv7
  let sig := sigmaTab.make ()
  let n := head.len + tail.len
  let count : usize := if n == 0 then 1 else (n + blockLen - 1) / blockLen
  let mut m : Arr (Labeled ℓ UInt64) 16 := .replicate _ 0
  for j in 0...<min count maxBlocks invariant pref _ =>
      param < 2 ^ 32 →
      let msg := (head.toList ++ tail.toList).map UInt8.toNat
      let h0 := (word Rfc7693.iv 0 ^^^ param.toNat) :: Rfc7693.iv.drop 1
      let done := min pref.length count
      Words (nats h') ∧
      Rfc7693.blocks msg.length (count - done) (64 * done) (msg.drop (64 * done)) (nats h') =
        Rfc7693.blocks msg.length count 0 msg h0 do
    loadBlock (&mut m) head tail (j * blockLen)
    let last := j + 1 == count
    let t := if last then n else (j + 1) * blockLen
    compress (&mut h) (&m) (&sig) t.toUInt64 last

mp prove hashInto by
  mp_vcgen
  mp_case loop_entry =>
    have hp : param < 2 ^ 32 := ‹_›
    rw [nats_hash_init]
    simp only [List.length_nil]
    refine ⟨?_, rfl⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact xor_lt (by decide) hp
    · exact (by unfold Words; decide : Words (Rfc7693.iv.drop 1)) x hx
  mp_case loop_exit =>
    intro _
    have hp : param < 2 ^ 32 := ‹_›
    simp only [hashInto.Pre, Slice.len, length_range_usize] at *
    obtain ⟨hw, heq⟩ := hinv hp
    rw [Nat.min_eq_right (by omega), Nat.sub_self, Rfc7693.blocks] at heq
    refine ⟨hw, heq.trans ?_⟩
    simp only [List.length_map, List.length_append]
    congr 1
    by_cases h0 : head.toList.length + tail.toList.length = 0
    · simp_all
    · first | omega | (simp only [beq_iff_eq] at *; omega)
  all_goals try (
    have := head.bounded
    have := tail.bounded
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [hashInto.Pre, sigmaTab.make.Pre, loadBlock.Pre, compress.Pre,
      Range.toList, sizeMax, Slice.len, Scalar.toNat_usize, Scalar.bound_usize,
      beq_iff_eq, decide_eq_true_eq] <;>
    omega)
  all_goals
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    intro hp
    simp only [hashInto.Pre, decide_eq_true_eq, Slice.len, sigmaTab.make.Post, loadBlock.Post,
      compress.Post, Slice.toList_toVector, List.length_append, List.length_singleton] at *
    obtain ⟨hw_cur, hinv_eq⟩ := hinv hp
    first
      | (simp only [length_range_usize] at *
         rw [Nat.min_eq_right]; rotate_left; omega
         rw [Nat.min_eq_right] at hinv_eq; rotate_left; omega
         exact ⟨hw_cur, hinv_eq⟩)
      | (obtain ⟨hw_m, hm_eq⟩ := h_loadBlock
         obtain ⟨hw_next, hcomp⟩ := h_compress h_make hw_cur
         refine ⟨hw_next, ?_⟩
         rw [Nat.min_eq_left (by omega)] at hinv_eq
         rw [Nat.min_eq_left (by omega)]
         have hsub : ∀ c, pref.length < c → c - pref.length = (c - (pref.length + 1)) + 1 :=
           fun _ _ => by omega
         conv =>
           rhs
           rw [← hinv_eq, hsub _ (by omega), Rfc7693.blocks, List.drop_drop,
             show 64 * pref.length + 64 = 64 * (pref.length + 1) by omega]
         rw [hcomp, hm_eq, Nat.mul_comm pref.length 64]
         simp only [and_self, ite_true] at *
         clear hinv hinv_eq hw_cur hw_m hw_next hm_eq hcomp hsplit h_make
         simp_all only
         congr 2
         · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
           · simp only [List.length_map, List.length_append]
             split <;> simp_all only [beq_iff_eq] <;>
               first | exact absurd trivial ‹¬ True› | omega
           · first | omega | (simp only [UInt64.size]; omega)
         · refine bool_eq_of_iff ?_
           simp only [beq_iff_eq] at *
           constructor <;> intro <;>
             first | exact trivial | exact absurd ‹false = true› (by decide) | omega)

-- The 32 bytes of the words of `h`, each little-endian.
set_option mp.autoProve false in
public mp def putHash (h : &Arr (Labeled ℓ UInt64) 8) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    ensures out'.toList.map UInt8.toNat = Rfc8439.serialize (nats h) : Unit := do
  for i in 0...<hashLen invariant pref _ => ∀ j (hj : j < 32), j < pref.length →
      out'[j].toNat = h[j / 4].toNat / 2 ^ (j % 4 * 8) % 256 do
    out[i] := ((h[i / 4] >>> ((i % 4).toUInt64 * 8)) &&& 255).toUInt8

mp prove putHash by
  mp_vcgen
  mp_case loop_entry => simp
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    intro j hj hl
    simp only [List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq] at hl
    rw [Vector.getElem_set]
    split
    · subst_vars
      have hsh : ((UInt64.ofNat (pref.length % 4) * 8).toNat) = pref.length % 4 * 8 := by
        simp [UInt64.toNat_mul]; omega
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
        UInt64.reduceToNat, hsh, Nat.mod_eq_of_lt (show pref.length % 4 * 8 < 64 by omega),
        Nat.shiftRight_eq_div_pow]
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [putHash.Post, length_range_usize] at *
    apply List.ext_getElem (by simp [Rfc8439.length_serialize, nats])
    intro j hj1 hj2
    have hj32 : j < 32 := by simpa using hj1
    have hget : (Rfc8439.serialize (nats h))[j] = (Rfc8439.serialize (nats h)).getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
    rw [List.getElem_map, Vector.getElem_toList, hinv j hj32 hj32, hget, Rfc8439.getD_serialize,
      show (nats h).getD (j / 4) 0 = word (nats h) (j / 4) from rfl,
      toNat_getElem h (j / 4) (by omega), show (256 : Nat) = 2 ^ 8 from rfl,
      ← Nat.pow_mul, Nat.mul_comm 8 (j % 4)]
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [UInt64.toNat_and, Lib.and_255_lt, Range.toList, sizeMax]
  all_goals omega

/-- Every byte of a zero-initialized 64-byte block has value zero. -/
private theorem rep64_getElem_toNat :
    ∀ k : Fin 64, (Vector.replicate 64 (0 : UInt8))[k.1].toNat = 0 := by
  decide

-- BLAKE2s of `data` with the key `key`, which may be empty, into `out`, whose length from 1 to 32
-- is the length of the hash. A key longer than 32 bytes, an output of another length or more
-- than `maxLen` bytes of data give `err`.
set_option mp.autoProve false in
public mp def blake2s (key : &[Labeled ℓ UInt8]) (data : &[Labeled ℓ UInt8])
    (out : &mut [Labeled ℓ UInt8])
    ensures (result = ok () → key.len ≤ hashLen ∧ 0 < out.len ∧ out.len ≤ hashLen ∧
        data.len ≤ maxLen ∧
        out'.toList.map UInt8.toNat =
          Rfc7693.blake2s (key.toList.map UInt8.toNat) (data.toList.map UInt8.toNat) out.len) ∧
      (result = err () → hashLen < key.len ∨ out.len = 0 ∨ hashLen < out.len ∨ maxLen < data.len) :
    Result Unit Unit := do
  if hashLen < key.len || out.len == 0 || hashLen < out.len || maxLen < data.len then
    return err ()
  let mut head : Arr (Labeled ℓ UInt8) blockLen := .replicate _ 0
  for i in 0...<min key.len hashLen invariant pref _ => ∀ j (hj : j < blockLen),
      head'[j].toNat = if j < min pref.length (min key.len hashLen) then key[j]!.toNat else 0 do
    head[i] := key[i]
  -- a key is padded to a block of its own
  let headLen : usize := if key.len == 0 then 0 else blockLen
  let mut h : Arr (Labeled ℓ UInt64) 8 := .replicate _ 0
  hashInto (seqParam ||| (key.len.toUInt64 <<< 8) ||| out.len.toUInt64) (&head[0...<headLen]) data
    (&mut h)
  let mut full : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  putHash (&h) (&mut full)
  for i in 0...<min out.len hashLen invariant pref _ => ∀ j (hj : j < out.len),
      j < min pref.length out.len → out'[j] = full[j]! do
    out[i] := full[i]
  return ok ()

mp prove blake2s by
  mp_vcgen
  mp_case loop_entry.i =>
    try intro j hj
    first
      | (try simp only [List.length_nil, Nat.zero_min] at *
         try intro hl
         exact absurd ‹_ < 0› (Nat.not_lt_zero _))
      | (try simp only [List.length_nil, Nat.zero_min, Nat.not_lt_zero, ↓reduceIte]
         refine rep64_getElem_toNat ⟨_, ?_⟩
         assumption)
  all_goals try (
    have := key.bounded; have := data.bounded; have := out.bounded
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [blake2s.Pre, sizeMax, decide_eq_true_eq, beq_iff_eq] <;> omega)
  mp_case loop_step.i =>
    obtain ⟨rfl, hsp⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, beq_iff_eq] at *
    first
      | (intro j hj hl
         first
           | (rw [show min ({ lo := 0, hi := 32 } : Range usize).toList.length
                    out.toList.length =
                  min pref.length out.toList.length by
                rw [length_range_usize]; omega] at hl
              exact hinv j hj hl)
            | (simp only [Nat.zero_add, List.length_append, List.length_singleton,
                 Vector.getElem_set] at hl ⊢
               split
               · subst_vars
                 rw [getElem!_pos _ _ (by omega)]
               · exact hinv j hj (by omega)))
      | (intro j hj
         first
           | (rw [show min ({ lo := 0, hi := 32 } : Range usize).toList.length
                    (min key.toList.length 32) =
                  min pref.length (min key.toList.length 32) by
                rw [length_range_usize]; omega]
              exact hinv j hj)
           | (simp only [Nat.zero_add, List.length_append, List.length_singleton,
                Vector.getElem_set]
              split
              · subst_vars
                rw [if_pos (by omega), getElem!_pos key _ (by omega)]
                try rfl
              · rw [hinv j hj]
                split <;> split <;> first | rfl | omega))
  mp_case loop_exit =>
    simp only [blake2s.Post, Slice.len, hashInto.Post, putHash.Post,
      Slice.toList_toVector, length_range_usize, decide_eq_true_eq, beq_iff_eq] at *
    refine ⟨fun _ => ?_, fun h => nomatch h⟩
    have hklen : key.toList.length ≤ 32 := by omega
    have houtpos : 0 < out.toList.length := by omega
    have houtlen : out.toList.length ≤ 32 := by omega
    have hdlen : data.toList.length ≤ 65536 := by omega
    refine ⟨hklen, houtpos, houtlen, hdlen, ?_⟩
    have hout_eq : out'.toList.map UInt8.toNat =
        (Rfc8439.serialize (nats ‹Vector UInt64 8›)).take out.toList.length := by
      rw [← h_putHash]
      apply List.ext_getElem
        (by simp only [List.length_map, Vector.length_toList, List.length_take]; omega)
      intro j hj1 _
      simp only [List.length_map, Vector.length_toList] at hj1
      rw [List.getElem_map, Vector.getElem_toList,
        hinv j hj1 (by rw [Nat.min_eq_right houtlen]; exact hj1),
        List.getElem_take, List.getElem_map, getElem!_pos _ j (by omega)]
      try rfl
    have hparam := blake2s_param_eq key.toList.length out.toList.length hklen houtlen
    obtain ⟨-, hhash⟩ := h_hashInto hparam.2
    rw [hout_eq, hhash, initState_param _ _ hklen houtlen, List.map_append]
    first
      | ( have hke : key.toList.length = 0 := by omega
          clear hinv hout_eq hhash h_putHash h_hashInto hparam
          simp_all only [Nat.sub_zero, and_self, ite_true,
            show (True ∧ 0 = 64) = False by decide, ite_false, List.take_zero,
            List.map_nil, List.nil_append]
          unfold Rfc7693.blake2s
          simp only [List.length_map, hke, ↓reduceIte] )
      | ( have hke : key.toList.length ≠ 0 := by omega
          have hinv1 := ‹∀ (j : Nat) (hj : j < 64),
            head'[j].toNat = if j < min 32 (min key.toList.length 32) then key[j]!.toNat else 0›
          have hhead : head'.toList.map UInt8.toNat =
              key.toList.map UInt8.toNat ++ List.replicate (64 - key.toList.length) 0 := by
            apply List.ext_getElem
              (by simp only [List.length_map, Vector.length_toList, List.length_append,
                List.length_replicate]; omega)
            intro j hj1 _
            have hj64 : j < 64 := by simpa using hj1
            rw [List.getElem_map, Vector.getElem_toList, hinv1 j hj64,
              Nat.min_eq_right (by omega), Nat.min_eq_left hklen]
            by_cases hjk : j < key.toList.length
            · rw [if_pos hjk, List.getElem_append_left (by simp only [List.length_map]; omega),
                List.getElem_map, getElem!_pos key j hjk]
              try rfl
            · rw [if_neg hjk, List.getElem_append_right (by simp only [List.length_map]; omega),
                List.getElem_replicate]
              try rfl
          clear hinv hinv1 hout_eq hhash h_putHash h_hashInto hparam
          simp_all only [Nat.sub_zero, and_self, ite_true]
          unfold Rfc7693.blake2s
          simp only [List.length_map, hke, ↓reduceIte] )
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try (
    have := key.bounded; have := data.bounded; have := out.bounded
    simp_all [blake2s.Post, Slice.len, hashInto.Pre, putHash.Pre, sizeMax] <;> omega)
  all_goals (refine ⟨fun h => nomatch h, fun _ => ?_⟩; simp_all [Bool.or_eq_true]; omega)

-- The hash of WireGuard: BLAKE2s of `data` without a key, 32 bytes into `out`.
set_option mp.autoProve false in
public mp def hash (data : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires data.len ≤ maxLen
    ensures out'.toList.map UInt8.toNat = Rfc7693.hash (data.toList.map UInt8.toNat) : Unit := do
  let none : Arr UInt8 1 := #v[0]
  let mut h : Arr (Labeled ℓ UInt64) 8 := .replicate _ 0
  hashInto hashParam (&none[0...<0]) data (&mut h)
  putHash (&h) (&mut out)

mp prove hash by
  mp_vcgen
  all_goals try (
    have := data.bounded
    simp_all [hash.Pre, hashInto.Pre, putHash.Pre, Slice.len, sizeMax] <;> omega)
  mp_case post =>
    simp only [hash.Post, hashInto.Post, putHash.Post, Slice.toList_toVector] at *
    obtain ⟨hw, hhash⟩ := h_hashInto (by decide)
    have htake : ∀ v : Vector UInt8 32,
        v.toList.map UInt8.toNat = (v.toList.map UInt8.toNat).take 32 :=
      fun v => (List.take_of_length_le (by simp only [List.length_map, Vector.length_toList,
        Nat.le_refl])).symm
    rw [htake _, h_putHash, hhash]
    clear h_pre hw hhash h_putHash h_hashInto htake
    simp_all
    have hinit : word Rfc7693.iv 0 ^^^ 16842784 = word Rfc7693.iv 0 ^^^ 16842752 ^^^ 32 := by
      decide
    simp [Rfc7693.hash, Rfc7693.blake2s, Rfc7693.initState, hinit]

-- The step of a transcript hash: `h` becomes the hash of `h` followed by `data`.
set_option mp.autoProve false in
public mp def mixHash (h : &mut Arr (Labeled ℓ UInt8) hashLen) (data : &[Labeled ℓ UInt8])
    requires data.len ≤ maxLen
    ensures h'.toList.map UInt8.toNat =
      Rfc7693.hash ((h.toList ++ data.toList).map UInt8.toNat) : Unit := do
  let mut st : Arr (Labeled ℓ UInt64) 8 := .replicate _ 0
  hashInto hashParam (&h[0...<hashLen]) data (&mut st)
  putHash (&st) (&mut h)

mp prove mixHash by
  mp_vcgen
  all_goals try (
    have := data.bounded
    simp_all [mixHash.Pre, hashInto.Pre, putHash.Pre, Slice.len, sizeMax] <;> omega)
  mp_case post =>
    simp only [mixHash.Post, hashInto.Post, putHash.Post, Slice.toList_toVector] at *
    obtain ⟨hw, hhash⟩ := h_hashInto (by decide)
    have htake : ∀ v : Vector UInt8 32,
        v.toList.map UInt8.toNat = (v.toList.map UInt8.toNat).take 32 :=
      fun v => (List.take_of_length_le (by simp only [List.length_map, Vector.length_toList,
        Nat.le_refl])).symm
    rw [htake _, h_putHash, hhash]
    clear h_pre hw hhash h_putHash h_hashInto htake
    simp_all
    have hinit : word Rfc7693.iv 0 ^^^ 16842784 = word Rfc7693.iv 0 ^^^ 16842752 ^^^ 32 := by
      decide
    simp [Rfc7693.hash, Rfc7693.blake2s, Rfc7693.initState, hinit]

-- The MAC of WireGuard: BLAKE2s of `data` with the key `key` of 32 bytes, 16 bytes into `out`.
set_option mp.autoProve false in
public mp def mac (key : &Arr (Labeled ℓ UInt8) hashLen) (data : &[Labeled ℓ UInt8])
    (out : &mut Arr (Labeled ℓ UInt8) macLen) requires data.len ≤ maxLen
    ensures out'.toList.map UInt8.toNat =
      Rfc7693.mac (key.toList.map UInt8.toNat) (data.toList.map UInt8.toNat) : Unit := do
  let mut head : Arr (Labeled ℓ UInt8) blockLen := .replicate _ 0
  for i in 0...<hashLen invariant pref _ => ∀ j (hj : j < blockLen),
      head'[j].toNat = if j < hashLen ∧ j < pref.length then key[j]!.toNat else 0 do
    head[i] := key[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := .replicate _ 0
  -- the key is padded to a block of its own
  hashInto macParam (&head[0...<blockLen]) data (&mut st)
  let mut full : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  putHash (&st) (&mut full)
  for i in 0...<macLen invariant pref _ => ∀ j (hj : j < macLen),
      j < pref.length → out'[j] = full[j]! do
    out[i] := full[i]

mp prove mac by
  mp_vcgen
  mp_case loop_entry.i =>
    try intro j hj
    first
      | (simp_all; done)
      | (try simp
         exact rep64_getElem_toNat ⟨_, ‹_ < 64›⟩)
  all_goals try (
    have := data.bounded
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [mac.Pre, Slice.len, sizeMax] <;> omega)
  mp_case loop_step.i =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    first
      | (intro j hj hl
         simp only [List.length_append, List.length_singleton, Vector.getElem_set] at hl ⊢
         split
         · subst_vars
           rw [getElem!_pos _ _ (by omega)]
         · exact hinv j hj (by omega))
      | (intro j hj
         simp only [List.length_append, List.length_singleton, Vector.getElem_set]
         split
         · subst_vars
           rw [if_pos ⟨by omega, by omega⟩, getElem!_pos key _ (by omega)]
           try rfl
         · rw [hinv j hj]
           simp only [show (j < 32 ∧ j < pref.length + 1) ↔ (j < 32 ∧ j < pref.length) from
             ⟨fun ⟨h1, _⟩ => ⟨h1, by omega⟩, fun ⟨h1, _⟩ => ⟨h1, by omega⟩⟩])
  mp_case loop_exit.i =>
    simp only [mac.Post, hashInto.Post, putHash.Post, Slice.toList_toVector,
      length_range_usize, Nat.sub_zero, and_self, ite_true] at *
    have hout : out'.toList.map UInt8.toNat =
        (Rfc8439.serialize (nats ‹Vector UInt64 8›)).take 16 := by
      rw [← h_putHash]
      apply List.ext_getElem (by simp)
      intro j hj1 _
      have hj16 : j < 16 := by simpa using hj1
      rw [List.getElem_map, Vector.getElem_toList, hinv j hj16 hj16, List.getElem_take,
        List.getElem_map, getElem!_pos _ j (by omega)]
      try rfl
    have hinv1 := ‹∀ (j : Nat) (hj : j < 64),
      head'[j].toNat = if j < 32 then key[j]!.toNat else 0›
    have hhead : head'.toList.map UInt8.toNat =
        key.toList.map UInt8.toNat ++ List.replicate 32 0 := by
      apply List.ext_getElem (by simp)
      intro j hj1 _
      have hj64 : j < 64 := by simpa using hj1
      rw [List.getElem_map, Vector.getElem_toList, hinv1 j hj64]
      by_cases hj32 : j < 32
      · rw [if_pos hj32, List.getElem_append_left (by simp; omega), List.getElem_map,
          getElem!_pos key j (by omega)]
        try rfl
      · rw [if_neg hj32, List.getElem_append_right (by simp; omega), List.getElem_replicate]
        try simp
    have hinit : word Rfc7693.iv 0 ^^^ (macParam : UInt64).toNat =
        word Rfc7693.iv 0 ^^^ 16842752 ^^^ 8192 ^^^ 16 := by
      decide
    obtain ⟨hw, hhash⟩ := h_hashInto (by decide)
    rw [hout, hhash, List.map_append]
    clear hw hhash hout h_putHash h_hashInto hinv hinv1
    simp_all only []
    simp [Rfc7693.mac, Rfc7693.blake2s, Rfc7693.initState]
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals (have := data.bounded; simp_all [mac.Pre, hashInto.Pre, putHash.Pre, Slice.len,
    sizeMax] <;> omega)

end Millipede.Examples.Blake2s

mp unit
