module

public import Millipede.Meta
public import Millipede.Examples.CtA
public import Millipede.Examples.Rfc7693

/-!
# BLAKE2s

This module computes BLAKE2s, the hash of RFC 7693 with 32-bit words, in constant-time mode. A
word is held in a `UInt64` below `2^32`, as in ChaCha20 of `Examples/CtA.lean`, whose rotation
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
    | (simp_all [mix.Pre, round.Pre, roundCount, Scalar.toNat, Scalar.bound, sizeMax]; try omega)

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
      528734635 ^^^ 4294967295, 1541459225] : Vector UInt64 16) =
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
    simp only [round.Pre, roundCount]; have := Range.split_usize ‹_ = _ ++ _ :: _›; omega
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

-- The byte at position `p` of the message that is the first `headLen` bytes of `head` followed by
-- `tail`, or zero past its end.
mp def msgByte (head : &Arr (Labeled ℓ UInt8) headCap) (headLen : usize)
    (tail : &[Labeled ℓ UInt8]) (p : usize) requires headLen ≤ headCap : Labeled ℓ UInt8 :=
  if p < headLen then head[p] else if p - headLen < tail.len then tail[p - headLen] else 0

-- The sixteen little-endian words of the block of the message from byte `off`.
mp def loadBlock (m : &mut Arr (Labeled ℓ UInt64) 16) (head : &Arr (Labeled ℓ UInt8) headCap)
    (headLen : usize) (tail : &[Labeled ℓ UInt8]) (off : usize)
    requires headLen ≤ headCap ∧ off ≤ 2 ^ 20 : Unit := do
  for k in 0...<16 do
    let p := off + k * 4
    let b0 := msgByte (&head) headLen tail p
    let b1 := msgByte (&head) headLen tail (p + 1)
    let b2 := msgByte (&head) headLen tail (p + 2)
    let b3 := msgByte (&head) headLen tail (p + 3)
    m[k] := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)

-- The state after BLAKE2s of the message that is the first `headLen` bytes of `head` followed by
-- `tail`, from the initialisation vector with the parameter word `param` added into its first
-- word. The output is the state's words, and the caller cuts as many bytes from them as it asks.
set_option mp.autoProve false in
mp def hashInto (param : UInt64) (head : &Arr (Labeled ℓ UInt8) headCap) (headLen : usize)
    (tail : &[Labeled ℓ UInt8]) (h : &mut Arr (Labeled ℓ UInt64) 8)
    requires headLen ≤ headCap ∧ tail.len ≤ maxLen : Unit := do
  h[0] := iv0 ^^^ param
  h[1] := iv1
  h[2] := iv2
  h[3] := iv3
  h[4] := iv4
  h[5] := iv5
  h[6] := iv6
  h[7] := iv7
  let sig := sigmaTab.make ()
  let n := headLen + tail.len
  let count : usize := if n == 0 then 1 else (n + blockLen - 1) / blockLen
  let mut m : Arr (Labeled ℓ UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for j in 0...<min count maxBlocks invariant _ _ => True do
    loadBlock (&mut m) (&head) headLen tail (j * blockLen)
    let last := j + 1 == count
    let t := if last then n else (j + 1) * blockLen
    compress (&mut h) (&m) (&sig) t.toUInt64 last

mp prove hashInto by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  -- each block's offset is below the message's length plus a block, which bounds the counts
  all_goals simp_all [hashInto.Pre, hashInto.Post, sigmaTab.make.Pre, loadBlock.Pre, compress.Pre,
    Range.toList, sizeMax, maxLen, blockLen, headCap, maxBlocks, Slice.len]
  all_goals omega

-- The 32 bytes of the words of `h`, each little-endian.
set_option mp.autoProve false in
mp def putHash (h : &Arr (Labeled ℓ UInt64) 8) (out : &mut Arr (Labeled ℓ UInt8) hashLen) :
    Unit := do
  for i in 0...<hashLen invariant _ _ => True do
    out[i] := ((h[i / 4] >>> ((i % 4).toUInt64 * 8)) &&& 255).toUInt8

mp prove putHash by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  -- the byte cut from a word is below 256, and the shift below 64
  all_goals simp_all [putHash.Post, UInt64.toNat_and, Lib.and_255_lt, Range.toList, sizeMax]
  all_goals omega

/-- A block of zero bytes and another, the head of a message before it is filled. -/
mp table zeroHead : Arr UInt8 headCap := Arr.ofFn fun _ => 0

/-- A block of zero bytes, a message of HMAC before it is filled. -/
mp table zeroBlock : Arr UInt8 blockLen := Arr.ofFn fun _ => 0

/-- A hash of zero bytes, an output before it is filled. -/
mp table zeroHash : Arr UInt8 hashLen := Arr.ofFn fun _ => 0

-- BLAKE2s of `data` with the key `key`, which may be empty, into `out`, whose length from 1 to 32
-- is the length of the hash. A key longer than 32 bytes, an output of another length or more
-- than `maxLen` bytes of data give `err`.
mp def blake2s (key : &[Labeled ℓ UInt8]) (data : &[Labeled ℓ UInt8])
    (out : &mut [Labeled ℓ UInt8]) : Result Unit Unit := do
  if hashLen < key.len || out.len == 0 || hashLen < out.len || maxLen < data.len then
    return err ()
  let mut head : Arr (Labeled ℓ UInt8) headCap := zeroHead.make ()
  for i in 0...<min key.len hashLen do
    head[i] := key[i]
  -- a key is padded to a block of its own
  let headLen : usize := if key.len == 0 then 0 else blockLen
  let mut h : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto (seqParam ||| (key.len.toUInt64 <<< 8) ||| out.len.toUInt64) (&head) headLen data
    (&mut h)
  let mut full : Arr (Labeled ℓ UInt8) hashLen := zeroHash.make ()
  putHash (&h) (&mut full)
  for i in 0...<min out.len hashLen do
    out[i] := full[i]
  return ok ()

-- The hash of WireGuard: BLAKE2s of `data` without a key, 32 bytes into `out`.
mp def hash (data : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires data.len ≤ maxLen : Unit := do
  let head : Arr (Labeled ℓ UInt8) headCap := zeroHead.make ()
  let mut h : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto hashParam (&head) 0 data (&mut h)
  putHash (&h) (&mut out)

-- The step of a transcript hash: `h` becomes the hash of `h` followed by `data`.
mp def mixHash (h : &mut Arr (Labeled ℓ UInt8) hashLen) (data : &[Labeled ℓ UInt8])
    requires data.len ≤ maxLen : Unit := do
  let mut head : Arr (Labeled ℓ UInt8) headCap := zeroHead.make ()
  for i in 0...<hashLen do
    head[i] := h[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto hashParam (&head) hashLen data (&mut st)
  putHash (&st) (&mut h)

-- The MAC of WireGuard: BLAKE2s of `data` with the key `key` of 32 bytes, 16 bytes into `out`.
mp def mac (key : &Arr (Labeled ℓ UInt8) hashLen) (data : &[Labeled ℓ UInt8])
    (out : &mut Arr (Labeled ℓ UInt8) macLen) requires data.len ≤ maxLen : Unit := do
  let mut head : Arr (Labeled ℓ UInt8) headCap := zeroHead.make ()
  for i in 0...<hashLen do
    head[i] := key[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  -- the key is padded to a block of its own
  hashInto macParam (&head) blockLen data (&mut st)
  let mut full : Arr (Labeled ℓ UInt8) hashLen := zeroHash.make ()
  putHash (&st) (&mut full)
  for i in 0...<macLen do
    out[i] := full[i]

end Millipede.Examples.Blake2s

mp unit
