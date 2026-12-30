module

public import Millipede.Examples.Gzip.Inflate
public import Millipede.Examples.Lz4.Lz4Encode
public import Millipede.Examples.Gzip.DeflateWriteProof

/-!
# Deflate

`packBlock` compresses a block of at most 65535 bytes into one DEFLATE block, which `gzip` and
`inflate` read. It finds matches as the LZ4 compressor does: at each position it looks up the
last position with the same four-byte hash, takes a match there when the bytes agree and the
distance is at most 32768, and extends it up to 258 bytes with `matchLength`. It codes literals,
lengths and distances with the fixed Huffman codes of RFC 1951, so it writes no code tables, and
when the block comes out longer than the bytes themselves it writes them as a stored block
instead. `finishStream` ends the stream with an empty last block.

The compressor writes through a bit writer, a sticky writer of bytes and the bits that do not yet
fill a byte, which a program keeps between blocks, since a block need not end on a byte. Every
table the compressor reads is passed in `Tables`, which `tables` builds once, and an index into
one is reduced to its length, so any value of a table is safe and only the bytes written depend on
the tables being right.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-! ## The fixed codes -/

/-- Each literal and length symbol's fixed code as the bit writer sends it, with its length
above bit 16. -/
mp table fixedLitCodes : Arr UInt64 288 :=
  Arr.ofFn fun i => (reverseBits (fixedCode i) (fixedLength i) + fixedLength i * 65536).toUInt64

/-- Each distance code's fixed code of five bits as the bit writer sends it. -/
mp table fixedDistCodes : Arr UInt64 30 := Arr.ofFn fun i => (reverseBits i 5).toUInt64

/-- The length code, less 257, of each length from 0 to 258. -/
mp table lengthSlots : Arr UInt8 259 := Arr.ofFn fun i => (lenSlotFast i).toUInt8

/-- The distance code of each distance `d`, at `d - 1` when it is at most 256 and at
`256 + (d - 1) / 128` otherwise, since the codes above 256 change only at multiples of 128. -/
mp table distSlots : Arr UInt8 512 := Arr.ofFn fun i => (distSlotFast (distIdx i)).toUInt8

/-- The tables the compressor reads. This is data. -/
public structure Tables where
  /-- `fixedLitCodes` -/
  lit : Arr UInt64 288
  /-- `fixedDistCodes` -/
  dist : Arr UInt64 30
  /-- `lengthSlots` -/
  lenSlot : Arr UInt8 259
  /-- `distSlots` -/
  distSlot : Arr UInt8 512
  /-- `lengthCodes` -/
  lens : Arr UInt64 29
  /-- `distCodes` -/
  dists : Arr UInt64 30
  deriving Data

/-- The tables the compressor reads hold what `tables` puts in them, which the bits it writes
rely on. This is proof-only evidence, and each field is one table. -/
public structure TablesOk (t : Tables) : Prop where
  /-- the fixed literal and length codes -/
  lit : t.lit = fixedLitCodes
  /-- the fixed distance codes -/
  dist : t.dist = fixedDistCodes
  /-- the length symbols -/
  lenSlot : t.lenSlot = lengthSlots
  /-- the distance symbols -/
  distSlot : t.distSlot = distSlots
  /-- the bases and extra bits of the length symbols -/
  lens : t.lens = lengthCodes
  /-- the bases and extra bits of the distance symbols -/
  dists : t.dists = distCodes

set_option mp.autoProve false in
public mp def tables (t : &mut Tables) ensures TablesOk t' : Unit := do
  t.lens := lengthCodes.make ()
  t.lenSlot := lengthSlots.make ()
  t.lit := fixedLitCodes.make ()
  t.dist := fixedDistCodes.make ()
  t.distSlot := distSlots.make ()
  t.dists := distCodes.make ()

mp prove tables by
  mp_vcgen
  all_goals try exact trivial
  case
    post =>
    simp only [tables.Post, fixedLitCodes.make.Post, fixedDistCodes.make.Post,
      lengthSlots.make.Post, distSlots.make.Post, lengthCodes.make.Post, distCodes.make.Post] at *
    exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

public theorem lengthSlots_entry {len : Nat} (h1 : 3 ≤ len) (h2 : len ≤ 258) :
    lengthSlots[len].toNat % 29 = Spec.slotOf Spec.lengthBase len := by
  have := (Spec.slotOk_length h1 h2).lt
  rw [lengthSlots.get len (by omega)]
  show (lenSlotFast len).toUInt8.toNat % 29 = _
  simp only [lenSlotFast_eq h1 h2, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

public theorem distSlots_low {d : Nat} (h : d < 256) :
    distSlots[d].toNat % 30 = Spec.slotOf Spec.distBase (d + 1) := by
  have := (Spec.slotOk_dist (d := d + 1) (by omega) (by omega)).lt
  rw [distSlots.get d (by omega)]
  show (distSlotFast (distIdx d)).toUInt8.toNat % 30 = _
  rw [distSlotFast_idx (by omega : d < 512), distIdx]
  simp only [h, ↓reduceIte, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

public theorem distSlots_high {d : Nat} (h1 : 256 ≤ d) (h2 : d < 32768) :
    distSlots[256 + d / 128].toNat % 30 = Spec.slotOf Spec.distBase (d + 1) := by
  have := (Spec.slotOk_dist (d := d + 1) (by omega) (by omega)).lt
  rw [distSlots.get (256 + d / 128) (by omega)]
  show (distSlotFast (distIdx (256 + d / 128))).toUInt8.toNat % 30 = _
  rw [distSlotFast_idx (by omega : 256 + d / 128 < 512), distIdx]
  simp only [show ¬256 + d / 128 < 256 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
    slotOf_distBase_high h1, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

public theorem lengthCodes_entry {i : Nat} (h : i < 29) :
    (lengthCodes[i] % 65536).toNat = Spec.lengthBase.getD i 0 ∧
      (lengthCodes[i] / 65536 % 32).toNat = Spec.lengthExtra.getD i 0 := by
  have hb : ∀ i < 29, lengthBase.getD i 0 ≤ 258 ∧ lengthExtra.getD i 0 ≤ 5 := by decide
  have := hb i h
  rw [lengthCodes.get i h]
  exact entry_parts (by omega) (by omega)

public theorem distCodes_entry {i : Nat} (h : i < 30) :
    (distCodes[i] % 65536).toNat = Spec.distBase.getD i 0 ∧
      (distCodes[i] / 65536 % 32).toNat = Spec.distExtra.getD i 0 := by
  have hb : ∀ i < 30, distBase.getD i 0 ≤ 24577 ∧ distExtra.getD i 0 ≤ 13 := by decide
  have := hb i h
  rw [distCodes.get i h]
  exact entry_parts (by omega) (by omega)

public theorem numBits_fixedDistCodes {j : Nat} (h : j < 30) :
    Spec.numBits fixedDistCodes[j].toNat 5 = Spec.symbolBits Spec.fixedDist j := by
  have := reverseBits_lt j 5
  rw [fixedDistCodes.get j h]
  show Spec.numBits (UInt64.ofNat (reverseBits j 5)).toNat 5 = _
  rw [toNat_ofNat_small (by omega), numBits_reverseBits, Spec.symbolBits,
    Spec.codeOf_fixedDist (by omega), Spec.getD_fixedDist (by omega)]

/-! ## Codes -/

/-- The fixed code of each literal and length symbol, as `fixedLitCodes` holds it: the code
reversed in its low bits and its length above bit 16. -/
public theorem fixedLitCodes_entry {sym : Nat} (h : sym < 288) :
    (fixedLitCodes[sym] % 65536).toNat =
        reverseBits (Spec.fixedLitCode sym) (Spec.fixedLitLength sym) ∧
      (fixedLitCodes[sym] / 65536 % 32).toNat = Spec.fixedLitLength sym := by
  have hlen : fixedLength sym = Spec.fixedLitLength sym := by
    unfold fixedLength Spec.fixedLitLength
    repeat' split
    all_goals omega
  have hcode : fixedCode sym = Spec.fixedLitCode sym := rfl
  have hl := fixedLitLen_le9 sym
  have hr := reverseBits_lt (Spec.fixedLitCode sym) (Spec.fixedLitLength sym)
  have hr' : 2 ^ Spec.fixedLitLength sym ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hl
  rw [fixedLitCodes.get sym h]
  simp only [hlen, hcode]
  exact entry_parts (by omega) (by omega)

/-- The bits of the fixed code of a literal or length symbol, as `putSymbol` sends them. -/
public theorem numBits_fixedLitCodes {sym : Nat} (h : sym < 288) :
    Spec.numBits (fixedLitCodes[sym] % 65536).toNat (fixedLitCodes[sym] / 65536 % 32).toNat =
      Spec.symbolBits Spec.fixedLit sym := by
  rw [(fixedLitCodes_entry h).1, (fixedLitCodes_entry h).2, numBits_reverseBits, Spec.symbolBits,
    Spec.codeOf_fixedLit h, Spec.getD_fixedLit h]

private theorem putCopy_aux {tabs : Tables} {len dist j : Nat} {lc le dc dv : UInt64}
    (hb : 3 ≤ len ∧ len ≤ 258 ∧ 1 ≤ dist ∧ dist ≤ 32768 ∧ j < 30)
    (heq :
      lc = tabs.lens[(tabs.lenSlot[len]'(by omega)).toNat % 29]'(Nat.mod_lt _ (by decide)) ∧
        le =
          tabs.lit[257 + (tabs.lenSlot[len]'(by omega)).toNat % 29]'(by
              have := Nat.mod_lt (tabs.lenSlot[len]'(by omega)).toNat (by decide : 0 < 29)
              omega) ∧
        dc = tabs.dists[j]'hb.2.2.2.2 ∧
        dv = tabs.dist[j]'hb.2.2.2.2 ∧ (TablesOk tabs → j = Spec.slotOf Spec.distBase dist))
    (ht : TablesOk tabs) :
    Spec.numBits
        (((le % (65536 : UInt64)) + ((UInt64.ofNat len - lc % 65536) <<< (le / 65536 % 32))) +
            ((dv + ((UInt64.ofNat dist - dc % 65536) <<< 5)) <<<
              ((le / 65536 % 32) + (lc / 65536 % 32)))).toNat
        (((le / 65536 % 32 + lc / 65536 % 32 + 5 + dc / 65536 % 32)).toNat % 33) =
      Spec.tokenBits Spec.fixedLit Spec.fixedDist (.copy len dist) := by
  have hsl := Spec.slotOk_length hb.1 hb.2.1
  have hsd := Spec.slotOk_dist hb.2.2.1 hb.2.2.2.1
  have hi_eq : (tabs.lenSlot[len]'(by omega)).toNat % 29 = Spec.slotOf Spec.lengthBase len := by
    rw [ht.lenSlot]
    exact lengthSlots_entry hb.1 hb.2.1
  have hj_s := heq.2.2.2.2 ht
  have hlc :
    (lc % 65536).toNat = Spec.lengthBase.getD (Spec.slotOf Spec.lengthBase len) 0 ∧
      (lc / 65536 % 32).toNat = Spec.lengthExtra.getD (Spec.slotOf Spec.lengthBase len) 0 := by
    simpa only [heq.1, ht.lens, hi_eq] using lengthCodes_entry hsl.lt
  have hle :
    (le % 65536).toNat =
        reverseBits (Spec.fixedLitCode (257 + Spec.slotOf Spec.lengthBase len))
          (Spec.fixedLitLength (257 + Spec.slotOf Spec.lengthBase len)) ∧
      (le / 65536 % 32).toNat = Spec.fixedLitLength (257 + Spec.slotOf Spec.lengthBase len) := by
    have := hsl.lt
    simpa only [heq.2.1, ht.lit, hi_eq] using fixedLitCodes_entry (by omega)
  have hdc :
    (dc % 65536).toNat = Spec.distBase.getD (Spec.slotOf Spec.distBase dist) 0 ∧
      (dc / 65536 % 32).toNat = Spec.distExtra.getD (Spec.slotOf Spec.distBase dist) 0 := by
    simpa only [heq.2.2.1, ht.dists, hj_s] using distCodes_entry hsd.lt
  have hdv : dv = fixedDistCodes[Spec.slotOf Spec.distBase dist]'hsd.lt := by
    simp only [heq.2.2.2.1, ht.dist, hj_s]
  have hlx : (lc / 65536 % 32).toNat ≤ 5 := by simpa only [hlc.2] using lenExtra_le5 hsl.lt
  have hdx : (dc / 65536 % 32).toNat ≤ 13 := by simpa only [hdc.2] using distExtra_le13 hsd.lt
  have hln : (le / 65536 % 32).toNat ≤ 9 := by simpa only [hle.2] using fixedLitLen_le9 _
  have hlv_lt : (le % (65536 : UInt64)).toNat < 2 ^ (le / 65536 % 32).toNat := by
    simpa only [hle.1, hle.2] using reverseBits_lt _ _
  have hlen_sub : (UInt64.ofNat len - lc % 65536).toNat = len - (lc % 65536).toNat :=
    toNat_ofNat_sub (by omega) (by simpa only [hlc.1] using hsl.baseLe)
  have hlen_lt : (UInt64.ofNat len - lc % 65536).toNat < 2 ^ (lc / 65536 % 32).toNat := by
    simpa only [hlen_sub, hlc.1, hlc.2] using Nat.sub_lt_left_of_lt_add hsl.baseLe hsl.ltExtra
  have hdist_sub : (UInt64.ofNat dist - dc % 65536).toNat = dist - (dc % 65536).toNat :=
    toNat_ofNat_sub (by omega) (by simpa only [hdc.1] using hsd.baseLe)
  have hdist_lt : (UInt64.ofNat dist - dc % 65536).toNat < 2 ^ (dc / 65536 % 32).toNat := by
    simpa only [hdist_sub, hdc.1, hdc.2] using Nat.sub_lt_left_of_lt_add hsd.baseLe hsd.ltExtra
  have hdv_lt : dv.toNat < 2 ^ 5 := by
    have hr5 := reverseBits_lt (Spec.slotOf Spec.distBase dist) 5
    simpa only [hdv, fixedDistCodes.get _ hsd.lt,
      toNat_ofNat_small (x := reverseBits (Spec.slotOf Spec.distBase dist) 5) (by omega)] using hr5
  have hl := packPair_toNat rfl hlv_lt hlen_lt (by omega)
  have hd := packPair_toNat (n64 := 5) (n := 5) (by decide) hdv_lt hdist_lt (by omega)
  have hlx_u64 :
    (le / 65536 % 32 + lc / 65536 % 32).toNat =
      (le / 65536 % 32).toNat + (lc / 65536 % 32).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hall := packPair_toNat hlx_u64 hl.2 hd.2 (by omega)
  have hnb_toNat :
    (le / 65536 % 32 + lc / 65536 % 32 + 5 + dc / 65536 % 32).toNat =
      (le / 65536 % 32).toNat + (lc / 65536 % 32).toNat + (5 + (dc / 65536 % 32).toNat) := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hsym_lt : 257 + Spec.slotOf Spec.lengthBase len < 288 :=
    Nat.lt_trans (Nat.add_lt_add_left hsl.lt 257) (by decide)
  rw [Nat.mod_eq_of_lt (by omega), hall.1, hnb_toNat, numBits_add_mul _ hl.2, hl.1, hd.1, hlen_sub,
    hdist_sub, numBits_add_mul _ hlv_lt, numBits_add_mul _ hdv_lt, hle.1, hle.2,
    numBits_reverseBits, ← Spec.codeOf_fixedLit hsym_lt, ← Spec.getD_fixedLit hsym_lt, ←
    Spec.symbolBits, hlc.1, hlc.2, hdc.1, hdc.2, hdv, numBits_fixedDistCodes hsd.lt]
  simp only [Spec.tokenBits, List.append_assoc]

set_option mp.autoProve false in
-- The distance slot of `dist`.
private mp def distSlotOf (dSlot : &(Arr UInt8 512)) (dist : usize) requires
  1 ≤ dist ∧ dist ≤ 32768 ensures
  result < 30 ∧ (dSlot = distSlots → result = Spec.slotOf Spec.distBase dist) : usize := do
  let d := dist - 1
  if d < 256 then
    return dSlot[d].toUsize % 30
  else
    return dSlot[256 + d / 128].toUsize % 30

mp prove distSlotOf by
  mp_vcgen
  all_goals
    try
      (first
        | exact trivial
        | exact rfl
        | exact Nat.le_refl _)
  all_goals
    try (
        fail_if_success unfold distSlotOf.Post
        simp only [distSlotOf.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq,
          decide_eq_true_eq, Nat.not_lt] at *
        omega)
  case
    post.then =>
    simp only [distSlotOf.Post, distSlotOf.Pre, Scalar.toNat_usize, decide_eq_true_eq] at *
    exact
      ⟨Nat.mod_lt _ (by decide), fun h => by
        rw [h, distSlots_low (by omega), Nat.sub_add_cancel (by omega)]⟩
  case
    post.else =>
    simp only [distSlotOf.Post, distSlotOf.Pre, Scalar.toNat_usize, decide_eq_true_eq,
      Nat.not_lt] at *
    exact
      ⟨Nat.mod_lt _ (by decide), fun h => by
        rw [h, distSlots_high (by omega) (by omega), Nat.sub_add_cancel (by omega)]⟩

@[irreducible]
public def PutCopyPost (wEnd wEnd' : Nat) (t : Tables) (wOk wOk' : Bool)
    (wWritten wWritten' : List Nat) (wPos wPos' : Nat) (o o' : BitOut) (len dist : Nat) : Prop :=
  wEnd' = wEnd ∧
    (TablesOk t →
      BitAppends ⟨wOk, wWritten, wPos, o.bits.toNat, o.count.toNat⟩ wEnd
        (Spec.tokenBits Spec.fixedLit Spec.fixedDist (.copy len dist))
        ⟨wOk', wWritten', wPos', o'.bits.toNat, o'.count.toNat⟩)

set_option mp.autoProve false in
-- A copy of `len` bytes from `dist` bytes back.
private mp def putCopy (w : &mut StickyWriter UInt8) (o : &mut BitOut) (t : &Tables)
  (len dist : usize) requires 3 ≤ len ∧ len ≤ 258 ∧ 1 ≤ dist ∧ dist ≤ 32768 ensures
  PutCopyPost w.end w'.end t w.ok w'.ok w.written w'.written w.pos w'.pos o o' len dist : Unit := do
  let i := t.lenSlot[len].toUsize % 29
  let lc := t.lens[i]
  let le := t.lit[257 + i]
  let j := distSlotOf (&t.distSlot) dist
  let dc := t.dists[j]
  let ln := le / 65536 % 32
  let lBitsLen := ln +% (lc / 65536 % 32)
  let packed :=
    ((le % 65536) +% ((len.toUInt64 -% lc % 65536) <<< ln)) +%
      ((t.dist[j] +% ((dist.toUInt64 -% dc % 65536) <<< 5)) <<< lBitsLen)
  BitOut.put (&mut w) (&mut o) packed ((lBitsLen +% 5 +% (dc / 65536 % 32)) % 33)

mp prove putCopy by
  intro w_data w w_ok o t len dist
  vcgen [putCopy, putCopy.Pre, putCopy.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm]
  all_goals
    try
      (with_reducible
          first
          | exact trivial
          | exact rfl
          | exact Nat.le_refl _
          | exact Window.inside _
          | exact win_inside_all
          | exact Slice.bounded _
          | exact ⟨Nat.le_refl _, Slice.bounded _⟩
          | exact bitPutPre_mod33)
  all_goals
    try (
        with_reducible apply bot_false
        simp only [Scalar.toNat_u64, Scalar.toNat_usize, UInt64.toNat_add, UInt64.toNat_mod,
          UInt64.reduceToNat] at *
        try have := ‹distSlotOf.Post _ _ _›.1
        omega)
  all_goals
    try (
        fail_if_success (with_reducible unfold putCopy.Post)
        try dsimp only at *
        first
        | exact bitPutPre_mod33
        | ( simp only [and_self, ↓reduceIte, eq_self, Window.start_lo, Window.start_hi,
              Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Slice.len,
              Nat.zero_add, Nat.add_zero, Nat.sub_zero, putCopy.Pre, distSlotOf.Pre,
              Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq] at *
            try rw [len_step ‹_›]
            first
            | exact rfl
            | exact ⟨Nat.le_refl _, Slice.bounded _⟩
            | omega
            | ( refine ⟨Nat.le_refl _, ?_⟩
                simp only [*]
                done)
            | exact win_repack_sub _ ‹_›
            | ( refine win_inside_of_len _ ?_
                simp only [*]
                done)
            | ( refine win_inside_step_of _ (win_inside_of_len _ ?_)
                simp only [*]
                done)))
  have key := BitAppends.ofPut ⟨_, _, _, _⟩ ‹BitOut.put.Post _ _ _ _ _ _ _ _ _ _ _›
  have hend := ‹BitOut.put.Post _ _ _ _ _ _ _ _ _ _ _›.2.2.2
  obtain ⟨hr_lt, hr_eq⟩ := ‹distSlotOf.Post _ _ _›
  unfold putCopy.Post PutCopyPost
  dsimp only at *
  simp only [putCopy.Pre, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, Window.start_lo,
    Window.start_hi, Window.pos, Window.end, UInt64.toNat_mod, UInt64.reduceToNat, and_self,
    ↓reduceIte] at *
  have := len_step ‹_ = w_data.toList›
  refine ⟨by omega, fun ht => ?_⟩
  rw [putCopy_aux
      ⟨show 3 ≤ len by omega, show len ≤ 258 by omega, show 1 ≤ dist by omega,
        show dist ≤ 32768 by omega, hr_lt⟩
      ⟨rfl, rfl, rfl, rfl, fun ht => hr_eq ht.distSlot⟩ ht] at key
  exact
    key.congr
      ⟨by simp only [*, written], by omega, by simp only [*, written, Slice.toList_ofVector]⟩

/-! ## Blocks -/

/-- What the hash loop of `fixedBlock` keeps: the position `pos` stays inside `src`, either
`pos` stays at least `stepIdx` or at most seven bytes remain, the writer's end stays `wend`,
and when `TablesOk t` holds, valid tokens expanding to `src.take pos` have been appended to `s₀`.
This is proof-only evidence. -/
public structure FixedSearchInv (src : List UInt8) (t : Tables) (s₀ : BitState) (wend : Nat)
    (stepIdx pos : Nat) (wOk : Bool) (wOut : List Nat) (wPos wHi : Nat) (o : BitOut) : Prop where
  /-- the search position is within the input -/
  posLe : pos ≤ src.length
  /-- each iteration advances the search position unless the end is reached -/
  progress : stepIdx ≤ pos ∨ pos = src.length
  /-- the writer's end stays where it started -/
  atEnd : wHi = wend
  /-- when the tables hold, valid tokens expanding to the input so far were written -/
  appends :
    TablesOk t →
      ∃ tokens : List Spec.Token,
        Spec.Valid [] tokens ∧
          Spec.expand [] tokens = src.take pos ∧
          BitAppends s₀ wend (tokens.flatMap (Spec.tokenBits Spec.fixedLit Spec.fixedDist))
            ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩

public theorem FixedSearchInv.init {src : List UInt8} {t : Tables} {wOk : Bool} {wOut : List Nat}
    {wPos wend : Nat} {o : BitOut} :
    FixedSearchInv src t ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩ wend 0 0 wOk wOut wPos wend
      o :=
  ⟨Nat.zero_le _, Or.inl (Nat.le_refl _), rfl, fun _ => ⟨[], trivial, rfl, BitAppends.refl o.small⟩⟩

/-- Match-agreement evidence for a copy step in `fixedSearch`. This is proof-only evidence. -/
public structure CopyMatchOk (src : List UInt8) (pos cand mlen : Nat) : Prop where
  /-- match candidate precedes `pos` -/
  candLt : cand < pos
  /-- distance is in `1..32768` -/
  distRange : 1 ≤ pos - cand ∧ pos - cand ≤ 32768
  /-- first 4 bytes match -/
  quadEq : Lz4.Enc.quad src cand = Lz4.Enc.quad src pos
  /-- match length is at least 4 -/
  lenGe4 : 4 ≤ mlen
  /-- match length fits within remaining input and 258 -/
  lenBound : mlen ≤ src.length - pos ∧ mlen ≤ 258
  /-- bytes from offset 4 to `mlen` agree -/
  agree : ∀ j, 4 ≤ j → j < mlen → src[cand + j]? = src[pos + j]?

public theorem FixedSearchInv.stepLiteral
    {src t s0 wend stepIdx pos wOk wOk' wOut wOut' wPos wPos' wHi wHi' o o'}
    (h : FixedSearchInv src t s0 wend stepIdx pos wOk wOut wPos wHi o)
    (hpos : pos < src.length ∧ wHi' = wHi)
    (hput :
      t.lit = fixedLitCodes →
        BitAppends ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩ wHi
          (Spec.symbolBits Spec.fixedLit (src[pos]'hpos.1).toNat)
          ⟨wOk', wOut', wPos', o'.bits.toNat, o'.count.toNat⟩) :
    FixedSearchInv src t s0 wend (stepIdx + 1) (pos + 1) wOk' wOut' wPos' wHi' o' := by
  obtain ⟨hlt, hend⟩ := hpos
  refine ⟨hlt, ?_, hend.trans h.atEnd, fun ht => ?_⟩
  · rcases h.progress with hp | hp
    · exact Or.inl (by omega)
    · omega
  · obtain ⟨tokens, hv, hrest⟩ := h.appends ht
    obtain ⟨hexp, happ⟩ := hrest
    refine
      ⟨tokens ++ [.literal src[pos]],
        Spec.valid_append [] tokens [.literal src[pos]] hv (by simp [Spec.Valid]), ?_, ?_⟩
    · rw [Spec.expand_append, hexp, Spec.expand, Spec.expand, List.take_add_one,
        List.getElem?_eq_getElem hlt]
      rfl
    · rw [List.flatMap_append, List.flatMap_singleton]
      exact happ.trans ((hput ht.lit).congr ⟨rfl, h.atEnd, rfl⟩)

public theorem FixedSearchInv.stepCopy
    {src t s0 wend stepIdx pos wOk wOk' wOut wOut' wPos wPos' wHi wHi' o o' cand mlen}
    (h : FixedSearchInv src t s0 wend stepIdx pos wOk wOut wPos wHi o)
    (hm : CopyMatchOk src pos cand mlen)
    (hput :
      wHi' = wHi ∧
        (TablesOk t →
          BitAppends ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩ wHi
            (Spec.tokenBits Spec.fixedLit Spec.fixedDist (.copy mlen (pos - cand)))
            ⟨wOk', wOut', wPos', o'.bits.toNat, o'.count.toNat⟩)) :
    FixedSearchInv src t s0 wend (stepIdx + 1) (pos + mlen) wOk' wOut' wPos' wHi' o' := by
  have hlen1 := hm.lenBound.1
  have h4 := hm.lenGe4
  refine ⟨by omega, ?_, hput.1.trans h.atEnd, fun ht => ?_⟩
  · rcases h.progress with hp | hp
    · exact Or.inl (by omega)
    · omega
  · obtain ⟨tokens, hv, hrest⟩ := h.appends ht
    obtain ⟨hexp, happ⟩ := hrest
    have hpos : pos ≤ src.length := h.posLe
    have hcand := hm.candLt
    have hvalidTok : Spec.Valid (Spec.expand [] tokens) [.copy mlen (pos - cand)] := by
      rw [hexp]
      simp only [Spec.Valid, List.length_take, Nat.min_eq_left hpos]
      exact ⟨by omega, hm.lenBound.2, hm.distRange.1, hm.distRange.2, by omega, trivial⟩
    refine
      ⟨tokens ++ [.copy mlen (pos - cand)],
        Spec.valid_append [] tokens [.copy mlen (pos - cand)] hv hvalidTok, ?_, ?_⟩
    · rw [Spec.expand_append, hexp, Spec.expand, Spec.expand]
      exact
        Spec.copy_take hcand (by omega) (Lz4.Enc.agree_of_quad hm.quadEq hcand (by omega) hm.agree)
    · rw [List.flatMap_append, List.flatMap_singleton]
      exact happ.trans ((hput.2 ht).congr ⟨rfl, h.atEnd, rfl⟩)

@[irreducible]
public def FindMatchPost (src : List UInt8) (pos result : Nat) : Prop :=
  result = 0 ∨
    ∃ cand mlen,
      cand < pos ∧
        1 ≤ pos - cand ∧
        pos - cand ≤ 32768 ∧
        Lz4.Enc.quad src cand = Lz4.Enc.quad src pos ∧
        4 ≤ mlen ∧
        mlen ≤ src.length - pos ∧
        mlen ≤ 258 ∧
        (∀ j, 4 ≤ j → j < mlen → src[cand + j]? = src[pos + j]?) ∧
        result = mlen * 65536 + (pos - cand)

set_option mp.autoProve false in
-- Looks up the hash of `src` at `pos`, updates `hashes`, and returns `mlen * 65536 + (pos - cand)`
-- for a valid match or `0` otherwise.
private mp def findMatch (src : &[UInt8]) (hashes : &mut (Arr UInt64 16384)) (pos : usize) requires
  pos < src.len ∧ src.len ≤ 65535 ensures FindMatchPost src.toList pos result : usize := do
  if pos + 8 > src.len then
    return 0
  let v := Lz4.read4 src pos
  let h := ((v *% 2654435761) >>> 18) % 16384
  let cand := hashes[h.toUsize]
  hashes[h.toUsize] := pos.toUInt64
  if cand < pos.toUInt64 then
    let c := cand.toUsize
    if pos - c ≤ 32768 then
      if Lz4.read4 src c == v then
        let limit := if src.len - pos < 258 then src.len - pos else 258
        let mlen := Lz4.matchLength src c pos limit
        return mlen * 65536 + (pos - c)
  return 0

private theorem read4Pre_of_eq {s t : Slice UInt8} {p : usize} (h : s.toList = t.toList)
    (hp : Lz4.read4.Pre t p) : Lz4.read4.Pre s p := by simpa [Lz4.read4.Pre, Slice.len, h] using hp

private theorem matchLengthPre_of_eq {s t : Slice UInt8} {a b c : usize} (h : s.toList = t.toList)
    (hp : Lz4.matchLength.Pre t a b c) : Lz4.matchLength.Pre s a b c := by
  simpa [Lz4.matchLength.Pre, Slice.len, h] using hp

mp prove
  findMatch by
  vcgen [findMatch, findMatch.Pre, findMatch.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm]
  all_goals
    try
      (with_reducible
          first
          | exact trivial
          | exact rfl
          | exact Nat.le_refl _
          | exact ⟨Nat.le_of_eq (Nat.zero_add _), Slice.bounded _⟩)
  all_goals
    try (
        with_reducible apply bot_false
        simp only [findMatch.Pre, Scalar.toNat_usize, decide_eq_true_eq, sizeMax_eq] at *
        omega)
  all_goals
    try (
        fail_if_success (with_reducible unfold findMatch.Post)
        try dsimp only at *
        simp only [findMatch.Pre, Lz4.matchLength.Post, Slice.toList_toVector, Slice.len,
          sizeMax_eq, Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64,
          UInt64.lt_iff_toNat_lt, decide_eq_true_eq, Nat.not_lt, beq_iff_eq, UInt64.toNat_mod,
          UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, and_self, ↓reduceIte, eq_self] at *
        try rw [toNat_ofNat_small (by omega)] at *
        try
          (first
            | apply read4Pre_of_eq ‹_›
            | apply matchLengthPre_of_eq ‹_›)
        try simp only [Lz4.read4.Pre, Lz4.matchLength.Pre, Slice.len] at *
        first
        | omega
        | exact ⟨Nat.le_of_eq (Nat.zero_add _), Slice.bounded _⟩
        | exact ⟨Nat.le_refl _, by simp only [*]⟩)
  all_goals
    try (
        unfold findMatch.Post FindMatchPost
        exact Or.inl rfl)
  all_goals
    obtain ⟨h4, hlim, hagree⟩ := ‹Lz4.matchLength.Post _ _ _ _ _›
    unfold findMatch.Post FindMatchPost
    simp only [findMatch.Pre, Lz4.read4.Post, Slice.toList_toVector, Slice.len, Scalar.toNat_usize,
      Scalar.toNat_u64, sizeMax_eq, UInt64.lt_iff_toNat_lt, decide_eq_true_eq, Nat.not_lt,
      beq_iff_eq, and_self, ↓reduceIte] at *
    try rw [toNat_ofNat_small (by omega)] at *
    refine Or.inr ⟨_, _, by omega, by omega, by omega, ?_, h4, by omega, by omega, ?_, rfl⟩
    · simp only [*] at *
      first
      | exact ‹Lz4.Enc.quad _ _ = Lz4.Enc.quad _ _›
      | exact ‹Lz4.Enc.quad _ _ = Lz4.Enc.quad _ _›.symm
    · intro j hj1 hj2
      simpa [*] using hagree j hj1 hj2

@[irreducible]
public def FixedSearchPost (src : List UInt8) (t : Tables) (wEnd wEnd' : Nat) (wOk wOk' : Bool)
    (wWritten wWritten' : List Nat) (wPos wPos' : Nat) (o o' : BitOut) : Prop :=
  wEnd' = wEnd ∧
    (TablesOk t →
      ∃ tokens : List Spec.Token,
        Spec.Valid [] tokens ∧
          Spec.expand [] tokens = src ∧
          BitAppends ⟨wOk, wWritten, wPos, o.bits.toNat, o.count.toNat⟩ wEnd
            (tokens.flatMap (Spec.tokenBits Spec.fixedLit Spec.fixedDist))
            ⟨wOk', wWritten', wPos', o'.bits.toNat, o'.count.toNat⟩)

set_option mp.autoProve false in
-- The greedy hash search of `fixedBlock`: writes fixed-code literals and copies for all of `src`.
private mp def fixedSearch (src : &[UInt8]) (hashes : &mut (Arr UInt64 16384)) (t : &Tables)
  (w : &mut StickyWriter UInt8) (o : &mut BitOut) requires src.len ≤ 65535 ensures
  FixedSearchPost src.toList t w.end w'.end w.ok w'.ok w.written w'.written w.pos w'.pos o o' :
  Unit := do
  let len := src.len
  let mut pos : usize := 0
  for _ in 0...<min len 65535
      invariant pref _ =>
      FixedSearchInv src.toList t
        ⟨w_ok, written (w_data.toList.map UInt8.toNat) w.lo, w.lo, o.bits.toNat, o.count.toNat⟩ w.hi
        pref.length pos' w_ok' (written (w_data'.toList.map UInt8.toNat) w'.lo) w'.lo w'.hi o' do
    if pos ≥ len then
      break
    let m := findMatch src (&mut hashes) pos
    if m == 0 then
      let e := t.lit[src[pos].toUsize]
      BitOut.put (&mut w) (&mut o) (e % 65536) (e / 65536 % 32)
      pos := pos + 1
    else
      putCopy (&mut w) (&mut o) (&t) (m / 65536) (m % 65536)
      pos := pos + (m / 65536)

private theorem findMatchPre_of_eq {s t : Slice UInt8} {h : Arr UInt64 16384} {p : usize}
    (hs : s.toList = t.toList) (hp : findMatch.Pre t h p) : findMatch.Pre s h p := by
  simpa [findMatch.Pre, Slice.len, hs] using hp

mp prove fixedSearch by
  intro src hashes t w_data w w_ok o
  vcgen [fixedSearch, fixedSearch.Pre, fixedSearch.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm]
  all_goals
    try
      (with_reducible
          first
          | exact trivial
          | exact rfl
          | exact Nat.le_refl _
          | exact win81920_init
          | exact slice81920_span
          | exact range_0_65535_le
          | exact bitPutPre_mod32
          | exact Window.inside _
          | exact win_inside_all
          | exact Slice.bounded _
          | exact ⟨Nat.le_refl _, Slice.bounded _⟩)
  all_goals
    try (
        exfalso
        try
          simp only [show ∀ b : UInt8, (b.toNat < 288) = True from fun b =>
                eq_true (Nat.lt_trans b.toNat_lt (by decide))] at *
        try (
            have hinv := ‹FixedSearchInv _ _ _ _ _ _ _ _ _ _ _›
            have hpos := hinv.posLe
            clear hinv
            have hfm := ‹findMatch.Post _ _ _ _ _›
            unfold findMatch.Post FindMatchPost at hfm
            have hne := ‹¬(_ == 0) = true›
            simp only [beq_iff_eq] at hne
            obtain ⟨_, mlen, _, hd1, hd2, _, _, _, hl2, _, hm⟩ := hfm.resolve_left hne
            have hnot := ‹¬Scalar.toNat _ + Scalar.toNat (_ / 65536) < Scalar.bound Nat›
            have hdiv : ∀ d, 1 ≤ d → d ≤ 32768 → (mlen * 65536 + d) / 65536 = mlen := fun _ _ _ =>
              by omega
            have hpre := ‹fixedSearch.Pre _ _ _ _ _ _ _›
            rw [hm] at hnot
            rw [hdiv _ hd1 hd2] at hnot
            simp only [fixedSearch.Pre, Slice.len, Scalar.toNat_usize, Scalar.bound_usize,
              sizeMax_eq] at hnot hpos hpre
            omega)
        try
          simp only [fixedSearch.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64,
            Scalar.bound_usize, UInt64.reduceToNat, decide_eq_true_eq, sizeMax_eq,
            not_true_eq_false] at *
        try have _ := Range.split_usize ‹_›
        first
        | done
        | omega)
  all_goals
    try (
        fail_if_success
          (with_reducible
              first
              | unfold fixedSearch.Post
              | unfold FixedSearchInv
              | refine (?_ : (_ → _) ∧ FixedSearchInv _ _ _ _ _ _ _ _ _ _ _))
        try dsimp only at *
        simp only [and_self, ↓reduceIte, eq_self, sizeMax_eq, Window.start_lo, Window.start_hi,
          Slice.toList_ofVector, Slice.len, Vector.length_toList, Nat.sub_zero, Nat.zero_add] at *
        first
        | exact rfl
        | exact ⟨Nat.le_refl _, Slice.bounded _⟩
        | exact win_repack_sub _ ‹_›
        | exact win_inside_429 _
        | exact win_loop_429 _ _ ‹_›
        | ( refine ⟨Nat.le_refl _, ?_⟩
            simp only [*, Vector.length_toList]
            done)
        | ( refine win_inside_of_len _ ?_
            simp only [*, Vector.length_toList]
            done)
        | ( refine win_inside_step_of _ (win_inside_of_len _ ?_)
            simp only [*, Vector.length_toList]
            done)
        | ( try (
                have hinv := ‹FixedSearchInv _ _ _ _ _ _ _ _ _ _ _›
                have := hinv.posLe
                have := hinv.progress
                have := hinv.atEnd
                clear hinv)
            try have _ := Range.split_usize ‹_›
            try apply findMatchPre_of_eq ‹_›
            simp only [fixedSearch.Pre, findMatch.Pre, findMatch.Post, putCopy.Pre,
              Slice.toList_toVector, Slice.len, Scalar.toNat_usize, Scalar.bound_usize,
              Scalar.toNat_u64, decide_eq_true_eq, beq_iff_eq] at *
            try (
                unfold FindMatchPost at *
                simp only [*, false_or] at *)
            try rw [len_step ‹_›]
            first
            | omega
            | ( have := UInt8.toNat_lt (src.toVector[_]'(by omega))
                omega)))
  all_goals
    first
    | exact FixedSearchInv.init
    | ( have ha := BitAppends.ofPut ⟨_, _, _, _⟩ ‹BitOut.put.Post _ _ _ _ _ _ _ _ _ _ _›
        have hend := ‹BitOut.put.Post _ _ _ _ _ _ _ _ _ _ _›.2.2.2
        have hinv := ‹FixedSearchInv _ _ _ _ _ _ _ _ _ _ _›
        have _ := Range.split_usize ‹_›
        try dsimp only at *
        simp only [fixedSearch.Pre, findMatch.Post, Slice.toList_ofVector, Slice.toList_toVector,
          Slice.len, Window.end, Nat.zero_add, Nat.add_zero, Nat.sub_zero, Scalar.toNat_usize,
          Scalar.toNat_u64, decide_eq_true_eq, beq_iff_eq, and_self, ↓reduceIte,
          List.length_append] at *
        simpa only [List.length_singleton, *] using
          FixedSearchInv.stepLiteral hinv ⟨by omega, by omega⟩ fun hlit => by
            rw [hlit, numBits_fixedLitCodes (Nat.lt_trans (UInt8.toNat_lt _) (by decide))] at ha
            simpa [Slice.toVector] using
              ha.congr ⟨by simp only [*, written], by omega, by simp only [*, written]⟩)
    | ( have hinv := ‹FixedSearchInv _ _ _ _ _ _ _ _ _ _ _›
        have _ := Range.split_usize ‹_›
        unfold findMatch.Post FindMatchPost at *
        unfold putCopy.Post PutCopyPost at *
        obtain ⟨-, ha⟩ := ‹_ ∧ (_ → BitAppends _ _ _ _)›
        try dsimp only at *
        simp only [fixedSearch.Pre, Slice.toList_ofVector, Slice.toList_toVector, Slice.len,
          Window.pos, Window.end, Nat.add_zero, Nat.sub_zero, Scalar.toNat_usize, decide_eq_true_eq,
          beq_iff_eq, and_self, ↓reduceIte] at *
        rcases ‹_ = 0 ∨ _› with h0 | ⟨cand, mlen, hcand, hd1, hd2, hquad, h4, hl1, hl2, hagree, hm⟩
        · omega
        · rw [hm] at ha ⊢
          have hdiv : ∀ d, 1 ≤ d → d ≤ 32768 → (mlen * 65536 + d) / 65536 = mlen := fun _ _ _ => by
            omega
          have hmod : ∀ d, 1 ≤ d → d ≤ 32768 → (mlen * 65536 + d) % 65536 = d := fun _ _ _ => by
            omega
          rw [hdiv _ hd1 hd2] at ha ⊢
          rw [hmod _ hd1 hd2] at ha
          simp only [*] at hl1 hquad hagree
          simpa only [List.length_append, List.length_singleton, *] using
            FixedSearchInv.stepCopy hinv ⟨hcand, ⟨hd1, hd2⟩, hquad, h4, ⟨hl1, hl2⟩, hagree⟩
              ⟨by omega, fun ht =>
                (ha ht).congr ⟨by simp only [*, written], by omega, by simp only [*, written]⟩⟩)
    | ( have hinv := ‹FixedSearchInv _ _ _ _ _ _ _ _ _ _ _›
        try have _ := Range.split_usize ‹_›
        try unfold fixedSearch.Post FixedSearchPost
        try dsimp only at *
        try
          simp only [fixedSearch.Pre, Slice.len, Window.pos, Window.end,
            Millipede.length_range_usize, decide_eq_true_eq] at *
        have hposLe := hinv.posLe
        have hprog := hinv.progress
        first
        | exact ⟨by omega, Or.inr (by omega), hinv.atEnd, hinv.appends⟩
        | ( refine ⟨hinv.atEnd, fun ht => ?_⟩
            obtain ⟨tokens, hv, hexp, hba⟩ := hinv.appends ht
            rw [List.take_of_length_le (by omega)] at hexp
            exact ⟨tokens, hv, hexp, hba⟩))

@[irreducible]
public def StoredLoopInv (src : List UInt8) (o : BitOut) (n : Nat) (wOk' : Bool) (wOut' : List Nat)
    (wPos' wHi' : Nat) : Prop :=
  wHi' = 81920 ∧
    BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920
      (Spec.numBits 0 3 ++ List.replicate ((8 - (o.count.toNat + 3) % 8) % 8) false ++
        Spec.numBits src.length 16 ++
        Spec.numBits (65535 - src.length) 16 ++
        Spec.bitsOf (src.take n))
      ⟨wOk', wOut', wPos', 0, 0⟩

@[irreducible]
public def StoredBlockPost (src : List UInt8) (o o' : BitOut) (dst' : Vector UInt8 81920)
    (result : Result Unit usize) : Prop :=
  ∃ k,
    result = ok k ∧
      k ≤ 81920 ∧
      o'.bits.toNat = 0 ∧
      o'.count.toNat = 0 ∧
      BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920
        (Spec.Written.bits false (.stored ((8 - (o.count.toNat + 3) % 8) % 8) src))
        ⟨true, (dst'.toList.take k).map UInt8.toNat, k, 0, 0⟩

set_option mp.autoProve false in
-- The bytes of `src` as one non-final stored block.
mp def storedBlock (src : &[UInt8]) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires
  src.len ≤ 65535 ensures StoredBlockPost src.toList o o' dst' result : Result Unit usize := do
  let mut b := o
  let mut w := dst.stickyWriter
  BitOut.put (&mut w) (&mut b) 0 3
  BitOut.flush (&mut w) (&mut b)
  let n := src.len.toUInt64
  BitOut.put (&mut w) (&mut b) (n +% (65535 -% n) *% 65536) 32
  for k in 0...<min src.len 65535
      invariant pref _ =>
      StoredLoopInv src.toList o (min pref.length src.len) w_ok'
        (written (dst'.toList.map UInt8.toNat) w'.lo) w'.lo w'.hi do
    w.put src[k]
  o := b
  w.finish

private theorem storedBlock_entry
    {src o b1 b2 b3 bw1 bw2 bw3 w0 w1_ w2_ wOut v1 v2 dOut u1 u2 u3 ok1 ok2 ok3}
    (hs : List.length src ≤ 65535)
    (hsteps :
      BitOut.put.Post (BitWriteWin.src bw1) bw1.win true o 0 3 u1 bw1.dst bw1.win' ok1 b1 ∧
        BitOut.flush.Post (BitWriteWin.src bw2) bw2.win ok1 b1 u2 bw2.dst bw2.win' ok2 b2 ∧
        BitOut.put.Post (BitWriteWin.src bw3) bw3.win ok2 b2
          (UInt64.ofNat src.length + ((65535 : UInt64) - UInt64.ofNat src.length) * 65536) 32 u3
          bw3.dst bw3.win' ok3 b3)
    (hw :
      (bw1.win.lo = Window.lo (lo₀ := 0) (hi₀ := 81920) w0 ∧ bw1.win.hi = w0.hi) ∧
        (w0.lo = 0 ∧ w0.hi = 81920) ∧
        (bw2.win.lo = Window.lo (lo₀ := 0) (hi₀ := 81920) w1_ ∧ bw2.win.hi = w1_.hi) ∧
        (w1_.lo = bw1.win'.lo ∧ w1_.hi = bw1.win'.hi) ∧
        (bw3.win.lo = Window.lo (lo₀ := 0) (hi₀ := 81920) w2_ ∧ bw3.win.hi = w2_.hi) ∧
        (w2_.lo = bw2.win'.lo ∧ w2_.hi = bw2.win'.hi) ∧
        (Window.lo (lo₀ := 0) (hi₀ := 81920) wOut = bw3.win'.lo ∧ wOut.hi = bw3.win'.hi))
    (hd :
      bw2.src.toList = Vector.toList (n := 81920) v1 ∧
        v1.toList = bw1.dst.toList ∧
        bw3.src.toList = Vector.toList (n := 81920) v2 ∧
        v2.toList = bw2.dst.toList ∧ Vector.toList (n := 81920) dOut = bw3.dst.toList) :
    StoredLoopInv src o (min 0 src.length) ok3 (written (dOut.toList.map UInt8.toNat) wOut.lo)
      wOut.lo wOut.hi := by
  have hb2 := hsteps.2.1.2.1
  have hc2 := hsteps.2.1.2.2.1
  have he1 : bw1.win'.hi = bw1.win.hi := hsteps.1.2.2.2
  have he2 : bw2.win'.hi = bw2.win.hi := hsteps.2.1.2.2.2.2
  have he3 : bw3.win'.hi = bw3.win.hi := hsteps.2.2.2.2.2
  have hw1 := hw.1
  have hw0 := hw.2.1
  have hw2 := hw.2.2.1
  have hw1' := hw.2.2.2.1
  have hw3 := hw.2.2.2.2.1
  have hw2' := hw.2.2.2.2.2.1
  have hwOut := hw.2.2.2.2.2.2
  have ha1' :
    BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920 (Spec.numBits 0 3)
      ⟨ok1, written (bw1.dst.toList.map UInt8.toNat) bw1.win'.lo, bw1.win'.lo, b1.bits.toNat,
        b1.count.toNat⟩ := by
    have := BitAppends.ofPut bw1 hsteps.1
    simpa only [hw1.1, hw0.1, hw1.2, hw0.2, he1, written, List.take_zero, UInt64.reduceToNat] using
      this
  have ha2' :
    BitAppends
      ⟨ok1, written (bw1.dst.toList.map UInt8.toNat) bw1.win'.lo, bw1.win'.lo, b1.bits.toNat,
        b1.count.toNat⟩
      81920 (List.replicate ((8 - b1.count.toNat) % 8) false)
      ⟨ok2, written (bw2.dst.toList.map UInt8.toNat) bw2.win'.lo, bw2.win'.lo, b2.bits.toNat,
        b2.count.toNat⟩ := by
    have := BitAppends.ofFlush bw2 hsteps.2.1
    simpa only [hw2.1, hw1'.1, hw2.2, hw1'.2, he1, hw1.2, hw0.2, he2, hd.1, hd.2.1] using this
  have ha3' :
    BitAppends
      ⟨ok2, written (bw2.dst.toList.map UInt8.toNat) bw2.win'.lo, bw2.win'.lo, b2.bits.toNat,
        b2.count.toNat⟩
      81920
      (Spec.numBits
        (UInt64.ofNat src.length + ((65535 : UInt64) - UInt64.ofNat src.length) * 65536).toNat 32)
      ⟨ok3, written (dOut.toList.map UInt8.toNat) wOut.lo, wOut.lo, b3.bits.toNat,
        b3.count.toNat⟩ := by
    have := BitAppends.ofPut bw3 hsteps.2.2
    simpa only [hw3.1, hw2'.1, hw3.2, hw2'.2, he2, hw2.2, hw1'.2, he1, hw1.2, hw0.2, he3, hd.2.2.1,
      hd.2.2.2.1, ← hwOut.1, ← hd.2.2.2.2, UInt64.reduceToNat] using this
  have hc3 := ha3'.2.1
  dsimp only at hc3
  simp only [Spec.length_numBits, hc2] at hc3
  have hb3 := bitAppends_bits_zero ha3' (by simp [hb2, hc2]) hc3
  dsimp only at hb3
  rw [numBits_storedLen hs] at ha3'
  have hc1 := ha1'.2.1
  simp only [Spec.length_numBits] at hc1
  unfold StoredLoopInv
  refine ⟨by omega, ?_⟩
  have h123 := (ha1'.trans ha2').trans ha3'
  rw [Nat.zero_min, List.take_zero, Spec.bitsOf, List.flatMap_nil, List.append_nil, ← hc1]
  simp only [List.append_assoc] at h123 ⊢
  simpa only [hb3, hc3] using h123

private theorem storedBlock_post {src o b1 b2 b3 bw2 bw3 dOut u2 u3 ok1 ok2 ok3 bOut wOk}
    (hs : List.length src ≤ 65535 ∧ wOk = true)
    (hstep :
      BitOut.flush.Post (BitWriteWin.src bw2) bw2.win ok1 b1 u2 bw2.dst bw2.win' ok2 b2 ∧
        BitOut.put.Post (BitWriteWin.src bw3) bw3.win ok2 b2
          (UInt64.ofNat src.length + ((65535 : UInt64) - UInt64.ofNat src.length) * 65536) 32 u3
          bw3.dst bw3.win' ok3 b3)
    (hinv :
      StoredLoopInv src o (min 65535 src.length) wOk
        (written ((Vector.toList (n := 81920) dOut).map UInt8.toNat)
          (Window.lo (lo₀ := 0) (hi₀ := 81920) bOut))
        bOut.lo bOut.hi) :
    StoredBlockPost src o b3 dOut ((ok bOut.lo : Result Unit usize)) := by
  unfold StoredBlockPost
  have ha3 := BitAppends.ofPut bw3 hstep.2
  have hb2 := hstep.1.2.1
  have hc2 := hstep.1.2.2.1
  have hc3 := ha3.2.1
  dsimp only at hc3
  simp only [Spec.length_numBits, hc2] at hc3
  have hb3 := bitAppends_bits_zero ha3 (by simp [hb2, hc2]) hc3
  dsimp only at hb3
  unfold StoredLoopInv at hinv
  obtain ⟨hhi, hba⟩ := hinv
  have hle : bOut.lo ≤ 81920 := by
    have := bOut.inside
    omega
  refine ⟨bOut.lo, rfl, hle, hb3, hc3, ?_⟩
  have h03 : Spec.numBits 0 3 = [false, false, false] := rfl
  rw [Nat.min_eq_right hs.1, List.take_length, hs.2, written, ← List.map_take] at hba
  simpa only [Spec.Written.bits, Spec.storedBlockBits, h03, List.append_assoc] using hba

private theorem storedBlock_err {src : List UInt8} {o bOut : BitOut} {dOut : Vector UInt8 81920}
    {wOut : Window 0 81920} (hs : src.length ≤ 65535)
    (hinv :
      StoredLoopInv src o (min 65535 src.length) false
        (written (dOut.toList.map UInt8.toNat) wOut.lo) wOut.lo wOut.hi) :
    StoredBlockPost src o bOut dOut (err PUnit.unit) := by
  unfold StoredLoopInv at hinv
  have ho := o.small
  have hlen :
    (Spec.numBits 0 3 ++ List.replicate ((8 - (o.count.toNat + 3) % 8) % 8) false ++
          Spec.numBits src.length 16 ++
          Spec.numBits (65535 - src.length) 16 ++
          Spec.bitsOf (src.take (min 65535 src.length))).length ≤
      42 + 8 * 65535 := by
    simp only [List.length_append, Spec.length_numBits, List.length_replicate, Spec.length_bitsOf,
      Nat.min_eq_right hs, List.take_length]
    omega
  have hwok :=
    (hinv.2.2.2 rfl
        (by
          dsimp only
          omega)).1
  exact Bool.noConfusion hwok

private theorem storedLoopInv_step {src o pref cur suff bw u d0 d3 w0 wOut wOk1 wOk2 b}
    (hinv :
      StoredLoopInv src o (min (List.length pref) (List.length src)) wOk1
        (written ((Vector.toList (n := 81920) d0).map UInt8.toNat)
          (Window.lo (lo₀ := 0) (hi₀ := 81920) w0))
        w0.lo w0.hi)
    (hsp : Writer.stickyPut.Post (BitWriteWin.src bw) bw.win wOk1 b u bw.dst bw.win' wOk2)
    (hsplit :
      ({ lo := 0, hi := 65535 } : Range usize).toList = pref ++ cur :: suff ∧
        ∃ hlt : cur < src.length, b = src[cur]'hlt)
    (hglue :
      bw.src.toList = d0.toList ∧
        Vector.toList (n := 81920) d3 = bw.dst.toList ∧
        (bw.win.lo = w0.lo ∧ bw.win.hi = w0.hi) ∧
        (Window.lo (lo₀ := 0) (hi₀ := 81920) wOut = bw.win'.lo ∧ wOut.hi = bw.win'.hi)) :
    StoredLoopInv src o (min (pref.length + 1) src.length) wOk2
      (written (d3.toList.map UInt8.toNat) wOut.lo) wOut.lo wOut.hi := by
  have hcur := (Range.split_usize hsplit.1).1
  obtain ⟨hlt0, hb0⟩ := hsplit.2
  simp only [Writer.stickyPut.Post, Window.pos, Window.end] at hsp
  obtain ⟨hput, hputRoom, hputEnd⟩ := hsp.1
  unfold StoredLoopInv at hinv ⊢
  obtain ⟨hend, ha⟩ := hinv
  have hlt : pref.length < src.length := by
    rw [← hcur]
    exact hlt0
  have htake :
    src.take (min (pref.length + 1) src.length) =
      src.take (min pref.length src.length) ++ [src[pref.length]] := by
    rw [show min (pref.length + 1) src.length = pref.length + 1 by omega,
      show min pref.length src.length = pref.length by omega, List.take_add_one,
      List.getElem?_eq_getElem hlt]
    rfl
  have hstep :=
    bitAppends_ofSticky (o := ⟨0, 0, by decide⟩) (bytes := [b]) (d₁ := d0.toList) (d₂ := d3.toList)
      (pos₁ := w0.lo) (pos₂ := wOut.lo) (hi₁ := w0.hi) (hi₂ := wOut.hi) ⟨rfl, rfl⟩
      ⟨by omega, fun hok2 => by
        obtain ⟨hok0, hw⟩ := hput hok2
        refine ⟨hok0, ?_⟩
        rw [hglue.2.2.2.1, hglue.2.1]
        simpa [hglue.1, hglue.2.2.1.1, List.map_append] using hw, fun hok1 hroom => by
        simp only [List.length_singleton] at hroom ⊢
        obtain ⟨hok0, hpos⟩ := hputRoom hok1 (by omega)
        exact ⟨hok0, by omega⟩⟩
  refine ⟨by omega, ?_⟩
  have hb : b = src[pref.length]'hlt := by simpa [hcur] using hb0
  have hbit : Spec.bitsOf [src[pref.length]] = List.flatMap Spec.byteBits [src[pref.length]] := rfl
  rw [htake, Spec.bitsOf, List.flatMap_append, ← Spec.bitsOf, ← hbit, ← List.append_assoc]
  exact ha.trans (by simpa only [hb, List.append_nil, hend, UInt64.reduceToNat] using hstep)

mp prove storedBlock by
  intro src o dst
  vcgen [storedBlock, storedBlock.Pre, storedBlock.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm]
  all_goals
    try
      (with_reducible
          first
          | exact trivial
          | exact rfl
          | exact Nat.le_refl _
          | exact win81920_init
          | exact slice81920_span
          | exact range_0_65535_le
          | exact flushPre_ok _ _ _ _
          | exact stickyPutPre_ok _ _ _ _
          | exact Window.inside _
          | exact win_inside_all
          | exact Slice.bounded _
          | exact ⟨Nat.le_refl _, Slice.bounded _⟩
          | exact ⟨Nat.le_refl _, dst.bounded⟩)
  all_goals
    try (
        with_reducible apply bot_false
        simp only [storedBlock.Pre, Slice.len, decide_eq_true_eq, sizeMax_eq] at *
        try have _ := Range.split_usize ‹_›
        omega)
  all_goals
    try (
        fail_if_success
          (with_reducible
              first
              | unfold StoredLoopInv
              | unfold storedBlock.Post)
        try dsimp only at *
        first
        | exact bitPutPre_lit (by decide)
        | ( simp only [and_self, ↓reduceIte, eq_self, sizeMax_eq, Slice.toList_ofVector, Slice.len,
              Vector.length_toList, Nat.sub_zero, Nat.zero_add] at *
            first
            | exact rfl
            | ( refine ⟨Nat.le_refl _, ?_⟩
                simp only [*, Vector.length_toList]
                done)
            | exact win_repack_sub _ ‹_›
            | ( refine win_inside_of_len _ ?_
                simp only [*, Vector.length_toList]
                done)
            | ( refine win_inside_step_of _ (win_inside_of_len _ ?_)
                simp only [*, Vector.length_toList]
                done)))
  all_goals
    ( try dsimp only
      try
        simp only [Slice.len, Nat.sub_zero, and_self, ↓reduceIte, eq_self, Slice.toList_ofVector,
          List.length_nil, List.length_append, List.length_singleton, Millipede.length_range_usize,
          decide_eq_true_eq] at *
      first
      | ( unfold storedBlock.Post
          exact
            storedBlock_post (bw2 := ⟨_, _, _, _⟩) (bw3 := ⟨_, _, _, _⟩)
              ⟨by
                simpa only [storedBlock.Pre, Slice.len, decide_eq_true_eq] using
                  ‹storedBlock.Pre _ _ _›,
                ‹_ = true›⟩
              ⟨‹BitOut.flush.Post _ _ _ _ _ _ _ _ _›,
                ‹BitOut.put.Post _ _ _ _ (_ + _) 32 _ _ _ _ _›⟩
              ‹StoredLoopInv _ _ _ _ _ _ _›)
      | ( unfold storedBlock.Post
          have hinv := ‹StoredLoopInv _ _ _ _ _ _ _›
          have hfalse : _ = false := Bool.eq_false_iff.mpr ‹¬_ = true›
          rw [hfalse] at hinv
          exact
            storedBlock_err
              (by
                simpa only [storedBlock.Pre, Slice.len, decide_eq_true_eq] using
                  ‹storedBlock.Pre _ _ _›)
              hinv)
      | ( obtain ⟨rfl, _⟩ := Range.split_usize ‹_›
          rw [Nat.min_eq_right (by omega : src.toList.length ≤ 65535), ←
            Nat.min_eq_right ‹src.toList.length ≤ _›]
          exact ‹StoredLoopInv _ _ _ _ _ _ _›)
      |
        exact
          storedLoopInv_step (bw := ⟨_, _, _, _⟩) ‹StoredLoopInv _ _ _ _ _ _ _›
            ‹Writer.stickyPut.Post _ _ _ _ _ _ _ _›
            ⟨‹_›, ‹_›, by simp only [← Slice.toList_toVector, Vector.getElem_toList, Nat.zero_add]⟩
            ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
      |
        exact
          storedBlock_entry (bw1 := ⟨_, _, _, _⟩) (bw2 := ⟨_, _, _, _⟩) (bw3 := ⟨_, _, _, _⟩)
            (by
              simpa only [storedBlock.Pre, Slice.len, decide_eq_true_eq] using
                ‹storedBlock.Pre _ _ _›)
            ⟨‹BitOut.put.Post _ _ true o 0 3 _ _ _ _ _›, ‹BitOut.flush.Post _ _ _ _ _ _ _ _ _›,
              ‹BitOut.put.Post _ _ _ _ (_ + _) 32 _ _ _ _ _›⟩
            ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)

set_option mp.autoProve false in
-- One block of the first `len` bytes of `raw`, the shorter of their fixed codes and the bytes
-- stored, into `dst`. Gives the number of bytes written.
public mp def packBlock (raw : &(Arr UInt8 65535)) (len : usize) (hashes : &mut (Arr UInt64 16384))
  (t : &Tables) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires len ≤ 65535 ensures
  result ≤ 81920 ∧
    (TablesOk t →
      ∃ b : Spec.Written,
        Spec.BlockValid (raw.toList.take len) o'.count.toNat b ∧
          BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920 (b.bits false)
            ⟨true, (dst'.toList.take result).map UInt8.toNat, result, o'.bits.toNat,
              o'.count.toNat⟩) :
  usize := do
  let saved := o
  let mut w := dst.stickyWriter
  BitOut.put (&mut w) (&mut o) 2 3
  fixedSearch (&raw[0...<len]) (&mut hashes) (&t) (&mut w) (&mut o)
  BitOut.put (&mut w) (&mut o) 0 7
  match w.finish with
  | ok k =>
    if k ≤ len + 5 then
      return k
  | err _ =>
    ()
  o := saved
  match storedBlock (&raw[0...<len]) (&mut o) (&mut dst) with
  | ok k =>
    return k
  | err _ =>
    return 0

private theorem packBlock_stored_ok {raw : Arr UInt8 65535} {x : Slice UInt8} {len p tabs o o' d' r}
    (hlen : len ≤ 65535)
    (hxs :
      if 0 = 0 ∧ len - 0 = 65535 then x.toList = raw.toList
      else x.toList = List.take (len - 0) (List.drop 0 raw.toList))
    (hs : StoredBlockPost x.toList o o' d' r ∧ r = ok p) :
    p ≤ 81920 ∧
      (TablesOk tabs →
        ∃ b : Spec.Written,
          Spec.BlockValid (raw.toList.take len) o'.count.toNat b ∧
            BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920 (b.bits false)
              ⟨true, (d'.toList.take p).map UInt8.toNat, p, o'.bits.toNat, o'.count.toNat⟩) := by
  have hx := packBlock_slice hxs
  obtain ⟨hpost, hok2⟩ := hs
  unfold StoredBlockPost at hpost
  obtain ⟨k, hok, hrest⟩ := hpost
  have hk := hrest.1
  have hb0 := hrest.2.1
  have hc0 := hrest.2.2.1
  have hst := hrest.2.2.2
  rw [hok] at hok2
  cases hok2
  rw [hx] at hst
  refine ⟨hk, fun _ => ?_⟩
  refine
    ⟨.stored ((8 - (o.count.toNat + 3) % 8) % 8) (raw.toList.take len),
      ⟨rfl, by omega, by
        simp [List.length_take]
        omega, hc0⟩,
      ?_⟩
  simpa [hb0, hc0] using hst

mp prove packBlock by
  intro raw len hashes t o dst
  vcgen [packBlock, packBlock.Pre, packBlock.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm]
  all_goals
    try
      (with_reducible
          first
          | exact trivial
          | exact rfl
          | exact Nat.le_refl _
          | exact win81920_init
          | exact slice81920_span
          | exact Window.inside _
          | exact win_inside_all
          | exact Slice.bounded _
          | exact ⟨Nat.le_refl _, Slice.bounded _⟩
          | exact ⟨Nat.le_refl _, dst.bounded⟩)
  all_goals
    try (
        with_reducible apply bot_false
        simp only [packBlock.Pre, Scalar.toNat_usize, decide_eq_true_eq] at *
        omega)
  all_goals
    try (
        fail_if_success (with_reducible unfold packBlock.Post)
        try dsimp only at *
        first
        | exact bitPutPre_lit (by decide)
        | ( have hx := packBlock_slice ‹_›
            simp only [fixedSearch.Pre, storedBlock.Pre, packBlock.Pre, Slice.len, hx,
              List.length_take, Vector.length_toList, decide_eq_true_eq] at *
            omega)
        | ( simp only [and_self, ↓reduceIte, eq_self, sizeMax_eq, Slice.toList_ofVector, Slice.len,
              Vector.length_toList, Nat.sub_zero, Nat.zero_add, List.drop_zero, packBlock.Pre,
              decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize] at *
            try rw [len_step ‹_›]
            first
            | exact rfl
            | exact ⟨Nat.le_refl _, Slice.bounded _⟩
            | ( refine ⟨Nat.le_refl _, ?_⟩
                simp only [*, Vector.length_toList]
                done)
            | exact win_repack_sub _ ‹_›
            | ( refine win_inside_of_len _ ?_
                simp only [*, Vector.length_toList]
                done)
            | ( refine win_inside_step_of _ (win_inside_of_len _ ?_)
                simp only [*, Vector.length_toList]
                done)
            | ( try rw [List.length_take] at *
                omega)))
  all_goals
    try dsimp only at *
    first
    | ( have hs := ‹storedBlock.Post _ _ _ _ _ _›
        unfold storedBlock.Post StoredBlockPost at hs
        obtain ⟨k, hok, -⟩ := hs
        have he := ‹_ = Result.err _›
        rw [hok] at he
        cases he)
    | ( fail_if_success (have := ‹storedBlock.Post _ _ _ _ _ _›)
        have ha1 := BitAppends.ofPut ⟨_, _, _, _⟩ ‹BitOut.put.Post _ _ _ _ 2 3 _ _ _ _ _›
        have e1 := ‹BitOut.put.Post _ _ _ _ 2 3 _ _ _ _ _›.2.2.2
        have hf := ‹fixedSearch.Post _ _ _ _ _ _ _ _ _ _ _ _ _›
        unfold fixedSearch.Post FixedSearchPost at hf
        obtain ⟨e2, ha2⟩ := hf
        have ha3 := BitAppends.ofPut ⟨_, _, _, _⟩ ‹BitOut.put.Post _ _ _ _ 0 7 _ _ _ _ _›
        have hx := packBlock_slice ‹_›
        mp_split_hyps
        simp only [packBlock.Post, packBlock.Pre, Window.end, Window.pos, Nat.sub_zero, Slice.len,
          Slice.toList_ofVector, decide_eq_true_eq, and_self, ↓reduceIte] at *
        have := len_step ‹_›
        refine ⟨by omega, fun ht => ?_⟩
        obtain ⟨tokens, hv, hexp, hsearch⟩ := ha2 ht
        refine ⟨.fixed tokens, ⟨hv, by simpa [hx] using hexp⟩, ?_⟩
        simp only [UInt64.reduceToNat, numBits_2_3] at ha1
        simp only [UInt64.reduceToNat, numBits_0_7] at ha3
        simpa only [Spec.Written.bits, Spec.fixedBlockBits, List.append_assoc, written,
          List.take_zero, List.map_take, *] using
          ((ha1.congr ⟨by simp only [*, written, List.take_zero], by omega, rfl⟩).trans
                (hsearch.congr ⟨by simp only [*, written], by omega, rfl⟩)).trans
            (ha3.congr ⟨by simp only [*, written], by omega, by simp only [*, written]⟩))
    | ( unfold packBlock.Post
        have hlen : len ≤ 65535 :=
          (by simpa only [packBlock.Pre, decide_eq_true_eq] using ‹packBlock.Pre _ _ _ _ _ _› :
              len ≤ 65535 ∧ _).1
        refine
          packBlock_stored_ok (raw := raw) (len := len) (tabs := t) hlen ?_
            ⟨‹storedBlock.Post _ _ _ _ _ _›, ‹_›⟩
        assumption)

set_option mp.autoProve false in
-- An empty last block of fixed codes, the bits left padded to a byte, and the gzip trailer of
-- the CRC `crc`, before its final complement, and the length `size`. Gives the number of bytes
-- written.
public mp def finishStream (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) (crc : UInt64)
  (size : UInt64) ensures
  result ≤ 81920 ∧
    o'.bits.toNat = 0 ∧
    o'.count.toNat = 0 ∧
    BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920
      (Spec.fixedBlockBits true [] ++ List.replicate ((8 - (o.count.toNat + 10) % 8) % 8) false ++
        Spec.numBits ((crc ^^^ 4294967295) % 2 ^ 32) 32 ++
        Spec.numBits (size % 2 ^ 32) 32)
      ⟨true, (dst'.toList.take result).map UInt8.toNat, result, 0, 0⟩ :
  usize := do
  let mut w := dst.stickyWriter
  BitOut.put (&mut w) (&mut o) 3 10
  BitOut.flush (&mut w) (&mut o)
  let check := (crc ^^^ 4294967295) % 4294967296
  BitOut.put (&mut w) (&mut o) check 32
  BitOut.put (&mut w) (&mut o) size 32
  match w.finish with
  | ok k =>
    return k
  | err _ =>
    return 0

mp prove finishStream by
  intro o dst crc size
  vcgen [finishStream, finishStream.Pre, finishStream.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm]
  all_goals
    try
      (with_reducible
          first
          | exact trivial
          | exact rfl
          | exact Nat.le_refl _
          | exact win81920_init
          | exact slice81920_span
          | exact flushPre_ok _ _ _ _
          | exact Window.inside _
          | exact win_inside_all
          | exact Slice.bounded _
          | exact ⟨Nat.le_refl _, Slice.bounded _⟩
          | exact ⟨Nat.le_refl _, dst.bounded⟩)
  all_goals
    try (
        exfalso
        try simp only [Scalar.toNat_u64, UInt64.reduceToNat] at *
        omega)
  all_goals
    try (
        fail_if_success (with_reducible unfold finishStream.Post)
        try dsimp only at *
        first
        | exact bitPutPre_lit (by decide)
        | ( simp only [and_self, ↓reduceIte, eq_self, sizeMax_eq, Slice.toList_ofVector, Slice.len,
              Vector.length_toList, Nat.sub_zero, Nat.zero_add] at *
            first
            | exact rfl
            | ( refine ⟨Nat.le_refl _, ?_⟩
                simp only [*, Vector.length_toList]
                done)
            | exact win_repack_sub _ ‹_›
            | ( refine win_inside_of_len _ ?_
                simp only [*, Vector.length_toList]
                done)
            | ( refine win_inside_step_of _ (win_inside_of_len _ ?_)
                simp only [*, Vector.length_toList]
                done)))
  all_goals
    try dsimp only at *
    have ha1 := BitAppends.ofPut ⟨_, _, _, _⟩ ‹BitOut.put.Post _ _ _ _ 3 10 _ _ _ _ _›
    have e1 := ‹BitOut.put.Post _ _ _ _ 3 10 _ _ _ _ _›.2.2.2
    have ha2 := BitAppends.ofFlush ⟨_, _, _, _⟩ ‹BitOut.flush.Post _ _ _ _ _ _ _ _ _›
    have hb2 := ‹BitOut.flush.Post _ _ _ _ _ _ _ _ _›.2.1
    have hc2 := ‹BitOut.flush.Post _ _ _ _ _ _ _ _ _›.2.2.1
    have e2 := ‹BitOut.flush.Post _ _ _ _ _ _ _ _ _›.2.2.2.2
    have ha3 := BitAppends.ofPut ⟨_, _, _, _⟩ ‹BitOut.put.Post _ _ _ _ (_ % _) 32 _ _ _ _ _›
    have e3 := ‹BitOut.put.Post _ _ _ _ (_ % _) 32 _ _ _ _ _›.2.2.2
    have ha4 := BitAppends.ofPut ⟨_, _, _, _⟩ ‹BitOut.put.Post _ _ _ _ size 32 _ _ _ _ _›
    have e4 := ‹BitOut.put.Post _ _ _ _ size 32 _ _ _ _ _›.2.2.2
    mp_split_hyps
    simp only [finishStream.Post, Window.end, Nat.sub_zero, Slice.toList_ofVector,
      UInt64.reduceToNat, Nat.reducePow, and_self, ↓reduceIte] at *
    have hcheck :
      ((crc ^^^ 4294967295) % 4294967296).toNat = (crc.toNat ^^^ 4294967295) % 4294967296 := by
      simp [UInt64.toNat_mod, UInt64.toNat_xor]
    rw [hcheck] at ha3
    rw [← numBits_mod size.toNat 32] at ha4
    have ha34 :=
      (ha3.congr ⟨rfl, rfl, rfl⟩).trans (ha4.congr ⟨by simp only [*, written], by omega, rfl⟩)
    have hc4 := ha34.2.1
    dsimp only at hc4
    simp only [List.length_append, Spec.length_numBits, hc2, Nat.reduceAdd, Nat.reduceMod] at hc4
    have hb4 := bitAppends_bits_zero ha34 (by simp [hb2, hc2]) hc4
    dsimp only at hb4
    have hc1 := ha1.2.1
    simp only [Spec.length_numBits] at hc1
    have hs := o.small
    have hall :=
      ((ha1.trans (ha2.congr ⟨by simp only [*, written], by omega, rfl⟩)).trans
            (ha3.congr ⟨by simp only [*, written], by omega, rfl⟩)).trans
        (ha4.congr ⟨by simp only [*, written], by omega, rfl⟩)
    have hroom :=
      hall.room rfl
        (by
          simp only [List.length_append, Spec.length_numBits, List.length_replicate, hc1]
          omega)
    simp only [List.length_append, Spec.length_numBits, List.length_replicate, hc1] at hroom
    first
    | exact False.elim (‹¬_ = true› hroom.1)
    | ( refine ⟨by omega, hb4, hc4, ?_⟩
        simpa only [← numBits_3_10, hc1, hb4, hc4, written, List.take_zero, List.map_take,
          List.append_assoc, hroom.1, *] using
          hall.congr
            ⟨by simp only [*, written, List.take_zero], by omega, by simp only [*, written]⟩)

end Millipede.Examples.Deflate

mp unit
