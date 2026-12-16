module

public import Millipede.Examples.Inflate
public import Millipede.Examples.Lz4Encode
public import Millipede.Examples.DeflateWriteProof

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

/-- The fixed code of the literal or length symbol `i`, RFC 1951 section 3.2.6. -/
@[expose] public def fixedCode (i : Nat) : Nat :=
  if i < 144 then 48 + i else if i < 256 then 400 + (i - 144) else if i < 280 then i - 256
  else 192 + (i - 280)

/-- Each literal and length symbol's fixed code as the bit writer sends it, with its length
above bit 16. -/
mp table fixedLitCodes : Arr UInt64 288 :=
  Arr.ofFn fun i => (reverseBits (fixedCode i) (fixedLength i) + fixedLength i * 65536).toUInt64

/-- Each distance code's fixed code of five bits as the bit writer sends it. -/
mp table fixedDistCodes : Arr UInt64 30 := Arr.ofFn fun i => (reverseBits i 5).toUInt64

/-- The index of the last entry of `bases` that is at most `x`. -/
@[expose] public def slotOf (bases : List Nat) (x : Nat) : Nat := (bases.filter (· ≤ x)).length - 1

/-- The length code, less 257, of each length from 0 to 258. -/
mp table lengthSlots : Arr UInt8 259 := Arr.ofFn fun i => (slotOf lengthBase i).toUInt8

/-- The distance code of each distance `d`, at `d - 1` when it is at most 256 and at
`256 + (d - 1) / 128` otherwise, since the codes above 256 change only at multiples of 128. -/
mp table distSlots : Arr UInt8 512 :=
  Arr.ofFn fun i => (slotOf distBase (if i < 256 then i + 1 else (i - 256) * 128 + 1)).toUInt8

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

public mp def tables (t : &mut Tables) : Unit := do
  t.lit := fixedLitCodes.make ()
  t.dist := fixedDistCodes.make ()
  t.lenSlot := lengthSlots.make ()
  t.distSlot := distSlots.make ()
  t.lens := lengthCodes.make ()
  t.dists := distCodes.make ()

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

public theorem lengthSlots_entry {len : Nat} (h1 : 3 ≤ len) (h2 : len ≤ 258) :
    lengthSlots[len].toNat % 29 = Spec.slotOf Spec.lengthBase len := by
  have := (Spec.slotOk_length h1 h2).lt
  rw [lengthSlots.get len (by omega)]
  show (Spec.slotOf Spec.lengthBase len).toUInt8.toNat % 29 = _
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

public theorem distSlots_low {d : Nat} (h : d < 256) :
    distSlots[d].toNat % 30 = Spec.slotOf Spec.distBase (d + 1) := by
  have := (Spec.slotOk_dist (d := d + 1) (by omega) (by omega)).lt
  rw [distSlots.get d (by omega)]
  show (Spec.slotOf Spec.distBase (if d < 256 then d + 1 else (d - 256) * 128 + 1)).toUInt8.toNat %
    30 = _
  simp only [h, ↓reduceIte, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

public theorem distSlots_high {d : Nat} (h1 : 256 ≤ d) (h2 : d < 32768) :
    distSlots[256 + d / 128].toNat % 30 = Spec.slotOf Spec.distBase (d + 1) := by
  have := (Spec.slotOk_dist (d := d + 1) (by omega) (by omega)).lt
  rw [distSlots.get (256 + d / 128) (by omega)]
  show (Spec.slotOf Spec.distBase (if 256 + d / 128 < 256 then 256 + d / 128 + 1
    else (256 + d / 128 - 256) * 128 + 1)).toUInt8.toNat % 30 = _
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
  rw [toNat_ofNat_small (by omega), numBits_reverseBits, Spec.symbolBits, Spec.codeOf_fixedDist
    (by omega), Spec.getD_fixedDist (by omega)]

/-! ## Codes -/

/-- The fixed code of each literal and length symbol, as `fixedLitCodes` holds it: the code
reversed in its low bits and its length above bit 16. -/
public theorem fixedLitCodes_entry {sym : Nat} (h : sym < 288) :
    (fixedLitCodes[sym] % 65536).toNat = reverseBits (Spec.fixedLitCode sym) (Spec.fixedLitLength sym) ∧
      (fixedLitCodes[sym] / 65536 % 32).toNat = Spec.fixedLitLength sym := by
  have hlen : fixedLength sym = Spec.fixedLitLength sym := by
    unfold fixedLength Spec.fixedLitLength
    repeat' split
    all_goals omega
  have hcode : fixedCode sym = Spec.fixedLitCode sym := rfl
  have hl : Spec.fixedLitLength sym ≤ 9 := by
    unfold Spec.fixedLitLength
    repeat' split
    all_goals omega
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

set_option mp.autoProve false in
-- The fixed code of the literal or length symbol `sym`.
mp def putSymbol (w : &mut Sticky UInt8) (o : &mut BitOut) (t : &Tables) (sym : usize)
    requires sym < 288
    ensures w'.end = w.end ∧ (t.lit = fixedLitCodes →
      BitAppends ⟨w.ok, w.written, w.pos, o.bits.toNat, o.count.toNat⟩ w.end
        (Spec.symbolBits Spec.fixedLit sym) ⟨w'.ok, w'.written, w'.pos, o'.bits.toNat, o'.count.toNat⟩) :
    Unit := do
  let e := t.lit[sym]
  BitOut.put (&mut w) (&mut o) (e % 65536) (e / 65536 % 32)

mp prove putSymbol by
  mp_vcgen
  all_goals try simp only [putSymbol.Pre, BitOut.put.Pre, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
    and_self, ↓reduceIte, Window.start_lo, Window.start_hi,
    Slice.toList_toVector, Slice.toList_ofVector] at *
  -- the precondition of the write and the bounds of the windows hold on every path
  all_goals try (mp_split_hyps; subst_vars; (first | omega | (simp_all; done) | grind [sizeMax]); done)
  -- the write appends the fixed code that the table holds
  case post =>
    have key := BitAppends.ofPut h_put
    have hend := h_put.2.2.2
    clear h_put
    simp only [putSymbol.Post]
    mp_split_hyps
    simp only [Window.pos, Window.end] at hend key ⊢
    refine ⟨by omega, fun hlit => ?_⟩
    rw [hlit, numBits_fixedLitCodes ‹sym < 288›] at key
    -- the writer's slice and windows before and after the call are the caller's
    refine key.congr ?_ (by omega) ?_ <;>
      simp only [*]

/-- A word subtracted from a number below `2 ^ 64` that it does not exceed. -/
public theorem toNat_ofNat_sub {x : Nat} {e : UInt64} (hx : x < 2 ^ 64) (h : e.toNat ≤ x) :
    (UInt64.ofNat x - e).toNat = x - e.toNat := by
  have hle : e ≤ UInt64.ofNat x := UInt64.le_iff_toNat_le.mpr (by rw [toNat_ofNat_small hx]; exact h)
  rw [UInt64.toNat_sub_of_le _ _ hle, toNat_ofNat_small hx]

/-- The extra bits of a length, as `putCopy` sends them from `lengthCodes`. -/
public theorem lengthExtra_bits {len i : Nat} (h1 : 3 ≤ len) (h2 : len ≤ 258) (hi : i < 29)
    (hs : i = Spec.slotOf Spec.lengthBase len) :
    Spec.numBits (UInt64.ofNat len - lengthCodes[i] % 65536).toNat (lengthCodes[i] / 65536 % 32).toNat =
      Spec.numBits (len - Spec.lengthBase.getD (Spec.slotOf Spec.lengthBase len) 0)
        (Spec.lengthExtra.getD (Spec.slotOf Spec.lengthBase len) 0) := by
  have hb := (Spec.slotOk_length h1 h2).baseLe
  rw [← hs] at hb ⊢
  have he := lengthCodes_entry hi
  rw [he.2, toNat_ofNat_sub (by omega) (by rw [he.1]; exact hb), he.1]

/-- The extra bits of a distance, as `putCopy` sends them from `distCodes`. -/
public theorem distExtra_bits {dist j : Nat} (h1 : 1 ≤ dist) (h2 : dist ≤ 32768) (hj : j < 30)
    (hs : j = Spec.slotOf Spec.distBase dist) :
    Spec.numBits (UInt64.ofNat dist - distCodes[j] % 65536).toNat (distCodes[j] / 65536 % 32).toNat =
      Spec.numBits (dist - Spec.distBase.getD (Spec.slotOf Spec.distBase dist) 0)
        (Spec.distExtra.getD (Spec.slotOf Spec.distBase dist) 0) := by
  have hb := (Spec.slotOk_dist h1 h2).baseLe
  rw [← hs] at hb ⊢
  have he := distCodes_entry hj
  rw [he.2, toNat_ofNat_sub (by omega) (by rw [he.1]; exact hb), he.1]

/-- The code of a distance symbol, as `putCopy` sends it from `fixedDistCodes`. -/
public theorem distSymbol_bits {dist j : Nat} (hj : j < 30) (hs : j = Spec.slotOf Spec.distBase dist) :
    Spec.numBits fixedDistCodes[j].toNat 5 = Spec.symbolBits Spec.fixedDist (Spec.slotOf Spec.distBase dist) := by
  subst hs
  exact numBits_fixedDistCodes hj

public theorem distSlot_near {dist : Nat} (h1 : 1 ≤ dist) (h : dist - 1 < 256) :
    distSlots[dist - 1].toNat % 30 = Spec.slotOf Spec.distBase dist := by
  have := distSlots_low h
  rwa [Nat.sub_add_cancel h1] at this

public theorem distSlot_far {dist : Nat} (h1 : 1 ≤ dist) (h2 : dist ≤ 32768) (h : ¬dist - 1 < 256) :
    distSlots[256 + (dist - 1) / 128].toNat % 30 = Spec.slotOf Spec.distBase dist := by
  have := distSlots_high (d := dist - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel h1] at this

set_option mp.autoProve false in
-- A copy of `len` bytes from `dist` bytes back: its length code and extra bits, then its
-- distance code and extra bits.
mp def putCopy (w : &mut Sticky UInt8) (o : &mut BitOut) (t : &Tables) (len : usize) (dist : usize)
    requires 3 ≤ len ∧ len ≤ 258 ∧ 1 ≤ dist ∧ dist ≤ 32768
    ensures w'.end = w.end ∧ (TablesOk t →
      BitAppends ⟨w.ok, w.written, w.pos, o.bits.toNat, o.count.toNat⟩ w.end
        (Spec.tokenBits Spec.fixedLit Spec.fixedDist (.copy len dist))
        ⟨w'.ok, w'.written, w'.pos, o'.bits.toNat, o'.count.toNat⟩) : Unit := do
  let i := t.lenSlot[len].toUsize % 29
  putSymbol (&mut w) (&mut o) (&t) (257 + i)
  let lc := t.lens[i]
  BitOut.put (&mut w) (&mut o) (len.toUInt64 -% lc % 65536) (lc / 65536 % 32)
  let d := dist - 1
  let j := (if d < 256 then t.distSlot[d] else t.distSlot[256 + d / 128]).toUsize % 30
  BitOut.put (&mut w) (&mut o) t.dist[j] 5
  let dc := t.dists[j]
  BitOut.put (&mut w) (&mut o) (dist.toUInt64 -% dc % 65536) (dc / 65536 % 32)

mp prove putCopy by
  mp_vcgen
  all_goals try simp only [putCopy.Pre, putSymbol.Pre, BitOut.put.Pre, Nat.zero_add, Nat.add_zero,
    Nat.sub_zero, and_self, ↓reduceIte, Window.start_lo, Window.start_hi,
    Slice.toList_toVector, Slice.toList_ofVector] at *
  all_goals try (mp_split_hyps; subst_vars; (first | omega | (simp_all; done) | grind [sizeMax]); done)
  case post.then =>
    have hd := of_decide_eq_true h_then
    have k1 := h_putSymbol
    have k2 := BitAppends.ofPut h_put
    have e2 := h_put.2.2.2
    have k3 := BitAppends.ofPut h_put_2
    have e3 := h_put_2.2.2.2
    have k4 := BitAppends.ofPut h_put_3
    have e4 := h_put_3.2.2.2
    clear h_put h_put_2 h_put_3 h_putSymbol
    simp only [putSymbol.Post, putCopy.Post] at k1 ⊢
    obtain ⟨e1, k1⟩ := k1
    mp_split_hyps
    simp only [Window.pos, Window.end] at e1 e2 e3 e4 k1 k2 k3 k4 ⊢
    refine ⟨by omega, fun ht => ?_⟩
    have k1 := k1 ht.lit
    simp only [ht.lens, ht.lenSlot, ht.dist, ht.distSlot, ht.dists] at k1 k2 k3 k4
    have hs1 := lengthSlots_entry (len := len) (by omega) (by omega)
    have hs3 := distSlot_near (dist := dist) (by omega) hd
    rw [hs1] at k1
    rw [lengthExtra_bits (by omega) (by omega) (by omega) hs1] at k2
    simp only [UInt64.reduceToNat] at k3
    rw [distSymbol_bits (by omega) hs3] at k3
    rw [distExtra_bits (by omega) (by omega) (by omega) hs3] at k4
    simp only [Spec.tokenBits]
    simp only [*] at k1 k2 k3 k4 ⊢
    exact ((k1.trans k2).trans k3).trans k4
  case post.else =>
    have hd := fun h => h_else (decide_eq_true h)
    have k1 := h_putSymbol
    have k2 := BitAppends.ofPut h_put
    have e2 := h_put.2.2.2
    have k3 := BitAppends.ofPut h_put_2
    have e3 := h_put_2.2.2.2
    have k4 := BitAppends.ofPut h_put_3
    have e4 := h_put_3.2.2.2
    clear h_put h_put_2 h_put_3 h_putSymbol
    simp only [putSymbol.Post, putCopy.Post] at k1 ⊢
    obtain ⟨e1, k1⟩ := k1
    mp_split_hyps
    simp only [Window.pos, Window.end] at e1 e2 e3 e4 k1 k2 k3 k4 ⊢
    refine ⟨by omega, fun ht => ?_⟩
    have k1 := k1 ht.lit
    simp only [ht.lens, ht.lenSlot, ht.dist, ht.distSlot, ht.dists] at k1 k2 k3 k4
    have hs1 := lengthSlots_entry (len := len) (by omega) (by omega)
    have hs3 := distSlot_far (dist := dist) (by omega) (by omega) hd
    rw [hs1] at k1
    rw [lengthExtra_bits (by omega) (by omega) (by omega) hs1] at k2
    simp only [UInt64.reduceToNat] at k3
    rw [distSymbol_bits (by omega) hs3] at k3
    rw [distExtra_bits (by omega) (by omega) (by omega) hs3] at k4
    simp only [Spec.tokenBits]
    simp only [*] at k1 k2 k3 k4 ⊢
    exact ((k1.trans k2).trans k3).trans k4

/-! ## Blocks -/

-- The bytes of `src` as one block of fixed codes, which is not the last, written after the bits
-- `o` holds; gives the number of bytes written, or an error when `dst` is too short.
mp def fixedBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 16384)) (t : &Tables)
    (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires src.len ≤ 65535 :
    Result Unit usize := do
  let len := src.len
  let mut w := dst.sticky
  BitOut.put (&mut w) (&mut o) 2 3
  let mut pos : usize := 0
  for _ in 0...<min len 65535 do
    if pos > len || len - pos < 8 then break
    let v := Lz4.read4 src pos
    let h := ((v *% 2654435761) >>> 18) % 16384
    let cand := hashes[h.toUsize]
    hashes[h.toUsize] := pos.toUInt64
    if cand < pos.toUInt64 && pos.toUInt64 - cand ≤ 32768 && Lz4.read4 src cand.toUsize == v then
      let limit := if len - pos < 258 then len - pos else 258
      let mlen := Lz4.matchLength src cand.toUsize pos limit
      putCopy (&mut w) (&mut o) (&t) mlen (pos - cand.toUsize)
      pos := pos + mlen
    else
      putSymbol (&mut w) (&mut o) (&t) src[pos].toUsize
      pos := pos + 1
  if pos ≤ len then
    for k in 0...<min (len - pos) 8 do
      putSymbol (&mut w) (&mut o) (&t) src[pos + k].toUsize
  putSymbol (&mut w) (&mut o) (&t) 256
  w.finish

-- The bytes of `src` as one stored block, the last one when `last` holds.
mp def storedBlock (src : &[UInt8]) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) (last : Bool)
    requires src.len ≤ 65535 : Result Unit usize := do
  let mut w := dst.sticky
  BitOut.put (&mut w) (&mut o) (if last then 1 else 0) 3
  BitOut.flush (&mut w) (&mut o)
  let n := src.len.toUInt64
  w.put (n % 256).toUInt8
  w.put (n / 256).toUInt8
  w.put ((n ^^^ 65535) % 256).toUInt8
  w.put ((n ^^^ 65535) / 256 % 256).toUInt8
  for k in 0...<min src.len 65535 do
    w.put src[k]
  w.finish

-- One block of the first `len` bytes of `raw`, the shorter of their fixed codes and the bytes
-- stored, into `dst`; gives the number of bytes written.
public mp def packBlock (raw : &(Arr UInt8 65535)) (len : usize) (hashes : &mut (Arr UInt64 16384))
    (t : &Tables) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires len ≤ 65535 :
    usize := do
  let saved := o
  match fixedBlock (&raw[0...<len]) (&mut hashes) (&t) (&mut o) (&mut dst) with
  | ok k => if k ≤ len + 5 then return k
  | err _ => ()
  o := saved
  match storedBlock (&raw[0...<len]) (&mut o) (&mut dst) false with
  | ok k => return k
  | err _ => return 0

-- An empty last block of fixed codes, the bits left padded to a byte, and the gzip trailer of
-- the CRC `crc`, before its final complement, and the length `size`; gives the number of bytes
-- written.
public mp def finishStream (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) (crc : UInt64) (size : UInt64) :
    usize := do
  let mut w := dst.sticky
  BitOut.put (&mut w) (&mut o) 3 3
  BitOut.put (&mut w) (&mut o) 0 7
  BitOut.flush (&mut w) (&mut o)
  let check := (crc ^^^ 4294967295) % 4294967296
  for k in 0...<4 do
    w.put (check >>> (8 * k.toUInt64) % 256).toUInt8
  for k in 0...<4 do
    w.put (size >>> (8 * k.toUInt64) % 256).toUInt8
  match w.finish with
  | ok k => return k
  | err _ => return 0

end Millipede.Examples.Deflate

mp unit
