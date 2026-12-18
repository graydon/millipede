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
  t.lit := fixedLitCodes.make ()
  t.dist := fixedDistCodes.make ()
  t.lenSlot := lengthSlots.make ()
  t.distSlot := distSlots.make ()
  t.lens := lengthCodes.make ()
  t.dists := distCodes.make ()

mp prove tables by
  mp_vcgen
  all_goals try exact trivial
  case post =>
    simp only [tables.Post, fixedLitCodes.make.Post, fixedDistCodes.make.Post,
      lengthSlots.make.Post, distSlots.make.Post, lengthCodes.make.Post,
      distCodes.make.Post] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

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
mp def putSymbol (w : &mut StickyWriter UInt8) (o : &mut BitOut) (t : &Tables) (sym : usize)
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
mp def putCopy (w : &mut StickyWriter UInt8) (o : &mut BitOut) (t : &Tables) (len : usize)
    (dist : usize)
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

/-- What the hash loop of `fixedBlock` keeps: the position `pos` stays inside `src`, either
`pos` stays at least `stepIdx` or at most seven bytes remain, the writer's end stays `wend`,
and when `TablesOk t` holds, valid tokens expanding to `src.take pos` have been appended to `s₀`.
This is proof-only evidence. -/
public structure FixedSearchInv (src : List UInt8) (t : Tables) (s₀ : BitState) (wend : Nat)
    (stepIdx pos : Nat) (wOk : Bool) (wOut : List Nat) (wPos wHi : Nat) (o : BitOut) : Prop where
  /-- the search position is within the input -/
  posLe : pos ≤ src.length
  /-- each iteration advances the search position unless fewer than eight bytes remain -/
  progress : stepIdx ≤ pos ∨ src.length - pos < 8
  /-- the writer's end stays where it started -/
  atEnd : wHi = wend
  /-- when the tables hold, valid tokens expanding to the input so far were written -/
  appends : TablesOk t → ∃ tokens : List Spec.Token,
    Spec.Valid [] tokens ∧ Spec.expand [] tokens = src.take pos ∧
    BitAppends s₀ wend (tokens.flatMap (Spec.tokenBits Spec.fixedLit Spec.fixedDist))
      ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩

public theorem FixedSearchInv.init {src : List UInt8} {t : Tables} {wOk : Bool} {wOut : List Nat}
    {wPos wend : Nat} {o : BitOut} :
    FixedSearchInv src t ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩ wend
      0 0 wOk wOut wPos wend o :=
  ⟨Nat.zero_le _, Or.inl (Nat.le_refl _), rfl, fun _ =>
    ⟨[], trivial, rfl, BitAppends.refl o.small⟩⟩

public theorem FixedSearchInv.stepLiteral {src : List UInt8} {t : Tables} {s₀ : BitState}
    {wend stepIdx pos : Nat} {wOk wOk' : Bool} {wOut wOut' : List Nat}
    {wPos wPos' wHi wHi' : Nat} {o o' : BitOut}
    (h : FixedSearchInv src t s₀ wend stepIdx pos wOk wOut wPos wHi o)
    (hlt : pos < src.length) (hend : wHi' = wHi)
    (hput : t.lit = fixedLitCodes →
      BitAppends ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩ wHi
        (Spec.symbolBits Spec.fixedLit src[pos].toNat)
        ⟨wOk', wOut', wPos', o'.bits.toNat, o'.count.toNat⟩) :
    FixedSearchInv src t s₀ wend (stepIdx + 1) (pos + 1) wOk' wOut' wPos' wHi' o' := by
  refine ⟨hlt, ?_, hend.trans h.atEnd, fun ht => ?_⟩
  · rcases h.progress with hp | hp
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · obtain ⟨tokens, hv, hexp, happ⟩ := h.appends ht
    refine ⟨tokens ++ [.literal src[pos]],
      Spec.valid_append [] tokens [.literal src[pos]] hv (by simp [Spec.Valid]), ?_, ?_⟩
    · rw [Spec.expand_append, hexp, Spec.expand, Spec.expand, List.take_add_one,
        List.getElem?_eq_getElem hlt]
      rfl
    · rw [List.flatMap_append, List.flatMap_singleton]
      exact happ.trans ((hput ht.lit).congr rfl h.atEnd rfl)

public theorem FixedSearchInv.stepCopy {src : List UInt8} {t : Tables} {s₀ : BitState}
    {wend stepIdx pos cand mlen : Nat} {wOk wOk' : Bool} {wOut wOut' : List Nat}
    {wPos wPos' wHi wHi' : Nat} {o o' : BitOut}
    (h : FixedSearchInv src t s₀ wend stepIdx pos wOk wOut wPos wHi o)
    (hcand : cand < pos) (hdist : 1 ≤ pos - cand ∧ pos - cand ≤ 32768)
    (hquad : Lz4.Enc.quad src cand = Lz4.Enc.quad src pos)
    (h4 : 4 ≤ mlen) (hlimit : mlen ≤ src.length - pos ∧ mlen ≤ 258)
    (hagree : ∀ j, 4 ≤ j → j < mlen → src[cand + j]? = src[pos + j]?)
    (hend : wHi' = wHi)
    (hput : TablesOk t →
      BitAppends ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩ wHi
        (Spec.tokenBits Spec.fixedLit Spec.fixedDist (.copy mlen (pos - cand)))
        ⟨wOk', wOut', wPos', o'.bits.toNat, o'.count.toNat⟩) :
    FixedSearchInv src t s₀ wend (stepIdx + 1) (pos + mlen) wOk' wOut' wPos' wHi' o' := by
  refine ⟨by omega, ?_, hend.trans h.atEnd, fun ht => ?_⟩
  · rcases h.progress with hp | hp
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · obtain ⟨tokens, hv, hexp, happ⟩ := h.appends ht
    have hpos : pos ≤ src.length := h.posLe
    have hvalidTok : Spec.Valid (Spec.expand [] tokens) [.copy mlen (pos - cand)] := by
      rw [hexp]
      simp only [Spec.Valid, List.length_take, Nat.min_eq_left hpos]
      exact ⟨by omega, hlimit.2, hdist.1, hdist.2, by omega, trivial⟩
    refine ⟨tokens ++ [.copy mlen (pos - cand)],
      Spec.valid_append [] tokens [.copy mlen (pos - cand)] hv hvalidTok, ?_, ?_⟩
    · rw [Spec.expand_append, hexp, Spec.expand, Spec.expand]
      exact Spec.copy_take hcand (by omega)
        (Lz4.Enc.agree_of_quad hquad hcand (by omega) hagree)
    · rw [List.flatMap_append, List.flatMap_singleton]
      exact happ.trans ((hput ht).congr rfl h.atEnd rfl)

public theorem FixedSearchInv.stepTok {src : List UInt8} {t : Tables} {s₀ : BitState}
    {wend stepIdx pos pos' : Nat} {wOk wOk' : Bool} {wOut wOut' : List Nat}
    {wPos wPos' wHi wHi' : Nat} {o o' : BitOut}
    (h : FixedSearchInv src t s₀ wend stepIdx pos wOk wOut wPos wHi o)
    (hgt : pos < pos') (hle : pos' ≤ src.length) (hend : wHi' = wHi)
    (htok : TablesOk t → ∃ tok : Spec.Token,
      Spec.Valid (src.take pos) [tok] ∧ Spec.expand (src.take pos) [tok] = src.take pos' ∧
      BitAppends ⟨wOk, wOut, wPos, o.bits.toNat, o.count.toNat⟩ wHi
        (Spec.tokenBits Spec.fixedLit Spec.fixedDist tok)
        ⟨wOk', wOut', wPos', o'.bits.toNat, o'.count.toNat⟩) :
    FixedSearchInv src t s₀ wend (stepIdx + 1) pos' wOk' wOut' wPos' wHi' o' := by
  refine ⟨hle, ?_, hend.trans h.atEnd, fun ht => ?_⟩
  · rcases h.progress with hp | hp
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · obtain ⟨tokens, hv, hexp, happ⟩ := h.appends ht
    obtain ⟨tok, hvt, hexpt, hput⟩ := htok ht
    refine ⟨tokens ++ [tok], Spec.valid_append [] tokens [tok] hv (by rwa [hexp]), ?_, ?_⟩
    · rw [Spec.expand_append, hexp, hexpt]
    · rw [List.flatMap_append, List.flatMap_singleton]
      exact happ.trans (hput.congr rfl h.atEnd rfl)

set_option mp.autoProve false in
-- Emits a copy at `pos` from `cand` when the four bytes at `cand` match `v`, or the byte at
-- `pos` as a literal otherwise; returns the new position.
private mp def fixedEmitMatch (src : &[UInt8]) (t : &Tables) (w : &mut StickyWriter UInt8)
    (o : &mut BitOut) (cand pos : usize) (v : UInt64)
    requires cand < pos ∧ pos - cand ≤ 32768 ∧ pos + 8 ≤ src.len ∧ src.len ≤ 65535 ∧
      v = Lz4.Enc.quad src.toList pos
    ensures pos < result ∧ result ≤ src.len ∧ w'.end = w.end ∧
      (TablesOk t → ∃ tok : Spec.Token,
        Spec.Valid (src.toList.take pos) [tok] ∧
        Spec.expand (src.toList.take pos) [tok] = src.toList.take result ∧
        BitAppends ⟨w.ok, w.written, w.pos, o.bits.toNat, o.count.toNat⟩ w.end
          (Spec.tokenBits Spec.fixedLit Spec.fixedDist tok)
          ⟨w'.ok, w'.written, w'.pos, o'.bits.toNat, o'.count.toNat⟩) : usize := do
  if Lz4.read4 src cand == v then
    let limit := if src.len - pos < 258 then src.len - pos else 258
    let mlen := Lz4.matchLength src cand pos limit
    putCopy (&mut w) (&mut o) (&t) mlen (pos - cand)
    return pos + mlen
  else
    putSymbol (&mut w) (&mut o) (&t) src[pos].toUsize
    return pos + 1

mp prove fixedEmitMatch by
  mp_vcgen
  all_goals try exact trivial
  all_goals try (
    fail_if_success unfold fixedEmitMatch.Post
    mp_split_hyps
    simp only [fixedEmitMatch.Pre, Lz4.read4.Pre, Lz4.matchLength.Pre, Lz4.matchLength.Post,
      putCopy.Pre, putSymbol.Pre, Slice.toList_ofVector, Slice.toList_toVector, Slice.len,
      Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero, Nat.sub_zero, sizeMax] at *
    subst_vars
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  all_goals
    mp_split_hyps
    simp only [fixedEmitMatch.Pre, fixedEmitMatch.Post, Lz4.read4.Post, Lz4.matchLength.Post,
      putCopy.Post, putSymbol.Post, Slice.toList_ofVector, Slice.toList_toVector, Slice.len,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
      Nat.sub_zero, beq_iff_eq, and_self, ↓reduceIte, decide_eq_true_eq] at *
  case post.then.then | post.then.else =>
    obtain ⟨h4, hlim, hagree⟩ := h_matchLength
    refine ⟨by omega, by omega, by omega, fun ht => ?_⟩
    have hquad : Lz4.Enc.quad src.toList cand = Lz4.Enc.quad src.toList pos := by
      rw [← h_pre.2.2.2.2.1, ← h_then]
      simpa only [*] using h_read4.symm
    have hagree' : ∀ j, 4 ≤ j → j < r → src.toList[cand + j]? = src.toList[pos + j]? :=
      fun j hj1 hj2 => by simpa only [*] using hagree j hj1 hj2
    refine ⟨.copy r (pos - cand), ?_, ?_,
        (h_putCopy.2 ht).congr (by simp only [*, written]) (by omega)
          (by simp only [*, written])⟩
    · simp only [Spec.Valid, List.length_take, Nat.min_eq_left (by omega : pos ≤ src.toList.length)]
      exact ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
    · exact Spec.copy_take h_pre.1 (by omega)
        (Lz4.Enc.agree_of_quad hquad h_pre.1 (by omega) hagree')
  case post.else =>
    refine ⟨by omega, by omega, by omega, fun ht => ?_⟩
    refine ⟨.literal src.toList[pos], trivial, ?_, ?_⟩
    · rw [Spec.expand, Spec.expand, List.take_add_one,
        List.getElem?_eq_getElem (by omega : pos < src.toList.length)]
      rfl
    · simpa [*, Slice.toVector, Spec.tokenBits] using
        (h_putSymbol.2 ht.lit).congr (by simp only [*, written]) (by omega)
          (by simp only [*, written])

set_option mp.autoProve false in
-- The greedy hash search of `fixedBlock`: writes fixed-code literals and copies up to the last
-- seven bytes of `src` and returns the position reached.
private mp def fixedSearch (src : &[UInt8]) (hashes : &mut (Arr UInt64 16384)) (t : &Tables)
    (w : &mut StickyWriter UInt8) (o : &mut BitOut) requires src.len ≤ 65535
    ensures result ≤ src.len ∧ src.len - result < 8 ∧ w'.end = w.end ∧
      (TablesOk t → ∃ tokens : List Spec.Token,
        Spec.Valid [] tokens ∧ Spec.expand [] tokens = src.toList.take result ∧
        BitAppends ⟨w.ok, w.written, w.pos, o.bits.toNat, o.count.toNat⟩ w.end
          (tokens.flatMap (Spec.tokenBits Spec.fixedLit Spec.fixedDist))
          ⟨w'.ok, w'.written, w'.pos, o'.bits.toNat, o'.count.toNat⟩) : usize := do
  let len := src.len
  let mut pos : usize := 0
  for _ in 0...<min len 65535 invariant pref _ =>
      FixedSearchInv src.toList t
        ⟨w_ok, written (w_data.toList.map UInt8.toNat) w.lo, w.lo, o.bits.toNat, o.count.toNat⟩
        w.hi pref.length pos' w_ok' (written (w_data'.toList.map UInt8.toNat) w'.lo) w'.lo w'.hi o' do
    if pos + 8 > len then break
    let v := Lz4.read4 src pos
    let h := ((v *% 2654435761) >>> 18) % 16384
    let cand := hashes[h.toUsize]
    hashes[h.toUsize] := pos.toUInt64
    if cand < pos.toUInt64 && pos.toUInt64 - cand ≤ 32768 then
      pos := fixedEmitMatch src (&t) (&mut w) (&mut o) cand.toUsize pos v
    else
      putSymbol (&mut w) (&mut o) (&t) src[pos].toUsize
      pos := pos + 1
  pos

mp prove fixedSearch by
  mp_vcgen
  all_goals try exact trivial
  all_goals try contradiction
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try (
    fail_if_success apply FixedSearchInv.mk
    fail_if_success refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    try (have := hinv.posLe; have := hinv.progress; have := hinv.atEnd; clear hinv)
    mp_split_hyps
    simp only [fixedSearch.Pre, fixedEmitMatch.Pre, Lz4.read4.Pre, Lz4.read4.Post,
      putSymbol.Pre, Slice.toList_ofVector, Slice.toList_toVector, Slice.len,
      Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, UInt64.toNat_mod,
      UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.reduceToNat, UInt64.lt_iff_toNat_lt,
      decide_eq_true_eq, Nat.not_lt, and_self, ↓reduceIte, sizeMax_eq] at *
    try contradiction
    try rw [UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr (by try rw [UInt64.toNat_ofNat']; omega))] at h_then_2
    try simp only [UInt64.toNat_ofNat'] at h_then_2
    try have := UInt8.toNat_lt src.toVector[pos']
    first
      | omega
      | (exfalso; omega)
      | (refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, by omega⟩
         · simpa only [*] using (by omega : pos' + 8 ≤ src.toList.length)
         · simpa only [*] using (by omega : src.toList.length ≤ 65535)
         · simpa only [*] using h_read4)
      | (try clear h_read4
         try clear h_fixedEmitMatch
         try clear h_putSymbol
         try clear hashes
         try clear hashes'
         try clear t
         try clear o
         try clear o'
         grind [sizeMax]))
  all_goals
    mp_split_hyps
    simp only [fixedSearch.Pre, fixedSearch.Post, fixedEmitMatch.Post, putSymbol.Post,
      Slice.toList_ofVector, Slice.toList_toVector, Slice.len, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      Scalar.toNat_usize, Scalar.toNat_u64, Millipede.length_range_usize, decide_eq_true_eq,
      Nat.not_lt, and_self, ↓reduceIte, List.length_append, List.length_singleton] at *
  case loop_entry => exact FixedSearchInv.init
  case loop_step.then =>
    have := hinv.posLe
    have := hinv.progress
    exact ⟨by omega, Or.inr (by omega), hinv.atEnd, hinv.appends⟩
  case loop_step.else.then =>
    have := hinv.posLe
    exact ⟨by omega, Or.inr (by omega), hinv.atEnd, hinv.appends⟩
  case loop_step.else.else.then.then =>
    obtain ⟨hgt, hle, hend, htok⟩ := h_fixedEmitMatch
    refine hinv.stepTok hgt (by simpa only [*] using hle) (by omega) fun ht => ?_
    obtain ⟨tok, hv, hexp, happ⟩ := htok ht
    refine ⟨tok, by simpa only [*] using hv, by simpa only [*] using hexp,
      happ.congr (by simp only [*, written]) (by omega) (by simp only [*, written])⟩
  case loop_step.else.else.then.else | loop_step.else.else.else.else =>
    refine hinv.stepLiteral (by omega) (by omega) fun hlit => ?_
    simpa only [*, Slice.toVector, Vector.getElem_mk, List.getElem_toArray] using
      (h_putSymbol.2 hlit).congr (by simp only [*, written]) (by omega) (by simp only [*, written])
  all_goals
    have := hinv.posLe
    have := hinv.progress
    exact ⟨by omega, by omega, hinv.atEnd, hinv.appends⟩

set_option mp.autoProve false in
-- The last bytes of `src` from `pos`, written as literals.
private mp def fixedTail (src : &[UInt8]) (pos : usize) (t : &Tables) (w : &mut StickyWriter UInt8)
    (o : &mut BitOut) requires pos ≤ src.len ∧ src.len - pos < 8 ∧ src.len ≤ 65535
    ensures w'.end = w.end ∧ (t.lit = fixedLitCodes →
      BitAppends ⟨w.ok, w.written, w.pos, o.bits.toNat, o.count.toNat⟩ w.end
        ((Spec.literalTokens (src.toList.drop pos)).flatMap (Spec.tokenBits Spec.fixedLit Spec.fixedDist))
        ⟨w'.ok, w'.written, w'.pos, o'.bits.toNat, o'.count.toNat⟩) : Unit := do
  for k in 0...<min (src.len - pos) 8 invariant pref _ =>
      w'.hi = w.hi ∧ (t.lit = fixedLitCodes →
        BitAppends
          ⟨w_ok, written (w_data.toList.map UInt8.toNat) w.lo, w.lo, o.bits.toNat, o.count.toNat⟩
          w.hi
          ((Spec.literalTokens ((src.toList.drop pos).take (min pref.length (src.len - pos)))).flatMap
            (Spec.tokenBits Spec.fixedLit Spec.fixedDist))
          ⟨w_ok', written (w_data'.toList.map UInt8.toNat) w'.lo, w'.lo, o'.bits.toNat, o'.count.toNat⟩) do
    putSymbol (&mut w) (&mut o) (&t) src[pos + k].toUsize

mp prove fixedTail by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try (
    fail_if_success unfold Spec.literalTokens
    fail_if_success unfold fixedTail.Post
    mp_split_hyps
    simp only [fixedTail.Pre, putSymbol.Pre, Slice.toList_ofVector, Slice.len,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, decide_eq_true_eq, sizeMax] at *
    subst_vars
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  case loop_entry.k =>
    simp only [fixedTail.Pre, Slice.len, Window.start_hi, Window.start_lo, Slice.toVector,
      Spec.literalTokens] at *
    exact ⟨trivial, fun _ => by simpa using BitAppends.refl o.small⟩
  case loop_step.k.then =>
    obtain ⟨hend, happ⟩ := hinv
    simp only [fixedTail.Pre, Slice.len, Millipede.length_range_usize, decide_eq_true_eq] at *
    refine ⟨hend, fun hlit => ?_⟩
    rw [show min 8 (src.toList.length - pos) = min pref.length (src.toList.length - pos) by omega]
    exact happ hlit
  case loop_step.k.else =>
    obtain ⟨hend, happ⟩ := hinv
    simp only [fixedTail.Pre, putSymbol.Post, Slice.toList_ofVector, Slice.len,
      Window.pos, Window.end, Nat.zero_add, Nat.add_zero, Nat.sub_zero, decide_eq_true_eq,
      and_self, ↓reduceIte, List.length_append, List.length_singleton] at *
    refine ⟨by omega, fun hlit => ?_⟩
    have hlt : pos + pref.length < src.toList.length := by omega
    have htake : (src.toList.drop pos).take (min (pref.length + 1) (src.toList.length - pos)) =
        (src.toList.drop pos).take (min pref.length (src.toList.length - pos)) ++
          [src.toList[pos + pref.length]] := by
      rw [show min (pref.length + 1) (src.toList.length - pos) = pref.length + 1 by omega,
        show min pref.length (src.toList.length - pos) = pref.length by omega,
        List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hlt]
      rfl
    have hbits : (Spec.literalTokens ((src.toList.drop pos).take
          (min (pref.length + 1) (src.toList.length - pos)))).flatMap
          (Spec.tokenBits Spec.fixedLit Spec.fixedDist) =
        (Spec.literalTokens ((src.toList.drop pos).take
          (min pref.length (src.toList.length - pos)))).flatMap
          (Spec.tokenBits Spec.fixedLit Spec.fixedDist) ++
        Spec.symbolBits Spec.fixedLit src.toList[pos + pref.length].toNat := by
      rw [htake]
      simp only [Spec.literalTokens, List.map_append, List.flatMap_append, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Spec.tokenBits]
    rw [hbits]
    have hs := h_putSymbol.2 hlit
    simpa [*, Slice.toVector, hsp.1, Spec.tokenBits] using
      (happ hlit).trans (hs.congr (by simp [*, written]) (by omega) (by simp [*, written]))
  case loop_exit.k =>
    obtain ⟨hend, happ⟩ := hinv
    simp only [fixedTail.Post, fixedTail.Pre, Slice.len, Millipede.length_range_usize] at *
    refine ⟨hend, fun hlit => ?_⟩
    rw [show min 8 (src.toList.length - pos) = src.toList.length - pos by omega,
      List.take_of_length_le (by simp)] at happ
    exact happ hlit

set_option mp.autoProve false in
-- The bytes of `src` as one block of fixed codes, which is not the last, written after the bits
-- `o` holds; gives the number of bytes written, or an error when `dst` is too short.
mp def fixedBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 16384)) (t : &Tables)
    (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires src.len ≤ 65535
    ensures ∀ k, result = ok k → k ≤ 81920 ∧ (TablesOk t →
      ∃ tokens : List Spec.Token, Spec.Valid [] tokens ∧ Spec.expand [] tokens = src.toList ∧
        BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920
          (Spec.Written.bits false (.fixed tokens))
          ⟨true, (dst'.toList.take k).map UInt8.toNat, k, o'.bits.toNat, o'.count.toNat⟩) :
    Result Unit usize := do
  let mut w := dst.stickyWriter
  BitOut.put (&mut w) (&mut o) 2 3
  let pos := fixedSearch src (&mut hashes) (&t) (&mut w) (&mut o)
  fixedTail src pos (&t) (&mut w) (&mut o)
  putSymbol (&mut w) (&mut o) (&t) 256
  w.finish

private theorem fixedBlock_combine {pos pos0 limit pos4 pos4' : Nat} {ok4 : Bool}
    {src src1 src2 out0 out4 outF : List UInt8}
    {oBits oCount bBits bCount : Nat} {tokens : List Spec.Token}
    (hv : Spec.Valid [] tokens)
    (hexp : Spec.expand [] tokens = src1.take pos)
    (hfull : BitAppends ⟨true, written (out0.map UInt8.toNat) pos0, pos0, oBits, oCount⟩ limit
      ((([false, true, false] ++ tokens.flatMap (Spec.tokenBits Spec.fixedLit Spec.fixedDist)) ++
          (Spec.literalTokens (src2.drop pos)).flatMap
            (Spec.tokenBits Spec.fixedLit Spec.fixedDist)) ++
        Spec.symbolBits Spec.fixedLit 256)
      ⟨ok4, written (out4.map UInt8.toNat) pos4, pos4, bBits, bCount⟩)
    (hok4 : ok4 = true)
    (hsrc1 : src1 = src) (hsrc2 : src2 = src) (hpos0 : pos0 = 0) (hlim : limit = 81920)
    (hpos4 : pos4 = pos4') (hout4 : out4 = outF) :
    ∃ tokens', Spec.Valid [] tokens' ∧ Spec.expand [] tokens' = src ∧
      BitAppends ⟨true, [], 0, oBits, oCount⟩ 81920
        (Spec.Written.bits false (.fixed tokens'))
        ⟨true, (outF.take pos4').map UInt8.toNat, pos4', bBits, bCount⟩ := by
  rw [hsrc1] at hexp
  rw [hsrc2] at hfull
  subst hok4 hpos0 hlim hpos4 hout4
  refine ⟨tokens ++ Spec.literalTokens (src.drop pos),
    Spec.valid_append [] tokens _ hv (Spec.valid_literalTokens _ _), ?_, ?_⟩
  · rw [Spec.expand_append]
    simpa [Spec.expand_literalTokens, List.take_append_drop] using
      congrArg (· ++ src.drop pos) hexp
  · simp only [Spec.Written.bits, Spec.fixedBlockBits, List.flatMap_append, List.append_assoc]
    simpa [written, List.map_take, List.append_assoc] using hfull

mp prove fixedBlock by
  mp_vcgen
  all_goals try exact trivial
  all_goals try (
    fail_if_success unfold fixedBlock.Post
    simp only [fixedBlock.Pre, BitOut.put.Pre, fixedSearch.Pre, fixedTail.Pre, putSymbol.Pre] at *
    try (have := h_fixedSearch.1; have := h_fixedSearch.2.1; clear h_fixedSearch)
    try clear h_fixedTail h_putSymbol h_put
    mp_split_hyps
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  case post.then =>
    intro k hk; cases hk
    have hwin := w.inside
    have ha1 := BitAppends.ofPut h_put
    have e1 := h_put.2.2.2
    obtain ⟨-, -, e2, ha2⟩ := h_fixedSearch
    obtain ⟨e3, ha3⟩ := h_fixedTail
    obtain ⟨e4, ha4⟩ := h_putSymbol
    simp only [Window.pos, Window.end, Nat.sub_zero, Slice.toList_ofVector,
      Slice.toList_toVector, Slice.len, UInt64.reduceToNat, and_self, ↓reduceIte,
      numBits_2_3] at *
    mp_split_hyps
    refine ⟨by omega, fun ht => ?_⟩
    obtain ⟨tokens, hv, hexp, hsearch⟩ := ha2 ht
    have htail := ha3 ht.lit
    have heob := ha4 ht.lit
    have hfull := ((ha1.trans (hsearch.congr (by simp only [*, written]) (by omega) rfl)).trans
      (htail.congr (by simp only [*, written]) (by omega) rfl)).trans
      (heob.congr (by simp only [*, written]) (by omega) rfl)
    refine fixedBlock_combine hv hexp hfull ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | omega | simp only [*]
  case post.else =>
    intro k hk; cases hk

set_option mp.autoProve false in
-- Writes the four length and negated-length bytes of a stored block.
private mp def putStoredHeader (len : usize) (w : &mut StickyWriter UInt8) requires len ≤ 65535
    ensures w'.end = w.end ∧
      (w_ok' → w_ok ∧ w'.written = w.written ++
        [(len % 256).toUInt8, (len / 256).toUInt8,
         ((len ^^^ 65535) % 256).toUInt8, ((len ^^^ 65535) / 256 % 256).toUInt8].map UInt8.toNat) ∧
      (w_ok → w.pos + 4 ≤ w.end → w_ok' ∧ w'.pos = w.pos + 4) : Unit := do
  let n := len.toUInt64
  w.put (n % 256).toUInt8
  w.put (n / 256).toUInt8
  w.put ((n ^^^ 65535) % 256).toUInt8
  w.put ((n ^^^ 65535) / 256 % 256).toUInt8

mp prove putStoredHeader by
  mp_vcgen
  all_goals try exact trivial
  all_goals try (
    fail_if_success unfold putStoredHeader.Post
    mp_split_hyps
    simp only [putStoredHeader.Pre, Lib.Writer.stickyPut.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
      Nat.sub_zero, Slice.toList_ofVector, Slice.toList_toVector, sizeMax] at *
    subst_vars
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  case post =>
    mp_split_hyps
    simp only [putStoredHeader.Pre, putStoredHeader.Post, Lib.Writer.stickyPut.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.toList_ofVector,
      Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte] at *
    obtain ⟨⟨hput1, hroom1, hend1⟩, -⟩ := h_stickyPut
    obtain ⟨⟨hput2, hroom2, hend2⟩, -⟩ := h_stickyPut_2
    obtain ⟨⟨hput3, hroom3, hend3⟩, -⟩ := h_stickyPut_3
    obtain ⟨⟨hput4, hroom4, hend4⟩, -⟩ := h_stickyPut_4
    have hlen : (UInt64.ofNat len).toNat = len := Nat.mod_eq_of_lt (by omega)
    have hxor : (UInt64.ofNat len ^^^ 65535).toNat = len ^^^ 65535 := by
      simp [UInt64.toNat_xor, hlen]
    have hb1 : (UInt64.ofNat len % 256).toUInt8.toNat = (len % 256).toUInt8.toNat := by
      simp [UInt64.toNat_toUInt8, UInt64.toNat_mod, hlen]
    have hb2 : (UInt64.ofNat len / 256).toUInt8.toNat = (len / 256).toUInt8.toNat := by
      simp [UInt64.toNat_toUInt8, UInt64.toNat_div, hlen]
    have hb3 : ((UInt64.ofNat len ^^^ 65535) % 256).toUInt8.toNat =
        ((len ^^^ 65535) % 256).toUInt8.toNat := by
      simp [UInt64.toNat_toUInt8, UInt64.toNat_mod, hxor]
    have hb4 : ((UInt64.ofNat len ^^^ 65535) / 256 % 256).toUInt8.toNat =
        ((len ^^^ 65535) / 256 % 256).toUInt8.toNat := by
      simp [UInt64.toNat_toUInt8, UInt64.toNat_div, UInt64.toNat_mod, hxor]
    refine ⟨by omega, fun hok4 => ?_, fun hok hroom => ?_⟩
    · obtain ⟨hok3, hw4⟩ := hput4 hok4
      obtain ⟨hok2, hw3⟩ := hput3 hok3
      obtain ⟨hok1, hw2⟩ := hput2 hok2
      obtain ⟨hok0, hw1⟩ := hput1 hok1
      simp only [written] at hw1 hw2 hw3 hw4
      refine ⟨hok0, ?_⟩
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.append_assoc, *]
    · obtain ⟨hok1, hp1⟩ := hroom1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := hroom2 hok1 (by omega)
      obtain ⟨hok3, hp3⟩ := hroom3 hok2 (by omega)
      obtain ⟨hok4, hp4⟩ := hroom4 hok3 (by omega)
      exact ⟨hok4, by omega⟩

set_option mp.autoProve false in
-- Appends the bytes of `src` through `w`.
private mp def putBytes (src : &[UInt8]) (w : &mut StickyWriter UInt8) requires src.len ≤ 65535
    ensures w'.end = w.end ∧
      (w_ok' → w_ok ∧ w'.written = w.written ++ src.toList.map UInt8.toNat) ∧
      (w_ok → w.pos + src.len ≤ w.end → w_ok' ∧ w'.pos = w.pos + src.len) : Unit := do
  for k in 0...<min src.len 65535 invariant pref _ =>
      w'.hi = w.hi ∧
      (w_ok' → w_ok ∧ written (w_data'.toList.map UInt8.toNat) w'.lo =
        written (w_data.toList.map UInt8.toNat) w.lo ++
          (src.toList.take (min pref.length src.len)).map UInt8.toNat) ∧
      (w_ok → w.lo + min pref.length src.len ≤ w.hi →
        w_ok' ∧ w'.lo = w.lo + min pref.length src.len) do
    w.put src[k]

mp prove putBytes by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try (
    fail_if_success unfold written
    fail_if_success unfold putBytes.Post
    mp_split_hyps
    simp only [putBytes.Pre, Slice.toList_ofVector, Slice.len,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, decide_eq_true_eq, sizeMax] at *
    subst_vars
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  case loop_entry.k =>
    simp only [Slice.len, Window.start_hi, Window.start_lo, Slice.toVector] at *
    exact ⟨trivial, fun hok => ⟨hok, by simp [written]⟩, fun hok _ => ⟨hok, rfl⟩⟩
  case loop_step.k.then =>
    obtain ⟨hend, hout, hroom⟩ := hinv
    simp only [putBytes.Pre, Slice.len, Millipede.length_range_usize, decide_eq_true_eq] at *
    rw [show min 65535 src.toList.length = min pref.length src.toList.length by omega]
    exact ⟨hend, hout, hroom⟩
  case loop_step.k.else =>
    obtain ⟨hend, hout, hroom⟩ := hinv
    obtain ⟨⟨hput, hputRoom, hputEnd⟩, -⟩ := h_stickyPut
    simp only [putBytes.Pre, Slice.toList_ofVector, Slice.len,
      Window.pos, Window.end, Nat.zero_add, Nat.add_zero,
      Nat.sub_zero, decide_eq_true_eq,
      and_self, ↓reduceIte, List.length_append, List.length_singleton] at *
    have hlt : pref.length < src.toList.length := by omega
    have htake : src.toList.take (min (pref.length + 1) src.toList.length) =
        src.toList.take (min pref.length src.toList.length) ++ [src.toList[pref.length]] := by
      rw [show min (pref.length + 1) src.toList.length = pref.length + 1 by omega,
        show min pref.length src.toList.length = pref.length by omega,
        List.take_add_one, List.getElem?_eq_getElem hlt]
      rfl
    refine ⟨by omega, fun hok' => ?_, fun hok hle => ?_⟩
    · obtain ⟨hokMid, hw⟩ := hput hok'
      obtain ⟨hok0, hw0⟩ := hout hokMid
      refine ⟨hok0, ?_⟩
      rw [htake, List.map_append, ← List.append_assoc, ← hw0]
      simpa [Slice.toVector, written, hsp.1, *] using hw
    · obtain ⟨hokMid, hpos⟩ := hroom hok (by omega)
      obtain ⟨hok', hpos'⟩ := hputRoom hokMid (by omega)
      exact ⟨hok', by omega⟩
  case loop_exit.k =>
    obtain ⟨hend, hout, hroom⟩ := hinv
    simp only [putBytes.Post, putBytes.Pre, Slice.len, Window.pos, Window.end,
      Millipede.length_range_usize] at *
    rw [show min 65535 src.toList.length = src.toList.length by omega] at hout hroom
    rw [List.take_of_length_le (by simp)] at hout
    exact ⟨hend, hout, hroom⟩

private theorem bitAppends_ofSticky {ok₁ ok₂ : Bool} {d₁ d₂ : List UInt8}
    {pos₁ pos₂ hi₁ hi₂ : Nat} {o : BitOut} {bytes : List UInt8}
    (hb : o.bits.toNat = 0) (hc : o.count.toNat = 0)
    (h : hi₂ = hi₁ ∧
      (ok₂ = true → ok₁ = true ∧ written (d₂.map UInt8.toNat) pos₂ =
        written (d₁.map UInt8.toNat) pos₁ ++ bytes.map UInt8.toNat) ∧
      (ok₁ = true → pos₁ + bytes.length ≤ hi₁ → ok₂ = true ∧ pos₂ = pos₁ + bytes.length)) :
    BitAppends ⟨ok₁, written (d₁.map UInt8.toNat) pos₁, pos₁, o.bits.toNat, o.count.toNat⟩ hi₁
      (Spec.bitsOf bytes)
      ⟨ok₂, written (d₂.map UInt8.toNat) pos₂, pos₂, o.bits.toNat, o.count.toNat⟩ :=
  BitAppends.ofBytes hb hc hb hc h.2.1 h.2.2

set_option mp.autoProve false in
-- The bytes of `src` as one stored block, the last one when `last` holds.
mp def storedBlock (src : &[UInt8]) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) (last : Bool)
    requires src.len ≤ 65535
    ensures ∃ k, result = ok k ∧ k ≤ 81920 ∧ o'.bits.toNat = 0 ∧ o'.count.toNat = 0 ∧
      BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920
        (Spec.Written.bits last (.stored ((8 - (o.count.toNat + 3) % 8) % 8) src.toList))
        ⟨true, (dst'.toList.take k).map UInt8.toNat, k, 0, 0⟩ : Result Unit usize := do
  let mut w := dst.stickyWriter
  BitOut.put (&mut w) (&mut o) (if last then 1 else 0) 3
  BitOut.flush (&mut w) (&mut o)
  putStoredHeader src.len (&mut w)
  putBytes src (&mut w)
  w.finish

mp prove storedBlock by
  mp_vcgen
  all_goals try exact trivial
  all_goals try (
    fail_if_success unfold storedBlock.Post
    mp_split_hyps
    simp only [storedBlock.Pre, BitOut.put.Pre, putStoredHeader.Pre,
      putBytes.Pre, Slice.toList_ofVector, Slice.toList_toVector, Slice.len,
      Nat.zero_add, Nat.sub_zero, sizeMax] at *
    subst_vars
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  all_goals
    have ha1 := BitAppends.ofPut h_put
    have hpe := h_put.2.2.2
    have ha2 := BitAppends.ofFlush h_flush
    obtain ⟨-, hb2, hc2, -, hfe⟩ := h_flush
    have ha3 := bitAppends_ofSticky hb2 hc2 h_putStoredHeader
    have heh := h_putStoredHeader.1
    have ha4 := bitAppends_ofSticky hb2 hc2 h_putBytes
    have heb := h_putBytes.1
    simp only [storedBlock.Pre, storedBlock.Post, BitOut.put.Post, Window.pos, Window.end,
      Nat.sub_zero, Slice.toList_ofVector, Slice.toList_toVector, Slice.len, UInt64.reduceToNat,
      Bool.not_eq_true, and_self, true_and, ↓reduceIte] at *
    mp_split_hyps
    have h4 : src.toList.length < 65536 := by omega
    have hbits : Spec.bitsOf [(src.toList.length % 256).toUInt8, (src.toList.length / 256).toUInt8,
          ((src.toList.length ^^^ 65535) % 256).toUInt8,
          ((src.toList.length ^^^ 65535) / 256 % 256).toUInt8] =
        Spec.numBits src.toList.length 16 ++ Spec.numBits (65535 - src.toList.length) 16 := by
      have hx := xor_65535 h4
      have hsplit4 : [(src.toList.length % 256).toUInt8, (src.toList.length / 256).toUInt8,
          ((src.toList.length ^^^ 65535) % 256).toUInt8,
          ((src.toList.length ^^^ 65535) / 256 % 256).toUInt8] =
        [(src.toList.length % 256).toUInt8, (src.toList.length / 256).toUInt8] ++
          [((65535 - src.toList.length) % 256).toUInt8,
           ((65535 - src.toList.length) / 256 % 256).toUInt8] := by simp [hx]
      rw [hsplit4, show Spec.bitsOf (_ ++ _) = Spec.bitsOf _ ++ Spec.bitsOf _ from
          List.flatMap_append, bitsOf_u16 h4, bitsOf_u16_mod (by omega)]
    rw [hbits] at ha3
    have hc1 := ha1.2.1
    simp only [Spec.length_numBits] at hc1
    have hif1 : Spec.numBits 1 3 = [true, false, false] := numBits_if_last_3 true
    have hif0 : Spec.numBits 0 3 = [false, false, false] := numBits_if_last_3 false
    have hsm := o.small
    have hall := (((ha1.trans (ha2.congr (by simp only [*, written]) (by omega) rfl)).trans
      (ha3.congr (by simp only [*, written]) (by omega) rfl)).trans
      (ha4.congr (by simp only [*, written]) (by omega) rfl))
    have hroom := hall.2.2 rfl (by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        Spec.length_numBits, Spec.length_bitsOf, *]
      omega)
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Spec.length_numBits, Spec.length_bitsOf, *] at hroom
  case post.then.then | post.else.then =>
    refine ⟨_, rfl, by omega, hb2, hc2, ?_⟩
    simpa only [Spec.Written.bits, Spec.storedBlockBits, hif1, hif0, hc1, hb2, hc2,
      written, List.take_zero, List.map_take, List.append_assoc, hroom.1, *] using
      hall.congr (by simp only [*, written, List.take_zero]) (by omega)
        (by simp only [*, written])
  case post.then.else | post.else.else =>
    exact False.elim (Bool.false_ne_true hroom.1)

set_option mp.autoProve false in
-- One block of the first `len` bytes of `raw`, the shorter of their fixed codes and the bytes
-- stored, into `dst`; gives the number of bytes written.
public mp def packBlock (raw : &(Arr UInt8 65535)) (len : usize) (hashes : &mut (Arr UInt64 16384))
    (t : &Tables) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires len ≤ 65535
    ensures result ≤ 81920 ∧ (TablesOk t → ∃ b : Spec.Written,
      Spec.BlockValid (raw.toList.take len) o'.count.toNat b ∧
      BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920 (b.bits false)
        ⟨true, (dst'.toList.take result).map UInt8.toNat, result, o'.bits.toNat, o'.count.toNat⟩) :
    usize := do
  let saved := o
  match fixedBlock (&raw[0...<len]) (&mut hashes) (&t) (&mut o) (&mut dst) with
  | ok k => if k ≤ len + 5 then return k
  | err _ => ()
  o := saved
  match storedBlock (&raw[0...<len]) (&mut o) (&mut dst) false with
  | ok k => return k
  | err _ => return 0

mp prove packBlock by
  mp_vcgen
  all_goals try exact trivial
  all_goals try (
    fail_if_success unfold packBlock.Post
    try clear h_fixedBlock
    simp only [packBlock.Pre, fixedBlock.Pre, storedBlock.Pre, Slice.len,
      Nat.zero_add, Nat.sub_zero, List.drop_zero, true_and,
      sizeMax_eq, Scalar.toNat_usize, Scalar.bound_usize] at *
    mp_split_hyps
    first | omega | (exfalso; omega) |
      (by_cases h65 : len = 65535 <;> simp_all [Vector.length_toList, List.length_take] <;> omega))
  case post.fixedBlock_ok.then =>
    mp_split_hyps
    simp only [packBlock.Post, packBlock.Pre, Nat.sub_zero, List.drop_zero, true_and] at *
    have hx : x.toList = List.take len raw.toList := by
      by_cases h65 : len = 65535 <;>
        simp_all [List.take_of_length_le, Vector.length_toList]
    obtain ⟨hk, hfx⟩ := h_fixedBlock _ ‹_›
    refine ⟨hk, fun ht => ?_⟩
    obtain ⟨tokens, hv, hexp, happ⟩ := hfx ht
    refine ⟨.fixed tokens, ⟨hv, by simpa [hx] using hexp⟩, ?_⟩
    exact happ
  case post.fixedBlock_ok.else.storedBlock_err | post.fixedBlock_err.storedBlock_err =>
    obtain ⟨k, hok, -⟩ := h_storedBlock
    rw [hok] at h_storedBlock_err
    cases h_storedBlock_err
  case post.fixedBlock_ok.else.storedBlock_ok | post.fixedBlock_err.storedBlock_ok =>
    mp_split_hyps
    simp only [packBlock.Post, packBlock.Pre, Nat.sub_zero, List.drop_zero, true_and] at *
    have hx : x.toList = List.take len raw.toList := by
      by_cases h65 : len = 65535 <;>
        simp_all [List.take_of_length_le, Vector.length_toList]
    obtain ⟨k, hok, hk, hb0, hc0, hst⟩ := h_storedBlock
    rw [hok] at h_storedBlock_ok
    cases h_storedBlock_ok
    rw [hx] at hst
    refine ⟨hk, fun _ => ?_⟩
    refine ⟨.stored ((8 - (o.count.toNat + 3) % 8) % 8) (raw.toList.take len),
      ⟨rfl, by omega, by simp [List.length_take]; omega, hc0⟩, ?_⟩
    simpa [hb0, hc0] using hst

set_option mp.autoProve false in
-- Writes the low 32 bits of `val` as four little-endian bytes.
private mp def putU32LE (w : &mut StickyWriter UInt8) (val : UInt64)
    ensures w'.end = w.end ∧
      (w_ok' → w_ok ∧ w'.written = w.written ++
        [(val % 256).toUInt8, (val / 256 % 256).toUInt8,
         (val / 65536 % 256).toUInt8, (val / 16777216 % 256).toUInt8].map UInt8.toNat) ∧
      (w_ok → w.pos + 4 ≤ w.end → w_ok' ∧ w'.pos = w.pos + 4) : Unit := do
  for k in 0...<4 invariant pref _ =>
      w'.hi = w.hi ∧
      (w_ok' → w_ok ∧ written (w_data'.toList.map UInt8.toNat) w'.lo =
        written (w_data.toList.map UInt8.toNat) w.lo ++
          ([(val % 256).toUInt8, (val / 256 % 256).toUInt8,
            (val / 65536 % 256).toUInt8, (val / 16777216 % 256).toUInt8].take pref.length).map
            UInt8.toNat) ∧
      (w_ok → w.lo + pref.length ≤ w.hi → w_ok' ∧ w'.lo = w.lo + pref.length) do
    w.put (val >>> (8 * k.toUInt64) % 256).toUInt8

mp prove putU32LE by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try (
    fail_if_success unfold written
    fail_if_success unfold putU32LE.Post
    try have := w_data.bounded
    mp_split_hyps
    simp only [sizeMax_eq, Scalar.toNat_u64, UInt64.reduceToNat,
      Nat.zero_le, Nat.le_refl, and_self, not_true_eq_false] at *
    try contradiction
    subst_vars
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  case loop_entry =>
    simp only [Window.start_hi, Window.start_lo, Slice.toVector] at *
    exact ⟨trivial, fun hok => ⟨hok, by simp [written]⟩, fun hok _ => ⟨hok, rfl⟩⟩
  case loop_step =>
    obtain ⟨hend, hout, hroom⟩ := hinv
    obtain ⟨⟨hput, hputRoom, hputEnd⟩, -⟩ := h_stickyPut
    simp only [Slice.toList_ofVector, Window.pos, Window.end, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at *
    have hbyte : (val >>> (8 * k.toUInt64) % 256).toUInt8 =
        [(val % 256).toUInt8, (val / 256 % 256).toUInt8,
         (val / 65536 % 256).toUInt8, (val / 16777216 % 256).toUInt8][k]'(by simp; omega) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
        apply UInt8.toNat_inj.mp <;>
        simp [Nat.shiftRight_eq_div_pow] <;> omega
    have htake : ([(val % 256).toUInt8, (val / 256 % 256).toUInt8,
          (val / 65536 % 256).toUInt8, (val / 16777216 % 256).toUInt8].take (pref.length + 1)).map
          UInt8.toNat =
        ([(val % 256).toUInt8, (val / 256 % 256).toUInt8,
          (val / 65536 % 256).toUInt8, (val / 16777216 % 256).toUInt8].take pref.length).map
          UInt8.toNat ++
        [(val >>> (8 * k.toUInt64) % 256).toUInt8.toNat] := by
      have hp : pref.length = k := by omega
      rw [hp, List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
        hbyte, List.map_append]
      rfl
    refine ⟨by omega, fun hok' => ?_, fun hok hle => ?_⟩
    · obtain ⟨hokMid, hw⟩ := hput hok'
      obtain ⟨hok0, hw0⟩ := hout hokMid
      refine ⟨hok0, ?_⟩
      rw [htake, ← List.append_assoc, ← hw0]
      simpa [Slice.toVector, written, hsp.1, *] using hw
    · obtain ⟨hokMid, hpos⟩ := hroom hok (by omega)
      obtain ⟨hok', hpos'⟩ := hputRoom hokMid (by omega)
      exact ⟨hok', by omega⟩
  case loop_exit =>
    obtain ⟨hend, hout, hroom⟩ := hinv
    simp only [putU32LE.Post, Window.pos, Window.end, Millipede.length_range_usize] at *
    exact ⟨hend, hout, hroom⟩
  all_goals
    exfalso
    first | omega | (simp only [Scalar.toNat_u64, UInt64.reduceToNat] at *; omega)

set_option mp.autoProve false in
-- An empty last block of fixed codes, the bits left padded to a byte, and the gzip trailer of
-- the CRC `crc`, before its final complement, and the length `size`; gives the number of bytes
-- written.
public mp def finishStream (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) (crc : UInt64) (size : UInt64)
    ensures result ≤ 81920 ∧ o'.bits.toNat = 0 ∧ o'.count.toNat = 0 ∧
      BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ 81920
        (Spec.fixedBlockBits true [] ++ List.replicate ((8 - (o.count.toNat + 10) % 8) % 8) false ++
          Spec.numBits ((crc ^^^ 4294967295) % 2 ^ 32) 32 ++
          Spec.numBits (size % 2 ^ 32) 32)
        ⟨true, (dst'.toList.take result).map UInt8.toNat, result, 0, 0⟩ : usize := do
  let mut w := dst.stickyWriter
  BitOut.put (&mut w) (&mut o) 3 3
  BitOut.put (&mut w) (&mut o) 0 7
  BitOut.flush (&mut w) (&mut o)
  let check := (crc ^^^ 4294967295) % 4294967296
  putU32LE (&mut w) check
  putU32LE (&mut w) size
  match w.finish with
  | ok k => return k
  | err _ => return 0

mp prove finishStream by
  mp_vcgen
  all_goals try exact trivial
  all_goals try (
    fail_if_success unfold finishStream.Post
    mp_split_hyps
    simp only [finishStream.Pre, BitOut.put.Pre, Nat.zero_add,
      Nat.sub_zero, Slice.toList_ofVector, sizeMax] at *
    subst_vars
    first | omega | (exfalso; first | omega | grind [sizeMax]) | grind [sizeMax])
  all_goals
    have hwin := w.inside
    have ha1 := BitAppends.ofPut h_put
    have hpe1 := h_put.2.2.2
    have ha2 := BitAppends.ofPut h_put_2
    have hpe2 := h_put_2.2.2.2
    have ha3 := BitAppends.ofFlush h_flush
    obtain ⟨-, hb3, hc3, -, hfe⟩ := h_flush
    have ha4 := bitAppends_ofSticky hb3 hc3 h_putU32LE
    have hec := h_putU32LE.1
    have ha5 := bitAppends_ofSticky hb3 hc3 h_putU32LE_2
    have hes := h_putU32LE_2.1
    simp only [finishStream.Post, BitOut.put.Post, Window.pos, Window.end,
      Nat.sub_zero, Slice.toList_ofVector, UInt64.reduceToNat, and_self, true_and,
      ↓reduceIte] at *
    mp_split_hyps
    have hcheck : ((crc ^^^ 4294967295) % 4294967296).toNat % 2 ^ 32 =
        (crc.toNat ^^^ 4294967295) % 2 ^ 32 := by
      simp [UInt64.toNat_mod, UInt64.toNat_xor]
    rw [bitsOf_u32, hcheck] at ha4
    rw [bitsOf_u32] at ha5
    have ha12 := ha1.trans (ha2.congr (by simp only [*, written]) (by omega) rfl)
    have hc12 := ha12.2.1
    simp only [List.length_append, Spec.length_numBits] at hc12
    have hall := ((ha12.trans (ha3.congr (by simp only [*, written]) (by omega) rfl)).trans
      (ha4.congr (by simp only [*, written]) (by omega) rfl)).trans
      (ha5.congr (by simp only [*, written]) (by omega) rfl)
    have hs := o.small
    have hroom := hall.2.2 rfl (by
      simp only [List.length_append, List.length_replicate, Spec.length_numBits]
      omega)
    simp only [List.length_append, List.length_replicate, Spec.length_numBits] at hroom
  case post.then =>
    refine ⟨by omega, hb3, hc3, ?_⟩
    have hmod : ((o.count.toNat + 3) % 8 + 7) % 8 = (o.count.toNat + (3 + 7)) % 8 := by omega
    have h37 : (3 : Nat) + 7 = 10 := rfl
    simpa only [Spec.fixedBlockBits, numBits_3_3, numBits_0_7, List.flatMap_nil, List.nil_append,
      h37, hc12, hb3, hc3, written, List.take_zero, List.map_take, List.append_assoc, hroom.1,
      *] using
      hall.congr (by simp only [*, written, List.take_zero]) (by omega)
        (by simp only [*, written])
  case post.else =>
    exact False.elim (h_else hroom.1)

end Millipede.Examples.Deflate

mp unit
