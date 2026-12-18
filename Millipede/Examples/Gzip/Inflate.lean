module

public import Millipede.Examples.Gzip.Huffman
public import Millipede.Examples.Gzip.InflateFacts

/-!
# Inflate

A DEFLATE stream (RFC 1951) is a run of blocks, each a header of three bits followed by either
stored bytes or Huffman codes. A Huffman block's codes are literal bytes, the end of the block,
or a length and a distance, which copy `length` bytes from `distance` bytes back in the output.
The codes of a fixed block are the ones the RFC fixes, and a dynamic block's header gives the
lengths of its codes, themselves coded with a third Huffman code.

`inflate` decodes one part of a stream: a block's header, a stretch of a stored block, or one
code of a Huffman block. `Inflate` holds where the decoder is between calls: the mode, which says
what the next bits are, the bits read and not yet used, and the codes of the current block. A
caller decodes a stream of any size a buffer at a time by calling `inflate` in a loop of its own,
since it decides how the stream is framed and when its buffers are refilled and written out, as
`Millipede.Examples.Deflate.readMember` does for gzip. The cost of one call is bounded by the
longest header or copy, so the loop's cost is linear in its iterations.

The window holds the output, and a copy reads the bytes before its position, so the caller
writes out what `inflate` decodes and then moves the last 32768 bytes, as far as a distance
reaches, to the front. Every read and write is tested on the spot or follows from the room that
the precondition of `inflate` asks for, so the decoder is safe on every input, and a malformed
stream sets the mode to `modeError`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-! ## The tables of RFC 1951 -/

/-- The least length of each length code from 257, RFC 1951 section 3.2.5. -/
@[expose] public def lengthBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 258]

/-- The extra bits of each length code from 257. -/
@[expose] public def lengthExtra : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

/-- The least distance of each distance code. -/
@[expose] public def distBase : List Nat :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]

/-- The extra bits of each distance code. -/
@[expose] public def distExtra : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13]

/-- Each length code's least length, with its number of extra bits above bit 16. -/
mp table lengthCodes : Arr UInt64 29 :=
  Arr.ofFn fun i => (lengthBase.getD i 0 + lengthExtra.getD i 0 * 65536).toUInt64

/-- Each distance code's least distance, with its number of extra bits above bit 16. -/
mp table distCodes : Arr UInt64 30 :=
  Arr.ofFn fun i => (distBase.getD i 0 + distExtra.getD i 0 * 65536).toUInt64

/-- The order in which a dynamic header gives the lengths of the code-length code. -/
@[expose] public def codeLengthOrder : List Nat :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- `codeLengthOrder` as a table. -/
mp table lengthOrder : Arr UInt64 19 := Arr.ofFn fun i => (codeLengthOrder.getD i 0).toUInt64

/-- The code lengths of a fixed block: 8, 9, 7 and 8 bits for the literals and lengths from 0, 144,
256 and 280, and 5 bits for each distance. -/
@[expose] public def fixedLength (i : Nat) : Nat :=
  if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else if i < 288 then 8 else 5

/-- `fixedLength` as a table, the literal and length code at 0 and the distance code at 288. -/
mp table fixedLengths : Arr UInt8 320 := Arr.ofFn fun i => (fixedLength i).toUInt8

/-! ## The decoder's state -/

/-- The next bits are a block's header. -/
@[expose] public def modeHeader : UInt64 := 0
/-- The next bits are the bytes of a stored block. -/
@[expose] public def modeStored : UInt64 := 1
/-- The next bits are the codes of a Huffman block. -/
@[expose] public def modeCodes : UInt64 := 2
/-- The last block has ended. -/
@[expose] public def modeEnd : UInt64 := 3
/-- The stream is malformed. -/
@[expose] public def modeError : UInt64 := 4

/-- What the next bits of a stream are. This is data. -/
public structure Block where
  /-- one of the modes above -/
  mode : UInt64
  /-- the current block is the last one -/
  last : Bool
  /-- the bytes of the current stored block not yet copied -/
  left : UInt64
  deriving Data

/-- The codes of the current block and the tables they are read with. This is data. -/
public structure Codes where
  /-- the literal and length code -/
  lit : Huffman
  /-- the distance code, and the code-length code while a header is read -/
  dist : Huffman
  /-- the code lengths of a header -/
  lens : Arr UInt8 320
  /-- `lengthCodes` -/
  lenTab : Arr UInt64 29
  /-- `distCodes` -/
  distTab : Arr UInt64 30
  deriving Data

/-- Where a decoder is between calls of `inflate`. This is data. -/
public structure Inflate where
  /-- what the next bits are -/
  block : Block
  /-- the bits read from the input and not yet decoded -/
  bits : BitBuf
  /-- the codes of the current block -/
  codes : Codes
  deriving Data

/-- `lengthCodes` holds `Spec.lengthBase` packed with `Spec.lengthExtra`. -/
public theorem lengthCodes_eq (i : Nat) (hi : i < 29) :
    (lengthCodes[i]'hi).toNat = Spec.lengthBase.getD i 0 + Spec.lengthExtra.getD i 0 * 65536 := by
  have h : ∀ j (hj : j < 29), (lengthCodes[j]'hj).toNat =
      Spec.lengthBase.getD j 0 + Spec.lengthExtra.getD j 0 * 65536 := by decide
  exact h i hi

/-- `distCodes` holds `Spec.distBase` packed with `Spec.distExtra`. -/
public theorem distCodes_eq (i : Nat) (hi : i < 30) :
    (distCodes[i]'hi).toNat = Spec.distBase.getD i 0 + Spec.distExtra.getD i 0 * 65536 := by
  have h : ∀ j (hj : j < 30), (distCodes[j]'hj).toNat =
      Spec.distBase.getD j 0 + Spec.distExtra.getD j 0 * 65536 := by decide
  exact h i hi

/-- `lengthOrder` matches `Spec.codeLengthOrder`. -/
public theorem lengthOrder_eq (i : Nat) (hi : i < 19) :
    (lengthOrder[i]'hi).toNat = Spec.codeLengthOrder.getD i 0 := by
  have h : ∀ j (hj : j < 19), (lengthOrder[j]'hj).toNat = Spec.codeLengthOrder.getD j 0 := by decide
  exact h i hi

private theorem fixedLength_lt16 (i : Nat) : fixedLength i < 16 := by
  by_cases h1 : i < 144 <;> by_cases h2 : i < 256 <;>
    by_cases h3 : i < 280 <;> by_cases h4 : i < 288 <;>
    simp [fixedLength, h1, h2, h3, h4]

private theorem fixedLengths_get (i : Nat) (hi : i < 320) :
    (fixedLengths[i]'hi).toNat = fixedLength i := by
  rw [fixedLengths.get i hi]
  have hlt : fixedLength i < 256 := Nat.lt_trans (fixedLength_lt16 i) (by omega)
  simp [Nat.toUInt8, hlt]

/-- The first 288 entries of `fixedLengths` represent `Spec.fixedLit`. -/
public theorem lensOf_fixedLengths_lit : lensOf fixedLengths 0 288 = Spec.fixedLit := by
  refine List.ext_getElem ?_ ?_
  · simp only [Spec.fixedLit, lensOf, List.length_append, List.length_replicate,
      List.length_map, List.length_range]
    omega
  · intro i hi1 hi2
    have hi : i < 288 := by simp only [lensOf, List.length_map, List.length_range] at hi1; exact hi1
    have hl : (lensOf fixedLengths 0 288)[i]'hi1 = fixedLength i := by
      simp only [lensOf, List.getElem_map, List.getElem_range, Nat.zero_add,
        show i < 320 by omega, reduceDIte, fixedLengths_get i (by omega),
        fixedLength_lt16 i, reduceIte]
    rw [hl]
    simp only [Spec.fixedLit, fixedLength, List.getElem_append, List.length_append,
      List.length_replicate, List.getElem_replicate]
    by_cases h1 : i < 144 <;> by_cases h2 : i < 256 <;> by_cases h3 : i < 280 <;>
      (try omega) <;> simp [h1, h2, h3, hi]

/-- The 30 entries of `fixedLengths` from index `288` represent `List.replicate 30 5`. -/
public theorem lensOf_fixedLengths_dist :
    lensOf fixedLengths 288 30 = List.replicate 30 5 := by
  refine List.ext_getElem ?_ ?_
  · simp [lensOf]
  · intro i hi1 _
    have hi : i < 30 := by simp at hi1; exact hi1
    have h5 : fixedLength (288 + i) = 5 := by
      simp only [fixedLength, show ¬ 288 + i < 144 by omega, show ¬ 288 + i < 256 by omega,
        show ¬ 288 + i < 280 by omega, show ¬ 288 + i < 288 by omega, reduceIte]
    simp only [lensOf, List.getElem_map, List.getElem_range, show 288 + i < 320 by omega,
      reduceDIte, fixedLengths_get (288 + i) (by omega), h5, show 5 < 16 by omega, reduceIte,
      List.getElem_replicate]

/-- `Huffman.Decoded` preserved under reader re-wrapping. -/
public theorem Decoded.repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {lens : List Nat} {res : Nat}
    (h : Huffman.Decoded d' w b lens res a b') (hd : d'.toList = d.toList)
    (hw1 : w.lo = c.lo) (hw2 : w.hi = c.hi) (hc1 : c'.lo = a.lo) (hc2 : c'.hi = a.hi) :
    Huffman.Decoded d c b lens res c' b' := by
  refine ⟨by rw [hc2, h.hi, hw2], h.wf, h.okMono, fun hwf t ht => ?_, fun hwf hnone => ?_⟩
  · have hok := h.decodeOk hwf t (by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2] using ht)
    exact ⟨hok.1, hok.2.1, by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2, hc1, hc2] using hok.2.2⟩
  · exact h.decodeErr hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2] using hnone)

/-- The fixed lookup tables of `k` match `lengthCodes` and `distCodes`. -/
public structure CodesInv (k : Codes) : Prop where
  /-- the length extra-bits table equals `lengthCodes` -/
  lenTab : k.lenTab = lengthCodes
  /-- the distance extra-bits table equals `distCodes` -/
  distTab : k.distTab = distCodes

/-- Correspondence between the concrete decoder state and an abstract `Phase`. -/
public inductive StateInv :
    BitBuf → Block → Codes → Arr UInt8 98304 → Nat → Phase → Prop where
  /-- waiting to read the next block header -/
  | header {b blk k win out hist} :
      b.Wf → b.ok = true → CodesInv k → out ≤ 98304 →
      blk.mode = modeHeader → WindowMatches hist out win →
      StateInv b blk k win out (.header hist)
  /-- copying an uncompressed block -/
  | stored {b blk k win out hist} :
      b.Wf → b.ok = true → CodesInv k → out ≤ 98304 →
      blk.mode = modeStored → b.count.toNat % 8 = 0 → blk.left.toNat < 65536 →
      WindowMatches hist out win →
      StateInv b blk k win out (.stored blk.last blk.left.toNat hist)
  /-- decoding symbols of a Huffman-coded block -/
  | codes {b blk k win out hist litLens distLens} :
      b.Wf → b.ok = true → CodesInv k → out ≤ 98304 →
      blk.mode = modeCodes → Models k.lit litLens → Models k.dist distLens →
      WindowMatches hist out win →
      StateInv b blk k win out (.codes blk.last litLens distLens hist)
  /-- finished decoding the final block -/
  | done {b blk k win out hist} :
      b.Wf → b.ok = true → CodesInv k → out ≤ 98304 →
      blk.mode = modeEnd → WindowMatches hist out win →
      StateInv b blk k win out (.done hist)
  /-- malformed input or unexpected end of stream -/
  | error {b blk k win out} :
      b.Wf → CodesInv k → out ≤ 98304 → (b.ok = false ∨ blk.mode = modeError) →
      StateInv b blk k win out .error

/-- A `Phase` whose history exists (every non-error phase). -/
@[expose] public def Phase.hist : Phase → List UInt8
  | .header h => h
  | .stored _ _ h => h
  | .codes _ _ _ h => h
  | .done h => h
  | .error => []

/-- Stepping from `p` at `out` to `p'` at `out'` either enters `error` without emitting bytes or
extends `hist` by `out' - out`. -/
@[expose] public def Phase.StepOut (p p' : Phase) (out out' : Nat) : Prop :=
  match p' with
  | .error => out' = out
  | _ => ∃ added, p'.hist = p.hist ++ added ∧ out' = out + added.length

public theorem StateInv.wf {b blk k win out p} (hs : StateInv b blk k win out p) : b.Wf := by
  cases hs <;> assumption

public theorem StateInv.codesInv {b blk k win out p} (hs : StateInv b blk k win out p) :
    CodesInv k := by
  cases hs <;> assumption

public theorem StateInv.outLe {b blk k win out p} (hs : StateInv b blk k win out p) :
    out ≤ 98304 := by
  cases hs <;> assumption

public theorem StateInv.slide {b blk k win win' out p}
    (hs : StateInv b blk k win out p) (ho : 32768 ≤ out)
    (hslide : ∀ (i : Nat) (hi : i < 32768),
      win'[i]'(by omega) = win[out - 32768 + i]'(by have := hs.outLe; omega)) :
    StateInv b blk k win' 32768 p := by
  cases hs with
  | header hw hok hk ho9 hm hw' =>
    exact .header hw hok hk (by omega) hm (hw'.slide ho ho9 hslide)
  | stored hw hok hk ho9 hm hm8 hl hw' =>
    exact .stored hw hok hk (by omega) hm hm8 hl (hw'.slide ho ho9 hslide)
  | codes hw hok hk ho9 hm hl hd hw' =>
    exact .codes hw hok hk (by omega) hm hl hd (hw'.slide ho ho9 hslide)
  | done hw hok hk ho9 hm hw' =>
    exact .done hw hok hk (by omega) hm (hw'.slide ho ho9 hslide)
  | error hw hk _ herr =>
    exact .error hw hk (by omega) herr

/-! ## Block headers -/

/-- Base repeat count for code-length symbol `16`, `17`, or `18`. -/
@[expose] public def repeatBase (sym : Nat) : Nat :=
  if sym = 16 then 3 else if sym = 17 then 3 else 11

/-- Extra-bit width for code-length symbol `16`, `17`, or `18`. -/
@[expose] public def repeatBits (sym : Nat) : Nat :=
  if sym = 16 then 2 else if sym = 17 then 3 else 7

public def FillRepeatPost (lens lens' : Arr UInt8 320) (start count : Nat) (val : UInt8) : Prop :=
  (∀ i, (hi : i < 320) → i < start ∨ start + count ≤ i → lens'[i]'hi = lens[i]'hi) ∧
    (∀ i, (hi : i < 320) → start ≤ i → i < start + count → lens'[i]'hi = val)

public def ZeroPrefix (lens : Arr UInt8 320) (n : Nat) : Prop :=
  ∀ i, (hi : i < 320) → i < n → lens[i]'hi = 0

private theorem took_inside {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {n v : Nat} {c' : Window c.lo c.hi} {b' : BitBuf} (_ : BitBuf.Took d c b n v c' b') :
    c.lo ≤ c'.lo ∧ c'.lo ≤ c'.hi ∧ c'.hi ≤ c.hi ∧ c.hi ≤ sizeMax := c'.inside

private theorem took_repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {n v : Nat}
    (h : BitBuf.Took d' w b n v a b')
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi)
    (hc : c'.lo = a.lo ∧ c'.hi = a.hi) : BitBuf.Took d c b n v c' b' :=
  Took.repack h hd hw.1 hw.2 hc.1 hc.2

-- The codes of a fixed block.
set_option mp.autoProve false in
mp def fixedCodes (k : &mut Codes)
    ensures result = true ∧ Models k'.lit Spec.fixedLit ∧
      Models k'.dist (List.replicate 30 5) ∧ k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab :
    Bool := do
  k.lens := fixedLengths.make ()
  let _ := fromLengths (&mut k.lit) (&k.lens) 0 288
  fromLengths (&mut k.dist) (&k.lens) 288 30

mp prove fixedCodes by
  mp_vcgen
  all_goals simp only [fixedCodes.Pre, fixedCodes.Post, fromLengths.Pre, fromLengths.Post,
    fixedLengths.make.Post] at *
  all_goals try trivial
  subst ‹_ = fixedLengths›
  obtain ⟨hlit_iff, hlit_m⟩ := h_fromLengths
  obtain ⟨hdist_iff, hdist_m⟩ := h_fromLengths_2
  have hlit := hlit_iff.mpr (by rw [lensOf_fixedLengths_lit, fits_fixedLit])
  have hmlit := hlit_m hlit
  rw [lensOf_fixedLengths_lit] at hmlit
  have hdist := hdist_iff.mpr (by rw [lensOf_fixedLengths_dist, fits_fixedDist30])
  have hmdist := hdist_m hdist
  rw [lensOf_fixedLengths_dist] at hmdist
  refine ⟨hdist, hmlit, hmdist, trivial, trivial⟩

-- The number of times a code-length symbol of 16, 17 or 18 repeats a length.
set_option mp.autoProve false in
mp def repeatOf (c : &mut Reader UInt8) (b : &mut BitBuf) (sym : UInt64)
    ensures 3 ≤ result ∧ result ≤ 138 ∧
      c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
      (b.Wf → ∀ r, Spec.readExtra (repeatBase sym) (repeatBits sym)
        (BitBuf.stream (Window.rest c_data c) b) = some r →
          b'.ok = b.ok ∧ result = r.value ∧ BitBuf.stream (Window.rest c_data c') b' = r.rest) ∧
      (b.Wf → Spec.readExtra (repeatBase sym) (repeatBits sym)
        (BitBuf.stream (Window.rest c_data c) b) = none → b'.ok = false) :
    UInt64 := do
  if sym == 16 then return 3 + BitBuf.take (&mut c) (&mut b) 2
  if sym == 17 then return 3 + BitBuf.take (&mut c) (&mut b) 3
  return 11 + BitBuf.take (&mut c) (&mut b) 7

mp prove repeatOf by
  mp_vcgen
  all_goals try simp only [repeatOf.Pre, repeatOf.Post, BitBuf.take.Pre, BitBuf.take.Post,
    repeatBase, repeatBits, Window.start_lo, Window.start_hi, Slice.toList_toVector,
    beq_iff_eq, and_self, ↓reduceIte, Scalar.toNat_u64, Scalar.bound_u64, UInt64.toNat_add,
    UInt64.reduceToNat] at *
  all_goals try (
    have := c.inside
    try have := took_inside h_take.2
    omega)
  all_goals try (
    have := c.inside
    have := c.start.inside
    have hxl : x.toList = c_data.toList := ‹x.toList = c_data.toList›
    simp only [hxl]
    omega)
  · obtain ⟨hlt, htook⟩ := h_take
    have htk := took_repack htook (c' := w) (by assumption) (by assumption) (by assumption)
    have h16 : sym.toNat = 16 := congrArg UInt64.toNat h_then
    refine ⟨by omega, by omega, htk.hi, htk.wf, htk.okMono, fun hwf r hr => ?_, fun hwf hnone => ?_⟩
    · simp only [h16, reduceIte] at hr
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest c_data c) b).length 2 with hlt2 | hle
      · rw [readExtra_of_short (d := c_data) (c := c) (b := b) (base := 3) (extra := 2) hlt2] at hr
        cases hr
      · have hex := readExtra_of_took (base := 3) hwf hlt htk hle
        rw [hex] at hr; cases hr
        have hok := htk.takeOk hwf hle
        dsimp only at *
        rw [Nat.mod_eq_of_lt (by omega)]
        exact ⟨hok.1, by omega, rfl⟩
    · simp only [h16, reduceIte, readExtra_eq_none_iff] at hnone
      exact (htk.takeShort hwf hnone).1
  · obtain ⟨hlt, htook⟩ := h_take
    have htk := took_repack htook (c' := w) (by assumption) (by assumption) (by assumption)
    have h17 : sym.toNat = 17 := congrArg UInt64.toNat h_then
    refine ⟨by omega, by omega, htk.hi, htk.wf, htk.okMono, fun hwf r hr => ?_, fun hwf hnone => ?_⟩
    · simp only [h17, Nat.reduceEqDiff, reduceIte] at hr
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest c_data c) b).length 3 with hlt3 | hle
      · rw [readExtra_of_short (d := c_data) (c := c) (b := b) (base := 3) (extra := 3) hlt3] at hr
        cases hr
      · have hex := readExtra_of_took (base := 3) hwf hlt htk hle
        rw [hex] at hr; cases hr
        have hok := htk.takeOk hwf hle
        dsimp only at *
        rw [Nat.mod_eq_of_lt (by omega)]
        exact ⟨hok.1, by omega, rfl⟩
    · simp only [h17, Nat.reduceEqDiff, reduceIte, readExtra_eq_none_iff] at hnone
      exact (htk.takeShort hwf hnone).1
  · obtain ⟨hlt, htook⟩ := h_take
    have htk := took_repack htook (c' := w) (by assumption) (by assumption) (by assumption)
    have h16 : sym.toNat ≠ 16 := fun h => h_else (UInt64.toNat_inj.mp (by simpa using h))
    have h17 : sym.toNat ≠ 17 := fun h => h_else_2 (UInt64.toNat_inj.mp (by simpa using h))
    refine ⟨by omega, by omega, htk.hi, htk.wf, htk.okMono, fun hwf r hr => ?_, fun hwf hnone => ?_⟩
    · simp only [h16, h17, reduceIte] at hr
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest c_data c) b).length 7 with hlt7 | hle
      · rw [readExtra_of_short (d := c_data) (c := c) (b := b) (base := 11) (extra := 7) hlt7] at hr
        cases hr
      · have hex := readExtra_of_took (base := 11) hwf hlt htk hle
        rw [hex] at hr; cases hr
        have hok := htk.takeOk hwf hle
        dsimp only at *
        rw [Nat.mod_eq_of_lt (by omega)]
        exact ⟨hok.1, by omega, rfl⟩
    · simp only [h16, h17, reduceIte, readExtra_eq_none_iff] at hnone
      exact (htk.takeShort hwf hnone).1

-- Fill `count` entries of `lens` starting at `start` with `val`.
set_option mp.autoProve false in
mp def fillRepeat (lens : &mut (Arr UInt8 320)) (start count : usize) (val : UInt8)
    requires start + count ≤ 320 ∧ count ≤ 138
    ensures FillRepeatPost lens lens' start count val.toUInt8 : Unit := do
  for j in 0...<min count 138
      invariant pref _ => FillRepeatPost lens lens' start (min pref.length count) val do
    lens[start + j] := val

mp prove fillRepeat by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals simp only [fillRepeat.Pre, fillRepeat.Post, FillRepeatPost, Scalar.toNat_usize,
    Scalar.bound_usize, sizeMax, Millipede.length_range_usize, List.length_nil,
    List.length_append, List.length_singleton, decide_eq_true_eq, Nat.toUInt8,
    UInt8.ofNat_toNat, Nat.zero_min] at *
  all_goals try mp_case obligation => omega
  · refine ⟨fun _ _ _ => trivial, fun _ _ _ _ => by omega⟩
  · simp only [show min 138 count = count by omega, show min pref.length count = count by omega] at *
    exact hinv
  · obtain ⟨h_out, h_in⟩ := hinv
    rcases hsp with ⟨rfl, _⟩
    simp only [show min (pref.length + 1) count = pref.length + 1 by omega,
      show min pref.length count = pref.length by omega] at *
    refine ⟨fun i hi h => ?_, fun i hi h1 h2 => ?_⟩
    · rw [Vector.getElem_set_ne]
      · exact h_out i hi (by omega)
      · omega
    · by_cases heq : i = start + pref.length
      · subst heq; simp [Vector.getElem_set_self]
      · rw [Vector.getElem_set_ne]
        · exact h_in i hi h1 (by omega)
        · omega
  · simp only [show min 138 count = count by omega] at hinv
    exact hinv

-- Clear the first 19 entries of `lens`.
set_option mp.autoProve false in
mp def clearCodeLens (lens : &mut (Arr UInt8 320))
    ensures ZeroPrefix lens' 19 : Unit := do
  for i in 0...<19 invariant pref _ => ZeroPrefix lens' pref.length do
    lens[i] := 0

mp prove clearCodeLens by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals simp only [clearCodeLens.Pre, clearCodeLens.Post, ZeroPrefix,
    Millipede.length_range_usize, List.length_nil, List.length_append,
    List.length_singleton] at *
  all_goals try mp_case obligation => omega
  · intro k hk hlt; omega
  · rcases hsp with ⟨rfl, _⟩
    intro k hk hlt
    by_cases heq : k = pref.length
    · subst heq; simp [Vector.getElem_set_self]
    · rw [Vector.getElem_set_ne]
      · exact hinv k hk (by omega)
      · omega
  · exact hinv

private theorem rest_advance {d : Slice UInt8} {lo₀ hi₀ : Nat} {c c' : Window lo₀ hi₀} {n : Nat}
    (h1 : c'.lo = c.lo + n) (h2 : c'.hi = c.hi) :
    Window.rest d c' = (Window.rest d c).drop n := by
  rw [Window.rest, Window.rest, h1, h2, List.drop_take, List.drop_drop, ← Nat.sub_sub]

private theorem decoded_repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {lens : List Nat} {res : Nat}
    (h : Huffman.Decoded d' w b lens res a b')
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi)
    (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    Huffman.Decoded d c b lens res c' b' :=
  Decoded.repack h hd hw.1 hw.2 hc.1 hc.2

/-- The first `n` entries of `lens` as `Nat`, without capping at `15`. -/
public def rawLens (lens : Arr UInt8 320) (n : Nat) : List Nat :=
  (List.range n).map fun j => if h : j < 320 then (lens[j]'h).toNat else 0

private theorem rawLens_set_ge {lens : Arr UInt8 320} {n idx : Nat} {v : UInt8}
    (hidx : idx < 320) (hle : n ≤ idx) :
    rawLens (lens.set idx v hidx) n = rawLens lens n := by
  simp only [rawLens]
  refine List.map_congr_left fun j hj => ?_
  simp only [List.mem_range] at hj
  by_cases h : j < 320
  · simp only [h, reduceDIte]
    rw [Vector.getElem_set_ne]
    omega
  · simp [h]

private theorem rawLens_succ {lens : Arr UInt8 320} {i : Nat} {v : UInt8} (hi : i < 320) :
    rawLens (lens.set i v hi) (i + 1) = rawLens lens i ++ [v.toNat] := by
  simp only [rawLens, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · simpa [rawLens] using rawLens_set_ge (v := v) hi (Nat.le_refl i)
  · simp [hi, Vector.getElem_set_self]

private theorem rawLens_fillRepeat {lens lens' : Arr UInt8 320} {i count : Nat} {val : UInt8}
    (hic : i + count ≤ 320) (hf : FillRepeatPost lens lens' i count val) :
    rawLens lens' (i + count) = rawLens lens i ++ List.replicate count val.toNat := by
  refine List.ext_getElem ?_ ?_
  · simp [rawLens]
  · intro j hj1 hj2
    have hj : j < i + count := by simp [rawLens] at hj1; exact hj1
    have hj320 : j < 320 := by omega
    simp only [rawLens, List.getElem_map, List.getElem_range, hj320, reduceDIte]
    rcases Nat.lt_or_ge j i with hlt | hge
    · have hout := hf.1 j hj320 (Or.inl hlt)
      rw [hout, List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hlt)]
      simp [hj320]
    · have hin := hf.2 j hj320 hge hj
      rw [hin, List.getElem_append_right (by simp only [List.length_map, List.length_range]; exact hge),
        List.getElem_replicate]

private theorem rawLens_getLast? {lens : Arr UInt8 320} {i : Nat} (h0 : 0 < i) (hi : i ≤ 320) :
    (rawLens lens i).getLast? = some (lens[i - 1]'(by omega)).toNat := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp [rawLens, List.range_succ, show m < 320 by omega]

private theorem rawLens_getD {lens : Arr UInt8 320} {n i : Nat} (hi : i < n) (h320 : n ≤ 320) :
    (rawLens lens n).getD i 0 = (lens[i]'(by omega)).toNat := by
  have hlt : i < (rawLens lens n).length := by simp [rawLens]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp [rawLens, show i < 320 by omega]

private theorem rawLens_take_drop {lens : Arr UInt8 320} {a b : Nat}
    (ha : a ≤ 288) (hb : b ≤ 288) (hab : a + b ≤ 320)
    (hlt : ∀ j (hj : j < 320), j < a + b → (lens[j]'hj).toNat < 16) :
    (rawLens lens (a + b)).take a = lensOf lens 0 a ∧
      (rawLens lens (a + b)).drop a = lensOf lens a b := by
  have hma : min a 288 = a := Nat.min_eq_left ha
  have hmb : min b 288 = b := Nat.min_eq_left hb
  refine ⟨List.ext_getElem ?_ ?_, List.ext_getElem ?_ ?_⟩
  · simp [rawLens, lensOf, hma]
  · intro i hi1 hi2
    have hi : i < a := by simp [rawLens] at hi1; exact hi1
    simp only [rawLens, lensOf, List.getElem_take, List.getElem_map, List.getElem_range,
      Nat.zero_add, show i < 320 by omega, reduceDIte, hlt i (by omega) (by omega), reduceIte]
  · simp [rawLens, lensOf, hmb]
  · intro i hi1 hi2
    have hi : i < b := by simp [rawLens] at hi1; omega
    simp only [rawLens, lensOf, List.getElem_drop, List.getElem_map, List.getElem_range,
      show a + i < 320 by omega, reduceDIte, hlt (a + i) (by omega) (by omega), reduceIte]

public structure DecodedAt (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (b : BitBuf) (lens : List Nat) (res : Nat)
    (c' : Window lo₂ hi₂) (b' : BitBuf) : Prop where
  hi : c'.hi = c.hi
  wf : b.Wf → b'.Wf
  okMono : b'.ok = true → b.ok = true
  decodeOk : b.Wf → ∀ t, Spec.decodeSymbol lens (BitBuf.stream (Window.rest d c) b) = some t →
    b'.ok = b.ok ∧ res = t.value ∧ BitBuf.stream (Window.rest d c') b' = t.rest
  decodeErr : b.Wf → Spec.decodeSymbol lens (BitBuf.stream (Window.rest d c) b) = none →
    b'.ok = false ∧ res = 65535

private theorem decodedAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {lens : List Nat} {res : Nat}
    (h : Huffman.Decoded d' w b lens res a b') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    DecodedAt d c b lens res c' b' := by
  refine ⟨by rw [hc.2, h.hi, hw.2], h.wf, h.okMono, fun hwf t ht => ?_, fun hwf hn => ?_⟩
  · have hok := h.decodeOk hwf t (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using ht)
    exact ⟨hok.1, hok.2.1,
      by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hok.2.2⟩
  · exact h.decodeErr hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hn)

public structure TookAt (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (b : BitBuf) (n res : Nat)
    (c' : Window lo₂ hi₂) (b' : BitBuf) : Prop where
  okMono : b'.ok = true → b.ok = true
  hi : c'.hi = c.hi
  wf : b.Wf → b'.Wf
  takeOk : b.Wf → n ≤ (BitBuf.stream (Window.rest d c) b).length →
    b'.ok = b.ok ∧ BitBuf.toBits res n = (BitBuf.stream (Window.rest d c) b).take n ∧
      BitBuf.stream (Window.rest d c') b' = (BitBuf.stream (Window.rest d c) b).drop n
  takeShort : b.Wf → (BitBuf.stream (Window.rest d c) b).length < n →
    b'.ok = false ∧ res = 0 ∧ c'.lo = c'.hi ∧
      BitBuf.stream (Window.rest d c') b' = BitBuf.stream (Window.rest d c) b

private theorem tookAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {n res : Nat}
    (h : BitBuf.Took d' w b n res a b') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    TookAt d c b n res c' b' := by
  refine ⟨h.okMono, by rw [hc.2, h.hi, hw.2], h.wf, fun hwf hle => ?_, fun hwf hlt => ?_⟩
  · have hok := h.takeOk hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hle)
    exact ⟨hok.1, by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hok.2.1,
      by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hok.2.2⟩
  · have hsh := h.takeShort hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hlt)
    exact ⟨hsh.1, hsh.2.1, by rw [hc.1, hc.2, hsh.2.2.1],
      by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hsh.2.2.2⟩

private theorem readBits_of_tookAt {d : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {b : BitBuf} {c' : Window lo₂ hi₂} {b' : BitBuf} {n v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ n) (ht : TookAt d c b n v c' b')
    (hle : n ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readBits n (BitBuf.stream (Window.rest d c) b) =
      some ⟨v, BitBuf.stream (Window.rest d c') b'⟩ := by
  obtain ⟨_, htake, hdrop⟩ := ht.takeOk hwf hle
  rw [readBits_of_toBits n _ v hle hv htake, hdrop]

private theorem readExtra_of_tookAt {d : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {b : BitBuf} {c' : Window lo₂ hi₂} {b' : BitBuf}
    {base extra v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ extra) (ht : TookAt d c b extra v c' b')
    (hle : extra ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readExtra base extra (BitBuf.stream (Window.rest d c) b) =
      some ⟨base + v, BitBuf.stream (Window.rest d c') b'⟩ := by
  simp only [Spec.readExtra, readBits_of_tookAt hwf hv ht hle, Option.map_some]
private theorem window_pack_bounds {d d' : Slice UInt8} {c : Window 0 d.len}
    (w' : Window c.lo c.hi) (hd : d'.toList = d.toList) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ d'.len ∧ d'.len ≤ sizeMax := by
  have := c.inside; have := w'.inside; simp only [Slice.len, hd] at *; omega

private theorem window_repack_bounds {d d' : Slice UInt8} {c : Window 0 d.len}
    {w' : Window c.lo c.hi} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    (hw : w.lo = w'.lo ∧ w.hi = w'.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ sizeMax := by
  have := c.inside; have := w'.inside; have := a.inside; omega

public structure RepeatedAt (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (b : BitBuf) (sym rep : Nat)
    (c' : Window lo₂ hi₂) (b' : BitBuf) : Prop where
  lo_ge : 3 ≤ rep
  hi_le : rep ≤ 138
  hi : c'.hi = c.hi
  wf : b.Wf → b'.Wf
  okMono : b'.ok = true → b.ok = true
  repOk : b.Wf → ∀ r, Spec.readExtra (repeatBase sym) (repeatBits sym)
    (BitBuf.stream (Window.rest d c) b) = some r →
    b'.ok = b.ok ∧ rep = r.value ∧ BitBuf.stream (Window.rest d c') b' = r.rest
  repErr : b.Wf → Spec.readExtra (repeatBase sym) (repeatBits sym)
    (BitBuf.stream (Window.rest d c) b) = none →
    b'.ok = false

private theorem repeatedAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {sym rep : Nat}
    (h1 : 3 ≤ rep) (h2 : rep ≤ 138) (h3 : a.hi = w.hi) (h4 : b.Wf → b'.Wf)
    (h5 : b'.ok = true → b.ok = true)
    (h6 : b.Wf → ∀ r, Spec.readExtra (repeatBase sym) (repeatBits sym)
      (BitBuf.stream (Window.rest d' w) b) = some r →
      b'.ok = b.ok ∧ rep = r.value ∧ BitBuf.stream (Window.rest d' a) b' = r.rest)
    (h7 : b.Wf → Spec.readExtra (repeatBase sym) (repeatBits sym)
      (BitBuf.stream (Window.rest d' w) b) = none → b'.ok = false)
    (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    RepeatedAt d c b sym rep c' b' := by
  refine ⟨h1, h2, by rw [hc.2, h3, hw.2], h4, h5, fun hwf r hr => ?_, fun hwf hn => ?_⟩
  · have hok := h6 hwf r (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hr)
    exact ⟨hok.1, hok.2.1,
      by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hok.2.2⟩
  · exact h7 hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hn)

@[irreducible] public def ReadLengthsInv (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (k : Codes) (total step i : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes)
    (res : Option Bool) : Prop :=
  k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.dist = k.dist ∧
  (res = none →
    i ≤ total ∧ (i < total → step ≤ i) ∧
    (∀ j (hj : j < 320), j < i → (k'.lens[j]'hj).toNat < 16) ∧
    ∀ cl, Models k.dist cl →
      c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
      (b.Wf → b.ok = false → b'.ok = false) ∧
      (b.Wf → b.ok = true →
        let s0 := BitBuf.stream (Window.rest d c) b
        let s' := BitBuf.stream (Window.rest d c') b'
        (b'.ok = true →
          s'.length ≤ s0.length ∧
          Spec.readLengths cl total (s0.length + 1) [] s0 =
            Spec.readLengths cl total (s'.length + 1) (rawLens k'.lens i) s') ∧
        (b'.ok = false →
          Spec.readLengths cl total (s0.length + 1) [] s0 = none))) ∧
  (∀ r, res = some r →
    r = false ∧
    ∀ cl, Models k.dist cl →
      c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
      (b.Wf → b.ok = false → b'.ok = false) ∧
      (b.Wf → b.ok = false ∨
        Spec.readLengths cl total ((BitBuf.stream (Window.rest d c) b).length + 1) []
          (BitBuf.stream (Window.rest d c) b) = none))

private theorem readLengths_i_le {d c b k total step i c' b' k'}
    (h : ReadLengthsInv d c b k total step i c' b' k' none) : i ≤ total := by
  rw [ReadLengthsInv] at h; exact (h.2.2.2.1 rfl).1

private theorem readLengths_skip {d c b k total step i c' b' k' r}
    (h : ReadLengthsInv d c b k total step i c' b' k' (some r)) :
    ReadLengthsInv d c b k total (step + 1) i c' b' k' (some r) := by
  rw [ReadLengthsInv] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, (fun hr => by cases hr), h.2.2.2.2⟩

private theorem readLengths_base {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k : Codes} {total : Nat} :
    ReadLengthsInv d c b k total 0 0 c.start b k none := by
  rw [ReadLengthsInv]
  refine ⟨rfl, rfl, rfl, fun _ => ?_, fun _ h => by cases h⟩
  refine ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  intro cl _
  refine ⟨Window.start_hi c, fun hw => hw, fun ho => ho, fun _ hf => hf, fun _ hb0 => ?_⟩
  simp only [rawLens, List.range_zero, List.map_nil]
  exact ⟨fun _ => ⟨Nat.le_refl _, rfl⟩, fun h => by rw [hb0] at h; cases h⟩

private theorem readLengths_break {d c b k total step i c' b' k' res}
    (h : ReadLengthsInv d c b k total step i c' b' k' res)
    (hdone : total ≤ i ∨ total ≤ step) :
    ReadLengthsInv d c b k total 320 i c' b' k' res := by
  rw [ReadLengthsInv] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun hr => ?_, h.2.2.2.2⟩
  obtain ⟨hi_le, hstep, h16, hspec⟩ := h.2.2.2.1 hr
  have hieq : i = total := by
    rcases hdone with hti | hts
    · omega
    · by_cases hlt : i < total
      · have := hstep hlt; omega
      · omega
  exact ⟨hi_le, fun hlt => absurd hieq (by omega), h16, hspec⟩

private theorem readLengths_step_decErr {d c b k total step i c' b' k'}
    {c'' : Window c.lo c.hi} {b'' : BitBuf} {sym : Nat}
    (h : ReadLengthsInv d c b k total step i c' b' k' none)
    (hi : i < total)
    (hdec : ∀ cl, Models k'.dist cl → DecodedAt d c' b' cl sym c'' b'')
    (herr : b''.ok = false ∨ sym > 18) :
    ReadLengthsInv d c b k total 320 i c'' b'' k' (some false) := by
  rw [ReadLengthsInv] at h ⊢
  obtain ⟨hltab, hdtab, hkdist, hnone, -⟩ := h
  obtain ⟨_, _, _, hspec⟩ := hnone rfl
  refine ⟨hltab, hdtab, hkdist, (fun h0 => by cases h0), fun r hr => ?_⟩
  cases hr
  refine ⟨rfl, fun cl hm => ?_⟩
  have hd := hdec cl (hkdist ▸ hm)
  obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl (hkdist ▸ hm)
  refine ⟨hd.hi.trans hci, fun hw => hd.wf (hbwf hw), fun ho => hbokm (hd.okMono ho),
    fun hw hf => ?_, fun hw => ?_⟩
  · cases hb2 : b''.ok
    · rfl
    · exfalso; have := hbokm (hd.okMono hb2); rw [hf] at this; cases this
  · by_cases hb0 : b.ok = true
    · right
      cases hb1 : b'.ok
      · exact (hs hw hb0).2 hb1
      · obtain ⟨_, hseq⟩ := (hs hw hb0).1 hb1
        rw [hseq]
        have hnot : ¬ total ≤ (rawLens k'.lens i).length := by simp [rawLens]; exact hi
        rw [Spec.readLengths]
        simp only [hnot, reduceIte, Option.bind_eq_bind]
        cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
        | none => rfl
        | some t =>
          have hok_t := hd.decodeOk (hbwf hw) t hds
          rcases herr with hbf | hsgt
          · rw [hok_t.1, hb1] at hbf; cases hbf
          · simp [show ¬ t.value < 16 by omega, show t.value ≠ 16 by omega,
              show t.value ≠ 17 by omega, show t.value ≠ 18 by omega]
    · left; exact Bool.eq_false_iff.mpr hb0

private theorem readLengths_step_lit {d c b k total step i c' b' k'}
    {c'' : Window c.lo c.hi} {b'' : BitBuf} {sym : Nat} {v : UInt8}
    (ht : total ≤ 320) (h : ReadLengthsInv d c b k total step i c' b' k' none)
    (hi : i < total)
    (hdec : ∀ cl, Models k'.dist cl → DecodedAt d c' b' cl sym c'' b'')
    (hb2 : b''.ok = true) (hgood : sym < 16) (hv : v.toNat = sym) :
    ReadLengthsInv d c b k total (step + 1) (i + 1) c'' b''
      { k' with lens := k'.lens.set i v (by omega) } none := by
  rw [ReadLengthsInv] at h ⊢
  obtain ⟨hltab, hdtab, hkdist, hnone, -⟩ := h
  obtain ⟨hi_le, hstep, h16, hspec⟩ := hnone rfl
  refine ⟨hltab, hdtab, hkdist, fun _ => ?_, fun _ h0 => by cases h0⟩
  refine ⟨by omega, fun _ => by have := hstep hi; omega, fun j hj hlt => ?_, fun cl hm => ?_⟩
  · by_cases heq : j = i
    · subst heq; simp [Vector.getElem_set_self, hv, hgood]
    · dsimp only
      rw [Vector.getElem_set_ne]
      · exact h16 j hj (by omega)
      · omega
  · have hd := hdec cl (hkdist ▸ hm)
    obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl (hkdist ▸ hm)
    refine ⟨hd.hi.trans hci, fun hw => hd.wf (hbwf hw), fun ho => hbokm (hd.okMono ho),
      fun hw hf => ?_, fun hw hb0 => ?_⟩
    · exfalso; have := hbokm (hd.okMono hb2); rw [hf] at this; cases this
    · refine ⟨fun _ => ?_, fun hf => by rw [hb2] at hf; cases hf⟩
      have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨hsle, hseq⟩ := (hs hw hb0).1 hb'ok
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have herr := hd.decodeErr (hbwf hw) hds
        rw [herr.1] at hb2; cases hb2
      | some t =>
        have hok_t := hd.decodeOk (hbwf hw) t hds
        have hpos := decodeFrom_pos_len cl 15 0 0 _ t hds
        refine ⟨by rw [hok_t.2.2]; omega, ?_⟩
        rw [hseq]
        have hnot : ¬ total ≤ (rawLens k'.lens i).length := by simp [rawLens]; exact hi
        conv => lhs; rw [Spec.readLengths]
        simp only [hnot, reduceIte, Option.bind_eq_bind, hds, Option.bind_some,
          show t.value < 16 by omega, reduceIte]
        rw [← hok_t.2.1, ← hv, ← rawLens_succ (by omega : i < 320), ← hok_t.2.2]
        exact (readLengths_fuel_mono cl total (Nat.le_refl _) (by rw [hok_t.2.2]; exact hpos)).symm

private theorem readLengths_step_zeroErr {d c b k total step i c' b' k'}
    {c'' : Window c.lo c.hi} {b'' : BitBuf} {sym : Nat}
    (h : ReadLengthsInv d c b k total step i c' b' k' none)
    (hi : i < total)
    (hdec : ∀ cl, Models k'.dist cl → DecodedAt d c' b' cl sym c'' b'')
    (hb2 : b''.ok = true) (h16 : sym = 16) (hi0 : i = 0) :
    ReadLengthsInv d c b k total 320 i c'' b'' k' (some false) := by
  rw [ReadLengthsInv] at h ⊢
  obtain ⟨hltab, hdtab, hkdist, hnone, -⟩ := h
  obtain ⟨_, _, _, hspec⟩ := hnone rfl
  refine ⟨hltab, hdtab, hkdist, (fun h0 => by cases h0), fun r hr => ?_⟩
  cases hr
  refine ⟨rfl, fun cl hm => ?_⟩
  have hd := hdec cl (hkdist ▸ hm)
  obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl (hkdist ▸ hm)
  refine ⟨hd.hi.trans hci, fun hw => hd.wf (hbwf hw), fun ho => hbokm (hd.okMono ho),
    fun hw hf => ?_, fun hw => ?_⟩
  · exfalso; have := hbokm (hd.okMono hb2); rw [hf] at this; cases this
  · by_cases hb0 : b.ok = true
    · right
      have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨_, hseq⟩ := (hs hw hb0).1 hb'ok
      rw [hseq]
      have hnot : ¬ total ≤ (rawLens k'.lens i).length := by simp [rawLens]; exact hi
      rw [Spec.readLengths]
      simp only [hnot, reduceIte, Option.bind_eq_bind]
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have herr := hd.decodeErr (hbwf hw) hds
        rw [herr.1] at hb2; cases hb2
      | some t =>
        have hok_t := hd.decodeOk (hbwf hw) t hds
        have ht16 : t.value = 16 := hok_t.2.1 ▸ h16
        simp [ht16, hi0, rawLens]
    · left; exact Bool.eq_false_iff.mpr hb0

private theorem readLengths_step_repErr {d c b k total step i c' b' k'}
    {c'' : Window c.lo c.hi} {b'' : BitBuf} {sym : Nat}
    {c''' : Window c.lo c.hi} {b''' : BitBuf} {rep : Nat}
    (ht : total ≤ 320) (h : ReadLengthsInv d c b k total step i c' b' k' none)
    (hi : i < total)
    (hdec : ∀ cl, Models k'.dist cl → DecodedAt d c' b' cl sym c'' b'')
    (hb2 : b''.ok = true) (hs16 : 16 ≤ sym) (hs18 : sym ≤ 18) (hi16 : sym = 16 → 0 < i)
    (hrep : RepeatedAt d c'' b'' sym rep c''' b''')
    (herr : total < i + rep) :
    ReadLengthsInv d c b k total 320 i c''' b''' k' (some false) := by
  rw [ReadLengthsInv] at h ⊢
  obtain ⟨hltab, hdtab, hkdist, hnone, -⟩ := h
  obtain ⟨_, _, _, hspec⟩ := hnone rfl
  refine ⟨hltab, hdtab, hkdist, (fun h0 => by cases h0), fun r hr => ?_⟩
  cases hr
  refine ⟨rfl, fun cl hm => ?_⟩
  have hd := hdec cl (hkdist ▸ hm)
  obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl (hkdist ▸ hm)
  refine ⟨hrep.hi.trans (hd.hi.trans hci), fun hw => hrep.wf (hd.wf (hbwf hw)),
    fun ho => hbokm (hd.okMono (hrep.okMono ho)), fun hw hf => ?_, fun hw => ?_⟩
  · cases hb3 : b'''.ok
    · rfl
    · exfalso; have := hbokm (hd.okMono (hrep.okMono hb3)); rw [hf] at this; cases this
  · by_cases hb0 : b.ok = true
    · right
      have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨_, hseq⟩ := (hs hw hb0).1 hb'ok
      rw [hseq]
      have hnot : ¬ total ≤ (rawLens k'.lens i).length := by simp [rawLens]; exact hi
      conv => lhs; rw [Spec.readLengths]
      simp only [hnot, reduceIte, Option.bind_eq_bind]
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have hbad := hd.decodeErr (hbwf hw) hds
        rw [hbad.1] at hb2; cases hb2
      | some t =>
        have hok_t := hd.decodeOk (hbwf hw) t hds
        have hpos := decodeFrom_pos_len cl 15 0 0 _ t hds
        have ht_ge : 16 ≤ t.value := by omega
        have ht_le : t.value ≤ 18 := by omega
        have hn16 : ¬ t.value < 16 := by omega
        simp only [Option.bind_some, hn16, reduceIte]
        have heq_extra : ∀ r,
            Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = some r →
            rep = r.value ∧ r.rest.length < (BitBuf.stream (Window.rest d c') b').length := by
          intro r hr
          have hre := hrep.repOk (hd.wf (hbwf hw)) r (by rw [hok_t.2.2]; exact hr)
          have hrl := readExtra_rest_length hr
          have hbits2 : 2 ≤ repeatBits sym := by
            rcases show sym = 16 ∨ sym = 17 ∨ sym = 18 by omega with h16 | h17 | h18
            · simp [h16, repeatBits]
            · simp [h17, repeatBits]
            · simp [h18, repeatBits]
          exact ⟨hre.2.1, by omega⟩
        rcases show t.value = 16 ∨ t.value = 17 ∨ t.value = 18 by omega with ht16 | ht17 | ht18
        · have hsym16 : sym = 16 := by rw [hok_t.2.1, ht16]
          have hgl := rawLens_getLast? (lens := k'.lens) (hi16 hsym16) (by omega)
          simp only [ht16, reduceIte, hgl, Option.bind_some]
          cases hex : Spec.readExtra 3 2 t.rest with
          | none => rfl
          | some r =>
            have hre := heq_extra r (by simpa [hsym16, repeatBase, repeatBits] using hex)
            have hslen : 2 ≤ (BitBuf.stream (Window.rest d c') b').length := by
              have hrl := readExtra_rest_length hex; omega
            obtain ⟨m, hm_eq⟩ : ∃ m, (BitBuf.stream (Window.rest d c') b').length = m + 1 :=
              ⟨(BitBuf.stream (Window.rest d c') b').length - 1, by omega⟩
            rw [hm_eq]
            have hlen_gt : total ≤ (rawLens k'.lens i ++ List.replicate r.value (k'.lens[i - 1]'(by omega)).toNat).length := by
              simp [rawLens]; omega
            have hlen_ne : (rawLens k'.lens i ++ List.replicate r.value (k'.lens[i - 1]'(by omega)).toNat).length ≠ total := by
              simp [rawLens]; omega
            simp only [Spec.readLengths, hlen_gt, hlen_ne, Option.bind_eq_bind, Option.bind_some, reduceIte]
        · simp only [ht17, Nat.reduceEqDiff, reduceIte]
          have hsym17 : sym = 17 := by rw [hok_t.2.1, ht17]
          cases hex : Spec.readExtra 3 3 t.rest with
          | none => rfl
          | some r =>
            have hre := heq_extra r (by simpa [hsym17, repeatBase, repeatBits] using hex)
            have hslen : 2 ≤ (BitBuf.stream (Window.rest d c') b').length := by
              have hrl := readExtra_rest_length hex; omega
            obtain ⟨m, hm_eq⟩ : ∃ m, (BitBuf.stream (Window.rest d c') b').length = m + 1 :=
              ⟨(BitBuf.stream (Window.rest d c') b').length - 1, by omega⟩
            rw [hm_eq]
            have hlen_gt : total ≤ (rawLens k'.lens i ++ List.replicate r.value 0).length := by
              simp [rawLens]; omega
            have hlen_ne : (rawLens k'.lens i ++ List.replicate r.value 0).length ≠ total := by
              simp [rawLens]; omega
            simp only [Spec.readLengths, hlen_gt, hlen_ne, Option.bind_eq_bind, Option.bind_some, reduceIte]
        · simp only [ht18, Nat.reduceEqDiff, reduceIte]
          have hsym18 : sym = 18 := by rw [hok_t.2.1, ht18]
          cases hex : Spec.readExtra 11 7 t.rest with
          | none => rfl
          | some r =>
            have hre := heq_extra r (by simpa [hsym18, repeatBase, repeatBits] using hex)
            have hslen : 2 ≤ (BitBuf.stream (Window.rest d c') b').length := by
              have hrl := readExtra_rest_length hex; omega
            obtain ⟨m, hm_eq⟩ : ∃ m, (BitBuf.stream (Window.rest d c') b').length = m + 1 :=
              ⟨(BitBuf.stream (Window.rest d c') b').length - 1, by omega⟩
            rw [hm_eq]
            have hlen_gt : total ≤ (rawLens k'.lens i ++ List.replicate r.value 0).length := by
              simp [rawLens]; omega
            have hlen_ne : (rawLens k'.lens i ++ List.replicate r.value 0).length ≠ total := by
              simp [rawLens]; omega
            simp only [Spec.readLengths, hlen_gt, hlen_ne, Option.bind_eq_bind, Option.bind_some, reduceIte]
    · left; exact Bool.eq_false_iff.mpr hb0

private theorem readLengths_step_repOk {d c b k total step i c' b' k'}
    {c'' : Window c.lo c.hi} {b'' : BitBuf} {sym : Nat}
    {c''' : Window c.lo c.hi} {b''' : BitBuf} {rep : Nat}
    {val : UInt8} {lens''' : Arr UInt8 320}
    (ht : total ≤ 320) (h : ReadLengthsInv d c b k total step i c' b' k' none)
    (hi : i < total)
    (hdec : ∀ cl, Models k'.dist cl → DecodedAt d c' b' cl sym c'' b'')
    (hb2 : b''.ok = true) (hs16 : 16 ≤ sym) (hs18 : sym ≤ 18) (hi16 : sym = 16 → 0 < i)
    (hrep : RepeatedAt d c'' b'' sym rep c''' b''')
    (hle : i + rep ≤ total)
    (hval : val.toNat = if sym = 16 then (k'.lens[i - 1]'(by omega)).toNat else 0)
    (hfill : FillRepeatPost k'.lens lens''' i rep val) :
    ReadLengthsInv d c b k total (step + 1) (i + rep) c''' b'''
      { k' with lens := lens''' } none := by
  rw [ReadLengthsInv] at h ⊢
  obtain ⟨hltab, hdtab, hkdist, hnone, -⟩ := h
  obtain ⟨hi_le, hstep, h16, hspec⟩ := hnone rfl
  refine ⟨hltab, hdtab, hkdist, fun _ => ?_, fun _ h0 => by cases h0⟩
  refine ⟨hle, fun _ => by have := hstep hi; have := hrep.lo_ge; omega, fun j hj hlt => ?_, fun cl hm => ?_⟩
  · rcases Nat.lt_or_ge j i with hji | hij
    · rw [hfill.1 j hj (Or.inl hji)]; exact h16 j hj hji
    · rw [hfill.2 j hj hij hlt, hval]
      split
      · next h16eq => exact h16 (i - 1) (by omega) (by have := hi16 h16eq; omega)
      · exact by decide
  · have hd := hdec cl (hkdist ▸ hm)
    obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl (hkdist ▸ hm)
    refine ⟨hrep.hi.trans (hd.hi.trans hci), fun hw => hrep.wf (hd.wf (hbwf hw)),
      fun ho => hbokm (hd.okMono (hrep.okMono ho)), fun hw hf => ?_, fun hw hb0 => ?_⟩
    · cases hb3 : b'''.ok
      · rfl
      · exfalso; have := hbokm (hd.okMono (hrep.okMono hb3)); rw [hf] at this; cases this
    · have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨hsle, hseq⟩ := (hs hw hb0).1 hb'ok
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have hbad := hd.decodeErr (hbwf hw) hds
        rw [hbad.1] at hb2; cases hb2
      | some t =>
        have hok_t := hd.decodeOk (hbwf hw) t hds
        have hpos := decodeFrom_pos_len cl 15 0 0 _ t hds
        have hnot : ¬ total ≤ (rawLens k'.lens i).length := by simp [rawLens]; exact hi
        have hn16 : ¬ t.value < 16 := by omega
        have hfill_lens := rawLens_fillRepeat (by omega : i + rep ≤ 320) hfill
        have hstep_base : ∀ r,
            Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = some r →
            b'''.ok = true ∧ rep = r.value ∧
              BitBuf.stream (Window.rest d c''') b''' = r.rest ∧
              (BitBuf.stream (Window.rest d c''') b''').length <
                (BitBuf.stream (Window.rest d c') b').length := by
          intro r hr
          have hre := hrep.repOk (hd.wf (hbwf hw)) r (by rw [hok_t.2.2]; exact hr)
          have hrl := readExtra_rest_length hr
          exact ⟨by rw [hre.1, hb2], hre.2.1, hre.2.2, by rw [hre.2.2]; omega⟩
        refine ⟨fun hb3 => ?_, fun hb3f => ?_⟩
        · have hex_some : ∃ r, Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = some r := by
            cases hx : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest with
            | none =>
              have hbad := hrep.repErr (hd.wf (hbwf hw)) (by rw [hok_t.2.2]; exact hx)
              rw [hbad] at hb3; cases hb3
            | some r => exact ⟨r, rfl⟩
          rcases hex_some with ⟨r, hr⟩
          obtain ⟨_, hreq, hrest3, hlen3⟩ := hstep_base r hr
          refine ⟨by omega, ?_⟩
          rw [hseq]
          conv => lhs; rw [Spec.readLengths]
          simp only [hnot, reduceIte, Option.bind_eq_bind, hds, Option.bind_some, hn16]
          rcases show t.value = 16 ∨ t.value = 17 ∨ t.value = 18 by omega with ht16 | ht17 | ht18
          · have hsym16 : sym = 16 := by rw [hok_t.2.1, ht16]
            have hgl := rawLens_getLast? (lens := k'.lens) (hi16 hsym16) (by omega)
            have hval16 : val.toNat = (k'.lens[i - 1]'(by omega)).toNat := by simp [hval, hsym16]
            have hr' : Spec.readExtra 3 2 t.rest = some r := by
              simpa [hsym16, repeatBase, repeatBits] using hr
            simp only [ht16, reduceIte, hgl, Option.bind_some, hr', ← hreq, ← hval16, ← hfill_lens,
              ← hrest3]
            exact (readLengths_fuel_mono cl total (Nat.le_refl _) hlen3).symm
          · have hsym17 : sym = 17 := by rw [hok_t.2.1, ht17]
            have hval17 : val.toNat = 0 := by simp [hval, hsym17]
            have hr' : Spec.readExtra 3 3 t.rest = some r := by
              simpa [hsym17, repeatBase, repeatBits] using hr
            simp only [ht17, Nat.reduceEqDiff, reduceIte, Option.bind_some, hr', ← hreq, ← hval17,
              ← hfill_lens, ← hrest3]
            exact (readLengths_fuel_mono cl total (Nat.le_refl _) hlen3).symm
          · have hsym18 : sym = 18 := by rw [hok_t.2.1, ht18]
            have hval18 : val.toNat = 0 := by simp [hval, hsym18]
            have hr' : Spec.readExtra 11 7 t.rest = some r := by
              simpa [hsym18, repeatBase, repeatBits] using hr
            simp only [ht18, Nat.reduceEqDiff, reduceIte, Option.bind_some, hr', ← hreq, ← hval18,
              ← hfill_lens, ← hrest3]
            exact (readLengths_fuel_mono cl total (Nat.le_refl _) hlen3).symm
        · have hx_none : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = none := by
            cases hx : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest with
            | none => rfl
            | some r =>
              have hbad := (hstep_base r hx).1
              rw [hbad] at hb3f; cases hb3f
          rw [hseq, Spec.readLengths]
          simp only [hnot, reduceIte, Option.bind_eq_bind, hds, Option.bind_some, hn16]
          rcases show t.value = 16 ∨ t.value = 17 ∨ t.value = 18 by omega with ht16 | ht17 | ht18
          · have hsym16 : sym = 16 := by rw [hok_t.2.1, ht16]
            have hgl := rawLens_getLast? (lens := k'.lens) (hi16 hsym16) (by omega)
            have hx' : Spec.readExtra 3 2 t.rest = none := by
              simpa [hsym16, repeatBase, repeatBits] using hx_none
            simp [ht16, hgl, hx']
          · have hsym17 : sym = 17 := by rw [hok_t.2.1, ht17]
            have hx' : Spec.readExtra 3 3 t.rest = none := by
              simpa [hsym17, repeatBase, repeatBits] using hx_none
            simp [ht17, hx']
          · have hsym18 : sym = 18 := by rw [hok_t.2.1, ht18]
            have hx' : Spec.readExtra 11 7 t.rest = none := by
              simpa [hsym18, repeatBase, repeatBits] using hx_none
            simp [ht18, hx']

private theorem readLengths_exit_none {d c b k total i c' b' k'}
    (ht : total ≤ 320) (h : ReadLengthsInv d c b k total 320 i c' b' k' none) :
    k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.dist = k.dist ∧
    (∀ cl, Models k.dist cl →
      c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
      (b.Wf → b.ok = false → b'.ok = false) ∧
      (b.Wf →
        (b.ok = true → ∀ r, Spec.readLengths cl total
            ((BitBuf.stream (Window.rest d c) b).length + 1) []
            (BitBuf.stream (Window.rest d c) b) = some r →
          b'.ok = true ∧ b'.ok = true ∧ r.value = rawLens k'.lens total ∧
            BitBuf.stream (Window.rest d c') b' = r.rest ∧
            ∀ j (hj : j < 320), j < total → (k'.lens[j]'hj).toNat < 16) ∧
        ((b.ok = false ∨ Spec.readLengths cl total
            ((BitBuf.stream (Window.rest d c) b).length + 1) []
            (BitBuf.stream (Window.rest d c) b) = none) →
          b'.ok = false))) := by
  rw [ReadLengthsInv] at h
  obtain ⟨hltab, hdtab, hkdist, hnone, -⟩ := h
  obtain ⟨hi_le, hstep, h16, hspec⟩ := hnone rfl
  have hieq : i = total := by
    by_cases hlt : i < total
    · have := hstep hlt; omega
    · omega
  subst hieq
  refine ⟨hltab, hdtab, hkdist, fun cl hm => ?_⟩
  obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl hm
  refine ⟨hci, hbwf, hbokm, hbokf, fun hwf => ?_⟩
  refine ⟨fun hok0 r hr => ?_, fun hbad => ?_⟩
  · cases hb'ok : b'.ok
    · rw [(hs hwf hok0).2 hb'ok] at hr; cases hr
    · obtain ⟨_, hseq⟩ := (hs hwf hok0).1 hb'ok
      rw [hseq] at hr
      have hl : (rawLens k'.lens i).length = i := by simp [rawLens]
      simp only [Spec.readLengths, hl, Nat.le_refl, reduceIte] at hr
      cases hr
      exact ⟨rfl, rfl, rfl, rfl, h16⟩
  · rcases hbad with hf | hrl
    · exact hbokf hwf hf
    · by_cases hok0 : b.ok = true
      · cases hb' : b'.ok
        · rfl
        · obtain ⟨_, hseq⟩ := (hs hwf hok0).1 hb'
          rw [hseq] at hrl
          have hl : (rawLens k'.lens i).length = i := by simp [rawLens]
          simp only [Spec.readLengths, hl, Nat.le_refl, reduceIte] at hrl
          cases hrl
      · exact hbokf hwf (Bool.eq_false_iff.mpr hok0)

private theorem readLengths_exit_some {d c b k total step i c' b' k' res}
    (h : ReadLengthsInv d c b k total step i c' b' k' (some res)) :
    k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.dist = k.dist ∧
    (∀ cl, Models k.dist cl →
      c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
      (b.Wf → b.ok = false → b'.ok = false) ∧
      (b.Wf →
        (b.ok = true → ∀ r, Spec.readLengths cl total
            ((BitBuf.stream (Window.rest d c) b).length + 1) []
            (BitBuf.stream (Window.rest d c) b) = some r →
          res = true ∧ b'.ok = true ∧ r.value = rawLens k'.lens total ∧
            BitBuf.stream (Window.rest d c') b' = r.rest ∧
            ∀ j (hj : j < 320), j < total → (k'.lens[j]'hj).toNat < 16) ∧
        ((b.ok = false ∨ Spec.readLengths cl total
            ((BitBuf.stream (Window.rest d c) b).length + 1) []
            (BitBuf.stream (Window.rest d c) b) = none) →
          res = false))) := by
  rw [ReadLengthsInv] at h
  obtain ⟨hltab, hdtab, hkdist, -, hsome⟩ := h
  obtain ⟨rfl, hbad⟩ := hsome res rfl
  refine ⟨hltab, hdtab, hkdist, fun cl hm => ?_⟩
  obtain ⟨hci, hbwf, hbokm, hbokf, hspec⟩ := hbad cl hm
  refine ⟨hci, hbwf, hbokm, hbokf, fun hwf => ?_⟩
  refine ⟨fun hok0 r hr => ?_, fun _ => rfl⟩
  rcases hspec hwf with hf | hn
  · rw [hf] at hok0; cases hok0
  · rw [hn] at hr; cases hr

-- The lengths of a dynamic block's codes, coded with the code-length code in `k.dist`, into
-- `k.lens`; gives false when they are malformed. Each iteration writes at least one length.
set_option mp.autoProve false in
mp def readLengths (c : &mut Reader UInt8) (b : &mut BitBuf) (k : &mut Codes) (total : usize)
    requires total ≤ 320
    ensures k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.dist = k.dist ∧
      (∀ cl, Models k.dist cl →
        c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
        (b.Wf → b.ok = false → b'.ok = false) ∧
        (b.Wf →
          (b.ok = true → ∀ r, Spec.readLengths cl total
              ((BitBuf.stream (Window.rest c_data c) b).length + 1) []
              (BitBuf.stream (Window.rest c_data c) b) = some r →
            result = true ∧ b'.ok = true ∧ r.value = rawLens k'.lens total ∧
              BitBuf.stream (Window.rest c_data c') b' = r.rest ∧
              ∀ j (hj : j < 320), j < total → (k'.lens[j]'hj).toNat < 16) ∧
          ((b.ok = false ∨ Spec.readLengths cl total
              ((BitBuf.stream (Window.rest c_data c) b).length + 1) []
              (BitBuf.stream (Window.rest c_data c) b) = none) →
            result = false))) :
    Bool := do
  let mut i : usize := 0
  for _ in 0...<min total 320
      invariant pref _ => ReadLengthsInv c_data c b k total pref.length i' c' b' k' result do
    if i >= total then break
    let sym := decode (&mut c) (&mut b) (&k.dist)
    if !b.ok || sym > 18 then return false
    if sym < 16 then
      k.lens[i] := sym.toUInt8
      i := i + 1
    else
      if sym == 16 && i == 0 then return false
      let val : UInt8 := if sym == 16 then k.lens[i - 1] else 0
      let rep := (repeatOf (&mut c) (&mut b) sym).toUsize
      if i + rep > total then return false
      fillRepeat (&mut k.lens) i rep val
      i := i + rep
  return b.ok

private theorem u64_eq_16 {x : UInt64} (h : x = 16) : x.toNat = 16 :=
  congrArg UInt64.toNat h

private theorem u64_ne_16 {x : UInt64} (h : ¬x = 16) : x.toNat ≠ 16 :=
  fun he => h (UInt64.toNat_inj.mp (by simpa using he))

mp prove readLengths by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try simp only [readLengths.Pre, readLengths.Post,
    decode.Pre, decode.Post, repeatOf.Pre, repeatOf.Post, fillRepeat.Pre, fillRepeat.Post,
    Slice.toList_toVector, Millipede.length_range_usize, List.length_nil,
    List.length_append, List.length_singleton, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true,
    and_self, ↓reduceIte, Scalar.toNat_usize, Scalar.bound_usize,
    UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, sizeMax] at *
  all_goals try trivial
  all_goals try exact window_pack_bounds _ ‹_›
  all_goals try exact window_repack_bounds ‹_›
  all_goals try (
    have hci := c.inside
    try simp only [sizeMax] at hci
    try have hres := hinv.1 (by simp)
    try subst hres
    try have := readLengths_i_le hinv.2
    try have := h_repeatOf.1
    try have := h_repeatOf.2.1
    omega)
  case loop_entry =>
    refine ⟨fun _ => trivial, readLengths_base⟩
  case loop_step.then =>
    have hres := hinv.1 (by simp); subst hres
    rcases hsp with ⟨rfl, _⟩
    exact ⟨fun _ => trivial, readLengths_break hinv.2 (Or.inr ‹_›)⟩
  case loop_step.else.then =>
    have hres := hinv.1 (by simp); subst hres
    exact ⟨fun _ => trivial, readLengths_break hinv.2 (Or.inl ‹_›)⟩
  case loop_step.else.else.then.then =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun h => absurd trivial h, readLengths_step_decErr hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›)
      (Or.inl (by cases hb : ‹BitBuf›.ok <;> simp_all))⟩
  case loop_step.else.else.else.then =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun h => absurd trivial h, readLengths_step_decErr hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›) (Or.inr (by omega))⟩
  case loop_step.else.else.else.else.then =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun _ => trivial, readLengths_step_lit h_pre.1 hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›)
      (by cases hb : ‹BitBuf›.ok <;> simp_all) (by omega)
      (by simp [UInt64.toNat_toUInt8]; omega)⟩
  case loop_step.else.else.else.else.else.then.then =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun h => absurd trivial h, readLengths_step_zeroErr hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›)
      (by cases hb : ‹BitBuf›.ok <;> simp_all) (u64_eq_16 ‹_›) (by assumption)⟩
  case loop_step.else.else.else.else.else.then.else.then.then =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun h => absurd trivial h, readLengths_step_repErr h_pre.1 hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›)
      (by cases hb : ‹BitBuf›.ok <;> simp_all)
      (by omega) (by omega) (fun _ => by omega)
      (repeatedAt_of h_repeatOf.1 h_repeatOf.2.1 h_repeatOf.2.2.1 h_repeatOf.2.2.2.1
        h_repeatOf.2.2.2.2.1 h_repeatOf.2.2.2.2.2.1 h_repeatOf.2.2.2.2.2.2 ‹_› ‹_› ‹_›) ‹_›⟩
  case loop_step.else.else.else.else.else.then.else.then.else =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun _ => trivial, readLengths_step_repOk h_pre.1 hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›)
      (by cases hb : ‹BitBuf›.ok <;> simp_all)
      (by omega) (by omega) (fun _ => by omega)
      (repeatedAt_of h_repeatOf.1 h_repeatOf.2.1 h_repeatOf.2.2.1 h_repeatOf.2.2.2.1
        h_repeatOf.2.2.2.2.1 h_repeatOf.2.2.2.2.2.1 h_repeatOf.2.2.2.2.2.2 ‹_› ‹_› ‹_›)
      (by omega)
      (by have h16 := u64_eq_16 ‹_›; simp [h16, Nat.toUInt8, UInt8.ofNat_toNat])
      h_fillRepeat⟩
  case loop_step.else.else.else.else.else.else.else.else.then =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun h => absurd trivial h, readLengths_step_repErr h_pre.1 hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›)
      (by cases hb : ‹BitBuf›.ok <;> simp_all)
      (by omega) (by omega) (fun h16 => absurd h16 (u64_ne_16 ‹_›))
      (repeatedAt_of h_repeatOf.1 h_repeatOf.2.1 h_repeatOf.2.2.1 h_repeatOf.2.2.2.1
        h_repeatOf.2.2.2.2.1 h_repeatOf.2.2.2.2.2.1 h_repeatOf.2.2.2.2.2.2 ‹_› ‹_› ‹_›) ‹_›⟩
  case loop_step.else.else.else.else.else.else.else.else.else =>
    have hres := hinv.1 (by simp); subst hres
    refine ⟨fun _ => trivial, readLengths_step_repOk h_pre.1 hinv.2 (by omega)
      (fun cl hm => decodedAt_of (h_decode cl hm) ‹_› ‹_› ‹_›)
      (by cases hb : ‹BitBuf›.ok <;> simp_all)
      (by omega) (by omega) (fun h16 => absurd h16 (u64_ne_16 ‹_›))
      (repeatedAt_of h_repeatOf.1 h_repeatOf.2.1 h_repeatOf.2.2.1 h_repeatOf.2.2.2.1
        h_repeatOf.2.2.2.2.1 h_repeatOf.2.2.2.2.2.1 h_repeatOf.2.2.2.2.2.2 ‹_› ‹_› ‹_›)
      (by omega)
      (by have hn16 := u64_ne_16 ‹_›; simp [hn16, Nat.toUInt8])
      h_fillRepeat⟩
  case loop_exit =>
    exact readLengths_exit_some (by subst ‹result = some _›; exact hinv.2)
  case loop_exit =>
    exact readLengths_exit_none h_pre.1 (by subst ‹result = none›; exact hinv.2)

-- The code-length code of a dynamic header into `k.dist`: the lengths of its first `count`
-- symbols in the order of `lengthOrder`, three bits each.
set_option mp.autoProve false in
mp def lengthCode (c : &mut Reader UInt8) (b : &mut BitBuf) (k : &mut Codes) (count : usize)
    requires count ≤ 19
    ensures c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
      (b.Wf → b.ok = false → b'.ok = false) ∧
      k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.lit = k.lit ∧
      (result = true → Models k'.dist (lensOf k'.lens 0 19)) ∧
      (b.Wf → b.ok = true →
        (∀ r, Spec.readList 3 count (BitBuf.stream (Window.rest c_data c) b) = some r →
          b'.ok = true ∧ lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value ∧
          BitBuf.stream (Window.rest c_data c') b' = r.rest ∧
          (result = true ↔ Spec.fits (Spec.codeLengthLengths r.value) = true)) ∧
        (Spec.readList 3 count (BitBuf.stream (Window.rest c_data c) b) = none →
          b'.ok = false)) :
    Bool := do
  clearCodeLens (&mut k.lens)
  let order := lengthOrder.make ()
  for i in 0...<min count 19 invariant pref _ =>
      c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
      (b.Wf → b.ok = false → b'.ok = false) ∧
      k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.lit = k.lit ∧ k'.dist = k.dist ∧
      (b.Wf → b.ok = true →
        (∀ r, Spec.readList 3 (min pref.length count)
            (BitBuf.stream (Window.rest c_data c) b) = some r →
          b'.ok = true ∧ lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value ∧
          BitBuf.stream (Window.rest c_data c') b' = r.rest) ∧
        (Spec.readList 3 (min pref.length count)
            (BitBuf.stream (Window.rest c_data c) b) = none → b'.ok = false)) do
    k.lens[(order[i] % 19).toUsize] := (BitBuf.take (&mut c) (&mut b) 3).toUInt8
  fromLengths (&mut k.dist) (&k.lens) 0 19

mp prove lengthCode by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try simp only [lengthCode.Pre, lengthCode.Post, clearCodeLens.Pre, clearCodeLens.Post,
    lengthOrder.make.Post, BitBuf.take.Pre, BitBuf.take.Post, fromLengths.Pre, fromLengths.Post,
    ZeroPrefix, Window.start_lo, Window.start_hi, Slice.toList_toVector,
    Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton,
    decide_eq_true_eq, and_self, ↓reduceIte, Nat.zero_min, Scalar.toNat_u64, UInt64.reduceToNat,
    sizeMax] at *
  all_goals try trivial
  all_goals try exact window_pack_bounds _ ‹_›
  all_goals try exact window_repack_bounds ‹_›
  all_goals try (have hci := c.inside; simp only [sizeMax] at hci; omega)
  all_goals try (exfalso; simp only [UInt64.toNat_mod, UInt64.reduceToNat] at *; omega)
  case loop_entry.i =>
    refine ⟨trivial, fun h => h, fun h => h, fun _ h => h, fun _ hok => ?_⟩
    refine ⟨fun r hr => ?_, fun hnone => ?_⟩
    · simp only [Spec.readList, Option.some.injEq] at hr
      cases hr
      have hzero := lensOf_all_zero (lens := ‹Vector UInt8 320›) (start := 0) (len := 19) (by
        intro i hi hs; simpa [Nat.zero_add] using h_clearCodeLens i (by omega) hi)
      simp only [Nat.min_eq_left (by omega : 19 ≤ 288)] at hzero
      rw [hzero, codeLengthLengths_nil]
      exact ⟨hok, rfl, rfl⟩
    · simp [Spec.readList] at hnone
  case loop_step.i.then =>
    rcases hsp with ⟨rfl, _⟩
    simp only [show min 19 count = count by omega, show min pref.length count = count by omega] at hinv ⊢
    exact hinv
  case loop_step.i.else =>
    rcases hsp with ⟨rfl, _⟩
    subst h_make
    simp only [show min (pref.length + 1) count = pref.length + 1 by omega,
      show min pref.length count = pref.length by omega] at *
    have hlt_ord := codeLengthOrder_lt pref.length (by omega)
    have hord_eq := lengthOrder_eq pref.length (by omega)
    have hidx_eq : ((lengthOrder[pref.length]'(by omega) % 19).toNat) =
        Spec.codeLengthOrder.getD pref.length 0 := by
      rw [UInt64.toNat_mod, hord_eq]
      exact Nat.mod_eq_of_lt hlt_ord
    obtain ⟨hlt, htook⟩ := h_take
    have htk := tookAt_of htook ‹_› ‹_› ‹_›
    obtain ⟨hci, hbwf, hbokm, hbokf, hltab, hdtab, hlit, hdist, hspec⟩ := hinv
    refine ⟨htk.hi.trans hci, fun hwf => htk.wf (hbwf hwf), fun h => hbokm (htk.okMono h),
      (fun hwf h => by
        cases hbo : ‹BitBuf›.ok
        · rfl
        · exfalso; have := hbokf hwf h; rw [htk.okMono hbo] at this; cases this),
      hltab, hdtab, hlit, hdist, fun hwf hok => ?_⟩
    refine ⟨fun r hr => ?_, fun hnone => ?_⟩
    · rw [readList_add 3 pref.length 1] at hr
      rcases hrl : Spec.readList 3 pref.length
          (BitBuf.stream (List.take (c.hi - c.lo) (List.drop c.lo c_data.toList)) b) with _ | r0
      · simp [hrl] at hr
      · obtain ⟨hb'ok, hcl, hrest⟩ := (hspec hwf hok).1 r0 hrl
        have hr0len := (readList_length 3 pref.length _ hrl).1
        rw [hrl, Option.bind_eq_bind, Option.bind_some] at hr
        rcases Nat.lt_or_ge
            (BitBuf.stream (List.take (c'.hi - c'.lo) (List.drop c'.lo c_data.toList)) b').length 3 with hlt3 | hle3
        · have hlt3' : r0.rest.length < 3 := by rw [← hrest]; exact hlt3
          simp only [readList_one, (readBits_eq_none_iff 3 r0.rest).mpr hlt3',
            Option.map_none, Option.bind_none] at hr
          cases hr
        · have hrb := readBits_of_tookAt (hbwf hwf) hlt htk (by simp only [Window.rest]; exact hle3)
          have hok2 := htk.takeOk (hbwf hwf) (by simp only [Window.rest]; exact hle3)
          simp only [Window.rest] at hrb hok2
          rw [← hrest, readList_one, hrb] at hr
          simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hr
          cases hr
          refine ⟨by rw [hok2.1, hb'ok], ?_, rfl⟩
          have h19 : min 19 288 = 19 := Nat.min_eq_left (by omega)
          simp only [hidx_eq]
          rw [show ∀ (v : UInt8) p, Vector.set k'.lens (Spec.codeLengthOrder.getD pref.length 0) v p =
              k'.lens.set (0 + Spec.codeLengthOrder.getD pref.length 0) v (by omega) from
            fun _ _ => by simp only [Nat.zero_add]]
          rw [lensOf_set_inside (lens := k'.lens) (start := 0) (len := 19)
            (k := Spec.codeLengthOrder.getD pref.length 0)
            (by omega) (by rw [h19]; exact hlt_ord)
            (by simp [UInt64.toNat_toUInt8]; omega)]
          simp only [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega : _ < 256)]
          rw [hcl, codeLengthLengths_append r0.value _ (by rw [hr0len]; omega), hr0len]
    · rw [readList_add 3 pref.length 1] at hnone
      rcases hrl : Spec.readList 3 pref.length
          (BitBuf.stream (List.take (c.hi - c.lo) (List.drop c.lo c_data.toList)) b) with _ | r0
      · have hshort := (hspec hwf hok).2 hrl
        cases hbo : ‹BitBuf›.ok
        · rfl
        · exfalso; rw [htk.okMono hbo] at hshort; cases hshort
      · obtain ⟨_, _, hrest⟩ := (hspec hwf hok).1 r0 hrl
        rw [hrl, Option.bind_eq_bind, Option.bind_some, readList_one] at hnone
        cases hrb : Spec.readBits 3 r0.rest with
        | none =>
          rw [readBits_eq_none_iff, ← hrest] at hrb
          have hsh := (htk.takeShort (hbwf hwf) (by simp only [Window.rest]; exact hrb)).1
          exact hsh
        | some t =>
          simp [hrb] at hnone
  case loop_exit.i =>
    simp only [show min 19 count = count by omega, Window.rest] at *
    obtain ⟨hci, hbwf, hbokm, hbokf, hltab, hdtab, hlit, -, hspec⟩ := hinv
    obtain ⟨hfit, hmod⟩ := h_fromLengths
    refine ⟨hci, hbwf, hbokm, hbokf, hltab, hdtab, hlit, fun hres => hmod hres, fun hwf hok => ?_⟩
    refine ⟨fun r hr => ?_, fun hnone => (hspec hwf hok).2 hnone⟩
    obtain ⟨hb'ok, hlens, hrest⟩ := (hspec hwf hok).1 r hr
    refine ⟨hb'ok, hlens, hrest, ?_⟩
    rw [← hlens]
    exact hfit

private structure LengthCodeAt (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (b : BitBuf) (k : Codes) (count : Nat)
    (c' : Window lo₂ hi₂) (b' : BitBuf) (k' : Codes) (res : Bool) : Prop where
  hi : c'.hi = c.hi
  wf : b.Wf → b'.Wf
  okMono : b'.ok = true → b.ok = true
  okFalse : b.Wf → b.ok = false → b'.ok = false
  lenTab : k'.lenTab = k.lenTab
  distTab : k'.distTab = k.distTab
  lit : k'.lit = k.lit
  models : res = true → Models k'.dist (lensOf k'.lens 0 19)
  spec : b.Wf → b.ok = true →
    (∀ r, Spec.readList 3 count (BitBuf.stream (Window.rest d c) b) = some r →
      b'.ok = true ∧ lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value ∧
      BitBuf.stream (Window.rest d c') b' = r.rest ∧
      (res = true ↔ Spec.fits (Spec.codeLengthLengths r.value) = true)) ∧
    (Spec.readList 3 count (BitBuf.stream (Window.rest d c) b) = none → b'.ok = false)

private theorem lengthCodeAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {k k' : Codes} {count : Nat} {res : Bool}
    (h : lengthCode.Post d' w b k count res a b' k')
    (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    LengthCodeAt d c b k count c' b' k' res := by
  rw [lengthCode.Post] at h
  refine ⟨by rw [hc.2, h.1, hw.2], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_⟩
  simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using h.2.2.2.2.2.2.2.2

private structure ReadLengthsAt (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (b : BitBuf) (k : Codes) (total : Nat)
    (c' : Window lo₂ hi₂) (b' : BitBuf) (k' : Codes) (res : Bool) : Prop where
  lenTab : k'.lenTab = k.lenTab
  distTab : k'.distTab = k.distTab
  dist : k'.dist = k.dist
  spec : ∀ cl, Models k.dist cl →
    c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
    (b.Wf → b.ok = false → b'.ok = false) ∧
    (b.Wf →
      (b.ok = true → ∀ r, Spec.readLengths cl total
          ((BitBuf.stream (Window.rest d c) b).length + 1) []
          (BitBuf.stream (Window.rest d c) b) = some r →
        res = true ∧ b'.ok = true ∧ r.value = rawLens k'.lens total ∧
          BitBuf.stream (Window.rest d c') b' = r.rest ∧
          ∀ j (hj : j < 320), j < total → (k'.lens[j]'hj).toNat < 16) ∧
      ((b.ok = false ∨ Spec.readLengths cl total
          ((BitBuf.stream (Window.rest d c) b).length + 1) []
          (BitBuf.stream (Window.rest d c) b) = none) →
        res = false))

private theorem readLengthsAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {k k' : Codes} {total : Nat} {res : Bool}
    (h : readLengths.Post d' w b k total res a b' k')
    (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    ReadLengthsAt d c b k total c' b' k' res := by
  rw [readLengths.Post] at h
  refine ⟨h.1, h.2.1, h.2.2.1, fun cl hm => ?_⟩
  have hs := h.2.2.2 cl hm
  refine ⟨by rw [hc.2, hs.1, hw.2], ?_⟩
  simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hs.2

private theorem getD_take_256 {xs : List Nat} {n : Nat} (hn : 256 < n) :
    (xs.take n).getD 256 0 = xs.getD 256 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte]

private theorem dynamicHeader_some_elim {bits : List Bool} {d : Spec.Taken Spec.Codes}
    (h : Spec.dynamicHeader bits = some d) :
    ∃ hlit hdist hclen listed lens,
      Spec.readExtra 257 5 bits = some hlit ∧
      Spec.readExtra 1 5 hlit.rest = some hdist ∧
      Spec.readExtra 4 4 hdist.rest = some hclen ∧
      Spec.readList 3 hclen.value hclen.rest = some listed ∧
      hlit.value ≤ 286 ∧ hdist.value ≤ 30 ∧
      Spec.fits (Spec.codeLengthLengths listed.value) = true ∧
      Spec.readLengths (Spec.codeLengthLengths listed.value) (hlit.value + hdist.value)
        (listed.rest.length + 1) [] listed.rest = some lens ∧
      (lens.value.take hlit.value).getD 256 0 ≠ 0 ∧
      Spec.fits (lens.value.take hlit.value) = true ∧
      Spec.fits (lens.value.drop hlit.value) = true ∧
      d = ⟨⟨lens.value.take hlit.value, lens.value.drop hlit.value⟩, lens.rest⟩ := by
  simp only [Spec.dynamicHeader, Option.bind_eq_bind] at h
  cases h1 : Spec.readExtra 257 5 bits with
  | none => simp [h1] at h
  | some hlit =>
    rw [h1, Option.bind_some] at h
    cases h2 : Spec.readExtra 1 5 hlit.rest with
    | none => simp [h2] at h
    | some hdist =>
      rw [h2, Option.bind_some] at h
      cases h3 : Spec.readExtra 4 4 hdist.rest with
      | none => simp [h3] at h
      | some hclen =>
        rw [h3, Option.bind_some] at h
        cases h4 : Spec.readList 3 hclen.value hclen.rest with
        | none => simp [h4] at h
        | some listed =>
          rw [h4, Option.bind_some] at h
          split at h
          · next hc =>
            cases h5 : Spec.readLengths (Spec.codeLengthLengths listed.value)
                (hlit.value + hdist.value) (listed.rest.length + 1) [] listed.rest with
            | none => simp [h5] at h
            | some lens =>
              rw [h5, Option.bind_some] at h
              split at h
              · next hk =>
                simp only [Option.some.injEq] at h
                refine ⟨hlit, hdist, hclen, listed, lens, ?_, ?_, ?_, ?_,
                  hc.1, hc.2.1, hc.2.2, ?_, hk.1, hk.2.1, hk.2.2, h.symm⟩ <;>
                  first | rfl | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
              · cases h
          · cases h

private theorem dynamicCodes_head {d : Slice UInt8} {lo hi : Nat}
    {c : Window lo hi} {b : BitBuf}
    {c1 : Window c.lo c.hi} {b1 : BitBuf} {v1 : Nat}
    {c2 : Window c.lo c.hi} {b2 : BitBuf} {v2 : Nat}
    {c3 : Window c.lo c.hi} {b3 : BitBuf} {v3 : Nat}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4) :
    c3.hi = c.hi ∧ (b.Wf → b3.Wf) ∧ (b3.ok = true → b.ok = true) ∧
      (b.Wf → b.ok = false → b3.ok = false) ∧
      (b.Wf → b.ok = true →
        (∀ r, Spec.dynamicHeader (BitBuf.stream (Window.rest d c) b) = some r →
          b3.ok = true ∧ 257 + v1 ≤ 286 ∧ 1 + v2 ≤ 30 ∧
          ∃ listed lens,
            Spec.readList 3 (4 + v3) (BitBuf.stream (Window.rest d c3) b3) = some listed ∧
            Spec.fits (Spec.codeLengthLengths listed.value) = true ∧
            Spec.readLengths (Spec.codeLengthLengths listed.value) ((257 + v1) + (1 + v2))
              (listed.rest.length + 1) [] listed.rest = some lens ∧
            (lens.value.take (257 + v1)).getD 256 0 ≠ 0 ∧
            Spec.fits (lens.value.take (257 + v1)) = true ∧
            Spec.fits (lens.value.drop (257 + v1)) = true ∧
            r = ⟨⟨lens.value.take (257 + v1), lens.value.drop (257 + v1)⟩, lens.rest⟩) ∧
        (b3.ok = true → ∃ r1 r2 r3,
          Spec.readExtra 257 5 (BitBuf.stream (Window.rest d c) b) = some r1 ∧
          r1 = ⟨257 + v1, BitBuf.stream (Window.rest d c1) b1⟩ ∧
          Spec.readExtra 1 5 (BitBuf.stream (Window.rest d c1) b1) = some r2 ∧
          r2 = ⟨1 + v2, BitBuf.stream (Window.rest d c2) b2⟩ ∧
          Spec.readExtra 4 4 (BitBuf.stream (Window.rest d c2) b2) = some r3 ∧
          r3 = ⟨4 + v3, BitBuf.stream (Window.rest d c3) b3⟩)) := by
  have okm : b3.ok = true → b.ok = true := fun h => ht1.okMono (ht2.okMono (ht3.okMono h))
  refine ⟨ht3.hi.trans (ht2.hi.trans ht1.hi), fun hw => ht3.wf (ht2.wf (ht1.wf hw)), okm,
    (fun _ hbf => by
      by_cases hb3 : b3.ok = true
      · exfalso; rw [okm hb3] at hbf; cases hbf
      · exact Bool.eq_false_iff.mpr hb3),
    fun hw hbok => ?_⟩
  have step : ∀ {lo₁ hi₁ lo₂ hi₂ : Nat} {x : Window lo₁ hi₁} {bx : BitBuf}
      {y : Window lo₂ hi₂} {by_ : BitBuf} {base extra v : Nat}
      (hxw : bx.Wf) (hxo : bx.ok = true) (hv : v < 2 ^ extra) (ht : TookAt d x bx extra v y by_),
      (∀ r, Spec.readExtra base extra (BitBuf.stream (Window.rest d x) bx) = some r →
        by_.ok = true ∧ r = ⟨base + v, BitBuf.stream (Window.rest d y) by_⟩) ∧
      (by_.ok = true →
        Spec.readExtra base extra (BitBuf.stream (Window.rest d x) bx) =
          some ⟨base + v, BitBuf.stream (Window.rest d y) by_⟩) := by
    intro _ _ _ _ x bx y by_ base extra v hxw hxo hv ht
    refine ⟨fun r hr => ?_, fun hyo => ?_⟩
    · rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d x) bx).length extra with hlt | hle
      · have hre_none : Spec.readExtra base extra (BitBuf.stream (Window.rest d x) bx) = none := by
          simp only [Spec.readExtra, (readBits_eq_none_iff extra _).mpr hlt, Option.map_none]
        rw [hre_none] at hr; cases hr
      · have hex := readExtra_of_tookAt (base := base) hxw hv ht hle
        have hok := (ht.takeOk hxw hle).1
        rw [hex] at hr; cases hr
        exact ⟨by rw [hok, hxo], rfl⟩
    · rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d x) bx).length extra with hlt | hle
      · have hbad := (ht.takeShort hxw hlt).1; rw [hbad] at hyo; cases hyo
      · exact readExtra_of_tookAt hxw hv ht hle
  refine ⟨fun r hr => ?_, fun hb3 => ?_⟩
  · obtain ⟨hlit, hdist, hclen, listed, lens, he1, he2, he3, hlist, h286, h30, hfitc, hrl, heob,
      hfitl, hfitd, rfl⟩ := dynamicHeader_some_elim hr
    obtain ⟨hb1, heq1⟩ := (step hw hbok hv1 ht1).1 hlit he1
    subst heq1
    obtain ⟨hb2, heq2⟩ := (step (ht1.wf hw) hb1 hv2 ht2).1 hdist he2
    subst heq2
    obtain ⟨hb3, heq3⟩ := (step (ht2.wf (ht1.wf hw)) hb2 hv3 ht3).1 hclen he3
    subst heq3
    exact ⟨hb3, h286, h30, listed, lens, hlist, hfitc, hrl, heob, hfitl, hfitd, rfl⟩
  · have hb2 : b2.ok = true := ht3.okMono hb3
    have hb1 : b1.ok = true := ht2.okMono hb2
    have hre1 := (step (base := 257) hw hbok hv1 ht1).2 hb1
    have hre2 := (step (base := 1) (ht1.wf hw) hb1 hv2 ht2).2 hb2
    have hre3 := (step (base := 4) (ht2.wf (ht1.wf hw)) hb2 hv3 ht3).2 hb3
    exact ⟨_, _, _, hre1, rfl, hre2, rfl, hre3, rfl⟩

@[irreducible] public def DynamicCodesPost (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (b : BitBuf) (k : Codes) (res : Bool)
    (c' : Window lo₂ hi₂) (b' : BitBuf) (k' : Codes) : Prop :=
  c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
  (b.Wf → b.ok = false → b'.ok = false) ∧
  k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧
  (b.Wf →
    (b.ok = true → ∀ r, Spec.dynamicHeader (BitBuf.stream (Window.rest d c) b) = some r →
      res = true ∧ b'.ok = true ∧ Models k'.lit r.value.lit ∧ Models k'.dist r.value.dist ∧
        BitBuf.stream (Window.rest d c') b' = r.rest) ∧
    ((b.ok = false ∨ Spec.dynamicHeader (BitBuf.stream (Window.rest d c) b) = none) →
      res = false))

private theorem dynamicCodesPost_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {k k' : Codes} {res : Bool}
    (h : DynamicCodesPost d' w b k res a b' k') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    DynamicCodesPost d c b k res c' b' k' := by
  rw [DynamicCodesPost] at h ⊢
  obtain ⟨hci, hwf, hbm, hbf, hlt, hdt, hspec⟩ := h
  refine ⟨by rw [hc.2, hci, hw.2], hwf, hbm, hbf, hlt, hdt, fun hbw => ?_⟩
  obtain ⟨h1, h2⟩ := hspec hbw
  refine ⟨fun hbok r hr => ?_, fun hor => h2 ?_⟩
  · have hr' := h1 hbok r (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hr)
    refine ⟨hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2.1, ?_⟩
    simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hr'.2.2.2.2
  · rcases hor with hf | hnone
    · exact Or.inl hf
    · exact Or.inr (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hnone)

private theorem dynamicCodes_fail_bounds {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k : Codes} {c1 c2 c3 : Window c.lo c.hi} {b1 b2 b3 : BitBuf} {v1 v2 v3 : Nat}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (hbad : 286 < v1 + 257 ∨ 30 < v2 + 1) :
    DynamicCodesPost d c b k false c3 b3 k := by
  obtain ⟨hci, hbwf, hbokm, hbokf, hspec⟩ := dynamicCodes_head ht1 hv1 ht2 hv2 ht3 hv3
  rw [DynamicCodesPost]
  refine ⟨hci, hbwf, hbokm, hbokf, rfl, rfl, fun hw => ⟨fun hbok r hr => ?_, fun _ => rfl⟩⟩
  obtain ⟨_, h286, h30, _⟩ := (hspec hw hbok).1 r hr
  omega

private theorem dynamicCodes_fail_lc {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k k4 : Codes} {c1 c2 c3 c4 : Window c.lo c.hi} {b1 b2 b3 b4 : BitBuf} {v1 v2 v3 : Nat}
    {res_lc : Bool}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (hlc : LengthCodeAt d c3 b3 k (v3 + 4) c4 b4 k4 res_lc)
    (hlc_bad : res_lc = false) :
    DynamicCodesPost d c b k false c4 b4 k4 := by
  subst hlc_bad
  obtain ⟨hci3, hbwf3, hbokm3, hbokf3, hspec3⟩ := dynamicCodes_head ht1 hv1 ht2 hv2 ht3 hv3
  rw [DynamicCodesPost]
  refine ⟨hlc.hi.trans hci3, fun hw => hlc.wf (hbwf3 hw), fun ho => hbokm3 (hlc.okMono ho),
    fun hw hf => hlc.okFalse (hbwf3 hw) (hbokf3 hw hf), hlc.lenTab, hlc.distTab,
    fun hw => ⟨fun hbok r hr => ?_, fun _ => rfl⟩⟩
  obtain ⟨hb3, _, _, listed, lens, hlist, hfitc, _⟩ := (hspec3 hw hbok).1 r hr
  have hlist' : Spec.readList 3 (v3 + 4) (BitBuf.stream (Window.rest d c3) b3) = some listed := by
    simpa only [Nat.add_comm] using hlist
  have hlcs := ((hlc.spec (hbwf3 hw) hb3).1 listed hlist').2.2.2
  exact absurd (hlcs.mpr hfitc) (by decide)

private theorem dynamicCodes_fail_rl {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k k4 k5 : Codes} {c1 c2 c3 c4 c5 : Window c.lo c.hi} {b1 b2 b3 b4 b5 : BitBuf}
    {v1 v2 v3 : Nat} {res_lc res_rl : Bool}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (hlc : LengthCodeAt d c3 b3 k (v3 + 4) c4 b4 k4 res_lc) (hlc_ok : res_lc = true)
    (hrl : ReadLengthsAt d c4 b4 k4 ((v1 + 257) + (v2 + 1)) c5 b5 k5 res_rl)
    (hrl_bad : res_rl = false) :
    DynamicCodesPost d c b k false c5 b5 k5 := by
  subst hlc_ok; subst hrl_bad
  obtain ⟨hci3, hbwf3, hbokm3, hbokf3, hspec3⟩ := dynamicCodes_head ht1 hv1 ht2 hv2 ht3 hv3
  have hmcl := hlc.models rfl
  obtain ⟨hci4, hbwf4, hbokm4, hbokf4, hrls⟩ := hrl.spec _ hmcl
  rw [DynamicCodesPost]
  refine ⟨hci4.trans (hlc.hi.trans hci3), fun hw => hbwf4 (hlc.wf (hbwf3 hw)),
    fun ho => hbokm3 (hlc.okMono (hbokm4 ho)),
    fun hw hf => hbokf4 (hlc.wf (hbwf3 hw)) (hlc.okFalse (hbwf3 hw) (hbokf3 hw hf)),
    hrl.lenTab.trans hlc.lenTab, hrl.distTab.trans hlc.distTab,
    fun hw => ⟨fun hbok r hr => ?_, fun _ => rfl⟩⟩
  obtain ⟨hb3, _, _, listed, lens, hlist, hfitc, hrl_spec, _⟩ := (hspec3 hw hbok).1 r hr
  have hlist' : Spec.readList 3 (v3 + 4) (BitBuf.stream (Window.rest d c3) b3) = some listed := by
    simpa only [Nat.add_comm] using hlist
  obtain ⟨hb4, hcl_eq, hrest4, _⟩ := (hlc.spec (hbwf3 hw) hb3).1 listed hlist'
  have hrl_spec' : Spec.readLengths (lensOf k4.lens 0 19) ((v1 + 257) + (v2 + 1))
      ((BitBuf.stream (Window.rest d c4) b4).length + 1) []
      (BitBuf.stream (Window.rest d c4) b4) = some lens := by
    rw [hcl_eq, hrest4, Nat.add_comm v1 257, Nat.add_comm v2 1]; exact hrl_spec
  have ⟨hres, _⟩ := (hrls (hlc.wf (hbwf3 hw))).1 hb4 lens hrl_spec'
  cases hres

private theorem dynamicCodes_tail_setup {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k k4 k5 : Codes} {c1 c2 c3 c4 c5 : Window c.lo c.hi} {b1 b2 b3 b4 b5 : BitBuf}
    {v1 v2 v3 : Nat} {res_lc res_rl : Bool}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (h286 : v1 + 257 ≤ 286) (h30 : v2 + 1 ≤ 30)
    (hlc : LengthCodeAt d c3 b3 k (v3 + 4) c4 b4 k4 res_lc) (hlc_ok : res_lc = true)
    (hrl : ReadLengthsAt d c4 b4 k4 ((v1 + 257) + (v2 + 1)) c5 b5 k5 res_rl)
    (hrl_ok : res_rl = true) :
    c5.hi = c.hi ∧ (b.Wf → b5.Wf) ∧ (b5.ok = true → b.ok = true) ∧
    (b.Wf → b.ok = false → b5.ok = false) ∧
    k5.lenTab = k.lenTab ∧ k5.distTab = k.distTab ∧
    (b.Wf → b.ok = false → False) ∧
    (b.Wf → b.ok = true →
      (∀ r, Spec.dynamicHeader (BitBuf.stream (Window.rest d c) b) = some r →
        b5.ok = true ∧ r.value.lit = lensOf k5.lens 0 (v1 + 257) ∧
        r.value.dist = lensOf k5.lens (v1 + 257) (v2 + 1) ∧
        BitBuf.stream (Window.rest d c5) b5 = r.rest ∧
        (k5.lens[256]'(by omega)).toNat ≠ 0 ∧
        Spec.fits (lensOf k5.lens 0 (v1 + 257)) = true ∧
        Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1)) = true) ∧
      (Spec.dynamicHeader (BitBuf.stream (Window.rest d c) b) = none →
        (k5.lens[256]'(by omega)).toNat = 0 ∨
        Spec.fits (lensOf k5.lens 0 (v1 + 257)) = false ∨
        Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1)) = false)) := by
  subst hlc_ok; subst hrl_ok
  obtain ⟨hci3, hbwf3, hbokm3, hbokf3, hspec3⟩ := dynamicCodes_head ht1 hv1 ht2 hv2 ht3 hv3
  have hmcl := hlc.models rfl
  obtain ⟨hci4, hbwf4, hbokm4, hbokf4, hrls⟩ := hrl.spec _ hmcl
  have hwf_false : b.Wf → b.ok = false → False := fun hw hf => by
    have hf3 := hbokf3 hw hf
    have hf4 := hlc.okFalse (hbwf3 hw) hf3
    have hbad := (hrls (hlc.wf (hbwf3 hw))).2 (Or.inl hf4)
    cases hbad
  refine ⟨hci4.trans (hlc.hi.trans hci3), fun hw => hbwf4 (hlc.wf (hbwf3 hw)),
    fun ho => hbokm3 (hlc.okMono (hbokm4 ho)),
    fun hw hf => hbokf4 (hlc.wf (hbwf3 hw)) (hlc.okFalse (hbwf3 hw) (hbokf3 hw hf)),
    hrl.lenTab.trans hlc.lenTab, hrl.distTab.trans hlc.distTab, hwf_false, fun hw hbok => ?_⟩
  refine ⟨fun r hr => ?_, fun hnone => ?_⟩
  · obtain ⟨hb3, _, _, listed, lens, hlist, hfitc, hrl_spec, heob, hfitl, hfitd, rfl⟩ :=
      (hspec3 hw hbok).1 r hr
    have hlist' : Spec.readList 3 (v3 + 4) (BitBuf.stream (Window.rest d c3) b3) = some listed := by
      simpa only [Nat.add_comm] using hlist
    obtain ⟨hb4, hcl_eq, hrest4, _⟩ := (hlc.spec (hbwf3 hw) hb3).1 listed hlist'
    have hrl_spec' : Spec.readLengths (lensOf k4.lens 0 19) ((v1 + 257) + (v2 + 1))
        ((BitBuf.stream (Window.rest d c4) b4).length + 1) []
        (BitBuf.stream (Window.rest d c4) b4) = some lens := by
      rw [hcl_eq, hrest4, Nat.add_comm v1 257, Nat.add_comm v2 1]; exact hrl_spec
    obtain ⟨_, hb5, hval, hrest5, hlt16⟩ := (hrls (hlc.wf (hbwf3 hw))).1 hb4 lens hrl_spec'
    obtain ⟨htake, hdrop⟩ := rawLens_take_drop (lens := k5.lens) (a := v1 + 257) (b := v2 + 1)
      (by omega) (by omega) (by omega) hlt16
    have heob' : (k5.lens[256]'(by omega)).toNat ≠ 0 := by
      rw [← rawLens_getD (n := (v1 + 257) + (v2 + 1)) (i := 256) (by omega) (by omega), ← hval,
        ← getD_take_256 (by omega : 256 < v1 + 257)]
      simpa only [Nat.add_comm] using heob
    rw [← hval] at htake hdrop
    rw [Nat.add_comm 257 v1] at hfitl hfitd
    rw [htake] at hfitl
    rw [hdrop] at hfitd
    exact ⟨hb5, by rw [Nat.add_comm 257 v1, htake], by rw [Nat.add_comm 257 v1, hdrop],
      hrest5, heob', hfitl, hfitd⟩
  · by_cases h256_z : (k5.lens[256]'(by omega)).toNat = 0
    · exact Or.inl h256_z
    · by_cases hfl : Spec.fits (lensOf k5.lens 0 (v1 + 257)) = false
      · exact Or.inr (Or.inl hfl)
      · by_cases hfd : Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1)) = false
        · exact Or.inr (Or.inr hfd)
        · exfalso
          have hflit : Spec.fits (lensOf k5.lens 0 (v1 + 257)) = true := by
            cases hx : Spec.fits (lensOf k5.lens 0 (v1 + 257)) with
            | false => exact absurd hx hfl
            | true => rfl
          have hfdist : Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1)) = true := by
            cases hx : Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1)) with
            | false => exact absurd hx hfd
            | true => rfl
          have h256_nz : (k5.lens[256]'(by omega)).toNat ≠ 0 := h256_z
          have hb4 : b4.ok = true := by
            cases h4 : b4.ok with
            | false => have hc := (hrls (hlc.wf (hbwf3 hw))).2 (Or.inl h4); cases hc
            | true => rfl
          have hb3 : b3.ok = true := hlc.okMono hb4
          obtain ⟨r1, r2, r3, hr1, hr1e, hr2, hr2e, hr3, hr3e⟩ := (hspec3 hw hbok).2 hb3
          have hlist_some : ∃ listed, Spec.readList 3 (v3 + 4) (BitBuf.stream (Window.rest d c3) b3) = some listed := by
            cases hl : Spec.readList 3 (v3 + 4) (BitBuf.stream (Window.rest d c3) b3) with
            | none => have hbad := (hlc.spec (hbwf3 hw) hb3).2 hl; rw [hbad] at hb4; cases hb4
            | some listed => exact ⟨listed, rfl⟩
          rcases hlist_some with ⟨listed, hlisted⟩
          obtain ⟨_, hcl_eq, hrest4, hfit_iff⟩ := (hlc.spec (hbwf3 hw) hb3).1 listed hlisted
          have hfitc : Spec.fits (Spec.codeLengthLengths listed.value) = true := hfit_iff.mp rfl
          have hrl_some : ∃ lens, Spec.readLengths (lensOf k4.lens 0 19) ((v1 + 257) + (v2 + 1))
              ((BitBuf.stream (Window.rest d c4) b4).length + 1) []
              (BitBuf.stream (Window.rest d c4) b4) = some lens := by
            cases hl : Spec.readLengths (lensOf k4.lens 0 19) ((v1 + 257) + (v2 + 1))
                ((BitBuf.stream (Window.rest d c4) b4).length + 1) []
                (BitBuf.stream (Window.rest d c4) b4) with
            | none => have hbad := (hrls (hlc.wf (hbwf3 hw))).2 (Or.inr hl); cases hbad
            | some lens => exact ⟨lens, rfl⟩
          rcases hrl_some with ⟨lens, hlens⟩
          obtain ⟨_, _, hval, _, hlt16⟩ := (hrls (hlc.wf (hbwf3 hw))).1 hb4 lens hlens
          obtain ⟨htake, hdrop⟩ := rawLens_take_drop (lens := k5.lens) (a := v1 + 257) (b := v2 + 1)
            (by omega) (by omega) (by omega) hlt16
          rw [← hval] at htake hdrop
          have heob_nat : (lens.value.take (v1 + 257)).getD 256 0 ≠ 0 := by
            rw [getD_take_256 (by omega : 256 < v1 + 257), hval,
              rawLens_getD (n := (v1 + 257) + (v2 + 1)) (i := 256) (by omega) (by omega)]
            exact h256_nz
          have hlisted' : Spec.readList 3 (4 + v3) (BitBuf.stream (Window.rest d c3) b3) = some listed := by
            simpa only [Nat.add_comm] using hlisted
          have hlens' : Spec.readLengths (Spec.codeLengthLengths listed.value) ((v1 + 257) + (v2 + 1))
              (listed.rest.length + 1) [] listed.rest = some lens := by
            rw [← hcl_eq, ← hrest4]; exact hlens
          have hcond1 : v1 + 257 ≤ 286 ∧ v2 + 1 ≤ 30 ∧
              Spec.fits (Spec.codeLengthLengths listed.value) = true := ⟨h286, h30, hfitc⟩
          have hcond2 : (lens.value.take (v1 + 257)).getD 256 0 ≠ 0 ∧
              Spec.fits (lens.value.take (v1 + 257)) = true ∧
              Spec.fits (lens.value.drop (v1 + 257)) = true :=
            ⟨heob_nat, by rw [htake]; exact hflit, by rw [hdrop]; exact hfdist⟩
          have hdyn_some : ∃ x, Spec.dynamicHeader (BitBuf.stream (Window.rest d c) b) = some x := by
            simp only [Spec.dynamicHeader, Option.bind_eq_bind, hr1, hr1e, Option.bind_some, hr2, hr2e,
              hr3, hr3e, hlisted', Nat.add_comm 257 v1, Nat.add_comm 1 v2, hcond1, and_self,
              ↓reduceIte, hlens']
            split
            · exact ⟨_, rfl⟩
            · exact absurd hcond2 ‹_›
          rcases hdyn_some with ⟨_, hx⟩
          rw [hx] at hnone; cases hnone

private theorem ne_false_iff (x : Bool) : (x ≠ false) ↔ x = true := by
  cases x <;> decide

private theorem not_eq_true_iff (x : Bool) : (!x) = true ↔ x = false := by
  cases x <;> decide

private theorem dynamicCodes_fail_eob {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k k4 k5 : Codes} {c1 c2 c3 c4 c5 : Window c.lo c.hi} {b1 b2 b3 b4 b5 : BitBuf}
    {v1 v2 v3 : Nat} {res_lc res_rl : Bool}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (h286 : v1 + 257 ≤ 286) (h30 : v2 + 1 ≤ 30)
    (hlc : LengthCodeAt d c3 b3 k (v3 + 4) c4 b4 k4 res_lc) (hlc_ok : res_lc = true)
    (hrl : ReadLengthsAt d c4 b4 k4 ((v1 + 257) + (v2 + 1)) c5 b5 k5 res_rl)
    (hrl_ok : res_rl = true) (heob : k5.lens[256]'(by omega) = 0) :
    DynamicCodesPost d c b k false c5 b5 k5 := by
  obtain ⟨hci, hbwf, hbokm, hbokf, hlt, hdt, _, hspec⟩ :=
    dynamicCodes_tail_setup ht1 hv1 ht2 hv2 ht3 hv3 h286 h30 hlc hlc_ok hrl hrl_ok
  rw [DynamicCodesPost]
  refine ⟨hci, hbwf, hbokm, hbokf, hlt, hdt, fun hw => ?_⟩
  refine ⟨fun hbok r hr => ?_, fun _ => rfl⟩
  have ⟨_, _, _, _, hne, _⟩ := (hspec hw hbok).1 r hr
  exact absurd (by simp [heob]) hne

private theorem dynamicCodes_fail_lit {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k k4 k5 : Codes} {c1 c2 c3 c4 c5 : Window c.lo c.hi} {b1 b2 b3 b4 b5 : BitBuf}
    {v1 v2 v3 : Nat} {lit6 : Huffman} {res_lc res_rl res_lit : Bool}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (h286 : v1 + 257 ≤ 286) (h30 : v2 + 1 ≤ 30)
    (hlc : LengthCodeAt d c3 b3 k (v3 + 4) c4 b4 k4 res_lc) (hlc_ok : res_lc = true)
    (hrl : ReadLengthsAt d c4 b4 k4 ((v1 + 257) + (v2 + 1)) c5 b5 k5 res_rl)
    (hrl_ok : res_rl = true)
    (hlit : fromLengths.Post k5.lit k5.lens 0 (v1 + 257) res_lit lit6)
    (hlit_bad : res_lit = false) :
    DynamicCodesPost d c b k false c5 b5 { k5 with lit := lit6 } := by
  subst hlit_bad
  obtain ⟨hci, hbwf, hbokm, hbokf, hlt, hdt, _, hspec⟩ :=
    dynamicCodes_tail_setup ht1 hv1 ht2 hv2 ht3 hv3 h286 h30 hlc hlc_ok hrl hrl_ok
  rw [fromLengths.Post] at hlit
  rw [DynamicCodesPost]
  refine ⟨hci, hbwf, hbokm, hbokf, hlt, hdt, fun hw => ?_⟩
  refine ⟨fun hbok r hr => ?_, fun _ => rfl⟩
  have ⟨_, _, _, _, _, hfl, _⟩ := (hspec hw hbok).1 r hr
  exact absurd (hlit.1.mpr hfl) (by decide)

private theorem dynamicCodes_fin {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k k4 k5 : Codes} {c1 c2 c3 c4 c5 : Window c.lo c.hi} {b1 b2 b3 b4 b5 : BitBuf}
    {v1 v2 v3 : Nat} {lit6 dist6 : Huffman} {res_lc res_rl res_lit res : Bool}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (h286 : v1 + 257 ≤ 286) (h30 : v2 + 1 ≤ 30)
    (hlc : LengthCodeAt d c3 b3 k (v3 + 4) c4 b4 k4 res_lc) (hlc_ok : res_lc = true)
    (hrl : ReadLengthsAt d c4 b4 k4 ((v1 + 257) + (v2 + 1)) c5 b5 k5 res_rl)
    (hrl_ok : res_rl = true)
    (heob : ¬k5.lens[256]'(by omega) = 0)
    (hlit : fromLengths.Post k5.lit k5.lens 0 (v1 + 257) res_lit lit6) (hlit_ok : res_lit = true)
    (hdist : fromLengths.Post k5.dist k5.lens (v1 + 257) (v2 + 1) res dist6) :
    DynamicCodesPost d c b k res c5 b5 { k5 with lit := lit6, dist := dist6 } := by
  subst hlit_ok
  obtain ⟨hci, hbwf, hbokm, hbokf, hlt, hdt, hwf_f, hspec⟩ :=
    dynamicCodes_tail_setup ht1 hv1 ht2 hv2 ht3 hv3 h286 h30 hlc hlc_ok hrl hrl_ok
  rw [fromLengths.Post] at hlit hdist
  rw [DynamicCodesPost]
  refine ⟨hci, hbwf, hbokm, hbokf, hlt, hdt, fun hw => ?_⟩
  refine ⟨fun hbok r hr => ?_, fun hbad => ?_⟩
  · obtain ⟨hb5, hrl_lit, hrl_dist, hrest5, _, _, hfd⟩ := (hspec hw hbok).1 r hr
    have hres : res = true := hdist.1.mpr hfd
    refine ⟨hres, hb5, ?_, ?_, hrest5⟩
    · rw [hrl_lit]; exact hlit.2 rfl
    · rw [hrl_dist]; exact hdist.2 hres
  · rcases hbad with hf | hnone
    · exact absurd hf (fun h => hwf_f hw h)
    · by_cases hbok : b.ok = true
      · have hbad2 := (hspec hw hbok).2 hnone
        rcases hbad2 with h0 | hfl | hfd
        · exact absurd (UInt8.toNat_inj.mp (by simpa using h0)) heob
        · have hbad3 := hlit.1.mp rfl; rw [hbad3] at hfl; cases hfl
        · cases hres : res
          · rfl
          · have hbad3 := hdist.1.mp hres; rw [hbad3] at hfd; cases hfd
      · exact absurd (Bool.eq_false_iff.mpr hbok) (fun h => hwf_f hw h)

private theorem u64_add_257 {a : Nat} (h : a < 2 ^ 5) : (a + 257) % 2 ^ 64 = a + 257 :=
  Nat.mod_eq_of_lt (by omega)

private theorem u64_add_1 {a : Nat} (h : a < 2 ^ 5) : (a + 1) % 2 ^ 64 = a + 1 :=
  Nat.mod_eq_of_lt (by omega)

private theorem u64_add_4 {a : Nat} (h : a < 2 ^ 4) : (a + 4) % 2 ^ 64 = a + 4 :=
  Nat.mod_eq_of_lt (by omega)

-- The header of a dynamic block after its first three bits: the numbers of codes, the
-- code-length code, and the lengths of the literal and length code and of the distance code.
set_option mp.autoProve false in
mp def dynamicCodes (c : &mut Reader UInt8) (b : &mut BitBuf) (k : &mut Codes)
    ensures DynamicCodesPost c_data c b k result c' b' k' :
    Bool := do
  let nlen := BitBuf.take (&mut c) (&mut b) 5 + 257
  let ndist := BitBuf.take (&mut c) (&mut b) 5 + 1
  let ncode := BitBuf.take (&mut c) (&mut b) 4 + 4
  if nlen > 286 || ndist > 30 then return false
  if !lengthCode (&mut c) (&mut b) (&mut k) ncode.toUsize then return false
  let n := nlen.toUsize
  if !readLengths (&mut c) (&mut b) (&mut k) (n + ndist.toUsize) then return false
  if k.lens[256] == 0 then return false
  if !fromLengths (&mut k.lit) (&k.lens) 0 n then return false
  fromLengths (&mut k.dist) (&k.lens) n ndist.toUsize

private theorem window_slice_inside {d d' : Slice UInt8} (c : Window 0 d.len)
    (hd : d'.toList = d.toList) :
    0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ d'.len ∧ d'.len ≤ sizeMax := by
  have := c.inside; have : d'.len = d.len := by simp [Slice.len, hd]
  omega

private theorem took_window_inside {d : Slice UInt8} {c : Window 0 d.len}
    {d' : Slice UInt8} {w : Window 0 d'.len} {b b' : BitBuf} {n v : Nat} {a : Window w.lo w.hi}
    (_ : BitBuf.Took d' w b n v a b') (hw : w.lo = c.lo ∧ w.hi = c.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ sizeMax := by
  have := a.inside; have := c.inside; simp only [Slice.len] at *; omega

mp prove dynamicCodes by
  mp_vcgen
  all_goals try simp only [dynamicCodes.Pre, dynamicCodes.Post,
    BitBuf.take.Pre, BitBuf.take.Post, lengthCode.Pre,
    readLengths.Pre, fromLengths.Pre, Window.start_lo, Window.start_hi, Slice.toList_toVector,
    decide_eq_true_eq, ne_false_iff, not_eq_true_iff, beq_iff_eq, and_self, ↓reduceIte,
    Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64, Scalar.bound_u64,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat, sizeMax] at *
  all_goals try exact True.intro
  all_goals try exact absurd True.intro ‹¬True›
  all_goals try exact window_pack_bounds _ ‹_›
  all_goals try exact window_slice_inside _ ‹_›
  all_goals try exact window_repack_bounds ‹_›
  all_goals try exact took_window_inside h_take.2 ‹_›
  all_goals try rw [u64_add_257 h_take.1] at *
  all_goals try rw [u64_add_1 h_take_2.1] at *
  all_goals try rw [u64_add_4 h_take_3.1] at *
  all_goals try omega
  all_goals try (have hci := c.inside; simp only [sizeMax] at hci; omega)
  all_goals try mp_case obligation => trivial
  all_goals try mp_case pre => trivial
  case post.then.then =>
    exact dynamicCodes_fail_bounds
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1 (Or.inl ‹_›)
  case post.else.then =>
    exact dynamicCodes_fail_bounds
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1 (Or.inr ‹_›)
  case post.else.else.then =>
    exact dynamicCodes_fail_lc
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1
      (lengthCodeAt_of h_lengthCode ‹_› ‹_› ‹_›) (by assumption)
  case post.else.else.else.then =>
    exact dynamicCodes_fail_rl
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1
      (lengthCodeAt_of h_lengthCode ‹_› ‹_› ‹_›) (by assumption)
      (readLengthsAt_of h_readLengths ‹_› ‹_› ‹_›) (by assumption)
  case post.else.else.else.else.then =>
    exact dynamicCodes_fail_eob
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1 (by omega) (by omega)
      (lengthCodeAt_of h_lengthCode ‹_› ‹_› ‹_›) (by assumption)
      (readLengthsAt_of h_readLengths ‹_› ‹_› ‹_›) (by assumption) ‹_›
  case post.else.else.else.else.else.then =>
    exact dynamicCodes_fail_lit
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1 (by omega) (by omega)
      (lengthCodeAt_of h_lengthCode ‹_› ‹_› ‹_›) (by assumption)
      (readLengthsAt_of h_readLengths ‹_› ‹_› ‹_›) (by assumption)
      h_fromLengths (by assumption)
  case post.else.else.else.else.else.else =>
    exact dynamicCodes_fin
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1 (by omega) (by omega)
      (lengthCodeAt_of h_lengthCode ‹_› ‹_› ‹_›) (by assumption)
      (readLengthsAt_of h_readLengths ‹_› ‹_› ‹_›) (by assumption)
      ‹_› h_fromLengths (by assumption) h_fromLengths_2
  all_goals try trivial

private theorem Phase.eval_header_dynamic_of (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht2 : btype.value = 2)
    (r : Spec.Taken Spec.Codes) (hdyn : Spec.dynamicHeader btype.rest = some r) :
    Phase.eval (.header hist) bits =
      Phase.eval (.codes (bfinal.value == 1) r.value.lit r.value.dist hist) r.rest := by
  have hbfl := readBits_rest_length 1 bits hbf
  have hbtl := readBits_rest_length 2 bfinal.rest hbt
  have hdl := dynamicHeader_rest_length hdyn
  have h20 : ¬ (2 : Nat) = 0 := by omega
  have h21 : ¬ (2 : Nat) = 1 := by omega
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp only [Option.bind_eq_bind, hbf, Option.bind_some, Spec.block, hbt, ht2, h20, h21,
    reduceIte, hdyn]
  cases hc : Spec.codes r.value.lit r.value.dist (r.rest.length + 1) r.rest hist with
  | none => simp only [Option.bind_none]
  | some d =>
    have hcl := codes_rest_length _ _ hc
    simp only [Option.bind_some]
    by_cases hfin : bfinal.value = 1
    · simp [hfin]
    · simp only [hfin, beq_iff_eq, reduceIte]
      exact (blocks_fuel_mono (fuel₁ := d.rest.length + 1) (fuel₂ := bits.length)
        (by omega) (by omega)).symm

private theorem eval_header_none_1 (hist : List UInt8) (bits : List Bool)
    (h : Spec.readBits 1 bits = none) : Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [h]

private theorem eval_header_none_2 (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (hbt : Spec.readBits 2 bfinal.rest = none) : Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [hbf, Spec.block, hbt]

private theorem eval_header_none_stored (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht0 : btype.value = 0) (hs : Spec.stored btype.rest hist = none) :
    Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [hbf, Spec.block, hbt, ht0, hs]

private theorem eval_header_none_dyn (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht2 : btype.value = 2) (hd : Spec.dynamicHeader btype.rest = none) :
    Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [hbf, Spec.block, hbt, ht2, hd]

private theorem eval_header_none_kind (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (h0 : btype.value ≠ 0) (h1 : btype.value ≠ 1) (h2 : btype.value ≠ 2) :
    Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [hbf, Spec.block, hbt, h0, h1, h2]

@[irreducible] public def HeaderPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (k : Codes) (c' : Window c.lo c.hi) (b' : BitBuf) (blk' : Block) (k' : Codes) : Prop :=
  c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧
  (b.Wf → b.ok = true → CodesInv k →
    ∀ win out hist, out ≤ 98304 → WindowMatches hist out win →
      ∃ p', StateInv b' blk' k' win out p' ∧
        (p' ≠ .error → p'.hist = hist ∧
          Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
            Phase.measure (.header hist) (BitBuf.stream (Window.rest d c) b)) ∧
        Phase.eval (.header hist) (BitBuf.stream (Window.rest d c) b) =
          Phase.eval p' (BitBuf.stream (Window.rest d c') b'))

private theorem nat_beq_iff (a b : Nat) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

private theorem header_stored {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k : Codes}
    {c1 c2 c3 c4 : Window c.lo c.hi} {b1 b2 b3 b4 b5 : BitBuf} {blk' : Block}
    {vlast vlen vcheck : Nat}
    (ht1 : TookAt d c b 1 vlast c1 b1) (hv1 : vlast < 2 ^ 1)
    (ht2 : TookAt d c1 b1 2 0 c2 b2)
    (hal : BitBuf.Aligned b2 b3)
    (ht3 : TookAt d c2 b3 16 vlen c3 b4) (hv3 : vlen < 2 ^ 16)
    (ht4 : TookAt d c3 b4 16 vcheck c4 b5) (hv4 : vcheck < 2 ^ 16)
    (hlast : blk'.last = decide (vlast = 1))
    (hleft : blk'.left.toNat = vlen)
    (hmode : blk'.mode = if vlen ^^^ vcheck = 65535 then modeStored else modeError) :
    HeaderPost d c b k c4 b5 blk' k := by
  have hwf5 : b.Wf → b5.Wf := fun hw => ht4.wf (ht3.wf (hal.wf (ht2.wf (ht1.wf hw))))
  rw [HeaderPost]
  refine ⟨ht4.hi.trans (ht3.hi.trans (ht2.hi.trans ht1.hi)), hwf5, rfl, rfl,
    fun hw hbok hk win out hist ho hm => ?_⟩
  by_cases hgood : b5.ok = true ∧ vlen ^^^ vcheck = 65535
  · rcases hgood with ⟨hb5, hxor⟩
    have hb4 : b4.ok = true := ht4.okMono hb5
    have hb3 : b3.ok = true := ht3.okMono hb4
    have hb2 : b2.ok = true := by rw [← hal.ok]; exact hb3
    have hb1 : b1.ok = true := ht2.okMono hb2
    have h1l : 1 ≤ (BitBuf.stream (Window.rest d c) b).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with hlt | hle
      · have hbad := (ht1.takeShort hw hlt).1; rw [hbad] at hb1; cases hb1
      · exact hle
    have hr1 := readBits_of_tookAt hw hv1 ht1 h1l
    have h2l : 2 ≤ (BitBuf.stream (Window.rest d c1) b1).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length 2 with hlt | hle
      · have hbad := (ht2.takeShort (ht1.wf hw) hlt).1; rw [hbad] at hb2; cases hb2
      · exact hle
    have hr2 := readBits_of_tookAt (ht1.wf hw) (by omega) ht2 h2l
    have hal_eq : BitBuf.stream (Window.rest d c2) b3 =
        Spec.align (BitBuf.stream (Window.rest d c2) b2) :=
      stream_align (ht2.wf (ht1.wf hw)) hal
    have h3l : 16 ≤ (BitBuf.stream (Window.rest d c2) b3).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c2) b3).length 16 with hlt | hle
      · have hbad := (ht3.takeShort (hal.wf (ht2.wf (ht1.wf hw))) hlt).1
        rw [hbad] at hb4; cases hb4
      · exact hle
    have hr3 := readBits_of_tookAt (hal.wf (ht2.wf (ht1.wf hw))) hv3 ht3 h3l
    have h4l : 16 ≤ (BitBuf.stream (Window.rest d c3) b4).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b4).length 16 with hlt | hle
      · have hbad := (ht4.takeShort (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) hlt).1
        rw [hbad] at hb5; cases hb5
      · exact hle
    have hr4 := readBits_of_tookAt (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) hv4 ht4 h4l
    have hr3' : Spec.readBits 16 (Spec.align (BitBuf.stream (Window.rest d c2) b2)) =
        some ⟨vlen, BitBuf.stream (Window.rest d c3) b4⟩ := by
      rw [← hal_eq]; exact hr3
    have hsum : vlen + vcheck = 65535 := (xor_eq_65535_iff hv3 hv4).mp hxor
    have hl1 := readBits_rest_length 1 _ hr1
    have hl2 := readBits_rest_length 2 _ hr2
    have hl3 := readBits_rest_length 16 _ hr3'
    have hl4 := readBits_rest_length 16 _ hr4
    have hlal := align_length_le (BitBuf.stream (Window.rest d c2) b2)
    have hlen_al : (Spec.align (BitBuf.stream (Window.rest d c2) b2)).length =
        (BitBuf.stream (Window.rest d c2) b3).length := congrArg List.length hal_eq.symm
    have hmod8 : b5.count.toNat % 8 = 0 := by
      rw [← length_stream_mod8 (Window.rest d c4) b5]
      have hl3m : (BitBuf.stream (Window.rest d c2) b3).length % 8 = 0 := by
        rw [length_stream_mod8]; exact hal.mod8
      dsimp only at hl3 hl4
      omega
    have heval := Phase.eval_header_stored hist (BitBuf.stream (Window.rest d c) b)
      _ hr1 _ hr2 rfl _ hr3' _ hr4 hsum
    have hst : StateInv b5 blk' k win out (.stored blk'.last vlen hist) := by
      rw [← hleft]
      exact .stored (hwf5 hw) hb5 hk ho (by rw [hmode, hxor]; rfl) hmod8 (by omega) hm
    refine ⟨.stored blk'.last vlen hist, hst, fun _ => ⟨rfl, ?_⟩, ?_⟩
    · simp only [Phase.measure]; dsimp only at hl1 hl2 hl3 hl4; omega
    · rw [hlast, ← nat_beq_iff]; exact heval
  · refine ⟨.error, .error (hwf5 hw) hk ho ?_, fun hne => absurd rfl hne, ?_⟩
    · by_cases hb5 : b5.ok = true
      · have hne : vlen ^^^ vcheck ≠ 65535 := fun h => hgood ⟨hb5, h⟩
        exact Or.inr (by simp [hmode, hne])
      · exact Or.inl (Bool.eq_false_iff.mpr hb5)
    · rw [Phase.eval_error]
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with h1 | h1
      · exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
      · have hr1 := readBits_of_tookAt hw hv1 ht1 h1
        have hb1 : b1.ok = true := (ht1.takeOk hw h1).1 ▸ hbok
        rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length 2 with h2 | h2
        · exact eval_header_none_2 hist _ _ hr1 ((readBits_eq_none_iff 2 _).mpr h2)
        · have hr2 := readBits_of_tookAt (ht1.wf hw) (by omega) ht2 h2
          have hb2 : b2.ok = true := (ht2.takeOk (ht1.wf hw) h2).1 ▸ hb1
          have hb3 : b3.ok = true := hal.ok ▸ hb2
          have hal_eq : BitBuf.stream (Window.rest d c2) b3 =
              Spec.align (BitBuf.stream (Window.rest d c2) b2) :=
            stream_align (ht2.wf (ht1.wf hw)) hal
          rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c2) b3).length 16 with h3 | h3
          · have hs : Spec.stored (BitBuf.stream (Window.rest d c2) b2) hist = none := by
              have hnone := (readBits_eq_none_iff 16 _).mpr h3
              rw [hal_eq] at hnone
              simp [Spec.stored, hnone]
            exact eval_header_none_stored hist _ _ hr1 _ hr2 rfl hs
          · have hr3 := readBits_of_tookAt (hal.wf (ht2.wf (ht1.wf hw))) hv3 ht3 h3
            have hb4 : b4.ok = true := (ht3.takeOk (hal.wf (ht2.wf (ht1.wf hw))) h3).1 ▸ hb3
            have hr3' : Spec.readBits 16 (Spec.align (BitBuf.stream (Window.rest d c2) b2)) =
                some ⟨vlen, BitBuf.stream (Window.rest d c3) b4⟩ := by
              rw [← hal_eq]; exact hr3
            rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b4).length 16 with h4 | h4
            · have hs : Spec.stored (BitBuf.stream (Window.rest d c2) b2) hist = none := by
                have hnone := (readBits_eq_none_iff 16 _).mpr h4
                simp [Spec.stored, hr3', hnone]
              exact eval_header_none_stored hist _ _ hr1 _ hr2 rfl hs
            · have hr4 := readBits_of_tookAt (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) hv4 ht4 h4
              have hb5 : b5.ok = true := (ht4.takeOk (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) h4).1 ▸ hb4
              have hne_xor : vlen ^^^ vcheck ≠ 65535 := fun h => hgood ⟨hb5, h⟩
              have hne_sum : vlen + vcheck ≠ 65535 :=
                fun h => hne_xor ((xor_eq_65535_iff hv3 hv4).mpr h)
              have hs : Spec.stored (BitBuf.stream (Window.rest d c2) b2) hist = none := by
                simp [Spec.stored, hr3', hr4, hne_sum]
              exact eval_header_none_stored hist _ _ hr1 _ hr2 rfl hs

private theorem header_fixed {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k k' : Codes}
    {c1 c2 : Window c.lo c.hi} {b1 b2 : BitBuf} {blk' : Block} {vlast : Nat}
    (ht1 : TookAt d c b 1 vlast c1 b1) (hv1 : vlast < 2 ^ 1)
    (ht2 : TookAt d c1 b1 2 1 c2 b2)
    (hml : Models k'.lit Spec.fixedLit) (hmd : Models k'.dist (List.replicate 30 5))
    (hlt : k'.lenTab = k.lenTab) (hdt : k'.distTab = k.distTab)
    (hlast : blk'.last = decide (vlast = 1)) (hmode : blk'.mode = modeCodes) :
    HeaderPost d c b k c2 b2 blk' k' := by
  have hwf2 : b.Wf → b2.Wf := fun hw => ht2.wf (ht1.wf hw)
  rw [HeaderPost]
  refine ⟨ht2.hi.trans ht1.hi, hwf2, hlt, hdt, fun hw hbok hk win out hist ho hm => ?_⟩
  rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with h1 | h1
  · have hb1 : b1.ok = false := (ht1.takeShort hw h1).1
    have hb2 : b2.ok = false := Bool.eq_false_iff.mpr fun h => by
      have := ht2.okMono h; rw [this] at hb1; cases hb1
    refine ⟨.error, .error (hwf2 hw) ⟨hlt ▸ hk.lenTab, hdt ▸ hk.distTab⟩ ho (Or.inl hb2),
      fun h => absurd rfl h, ?_⟩
    rw [Phase.eval_error]
    exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
  · have hr1 := readBits_of_tookAt hw hv1 ht1 h1
    have hb1 : b1.ok = true := (ht1.takeOk hw h1).1 ▸ hbok
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length 2 with h2 | h2
    · have hbad := (ht2.takeShort (ht1.wf hw) h2).2.1
      omega
    · have hr2 := readBits_of_tookAt (ht1.wf hw) (by omega) ht2 h2
      have hb2 : b2.ok = true := (ht2.takeOk (ht1.wf hw) h2).1 ▸ hb1
      have hl1 := readBits_rest_length 1 _ hr1
      have hl2 := readBits_rest_length 2 _ hr2
      have heval := Phase.eval_header_fixed hist (BitBuf.stream (Window.rest d c) b)
        _ hr1 _ hr2 rfl
      refine ⟨.codes blk'.last Spec.fixedLit (List.replicate 30 5) hist,
        .codes (hwf2 hw) hb2 ⟨hlt ▸ hk.lenTab, hdt ▸ hk.distTab⟩ ho hmode hml hmd hm,
        fun _ => ⟨rfl, ?_⟩, ?_⟩
      · simp only [Phase.measure]; dsimp only at hl1 hl2; omega
      · rw [hlast, ← nat_beq_iff]; exact heval

private theorem header_dynamic {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k k' : Codes}
    {c1 c2 c3 : Window c.lo c.hi} {b1 b2 b3 : BitBuf} {blk' : Block} {vlast : Nat} {res : Bool}
    (ht1 : TookAt d c b 1 vlast c1 b1) (hv1 : vlast < 2 ^ 1)
    (ht2 : TookAt d c1 b1 2 2 c2 b2)
    (hdc : DynamicCodesPost d c2 b2 k res c3 b3 k')
    (hlast : blk'.last = decide (vlast = 1))
    (hmode : blk'.mode = if res then modeCodes else modeError) :
    HeaderPost d c b k c3 b3 blk' k' := by
  rw [DynamicCodesPost] at hdc
  obtain ⟨hci3, hbwf3, _, hbokf3, hlt, hdt, hspec⟩ := hdc
  have hwf3 : b.Wf → b3.Wf := fun hw => hbwf3 (ht2.wf (ht1.wf hw))
  rw [HeaderPost]
  refine ⟨hci3.trans (ht2.hi.trans ht1.hi), hwf3, hlt, hdt, fun hw hbok hk win out hist ho hm => ?_⟩
  rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with h1 | h1
  · have hb1 : b1.ok = false := (ht1.takeShort hw h1).1
    have hb2 : b2.ok = false := Bool.eq_false_iff.mpr fun h => by
      have := ht2.okMono h; rw [this] at hb1; cases hb1
    have hb3 : b3.ok = false := hbokf3 (ht2.wf (ht1.wf hw)) hb2
    refine ⟨.error, .error (hwf3 hw) ⟨hlt ▸ hk.lenTab, hdt ▸ hk.distTab⟩ ho (Or.inl hb3),
      fun h => absurd rfl h, ?_⟩
    rw [Phase.eval_error]
    exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
  · have hr1 := readBits_of_tookAt hw hv1 ht1 h1
    have hb1 : b1.ok = true := (ht1.takeOk hw h1).1 ▸ hbok
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length 2 with h2 | h2
    · have hbad := (ht2.takeShort (ht1.wf hw) h2).2.1
      omega
    · have hr2 := readBits_of_tookAt (ht1.wf hw) (by omega) ht2 h2
      have hb2 : b2.ok = true := (ht2.takeOk (ht1.wf hw) h2).1 ▸ hb1
      cases hdyn : Spec.dynamicHeader (BitBuf.stream (Window.rest d c2) b2) with
      | none =>
        have hres : res = false := (hspec (ht2.wf (ht1.wf hw))).2 (Or.inr hdyn)
        refine ⟨.error, .error (hwf3 hw) ⟨hlt ▸ hk.lenTab, hdt ▸ hk.distTab⟩ ho
          (Or.inr (by simp [hmode, hres])), fun h => absurd rfl h, ?_⟩
        rw [Phase.eval_error]
        exact eval_header_none_dyn hist _ _ hr1 _ hr2 rfl hdyn
      | some r =>
        obtain ⟨hres, hb3, hml, hmd, hrest⟩ := (hspec (ht2.wf (ht1.wf hw))).1 hb2 r hdyn
        have hl1 := readBits_rest_length 1 _ hr1
        have hl2 := readBits_rest_length 2 _ hr2
        have hdl := dynamicHeader_rest_length hdyn
        have heval := Phase.eval_header_dynamic_of hist (BitBuf.stream (Window.rest d c) b)
          _ hr1 _ hr2 rfl r hdyn
        refine ⟨.codes blk'.last r.value.lit r.value.dist hist,
          .codes (hwf3 hw) hb3 ⟨hlt ▸ hk.lenTab, hdt ▸ hk.distTab⟩ ho
            (by simp [hmode, hres]) hml hmd hm,
          fun _ => ⟨rfl, ?_⟩, ?_⟩
        · simp only [Phase.measure]; rw [hrest]; dsimp only at hl1 hl2; omega
        · rw [hlast, ← nat_beq_iff, hrest]; exact heval

private theorem header_bad_kind {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k : Codes}
    {c1 c2 : Window c.lo c.hi} {b1 b2 : BitBuf} {blk' : Block} {vlast vkind : Nat}
    (ht1 : TookAt d c b 1 vlast c1 b1) (hv1 : vlast < 2 ^ 1)
    (ht2 : TookAt d c1 b1 2 vkind c2 b2) (hv2 : vkind < 2 ^ 2)
    (hk0 : vkind ≠ 0) (hk1 : vkind ≠ 1) (hk2 : vkind ≠ 2)
    (hmode : blk'.mode = modeError) :
    HeaderPost d c b k c2 b2 blk' k := by
  have hwf2 : b.Wf → b2.Wf := fun hw => ht2.wf (ht1.wf hw)
  rw [HeaderPost]
  refine ⟨ht2.hi.trans ht1.hi, hwf2, rfl, rfl, fun hw _ hk win out hist ho _ => ?_⟩
  refine ⟨.error, .error (hwf2 hw) hk ho (Or.inr hmode), fun h => absurd rfl h, ?_⟩
  rw [Phase.eval_error]
  rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with h1 | h1
  · exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
  · have hr1 := readBits_of_tookAt hw hv1 ht1 h1
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length 2 with h2 | h2
    · exact eval_header_none_2 hist _ _ hr1 ((readBits_eq_none_iff 2 _).mpr h2)
    · have hr2 := readBits_of_tookAt (ht1.wf hw) hv2 ht2 h2
      exact eval_header_none_kind hist _ _ hr1 _ hr2 hk0 hk1 hk2

private theorem u64_beq_iff (x y : UInt64) : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff]
  simp [beq_iff_eq, UInt64.toNat_inj]

private theorem u64_xor_toNat (a b : UInt64) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat :=
  UInt64.toNat_xor a b

-- A block's header: the flag of the last block, the kind, and what the kind puts before the data.
set_option mp.autoProve false in
mp def header (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &mut Codes)
    ensures HeaderPost c_data c b k c' b' blk' k' : Unit := do
  let last := BitBuf.take (&mut c) (&mut b) 1
  let kind := BitBuf.take (&mut c) (&mut b) 2
  blk.last := last == 1
  let mut ok := false
  if kind == 0 then
    BitBuf.align (&mut b)
    let len := BitBuf.take (&mut c) (&mut b) 16
    let check := BitBuf.take (&mut c) (&mut b) 16
    blk.left := len
    ok := len ^^^ check == 65535
    blk.mode := modeStored
  else if kind == 1 then
    ok := fixedCodes (&mut k)
    blk.mode := modeCodes
  else if kind == 2 then
    ok := dynamicCodes (&mut c) (&mut b) (&mut k)
    blk.mode := modeCodes
  if !ok then blk.mode := modeError

mp prove header by
  mp_vcgen
  all_goals try simp only [header.Pre, header.Post, BitBuf.take.Pre, BitBuf.take.Post,
    BitBuf.align.Pre, BitBuf.align.Post, fixedCodes.Pre, fixedCodes.Post, dynamicCodes.Pre,
    dynamicCodes.Post, Window.start_lo, Window.start_hi, Slice.toList_toVector,
    decide_eq_true_eq, u64_beq_iff, u64_xor_toNat, not_eq_true_iff, ne_false_iff,
    and_self, ↓reduceIte, UInt64.reduceToNat, sizeMax] at *
  all_goals try trivial
  all_goals try exact window_pack_bounds _ ‹_›
  all_goals try exact window_slice_inside _ ‹_›
  all_goals try exact window_repack_bounds ‹_›
  all_goals try exact took_window_inside h_take.2 ‹_›
  all_goals try omega
  all_goals try (have hci := c.inside; simp only [sizeMax] at hci; omega)
  case post.then.then =>
    exact header_stored
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (h_then ▸ tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) ‹_›
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1
      (tookAt_of h_take_4.2 ‹_› ‹_› ‹_›) h_take_4.1
      rfl rfl (by simp_all [decide_eq_false_iff_not, modeError])
  case post.then.else =>
    exact header_stored
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (h_then ▸ tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) ‹_›
      (tookAt_of h_take_3.2 ‹_› ‹_› ‹_›) h_take_3.1
      (tookAt_of h_take_4.2 ‹_› ‹_› ‹_›) h_take_4.1
      rfl rfl (by simp_all [modeStored])
  case post.else.then.then =>
    exfalso; have := h_fixedCodes.1; simp_all
  case post.else.then.else =>
    exact header_fixed
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (h_then ▸ tookAt_of h_take_2.2 ‹_› ‹_› ‹_›)
      h_fixedCodes.2.1 h_fixedCodes.2.2.1 h_fixedCodes.2.2.2.1 h_fixedCodes.2.2.2.2
      rfl (by simp_all [modeCodes])
  case post.else.else.then.then =>
    exact header_dynamic
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (h_then ▸ tookAt_of h_take_2.2 ‹_› ‹_› ‹_›)
      (dynamicCodesPost_of h_dynamicCodes ‹_› ‹_› ‹_›) rfl (by simp_all [modeError])
  case post.else.else.then.else =>
    exact header_dynamic
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (h_then ▸ tookAt_of h_take_2.2 ‹_› ‹_› ‹_›)
      (dynamicCodesPost_of h_dynamicCodes ‹_› ‹_› ‹_›) rfl (by simp_all [modeCodes])
  case post.else.else.else.then =>
    exact header_bad_kind
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      ‹_› ‹_› ‹_› (by simp_all [modeError])

-- The mode after the current block.
set_option mp.autoProve false in
mp def blockEnd (blk : &mut Block)
    ensures blk'.last = blk.last ∧ blk'.left = blk.left ∧
      blk'.mode = (if blk.last then modeEnd else modeHeader) : Unit := do
  blk.mode := if blk.last then modeEnd else modeHeader

mp prove blockEnd by
  mp_vcgen
  all_goals simp_all [blockEnd.Pre, blockEnd.Post, modeEnd, modeHeader]

/-! ## Block data -/

-- Copy `len` bytes from `out - back` in the window, one byte at a time so overlaps repeat.
set_option mp.autoProve false in
mp def copyBytes (win : &mut (Arr UInt8 98304)) (out len back : usize)
    requires out + len ≤ 98304 ∧ len ≤ 258 ∧ 0 < back ∧ back ≤ out
    ensures ∀ hist, WindowMatches hist out win →
      WindowMatches (Spec.copy back hist len) (out + len) win' :
    Unit := do
  for j in 0...<min len 258 invariant pref _ =>
      ∀ hist, WindowMatches hist out win →
        WindowMatches (Spec.copy back hist (min pref.length len))
          (out + min pref.length len) win' do
    win[out + j] := win[out + j - back]

mp prove copyBytes by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals simp only [copyBytes.Pre, copyBytes.Post, Scalar.toNat_usize, Scalar.bound_usize,
    sizeMax, Millipede.length_range_usize, List.length_nil, List.length_append,
    List.length_singleton, decide_eq_true_eq, Nat.zero_min, Spec.copy, Nat.add_zero] at *
  all_goals try mp_case obligation => omega
  · assumption
  · simp only [show min 258 len = len by omega, show min pref.length len = len by omega] at *
    exact hinv
  · rcases hsp with ⟨rfl, _⟩
    simp only [show min (pref.length + 1) len = pref.length + 1 by omega,
      show min pref.length len = pref.length by omega] at *
    intro hist hw
    have hw_j := hinv hist hw
    have hget := hw_j.get_back (back := back) (by omega) (by omega) (by omega)
    have hpush := hw_j.push (by omega) (win'[out + pref.length - back]'(by omega))
    have hcopy : Spec.copy back hist (pref.length + 1) =
        Spec.copy back hist pref.length ++ [win'[out + pref.length - back]'(by omega)] := by
      rw [copy_succ_one back pref.length hist, hget]
    rw [← hcopy, Nat.add_assoc] at hpush
    exact hpush
  · simp only [show min 258 len = len by omega] at hinv
    exact hinv

-- Copy `n` bytes directly from `c` into `win[out ..< out + n]`.
set_option mp.autoProve false in
mp def copyFromReader (c : &mut Reader UInt8) (win : &mut (Arr UInt8 98304))
    (out n : usize) requires out + n ≤ 98304 ∧ n ≤ c.hi - c.lo
    ensures c'.lo = c.lo ∧ c'.hi = c.hi ∧
      (n ≤ 65536 → ∀ hist, WindowMatches hist out win →
        WindowMatches (hist ++ (Window.rest c_data c).take n) (out + n) win') :
    Unit := do
  for j in 0...<min n 65536 invariant pref _ =>
      n ≤ 65536 → ∀ hist, WindowMatches hist out win →
        WindowMatches (hist ++ (Window.rest c_data c).take (min pref.length n))
          (out + min pref.length n) win' do
    win[out + j] := c[j]

mp prove copyFromReader by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals simp only [copyFromReader.Pre, copyFromReader.Post, Scalar.toNat_usize,
    Scalar.bound_usize, sizeMax, Millipede.length_range_usize, List.length_nil,
    List.length_append, List.length_singleton, decide_eq_true_eq, Nat.zero_min,
    List.take_zero, List.append_nil, Nat.add_zero, Nat.zero_add, Slice.len,
    Window.start_lo, Window.start_hi, true_and] at *
  mp_case obligation =>
    have := c.inside; omega
  · assumption
  · intro hn
    simp only [show min 65536 n = n by omega, show min pref.length n = n by omega] at *
    exact hinv hn
  · rcases hsp with ⟨rfl, _⟩
    intro hn hist hw
    simp only [show min (pref.length + 1) n = pref.length + 1 by omega,
      show min pref.length n = pref.length by omega] at *
    have hw_j := hinv hn hist hw
    have _ := c.inside
    have hdl : c_data.len = c_data.toList.length := rfl
    have hlt : pref.length < (Window.rest c_data c).length := by
      simp only [Window.rest, List.length_take, List.length_drop]
      omega
    have hbyte : c_data.toVector[c.lo + pref.length]'(by omega) =
        (Window.rest c_data c)[pref.length]'hlt := by
      simp [Slice.toVector, Window.rest]
    have hpush := hw_j.push (by omega) (c_data.toVector[c.lo + pref.length]'(by omega))
    have htake : (Window.rest c_data c).take (pref.length + 1) =
        (Window.rest c_data c).take pref.length ++
          [c_data.toVector[c.lo + pref.length]'(by omega)] := by
      rw [List.take_succ, List.getElem?_eq_getElem hlt, ← hbyte]
      simp
    simp only [Window.rest] at htake
    rw [List.append_assoc, ← htake, Nat.add_assoc] at hpush
    exact hpush
  · intro hn
    simp only [show min 65536 n = n by omega] at hinv
    exact hinv hn

private theorem copy_append_prefix (dist : Nat) :
    ∀ (n : Nat) (hist : List UInt8), ∃ added, Spec.copy dist hist n = hist ++ added
  | 0, hist => ⟨[], by simp [Spec.copy]⟩
  | n + 1, hist => by
    obtain ⟨added, h⟩ := copy_append_prefix dist n hist
    rw [copy_succ_one, h, List.append_assoc]
    exact ⟨added ++ _, rfl⟩

private theorem lenTab_parts {k : Codes} (hk : CodesInv k) {i : Nat} (hi : i < 29) :
    (k.lenTab[i]'hi).toNat % 65536 = Spec.lengthBase.getD i 0 ∧
      (k.lenTab[i]'hi).toNat / 65536 % 32 = Spec.lengthExtra.getD i 0 := by
  have heq : (k.lenTab[i]'hi).toNat =
      Spec.lengthBase.getD i 0 + Spec.lengthExtra.getD i 0 * 65536 := by
    rw [hk.lenTab]; exact lengthCodes_eq i hi
  have hb := lengthBase_le i hi
  have he := lengthExtra_le i hi
  omega

private theorem distTab_parts {k : Codes} (hk : CodesInv k) {i : Nat} (hi : i < 30) :
    (k.distTab[i]'hi).toNat % 65536 = Spec.distBase.getD i 0 ∧
      (k.distTab[i]'hi).toNat / 65536 % 32 = Spec.distExtra.getD i 0 := by
  have heq : (k.distTab[i]'hi).toNat =
      Spec.distBase.getD i 0 + Spec.distExtra.getD i 0 * 65536 := by
    rw [hk.distTab]; exact distCodes_eq i hi
  have hb := dist_sum_le i hi 0 (Nat.two_pow_pos _)
  have he := distExtra_le i hi
  omega

private theorem u64_mod_65536 (x : UInt64) : (x % 65536).toNat = x.toNat % 65536 := by
  rw [UInt64.toNat_mod]; rfl

private theorem u64_div_65536_mod_32 (x : UInt64) :
    (x / 65536 % 32).toNat = x.toNat / 65536 % 32 := by
  rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl

private theorem u64_sub_257 {x : UInt64} (h : 257 ≤ x.toNat) :
    (x - 257).toNat = x.toNat - 257 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using h))]; rfl

private theorem vector_getElem_congr_idx {α : Type} {n : Nat} (v : Vector α n)
    {i j : Nat} (h : i = j) (hi : i < n) (hj : j < n) :
    v[i]'hi = v[j]'hj := by
  have aux : ∀ {a b : Nat} (hab : a = b) (ha : a < n) (hb : b < n), v[a]'ha = v[b]'hb := by
    intro a b hab ha hb; subst hab; rfl
  exact aux h hi hj

private theorem lenTab_u64_parts {k : Codes} (hk : CodesInv k) {x : UInt64}
    (hlo : 257 ≤ x.toNat) (hi : (x - 257).toNat < 29) :
    (k.lenTab[(x - 257).toNat]'hi).toNat % 65536 = Spec.lengthBase.getD (x.toNat - 257) 0 ∧
      (k.lenTab[(x - 257).toNat]'hi).toNat / 65536 % 32 = Spec.lengthExtra.getD (x.toNat - 257) 0 := by
  have hsub := u64_sub_257 hlo
  have hi' : x.toNat - 257 < 29 := hsub ▸ hi
  rw [vector_getElem_congr_idx k.lenTab hsub hi hi']
  exact lenTab_parts hk hi'

private theorem mod_pow64_lt {n : Nat} (hn : n < 2 ^ 64) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt hn

private theorem slice_start_bounds (d : Slice UInt8) (c : Window 0 d.len) :
    0 + d.toList.length ≤ d.toList.length ∧ d.toList.length ≤ 2 ^ 32 - 1 := by
  have := c.inside; simp only [sizeMax, Slice.len] at *; omega

private theorem window_inside_step {d : Slice UInt8} (c : Window 0 d.len)
    {lo₁ hi₁ : Nat} {v : Window lo₁ hi₁} (a : Window v.lo v.hi)
    (h : c.lo ≤ v.lo ∧ v.hi ≤ c.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ 2 ^ 32 - 1 := by
  have := a.inside; have := c.inside; simp only [sizeMax] at *; omega

private theorem window_lo_hi_of_eq {d : Slice UInt8} {c : Window 0 d.len}
    {lo₁ hi₁ : Nat} {v : Window lo₁ hi₁} (hv : v.lo = c.lo ∧ v.hi = c.hi) :
    c.lo ≤ v.lo ∧ v.hi ≤ c.hi := ⟨Nat.le_of_eq hv.1.symm, Nat.le_of_eq hv.2⟩

private theorem window_lo_hi_of_sub {d : Slice UInt8} {c : Window 0 d.len}
    {lo₁ hi₁ : Nat} {v : Window lo₁ hi₁} (u : Window c.lo c.hi) (hv : v.lo = u.lo ∧ v.hi = u.hi) :
    c.lo ≤ v.lo ∧ v.hi ≤ c.hi := by
  have := u.inside; omega

@[irreducible] public def CodePost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (blk : Block) (k : Codes) (win : Arr UInt8 98304) (out res : Nat)
    (c' : Window c.lo c.hi) (b' : BitBuf) (blk' : Block) (win' : Arr UInt8 98304) : Prop :=
  res ≤ 98304 ∧
  (b.Wf → b.ok = true → CodesInv k → blk.mode = modeCodes → out + 258 ≤ 98304 →
    ∀ hist litLens distLens,
      Models k.lit litLens → Models k.dist distLens → WindowMatches hist out win →
      ∃ p', c'.hi = c.hi ∧ StateInv b' blk' k win' res p' ∧
        Phase.StepOut (.codes blk.last litLens distLens hist) p' out res ∧
        Phase.eval (.codes blk.last litLens distLens hist) (BitBuf.stream (Window.rest d c) b) =
          Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
        (p' ≠ .error →
          Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
            Phase.measure (.codes blk.last litLens distLens hist) (BitBuf.stream (Window.rest d c) b)))

private theorem code_lit {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk : Block}
    {k : Codes} {win : Arr UInt8 98304} {out vsym : Nat}
    {c1 : Window c.lo c.hi} {b1 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hvs : vsym < 256) (ho : out + 258 ≤ 98304) :
    CodePost d c b blk k win out (out + 1) c1 b1 blk
      (win.set out (UInt8.ofNat vsym) (by omega)) := by
  rw [CodePost]
  refine ⟨by omega, fun hw hbok hk hm _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hsome : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none => have hbad := (hd1.decodeErr hw h).2; omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome with ⟨t, ht⟩
  obtain ⟨hb1, hval, hrest⟩ := hd1.decodeOk hw t ht
  have hpos := decodeFrom_pos_len litLens 15 0 0 _ t ht
  have heval := Phase.eval_codes_lit blk.last litLens distLens hist _ t ht (by omega)
  refine ⟨.codes blk.last litLens distLens (hist ++ [UInt8.ofNat vsym]), hd1.hi,
    .codes (hd1.wf hw) (hb1.trans hbok) hk (by omega) hm hml hmd (hwin.push (by omega) _),
    ⟨[UInt8.ofNat vsym], rfl, rfl⟩, ?_, fun _ => ?_⟩
  · rw [← hval] at heval; rw [hrest]; exact heval
  · simp only [Phase.measure]; rw [hrest]; omega

private theorem code_eob {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
    {k : Codes} {win : Arr UInt8 98304} {out vsym : Nat}
    {c1 : Window c.lo c.hi} {b1 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hvs : vsym = 256) (ho : out + 258 ≤ 98304)
    (_hlast : blk'.last = blk.last)
    (hmode : blk'.mode = if blk.last then modeEnd else modeHeader) :
    CodePost d c b blk k win out out c1 b1 blk' win := by
  rw [CodePost]
  refine ⟨by omega, fun hw hbok hk _ _ hist litLens distLens hml _ hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hsome : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none => have hbad := (hd1.decodeErr hw h).2; omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome with ⟨t, ht⟩
  obtain ⟨hb1, hval, hrest⟩ := hd1.decodeOk hw t ht
  have hpos := decodeFrom_pos_len litLens 15 0 0 _ t ht
  have heval := Phase.eval_codes_eob blk.last litLens distLens hist _ t ht (by omega)
  have hst : StateInv b1 blk' k win out (if blk.last then .done hist else .header hist) := by
    cases hbl : blk.last
    · exact .header (hd1.wf hw) (hb1.trans hbok) hk (by omega) (by rw [hmode, hbl]; rfl) hwin
    · exact .done (hd1.wf hw) (hb1.trans hbok) hk (by omega) (by rw [hmode, hbl]; rfl) hwin
  have hstep : Phase.StepOut (.codes blk.last litLens distLens hist)
      (if blk.last then .done hist else .header hist) out out := by
    cases hbl : blk.last <;> exact ⟨[], by simp [Phase.hist], rfl⟩
  refine ⟨if blk.last then .done hist else .header hist, hd1.hi, hst, hstep, ?_, fun _ => ?_⟩
  · rw [hrest]; exact heval
  · cases blk.last
    · simp only [Bool.false_eq_true, ↓reduceIte, Phase.measure]; rw [hrest]; omega
    · simp only [↓reduceIte, Phase.measure]; rw [hrest]; omega

private theorem code_sym_bad {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
    {k : Codes} {win : Arr UInt8 98304} {out vsym : Nat}
    {c1 : Window c.lo c.hi} {b1 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hvs : 285 < vsym) (ho : out + 258 ≤ 98304) (hmode : blk'.mode = modeError) :
    CodePost d c b blk k win out out c1 b1 blk' win := by
  rw [CodePost]
  refine ⟨by omega, fun hw _ hk _ _ hist litLens distLens hml _ _ => ?_⟩
  have hd1 := hdec litLens hml
  refine ⟨.error, hd1.hi, .error (hd1.wf hw) hk (by omega) (Or.inr hmode), rfl, ?_,
    fun h => absurd rfl h⟩
  rw [Phase.eval_error]
  simp only [Phase.eval]
  cases hc : Spec.codes litLens distLens ((BitBuf.stream (Window.rest d c) b).length + 1)
      (BitBuf.stream (Window.rest d c) b) hist with
  | none => cases blk.last <;> rfl
  | some _ =>
    exfalso
    rw [Spec.codes.eq_2] at hc
    cases hs : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none => simp [hs] at hc
    | some t =>
      have hval := (hd1.decodeOk hw t hs).2.1
      simp only [Option.bind_eq_bind, hs, Option.bind_some] at hc
      have h1 : ¬ t.value < 256 := by omega
      have h2 : t.value ≠ 256 := by omega
      have h3 : ¬ t.value - 257 < 29 := by omega
      simp [h1, h2, h3] at hc

private theorem code_dsym_bad {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
    {k : Codes} {win : Arr UInt8 98304} {out vsym lex ev1 vdsym : Nat}
    {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c1 : Window lo₁ hi₁} {b1 : BitBuf} {c2 : Window lo₂ hi₂} {b2 : BitBuf}
    {c3 : Window c.lo c.hi} {b3 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hlo : 257 ≤ vsym) (hhi : vsym ≤ 285)
    (ht1 : TookAt d c1 b1 lex ev1 c2 b2) (hv1 : ev1 < 2 ^ lex)
    (hlex : CodesInv k → lex = Spec.lengthExtra.getD (vsym - 257) 0)
    (hdec2 : ∀ l, Models k.dist l → DecodedAt d c2 b2 l vdsym c3 b3)
    (hvds : 29 < vdsym) (ho : out + 258 ≤ 98304) (hmode : blk'.mode = modeError) :
    CodePost d c b blk k win out out c3 b3 blk' win := by
  rw [CodePost]
  refine ⟨by omega, fun hw hbok hk _ _ hist litLens distLens hml hmd _ => ?_⟩
  have hd1 := hdec litLens hml
  have hd2 := hdec2 distLens hmd
  have hwf3 : b3.Wf := hd2.wf (ht1.wf (hd1.wf hw))
  refine ⟨.error, hd2.hi.trans (ht1.hi.trans hd1.hi), .error hwf3 hk (by omega) (Or.inr hmode),
    rfl, ?_, fun h => absurd rfl h⟩
  rw [Phase.eval_error]
  have hsome1 : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none => have hbad := (hd1.decodeErr hw h).2; omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome1 with ⟨tsym, htsym⟩
  obtain ⟨hb1, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
  have hnot1 : ¬ tsym.value < 256 := by omega
  have hnot2 : tsym.value ≠ 256 := by omega
  have hsub : tsym.value - 257 < 29 := by omega
  simp only [Phase.eval]
  conv => lhs; simp only []; rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, htsym, Option.bind_some, hnot1, hnot2, hsub, reduceIte,
    Option.bind_assoc]
  rw [hvs_eq] at hlex
  have hex := hlex hk
  rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length lex with hshort | hlen
  · have hnone : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
        (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest = none := by
      rw [← hrest1, ← hex]
      simp only [Spec.readExtra, (readBits_eq_none_iff lex _).mpr hshort, Option.map_none]
    simp only [hnone, Option.bind_none]
  · have hre := readExtra_of_tookAt (base := Spec.lengthBase.getD (tsym.value - 257) 0)
      (hd1.wf hw) hv1 ht1 hlen
    have hre' : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
        (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest =
        some ⟨Spec.lengthBase.getD (tsym.value - 257) 0 + ev1,
          BitBuf.stream (Window.rest d c2) b2⟩ := by
      rw [← hrest1, ← hex]; exact hre
    rw [hre', Option.bind_some]
    cases hds : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
    | none => simp only [Option.bind_none]
    | some tdsym =>
      have hds_eq := (hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym hds).2.1
      have hbad : ¬ tdsym.value < 30 := by omega
      simp [hbad]

private theorem code_copy_fail {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {k : Codes} {win : Arr UInt8 98304}
    {out vsym lbase lex ev1 vdsym dbase dex ev2 : Nat}
    {lo₁ hi₁ lo₂ hi₂ lo₃ hi₃ : Nat}
    {c1 : Window lo₁ hi₁} {b1 : BitBuf} {c2 : Window lo₂ hi₂} {b2 : BitBuf}
    {c3 : Window lo₃ hi₃} {b3 : BitBuf} {c4 : Window c.lo c.hi} {b4 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hlo : 257 ≤ vsym) (hhi : vsym ≤ 285)
    (hlbase : CodesInv k → lbase = Spec.lengthBase.getD (vsym - 257) 0)
    (hlex : CodesInv k → lex = Spec.lengthExtra.getD (vsym - 257) 0)
    (ht1 : TookAt d c1 b1 lex ev1 c2 b2) (hv1 : ev1 < 2 ^ lex)
    (hdec2 : ∀ l, Models k.dist l → DecodedAt d c2 b2 l vdsym c3 b3)
    (hvds : vdsym ≤ 29)
    (hdbase : CodesInv k → dbase = Spec.distBase.getD vdsym 0)
    (hdex : CodesInv k → dex = Spec.distExtra.getD vdsym 0)
    (ht2 : TookAt d c3 b3 dex ev2 c4 b4) (hv2 : ev2 < 2 ^ dex)
    (hfail : b4.ok = false ∨ (dbase + ev2) % 2 ^ 64 = 0 ∨ out < (dbase + ev2) % 2 ^ 64 ∨
      258 < (lbase + ev1) % 2 ^ 64)
    (ho : out + 258 ≤ 98304) (hmode : blk'.mode = modeError) :
    CodePost d c b blk k win out out c4 b4 blk' win := by
  rw [CodePost]
  refine ⟨by omega, fun hw hbok hk _ _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hd2 := hdec2 distLens hmd
  have hwf4 : b4.Wf := ht2.wf (hd2.wf (ht1.wf (hd1.wf hw)))
  refine ⟨.error, ht2.hi.trans (hd2.hi.trans (ht1.hi.trans hd1.hi)),
    .error hwf4 hk (by omega) (Or.inr hmode), rfl, ?_, fun h => absurd rfl h⟩
  rw [Phase.eval_error]
  have hsome1 : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none => have hbad := (hd1.decodeErr hw h).2; omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome1 with ⟨tsym, htsym⟩
  obtain ⟨hb1, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
  have hnot1 : ¬ tsym.value < 256 := by omega
  have hnot2 : tsym.value ≠ 256 := by omega
  have hsub : tsym.value - 257 < 29 := by omega
  have hlb := hlbase hk; have hle := hlex hk
  have hdb := hdbase hk; have hde := hdex hk
  have hvs_sub : vsym - 257 < 29 := Nat.sub_lt_left_of_lt_add hlo (Nat.lt_succ_of_le hhi)
  have hlen_le := length_sum_le (vsym - 257) hvs_sub ev1 (by rw [← hle]; exact hv1)
  have hdist_pos := distBase_pos vdsym (Nat.lt_succ_of_le hvds)
  have hdist_le := dist_sum_le vdsym (Nat.lt_succ_of_le hvds) ev2 (by rw [← hde]; exact hv2)
  have hlen_le' : lbase + ev1 ≤ 258 := by rw [hlb]; exact hlen_le
  have hdist_le' : dbase + ev2 ≤ 32768 := by rw [hdb]; exact hdist_le
  have hmod_len : (lbase + ev1) % 2 ^ 64 = lbase + ev1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen_le' (by decide))
  have hmod_dist : (dbase + ev2) % 2 ^ 64 = dbase + ev2 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdist_le' (by decide))
  simp only [Phase.eval]
  conv => lhs; simp only []; rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, htsym, Option.bind_some, hnot1, hnot2, hsub, reduceIte,
    Option.bind_assoc]
  rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length lex with hshort1 | hlen1
  · have hnone : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
        (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest = none := by
      rw [← hrest1, ← hvs_eq, ← hle]
      simp only [Spec.readExtra, (readBits_eq_none_iff lex _).mpr hshort1, Option.map_none]
    simp only [hnone, Option.bind_none]
  · have hre1 := readExtra_of_tookAt (base := lbase) (hd1.wf hw) hv1 ht1 hlen1
    have hre1' : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
        (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest =
        some ⟨lbase + ev1, BitBuf.stream (Window.rest d c2) b2⟩ := by
      rw [← hrest1, ← hvs_eq, ← hle, ← hlb]; exact hre1
    have hb2 : b2.ok = b1.ok := (ht1.takeOk (hd1.wf hw) hlen1).1
    rw [hre1', Option.bind_some]
    have hsome2 : ∃ t, Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) = some t := by
      cases h : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
      | none => have hbad := (hd2.decodeErr (ht1.wf (hd1.wf hw)) h).2; omega
      | some t => exact ⟨t, rfl⟩
    rcases hsome2 with ⟨tdsym, htdsym⟩
    obtain ⟨hb3, hvds_eq, hrest3⟩ := hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym htdsym
    have hds_lt : tdsym.value < 30 := by omega
    simp only [htdsym, Option.bind_some, hds_lt, reduceIte]
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b3).length dex with hshort2 | hlen2
    · have hnone : Spec.readExtra (Spec.distBase.getD tdsym.value 0)
          (Spec.distExtra.getD tdsym.value 0) tdsym.rest = none := by
        rw [← hrest3, ← hvds_eq, ← hde]
        simp only [Spec.readExtra, (readBits_eq_none_iff dex _).mpr hshort2, Option.map_none]
      simp only [hnone, Option.bind_none]
    · have hre2 := readExtra_of_tookAt (base := dbase)
          (hd2.wf (ht1.wf (hd1.wf hw))) hv2 ht2 hlen2
      have hre2' : Spec.readExtra (Spec.distBase.getD tdsym.value 0)
          (Spec.distExtra.getD tdsym.value 0) tdsym.rest =
          some ⟨dbase + ev2, BitBuf.stream (Window.rest d c4) b4⟩ := by
        rw [← hrest3, ← hvds_eq, ← hde, ← hdb]; exact hre2
      have hb4 : b4.ok = b3.ok := (ht2.takeOk (hd2.wf (ht1.wf (hd1.wf hw))) hlen2).1
      rw [hre2', Option.bind_some]
      have hnot_dist : ¬ dbase + ev2 ≤ hist.length := by
        have hgt : out < dbase + ev2 := by
          rcases hfail with hbf | h0 | hgt | h258
          · rw [hb4, hb3, hb2, hb1, hbok] at hbf; cases hbf
          · omega
          · omega
          · omega
        intro hle_hist
        have := (hwin.dist_le_iff (by omega : dbase + ev2 ≤ 32768)).mpr hle_hist
        omega
      simp only [hnot_dist, reduceIte]; cases blk.last <;> rfl

private theorem code_copy_ok {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk : Block} {k : Codes} {win win' : Arr UInt8 98304}
    {out vsym lbase lex ev1 vdsym dbase dex ev2 : Nat}
    {lo₁ hi₁ lo₂ hi₂ lo₃ hi₃ : Nat}
    {c1 : Window lo₁ hi₁} {b1 : BitBuf} {c2 : Window lo₂ hi₂} {b2 : BitBuf}
    {c3 : Window lo₃ hi₃} {b3 : BitBuf} {c4 : Window c.lo c.hi} {b4 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hlo : 257 ≤ vsym) (hhi : vsym ≤ 285)
    (hlbase : CodesInv k → lbase = Spec.lengthBase.getD (vsym - 257) 0)
    (hlex : CodesInv k → lex = Spec.lengthExtra.getD (vsym - 257) 0)
    (ht1 : TookAt d c1 b1 lex ev1 c2 b2) (hv1 : ev1 < 2 ^ lex)
    (hdec2 : ∀ l, Models k.dist l → DecodedAt d c2 b2 l vdsym c3 b3)
    (hvds : vdsym ≤ 29)
    (hdbase : CodesInv k → dbase = Spec.distBase.getD vdsym 0)
    (hdex : CodesInv k → dex = Spec.distExtra.getD vdsym 0)
    (ht2 : TookAt d c3 b3 dex ev2 c4 b4) (hv2 : ev2 < 2 ^ dex)
    (hb4 : b4.ok = true)
    (_hdpos : 0 < (dbase + ev2) % 2 ^ 64)
    (hdle : (dbase + ev2) % 2 ^ 64 ≤ out)
    (hlle : (lbase + ev1) % 2 ^ 64 ≤ 258)
    (ho : out + 258 ≤ 98304)
    (hcb : ∀ hist, WindowMatches hist out win →
      WindowMatches (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64))
        (out + (lbase + ev1) % 2 ^ 64) win') :
    CodePost d c b blk k win out (out + (lbase + ev1) % 2 ^ 64) c4 b4 blk win' := by
  rw [CodePost]
  refine ⟨by omega, fun hw hbok hk hm _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hd2 := hdec2 distLens hmd
  have hwf4 : b4.Wf := ht2.wf (hd2.wf (ht1.wf (hd1.wf hw)))
  have hb3 : b3.ok = true := ht2.okMono hb4
  have hb2 : b2.ok = true := hd2.okMono hb3
  have hb1 : b1.ok = true := ht1.okMono hb2
  have hlb := hlbase hk; have hle := hlex hk
  have hdb := hdbase hk; have hde := hdex hk
  have hvs_sub : vsym - 257 < 29 := Nat.sub_lt_left_of_lt_add hlo (Nat.lt_succ_of_le hhi)
  have hlen_le := length_sum_le (vsym - 257) hvs_sub ev1 (by rw [← hle]; exact hv1)
  have hdist_le := dist_sum_le vdsym (Nat.lt_succ_of_le hvds) ev2 (by rw [← hde]; exact hv2)
  have hlen_le' : lbase + ev1 ≤ 258 := by rw [hlb]; exact hlen_le
  have hdist_le' : dbase + ev2 ≤ 32768 := by rw [hdb]; exact hdist_le
  have hmod_len : (lbase + ev1) % 2 ^ 64 = lbase + ev1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen_le' (by decide))
  have hmod_dist : (dbase + ev2) % 2 ^ 64 = dbase + ev2 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdist_le' (by decide))
  have hsome1 : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none => have hbad := (hd1.decodeErr hw h).2; omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome1 with ⟨tsym, htsym⟩
  obtain ⟨_, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
  have hlen1 : lex ≤ (BitBuf.stream (Window.rest d c1) b1).length := by
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length lex with hlt | hle1
    · have hbad := (ht1.takeShort (hd1.wf hw) hlt).1; rw [hbad] at hb2; cases hb2
    · exact hle1
  have hre1 : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
      (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest =
      some ⟨lbase + ev1, BitBuf.stream (Window.rest d c2) b2⟩ := by
    rw [← hrest1, ← hvs_eq, ← hle, ← hlb]
    exact readExtra_of_tookAt (hd1.wf hw) hv1 ht1 hlen1
  have hsome2 : ∃ t, Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) = some t := by
    cases h : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
    | none => have hbad := (hd2.decodeErr (ht1.wf (hd1.wf hw)) h).2; omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome2 with ⟨tdsym, htdsym⟩
  obtain ⟨_, hvds_eq, hrest3⟩ := hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym htdsym
  have hlen2 : dex ≤ (BitBuf.stream (Window.rest d c3) b3).length := by
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b3).length dex with hlt | hle2
    · have hbad := (ht2.takeShort (hd2.wf (ht1.wf (hd1.wf hw))) hlt).1; rw [hbad] at hb4; cases hb4
    · exact hle2
  have hre2 : Spec.readExtra (Spec.distBase.getD tdsym.value 0)
      (Spec.distExtra.getD tdsym.value 0) tdsym.rest =
      some ⟨dbase + ev2, BitBuf.stream (Window.rest d c4) b4⟩ := by
    rw [← hrest3, ← hvds_eq, ← hde, ← hdb]
    exact readExtra_of_tookAt (hd2.wf (ht1.wf (hd1.wf hw))) hv2 ht2 hlen2
  have hd_hist : dbase + ev2 ≤ hist.length :=
    Iff.mp (hwin.dist_le_iff (by omega)) (by omega)
  have heval := Phase.eval_codes_copy blk.last litLens distLens hist
    (BitBuf.stream (Window.rest d c) b) tsym htsym (by omega) (by omega)
    _ hre1 tdsym htdsym (by omega) _ hre2 hd_hist
  have hpos1 := decodeFrom_pos_len litLens 15 0 0 _ tsym htsym
  have hrl1 := readExtra_rest_length hre1
  have hpos2 := decodeFrom_pos_len distLens 15 0 0 _ tdsym htdsym
  have hrd2 := readExtra_rest_length hre2
  obtain ⟨added, hcopy⟩ := copy_append_prefix ((dbase + ev2) % 2 ^ 64) ((lbase + ev1) % 2 ^ 64) hist
  have hclen : added.length = (lbase + ev1) % 2 ^ 64 := by
    have := copy_length ((dbase + ev2) % 2 ^ 64) ((lbase + ev1) % 2 ^ 64) hist
    rw [hcopy, List.length_append] at this
    omega
  refine ⟨.codes blk.last litLens distLens
      (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64)),
    ht2.hi.trans (hd2.hi.trans (ht1.hi.trans hd1.hi)),
    .codes hwf4 hb4 hk (by omega) hm hml hmd (hcb hist hwin),
    ⟨added, hcopy, by omega⟩, ?_, fun _ => ?_⟩
  · simpa only [hmod_dist, hmod_len] using heval
  · simp only [Phase.measure]; dsimp only at hrl1 hrd2; omega

-- One code of a Huffman block at `out`, where the window has room for the longest copy; gives the
-- position after what it writes.
set_option mp.autoProve false in
mp def code (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &Codes)
    (win : &mut (Arr UInt8 98304)) (out : usize) requires out + 258 ≤ 98304
    ensures CodePost c_data c b blk k win out result c' b' blk' win' : usize := do
  let sym := decode (&mut c) (&mut b) (&k.lit)
  if sym < 256 then
    win[out] := sym.toUInt8
    return out + 1
  if sym == 256 then
    blockEnd (&mut blk)
    return out
  if sym > 285 then
    blk.mode := modeError
    return out
  let lc := k.lenTab[(sym - 257).toUsize]
  let len := lc % 65536 +% BitBuf.take (&mut c) (&mut b) (lc / 65536 % 32)
  let dsym := decode (&mut c) (&mut b) (&k.dist)
  if dsym > 29 then
    blk.mode := modeError
    return out
  let dc := k.distTab[dsym.toUsize]
  let dist := dc % 65536 +% BitBuf.take (&mut c) (&mut b) (dc / 65536 % 32)
  if !b.ok || dist == 0 || dist > out.toUInt64 || len > 258 then
    blk.mode := modeError
    return out
  copyBytes (&mut win) out len.toUsize dist.toUsize
  return out + len.toUsize

mp prove code by
  mp_vcgen
  all_goals try simp only [code.Pre, code.Post, decode.Pre, decode.Post, blockEnd.Pre,
    blockEnd.Post, BitBuf.take.Pre, BitBuf.take.Post, copyBytes.Pre, copyBytes.Post,
    Window.start_lo, Window.start_hi, Slice.toList_toVector,
    decide_eq_true_eq, u64_beq_iff, u64_mod_65536, u64_div_65536_mod_32,
    not_eq_true_iff, ne_false_iff, and_self, ↓reduceIte,
    Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat',
    sizeMax] at *
  all_goals try dsimp only at *
  all_goals try exact True.intro
  all_goals try exact absurd True.intro ‹¬True›
  all_goals try exact window_pack_bounds _ ‹_›
  all_goals try exact window_slice_inside _ ‹_›
  all_goals try exact window_repack_bounds ‹_›
  all_goals try exact slice_start_bounds _ c
  all_goals try exact window_inside_step c _ (window_lo_hi_of_eq ‹_›)
  all_goals try exact window_inside_step c _ (window_lo_hi_of_sub _ ‹_›)
  all_goals try rw [mod_pow64_lt (by omega : out < 2 ^ 64)] at *
  all_goals try mp_case obligation => (try rw [u64_sub_257 (by omega)] at *); omega
  all_goals try mp_case pre => omega
  all_goals try (have hci := c.inside; simp only [sizeMax] at hci; omega)
  all_goals try mp_case obligation => trivial
  all_goals try mp_case pre => trivial
  case post.then =>
    exact code_lit (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) ‹_› h_pre.1
  case post.else.then =>
    exact code_eob (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) ‹_› h_pre.1
      h_blockEnd.1 h_blockEnd.2.2
  case post.else.else.then =>
    exact code_sym_bad (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) ‹_› h_pre.1 rfl
  case post.else.else.else.then =>
    exact code_dsym_bad
      (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) (by omega) (by omega)
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2)
      (fun l hm => decodedAt_of (h_decode_2 l hm) ‹_› ‹_› ‹_›)
      ‹_› h_pre.1 rfl
  case post.else.else.else.else.then.then.then.then =>
    exact code_copy_fail
      (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) (by omega) (by omega)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).1)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2)
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (fun l hm => decodedAt_of (h_decode_2 l hm) ‹_› ‹_› ‹_›) (by omega)
      (fun hk => (distTab_parts hk (by omega)).1)
      (fun hk => (distTab_parts hk (by omega)).2)
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (Or.inl h_then) h_pre.1 rfl
  case post.else.else.else.else.else.then.then.then =>
    exact code_copy_fail
      (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) (by omega) (by omega)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).1)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2)
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (fun l hm => decodedAt_of (h_decode_2 l hm) ‹_› ‹_› ‹_›) (by omega)
      (fun hk => (distTab_parts hk (by omega)).1)
      (fun hk => (distTab_parts hk (by omega)).2)
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (Or.inr (Or.inl h_then)) h_pre.1 rfl
  case post.else.else.else.else.else.else.then.then =>
    exact code_copy_fail
      (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) (by omega) (by omega)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).1)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2)
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (fun l hm => decodedAt_of (h_decode_2 l hm) ‹_› ‹_› ‹_›) (by omega)
      (fun hk => (distTab_parts hk (by omega)).1)
      (fun hk => (distTab_parts hk (by omega)).2)
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (Or.inr (Or.inr (Or.inl h_then))) h_pre.1 rfl
  case post.else.else.else.else.else.else.else.then =>
    exact code_copy_fail
      (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) (by omega) (by omega)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).1)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2)
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (fun l hm => decodedAt_of (h_decode_2 l hm) ‹_› ‹_› ‹_›) (by omega)
      (fun hk => (distTab_parts hk (by omega)).1)
      (fun hk => (distTab_parts hk (by omega)).2)
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      (Or.inr (Or.inr (Or.inr h_then))) h_pre.1 rfl
  case post.else.else.else.else.else.else.else.else =>
    exact code_copy_ok
      (fun l hm => decodedAt_of (h_decode l hm) ‹_› ‹_› ‹_›) (by omega) (by omega)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).1)
      (fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2)
      (tookAt_of h_take.2 ‹_› ‹_› ‹_›) h_take.1
      (fun l hm => decodedAt_of (h_decode_2 l hm) ‹_› ‹_› ‹_›) (by omega)
      (fun hk => (distTab_parts hk (by omega)).1)
      (fun hk => (distTab_parts hk (by omega)).2)
      (tookAt_of h_take_2.2 ‹_› ‹_› ‹_›) h_take_2.1
      ‹_› (by omega) (by omega) (by omega) h_pre.1 h_copyBytes
  all_goals try trivial

private theorem window_rest_length (d : Slice UInt8) {lo hi : Nat} (c : Window lo hi)
    (hci : c.hi ≤ d.toList.length) :
    (Window.rest d c).length = c.hi - c.lo := by
  have hc := c.inside
  simp only [Window.rest, List.length_take, List.length_drop]
  omega

private theorem window_rest_advance (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (c' : Window lo₂ hi₂) {n : Nat}
    (hlo : c'.lo = c.lo + n) (hhi : c'.hi = c.hi) (_hle : n ≤ c.hi - c.lo) :
    Window.rest d c' = (Window.rest d c).drop n := by
  simp only [Window.rest, hlo, hhi, List.drop_take, List.drop_drop]
  rw [show c.hi - (c.lo + n) = c.hi - c.lo - n by omega, Nat.add_comm c.lo n]

private theorem readBytes_one_of_tookAt {d : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {b : BitBuf} {c' : Window lo₂ hi₂} {b' : BitBuf} {v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ 8) (ht : TookAt d c b 8 v c' b')
    (hle : 8 ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readBytes 1 (BitBuf.stream (Window.rest d c) b) =
      some ⟨[UInt8.ofNat v], BitBuf.stream (Window.rest d c') b'⟩ := by
  simp [Spec.readBytes, readBits_of_tookAt hwf hv ht hle]

private theorem u64_sub_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

private theorem u64_sub_one {a : UInt64} (h : 1 ≤ a.toNat) :
    (a - 1).toNat = a.toNat - 1 := by
  simpa using u64_sub_le (a := a) (b := 1) (by simpa using h)

private theorem u64_sub_ofNat {a : UInt64} {n : Nat} (hle : n ≤ a.toNat) (hn : n < 2 ^ 64) :
    (a - UInt64.ofNat n).toNat = a.toNat - n := by
  rw [u64_sub_le (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]; exact hle),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem copyFromReaderPost_of {d d' : Slice UInt8} {lo hi lo₁ hi₁ : Nat}
    {c : Window lo hi} {w : Window 0 d'.len} {c1 : Window lo₁ hi₁}
    {win win' : Arr UInt8 98304} {out n : Nat}
    (hc : c1.lo = w.lo ∧ c1.hi = w.hi ∧
      (n ≤ 65536 → ∀ hist, WindowMatches hist out win →
        WindowMatches (hist ++ (Window.rest d' w).take n) (out + n) win'))
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi) :
    c1.lo = c.lo ∧ c1.hi = c.hi ∧
      (n ≤ 65536 → ∀ hist, WindowMatches hist out win →
        WindowMatches (hist ++ (Window.rest d c).take n) (out + n) win') := by
  have hrest : Window.rest d' w = Window.rest d c := by
    simp only [Window.rest, hd, hw.1, hw.2]
  rw [hw.1, hw.2, hrest] at hc
  exact hc

private theorem copy_advance_bounds {d : Slice UInt8} (c : Window 0 d.len)
    {lo₀ hi₀ lo₁ hi₁ : Nat} {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {w₂ : Window c.lo c.hi}
    {P : Prop} {n : Nat}
    (hw₀ : w₀.lo = c.lo ∧ w₀.hi = c.hi) (hc : w₁.lo = w₀.lo ∧ w₁.hi = w₀.hi ∧ P)
    (hw₂ : w₂.lo = w₁.lo ∧ w₂.hi = w₁.hi) (hn : n ≤ c.hi - c.lo) :
    c.lo ≤ w₂.lo + n ∧ w₂.lo + n ≤ w₂.hi ∧ w₂.hi ≤ c.hi ∧ c.hi ≤ 2 ^ 32 - 1 := by
  have := c.inside; simp only [sizeMax] at *; omega

private theorem decide_eq_true_any {p : Prop} {inst : Decidable p} :
    (@decide p inst = true) = p := by
  cases inst <;> simp

@[irreducible] public def StoredPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (blk : Block) (win : Arr UInt8 98304) (out room res : Nat)
    {lo' hi' : Nat} (c' : Window lo' hi') (b' : BitBuf) (blk' : Block) (win' : Arr UInt8 98304) : Prop :=
  c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ res ≤ 98304 ∧
  (b.Wf → b.ok = true → blk.mode = modeStored → b.count.toNat % 8 = 0 →
    blk.left.toNat < 65536 → out + room ≤ 98304 →
    ∀ k hist, CodesInv k → WindowMatches hist out win →
      ∃ p', StateInv b' blk' k win' res p' ∧
        Phase.StepOut (.stored blk.last blk.left.toNat hist) p' out res ∧
        Phase.eval (.stored blk.last blk.left.toNat hist) (BitBuf.stream (Window.rest d c) b) =
          Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
        (p' ≠ .error → (0 < room ∨ blk.left.toNat = 0) →
          Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
            Phase.measure (.stored blk.last blk.left.toNat hist) (BitBuf.stream (Window.rest d c) b)))

private theorem stored_done {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {win : Arr UInt8 98304} {out room : Nat}
    {lo' hi' : Nat} {c' : Window lo' hi'}
    (hleft : blk.left.toNat = 0) (hor : out + room ≤ 98304)
    (_hlast : blk'.last = blk.last) (hmode : blk'.mode = if blk.last then modeEnd else modeHeader)
    (hc' : c'.lo = c.lo ∧ c'.hi = c.hi) :
    StoredPost d c b blk win out room out c' b blk' win := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, hc'.1, hc'.2]
  rw [StoredPost]
  refine ⟨hc'.2, id, by omega, fun hw hbok _ _ _ _ k hist hk hm => ?_⟩
  have hst : StateInv b blk' k win out (if blk.last then .done hist else .header hist) := by
    cases hbl : blk.last
    · exact .header hw hbok hk (by omega) (by rw [hmode, hbl]; rfl) hm
    · exact .done hw hbok hk (by omega) (by rw [hmode, hbl]; rfl) hm
  have hstep : Phase.StepOut (.stored blk.last blk.left.toNat hist)
      (if blk.last then .done hist else .header hist) out out := by
    cases blk.last <;> exact ⟨[], by simp [Phase.hist], rfl⟩
  refine ⟨if blk.last then .done hist else .header hist, hst, hstep, ?_, fun _ _ => ?_⟩
  · rw [hleft, hrest]; exact Phase.eval_stored_zero blk.last hist _
  · rw [hrest]; cases blk.last <;> simp [Phase.measure]

private theorem stored_no_room {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk : Block} {win : Arr UInt8 98304} {out : Nat}
    {lo' hi' : Nat} {c' : Window lo' hi'}
    (hleft_ne : blk.left.toNat ≠ 0) (hor : out + 0 ≤ 98304)
    (hc' : c'.lo = c.lo ∧ c'.hi = c.hi) :
    StoredPost d c b blk win out 0 out c' b blk win := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, hc'.1, hc'.2]
  rw [StoredPost]
  refine ⟨hc'.2, id, by omega, fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  refine ⟨.stored blk.last blk.left.toNat hist, .stored hw hbok hk (by omega) hm hm8 hl hwin,
    ⟨[], by simp [Phase.hist], rfl⟩, ?_, fun _ hor0 => by omega⟩
  rw [hrest]

private theorem stored_buf_byte {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {win : Arr UInt8 98304} {out room v : Nat}
    {lo₁ hi₁ : Nat} {c1 : Window lo₁ hi₁} {b1 : BitBuf}
    (ht : TookAt d c b 8 v c1 b1) (hv : v < 2 ^ 8) (hcnt : 8 ≤ b.count.toNat)
    (hleft_ne : blk.left.toNat ≠ 0) (hroom_ne : room ≠ 0) (hor : out + room ≤ 98304)
    (hblk : blk'.mode = blk.mode ∧ blk'.last = blk.last ∧ blk'.left.toNat = blk.left.toNat - 1) :
    StoredPost d c b blk win out room (out + 1) c1 b1 blk'
      (win.set out (UInt8.ofNat v) (by omega)) := by
  rcases hblk with ⟨hm', hlast, hleft'⟩
  rw [StoredPost]
  refine ⟨ht.hi, ht.wf, by omega, fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  have h8 : 8 ≤ (BitBuf.stream (Window.rest d c) b).length := by
    rw [BitBuf.length_stream]; omega
  obtain ⟨hb1, _, _⟩ := ht.takeOk hw h8
  have hrb := readBytes_one_of_tookAt hw hv ht h8
  have hrl := readBytes_rest_length 1 _ hrb
  have hmod8 : b1.count.toNat % 8 = 0 := by
    rw [← length_stream_mod8 (Window.rest d c1) b1]
    have hl0 := length_stream_mod8 (Window.rest d c) b
    dsimp only at hrl
    omega
  have hl_eq : blk.left.toNat = 1 + blk'.left.toNat := by omega
  have heval := Phase.eval_stored_add blk.last 1 blk'.left.toNat hist _ _ hrb
  rw [← hl_eq] at heval
  have hst : StateInv b1 blk' k (win.set out (UInt8.ofNat v) (by omega)) (out + 1)
      (.stored blk.last blk'.left.toNat (hist ++ [UInt8.ofNat v])) := by
    have hst' := StateInv.stored (ht.wf hw) (hb1.trans hbok) hk (by omega)
      (by rw [hm', hm]) hmod8 (by omega) (hwin.push (by omega) (UInt8.ofNat v))
    rw [hlast] at hst'
    exact hst'
  refine ⟨.stored blk.last blk'.left.toNat (hist ++ [UInt8.ofNat v]), hst,
    ⟨[UInt8.ofNat v], rfl, rfl⟩, heval, fun _ _ => ?_⟩
  simp only [Phase.measure]; dsimp only at hrl; omega

private theorem stored_copy {d : Slice UInt8} {c : Window 0 d.len} {b b' : BitBuf}
    {blk blk' : Block} {win win' : Arr UInt8 98304} {out room n : Nat}
    {lo₁ hi₁ lo₂ hi₂ : Nat} {c1 : Window lo₁ hi₁} {c2 : Window lo₂ hi₂}
    (hn_eq : n = min (min (c.hi - c.lo) blk.left.toNat) room)
    (hor : out + room ≤ 98304) (hroom_ne : room ≠ 0) (hleft_ne : blk.left.toNat ≠ 0)
    (hcnt : b.count.toNat < 8)
    (hcc : c1.lo = c.lo ∧ c1.hi = c.hi ∧ (n ≤ 65536 → ∀ hist, WindowMatches hist out win →
      WindowMatches (hist ++ (Window.rest d c).take n) (out + n) win'))
    (hadv : c2.lo = c1.lo + n ∧ c2.hi = c1.hi)
    (hblk : blk'.mode = blk.mode ∧ blk'.last = blk.last ∧ blk'.left.toNat = blk.left.toNat - n)
    (hb' : b' = if n = 0 then { b with ok := false } else b) :
    StoredPost d c b blk win out room (out + n) c2 b' blk' win' := by
  rcases hblk with ⟨hm', hlast, hleft'⟩
  have hwf' : b.Wf → b'.Wf := fun hw => by
    by_cases hn0 : n = 0
    · simp only [hb', hn0, reduceIte]; exact hw
    · simp only [hb', hn0, reduceIte]; exact hw
  rw [StoredPost]
  refine ⟨hadv.2.trans hcc.2.1, hwf', by omega, fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  have hb0 : b.count.toNat = 0 := by omega
  have hci : c.hi ≤ d.toList.length := c.inside.2.2.1
  have hwlen := window_rest_length d c hci
  by_cases hn0 : n = 0
  · have hclen0 : (Window.rest d c).length = 0 := by omega
    have hnone : Spec.readBytes blk.left.toNat (BitBuf.stream (Window.rest d c) b) = none :=
      readBytes_short_count_zero hb0 (by omega)
    have hb_false : b'.ok = false := by simp [hb', hn0]
    refine ⟨.error, .error (hwf' hw) hk (by omega) (Or.inl hb_false),
      by rw [hn0]; rfl, ?_, fun h => absurd rfl h⟩
    rw [Phase.eval_error]
    simp [Phase.eval, hnone]
  · have hb_eq : b' = b := by simp [hb', hn0]
    have hn_le_len : n ≤ (Window.rest d c).length := by omega
    have hn_le_65536 : n ≤ 65536 := by omega
    have hwin' := hcc.2.2 hn_le_65536 hist hwin
    have hrb := readBytes_of_empty_count_zero (d := d) (c := c) (b := b) hb0 hn_le_len
    have hdrop : Window.rest d c2 = (Window.rest d c).drop n :=
      window_rest_advance d c c2 (by omega) (by omega) (by omega)
    have hrl := readBytes_rest_length n _ hrb
    have hl_eq : blk.left.toNat = n + blk'.left.toNat := by omega
    have heval := Phase.eval_stored_add blk.last n blk'.left.toNat hist _ _ hrb
    rw [← hl_eq, ← hdrop] at heval
    have hst : StateInv b' blk' k win' (out + n)
        (.stored blk.last blk'.left.toNat (hist ++ (Window.rest d c).take n)) := by
      have hst' := StateInv.stored (hwf' hw) (by rw [hb_eq]; exact hbok) hk (by omega)
        (by rw [hm', hm]) (by rw [hb_eq]; exact hm8) (by omega) hwin'
      rw [hlast] at hst'
      exact hst'
    refine ⟨.stored blk.last blk'.left.toNat (hist ++ (Window.rest d c).take n), hst,
      ⟨(Window.rest d c).take n, rfl, by rw [List.length_take_of_le hn_le_len]⟩,
      ?_, fun _ _ => ?_⟩
    · rw [hb_eq]; exact heval
    · rw [← hdrop] at hrl; rw [hb_eq]; simp only [Phase.measure]; dsimp only at hrl; omega

-- A stretch of a stored block at `out`, up to `room` bytes; gives the position after it. A byte
-- the bit buffer holds is read from it, and the rest straight from the reader.
set_option mp.autoProve false in
mp def stored (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block)
    (win : &mut (Arr UInt8 98304)) (out : usize) (room : usize) requires out + room ≤ 98304
    ensures StoredPost c_data c b blk win out room result c' b' blk' win' : usize := do
  if blk.left == 0 then
    blockEnd (&mut blk)
    return out
  if room == 0 then return out
  if b.count >= 8 then
    win[out] := (BitBuf.take (&mut c) (&mut b) 8).toUInt8
    blk.left := blk.left - 1
    return out + 1
  let mut n := c.len
  if blk.left < n.toUInt64 then n := blk.left.toUsize
  if room < n then n := room
  copyFromReader (&mut c) (&mut win) out n
  c.advance n
  blk.left := blk.left - n.toUInt64
  if n == 0 then b.ok := false
  return out + n

mp prove stored by
  mp_vcgen
  all_goals try simp only [stored.Pre, stored.Post, blockEnd.Pre, blockEnd.Post,
    BitBuf.take.Pre, BitBuf.take.Post, copyFromReader.Pre, copyFromReader.Post,
    Window.start_lo, Window.start_hi, Slice.toList_toVector,
    decide_eq_true_eq, nat_beq_iff, u64_beq_iff, and_self, ↓reduceIte,
    Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, UInt64.toNat_ofNat',
    sizeMax] at *
  all_goals try erw [decide_eq_true_any] at h_else_5
  all_goals try erw [decide_eq_true_any] at h_then
  all_goals try rw [mod_pow64_lt (by omega : _ < 2 ^ 64)] at *
  all_goals try first | exact True.intro | rfl
  all_goals try exact window_pack_bounds _ ‹_›
  all_goals try exact window_slice_inside _ ‹_›
  all_goals try exact window_repack_bounds ‹_›
  all_goals try exact slice_start_bounds _ c
  all_goals try exact took_window_inside h_take.2 ‹_›
  all_goals try exact window_inside_step c _ (window_lo_hi_of_eq ‹_›)
  all_goals try exact copy_advance_bounds c ‹_› h_copyFromReader ‹_› (by omega)
  all_goals try mp_case obligation => omega
  all_goals try mp_case pre => omega
  all_goals try (have hci := c.inside; simp only [sizeMax] at hci; omega)
  case post.then =>
    exact stored_done ‹_› h_pre.1 h_blockEnd.1 h_blockEnd.2.2 ⟨rfl, rfl⟩
  case post.else.then =>
    rw [h_then]
    exact stored_no_room (by omega) (by omega) ⟨rfl, rfl⟩
  case post.else.else.then =>
    apply stored_buf_byte
    · exact tookAt_of h_take.2 ‹_› ‹_› ‹_›
    · exact h_take.1
    · assumption
    · assumption
    · assumption
    · exact h_pre.1
    · exact ⟨rfl, rfl, u64_sub_one (by omega)⟩
  all_goals mp_case post =>
    apply stored_copy
    · omega
    · exact h_pre.1
    · assumption
    · assumption
    · omega
    · exact copyFromReaderPost_of h_copyFromReader ‹_› ‹_›
    · exact ⟨by omega, by omega⟩
    · exact ⟨rfl, rfl, u64_sub_ofNat (by omega) (by omega)⟩
    · simp_all

/-! ## The decoder -/

-- Starts a stream at the next bit of `z.bits`, which a caller sets, since a stream may start in
-- the middle of its input.
set_option mp.autoProve false in
public mp def start (z : &mut Inflate)
    ensures z'.block = ⟨modeHeader, false, 0⟩ ∧ z'.bits = z.bits ∧ CodesInv z'.codes : Unit := do
  z.block := ⟨modeHeader, false, 0⟩
  z.codes.lenTab := lengthCodes.make ()
  z.codes.distTab := distCodes.make ()

mp prove start by
  mp_vcgen
  all_goals try simp_all [start.Pre, start.Post, lengthCodes.make.Pre, lengthCodes.make.Post,
    distCodes.make.Pre, distCodes.make.Post, modeHeader]
  exact ⟨rfl, rfl⟩

private theorem headerPost_of {d d' : Slice UInt8} {c : Window 0 d.len}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window c.lo c.hi}
    {b b' : BitBuf} {k k' : Codes} {blk' : Block}
    (hh : HeaderPost d' w b k a b' blk' k') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    HeaderPost d c b k c' b' blk' k' := by
  rw [HeaderPost] at hh ⊢
  have hrest₀ : Window.rest d' w = Window.rest d c := by simp only [Window.rest, hd, hw.1, hw.2]
  have hrest₁ : Window.rest d' a = Window.rest d c' := by simp only [Window.rest, hd, hc.1, hc.2]
  obtain ⟨hci, hwf, hlt, hdt, hspec⟩ := hh
  refine ⟨by rw [hc.2, hci, hw.2], hwf, hlt, hdt, fun hw0 hbok hk win out hist ho hwin => ?_⟩
  obtain ⟨p', hs', hp', heval⟩ := hspec hw0 hbok hk win out hist ho hwin
  rw [hrest₀, hrest₁] at hp' heval
  exact ⟨p', hs', hp', heval⟩

private theorem storedPost_of {d d' : Slice UInt8} {c : Window 0 d.len}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window c.lo c.hi}
    {b b' : BitBuf} {blk blk' : Block} {win win' : Arr UInt8 98304} {out room res : Nat}
    (hs : StoredPost d' w b blk win out room res a b' blk' win') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    StoredPost d c b blk win out room res c' b' blk' win' := by
  rw [StoredPost] at hs ⊢
  have hrest₀ : Window.rest d' w = Window.rest d c := by simp only [Window.rest, hd, hw.1, hw.2]
  have hrest₁ : Window.rest d' a = Window.rest d c' := by simp only [Window.rest, hd, hc.1, hc.2]
  obtain ⟨hci, hwf, hres, hspec⟩ := hs
  refine ⟨by rw [hc.2, hci, hw.2], hwf, hres, fun hw0 hbok hm hm8 hl hor k hist hk hwin => ?_⟩
  obtain ⟨p', hs', hstep, heval, hmeas⟩ := hspec hw0 hbok hm hm8 hl hor k hist hk hwin
  rw [hrest₀, hrest₁] at heval hmeas
  exact ⟨p', hs', hstep, heval, hmeas⟩

private theorem codePost_of {d d' : Slice UInt8} {c : Window 0 d.len}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window c.lo c.hi}
    {b b' : BitBuf} {blk blk' : Block} {k : Codes} {win win' : Arr UInt8 98304} {out res : Nat}
    (hco : CodePost d' w b blk k win out res a b' blk' win') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    CodePost d c b blk k win out res c' b' blk' win' := by
  rw [CodePost] at hco ⊢
  have hrest₀ : Window.rest d' w = Window.rest d c := by simp only [Window.rest, hd, hw.1, hw.2]
  have hrest₁ : Window.rest d' a = Window.rest d c' := by simp only [Window.rest, hd, hc.1, hc.2]
  obtain ⟨hres, hspec⟩ := hco
  refine ⟨hres, fun hw0 hbok hk hm ho hist litLens distLens hml hmd hwin => ?_⟩
  obtain ⟨p', hci, hs', hstep, heval, hmeas⟩ := hspec hw0 hbok hk hm ho hist litLens distLens hml hmd hwin
  rw [hrest₀, hrest₁] at heval hmeas
  exact ⟨p', by rw [hc.2, hci, hw.2], hs', hstep, heval, hmeas⟩

private theorem inflate_header {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
    {k k' : Codes} {win : Arr UInt8 98304} {out limit : Nat} {c' : Window c.lo c.hi}
    {b' : BitBuf}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304) (hm : blk.mode = modeHeader)
    (hh : HeaderPost d c b k c' b' blk' k') :
    out ≤ 98304 ∧
      (∀ p, p ≠ .error → StateInv b blk k win out p →
        ∃ p', StateInv b' blk' k' win out p' ∧ c'.hi = c.hi ∧
          Phase.StepOut p p' out out ∧
          Phase.eval p (BitBuf.stream (Window.rest d c) b) =
            Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
          ((∀ h, p ≠ .done h) → p' ≠ .error →
            Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
              Phase.measure p (BitBuf.stream (Window.rest d c) b))) := by
  rw [HeaderPost] at hh
  obtain ⟨hci, _, _, _, hspec⟩ := hh
  refine ⟨by omega, fun p hp hs => ?_⟩
  cases hs with
  | header hw hbok hk _ _ hwin =>
    obtain ⟨p', hs', hp', heval⟩ := hspec hw hbok hk win out _ (by omega) hwin
    refine ⟨p', hs', hci, ?_, heval, fun _ hpne => (hp' hpne).2⟩
    cases p' with
    | error => simp only [Phase.StepOut]
    | _ =>
      exact ⟨[], by have := (hp' (by simp)).1; simpa only [Phase.StepOut, Phase.hist, List.append_nil] using this, rfl⟩
  | stored _ _ _ _ hm' => simp [hm, modeHeader, modeStored] at hm'
  | codes _ _ _ _ hm' => simp [hm, modeHeader, modeCodes] at hm'
  | done _ _ _ _ hm' => simp [hm, modeHeader, modeEnd] at hm'
  | error => exact absurd rfl hp

private theorem inflate_stored {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {k : Codes} {win win' : Arr UInt8 98304} {out limit res : Nat}
    {c' : Window c.lo c.hi} {b' : BitBuf}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304) (hm : blk.mode = modeStored)
    (hs_post : StoredPost d c b blk win out (limit - out) res c' b' blk' win') :
    res ≤ 98304 ∧
      (∀ p, p ≠ .error → StateInv b blk k win out p →
        ∃ p', StateInv b' blk' k win' res p' ∧ c'.hi = c.hi ∧
          Phase.StepOut p p' out res ∧
          Phase.eval p (BitBuf.stream (Window.rest d c) b) =
            Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
          ((∀ h, p ≠ .done h) → p' ≠ .error →
            Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
              Phase.measure p (BitBuf.stream (Window.rest d c) b))) := by
  rw [StoredPost] at hs_post
  obtain ⟨hci, _, hres, hspec⟩ := hs_post
  refine ⟨hres, fun p hp hs => ?_⟩
  cases hs with
  | stored hw hbok hk _ hm' hm8 hl hwin =>
    obtain ⟨p', hs', hstep, heval, hmeas⟩ :=
      hspec hw hbok hm' hm8 hl (by omega) k _ hk hwin
    exact ⟨p', hs', hci, hstep, heval, fun _ hpne => hmeas hpne (Or.inl (by omega))⟩
  | header _ _ _ _ hm' => simp [hm, modeHeader, modeStored] at hm'
  | codes _ _ _ _ hm' => simp [hm, modeStored, modeCodes] at hm'
  | done _ _ _ _ hm' => simp [hm, modeStored, modeEnd] at hm'
  | error => exact absurd rfl hp

private theorem inflate_code {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {k : Codes} {win win' : Arr UInt8 98304} {out limit res : Nat}
    {c' : Window c.lo c.hi} {b' : BitBuf}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304) (hm : blk.mode = modeCodes)
    (hc_post : CodePost d c b blk k win out res c' b' blk' win') :
    res ≤ 98304 ∧
      (∀ p, p ≠ .error → StateInv b blk k win out p →
        ∃ p', StateInv b' blk' k win' res p' ∧ c'.hi = c.hi ∧
          Phase.StepOut p p' out res ∧
          Phase.eval p (BitBuf.stream (Window.rest d c) b) =
            Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
          ((∀ h, p ≠ .done h) → p' ≠ .error →
            Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
              Phase.measure p (BitBuf.stream (Window.rest d c) b))) := by
  rw [CodePost] at hc_post
  obtain ⟨hres, hspec⟩ := hc_post
  refine ⟨hres, fun p hp hs => ?_⟩
  cases hs with
  | codes hw hbok hk _ hm' hml hmd hwin =>
    obtain ⟨p', hci, hs', hstep, heval, hmeas⟩ :=
      hspec hw hbok hk hm' (by omega) _ _ _ hml hmd hwin
    exact ⟨p', hs', hci, hstep, heval, fun _ hpne => hmeas hpne⟩
  | header _ _ _ _ hm' => simp [hm, modeHeader, modeCodes] at hm'
  | stored _ _ _ _ hm' => simp [hm, modeStored, modeCodes] at hm'
  | done _ _ _ _ hm' => simp [hm, modeCodes, modeEnd] at hm'
  | error => exact absurd rfl hp

private theorem inflate_done {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk : Block} {k : Codes} {win : Arr UInt8 98304} {out limit : Nat}
    {lo' hi' : Nat} {c' : Window lo' hi'}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304)
    (hm0 : blk.mode ≠ modeHeader) (hm1 : blk.mode ≠ modeStored) (hm2 : blk.mode ≠ modeCodes)
    (hc' : c'.lo = c.lo ∧ c'.hi = c.hi) :
    out ≤ 98304 ∧
      (∀ p, p ≠ .error → StateInv b blk k win out p →
        ∃ p', StateInv b blk k win out p' ∧ c'.hi = c.hi ∧
          Phase.StepOut p p' out out ∧
          Phase.eval p (BitBuf.stream (Window.rest d c) b) =
            Phase.eval p' (BitBuf.stream (Window.rest d c') b) ∧
          ((∀ h, p ≠ .done h) → p' ≠ .error →
            Phase.measure p' (BitBuf.stream (Window.rest d c') b) <
              Phase.measure p (BitBuf.stream (Window.rest d c) b))) := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, hc'.1, hc'.2]
  refine ⟨by omega, fun p hp hs => ?_⟩
  cases hs with
  | done hw hbok hk _ hme hwin =>
    exact ⟨.done _, .done hw hbok hk (by omega) hme hwin, hc'.2,
      ⟨[], by simp [Phase.hist], rfl⟩, by rw [hrest], fun hnd _ => absurd rfl (hnd _)⟩
  | header _ _ _ _ hm' => exact absurd hm' hm0
  | stored _ _ _ _ hm' => exact absurd hm' hm1
  | codes _ _ _ _ hm' => exact absurd hm' hm2
  | error => exact absurd rfl hp

-- One part of a stream at `out`: a block's header, a stretch of a stored block up to `limit`, or
-- one code; gives the position after what it writes.
set_option mp.autoProve false in
public mp def inflate (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &mut Codes)
    (win : &mut (Arr UInt8 98304)) (out : usize) (limit : usize)
    requires out + 258 ≤ limit ∧ limit ≤ 98304
    ensures result ≤ 98304 ∧
      (∀ p, p ≠ .error → StateInv b blk k win out p →
        ∃ p', StateInv b' blk' k' win' result p' ∧ c'.hi = c.hi ∧
          Phase.StepOut p p' out result ∧
          Phase.eval p (BitBuf.stream (Window.rest c_data c) b) =
            Phase.eval p' (BitBuf.stream (Window.rest c_data c') b') ∧
          ((∀ h, p ≠ .done h) → p' ≠ .error →
            Phase.measure p' (BitBuf.stream (Window.rest c_data c') b') <
              Phase.measure p (BitBuf.stream (Window.rest c_data c) b))) : usize := do
  if blk.mode == modeHeader then
    header (&mut c) (&mut b) (&mut blk) (&mut k)
    return out
  if blk.mode == modeStored then
    return stored (&mut c) (&mut b) (&mut blk) (&mut win) out (limit - out)
  if blk.mode == modeCodes then
    return code (&mut c) (&mut b) (&mut blk) (&k) (&mut win) out
  return out

mp prove inflate by
  mp_vcgen
  all_goals try simp only [inflate.Pre, inflate.Post, header.Pre, header.Post,
    stored.Pre, stored.Post, code.Pre, code.Post,
    Window.start_lo, Window.start_hi, Slice.toList_toVector,
    decide_eq_true_eq, u64_beq_iff, and_self, ↓reduceIte,
    Scalar.toNat_usize, UInt64.reduceToNat, sizeMax] at *
  all_goals try trivial
  all_goals try exact window_pack_bounds _ ‹_›
  all_goals try exact window_slice_inside _ ‹_›
  all_goals try exact window_repack_bounds ‹_›
  all_goals try exact slice_start_bounds _ c
  all_goals try exact window_inside_step c _ (window_lo_hi_of_eq ‹_›)
  all_goals try omega
  all_goals try (have hci := c.inside; simp only [sizeMax] at hci; omega)
  case post.then =>
    apply inflate_header ⟨h_pre.1, h_pre.2.1⟩ (UInt64.toNat_inj.mp (by simpa [modeHeader] using h_then))
    exact headerPost_of h_header ‹_› ‹_› ‹_›
  case post.else.then =>
    apply inflate_stored ⟨h_pre.1, h_pre.2.1⟩ (UInt64.toNat_inj.mp (by simpa [modeStored] using h_then))
    exact storedPost_of h_stored ‹_› ‹_› ‹_›
  case post.else.else.then =>
    apply inflate_code ⟨h_pre.1, h_pre.2.1⟩ (UInt64.toNat_inj.mp (by simpa [modeCodes] using h_then))
    exact codePost_of h_code ‹_› ‹_› ‹_›
  case post.else.else.else =>
    have hd := inflate_done (b := b) (k := k) (win := win) (c' := c.start) ⟨h_pre.1, h_pre.2.1⟩
      (fun h => h_else (by rw [h, modeHeader]; rfl))
      (fun h => h_else_2 (by rw [h, modeStored]; rfl))
      (fun h => h_else_3 (by rw [h, modeCodes]; rfl)) ⟨rfl, rfl⟩
    simpa only [Window.start_hi, eq_self_iff_true] using hd

end Millipede.Examples.Deflate

mp unit
