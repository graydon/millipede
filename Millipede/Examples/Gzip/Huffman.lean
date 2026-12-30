module

public import Millipede.Lib.BitReader
public import Millipede.Examples.Gzip.DeflateSpec

/-!
# Canonical Huffman codes

DEFLATE describes each Huffman code by the length of each symbol's code alone. Codes of one
length are consecutive numbers in the order of their symbols, the codes of each length follow
those of the length below, and a code is sent from its most significant bit. `Huffman` holds a
code as `counts`, the number of codes of each length, and `symbols`, the symbols sorted by their
codes, which is all that decoding needs.

`search` decodes the bits of a number, its lowest bit first, one length at a time, as a reader
of the format would by hand: the codes of each length are a range that starts at `first`, and a
code of that length is in it or longer. `fromLengths` makes the code from the lengths and then fills
`fast`, which gives the result of `search` for each value of the next nine bits, so `decode`
reads most symbols with one lookup and searches only for codes longer than nine bits.

A result of `search` and an entry of `fast` is the symbol shifted left by four with the code's
length in the low four bits, and zero when no code of the lengths searched matches. `fromLengths`
refuses lengths that give more codes than the bits can hold, and a code with unused values is
accepted, as RFC 1951 allows for a distance code of one symbol, and its unused values decode to
nothing.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-- A canonical Huffman code of at most 288 symbols and codes of at most 15 bits. This is data. -/
public structure Huffman where
  /-- the number of codes of each length, from 0 to 15 -/
  counts : Arr UInt64 16
  /-- the symbols in the order of their codes -/
  symbols : Arr UInt64 288
  /-- the result of `search` at each value of the next nine bits -/
  fast : Arr UInt64 512
  deriving Data

/-- The code lengths read by `fromLengths` from `lens[start ..< start + min n 288]`, clamping
lengths of 16 or more to zero. -/
@[expose]
public def lensOf (lens : Arr UInt8 320) (start n : Nat) : List Nat :=
  (List.range (min n 288)).map fun i =>
    if h : start + i < 320 then
      let l := (lens[start + i]'h).toNat
      if l < 16 then l else 0
    else 0

/-- The starting index in `symbols` of codes of length `len` (for `1 ≤ len`). -/
@[expose]
public def offsetOf (lens : List Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => offsetOf lens len + Spec.blCount lens len

/-- Twice the Kraft sum of `lens` at bit length `len`. -/
@[expose]
public def shareSum (lens : List Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => 2 * shareSum lens len + Spec.blCount lens (len + 1)

/-- The canonical Huffman prefix value of the first `d` bits of `v`. -/
@[expose]
public def bitPrefix (v : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 * bitPrefix v d + (v / 2 ^ d) % 2

/-- The encoded search result `(sym <<< 4) ||| len` returned by `search` against `lens`. -/
@[expose]
public def searchSpec (lens : List Nat) (v maxLen : Nat) : Nat :=
  match Spec.decodeFrom lens (min maxLen 16 - 1) 0 0 (BitBuf.toBits v (min maxLen 16 - 1)) with
  | some t => t.value * 16 + (min maxLen 16 - 1 - t.rest.length)
  | none => 0

/-- `counts` and `symbols` of `h` represent canonical Huffman code `lens`. This is proof-only
evidence. -/
public structure ModelsCore (h : Huffman) (lens : List Nat) : Prop where
  /-- at most 288 symbols -/
  lenLe : lens.length ≤ 288
  /-- lengths fit inside a 15-bit tree -/
  fits : Spec.fits lens = true
  /-- code counts per bit length -/
  counts : ∀ len (hl : len < 16), (h.counts[len]'hl).toNat = Spec.blCount lens len
  /-- sorted symbols per bit length -/
  symbols :
    ∀ len,
      1 ≤ len →
        len < 16 →
        ∀ j,
          j < Spec.blCount lens len →
            ∀ (hk : offsetOf lens len + j < 288),
              (h.symbols[offsetOf lens len + j]'hk).toNat = (Spec.symbolsOf lens len).getD j 0

/-- `h` represents canonical Huffman code `lens`, including its 9-bit lookup table `fast`. This is
proof-only evidence. -/
public structure Models (h : Huffman) (lens : List Nat) : Prop where
  /-- the `counts` and `symbols` tables match `lens` -/
  core : ModelsCore h lens
  /-- `fast` caches `search` at every 9-bit prefix -/
  fast : ∀ j (hj : j < 512), (h.fast[j]'hj).toNat = searchSpec lens j 10

@[simp]
public theorem length_lensOf (lens : Arr UInt8 320) (start n : Nat) :
    (lensOf lens start n).length = min n 288 := by simp [lensOf]

public theorem lensOf_all_lt16 (lens : Arr UInt8 320) (start n : Nat) :
    (lensOf lens start n).all (· ≤ 15) = true := by
  simp only [lensOf, List.all_map, List.all_eq_true, Function.comp_def, decide_eq_true_eq]
  intro i _
  split
  · split <;> omega
  · omega

public theorem lensOf_getD {lens : Arr UInt8 320} {start n i : Nat} (hi : i < min n 288)
    (hs : start + i < 320) :
    (lensOf lens start n).getD i 0 =
      if (lens[start + i]'hs).toNat < 16 then (lens[start + i]'hs).toNat else 0 := by
  simp [lensOf, hi, hs]

public theorem blCount_cons (a : Nat) (xs : List Nat) (k : Nat) :
    Spec.blCount (a :: xs) k = (if k = a ∧ 0 < k then 1 else 0) + Spec.blCount xs k := by
  simp only [Spec.blCount]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp [hk, List.count_cons]
    split <;> split <;> omega

public theorem symbolsOf_length (lens : List Nat) {len : Nat} (h : len ≠ 0) :
    (Spec.symbolsOf lens len).length = Spec.blCount lens len := by
  have hmap : (List.range lens.length).map (fun i => lens.getD i 0) = lens := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [List.getD,
      List.getElem?_eq_getElem
          (by
            simp at hi
            exact hi)]
  simp only [Spec.symbolsOf, Spec.blCount, h, ↓reduceIte, List.count_eq_countP,
    List.countP_eq_length_filter]
  have hlen :
    (lens.filter (· == len)).length =
      ((List.range lens.length).filter (fun sym => lens.getD sym 0 == len)).length := by
    conv =>
      lhs
      rw [← hmap, List.filter_map, List.length_map]
    rfl
  exact hlen.symm

public theorem offsetOf_mono (lens : List Nat) {a b : Nat} (h : a ≤ b) :
    offsetOf lens a ≤ offsetOf lens b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.le_trans (ih hab) (Nat.le_add_right _ _)
    · have ha : a = b + 1 := by omega
      rw [ha]
      exact Nat.le_refl _

theorem offsetOf_cons (a : Nat) (xs : List Nat) :
    ∀ m, offsetOf (a :: xs) m = (if 0 < a ∧ a < m then 1 else 0) + offsetOf xs m
  | 0 => by simp [offsetOf]
  | m + 1 => by
    rw [offsetOf, offsetOf, offsetOf_cons a xs m, blCount_cons]
    by_cases h1 : 0 < a ∧ a < m
    · have h2 : 0 < a ∧ a < m + 1 := ⟨h1.1, by omega⟩
      simp [h1, h2, show m ≠ a by omega]
      omega
    · by_cases heq : 0 < a ∧ a = m
      · have h2 : 0 < a ∧ a < m + 1 := ⟨heq.1, by omega⟩
        simp [heq.2]
        omega
      · have h2 : ¬(0 < a ∧ a < m + 1) := fun ⟨hp, hlt⟩ =>
          if hlt' : a < m then h1 ⟨hp, hlt'⟩ else heq ⟨hp, by omega⟩
        have hm : ¬(m = a ∧ 0 < m) := fun ⟨hm, hp⟩ => by
          apply heq
          refine ⟨?_, hm.symm⟩
          rw [← hm]
          exact hp
        simp [h1, h2, hm]

public theorem offsetOf_eq_filter_length :
    ∀ (lens : List Nat) (m : Nat),
      offsetOf lens m = (lens.filter fun l => decide (0 < l ∧ l < m)).length
  | [], m => by
    induction m with
    | zero => rfl
    | succ m ih => simp [offsetOf, Spec.blCount, ih]
  | a :: xs, m => by
    rw [offsetOf_cons, offsetOf_eq_filter_length xs m, List.filter_cons]
    by_cases ha : 0 < a ∧ a < m <;> simp [ha] <;> omega

public theorem offsetOf_le_length (lens : List Nat) (m : Nat) : offsetOf lens m ≤ lens.length := by
  rw [offsetOf_eq_filter_length]
  exact List.length_filter_le _ _

public theorem shareSum_nextCode (lens : List Nat) :
    ∀ len,
      Spec.nextCode lens len + Spec.blCount lens len = shareSum lens len ∧
        Spec.nextCode lens (len + 1) = 2 * shareSum lens len
  | 0 => by simp [Spec.nextCode, Spec.blCount, shareSum]
  | len + 1 => by
    have ih := shareSum_nextCode lens len
    refine ⟨?_, ?_⟩
    · rw [ih.2, shareSum]
    · simp only [Spec.nextCode, shareSum]
      omega

public theorem shareSum_mono_pow (lens : List Nat) (k : Nat) :
    ∀ d, shareSum lens k * 2 ^ d ≤ shareSum lens (k + d)
  | 0 => by simp
  | d + 1 => by
    have ih := shareSum_mono_pow lens k d
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc, shareSum]
    omega

theorem shareSum_cons (a : Nat) (xs : List Nat) :
    ∀ m, shareSum (a :: xs) m = (if 0 < a ∧ a ≤ m then 2 ^ (m - a) else 0) + shareSum xs m
  | 0 => by
    simp [shareSum]
    omega
  | m + 1 => by
    have ih := shareSum_cons a xs m
    rw [shareSum, shareSum, ih, blCount_cons]
    by_cases h1 : 0 < a ∧ a ≤ m
    · have h2 : 0 < a ∧ a ≤ m + 1 := ⟨h1.1, by omega⟩
      have hne : m + 1 ≠ a := by omega
      simp [h1, h2, hne, Nat.mul_add]
      rw [show m + 1 - a = (m - a) + 1 by omega, Nat.pow_succ]
      omega
    · by_cases heq : a = m + 1
      · subst heq
        have hnot : ¬(m + 1 ≤ m) := by omega
        simp [hnot]
        omega
      · have h2 : ¬(0 < a ∧ a ≤ m + 1) := fun h => by
          rcases Nat.lt_or_eq_of_le h.2 with hlt | rfl
          · exact h1 ⟨h.1, Nat.lt_succ_iff.mp hlt⟩
          · exact heq rfl
        simp [h1, h2, show m + 1 ≠ a from fun h => heq h.symm]

public theorem shareSum_15_eq :
    ∀ (lens : List Nat),
      lens.all (· ≤ 15) = true →
        shareSum lens 15 = ((lens.filter (· ≠ 0)).map fun len => 2 ^ (15 - len)).sum
  | [], _ => by
    have : shareSum [] 15 = 0 := by decide
    simp [this]
  | a :: xs, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    rw [shareSum_cons, shareSum_15_eq xs hall.2]
    by_cases ha : a = 0
    · simp [ha]
    · have hpos : 0 < a := Nat.pos_of_ne_zero ha
      simp [ha, hpos, hall.1]

public theorem fits_iff_shareSum {lens : List Nat} (hall : lens.all (· ≤ 15) = true) :
    Spec.fits lens = true ↔ shareSum lens 15 ≤ 2 ^ 15 := by
  simp only [Spec.fits, hall, Bool.true_and, decide_eq_true_eq, shareSum_15_eq lens hall]

public theorem nextCode_add_blCount_le {lens : List Nat} (hf : Spec.fits lens = true) {len : Nat}
    (hlen : len ≤ 15) : Spec.nextCode lens len + Spec.blCount lens len ≤ 2 ^ len := by
  have hall : lens.all (· ≤ 15) = true := by
    simp only [Spec.fits, Bool.and_eq_true] at hf
    exact hf.1
  have h15 : shareSum lens 15 ≤ 2 ^ 15 := (fits_iff_shareSum hall).mp hf
  have hmul : shareSum lens len * 2 ^ (15 - len) ≤ 2 ^ len * 2 ^ (15 - len) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hlen]
    calc
      shareSum lens len * 2 ^ (15 - len) ≤ shareSum lens (len + (15 - len)) :=
        shareSum_mono_pow lens len (15 - len)
      _ = shareSum lens 15 := by rw [Nat.add_sub_cancel' hlen]
      _ ≤ 2 ^ 15 := h15
  rw [(shareSum_nextCode lens len).1]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

public theorem bitPrefix_lt (v : Nat) : ∀ d, bitPrefix v d < 2 ^ d
  | 0 => by simp [bitPrefix]
  | d + 1 => by
    have ih := bitPrefix_lt v d
    have hm := Nat.mod_lt (v / 2 ^ d) (by decide : 0 < 2)
    simp only [bitPrefix, Nat.pow_succ]
    omega

theorem bit_bool_toNat (x : Nat) : ((x % 2 == 1).toNat) = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem symbolOf_eq_getD {lens : List Nat} {len code : Nat} (hle : Spec.nextCode lens len ≤ code)
    (hlt : code < Spec.nextCode lens len + Spec.blCount lens len) (hne : len ≠ 0) :
    Spec.symbolOf lens len code =
      some ((Spec.symbolsOf lens len).getD (code - Spec.nextCode lens len) 0) := by
  have hlen : code - Spec.nextCode lens len < (Spec.symbolsOf lens len).length := by
    rw [symbolsOf_length lens hne]
    omega
  simp [Spec.symbolOf, hle, List.getD_eq_getElem?_getD, hlen]

theorem symbolOf_eq_none_of_ge (lens : List Nat) (len code : Nat)
    (hge : Spec.nextCode lens len + Spec.blCount lens len ≤ code) (hne : len ≠ 0) :
    Spec.symbolOf lens len code = none := by
  simp only [Spec.symbolOf]
  split
  · apply List.getElem?_eq_none
    rw [symbolsOf_length lens hne]
    omega
  · rfl

public theorem decodeFrom_prefix (lens : List Nat) :
    ∀ fuel len code xs t,
      Spec.decodeFrom lens fuel len code xs = some t →
        1 ≤ xs.length - t.rest.length ∧
          xs.length - t.rest.length ≤ fuel ∧
          t.rest = xs.drop (xs.length - t.rest.length) ∧
          (∀ ys,
            Spec.decodeFrom lens fuel len code (xs.take (xs.length - t.rest.length) ++ ys) =
              some ⟨t.value, ys⟩)
  | 0, _, _, _, _, h => by simp [Spec.decodeFrom] at h
  | _ + 1, _, _, [], _, h => by simp [Spec.decodeFrom] at h
  | fuel + 1, len, code, b :: xs', t, h => by
    simp only [Spec.decodeFrom] at h
    cases hs : Spec.symbolOf lens (len + 1) (2 * code + b.toNat) with
    | some sym =>
      simp [hs] at h
      subst h
      refine ⟨by simp, by simp, by simp, fun ys => ?_⟩
      simp [Spec.decodeFrom, hs]
    | none =>
      simp [hs] at h
      obtain ⟨h1, h2, hrest_pref⟩ :=
        decodeFrom_prefix lens fuel (len + 1) (2 * code + b.toNat) xs' t h
      obtain ⟨hrest, hpref⟩ := hrest_pref
      have hle : t.rest.length ≤ xs'.length := by
        rw [hrest, List.length_drop]
        omega
      have hlen : (b :: xs').length - t.rest.length = (xs'.length - t.rest.length) + 1 := by
        simp
        omega
      refine ⟨by omega, by omega, ?_, fun ys => ?_⟩
      · rw [hlen, List.drop_succ_cons]
        exact hrest
      · rw [hlen, List.take_succ_cons, List.cons_append]
        simp only [Spec.decodeFrom, hs]
        exact hpref ys

public theorem decodeFrom_mono {lens : List Nat} :
    ∀ {fuel fuel' len code xs ys},
      fuel ≤ fuel' →
        (Spec.decodeFrom lens fuel len code xs).isSome →
        Spec.decodeFrom lens fuel' len code (xs ++ ys) =
          (Spec.decodeFrom lens fuel len code xs).map fun t => ⟨t.value, t.rest ++ ys⟩
  | 0, _, _, _, _, _, _, hs => by simp [Spec.decodeFrom] at hs
  | _ + 1, _, _, _, [], _, _, hs => by simp [Spec.decodeFrom] at hs
  | fuel + 1, fuel', len, code, b :: xs', ys, hle, hs => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    simp only [List.cons_append, Spec.decodeFrom]
    cases hsym : Spec.symbolOf lens (len + 1) (2 * code + b.toNat) with
    | some sym => simp
    | none =>
      simp only [Spec.decodeFrom, hsym] at hs
      exact decodeFrom_mono (by omega) hs

public theorem decodeFrom_lt_length (lens : List Nat) :
    ∀ fuel len code bits t, Spec.decodeFrom lens fuel len code bits = some t → t.value < lens.length
  | 0, _, _, _, _, h => by simp [Spec.decodeFrom] at h
  | _ + 1, _, _, [], _, h => by simp [Spec.decodeFrom] at h
  | fuel + 1, len, code, b :: xs', t, h => by
    simp only [Spec.decodeFrom] at h
    cases hs : Spec.symbolOf lens (len + 1) (2 * code + b.toNat) with
    | some sym =>
      simp [hs] at h
      subst h
      simp only [Spec.symbolOf] at hs
      split at hs
      · have hmem := List.mem_of_getElem? hs
        simp only [Spec.symbolsOf, List.mem_filter, List.mem_range] at hmem
        exact hmem.1
      · cases hs
    | none =>
      simp [hs] at h
      exact decodeFrom_lt_length lens fuel (len + 1) (2 * code + b.toNat) xs' t h

public theorem searchSpec_step (lens : List Nat) (v d : Nat) {bound : Nat} (hd : d < bound) :
    Spec.decodeFrom lens (bound - d) d (bitPrefix v d) (BitBuf.toBits (v / 2 ^ d) (bound - d)) =
      match Spec.symbolOf lens (d + 1) (bitPrefix v (d + 1)) with
      | some sym => some ⟨sym, BitBuf.toBits (v / 2 ^ (d + 1)) (bound - (d + 1))⟩
      | none =>
        Spec.decodeFrom lens (bound - (d + 1)) (d + 1) (bitPrefix v (d + 1))
          (BitBuf.toBits (v / 2 ^ (d + 1)) (bound - (d + 1))) := by
  have hsub : bound - d = (bound - (d + 1)) + 1 := by omega
  rw [hsub]
  simp only [BitBuf.toBits, Spec.decodeFrom, Nat.div_div_eq_div_mul, Nat.succ_eq_add_one,
    ← Nat.pow_succ, bit_bool_toNat, bitPrefix]
  rfl

public theorem searchSpec_mod512 (lens : List Nat) (v : Nat) :
    searchSpec lens (v % 512) 10 = searchSpec lens v 10 := by
  simp only [searchSpec, show min 10 16 - 1 = 9 from rfl, show (512 : Nat) = 2 ^ 9 from rfl,
    BitBuf.toBits_mod]

public theorem searchSpec_fast_of_ne_zero {lens : List Nat} {v : Nat}
    (hne : searchSpec lens (v % 512) 10 ≠ 0) :
    searchSpec lens (v % 512) 10 = searchSpec lens v 16 := by
  rw [searchSpec_mod512] at hne ⊢
  simp only [searchSpec, show min 10 16 - 1 = 9 from rfl, show min 16 16 - 1 = 15 from rfl] at hne ⊢
  cases h9 : Spec.decodeFrom lens 9 0 0 (BitBuf.toBits v 9) with
  | none => simp [h9] at hne
  | some
    t =>
    have his : (Spec.decodeFrom lens 9 0 0 (BitBuf.toBits v 9)).isSome = true := by simp [h9]
    have hsplit : BitBuf.toBits v 15 = BitBuf.toBits v 9 ++ BitBuf.toBits (v / 2 ^ 9) 6 :=
      BitBuf.toBits_add v 9 6
    rw [hsplit, decodeFrom_mono (by decide : 9 ≤ 15) his, h9]
    simp only [Option.map_some, List.length_append, BitBuf.length_toBits]
    omega

theorem range_one_split {n : Nat} {pref suff : List Nat} {cur : Nat}
    (h : ({ lo := 1, hi := n } : Range usize).toList = pref ++ cur :: suff) :
    cur = pref.length + 1 ∧ pref.length + 1 + suff.length + 1 = n := by
  have := Range.split_eq h
  simp only [Scalar.toNat_usize] at this
  omega

theorem two_mul_or_mod2 (a x : Nat) : (2 * a) ||| (x % 2) = 2 * a + x % 2 := by
  have hx : x % 2 < 2 ^ 1 := Nat.mod_lt _ (by decide)
  have h := Nat.two_pow_add_eq_or_of_lt (i := 1) (a := a) hx
  simp only [Nat.pow_one] at h
  exact h.symm

theorem shl4_or_len (sym len : Nat) (hlen : len < 16) : (sym * 16) ||| len = sym * 16 + len := by
  have h16 : len < 2 ^ 4 := by omega
  have h := Nat.two_pow_add_eq_or_of_lt (i := 4) (a := sym) h16
  simp only [show 2 ^ 4 = 16 from rfl] at h
  rw [Nat.mul_comm]
  exact h.symm

/-- Loop-state values of one `search` iteration. This is data. -/
private structure SearchRegs where
  /-- remaining shifted bits of `v` -/
  rest : UInt64
  /-- accumulated prefix code shifted left by one -/
  code : UInt64
  /-- first canonical code of the current length -/
  first : UInt64
  /-- starting symbol offset of the current length -/
  index : UInt64

/-- Invariant held by `SearchRegs` after `d` code lengths of `search` against `lens`. This is
proof-only evidence. -/
private structure SearchInv (v : UInt64) (maxLen d : Nat) (regs : SearchRegs) (lens : List Nat) :
    Prop where
  /-- `d` does not exceed the effective search bound -/
  dLe : d ≤ min maxLen 16 - 1
  /-- `rest` is `v` shifted right by `d` bits -/
  restEq : regs.rest.toNat = v.toNat / 2 ^ d
  /-- `code` holds twice the `d`-bit prefix of `v` -/
  codeEq : regs.code.toNat = 2 * bitPrefix v.toNat d
  /-- `first` is `nextCode` at length `d + 1` -/
  firstEq : regs.first.toNat = Spec.nextCode lens (d + 1)
  /-- `index` is `offsetOf` at length `d + 1` -/
  indexEq : regs.index.toNat = offsetOf lens (d + 1)
  /-- `first` does not exceed `code` -/
  firstLe : Spec.nextCode lens (d + 1) ≤ 2 * bitPrefix v.toNat d
  /-- decoding from depth 0 reduces to decoding from depth `d` -/
  decEq :
    Spec.decodeFrom lens (min maxLen 16 - 1) 0 0 (BitBuf.toBits v.toNat (min maxLen 16 - 1)) =
      Spec.decodeFrom lens (min maxLen 16 - 1 - d) d (bitPrefix v.toNat d)
        (BitBuf.toBits (v.toNat / 2 ^ d) (min maxLen 16 - 1 - d))

/-- Per-depth arithmetic facts derived from `ModelsCore` and `SearchInv`. This is proof-only
evidence. -/
private structure SearchStepFacts (huff : Huffman) (val : UInt64) (depth : Nat) (regs : SearchRegs)
    (lens : List Nat) (hlt : depth + 1 < 16) : Prop where
  /-- shifting in the next input bit yields `bitPrefix val (depth + 1)` -/
  codeEq : (regs.code ||| (regs.rest &&& 1)).toNat = bitPrefix val.toNat (depth + 1)
  /-- adding the count at `depth + 1` matches `nextCode + blCount` without overflow -/
  addEq :
    (regs.first + huff.counts[depth + 1]'hlt).toNat =
      Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1)
  /-- canonical code count at `depth + 1` fits in `depth + 1` bits -/
  nextLe : Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1) ≤ 2 ^ (depth + 1)
  /-- cumulative symbol offset after `depth + 1` stays within 288 -/
  offLe : offsetOf lens (depth + 1 + 1) ≤ 288

private theorem search_step_facts {huff val maxLen depth regs lens} (hm : ModelsCore huff lens)
    (hinv : SearchInv val maxLen depth regs lens) (hlt : depth + 1 < 16) :
    SearchStepFacts huff val depth regs lens hlt := by
  have hc := hm.counts (depth + 1) hlt
  have hnext := nextCode_add_blCount_le hm.fits (by omega : depth + 1 ≤ 15)
  have hcode1 : (regs.code ||| (regs.rest &&& 1)).toNat = bitPrefix val.toNat (depth + 1) := by
    have hand : (regs.rest &&& 1).toNat = regs.rest.toNat % 2 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    rw [UInt64.toNat_or, hinv.codeEq, hand, hinv.restEq, two_mul_or_mod2]
    rfl
  have hbound : Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1) < 2 ^ 64 := by
    have : 2 ^ (depth + 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hadd :
    (regs.first + huff.counts[depth + 1]'hlt).toNat =
      Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1) := by
    rw [UInt64.toNat_add, hinv.firstEq, hc, Nat.mod_eq_of_lt hbound]
  exact ⟨hcode1, hadd, hnext, Nat.le_trans (offsetOf_le_length lens _) hm.lenLe⟩

/-- Symbol table index reached when a canonical code matches at the current search depth. -/
private def SearchRegs.hitIndex (regs : SearchRegs) : UInt64 :=
  regs.index + ((regs.code ||| (regs.rest &&& 1)) - regs.first)

/-- Range and index facts when `search` finds a matching code at `depth + 1`.
This is proof-only evidence. -/
private structure SearchHitAt (val : UInt64) (maxLen depth : Nat) (lens : List Nat) (k : Nat) :
    Prop where
  /-- `depth` is strictly below `min maxLen 16 - 1` -/
  depthLt : depth < min maxLen 16 - 1
  /-- prefix code is at least `nextCode` at `depth + 1` -/
  geFirst : Spec.nextCode lens (depth + 1) ≤ bitPrefix val.toNat (depth + 1)
  /-- prefix code is strictly below `nextCode + blCount` at `depth + 1` -/
  ltNext :
    bitPrefix val.toNat (depth + 1) < Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1)
  /-- table index `k` equals `offsetOf + (bitPrefix - nextCode)` -/
  kEq :
    k =
      offsetOf lens (depth + 1) + (bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1))

private theorem search_step_hit_eq {huff val maxLen depth regs lens k} (hm : ModelsCore huff lens)
    (hinv : SearchInv val maxLen depth regs lens) (hhit : SearchHitAt val maxLen depth lens k) :
    ∀ (hk : k < 288),
      ((huff.symbols[k]'hk <<< 4) ||| UInt64.ofNat (depth + 1)).toNat =
        searchSpec lens val.toNat maxLen := by
  intro hk
  have hdepth := hhit.depthLt
  have hk_eq := hhit.kEq
  have hlt : depth + 1 < 16 := by omega
  have hlen_sym :
    bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1) <
      (Spec.symbolsOf lens (depth + 1)).length := by
    rw [symbolsOf_length lens (by omega)]
    have := hhit.geFirst
    have := hhit.ltNext
    omega
  have hmem := List.getElem_mem hlen_sym
  simp only [Spec.symbolsOf, List.mem_filter, List.mem_range] at hmem
  have hsym_eq :
    (huff.symbols[k]'hk).toNat =
      (Spec.symbolsOf lens (depth + 1)).getD
        (bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1)) 0 := by
    have hk' :
      offsetOf lens (depth + 1) +
          (bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1)) <
        288 := by
      rw [← hk_eq]
      exact hk
    have := hhit.geFirst
    have := hhit.ltNext
    simpa [← hk_eq] using
      hm.symbols (depth + 1) (by omega) hlt
        (bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1)) (by omega) hk'
  have hres :
    ((huff.symbols[k]'hk <<< 4) ||| UInt64.ofNat (depth + 1)).toNat =
      (Spec.symbolsOf lens (depth + 1)).getD
            (bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1)) 0 *
          16 +
        (depth + 1) := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl,
      Nat.shiftLeft_eq, hsym_eq,
      Nat.mod_eq_of_lt
        (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_sym, Option.getD_some]
          dsimp only [Spec.symbolsOf]
          have := hm.lenLe
          have := hmem.1
          omega),
      show (UInt64.ofNat (depth + 1)).toNat = depth + 1
        by
        simp [UInt64.toNat_ofNat]
        omega]
    exact shl4_or_len _ _ hlt
  have hspec :
    searchSpec lens val.toNat maxLen =
      (Spec.symbolsOf lens (depth + 1)).getD
            (bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1)) 0 *
          16 +
        (depth + 1) := by
    simp only [searchSpec]
    rw [hinv.decEq, searchSpec_step lens val.toNat depth hdepth,
      symbolOf_eq_getD hhit.geFirst hhit.ltNext (by omega)]
    simp only [BitBuf.length_toBits]
    rw [show min maxLen 16 - 1 - (min maxLen 16 - 1 - (depth + 1)) = depth + 1 by omega]
  exact hres.trans hspec.symm

private theorem search_step_hit {huff val maxLen depth regs lens} (hm : ModelsCore huff lens)
    (hinv : SearchInv val maxLen depth regs lens)
    (hstep :
      ∃ _hdepth : depth < min maxLen 16 - 1,
        decide (regs.code ||| (regs.rest &&& 1) < regs.first + huff.counts[depth + 1]'(by omega)) =
          true) :
    regs.hitIndex.toNat < 288 ∧
      ∀ (hk : regs.hitIndex.toNat < 288),
        ((huff.symbols[regs.hitIndex.toNat]'hk <<< 4) ||| UInt64.ofNat (depth + 1)).toNat =
          searchSpec lens val.toNat maxLen := by
  obtain ⟨hdepth, hcond⟩ := hstep
  have hlt : depth + 1 < 16 := by omega
  have sf := search_step_facts hm hinv hlt
  have hlt_fc :
    bitPrefix val.toNat (depth + 1) <
      Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1) := by
    simpa only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, sf.codeEq, sf.addEq] using hcond
  have hge1 : Spec.nextCode lens (depth + 1) ≤ bitPrefix val.toNat (depth + 1) := by
    have := hinv.firstLe
    simp only [bitPrefix]
    omega
  have hoff := sf.offLe
  rw [offsetOf] at hoff
  have hk_eq :
    regs.hitIndex.toNat =
      offsetOf lens (depth + 1) +
        (bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1)) := by
    have hsub :
      ((regs.code ||| (regs.rest &&& 1)) - regs.first).toNat =
        bitPrefix val.toNat (depth + 1) - Spec.nextCode lens (depth + 1) := by
      have hle : regs.first ≤ regs.code ||| (regs.rest &&& 1) :=
        UInt64.le_iff_toNat_le.mpr
          (by
            rw [sf.codeEq, hinv.firstEq]
            omega)
      rw [UInt64.toNat_sub_of_le _ _ hle, sf.codeEq, hinv.firstEq]
    rw [SearchRegs.hitIndex, UInt64.toNat_add, hinv.indexEq, hsub, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, search_step_hit_eq hm hinv ⟨hdepth, hge1, hlt_fc, hk_eq⟩⟩

private theorem search_step_miss {huff val maxLen depth regs lens} (hm : ModelsCore huff lens)
    (hinv : SearchInv val maxLen depth regs lens)
    (hstep :
      ∃ _hdepth : depth < min maxLen 16 - 1,
        ¬decide (regs.code ||| (regs.rest &&& 1) < regs.first + huff.counts[depth + 1]'(by omega)) =
            true) :
    SearchInv val maxLen (depth + 1)
      ⟨regs.rest >>> 1, (regs.code ||| (regs.rest &&& 1)) <<< 1,
        (regs.first +
            huff.counts[depth + 1]'(by
                have := hstep.1
                omega)) <<<
          1,
        regs.index +
          huff.counts[depth + 1]'(by
              have := hstep.1
              omega)⟩
      lens := by
  obtain ⟨hdepth, hcond⟩ := hstep
  have hlt : depth + 1 < 16 := by omega
  have sf := search_step_facts hm hinv hlt
  have hge_fc :
    Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1) ≤
      bitPrefix val.toNat (depth + 1) := by
    simpa only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, sf.codeEq, sf.addEq, Nat.not_lt] using
      hcond
  have hbp1 := bitPrefix_lt val.toNat (depth + 1)
  have hpow : 2 ^ (depth + 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hf2 :
    Spec.nextCode lens (depth + 2) =
      (Spec.nextCode lens (depth + 1) + Spec.blCount lens (depth + 1)) * 2 :=
    rfl
  have hoff := sf.offLe
  rw [offsetOf] at hoff
  have hnext := sf.nextLe
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, hinv.restEq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  · rw [UInt64.toNat_shiftLeft, sf.codeEq, show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [UInt64.toNat_shiftLeft, sf.addEq, show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega), hf2]
  · rw [UInt64.toNat_add, hinv.indexEq, hm.counts (depth + 1) hlt, Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [hf2]
    omega
  · rw [hinv.decEq, searchSpec_step lens val.toNat depth hdepth,
      symbolOf_eq_none_of_ge lens (depth + 1) (bitPrefix val.toNat (depth + 1)) hge_fc (by omega)]

set_option mp.autoProve false in
-- The symbol whose code the bits of `v` start with, lowest bit first, among the codes shorter
-- than `maxLen`, with its length in the low four bits, or zero.
public mp def search (h : &Huffman) (v : UInt64) (maxLen : usize) ensures
  ∀ lens : List Nat, ModelsCore h lens → result = searchSpec lens v maxLen : UInt64 := do
  let mut rest := v
  let mut code : UInt64 := 0
  let mut first : UInt64 := 0
  let mut index : UInt64 := 0
  for len in 1...<min maxLen 16
      invariant pref _ =>
      ∀ lens : List Nat,
        ModelsCore h lens →
          let d := min pref.length (min maxLen 16 - 1)
          (result = none → SearchInv v maxLen d ⟨rest', code', first', index'⟩ lens) ∧
            (∀ r, result = some r → r.toNat = searchSpec lens v.toNat maxLen) do
    code := code ||| (rest &&& 1)
    rest := rest >>> 1
    let count := h.counts[len]
    if code < first +% count then
      let k := index +% (code -% first)
      if k < 288 then
        return h.symbols[k.toUsize] <<< 4 ||| len.toUInt64
      return 0
    index := index +% count
    first := (first +% count) <<< 1
    code := code <<< 1
  return 0

mp prove search by
  mp_vcgen
  mp_case obligation =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen_lt⟩
    simp_all [Scalar.toNat_u64, UInt64.lt_iff_toNat_lt, sizeMax] <;> omega
  mp_case loop_entry.len =>
    refine ⟨fun _ => rfl, fun lens _ => ?_⟩
    refine
      ⟨fun _ =>
        ⟨Nat.zero_le _, by simp, by simp [bitPrefix], by simp [Spec.nextCode, Spec.blCount], by
          simp [offsetOf, Spec.blCount], by simp [Spec.nextCode, Spec.blCount], by
          simp [bitPrefix]⟩,
        fun _ h => by contradiction⟩
  mp_case loop_step.len.then =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen_lt⟩
    simp only [decide_eq_true_eq] at h_then
    have hnone_res : result = none := hinv.1 (by simp)
    refine ⟨fun _ => rfl, fun lens hm => ?_⟩
    have hlen16 : ({ lo := 1, hi := 16 } : Range usize).toList.length = 15 := by simp [Range.toList]
    rw [hlen16, show min 15 (min maxLen 16 - 1) = min pref.length (min maxLen 16 - 1) by omega]
    exact ⟨fun _ => (hinv.2 lens hm).1 hnone_res, fun _ h => by contradiction⟩
  mp_case loop_step.len.else.then.then =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen_lt⟩
    simp only [decide_eq_true_eq] at h_else
    have hnone_res : result = none := hinv.1 (by simp)
    refine ⟨fun h => absurd rfl h, fun lens hm => ⟨fun h => by contradiction, fun r hr => ?_⟩⟩
    obtain rfl := Option.some.inj hr
    have hsi := (hinv.2 lens hm).1 hnone_res
    rw [show min pref.length (min maxLen 16 - 1) = pref.length by omega] at hsi
    obtain ⟨hk_lt, hres⟩ :=
      search_step_hit (regs := ⟨rest', code', first', index'⟩) hm hsi
        ⟨show pref.length < min maxLen 16 - 1 by omega, h_then⟩
    exact hres hk_lt
  mp_case loop_step.len.else.then.else =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen_lt⟩
    simp only [decide_eq_true_eq] at h_else
    have hnone_res : result = none := hinv.1 (by simp)
    refine ⟨fun h => absurd rfl h, fun lens hm => ?_⟩
    have hsi := (hinv.2 lens hm).1 hnone_res
    rw [show min pref.length (min maxLen 16 - 1) = pref.length by omega] at hsi
    obtain ⟨hk_lt, _⟩ :=
      search_step_hit (regs := ⟨rest', code', first', index'⟩) hm hsi
        ⟨show pref.length < min maxLen 16 - 1 by omega, h_then⟩
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      show (288 : UInt64).toNat = 288 from rfl] at h_else_2
    exact False.elim (h_else_2 hk_lt)
  mp_case loop_step.len.else.else =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen_lt⟩
    simp only [decide_eq_true_eq] at h_else
    have hnone_res : result = none := hinv.1 (by simp)
    refine ⟨fun _ => rfl, fun lens hm => ⟨fun _ => ?_, fun _ h => by contradiction⟩⟩
    have hsi := (hinv.2 lens hm).1 hnone_res
    rw [show min pref.length (min maxLen 16 - 1) = pref.length by omega] at hsi
    simp only [List.length_append, List.length_singleton,
      show min (pref.length + 1) (min maxLen 16 - 1) = pref.length + 1 by omega]
    exact
      search_step_miss (regs := ⟨rest', code', first', index'⟩) hm hsi
        ⟨show pref.length < min maxLen 16 - 1 by omega, h_else_2⟩
  case loop_exit.len =>
    intro lens hm
    exact (hinv.2 lens hm).2 _ ‹_›
  case loop_exit.len =>
    intro lens hm
    have hsi := (hinv.2 lens hm).1 ‹result = none›
    have hlen16 : ({ lo := 1, hi := 16 } : Range usize).toList.length = 15 := by simp [Range.toList]
    have hdec := hsi.decEq
    rw [hlen16, show min 15 (min maxLen 16 - 1) = min maxLen 16 - 1 by omega, Nat.sub_self] at hdec
    simp only [searchSpec, hdec, Spec.decodeFrom]
    simp

theorem count_take_succ {l : List Nat} {k x : Nat} (hk : k < l.length) :
    (l.take (k + 1)).count x = (l.take k).count x + if l[k] = x then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.count_append,
    List.count_singleton]
  split <;> simp_all

theorem count_take_le (l : List Nat) (k x : Nat) : (l.take k).count x ≤ k :=
  Nat.le_trans List.count_le_length (List.length_take_le k l)

theorem count_take_lt_blCount {l : List Nat} {k x : Nat} (hk : k < l.length) (hl : l[k] = x)
    (hpos : 0 < x) : (l.take k).count x < Spec.blCount l x := by
  have h1 : (l.take (k + 1)).count x ≤ l.count x := by
    have hs : (l.take (k + 1)).count x ≤ (l.take (k + 1) ++ l.drop (k + 1)).count x := by
      rw [List.count_append]
      exact Nat.le_add_right _ _
    rwa [List.take_append_drop] at hs
  rw [count_take_succ hk, hl] at h1
  simp only [↓reduceIte] at h1
  simp only [Spec.blCount, show x ≠ 0 by omega, ↓reduceIte]
  omega

theorem filter_range_length_eq_count (lens : List Nat) :
    ∀ k ≤ lens.length,
      ∀ len,
        0 < len →
          ((List.range k).filter fun s => lens.getD s 0 == len).length = (lens.take k).count len
  | 0, _, _, _ => by simp
  | k + 1, hk, len, hlen => by
    rw [List.range_succ, List.filter_append, List.length_append,
      filter_range_length_eq_count lens k (by omega) len hlen, count_take_succ (by omega)]
    simp only [List.filter_cons, List.filter_nil, List.getD,
      List.getElem?_eq_getElem (by omega : k < lens.length), Option.getD_some, beq_iff_eq]
    split <;> simp

theorem filter_range_succ_getD (p : Nat → Bool) (k j : Nat) :
    ((List.range (k + 1)).filter p).getD j 0 =
      if j < ((List.range k).filter p).length then ((List.range k).filter p).getD j 0
      else if p k && decide (j = ((List.range k).filter p).length) then k else 0 := by
  rw [List.range_succ, List.filter_append]
  by_cases hp : p k
  · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil, List.getD_eq_getElem?_getD,
      List.getElem?_append]
    by_cases hlt : j < (List.filter p (List.range k)).length
    · simp [hlt]
    · by_cases heq : j = (List.filter p (List.range k)).length
      · subst heq
        simp [hlt]
      · simp [hlt, heq, show j - (List.filter p (List.range k)).length ≥ 1 by omega,
          List.getElem?_eq_none]
  · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
      List.append_nil, Bool.false_and]
    by_cases hlt : j < (List.filter p (List.range k)).length
    · simp [hlt]
    · simp [hlt, List.getD_eq_getElem?_getD]

theorem offsetOf_disjoint {lens : List Nat} {a b ja jb : Nat} (ha : a ≠ b)
    (hja : ja < Spec.blCount lens a) (hjb : jb < Spec.blCount lens b) :
    offsetOf lens a + ja ≠ offsetOf lens b + jb := by
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · have hm := offsetOf_mono lens (by omega : a + 1 ≤ b)
    rw [offsetOf] at hm
    omega
  · exact absurd rfl ha
  · have hm := offsetOf_mono lens (by omega : b + 1 ≤ a)
    rw [offsetOf] at hm
    omega

set_option mp.autoProve false in
-- Clears all 16 length counts of `h`.
mp def clearCounts (h : &mut Huffman) ensures
  h'.symbols = h.symbols ∧ h'.fast = h.fast ∧ ∀ j (hj : j < 16), (h'.counts[j]'hj).toNat = 0 :
  Unit := do
  for i in 0...<16
      invariant pref _ =>
      h'.symbols = h.symbols ∧
        h'.fast = h.fast ∧
        ∀ j (hj : j < 16),
          (h'.counts[j]'hj).toNat = if j < pref.length then 0 else (h.counts[j]'hj).toNat do
    h.counts[i] := 0

mp prove clearCounts by
  mp_vcgen
  mp_case obligation =>
    have := Range.split_usize hsplit
    omega
  mp_case loop_entry.i => refine ⟨rfl, rfl, fun _ _ => by simp⟩
  mp_case loop_step.i =>
    have := Range.split_usize hsplit
    obtain ⟨hs, hf, hc⟩ := hinv
    refine ⟨hs, hf, fun j hj => ?_⟩
    have := hc j hj
    simp only [Vector.getElem_set, List.length_append, List.length_singleton]
    grind
  mp_case loop_exit.i =>
    simp only [length_range_usize] at hinv
    exact ⟨hinv.1, hinv.2.1, fun j hj => by simpa [hj] using hinv.2.2 j hj⟩

set_option mp.autoProve false in
-- Counts occurrences of each non-zero length `< 16` in `lens[start ..< start + n]`.
mp def countLengths (h : &mut Huffman) (lens : &(Arr UInt8 320)) (start : usize)
  (n : usize) requires start + n ≤ 320 ∧ n ≤ 288 ensures
  h'.symbols = h.symbols ∧
    h'.fast = h.fast ∧
    ((∀ j (hj : j < 16), (h.counts[j]'hj).toNat = 0) →
      ∀ j (hj : j < 16), (h'.counts[j]'hj).toNat = Spec.blCount (lensOf lens start n) j) :
  Unit := do
  for i in 0...<min n 288
      invariant pref _ =>
      h'.symbols = h.symbols ∧
        h'.fast = h.fast ∧
        ((∀ j (hj : j < 16), (h.counts[j]'hj).toNat = 0) →
          ∀ j (hj : j < 16),
            0 < j →
              (h'.counts[j]'hj).toNat = ((lensOf lens start n).take (min pref.length n)).count j) do
    let l := lens[start + i]
    if l < 16 then
      h.counts[l.toUsize] := h.counts[l.toUsize] +% 1
  h.counts[0] := 0

mp prove countLengths by
  mp_vcgen
  mp_case obligation =>
    try (have := Range.split_usize hsplit)
    simp_all [countLengths.Pre, Scalar.toNat_usize, Scalar.bound_usize, UInt8.lt_iff_toNat_lt,
        sizeMax] <;>
      omega
  mp_case loop_entry.i => exact ⟨rfl, rfl, fun h0 j hj _ => by simp [h0 j hj]⟩
  mp_case loop_step.i.then =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_then
    rw [length_range_usize, show min 288 n = min pref.length n by omega]
    exact hinv
  mp_case loop_step.i.else.then =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_else
    simp only [countLengths.Pre] at h_pre
    obtain ⟨hs, hf, hc⟩ := hinv
    refine ⟨hs, hf, fun h0 j hj hpos => ?_⟩
    have hprev := hc h0 j hj hpos
    rw [show min pref.length n = pref.length by omega] at hprev
    have hlt16 : (lens[start + pref.length]'(by omega)).toNat < 16 := by
      simpa [decide_eq_true_eq, UInt8.lt_iff_toNat_lt] using h_then
    have hlt_lens : pref.length < (lensOf lens start n).length := by
      rw [length_lensOf]
      omega
    have hget :
      (lensOf lens start n)[pref.length]'hlt_lens =
        (lens[start + pref.length]'(by omega)).toNat := by
      have hg :=
        lensOf_getD (lens := lens) (start := start) (n := n) (i := pref.length) (by omega)
          (by omega)
      simp only [hlt16, ↓reduceIte] at hg
      simpa [List.getD, List.getElem?_eq_getElem hlt_lens] using hg
    simp only [List.length_append, List.length_singleton,
      show min (pref.length + 1) n = pref.length + 1 by omega, count_take_succ hlt_lens, hget,
      Vector.getElem_set]
    by_cases heq : (lens[start + pref.length]'(by omega)).toNat = j
    · subst heq
      have hcnt_le :
        ((lensOf lens start n).take pref.length).count
            (lens[start + pref.length]'(by omega)).toNat ≤
          pref.length :=
        count_take_le _ _ _
      have hbound :
        ((lensOf lens start n).take pref.length).count
              (lens[start + pref.length]'(by omega)).toNat +
            1 <
          2 ^ 64 := by
        omega
      rw [if_pos rfl, UInt64.toNat_add, hprev, show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt hbound, if_pos rfl]
    · rw [if_neg heq, if_neg heq, Nat.add_zero]
      exact hprev
  mp_case loop_step.i.else.else =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_else
    simp only [countLengths.Pre] at h_pre
    obtain ⟨hs, hf, hc⟩ := hinv
    refine ⟨hs, hf, fun h0 j hj hpos => ?_⟩
    have hprev := hc h0 j hj hpos
    rw [show min pref.length n = pref.length by omega] at hprev
    have hge16 : 16 ≤ (lens[start + pref.length]'(by omega)).toNat := by
      simpa [decide_eq_true_eq, UInt8.lt_iff_toNat_lt] using h_else_2
    have hlt_lens : pref.length < (lensOf lens start n).length := by
      rw [length_lensOf]
      omega
    have hget : (lensOf lens start n)[pref.length]'hlt_lens = 0 := by
      have hg :=
        lensOf_getD (lens := lens) (start := start) (n := n) (i := pref.length) (by omega)
          (by omega)
      simp only [show ¬(lens[start + pref.length]'(by omega)).toNat < 16 by omega, ↓reduceIte] at hg
      simpa [List.getD, List.getElem?_eq_getElem hlt_lens] using hg
    simp only [List.length_append, List.length_singleton,
      show min (pref.length + 1) n = pref.length + 1 by omega, count_take_succ hlt_lens, hget,
      show 0 ≠ j by omega, ↓reduceIte, Nat.add_zero]
    exact hprev
  mp_case loop_exit.i =>
    obtain ⟨hs, hf, hc⟩ := hinv
    simp only [length_range_usize] at hc
    refine ⟨hs, hf, fun h0 j hj => ?_⟩
    simp only [Vector.getElem_set]
    by_cases hj0 : 0 = j
    · subst hj0
      simp [Spec.blCount]
    · have htake : (lensOf lens start n).take (min 288 n) = lensOf lens start n := by
        apply List.take_of_length_le
        rw [length_lensOf]
        try simp only [countLengths.Pre] at h_pre
        omega
      have hc' := hc h0 j hj (by omega)
      rw [htake] at hc'
      simpa [Spec.blCount, show j ≠ 0 by omega, hj0] using hc'

set_option mp.autoProve false in
-- Returns true iff the counts in `h.counts` fit inside a 15-bit canonical Huffman tree.
mp def checkFits (h : &Huffman) ensures
  ∀ lens : List Nat,
    lens.all (· ≤ 15) = true →
      (∀ len (hl : len < 16), (h.counts[len]'hl).toNat = Spec.blCount lens len) →
      (result ↔ Spec.fits lens = true) :
  Bool := do
  let mut left : UInt64 := 1
  for len in 1...<16
      invariant pref _ =>
      (result = none → left'.toNat ≤ 2 ^ pref.length) ∧
        ∀ lens : List Nat,
          lens.all (· ≤ 15) = true →
            (∀ l (hl : l < 16), (h.counts[l]'hl).toNat = Spec.blCount lens l) →
            (result = none →
                shareSum lens pref.length ≤ 2 ^ pref.length ∧
                  left'.toNat = 2 ^ pref.length - shareSum lens pref.length) ∧
              (∀ r, result = some r → (r = true ↔ Spec.fits lens = true)) do
    left := left <<< 1
    if h.counts[len] > left then
      return false
    left := left - h.counts[len]
  return true

mp prove checkFits by
  mp_vcgen
  mp_case
    obligation =>
    try
      have hsp := range_one_split hsplit
      rcases hsp with ⟨rfl, hlen⟩
    try (have hle_prev := hinv.2.1 (hinv.1 (by simp)))
    try (have hpow_le : 2 ^ pref.length ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega))
    simp_all [Scalar.toNat_u64, UInt64.lt_iff_toNat_lt] <;> omega
  mp_case loop_entry.len =>
    refine
      ⟨fun _ => rfl, fun _ => by simp, fun _ _ _ =>
        ⟨fun _ => by simp [shareSum], fun _ h => by contradiction⟩⟩
  mp_case loop_step.len.then =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen⟩
    have hnone_res : result = none := hinv.1 (by simp)
    have hle_prev := hinv.2.1 hnone_res
    have hpow_le : 2 ^ pref.length ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
    have hshl : (left' <<< 1).toNat = 2 * left'.toNat := by
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq,
        Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
      omega
    refine
      ⟨fun h => absurd rfl h, fun h => by contradiction, fun lens hall hcnt =>
        ⟨fun h => by contradiction, fun r hr => ?_⟩⟩
    obtain rfl := Option.some.inj hr
    obtain ⟨hnone, _⟩ := hinv.2.2 lens hall hcnt
    obtain ⟨hsh_le, hleft_eq⟩ := hnone hnone_res
    have hgt : Spec.blCount lens (pref.length + 1) > 2 * left'.toNat := by
      have hc := hcnt (pref.length + 1) (by omega)
      simpa only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hshl, hc] using h_then
    have hsum_gt : 2 ^ (pref.length + 1) < shareSum lens (pref.length + 1) := by
      rw [shareSum, Nat.pow_succ]
      omega
    have h15_gt : 2 ^ 15 < shareSum lens 15 := by
      have hmul := Nat.mul_lt_mul_of_pos_right hsum_gt (Nat.two_pow_pos (15 - (pref.length + 1)))
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega : pref.length + 1 ≤ 15)] at hmul
      have hsc := shareSum_mono_pow lens (pref.length + 1) (15 - (pref.length + 1))
      rw [Nat.add_sub_cancel' (by omega)] at hsc
      omega
    rw [fits_iff_shareSum hall]
    simp
    omega
  mp_case loop_step.len.else =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen⟩
    have hnone_res : result = none := hinv.1 (by simp)
    have hle_prev := hinv.2.1 hnone_res
    have hpow_le : 2 ^ pref.length ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
    have hshl : (left' <<< 1).toNat = 2 * left'.toNat := by
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq,
        Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
      omega
    have hle_cnt : (h.counts[pref.length + 1]'(by omega)).toNat ≤ 2 * left'.toNat := by
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hshl] at h_else
      omega
    have hsub :
      ((left' <<< 1) - h.counts[pref.length + 1]'(by omega)).toNat =
        2 * left'.toNat - (h.counts[pref.length + 1]'(by omega)).toNat := by
      rw [UInt64.toNat_sub_of_le _ _
          (UInt64.le_iff_toNat_le.mpr
            (by
              rw [hshl]
              exact hle_cnt)),
        hshl]
    refine
      ⟨fun _ => rfl, fun _ => ?_, fun lens hall hcnt => ⟨fun _ => ?_, fun _ h => by contradiction⟩⟩
    · simp only [List.length_append, List.length_singleton, Nat.pow_succ]
      rw [hsub]
      omega
    · obtain ⟨hnone, _⟩ := hinv.2.2 lens hall hcnt
      obtain ⟨hsh_le, hleft_eq⟩ := hnone hnone_res
      have hc := hcnt (pref.length + 1) (by omega)
      simp only [List.length_append, List.length_singleton, shareSum, Nat.pow_succ]
      rw [hsub, hc]
      omega
  case loop_exit.len =>
    intro lens hall hcnt
    exact (hinv.2.2 lens hall hcnt).2 _ ‹_›
  case loop_exit.len =>
    intro lens hall hcnt
    obtain ⟨hnone, _⟩ := hinv.2.2 lens hall hcnt
    obtain ⟨hsh15, _⟩ := hnone ‹result = none›
    have hlen16 : ({ lo := 1, hi := 16 } : Range usize).toList.length = 15 := by simp [Range.toList]
    rw [hlen16] at hsh15
    rw [fits_iff_shareSum hall]
    simp [hsh15]

set_option mp.autoProve false in
-- Computes the starting indices in `symbols` for codes of each length.
mp def computeOffsets (h : &Huffman) ensures
  ∀ lens : List Nat,
    (∀ len (hl : len < 16), (h.counts[len]'hl).toNat = Spec.blCount lens len) →
      offsetOf lens 16 < 2 ^ 64 →
      ∀ len (hl : len < 16), (result[len]'hl).toNat = offsetOf lens len :
  Arr UInt64 16 := do
  let mut offs : Arr UInt64 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for len in 1...<15
      invariant pref _ =>
      (0 = 0) ∧
        ∀ lens : List Nat,
          (∀ l (hl : l < 16), (h.counts[l]'hl).toNat = Spec.blCount lens l) →
            offsetOf lens 16 < 2 ^ 64 →
            ∀ l (hl : l < 16), l ≤ pref.length + 1 → (offs'[l]'hl).toNat = offsetOf lens l do
    offs[len + 1] := offs[len] +% h.counts[len]
  return offs

mp prove computeOffsets by
  mp_vcgen
  mp_case obligation =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp_all [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] <;> omega
  mp_case loop_entry.len =>
    intro lens _ _ l hl hle
    simp at hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : l < 2)) with h0 | h1
    · have : l = 0 := by omega
      subst this
      simp [offsetOf]
    · subst h1
      simp [offsetOf, Spec.blCount]
  mp_case loop_step.len =>
    have hsp := range_one_split hsplit
    rcases hsp with ⟨rfl, hlen⟩
    intro lens hcnt hlt l hl hle
    have hprev := hinv.2 lens hcnt hlt
    simp only [Vector.getElem_set]
    by_cases heq : pref.length + 1 + 1 = l
    · subst heq
      have h1 := hprev (pref.length + 1) (by omega) (by omega)
      have hc := hcnt (pref.length + 1) (by omega)
      have hm := offsetOf_mono lens (by omega : pref.length + 1 + 1 ≤ 16)
      rw [offsetOf] at hm
      rw [if_pos rfl, UInt64.toNat_add, h1, hc, Nat.mod_eq_of_lt (by omega)]
      rfl
    · rw [if_neg heq]
      simp only [List.length_append, List.length_singleton] at hle
      exact hprev l hl (by omega)
  mp_case loop_exit.len =>
    intro lens hcnt hlt l hl
    have hlen15 : ({ lo := 1, hi := 15 } : Range usize).toList.length = 14 := by simp [Range.toList]
    have hres := hinv.2 lens hcnt hlt l hl
    rw [hlen15] at hres
    exact hres (by omega)

/-- Loop invariant of `fillSymbols` after placing the first `k` symbols of `ls`. This is
proof-only evidence. -/
private structure FillInv (ls : List Nat) (k : Nat) (offs : Arr UInt64 16) (syms : Arr UInt64 288) :
    Prop where
  /-- each positive length's write cursor equals its base offset plus symbols placed so far -/
  offsEq :
    ∀ len (hl : len < 16), 1 ≤ len → (offs[len]'hl).toNat = offsetOf ls len + (ls.take k).count len
  /-- every already-placed slot holds the corresponding filtered symbol -/
  symsEq :
    ∀ len,
      1 ≤ len →
        len < 16 →
        ∀ j,
          j < (ls.take k).count len →
            ∀ (hk : offsetOf ls len + j < 288),
              (syms[offsetOf ls len + j]'hk).toNat =
                ((List.range k).filter fun s => ls.getD s 0 == len).getD j 0

private theorem count_take_le_blCount (ls : List Nat) (k len : Nat) (hpos : 0 < len) :
    (ls.take k).count len ≤ Spec.blCount ls len := by
  have hs : ls = ls.take k ++ ls.drop k := (List.take_append_drop k ls).symm
  simp only [Spec.blCount, show len ≠ 0 by omega, ↓reduceIte]
  have hc : (ls.take k).count len ≤ (ls.take k ++ ls.drop k).count len := by
    rw [List.count_append]
    exact Nat.le_add_right _ _
  rwa [← hs] at hc

private theorem fillSymbols_step_zero {ls idx offs syms} (hinv : FillInv ls idx offs syms)
    (hk : idx < ls.length) (hget : ls[idx]'hk = 0) : FillInv ls (idx + 1) offs syms := by
  refine ⟨fun len hl hlen1 => ?_, fun len h1 h16 j hj hk2 => ?_⟩
  · rw [count_take_succ hk, hget, ite_eq_right (by omega), Nat.add_zero]
    exact hinv.offsEq len hl hlen1
  · rw [count_take_succ hk, hget, ite_eq_right (by omega), Nat.add_zero] at hj
    rw [filter_range_succ_getD]
    have hpk : (ls.getD idx 0 == len) = false := by
      simp [List.getD, List.getElem?_eq_getElem hk, hget]
      omega
    have hfilt := filter_range_length_eq_count ls idx (by omega) len (by omega)
    rw [hpk, Bool.false_and, hfilt]
    simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left hj]
    exact hinv.symsEq len h1 h16 j hj hk2

/-- Bounds and value of a non-zero code length entry in `fillSymbols`. This is proof-only
evidence. -/
private structure FillPosEntry (ls : List Nat) (idx l : Nat) : Prop where
  /-- total symbol count is at most 288 -/
  lenLe : ls.length ≤ 288
  /-- current symbol index is within `ls` -/
  idxLt : idx < ls.length
  /-- code length is at least 1 -/
  ge1 : 1 ≤ l
  /-- code length is below 16 -/
  lt16 : l < 16
  /-- `ls[idx]` equals `l` -/
  eqAt : ls[idx]'idxLt = l

private theorem fillSymbols_offset_lt {ls idx offs syms l} (hinv : FillInv ls idx offs syms)
    (he : FillPosEntry ls idx l) : (offs[l]'he.lt16).toNat < 288 := by
  have hge1 := he.ge1
  have hlt16 := he.lt16
  have ho_eq := hinv.offsEq l hlt16 hge1
  have hcnt_lt := count_take_lt_blCount he.idxLt he.eqAt (by omega)
  have hmono := offsetOf_mono ls (by omega : l + 1 ≤ 16)
  rw [offsetOf] at hmono
  have hoff_le := offsetOf_le_length ls 16
  have := he.lenLe
  omega

private theorem fillSymbols_step_pos {ls idx offs syms l} (hinv : FillInv ls idx offs syms)
    (he : FillPosEntry ls idx l) :
    ∀ (ho : (offs[l]'he.lt16).toNat < 288),
      FillInv ls (idx + 1) (offs.set l (offs[l]'he.lt16 + 1) he.lt16)
        (syms.set (offs[l]'he.lt16).toNat (UInt64.ofNat idx) ho) := by
  intro ho
  have ho_eq := hinv.offsEq l he.lt16 he.ge1
  have hk := he.idxLt
  have hget := he.eqAt
  have hle := he.lenLe
  have hlt16 := he.lt16
  have hge1 := he.ge1
  refine ⟨fun len hlen hlen1 => ?_, fun len h1 h16 j hj hk2 => ?_⟩
  · simp only [Vector.getElem_set]
    rw [count_take_succ hk]
    simp only [hget]
    by_cases heq : l = len
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left rfl, UInt64.toNat_add, ho_eq,
        show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ite_eq_right heq, ite_eq_right heq, Nat.add_zero]
      exact hinv.offsEq len hlen hlen1
  · rw [count_take_succ hk] at hj
    simp only [hget] at hj
    rw [filter_range_succ_getD]
    have hfilt := filter_range_length_eq_count ls idx (by omega) len (by omega)
    simp only [Vector.getElem_set, hfilt]
    by_cases heq : l = len
    · subst heq
      have hpk : (ls.getD idx 0 == l) = true := by
        simp [List.getD, List.getElem?_eq_getElem hk, hget]
      simp only [hpk, Bool.true_and, ite_true] at hj ⊢
      by_cases hj_lt : j < (ls.take idx).count l
      · rw [ite_eq_right (by omega), ite_eq_left hj_lt]
        exact hinv.symsEq l h1 h16 j hj_lt hk2
      · have hj_eq : j = (ls.take idx).count l := by omega
        subst hj_eq
        rw [ite_eq_left ho_eq, ite_eq_right (Nat.lt_irrefl _)]
        simp
        omega
    · have hpk : (ls.getD idx 0 == len) = false := by
        simp [List.getD, List.getElem?_eq_getElem hk, hget, heq]
      simp only [hpk, heq, ↓reduceIte, Nat.add_zero, Bool.false_and, Bool.false_eq_true] at hj ⊢
      have hdisj : (offs[l]'hlt16).toNat ≠ offsetOf ls len + j := by
        rw [ho_eq]
        apply offsetOf_disjoint heq (count_take_lt_blCount hk hget (by omega))
        exact Nat.lt_of_lt_of_le hj (count_take_le_blCount ls idx len (by omega))
      rw [ite_eq_right hdisj, ite_eq_left hj]
      exact hinv.symsEq len h1 h16 j hj hk2

set_option mp.autoProve false in
-- Places each symbol with a positive code length `< 16` into `h.symbols` sorted by length.
mp def fillSymbols (h : &mut Huffman) (lens : &(Arr UInt8 320)) (start : usize) (n : usize)
  (offs : &mut (Arr UInt64 16)) requires start + n ≤ 320 ∧ n ≤ 288 ensures
  h'.counts = h.counts ∧
    h'.fast = h.fast ∧
    ((∀ len (hl : len < 16), (offs[len]'hl).toNat = offsetOf (lensOf lens start n) len) →
      ∀ len,
        1 ≤ len →
          len < 16 →
          ∀ j,
            j < Spec.blCount (lensOf lens start n) len →
              ∀ (hk : offsetOf (lensOf lens start n) len + j < 288),
                (h'.symbols[offsetOf (lensOf lens start n) len + j]'hk).toNat =
                  (Spec.symbolsOf (lensOf lens start n) len).getD j 0) :
  Unit := do
  for i in 0...<min n 288
      invariant pref _ =>
      h'.counts = h.counts ∧
        h'.fast = h.fast ∧
        ((∀ len (hl : len < 16), (offs[len]'hl).toNat = offsetOf (lensOf lens start n) len) →
          FillInv (lensOf lens start n) (min pref.length n) offs' h'.symbols) do
    let l := lens[start + i]
    if l != 0 && l < 16 then
      let o := offs[l.toUsize]
      if o < 288 then
        h.symbols[o.toUsize] := i.toUInt64
      offs[l.toUsize] := o +% 1

mp prove fillSymbols by
  mp_vcgen
  mp_case
    obligation =>
    try
      have hsp := Range.split_usize hsplit
      rcases hsp with ⟨rfl, hlen⟩
    simp_all [fillSymbols.Pre, Scalar.toNat_usize, Scalar.bound_usize, UInt8.lt_iff_toNat_lt,
        UInt64.lt_iff_toNat_lt, sizeMax] <;>
      omega
  all_goals try exact absurd rfl h_else
  mp_case loop_entry.i =>
    refine
      ⟨rfl, rfl, fun hinit =>
        ⟨fun len hl _ => by simp [hinit len hl], fun _ _ _ j hj => by simp at hj⟩⟩
  mp_case loop_step.i.then =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_then
    rw [length_range_usize, show min 288 n = min pref.length n by omega]
    exact hinv
  mp_case loop_step.i.else.then.then.then =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_else
    obtain ⟨hs, hf, hfn⟩ := hinv
    refine ⟨hs, hf, fun hinit => ?_⟩
    simp only [fillSymbols.Pre] at h_pre
    have hfi := hfn hinit
    rw [show min pref.length n = pref.length by omega] at hfi
    have hne0 : (lens[start + pref.length]'(by omega)).toNat ≠ 0 := by
      intro h0
      have hx : lens[start + pref.length]'(by omega) = 0 :=
        UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [h0]))
      exact absurd hx (by simpa [bne_iff_ne] using h_then)
    have hlt16 : (lens[start + pref.length]'(by omega)).toNat < 16 := by
      simpa [decide_eq_true_eq, UInt8.lt_iff_toNat_lt] using h_then_2
    have hlt_lens : pref.length < (lensOf lens start n).length := by
      simp
      omega
    have hget :
      (lensOf lens start n)[pref.length]'hlt_lens =
        (lens[start + pref.length]'(by omega)).toNat := by
      have hg :=
        lensOf_getD (lens := lens) (start := start) (n := n) (i := pref.length) (by omega)
          (by omega)
      simp only [hlt16, ↓reduceIte] at hg
      simpa [List.getD, List.getElem?_eq_getElem hlt_lens] using hg
    simp only [List.length_append, List.length_singleton,
      show min (pref.length + 1) n = pref.length + 1 by omega]
    exact
      fillSymbols_step_pos hfi
        ⟨by
          simp
          omega, hlt_lens, by omega, hlt16, hget⟩
        _
  mp_case loop_step.i.else.then.then.else =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_else
    obtain ⟨hs, hf, hfn⟩ := hinv
    refine ⟨hs, hf, fun hinit => ?_⟩
    simp only [fillSymbols.Pre] at h_pre
    have hfi := hfn hinit
    rw [show min pref.length n = pref.length by omega] at hfi
    have hne0 : (lens[start + pref.length]'(by omega)).toNat ≠ 0 := by
      intro h0
      have hx : lens[start + pref.length]'(by omega) = 0 :=
        UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [h0]))
      exact absurd hx (by simpa [bne_iff_ne] using h_then)
    have hlt16 : (lens[start + pref.length]'(by omega)).toNat < 16 := by
      simpa [decide_eq_true_eq, UInt8.lt_iff_toNat_lt] using h_then_2
    have hlt_lens : pref.length < (lensOf lens start n).length := by
      simp
      omega
    have hget :
      (lensOf lens start n)[pref.length]'hlt_lens =
        (lens[start + pref.length]'(by omega)).toNat := by
      have hg :=
        lensOf_getD (lens := lens) (start := start) (n := n) (i := pref.length) (by omega)
          (by omega)
      simp only [hlt16, ↓reduceIte] at hg
      simpa [List.getD, List.getElem?_eq_getElem hlt_lens] using hg
    have ho_lt :=
      fillSymbols_offset_lt hfi
        ⟨by
          simp
          omega, hlt_lens, by omega, hlt16, hget⟩
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      show (288 : UInt64).toNat = 288 from rfl] at h_else_2
    exact False.elim (h_else_2 ho_lt)
  mp_case loop_step.i.else.then.else =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_else
    obtain ⟨hs, hf, hfn⟩ := hinv
    refine ⟨hs, hf, fun hinit => ?_⟩
    simp only [fillSymbols.Pre] at h_pre
    have hfi := hfn hinit
    rw [show min pref.length n = pref.length by omega] at hfi
    have hge16 : 16 ≤ (lens[start + pref.length]'(by omega)).toNat := by
      simpa [decide_eq_true_eq, UInt8.lt_iff_toNat_lt] using h_else_2
    have hlt_lens : pref.length < (lensOf lens start n).length := by
      simp
      omega
    have hget : (lensOf lens start n)[pref.length]'hlt_lens = 0 := by
      have hg :=
        lensOf_getD (lens := lens) (start := start) (n := n) (i := pref.length) (by omega)
          (by omega)
      simp only [show ¬(lens[start + pref.length]'(by omega)).toNat < 16 by omega, ↓reduceIte] at hg
      simpa [List.getD, List.getElem?_eq_getElem hlt_lens] using hg
    simp only [List.length_append, List.length_singleton,
      show min (pref.length + 1) n = pref.length + 1 by omega]
    exact fillSymbols_step_zero hfi hlt_lens hget
  mp_case loop_step.i.else.else.then => exact absurd h_then Bool.false_ne_true
  mp_case loop_step.i.else.else.else =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp only [decide_eq_true_eq] at h_else
    obtain ⟨hs, hf, hfn⟩ := hinv
    refine ⟨hs, hf, fun hinit => ?_⟩
    simp only [fillSymbols.Pre] at h_pre
    have hfi := hfn hinit
    rw [show min pref.length n = pref.length by omega] at hfi
    have h0 : (lens[start + pref.length]'(by omega)).toNat = 0 := by
      have hx : lens[start + pref.length]'(by omega) = 0 := by simpa [bne_iff_ne] using h_else_2
      simp [hx]
    have hlt_lens : pref.length < (lensOf lens start n).length := by
      simp
      omega
    have hget : (lensOf lens start n)[pref.length]'hlt_lens = 0 := by
      have hg :=
        lensOf_getD (lens := lens) (start := start) (n := n) (i := pref.length) (by omega)
          (by omega)
      simp only [h0, show (0 : Nat) < 16 by decide, ↓reduceIte] at hg
      simpa [List.getD, List.getElem?_eq_getElem hlt_lens] using hg
    simp only [List.length_append, List.length_singleton,
      show min (pref.length + 1) n = pref.length + 1 by omega]
    exact fillSymbols_step_zero hfi hlt_lens hget
  mp_case loop_exit.i =>
    obtain ⟨hs, hf, hfn⟩ := hinv
    simp only [length_range_usize] at hfn
    refine ⟨hs, hf, fun hinit len h1 h16 j hj hk => ?_⟩
    have hsym := (hfn hinit).symsEq
    have hmin288 : min 288 n = n := by
      simp [fillSymbols.Pre] at h_pre
      omega
    have htake : (lensOf lens start n).take (min 288 n) = lensOf lens start n := by
      apply List.take_of_length_le
      simp [hmin288]
      omega
    rw [htake, hmin288] at hsym
    have hres := hsym len h1 h16 j (by simpa [Spec.blCount, show len ≠ 0 by omega] using hj) hk
    have hmin' : min n 288 = n := by omega
    simpa only [Spec.symbolsOf, length_lensOf, hmin'] using hres

set_option mp.autoProve false in
-- Precomputes the result of `search` for every 9-bit prefix `0..511` into `h.fast`.
mp def fillFast (h : &mut Huffman) ensures
  h'.counts = h.counts ∧
    h'.symbols = h.symbols ∧ (∀ lens : List Nat, ModelsCore h lens → Models h' lens) :
  Unit := do
  for j in 0...<512
      invariant pref _ =>
      h'.counts = h.counts ∧
        h'.symbols = h.symbols ∧
        ∀ lens : List Nat,
          ModelsCore h lens →
            ∀ k (hk : k < 512), k < pref.length → (h'.fast[k]'hk).toNat = searchSpec lens k 10 do
    h.fast[j] := search (&h) j.toUInt64 10

mp prove fillFast by
  mp_vcgen
  mp_case obligation =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    simp_all [sizeMax] <;> omega
  mp_case pre => simp [search.Pre]
  mp_case loop_entry.j => refine ⟨rfl, rfl, fun _ _ _ _ hk => by simp at hk⟩
  mp_case loop_step.j =>
    have hsp := Range.split_usize hsplit
    rcases hsp with ⟨rfl, hlen⟩
    obtain ⟨hc, hs, hfast⟩ := hinv
    refine ⟨hc, hs, fun lens hm k hk hlt => ?_⟩
    have hm' : ModelsCore h' lens :=
      ⟨hm.lenLe, hm.fits, fun len hl => by
        rw [hc]
        exact hm.counts len hl, fun len h1 h16 j hj hjk => by
        rw [hs]
        exact hm.symbols len h1 h16 j hj hjk⟩
    have hsearch := h_search lens hm'
    simp only [Vector.getElem_set]
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases heq : pref.length = k
    · subst heq
      rw [if_pos rfl]
      simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pref.length < 2 ^ 64)] using hsearch
    · rw [if_neg heq]
      exact hfast lens hm k hk (by omega)
  mp_case loop_exit.j =>
    obtain ⟨hc, hs, hfast⟩ := hinv
    simp only [length_range_usize] at hfast
    refine ⟨hc, hs, fun lens hm => ?_⟩
    refine
      ⟨⟨hm.lenLe, hm.fits, fun len hl => by
          rw [hc]
          exact hm.counts len hl, fun len h1 h16 j hj hjk => by
          rw [hs]
          exact hm.symbols len h1 h16 j hj hjk⟩,
        fun j hj => hfast lens hm j hj hj⟩

set_option mp.autoProve false in
-- Makes the code whose symbol `i` has a code of `lens[start + i]` bits, for `i` below `n`, none when it is zero, and gives
-- false when the lengths ask for more codes than their bits can hold.
public mp def fromLengths (h : &mut Huffman) (lens : &(Arr UInt8 320)) (start : usize)
  (n : usize) requires start + n ≤ 320 ∧ n ≤ 288 ensures
  (result ↔ Spec.fits (lensOf lens start n) = true) ∧ (result → Models h' (lensOf lens start n)) :
  Bool := do
  clearCounts (&mut h)
  countLengths (&mut h) (&lens) start n
  if !checkFits (&h) then
    return false
  let mut offs := computeOffsets (&h)
  fillSymbols (&mut h) (&lens) start n (&mut offs)
  fillFast (&mut h)
  return true

mp prove fromLengths by
  mp_vcgen
  all_goals
    try
      simp only [fromLengths.Pre, clearCounts.Pre, countLengths.Pre, checkFits.Pre,
        computeOffsets.Pre, fillSymbols.Pre, fillFast.Pre, fromLengths.Post] at *
  case post.then =>
    have hc := h_countLengths.2.2 h_clearCounts.2.2
    have hfit := (h_checkFits (lensOf lens start n) (lensOf_all_lt16 lens start n) hc)
    simp only [Bool.not_eq_true'] at h_then
    simp only [h_then, Bool.false_eq_true] at hfit
    exact ⟨by simp [hfit], fun h => by contradiction⟩
  case post.else =>
    have hc := h_countLengths.2.2 h_clearCounts.2.2
    have hfit := (h_checkFits (lensOf lens start n) (lensOf_all_lt16 lens start n) hc)
    have hfit' : Spec.fits (lensOf lens start n) = true := hfit.mp (by simpa using h_else)
    have hoff_lt : offsetOf (lensOf lens start n) 16 < 2 ^ 64 := by
      have h1 := offsetOf_le_length (lensOf lens start n) 16
      have h2 : (lensOf lens start n).length ≤ 288 := by
        simp
        omega
      omega
    have hoffs := h_computeOffsets (lensOf lens start n) hc hoff_lt
    obtain ⟨hfc, _, hsym⟩ := h_fillSymbols
    have hsym' := hsym hoffs
    have hcore : ModelsCore _ (lensOf lens start n) :=
      ⟨by
        simp
        omega, hfit', fun len hl => by
        rw [hfc]
        exact hc len hl, hsym'⟩
    have hmod := h_fillFast.2.2 (lensOf lens start n) hcore
    exact ⟨by simp [hfit'], fun _ => hmod⟩
  first
  | done
  | all_goals omega

/-- The postcondition of `Huffman.decode` relative to a canonical Huffman code `lens`. This is
proof-only evidence. -/
public structure Huffman.Decoded (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (lens : List Nat) (result : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the reader's upper bound stays the same -/
  hi : c'.hi = c.hi
  /-- the bit buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- a valid flag comes only from an already valid flag -/
  okMono : b'.ok = true → b.ok = true
  /-- when the stream starts a valid code of `lens`, `decode` consumes it and preserves `ok` -/
  decodeOk :
    b.Wf →
      ∀ t,
        Spec.decodeSymbol lens (BitBuf.stream (Window.rest d c) b) = some t →
          b'.ok = b.ok ∧ result = t.value ∧ BitBuf.stream (Window.rest d c') b' = t.rest
  /-- when no code starts the stream, `decode` clears `ok` and returns `65535` -/
  decodeErr :
    b.Wf →
      Spec.decodeSymbol lens (BitBuf.stream (Window.rest d c) b) = none →
      b'.ok = false ∧ result = 65535

/-- The reader slice, windows, and bit-buffer states around one 15-bit peek for Huffman decoding.
This is data. -/
public structure BitPeek where
  /-- the input byte slice -/
  slice : Slice UInt8
  /-- the reader window before peeking -/
  win : Window 0 slice.len
  /-- the bit buffer before peeking -/
  buf : BitBuf
  /-- the narrowed reader window after peeking -/
  win' : Window win.lo win.hi
  /-- the bit buffer after peeking -/
  buf' : BitBuf
  /-- the 15-bit value peeked -/
  val : UInt64

/-- Slice and window equalities transferring `BitBuf.Peeked` across repacked windows.
This is proof-only evidence. -/
public structure PeekRepack (p : BitPeek) (d' : Slice UInt8) (w : Window 0 d'.len)
    (a : Window w.lo w.hi) : Prop where
  /-- underlying slice contents match -/
  sliceEq : d'.toList = p.slice.toList
  /-- initial window low bound matches -/
  wLo : w.lo = p.win.lo
  /-- initial window high bound matches -/
  wHi : w.hi = p.win.hi
  /-- advanced window low bound matches -/
  aLo : p.win'.lo = a.lo
  /-- advanced window high bound matches -/
  aHi : p.win'.hi = a.hi

public theorem Peeked.repack {p : BitPeek} {d' : Slice UInt8} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} (h : BitBuf.Peeked d' w p.buf 15 p.val.toNat a p.buf')
    (heq : PeekRepack p d' w a) :
    BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf' := by
  have hd := heq.sliceEq
  have hw1 := heq.wLo
  have hw2 := heq.wHi
  have hc1 := heq.aLo
  have hc2 := heq.aHi
  refine ⟨h.ok, by rw [hc2, h.hi, hw2], h.wf, fun hwf => ?_, fun hwf => ?_, fun hwf => ?_⟩
  · have hst := h.streamEq hwf
    simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2, hc1, hc2] using hst
  · rcases h.ready hwf with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · have hb := h.bits hwf
    simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2] using hb

public theorem decodeFrom_pos_len (lens : List Nat) :
    ∀ fuel len code bits t,
      Spec.decodeFrom lens fuel len code bits = some t → t.rest.length < bits.length
  | 0, _, _, _, _, h => by simp [Spec.decodeFrom] at h
  | _ + 1, _, _, [], _, h => by simp [Spec.decodeFrom] at h
  | fuel + 1, len, code, b :: xs', t, h => by
    simp only [Spec.decodeFrom] at h
    cases hs : Spec.symbolOf lens (len + 1) (2 * code + b.toNat) with
    | some sym =>
      simp [hs] at h
      subst h
      simp
    | none =>
      simp [hs] at h
      have := decodeFrom_pos_len lens fuel (len + 1) (2 * code + b.toNat) xs' t h
      simp
      omega

/-- Number of bits consumed from `p`'s bit stream to reach remainder `rest`. -/
public def BitPeek.consumed (p : BitPeek) (rest : List Bool) : Nat :=
  (BitBuf.stream (Window.rest p.slice p.win) p.buf).length - rest.length

/-- Properties of a successful `Spec.decodeSymbol` match relative to a 15-bit `BitPeek`.
This is proof-only evidence. -/
public structure SearchDecodeHit (p : BitPeek) (lens : List Nat) (t : Spec.Taken Nat) : Prop where
  /-- at least 1 bit was consumed -/
  pos : 1 ≤ p.consumed t.rest
  /-- at most 15 bits were consumed -/
  le15 : p.consumed t.rest ≤ 15
  /-- the post-peek bit buffer holds all consumed bits -/
  leCount : p.consumed t.rest ≤ p.buf'.count.toNat
  /-- the decoded symbol index is below 288 -/
  valLt : t.value < 288
  /-- `t.rest` equals the input stream with the consumed prefix dropped -/
  restEq : t.rest = (BitBuf.stream (Window.rest p.slice p.win) p.buf).drop (p.consumed t.rest)
  /-- `searchSpec` packs the decoded symbol and bit length -/
  searchEq : searchSpec lens p.val.toNat 16 = t.value * 16 + p.consumed t.rest

public theorem searchSpec_decodeSymbol_some {p : BitPeek} {lens t} (hlen : List.length lens ≤ 288)
    (hwf : p.buf.Wf) (hpeek : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hdec : Spec.decodeSymbol lens (BitBuf.stream (Window.rest p.slice p.win) p.buf) = some t) :
    SearchDecodeHit p lens t := by
  let stream := BitBuf.stream (Window.rest p.slice p.win) p.buf
  let k := p.consumed t.rest
  have hk_def : k = stream.length - t.rest.length := rfl
  have h15 : Spec.decodeFrom lens 15 0 0 stream = some t := hdec
  obtain ⟨hk_pos, hk_le15, hrest_pref⟩ := decodeFrom_prefix lens 15 0 0 stream t h15
  obtain ⟨hrest, hpref⟩ := hrest_pref
  change 1 ≤ k at hk_pos
  change k ≤ 15 at hk_le15
  have hpos := decodeFrom_pos_len lens 15 0 0 stream t h15
  have hlt_val : t.value < 288 :=
    Nat.lt_of_lt_of_le (decodeFrom_lt_length lens 15 0 0 stream t h15) hlen
  let vbits := (stream ++ List.replicate 15 false).take 15
  have hvbits : BitBuf.toBits p.val.toNat 15 = vbits := hpeek.bits hwf
  have hvlen : vbits.length = 15 := by simp [vbits]
  have hstream_take : stream.take k = vbits.take k := by
    have hk_le_s : k ≤ stream.length := by omega
    rw [show vbits.take k = (stream ++ List.replicate 15 false).take k by
        rw [List.take_take, Nat.min_eq_left hk_le15]]
    exact (List.take_append_of_le_length hk_le_s).symm
  have hv_dec : Spec.decodeFrom lens 15 0 0 vbits = some ⟨t.value, vbits.drop k⟩ := by
    have hsp : vbits = stream.take (stream.length - t.rest.length) ++ vbits.drop k := by
      have h1 := List.take_append_drop k vbits
      rw [← hstream_take] at h1
      exact h1.symm
    have hres := hpref (vbits.drop k)
    rwa [← hsp] at hres
  have hdrop_len : 15 - (vbits.drop k).length = k := by
    rw [List.length_drop, hvlen]
    omega
  have hk_cnt : k ≤ p.buf'.count.toNat := by
    rcases hpeek.ready hwf with hge | hemp
    · omega
    · have hst := (hpeek.streamEq hwf).symm
      have hr : Window.rest p.slice p.win' = [] := by simp [Window.rest, hemp]
      have hlen_st : stream.length = p.buf'.count.toNat := by
        dsimp only [stream]
        rw [hst, BitBuf.stream, hr, BitBuf.bytesBits, List.flatMap_nil, List.append_nil,
          BitBuf.length_toBits]
      omega
  refine ⟨hk_pos, hk_le15, hk_cnt, hlt_val, hrest, ?_⟩
  simp only [searchSpec, show min 16 16 - 1 = 15 from rfl, hvbits, hv_dec, hdrop_len]
  rfl

public theorem searchSpec_decodeSymbol_none {p : BitPeek} {lens : List Nat}
    (hlen : lens.length ≤ 288) (hwf : p.buf.Wf)
    (hpeek : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hdec : Spec.decodeSymbol lens (BitBuf.stream (Window.rest p.slice p.win) p.buf) = none) :
    searchSpec lens p.val.toNat 16 < 2 ^ 64 ∧
      (searchSpec lens p.val.toNat 16 = 0 ∨
        p.buf'.count.toNat < searchSpec lens p.val.toNat 16 % 16) := by
  let stream := BitBuf.stream (Window.rest p.slice p.win) p.buf
  let vbits := (stream ++ List.replicate 15 false).take 15
  have hvbits : BitBuf.toBits p.val.toNat 15 = vbits := hpeek.bits hwf
  have hvlen : vbits.length = 15 := by simp [vbits]
  simp only [searchSpec, show min 16 16 - 1 = 15 from rfl, hvbits]
  cases hv : Spec.decodeFrom lens 15 0 0 vbits with
  | none => simp
  | some
    s =>
    have hlt_val : s.value < 288 :=
      Nat.lt_of_lt_of_le (decodeFrom_lt_length lens 15 0 0 vbits s hv) hlen
    have hpos := decodeFrom_pos_len lens 15 0 0 vbits s hv
    obtain ⟨hk_pos, hk_le15, hrest_pref⟩ := decodeFrom_prefix lens 15 0 0 vbits s hv
    have hpref := hrest_pref.2
    rw [hvlen] at hk_pos hk_le15 hpos
    let k := 15 - s.rest.length
    have hlt64 : s.value * 16 + k < 2 ^ 64 := by omega
    have hmod16 : (s.value * 16 + k) % 16 = k := by omega
    refine ⟨hlt64, Or.inr ?_⟩
    rw [hmod16]
    refine Nat.lt_of_not_ge fun hk_le_cnt => ?_
    have hst := hpeek.streamEq hwf
    have hcnt_le_stream : p.buf'.count.toNat ≤ stream.length := by
      have : stream.length = (BitBuf.stream (Window.rest p.slice p.win') p.buf').length := by
        simpa only [stream] using congrArg List.length hst.symm
      rw [this, BitBuf.stream, List.length_append, BitBuf.length_toBits]
      omega
    have hk_le_s : k ≤ stream.length := Nat.le_trans hk_le_cnt hcnt_le_stream
    have hv_take : vbits.take k = stream.take k := by
      rw [show vbits.take k = (stream ++ List.replicate 15 false).take k by
          rw [List.take_take, Nat.min_eq_left hk_le15]]
      exact List.take_append_of_le_length hk_le_s
    have hres := hpref (stream.drop k)
    rw [hvlen] at hres
    change
      Spec.decodeFrom lens 15 0 0 (vbits.take k ++ stream.drop k) =
        some ⟨s.value, stream.drop k⟩ at hres
    rw [hv_take, List.take_append_drop] at hres
    simp only [Spec.decodeSymbol] at hdec
    rw [hres] at hdec
    cases hdec

public theorem stream_skip {rest : List UInt8} {b b' : BitBuf} {n : Nat} (hwf : b.Wf)
    (hskip : BitBuf.Skipped b n b') (hle : n ≤ b.count.toNat) :
    BitBuf.stream rest b' = (BitBuf.stream rest b).drop n := by
  have hbits := hskip.bits hwf hle
  simp only [BitBuf.stream, hbits]
  rw [List.drop_append_of_le_length (by simp [hle])]

private theorem Decoded.ofErr {p : BitPeek} {lens found} (hlen : List.length lens ≤ 288)
    (hpeek : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hfound : found = searchSpec lens p.val.toNat 16)
    (herr : found = 0 ∨ p.buf'.count.toNat < found % 16) :
    Huffman.Decoded p.slice p.win p.buf lens 65535 p.win'
      { bits := p.buf'.bits, count := p.buf'.count, ok := false } := by
  refine
    ⟨hpeek.hi, fun hwf => ⟨(hpeek.wf hwf).1, (hpeek.wf hwf).2⟩, fun h => by contradiction,
      fun hwf t ht => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  exfalso
  have hso := searchSpec_decodeSymbol_some hlen hwf hpeek ht
  have hk_pos := hso.pos
  have hk_le15 := hso.le15
  have hk_cnt := hso.leCount
  rw [hfound, hso.searchEq] at herr
  omega

/-- Matched lookup entry ready to be skipped in `Decoded.ofSkip`. This is proof-only evidence. -/
private structure SkipFound (p : BitPeek) (b' : BitBuf) (lens : List Nat) (found : Nat) : Prop where
  /-- lookup result matches `searchSpec` -/
  foundEq : found = searchSpec lens p.val.toNat 16
  /-- lookup found a valid non-zero entry -/
  neZero : found ≠ 0
  /-- the entry's bit length fits in the peeked buffer -/
  lenLe : found % 16 ≤ p.buf'.count.toNat
  /-- `BitBuf.skip` advanced `p.buf'` to `b'` -/
  skipped : BitBuf.Skipped p.buf' (found % 16) b'

private theorem Decoded.ofSkip {p : BitPeek} {b' lens found} (hlen : List.length lens ≤ 288)
    (hpeek : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hsf : SkipFound p b' lens found) :
    Huffman.Decoded p.slice p.win p.buf lens (found / 16) p.win' b' := by
  have hfound := hsf.foundEq
  have hne := hsf.neZero
  have hle := hsf.lenLe
  have hsk := hsf.skipped
  refine
    ⟨hpeek.hi, fun hwf => hsk.wf (hpeek.wf hwf) hle, fun hok => by
      have hb1 : p.buf'.ok = true := by simpa [hsk.ok, hle] using hok
      exact hpeek.ok.symm.trans hb1, fun hwf t ht => ?_, fun hwf hnone => ?_⟩
  · have hso := searchSpec_decodeSymbol_some hlen hwf hpeek ht
    have hk_pos := hso.pos
    have hk_le15 := hso.le15
    have hk_cnt := hso.leCount
    rw [hso.searchEq] at hfound
    have hmod : found % 16 = p.consumed t.rest := by
      rw [hfound]
      omega
    have hdiv : found / 16 = t.value := by
      rw [hfound]
      omega
    have hok' : b'.ok = p.buf.ok := by
      rw [hsk.ok,
        decide_eq_true
          (by
            rw [hmod]
            omega),
        Bool.and_true, hpeek.ok]
    have hst' : BitBuf.stream (Window.rest p.slice p.win') b' = t.rest := by
      have hs := stream_skip (rest := Window.rest p.slice p.win') (hpeek.wf hwf) hsk hle
      rw [hpeek.streamEq hwf, hmod] at hs
      rw [hs, ← hso.restEq]
    exact ⟨hok', hdiv, hst'⟩
  · exfalso
    obtain ⟨_, hbad⟩ := searchSpec_decodeSymbol_none hlen hwf hpeek hnone
    rw [← hfound] at hbad
    omega

private theorem fast_eq_searchSpec {h : Huffman} {lens : List Nat} {v : UInt64} (hm : Models h lens)
    {hvlt : (v % 512).toNat < 512} (hne : (h.fast[(v % 512).toNat]'hvlt != 0) = true) :
    (h.fast[(v % 512).toNat]'hvlt).toNat = searchSpec lens v.toNat 16 := by
  have hf := hm.fast (v.toNat % 512) (Nat.mod_lt _ (by decide))
  have hne0 : h.fast[(v % 512).toNat]'hvlt ≠ 0 := by simpa [bne_iff_ne] using hne
  have hf_ne : searchSpec lens (v.toNat % 512) 10 ≠ 0 := by
    rw [← hf]
    intro h0
    apply hne0
    exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat_mod] using h0))
  rw [← searchSpec_fast_of_ne_zero hf_ne, ← hf]
  simp [UInt64.toNat_mod]

private theorem Decoded.ofFastErr {p : BitPeek} {h : Huffman} {lens : List Nat} (hm : Models h lens)
    (hpk : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hcond :
      ∀ (hvlt : (p.val % 512).toNat < 512),
        (h.fast[(p.val % 512).toNat]'hvlt != 0) = true ∧
          decide (p.buf'.count < h.fast[(p.val % 512).toNat]'hvlt % 16) = true) :
    Huffman.Decoded p.slice p.win p.buf lens 65535 p.win'
      { bits := p.buf'.bits, count := p.buf'.count, ok := false } := by
  have hvlt : (p.val % 512).toNat < 512 := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨hne, hlt⟩ := hcond hvlt
  have he := fast_eq_searchSpec hm hne
  have hgt : p.buf'.count.toNat < (h.fast[(p.val % 512).toNat]'hvlt).toNat % 16 := by
    simpa only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_mod,
      show (16 : UInt64).toNat = 16 from rfl] using hlt
  exact Decoded.ofErr hm.core.lenLe hpk he (Or.inr hgt)

/-- Fast-table hit and skip evidence for `Decoded.ofFastSkip`. This is proof-only evidence. -/
private structure FastSkipHit (p : BitPeek) (b' : BitBuf) (h : Huffman)
    (hvlt : (p.val % 512).toNat < 512) : Prop where
  /-- fast-table entry is non-zero -/
  neZero : (h.fast[(p.val % 512).toNat]'hvlt != 0) = true
  /-- peeked buffer holds enough bits for the fast-table entry -/
  notShort : ¬decide (p.buf'.count < h.fast[(p.val % 512).toNat]'hvlt % 16) = true
  /-- `BitBuf.skip` consumed the fast-table entry's bit length -/
  skipped : BitBuf.Skipped p.buf' (h.fast[(p.val % 512).toNat]'hvlt % 16).toNat b'

private theorem Decoded.ofFastSkip {p : BitPeek} {b' h lens} (hm : Models h lens)
    (hpk : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hcond : ∀ (hvlt : (p.val % 512).toNat < 512), FastSkipHit p b' h hvlt) :
    ∀ (hvlt : (p.val % 512).toNat < 512),
      Huffman.Decoded p.slice p.win p.buf lens (h.fast[(p.val % 512).toNat]'hvlt >>> 4).toNat p.win'
        b' := by
  intro hvlt
  have hit := hcond hvlt
  have he := fast_eq_searchSpec hm hit.neZero
  have hne0 : (h.fast[(p.val % 512).toNat]'hvlt).toNat ≠ 0 := by
    intro h0
    have hz : h.fast[(p.val % 512).toNat]'hvlt = 0 :=
      UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
    exact absurd hz (by simpa [bne_iff_ne] using hit.neZero)
  have hle' : (h.fast[(p.val % 512).toNat]'hvlt).toNat % 16 ≤ p.buf'.count.toNat := by
    simpa only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_mod,
      show (16 : UInt64).toNat = 16 from rfl, Nat.not_lt] using hit.notShort
  have hsk : BitBuf.Skipped p.buf' ((h.fast[(p.val % 512).toNat]'hvlt).toNat % 16) b' := by
    simpa [UInt64.toNat_mod] using hit.skipped
  simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using
    Decoded.ofSkip hm.core.lenLe hpk ⟨he, hne0, hle', hsk⟩

private theorem Decoded.ofSearchZero {p : BitPeek} {lens found} (hlen : List.length lens ≤ 288)
    (hpk : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hs : UInt64.toNat found = searchSpec lens p.val.toNat 16) (hbeq : (found == 0) = true) :
    Huffman.Decoded p.slice p.win p.buf lens 65535 p.win'
      { bits := p.buf'.bits, count := p.buf'.count, ok := false } := by
  have h0 : found.toNat = 0 := by
    have : found = 0 := by simpa [beq_iff_eq] using hbeq
    simp [this]
  exact Decoded.ofErr hlen hpk hs (Or.inl h0)

private theorem Decoded.ofSearchErr {p : BitPeek} {lens found} (hlen : List.length lens ≤ 288)
    (hpk : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hs : UInt64.toNat found = searchSpec lens p.val.toNat 16)
    (hlt : decide (p.buf'.count < found % 16) = true) :
    Huffman.Decoded p.slice p.win p.buf lens 65535 p.win'
      { bits := p.buf'.bits, count := p.buf'.count, ok := false } := by
  have hgt : p.buf'.count.toNat < found.toNat % 16 := by
    simpa only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_mod,
      show (16 : UInt64).toNat = 16 from rfl] using hlt
  exact Decoded.ofErr hlen hpk hs (Or.inr hgt)

/-- Slow-search hit and skip evidence for `Decoded.ofSearchSkip`. This is proof-only evidence. -/
private structure SearchSkipHit (p : BitPeek) (b' : BitBuf) (found : UInt64) : Prop where
  /-- search result is non-zero -/
  neZero : ¬(found == 0) = true
  /-- peeked buffer holds enough bits for the search result -/
  notShort : ¬decide (p.buf'.count < found % 16) = true
  /-- `BitBuf.skip` consumed the search result's bit length -/
  skipped : BitBuf.Skipped p.buf' (found % 16).toNat b'

private theorem Decoded.ofSearchSkip {p : BitPeek} {b' lens found} (hlen : List.length lens ≤ 288)
    (hpk : BitBuf.Peeked p.slice p.win p.buf 15 p.val.toNat p.win' p.buf')
    (hs : UInt64.toNat found = searchSpec lens p.val.toNat 16) (hcond : SearchSkipHit p b' found) :
    Huffman.Decoded p.slice p.win p.buf lens (found >>> 4).toNat p.win' b' := by
  have hne : found.toNat ≠ 0 := by
    intro h0
    have hz : found = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
    exact absurd hz (by simpa [beq_iff_eq] using hcond.neZero)
  have hle' : found.toNat % 16 ≤ p.buf'.count.toNat := by
    simpa only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_mod,
      show (16 : UInt64).toNat = 16 from rfl, Nat.not_lt] using hcond.notShort
  have hsk : BitBuf.Skipped p.buf' (found.toNat % 16) b' := by
    simpa [UInt64.toNat_mod] using hcond.skipped
  simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using
    Decoded.ofSkip hlen hpk ⟨hs, hne, hle', hsk⟩

set_option mp.autoProve false in
-- Reads one symbol, or clears the flag and gives 65535 when the bits start no code.
public mp def decode (c : &mut Reader UInt8) (b : &mut BitBuf) (h : &Huffman) ensures
  ∀ lens : List Nat, Models h lens → Huffman.Decoded c_data c b lens result c' b' : UInt64 := do
  let v := BitBuf.peek (&mut c) (&mut b) 15
  let e := h.fast[(v % 512).toUsize]
  let found := if e != 0 then e else search (&h) v 16
  let len := found % 16
  if found == 0 || len > b.count then
    b.ok := false
    return 65535
  BitBuf.skip (&mut b) len
  return found >>> 4

mp prove decode by
  mp_vcgen
  all_goals
    try
      simp only [decode.Pre, decode.Post, BitBuf.peek.Pre, BitBuf.peek.Post, BitBuf.skip.Pre,
        BitBuf.skip.Post, search.Pre, Window.start_lo, Window.start_hi, Slice.toList_toVector,
        and_self, ↓reduceIte] at *
  all_goals mp_split_hyps
  mp_case obligation => simp_all [Scalar.toNat_u64, UInt64.lt_iff_toNat_lt, sizeMax] <;> omega
  case post =>
    have := c.inside
    omega
  case post =>
    have := c.inside
    have := c.start.inside
    have hxl : x.toList = c_data.toList := ‹_›
    simp only [hxl]
    omega
  case post =>
    have := c.inside
    have := ‹Window _ _›.inside
    omega
  mp_case pre =>
    first
    | trivial
    | (simp_all [Scalar.toNat_u64, UInt64.lt_iff_toNat_lt, UInt64.toNat_mod] <;> omega)
  all_goals try exact absurd trivial ‹¬True›
  case
    post.then.then.then =>
    have hc : ∀ x : UInt64, (x != 0) = true → (x == 0) = true → False := by simp
    exact absurd ‹_› (hc _ ‹_›)
  case post.then.else.then =>
    intro lens hm
    exact
      Decoded.ofFastErr (p := ⟨c_data, c, b, _, _, _⟩) hm
        (Peeked.repack ‹BitBuf.Peeked _ _ b 15 _ _ _› ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
        (fun _ => ⟨‹_›, ‹_›⟩)
  case post.then.else.else =>
    intro lens hm
    exact
      Decoded.ofFastSkip (p := ⟨c_data, c, b, _, _, _⟩) hm
        (Peeked.repack ‹BitBuf.Peeked _ _ b 15 _ _ _› ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
        (fun _ => ⟨‹_›, ‹_›, ‹BitBuf.Skipped _ _ _›⟩) _
  case post.else.then.then =>
    intro lens hm
    exact
      Decoded.ofSearchZero (p := ⟨c_data, c, b, _, _, _⟩) hm.core.lenLe
        (Peeked.repack ‹BitBuf.Peeked _ _ b 15 _ _ _› ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
        (h_search lens hm.core) ‹_›
  case post.else.else.then =>
    intro lens hm
    exact
      Decoded.ofSearchErr (p := ⟨c_data, c, b, _, _, _⟩) hm.core.lenLe
        (Peeked.repack ‹BitBuf.Peeked _ _ b 15 _ _ _› ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
        (h_search lens hm.core) ‹_›
  case post.else.else.else =>
    intro lens hm
    exact
      Decoded.ofSearchSkip (p := ⟨c_data, c, b, _, _, _⟩) hm.core.lenLe
        (Peeked.repack ‹BitBuf.Peeked _ _ b 15 _ _ _› ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
        (h_search lens hm.core) ⟨‹_›, ‹_›, ‹BitBuf.Skipped _ _ _›⟩

/-- `searchSpec lens v 16` matches RFC 1951 canonical decoding (`Spec.decodeSymbol`) on the
15-bit prefix `BitBuf.toBits v 15`. -/
public theorem searchSpec_eq_decodeSymbol (lens : List Nat) (v : Nat) :
    searchSpec lens v 16 =
      match Spec.decodeSymbol lens (BitBuf.toBits v 15) with
      | some t => t.value * 16 + (15 - t.rest.length)
      | none => 0 := by
  simp only [searchSpec, Spec.decodeSymbol, show min 16 16 - 1 = 15 from rfl]

/-- `Huffman.search h v 16` yields the RFC 1951 canonical symbol and code length for
`Spec.decodeSymbol` on the 15-bit prefix `BitBuf.toBits v.toNat 15`, or `0`. -/
public theorem Huffman.search_correct {h : Huffman} {v r : UInt64} {lens : List Nat}
    (hm : ModelsCore h lens) (hpost : search.Post h v 16 r) :
    r.toNat =
      match Spec.decodeSymbol lens (BitBuf.toBits v.toNat 15) with
      | some t => t.value * 16 + (15 - t.rest.length)
      | none => 0 := by
  rw [hpost lens hm, searchSpec_eq_decodeSymbol]

/-- `Huffman.decode` reads the next symbol of `Spec.decodeSymbol` from the bit stream, or clears
`ok` and gives `65535` when no code starts the stream. -/
public theorem Huffman.decode_correct (p : BitPeek) {h : Huffman} {lens : List Nat}
    (hm : Models h lens) (hpost : decode.Post p.slice p.win p.buf h p.val p.win' p.buf') :
    Huffman.Decoded p.slice p.win p.buf lens p.val.toNat p.win' p.buf' :=
  hpost lens hm

end Millipede.Examples.Deflate

mp unit
