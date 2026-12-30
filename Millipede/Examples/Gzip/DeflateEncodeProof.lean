module

public import Millipede.Examples.Gzip.DeflateSpec

/-!
# The facts behind the round trip of the DEFLATE compressor

This module proves that the blocks a compressor writes by the rules of `DeflateSpec` read back, by
the same specification, to the bytes they hold. `fixedBlock_inflate` says that a block of fixed
codes holding valid tokens decompresses to their expansion, and `storedBlock_inflate` that a stored
block decompresses to its bytes.

The proof reads a block one part at a time. `readBits_numBits` reads back a number, and
`decodeSymbol_fixedLit` and `decodeSymbol_fixedDist` read back a symbol of the fixed codes, which
rests on `decodeFrom_append`: the decoder reads a code bit by bit and stops at the first length
at which the bits read are a symbol's code, so a code that no shorter prefix matches is read
whole. `codes_tokens` then reads a run of tokens.
-/

@[expose] public section

namespace Millipede.Examples.Deflate.Spec

/-! ## Numbers -/

theorem readBits_numBits (rest : List Bool) :
    ∀ (n v : Nat), v < 2 ^ n → readBits n (numBits v n ++ rest) = some ⟨v, rest⟩ := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp_all [readBits, numBits]
  | succ n ih =>
    intro v hv
    simp only [numBits, List.cons_append, readBits]
    rw [ih (v / 2)
        (by
          rw [Nat.pow_succ] at hv
          omega)]
    simp only [Option.map_some, Option.some.injEq, Taken.mk.injEq, and_true]
    cases h : v % 2 == 1 <;> simp at h <;> simp <;> omega

@[simp]
theorem length_numBits (v n : Nat) : (numBits v n).length = n := by
  induction n generalizing v <;> simp_all [numBits]

/-! ## Codes -/

/-- The number that the bits `bits` read after `acc` form, the first bit most significant, which
is how `decodeFrom` accumulates a code. -/
def msb (acc : Nat) (bits : List Bool) : Nat :=
  bits.foldl (fun a b => 2 * a + b.toNat) acc

/-- Hypotheses showing `code` is the shortest matching Huffman code of `sym` under `lens`
starting from accumulator `acc` at depth `len` with `fuel` bits remaining.
This is proof-only evidence. -/
structure DecodeCodeOk (lens : List Nat) (code : List Bool) (fuel len acc sym : Nat) : Prop where
  /-- the code bit string is non-empty -/
  neNil : code ≠ []
  /-- fuel is sufficient to consume all bits of `code` -/
  leFuel : code.length ≤ fuel
  /-- no proper non-empty prefix of `code` resolves to a symbol -/
  noPrefix : ∀ i, 1 ≤ i → i < code.length → symbolOf lens (len + i) (msb acc (code.take i)) = none
  /-- the full `code` resolves to `sym` -/
  matchesSym : symbolOf lens (len + code.length) (msb acc code) = some sym

/-- A code that no shorter prefix of it matches is read whole: when the bits `code` are the code
of `sym` of their length, and none of their shorter prefixes is a code, the decoder reads `sym`
and leaves the bits after them. -/
theorem decodeFrom_append {lens : List Nat} {rest : List Bool} {sym : Nat} (code : List Bool)
    {fuel len acc : Nat} (hc : DecodeCodeOk lens code fuel len acc sym) :
    decodeFrom lens fuel len acc (code ++ rest) = some ⟨sym, rest⟩ := by
  induction code generalizing fuel len acc with
  | nil => exact absurd rfl hc.neNil
  | cons b bits ih =>
    have hfuel := hc.leFuel
    have hnone := hc.noPrefix
    have hsome := hc.matchesSym
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 :=
      ⟨fuel - 1, by
        simp at hfuel
        omega⟩
    simp only [List.cons_append, decodeFrom]
    cases bits with
    | nil =>
      simp only [List.length_cons, List.length_nil, msb, List.foldl_cons, List.foldl_nil] at hsome
      simp [hsome]
    | cons b' bits' =>
      have h1 := hnone 1 (by omega) (by simp)
      simp only [List.take_succ_cons, List.take_zero, msb, List.foldl_cons, List.foldl_nil] at h1
      simp only [h1]
      apply ih (fuel := fuel) (len := len + 1) (acc := 2 * acc + b.toNat)
      refine
        ⟨by simp, by
          simp at hfuel ⊢
          omega, fun i hi1 hi2 => ?_, ?_⟩
      · have :=
          hnone (i + 1) (by omega)
            (by
              simp at hi2 ⊢
              omega)
        simpa [msb, Nat.add_assoc, Nat.add_comm 1 i] using this
      · simpa [msb, Nat.add_assoc, Nat.add_comm 1] using hsome

/-! ## Canonical codes -/

theorem getElem?_filter_range (p : Nat → Bool) (k s : Nat) :
    ∀ n,
      ((List.range n).filter p)[k]? = some s ↔
        s < n ∧ p s = true ∧ ((List.range s).filter p).length = k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hp : p n = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil]
      rw [List.getElem?_append]
      split
      · rw [ih]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
          · exact h
          · omega
      · rename_i hk
        simp only [List.getElem?_cons, List.getElem?_nil]
        constructor
        · intro h
          split at h
          · cases h
            exact ⟨by omega, hp, by omega⟩
          · cases h
        · rintro ⟨h1, h2, h3⟩
          by_cases hsn : s = n
          · subst hsn
            simp
            omega
          · exfalso
            have hs : s < n := by omega
            have : ((List.range s).filter p).length < ((List.range n).filter p).length := by
              obtain ⟨m, rfl⟩ : ∃ m, n = s + 1 + m := ⟨n - s - 1, by omega⟩
              rw [List.range_add, List.filter_append, List.length_append, List.range_succ,
                List.filter_append]
              simp [h2]
              omega
            omega
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
        · exact h
        · exact absurd h2 hp

theorem count_take_eq_length_filter (lens : List Nat) (len : Nat) :
    ∀ s,
      s ≤ lens.length →
        (lens.take s).count len = ((List.range s).filter fun i => lens.getD i 0 == len).length := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    intro hs
    rw [List.take_add_one, List.count_append, ih (by omega), List.range_succ, List.filter_append,
      List.length_append]
    simp [List.getElem?_eq_getElem (by omega : s < lens.length), List.count_singleton,
      List.getD_eq_getElem?_getD]
    split
    · simp [List.filter, List.getElem?_eq_getElem (by omega : s < lens.length), *]
    · have hne : (lens[s] == len) = false := by simpa using ‹¬lens[s] = len›
      simp [List.filter, List.getElem?_eq_getElem (by omega : s < lens.length), hne]

/-- The symbol `symbolOf` finds for a length and a number is the symbol that `codeOf` gives that
code of that length. -/
theorem symbolOf_eq_some (lens : List Nat) (len code sym : Nat) :
    symbolOf lens len code = some sym ↔
      sym < lens.length ∧ lens.getD sym 0 = len ∧ codeOf lens sym = code := by
  unfold symbolOf symbolsOf codeOf
  constructor
  · intro h
    split at h
    · rw [getElem?_filter_range] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [beq_iff_eq] at h1 h2
      refine ⟨h1, h2, ?_⟩
      rw [h2, count_take_eq_length_filter _ _ _ (by omega), h3]
      omega
    · cases h
  · rintro ⟨h1, h2, h3⟩
    rw [h2] at h3
    split
    case isFalse h => exact absurd (by omega) h
    rw [getElem?_filter_range]
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    rw [← count_take_eq_length_filter _ _ _ (by omega)]
    omega

theorem numBits_add (c a : Nat) :
    ∀ b, numBits c (a + b) = numBits c a ++ numBits (c / 2 ^ a) b := by
  induction a generalizing c with
  | zero =>
    intro b
    simp [numBits]
  | succ a ih =>
    intro b
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [numBits, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

theorem codeBits_take (c L i : Nat) (h : i ≤ L) :
    (codeBits c L).take i = codeBits (c / 2 ^ (L - i)) i := by
  unfold codeBits
  rw [show L = (L - i) + i by omega, numBits_add, List.reverse_append]
  simp [show L - i + i - i = L - i by omega]

theorem msb_append_one (acc : Nat) (bits : List Bool) (b : Bool) :
    msb acc (bits ++ [b]) = 2 * msb acc bits + b.toNat := by simp [msb, List.foldl_append]

theorem msb_codeBits (acc c : Nat) : ∀ L, msb acc (codeBits c L) = acc * 2 ^ L + c % 2 ^ L := by
  intro L
  induction L generalizing c with
  | zero => simp [msb, codeBits, numBits, Nat.mod_one]
  | succ L
    ih =>
    have hsplit : codeBits c (L + 1) = codeBits (c / 2) L ++ [c % 2 == 1] := by
      unfold codeBits
      rw [Nat.add_comm L 1, numBits_add]
      simp [numBits]
    rw [hsplit, msb_append_one, ih, Nat.pow_succ', Nat.mod_mul, Nat.mul_left_comm acc 2 (2 ^ L)]
    have : c % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : c % 2 == 1 <;> simp at h <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

@[simp]
theorem length_codeBits (c L : Nat) : (codeBits c L).length = L := by simp [codeBits]

/-- Evidence that `sym` has a valid prefix-free canonical code in `lens`. This is proof-only
evidence. -/
structure PrefixSymbol (lens : List Nat) (sym : Nat) : Prop where
  /-- the symbol lies within the length table -/
  inRange : sym < lens.length
  /-- the code length lies between 1 and 15 -/
  lenRange : 1 ≤ lens.getD sym 0 ∧ lens.getD sym 0 ≤ 15
  /-- the canonical code fits in its bit length -/
  codeLt : codeOf lens sym < 2 ^ lens.getD sym 0
  /-- no shorter symbol's code is a prefix of `sym`'s code -/
  prefixFree :
    ∀ other,
      other < lens.length →
        1 ≤ lens.getD other 0 →
        lens.getD other 0 < lens.getD sym 0 →
        codeOf lens other ≠ codeOf lens sym / 2 ^ (lens.getD sym 0 - lens.getD other 0)

/-- The code of a symbol is read back as the symbol when no symbol of a shorter code has a code
that starts it, which is what makes a Huffman code a prefix code. -/
theorem decodeSymbol_symbolBits {lens : List Nat} {sym : Nat} (rest : List Bool)
    (hsym : PrefixSymbol lens sym) :
    decodeSymbol lens (symbolBits lens sym ++ rest) = some ⟨sym, rest⟩ := by
  have hlen := hsym.lenRange
  unfold decodeSymbol symbolBits
  refine
    decodeFrom_append _
      ⟨List.ne_nil_of_length_pos
          (by
            rw [length_codeBits]
            omega),
        by
        rw [length_codeBits]
        omega, ?_, ?_⟩
  · intro i hi1 hi2
    simp only [length_codeBits] at hi2
    have hpow : 2 ^ (lens.getD sym 0 - i) * 2 ^ i = 2 ^ lens.getD sym 0 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hlt : codeOf lens sym / 2 ^ (lens.getD sym 0 - i) < 2 ^ i :=
      Nat.div_lt_of_lt_mul
        (by
          rw [hpow]
          exact hsym.codeLt)
    rw [codeBits_take _ _ _ (by omega), msb_codeBits, Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt hlt]
    simp only [Nat.zero_add]
    cases h : symbolOf lens i (codeOf lens sym / 2 ^ (lens.getD sym 0 - i)) with
    | none => rfl
    | some other =>
      obtain ⟨h1, h2, h3⟩ := (symbolOf_eq_some lens i _ other).mp h
      subst h2
      exact absurd h3 (hsym.prefixFree other h1 (by omega) (by omega))
  · rw [msb_codeBits, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hsym.codeLt, length_codeBits,
      Nat.zero_add, symbolOf_eq_some]
    exact ⟨hsym.inRange, rfl, rfl⟩

/-! ## The fixed codes -/

/-- The length of the fixed code of the literal or length symbol `sym`, section 3.2.6. -/
def fixedLitLength (sym : Nat) : Nat :=
  if sym < 144 then 8 else if sym < 256 then 9 else if sym < 280 then 7 else 8

/-- The fixed code of the literal or length symbol `sym`, as the table of section 3.2.6 lists
it. -/
def fixedLitCode (sym : Nat) : Nat :=
  if sym < 144 then 48 + sym
  else if sym < 256 then 400 + (sym - 144) else if sym < 280 then sym - 256 else 192 + (sym - 280)

@[simp]
theorem length_fixedLit : fixedLit.length = 288 := by simp [fixedLit, -List.reduceReplicate]

theorem getD_fixedLit {sym : Nat} (h : sym < 288) : fixedLit.getD sym 0 = fixedLitLength sym := by
  rw [fixedLit, List.getD_eq_getElem?_getD]
  unfold fixedLitLength
  repeat' split
  · rw [List.getElem?_append_left
        (by
          simp [-List.reduceReplicate]
          omega),
      List.getElem?_append_left
        (by
          simp [-List.reduceReplicate]
          omega),
      List.getElem?_append_left
        (by
          simp [-List.reduceReplicate]
          omega)]
    simp [-List.reduceReplicate, *]
  · rw [List.getElem?_append_left
        (by
          simp [-List.reduceReplicate]
          omega),
      List.getElem?_append_left
        (by
          simp [-List.reduceReplicate]
          omega),
      List.getElem?_append_right
        (by
          simp [-List.reduceReplicate]
          omega)]
    simp only [List.getElem?_replicate, List.length_replicate]
    split <;> simp <;> omega
  · rw [List.getElem?_append_left
        (by
          simp [-List.reduceReplicate]
          omega),
      List.getElem?_append_right
        (by
          simp [-List.reduceReplicate]
          omega)]
    simp only [List.getElem?_replicate, List.length_append, List.length_replicate]
    split <;> simp <;> omega
  · rw [List.getElem?_append_right
        (by
          simp [-List.reduceReplicate]
          omega)]
    simp only [List.getElem?_replicate, List.length_append, List.length_replicate]
    split <;> simp <;> omega

theorem nextCode_fixedLit :
    nextCode fixedLit 7 = 0 ∧ nextCode fixedLit 8 = 48 ∧ nextCode fixedLit 9 = 400 := by
  decide +kernel

theorem count_take_fixedLit {sym : Nat} (h : sym < 288) :
    (fixedLit.take sym).count (fixedLitLength sym) =
      if sym < 144 then sym
      else if sym < 256 then sym - 144 else if sym < 280 then sym - 256 else 144 + (sym - 280) := by
  unfold fixedLitLength
  repeat' split
  all_goals
    simp only [fixedLit, List.take_append, List.take_replicate, List.count_append,
      List.count_replicate, List.length_append, List.length_replicate, beq_iff_eq,
      -List.reduceReplicate]
  all_goals simp only [Nat.reduceEqDiff, ite_true, ite_false, Nat.add_zero, Nat.zero_add]
  all_goals omega

/-- The canonical code of section 3.2.2 for the fixed lengths is the table of section 3.2.6. -/
theorem codeOf_fixedLit {sym : Nat} (h : sym < 288) : codeOf fixedLit sym = fixedLitCode sym := by
  have hn := nextCode_fixedLit
  unfold codeOf
  rw [getD_fixedLit h, count_take_fixedLit h]
  unfold fixedLitLength fixedLitCode
  repeat' split
  all_goals simp only [hn]
  all_goals omega

/-- The four ranges of the table of section 3.2.6. -/
theorem fixedLit_ranges {sym : Nat} (h : sym < 288) :
    (sym < 144 ∧ fixedLitLength sym = 8 ∧ fixedLitCode sym = 48 + sym) ∨
      (144 ≤ sym ∧ sym < 256 ∧ fixedLitLength sym = 9 ∧ fixedLitCode sym = 400 + (sym - 144)) ∨
      (256 ≤ sym ∧ sym < 280 ∧ fixedLitLength sym = 7 ∧ fixedLitCode sym = sym - 256) ∨
      (280 ≤ sym ∧ fixedLitLength sym = 8 ∧ fixedLitCode sym = 192 + (sym - 280)) := by
  unfold fixedLitLength fixedLitCode
  repeat' split
  all_goals omega

/-- Each literal and length symbol's fixed code is read back as the symbol. -/
theorem decodeSymbol_fixedLit {sym : Nat} (h : sym < 288) (rest : List Bool) :
    decodeSymbol fixedLit (symbolBits fixedLit sym ++ rest) = some ⟨sym, rest⟩ := by
  apply decodeSymbol_symbolBits rest
  refine ⟨by simpa using h, ?_, ?_, ?_⟩
  · rw [getD_fixedLit h]
    rcases fixedLit_ranges h with ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, hl, _⟩ <;> omega
  · rw [getD_fixedLit h, codeOf_fixedLit h]
    rcases fixedLit_ranges h with ⟨_, hl, hc⟩ | ⟨_, _, hl, hc⟩ | ⟨_, _, hl, hc⟩ | ⟨_, hl, hc⟩ <;>
      rw [hl, hc] <;>
      simp only [Nat.reducePow] <;>
      omega
  · intro other ho h1 h2
    simp only [length_fixedLit] at ho
    simp only [getD_fixedLit h, getD_fixedLit ho] at h1 h2
    rw [getD_fixedLit h, getD_fixedLit ho, codeOf_fixedLit h, codeOf_fixedLit ho]
    rcases fixedLit_ranges h with ⟨_, hl, hc⟩ | ⟨_, _, hl, hc⟩ | ⟨_, _, hl, hc⟩ | ⟨_, hl, hc⟩ <;>
      rcases fixedLit_ranges ho with ⟨_, hl', hc'⟩ | ⟨_, _, hl', hc'⟩ | ⟨_, _, hl', hc'⟩ |
        ⟨_, hl', hc'⟩ <;>
      rw [hl, hl'] at h2 ⊢ <;>
      rw [hc, hc'] <;>
      simp only [Nat.reduceSub, Nat.reducePow] at * <;>
      omega

@[simp]
theorem length_fixedDist : fixedDist.length = 32 := by simp [fixedDist]

theorem getD_fixedDist {sym : Nat} (h : sym < 32) : fixedDist.getD sym 0 = 5 := by
  simp [fixedDist, List.getD_eq_getElem?_getD, h, -List.reduceReplicate]

theorem codeOf_fixedDist {sym : Nat} (h : sym < 32) : codeOf fixedDist sym = sym := by
  have hn : nextCode fixedDist 5 = 0 := by decide +kernel
  unfold codeOf
  rw [getD_fixedDist h, hn]
  simp [fixedDist, List.take_replicate, -List.reduceReplicate]
  omega

/-- Each distance symbol's fixed code is read back as the symbol. -/
theorem decodeSymbol_fixedDist {sym : Nat} (h : sym < 32) (rest : List Bool) :
    decodeSymbol fixedDist (symbolBits fixedDist sym ++ rest) = some ⟨sym, rest⟩ := by
  apply decodeSymbol_symbolBits rest
  refine ⟨by simpa using h, ?_, ?_, ?_⟩
  · rw [getD_fixedDist h]
    omega
  · rw [getD_fixedDist h, codeOf_fixedDist h]
    omega
  · intro other ho h1 h2
    simp only [length_fixedDist] at ho
    rw [getD_fixedDist h, getD_fixedDist ho] at h2
    omega

/-! ## Lengths and distances -/

/-- In a list of increasing bases, `slotOf` finds the last base at most `x`: the base it gives is
at most `x`, and the next one is above `x`. -/
theorem slotOf_spec (x : Nat) :
    ∀ (l : List Nat),
      l.Pairwise (· < ·) →
        l ≠ [] →
        l.getD 0 0 ≤ x →
        slotOf l x < l.length ∧
          l.getD (slotOf l x) 0 ≤ x ∧
          (slotOf l x + 1 < l.length → x < l.getD (slotOf l x + 1) 0) := by
  intro l
  induction l with
  | nil =>
    intro _ h
    exact absurd rfl h
  | cons a t ih =>
    intro hs _ ha
    simp only [List.getD_cons_zero] at ha
    simp only [List.pairwise_cons] at hs
    cases t with
    | nil => simp [slotOf, List.filter, ha]
    | cons b t' =>
      by_cases hb : b ≤ x
      · obtain ⟨h1, h2, h3⟩ := ih hs.2 (by simp) (by simpa using hb)
        have hpos : 0 < ((b :: t').filter (· ≤ x)).length := by simp [List.filter, hb]
        have hslot : slotOf (a :: b :: t') x = slotOf (b :: t') x + 1 := by
          unfold slotOf
          rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]
          omega
        rw [hslot]
        simp only [List.length_cons, List.getD_cons_succ] at h1 h2 h3 ⊢
        exact ⟨by omega, h2, fun h => h3 (by omega)⟩
      · have hnil : (b :: t').filter (· ≤ x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have : b ≤ y := by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (List.rel_of_pairwise_cons hs.2 hy)
          simp
          omega
        have hslot : slotOf (a :: b :: t') x = 0 := by simp [slotOf, ha, hnil]
        simp [hslot]
        omega

/-- The symbol that `slotOf` gives a value `x` among `count` symbols with the least values `bases`
and the extra bits `extras` selects `x`: the symbol is one of them, its base is at most `x`, and
`x` is within its extra bits of its base. This is proof-only evidence. -/
structure SlotOk (bases extras : List Nat) (count x : Nat) : Prop where
  /-- the symbol is one of the `count` -/
  lt : slotOf bases x < count
  /-- its base is at most `x` -/
  baseLe : bases.getD (slotOf bases x) 0 ≤ x
  /-- `x` is within its extra bits of its base -/
  ltExtra : x < bases.getD (slotOf bases x) 0 + 2 ^ extras.getD (slotOf bases x) 0

theorem slotOk_length {len : Nat} (h1 : 3 ≤ len) (h2 : len ≤ 258) :
    SlotOk lengthBase lengthExtra 29 len := by
  obtain ⟨hlt, hle, hnext⟩ :=
    slotOf_spec len lengthBase (by decide) (by decide) (by simpa [lengthBase] using h1)
  have htiles := lengthBase_tiles
  simp only [show lengthBase.length = 29 from rfl] at hlt hnext
  refine ⟨hlt, hle, ?_⟩
  generalize slotOf lengthBase len = s at *
  by_cases hs : s < 27
  · rw [htiles s hs]
    exact hnext (by omega)
  · rcases (show s = 27 ∨ s = 28 by omega) with rfl | rfl
    · have := hnext (by omega)
      simp [lengthBase, lengthExtra] at this ⊢
      omega
    · simp [lengthBase, lengthExtra]
      omega

theorem slotOk_dist {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 32768) : SlotOk distBase distExtra 30 d := by
  obtain ⟨hlt, hle, hnext⟩ :=
    slotOf_spec d distBase (by decide) (by decide) (by simpa [distBase] using h1)
  have htiles := distBase_tiles
  simp only [show distBase.length = 30 from rfl] at hlt hnext
  refine ⟨hlt, hle, ?_⟩
  generalize slotOf distBase d = s at *
  by_cases hs : s < 29
  · rw [htiles.1 s hs]
    exact hnext (by omega)
  · rw [show s = 29 by omega, htiles.2]
    omega

theorem readExtra_numBits {base extra x : Nat} (rest : List Bool) (h1 : base ≤ x)
    (h2 : x < base + 2 ^ extra) :
    readExtra base extra (numBits (x - base) extra ++ rest) = some ⟨x, rest⟩ := by
  unfold readExtra
  rw [readBits_numBits rest extra (x - base) (by omega)]
  simp only [Option.map_some, Option.some.injEq, Taken.mk.injEq, and_true]
  omega

/-! ## Block data -/

/-- Bounds on a copy token relative to output length `outLen`. This is proof-only evidence. -/
structure CopyBounds (outLen length dist : Nat) : Prop where
  /-- copy length is at least 3 -/
  lenLo : 3 ≤ length
  /-- copy length is at most 258 -/
  lenHi : length ≤ 258
  /-- copy distance is at least 1 -/
  distLo : 1 ≤ dist
  /-- copy distance is at most 32768 -/
  distHi : dist ≤ 32768
  /-- copy distance does not exceed the output emitted so far -/
  distInOut : dist ≤ outLen

/-- Extract `CopyBounds` and the tail validity from `Valid` on a `.copy` token. -/
private theorem valid_copy_parts {out : List UInt8} {length dist : Nat} {ts : List Token}
    (hv : Valid out (.copy length dist :: ts)) :
    CopyBounds out.length length dist ∧ Valid (copy dist out length) ts := by
  obtain ⟨h1, h2, h3⟩ := hv
  obtain ⟨h3a, h3b, hrest⟩ := h3
  obtain ⟨h3c, htail⟩ := hrest
  exact ⟨⟨h1, h2, h3a, h3b, h3c⟩, htail⟩

/-- One token's codes read back as the token, after which the rest of the block is read. -/
theorem codes_token {out : List UInt8} {t : Token} {rest : List Bool} {fuel : Nat}
    (hv : ∀ length dist, t = .copy length dist → CopyBounds out.length length dist) :
    codes fixedLit fixedDist (fuel + 1) (tokenBits fixedLit fixedDist t ++ rest) out =
      codes fixedLit fixedDist fuel rest (expand out [t]) := by
  cases t with
  | literal b =>
    have hb := b.toNat_lt
    simp only [tokenBits, codes, decodeSymbol_fixedLit (by omega : b.toNat < 288),
      Option.bind_eq_bind, Option.bind_some, expand]
    simp [hb]
  | copy length dist =>
    have cb := hv length dist rfl
    have sl := slotOk_length cb.lenLo cb.lenHi
    have sd := slotOk_dist cb.distLo cb.distHi
    have hlt1 := sl.lt
    have hlt2 := sd.lt
    have hdistIn := cb.distInOut
    simp only [tokenBits, List.append_assoc, codes, Option.bind_eq_bind,
      decodeSymbol_fixedLit (by omega : 257 + slotOf lengthBase length < 288), Option.bind_some,
      Nat.add_sub_cancel_left, readExtra_numBits _ sl.baseLe sl.ltExtra,
      decodeSymbol_fixedDist (by omega : slotOf distBase dist < 32),
      readExtra_numBits _ sd.baseLe sd.ltExtra, expand]
    simp [show ¬257 + slotOf lengthBase length < 256 by omega,
      show 257 + slotOf lengthBase length ≠ 256 by omega, hlt1, hlt2, hdistIn]

theorem length_tokenBits_pos (t : Token)
    (hv : ∀ length dist, t = .copy length dist → 3 ≤ length ∧ length ≤ 258) :
    0 < (tokenBits fixedLit fixedDist t).length := by
  have hlen : ∀ sym, sym < 288 → 0 < (symbolBits fixedLit sym).length := by
    intro sym h
    simp only [symbolBits, length_codeBits, getD_fixedLit h]
    rcases fixedLit_ranges h with ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, hl, _⟩ <;> omega
  cases t with
  | literal b =>
    exact
      hlen _
        (by
          have := b.toNat_lt
          omega)
  | copy length dist =>
    simp only [tokenBits, List.length_append]
    obtain ⟨h1, h2⟩ := hv length dist rfl
    have := (slotOk_length h1 h2).lt
    have := hlen (257 + slotOf lengthBase length) (by omega)
    omega

/-- A run of valid tokens and the end of the block read back as the tokens' expansion, when the
reader has a step for each token and one for the end. -/
theorem codes_tokens (rest : List Bool) :
    ∀ (tokens : List Token) (out : List UInt8) (fuel : Nat),
      Valid out tokens →
        tokens.length < fuel →
        codes fixedLit fixedDist fuel
            (tokens.flatMap (tokenBits fixedLit fixedDist) ++ symbolBits fixedLit 256 ++ rest) out =
          some ⟨expand out tokens, rest⟩ := by
  intro tokens
  induction tokens with
  | nil =>
    intro out fuel _ hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 :=
      ⟨fuel - 1, by
        simp at hfuel
        omega⟩
    simp [codes, decodeSymbol_fixedLit (by omega : 256 < 288), expand]
  | cons t ts ih =>
    intro out fuel hv hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 :=
      ⟨fuel - 1, by
        simp at hfuel
        omega⟩
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc, codes_token]
    · cases t with
      | literal b =>
        simpa [List.append_assoc, expand] using
          ih _ fuel hv
            (by
              simp at hfuel
              omega)
      | copy length dist =>
        obtain ⟨_, hv'⟩ := valid_copy_parts hv
        simpa [List.append_assoc, expand] using
          ih _ fuel hv'
            (by
              simp at hfuel
              omega)
    · intro length dist ht
      subst ht
      exact (valid_copy_parts hv).1

theorem length_tokens_le (out : List UInt8) :
    ∀ tokens : List Token,
      Valid out tokens →
        tokens.length ≤ (tokens.flatMap (tokenBits fixedLit fixedDist)).length := by
  intro tokens
  induction tokens generalizing out with
  | nil => simp
  | cons t ts ih =>
    intro hv
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    cases t with
    | literal
      b =>
      have :=
        length_tokenBits_pos (.literal b)
          (by
            intro _ _ h
            cases h)
      have := ih _ hv
      omega
    | copy length dist =>
      obtain ⟨cb, hv'⟩ := valid_copy_parts hv
      have :=
        length_tokenBits_pos (.copy length dist)
          (by
            intro _ _ h
            cases h
            exact ⟨cb.lenLo, cb.lenHi⟩)
      have := ih _ hv'
      omega

/-! ## Blocks -/

/-- A block of fixed codes is read as its tokens' expansion, and ends the stream when it is the
last. -/
theorem blocks_fixed {final : Bool} {tokens : List Token} {out : List UInt8} {rest : List Bool}
    {fuel : Nat} (hv : Valid out tokens) :
    blocks (fuel + 1) (fixedBlockBits final tokens ++ rest) out =
      if final then some ⟨expand out tokens, rest⟩ else blocks fuel rest (expand out tokens) := by
  have hle := length_tokens_le out tokens hv
  have hcodes := fun fuel h => codes_tokens rest tokens out fuel hv h
  simp only [List.append_assoc] at hcodes
  simp only [fixedBlockBits, List.append_assoc, List.cons_append, List.nil_append]
  simp only [List.length_flatMap] at hle
  cases final <;> simp [blocks, block, readBits] <;> rw [hcodes _ (by omega)] <;> simp

theorem byteBits_eq (b : UInt8) : byteBits b = numBits b.toNat 8 := by
  have : ∀ n v, (List.range n).map (fun i => v.testBit i) = numBits v n := by
    intro n
    induction n with
    | zero =>
      intro v
      rfl
    | succ n ih =>
      intro v
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, numBits, ← ih (v / 2)]
      simp only [Nat.testBit_zero, Function.comp_def, Nat.testBit_succ]
      cases h : v % 2 == 1 <;> simp_all
  exact this 8 b.toNat

theorem readBytes_bitsOf (rest : List Bool) :
    ∀ data : List UInt8, readBytes data.length (bitsOf data ++ rest) = some ⟨data, rest⟩ := by
  intro data
  induction data with
  | nil => rfl
  | cons b bs
    ih =>
    simp only [List.length_cons, readBytes, bitsOf, List.flatMap_cons, byteBits_eq,
      List.append_assoc]
    rw [readBits_numBits _ 8 _ b.toNat_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [show List.flatMap byteBits bs = bitsOf bs from rfl, ih]
    simp

@[simp]
theorem length_bitsOf (data : List UInt8) : (bitsOf data).length = 8 * data.length := by
  induction data with
  | nil => rfl
  | cons b bs
    ih =>
    rw [show bitsOf (b :: bs) = byteBits b ++ bitsOf bs from rfl, List.length_append, ih]
    simp [byteBits]
    omega

/-- A stored block is read as its bytes, and ends the stream when it is the last, when its padding
reaches a byte boundary, which it does when the bits after it are whole bytes. -/
theorem blocks_stored {final pad fuel data out rest} (hpad : pad < 8)
    (hlen : List.length data < 65536) (hrest : List.length rest % 8 = 0) :
    blocks (fuel + 1) (storedBlockBits final pad data ++ rest) out =
      if final then some ⟨out ++ data, rest⟩ else blocks fuel rest (out ++ data) := by
  have halign :
    align
        (List.replicate pad false ++ numBits data.length 16 ++ numBits (65535 - data.length) 16 ++
          bitsOf data ++
          rest) =
      numBits data.length 16 ++ numBits (65535 - data.length) 16 ++ bitsOf data ++ rest := by
    unfold align
    simp only [List.length_append, List.length_replicate, length_numBits, length_bitsOf]
    rw [show (pad + 16 + 16 + 8 * data.length + rest.length) % 8 = pad by omega]
    simp [List.drop_left' (List.length_replicate (n := pad) (a := false))]
  have hstored :
    stored
        (List.replicate pad false ++ numBits data.length 16 ++ numBits (65535 - data.length) 16 ++
          bitsOf data ++
          rest)
        out =
      some ⟨out ++ data, rest⟩ := by
    unfold stored
    rw [halign, List.append_assoc, List.append_assoc, readBits_numBits _ 16 _ (by omega),
      Option.bind_eq_bind, Option.bind_some, readBits_numBits _ 16 _ (by omega)]
    simp only [Option.bind_some, show data.length + (65535 - data.length) = 65535 by omega,
      ↓reduceIte, readBytes_bitsOf]
    rfl
  simp only [storedBlockBits, List.append_assoc, List.cons_append, List.nil_append] at hstored ⊢
  cases final <;> simp [blocks, block, readBits, hstored]

/-! ## Streams -/

/-- A block a compressor writes: tokens in fixed codes, or bytes stored after `pad` bits of
padding. This is data. -/
inductive Written where
  /-- a block of fixed codes holding the tokens -/
  | fixed (tokens : List Token)
  /-- a stored block holding the bytes after `pad` bits of padding -/
  | stored (pad : Nat) (data : List UInt8)

/-- The bits of a written block, the last one when `final` holds. -/
def Written.bits (final : Bool) : Written → List Bool
  | .fixed tokens => fixedBlockBits final tokens
  | .stored pad data => storedBlockBits final pad data

/-- The output after a written block that follows `out`. -/
def Written.expand (out : List UInt8) : Written → List UInt8
  | .fixed tokens => Spec.expand out tokens
  | .stored _ data => out ++ data

/-- The rules a written block keeps after the output `out`, when `after` bits follow it: its
tokens are valid, or its bytes fit in a stored block, its padding is under a byte, and it ends on
a byte boundary. This is proof-only evidence. -/
def Written.Ok (out : List UInt8) (after : Nat) : Written → Prop
  | .fixed tokens => Valid out tokens
  | .stored pad data => pad < 8 ∧ data.length < 65536 ∧ after % 8 = 0

/-- The bits of a stream of the blocks `body`, none of them the last, and then the last block
`last`. -/
def streamBits (body : List Written) (last : Written) : List Bool :=
  body.flatMap (Written.bits false) ++ last.bits true

/-- The output of the blocks `body` and then `last` after `out`. -/
def streamExpand (out : List UInt8) (body : List Written) (last : Written) : List UInt8 :=
  last.expand (body.foldl Written.expand out)

/-- Every block of a stream keeps the rules after the output before it, when the bits `rest`
follow the stream. This is proof-only evidence. -/
def StreamOk (out : List UInt8) (rest : List Bool) : List Written → Written → Prop
  | [], last => last.Ok out rest.length
  | b :: body, last =>
    b.Ok out (streamBits body last ++ rest).length ∧ StreamOk (b.expand out) rest body last

theorem length_written_bits (final : Bool) (b : Written) : 3 ≤ (b.bits final).length := by
  cases b <;> simp [Written.bits, fixedBlockBits, storedBlockBits]

theorem blocks_written {final : Bool} {b : Written} {out : List UInt8} {rest : List Bool}
    {fuel : Nat} (hok : b.Ok out rest.length) :
    blocks (fuel + 1) (b.bits final ++ rest) out =
      if final then some ⟨b.expand out, rest⟩ else blocks fuel rest (b.expand out) := by
  cases b with
  | fixed tokens => exact blocks_fixed hok
  | stored pad data => exact blocks_stored hok.1 hok.2.1 hok.2.2

/-- A stream of blocks a compressor writes is read, after `out`, as the output of its blocks, when
the reader has a step for each block. -/
theorem blocks_stream (rest : List Bool) :
    ∀ (body : List Written) (last : Written) (out : List UInt8) (fuel : Nat),
      StreamOk out rest body last →
        body.length < fuel →
        blocks fuel (streamBits body last ++ rest) out =
          some ⟨streamExpand out body last, rest⟩ := by
  intro body
  induction body with
  | nil =>
    intro last out fuel hok hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 :=
      ⟨fuel - 1, by
        simp at hfuel
        omega⟩
    simpa [streamBits, streamExpand] using blocks_written (final := true) (fuel := fuel) hok
  | cons b body ih =>
    intro last out fuel hok hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 :=
      ⟨fuel - 1, by
        simp at hfuel
        omega⟩
    have h :=
      blocks_written (final := false) (b := b) (out := out) (rest := streamBits body last ++ rest)
        (fuel := fuel) hok.1
    simp only [streamBits, List.flatMap_cons, List.append_assoc] at h ⊢
    rw [h]
    simpa [streamBits, streamExpand] using
      ih last (b.expand out) fuel hok.2
        (by
          simp at hfuel
          omega)

theorem length_le_streamBits (body : List Written) (last : Written) :
    body.length < (streamBits body last).length := by
  induction body with
  | nil =>
    have := length_written_bits true last
    simp [streamBits]
    omega
  | cons b body ih =>
    have := length_written_bits false b
    simp only [streamBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- **The compressor's round trip through the specification.** A stream of blocks a compressor
writes, fixed codes holding valid tokens and stored blocks on byte boundaries, followed by any
bits `rest`, decompresses by `inflate` to the output of its blocks, and leaves `rest`. -/
theorem inflate_stream (body : List Written) (last : Written) (rest : List Bool)
    (hok : StreamOk [] rest body last) :
    inflate (streamBits body last ++ rest) = some ⟨streamExpand [] body last, rest⟩ := by
  unfold inflate
  apply blocks_stream rest body last [] _ hok
  have := length_le_streamBits body last
  simp only [List.length_append]
  omega

/-! ## Tokens and blocks written by a compressor -/

theorem copy_add (dist : Nat) (out : List UInt8) (a b : Nat) :
    copy dist out (a + b) = copy dist (copy dist out a) b := by
  induction a generalizing out with
  | zero => simp [copy]
  | succ a ih =>
    rw [Nat.add_right_comm, copy]
    simpa [copy] using ih _

theorem copy_one (dist : Nat) (out : List UInt8) :
    copy dist out 1 = out ++ [out.getD (out.length - dist) 0] :=
  rfl

@[simp]
theorem length_copy (dist : Nat) (out : List UInt8) (count : Nat) :
    (copy dist out count).length = out.length + count := by
  induction count generalizing out with
  | zero => rfl
  | succ count ih =>
    simp [copy, ih]
    omega

/-- A copy whose distance stays inside `out` produces the same suffix after `before ++ out`. -/
theorem copy_prepend (before out : List UInt8) (dist : Nat) (count : Nat) (h2 : dist ≤ out.length) :
    copy dist (before ++ out) count = before ++ copy dist out count := by
  induction count generalizing out with
  | zero => rfl
  | succ count ih =>
    simp only [copy, List.length_append]
    have hidx : before.length + out.length - dist = before.length + (out.length - dist) := by omega
    have hget :
      (before ++ out).getD (before.length + (out.length - dist)) 0 =
        out.getD (out.length - dist) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
    rw [hidx, hget, List.append_assoc]
    exact
      ih (out ++ [out.getD (out.length - dist) 0])
        (by
          simp
          omega)

/-- A copy inside `src`, from `cand` to `pos`, whose bytes agree with those at `pos`, extends
`src.take pos` to `src.take (pos + count)`. -/
theorem copy_take {src : List UInt8} {cand pos count : Nat} (hcand : cand < pos)
    (hcount : pos + count ≤ src.length) (agree : ∀ j, j < count → src[cand + j]? = src[pos + j]?) :
    copy (pos - cand) (src.take pos) count = src.take (pos + count) := by
  induction count with
  | zero => simp [copy]
  | succ count
    ih =>
    rw [copy_add, ih (by omega) (fun j hj => agree j (by omega)), copy_one, ← Nat.add_assoc,
      List.take_add_one]
    have h1 : (src.take (pos + count)).length = pos + count := by
      simp
      omega
    have h2 : src[cand + count]'(by omega) = src[pos + count]'(by omega) := by
      have := agree count (by omega)
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at this
    simp only [h1, show pos + count - (pos - cand) = cand + count by omega,
      List.getD_eq_getElem?_getD, List.getElem?_take, show cand + count < pos + count by omega,
      ↓reduceIte, List.getElem?_eq_getElem (by omega : cand + count < src.length),
      List.getElem?_eq_getElem (by omega : pos + count < src.length), Option.getD_some,
      Option.toList_some, h2]

theorem expand_append (out : List UInt8) (a b : List Token) :
    expand out (a ++ b) = expand (expand out a) b := by
  induction a generalizing out with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [expand, ih]

/-- Expanding valid tokens after `before ++ out` prepends `before` to their expansion after `out`. -/
theorem expand_prepend (before out : List UInt8) (tokens : List Token) (hv : Valid out tokens) :
    expand (before ++ out) tokens = before ++ expand out tokens := by
  induction tokens generalizing out with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | literal b => simpa [expand, List.append_assoc] using ih (out ++ [b]) hv
    | copy length dist =>
      obtain ⟨cb, hv'⟩ := valid_copy_parts hv
      simpa [expand, copy_prepend before out dist length cb.distInOut] using
        ih (copy dist out length) hv'

/-- Valid tokens after `out` remain valid after `before ++ out`. -/
theorem Valid.prepend (before out : List UInt8) (tokens : List Token) (hv : Valid out tokens) :
    Valid (before ++ out) tokens := by
  induction tokens generalizing out with
  | nil => trivial
  | cons t ts ih =>
    cases t with
    | literal b => simpa [Valid, List.append_assoc] using ih (out ++ [b]) hv
    | copy length dist =>
      obtain ⟨cb, hv'⟩ := valid_copy_parts hv
      refine
        ⟨cb.lenLo, cb.lenHi, cb.distLo, cb.distHi, by
          simp
          have := cb.distInOut
          omega, ?_⟩
      rw [copy_prepend before out dist length cb.distInOut]
      exact ih (copy dist out length) hv'

/-- Two runs of tokens that are each valid after the output before them compose into one valid run. -/
theorem valid_append (out : List UInt8) (a b : List Token) (ha : Valid out a)
    (hb : Valid (expand out a) b) : Valid out (a ++ b) := by
  induction a generalizing out with
  | nil => simpa [expand] using hb
  | cons t ts ih =>
    cases t with
    | literal c => exact ih (out ++ [c]) ha hb
    | copy length dist =>
      obtain ⟨cb, ha'⟩ := valid_copy_parts ha
      exact ⟨cb.lenLo, cb.lenHi, cb.distLo, cb.distHi, cb.distInOut, ih _ ha' hb⟩

/-- A run of literal bytes as tokens. -/
def literalTokens (bytes : List UInt8) : List Token :=
  bytes.map Token.literal

theorem valid_literalTokens (out bytes : List UInt8) : Valid out (literalTokens bytes) := by
  induction bytes generalizing out with
  | nil => trivial
  | cons b rest ih => simpa [literalTokens, Valid] using ih (out ++ [b])

theorem expand_literalTokens (out bytes : List UInt8) :
    expand out (literalTokens bytes) = out ++ bytes := by
  induction bytes generalizing out with
  | nil => simp [literalTokens, expand]
  | cons b rest ih => simpa [literalTokens, expand, List.append_assoc] using ih (out ++ [b])

theorem tokenBits_literalTokens (bytes : List UInt8) :
    (literalTokens bytes).flatMap (tokenBits fixedLit fixedDist) =
      bytes.flatMap (fun b => symbolBits fixedLit b.toNat) := by
  simp [literalTokens, List.flatMap_map, tokenBits]

/-- A single block that expands to `src` and ends with `oCountAfter` buffered bits meets the
compressor's rules: either fixed codes of valid tokens expanding to `src`, or a stored block of
`src` that ends on a byte boundary. This is proof-only evidence. -/
def BlockValid (src : List UInt8) (oCountAfter : Nat) : Written → Prop
  | .fixed tokens => Valid [] tokens ∧ expand [] tokens = src
  | .stored pad data => data = src ∧ pad < 8 ∧ data.length < 65536 ∧ oCountAfter = 0

/-- Stored-block side conditions inside `BodyOk`: data matches `chunk`, padding and length are in
range, and the block ends on a byte boundary. This is proof-only evidence. -/
structure StoredStepOk (count pad : Nat) (data chunk : List UInt8) : Prop where
  /-- stored bytes match the chunk -/
  dataEq : data = chunk
  /-- padding is under one byte -/
  padLt : pad < 8
  /-- payload fits in 16 bits -/
  lenLt : data.length < 65536
  /-- bit offset reaches a byte boundary after the block -/
  aligned : (count + (Written.stored pad data |>.bits false).length) % 8 = 0

/-- A run of blocks that starts at bit offset `count` modulo 8, expands to `out`, and keeps every
block valid with every stored block ending on a byte boundary. This is proof-only evidence. -/
def BodyOk (count : Nat) : List Written → List UInt8 → Prop
  | [], out => out = []
  | b :: rest, out =>
    ∃ chunk tail,
      out = chunk ++ tail ∧
        match b with
        | .fixed tokens =>
          Valid [] tokens ∧
            expand [] tokens = chunk ∧ BodyOk ((count + (b.bits false).length) % 8) rest tail
        | .stored pad data => StoredStepOk count pad data chunk ∧ BodyOk 0 rest tail

/-- Appending one valid block extends `BodyOk` by the bytes it expands to. -/
theorem BodyOk.append {count : Nat} {body : List Written} {out chunk : List UInt8} {b : Written}
    (hb : BodyOk count body out)
    (hvalid :
      BlockValid chunk
        ((count + (body.flatMap (Written.bits false)).length + (b.bits false).length) % 8) b) :
    BodyOk count (body ++ [b]) (out ++ chunk) := by
  induction body generalizing count out with
  | nil =>
    cases hb
    simp only [List.nil_append, List.flatMap_nil, List.length_nil, Nat.add_zero] at hvalid ⊢
    refine ⟨chunk, [], by simp, ?_⟩
    cases b with
    | fixed tokens => exact ⟨hvalid.1, hvalid.2, rfl⟩
    | stored pad data =>
      obtain ⟨h1, h2, hrest⟩ := hvalid
      obtain ⟨h3, h4⟩ := hrest
      exact ⟨⟨h1, h2, h3, h4⟩, rfl⟩
  | cons b₀ rest ih =>
    obtain ⟨chunk₀, tail₀, hcons⟩ := hb
    obtain ⟨rfl, h₀⟩ := hcons
    rw [List.cons_append, List.append_assoc]
    refine ⟨chunk₀, tail₀ ++ chunk, rfl, ?_⟩
    cases b₀ with
    | fixed tokens =>
      obtain ⟨hv, hexp, hrest⟩ := h₀
      refine ⟨hv, hexp, ih hrest ?_⟩
      simp only [List.flatMap_cons, List.length_append] at hvalid
      have hmod :
        ((count + (Written.fixed tokens |>.bits false).length) % 8 +
              (rest.flatMap (Written.bits false)).length +
              (b.bits false).length) %
            8 =
          (count +
              ((Written.fixed tokens |>.bits false).length +
                (rest.flatMap (Written.bits false)).length) +
              (b.bits false).length) %
            8 := by
        omega
      rwa [hmod]
    | stored pad data =>
      obtain ⟨hs, hrest⟩ := h₀
      refine ⟨hs, ih hrest ?_⟩
      simp only [List.flatMap_cons, List.length_append] at hvalid
      have haligned := hs.aligned
      have hmod :
        (0 + (rest.flatMap (Written.bits false)).length + (b.bits false).length) % 8 =
          (count +
              ((Written.stored pad data |>.bits false).length +
                (rest.flatMap (Written.bits false)).length) +
              (b.bits false).length) %
            8 := by
        omega
      rwa [hmod]

/-- A `BodyOk` run completed to a byte boundary by an empty final fixed block satisfies
`StreamOk`. -/
theorem BodyOk.toStreamOk (rest : List Bool) :
    ∀ (out tail : List UInt8) (count : Nat) (body : List Written),
      BodyOk count body tail →
        (count + (streamBits body (.fixed []) ++ rest).length) % 8 = 0 →
        StreamOk out rest body (.fixed []) := by
  intro out tail count body
  induction body generalizing out tail count with
  | nil =>
    intro _ _
    simp [StreamOk, Written.Ok, Valid]
  | cons b body ih =>
    intro hb halign
    obtain ⟨chunk, tail', hcons⟩ := hb
    obtain ⟨-, h₀⟩ := hcons
    simp only [streamBits, List.flatMap_cons, List.append_assoc, List.length_append] at halign
    cases b with
    | fixed tokens =>
      obtain ⟨hv, -, hrest⟩ := h₀
      refine ⟨?_, ih (Written.expand out (.fixed tokens)) tail' _ hrest ?_⟩
      · simpa [Written.Ok] using Valid.prepend out [] tokens hv
      · simp only [streamBits, List.length_append]
        omega
    | stored pad data =>
      obtain ⟨hs, hrest⟩ := h₀
      have hmod := hs.aligned
      refine ⟨⟨hs.padLt, hs.lenLt, ?_⟩, ih (Written.expand out (.stored pad data)) tail' 0 hrest ?_⟩
      · simp only [streamBits, List.length_append] at halign ⊢
        omega
      · simp only [streamBits, List.length_append] at halign ⊢
        omega

/-- Folding `Written.expand` over a `BodyOk` run appends its expanded bytes. -/
theorem foldl_expand_of_BodyOk (init : List UInt8) :
    ∀ (count : Nat) (body : List Written) (out : List UInt8),
      BodyOk count body out → body.foldl Written.expand init = init ++ out := by
  intro count body
  induction body generalizing init count with
  | nil =>
    intro out hb
    cases hb
    simp
  | cons b rest ih =>
    intro out hb
    obtain ⟨chunk, tail, hcons⟩ := hb
    obtain ⟨rfl, h₀⟩ := hcons
    cases b with
    | fixed tokens =>
      obtain ⟨hv, hexp, hrest⟩ := h₀
      have hexp' : Written.expand init (.fixed tokens) = init ++ chunk := by
        simpa [Written.expand, hexp] using expand_prepend init [] tokens hv
      rw [List.foldl_cons, hexp', ih (init ++ chunk) _ tail hrest, List.append_assoc]
    | stored pad data =>
      obtain ⟨hs, hrest⟩ := h₀
      have hexp' : Written.expand init (.stored pad data) = init ++ chunk := by
        simp [Written.expand, hs.dataEq]
      rw [List.foldl_cons, hexp', ih (init ++ chunk) 0 tail hrest, List.append_assoc]

/-- `streamExpand` over a `BodyOk` run ended by an empty fixed block gives the expanded bytes. -/
theorem streamExpand_of_BodyOk {count : Nat} {body : List Written} {out : List UInt8}
    (hb : BodyOk count body out) : streamExpand [] body (.fixed []) = out := by
  simp [streamExpand, Written.expand, expand, foldl_expand_of_BodyOk [] count body out hb]

end Millipede.Examples.Deflate.Spec
