module

public import Millipede.Examples.Gzip.Huffman

/-!
# Facts for the inflate correctness proof

This module collects pure lemmas connecting `BitBuf`, `Huffman`, `WindowMatches`, and
`Deflate.Spec`, together with the abstract `Phase` machine used to specify `Inflate.inflate`.
-/

@[expose] public section

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-! ## Bit streams and `BitBuf` -/

/-- `BitBuf.toBits v n` is the list of the lowest `n` bits of `v`. -/
public theorem toBits_eq_map_testBit (v : Nat) :
    ∀ n, BitBuf.toBits v n = (List.range n).map fun i => v.testBit i
  | 0 => rfl
  | n + 1 => by
    simp only [BitBuf.toBits, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [Nat.testBit_zero]
      rfl
    · rw [toBits_eq_map_testBit (v / 2) n]
      refine List.map_congr_left fun i _ => ?_
      simp [Nat.testBit_succ]

/-- `BitBuf.bytesBits` agrees with `Spec.bitsOf`. -/
public theorem bytesBits_eq_bitsOf (bytes : List UInt8) :
    BitBuf.bytesBits bytes = Spec.bitsOf bytes := by
  simp only [BitBuf.bytesBits, Spec.bitsOf]
  congr 1
  funext b
  exact toBits_eq_map_testBit b.toNat 8

public theorem bytesBits_cons (b : UInt8) (bs : List UInt8) :
    BitBuf.bytesBits (b :: bs) = BitBuf.toBits b.toNat 8 ++ BitBuf.bytesBits bs :=
  rfl

public theorem bytesBits_append (xs ys : List UInt8) :
    BitBuf.bytesBits (xs ++ ys) = BitBuf.bytesBits xs ++ BitBuf.bytesBits ys := by
  simp [BitBuf.bytesBits]

/-- A reader window and bit buffer positioned on a byte slice `d`. This is data. -/
public structure BitPos (d : Slice UInt8) where
  /-- lower bound of the reader window -/
  lo : Nat
  /-- upper bound of the reader window -/
  hi : Nat
  /-- the reader window -/
  win : Window lo hi
  /-- the bit buffer -/
  buf : BitBuf

/-- The remaining bit stream starting at `pos`. -/
public abbrev BitPos.stream {d : Slice UInt8} (pos : BitPos d) : List Bool :=
  BitBuf.stream (Window.rest d pos.win) pos.buf

/-- Wrap a window and bit buffer on slice `d` as a `BitPos`. -/
public abbrev BitPos.of (d : Slice UInt8) {lo hi : Nat} (win : Window lo hi) (buf : BitBuf) :
    BitPos d :=
  ⟨lo, hi, win, buf⟩

/-- Number of bits left in the stream modulo 8 equals `b.count % 8`. -/
public theorem length_stream_mod8 (bytes : List UInt8) (b : BitBuf) :
    (BitBuf.stream bytes b).length % 8 = b.count.toNat % 8 := by
  rw [BitBuf.length_stream]
  omega

/-- `BitBuf.align` matches `Spec.align` on the combined bit stream. -/
public theorem stream_align {bytes : List UInt8} {b b' : BitBuf} (hwf : b.Wf)
    (hal : BitBuf.Aligned b b') : BitBuf.stream bytes b' = Spec.align (BitBuf.stream bytes b) := by
  rw [Spec.align, length_stream_mod8]
  have hb := hal.bits hwf
  simp only [BitBuf.stream, hb]
  rw [List.drop_append_of_le_length]
  rw [BitBuf.length_toBits]
  exact Nat.mod_le _ _

/-! ## `Spec.readBits`, `Spec.readExtra`, and `Spec.readBytes` -/

public theorem readBits_eq_none_iff :
    ∀ (n : Nat) (bits : List Bool), Spec.readBits n bits = none ↔ bits.length < n
  | 0, _ => by simp [Spec.readBits]
  | _ + 1, [] => by simp [Spec.readBits]
  | n + 1, b :: bits => by
    simp only [Spec.readBits, Option.map_eq_none_iff]
    simp [readBits_eq_none_iff n bits]

public theorem readBits_rest_length :
    ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken Nat},
      Spec.readBits n bits = some r → r.rest.length + n = bits.length
  | 0, bits, r, h => by
    simp [Spec.readBits] at h
    cases h
    rfl
  | _ + 1, [], _, h => by simp [Spec.readBits] at h
  | n + 1, b :: bits, r, h => by
    simp only [Spec.readBits, Option.map_eq_some_iff] at h
    rcases h with ⟨t, ht, hreq⟩
    have ih := readBits_rest_length n bits ht
    cases hreq
    simp
    omega

public theorem readBits_value_lt :
    ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken Nat},
      Spec.readBits n bits = some r → r.value < 2 ^ n
  | 0, _, _, h => by
    simp [Spec.readBits] at h
    cases h
    simp
  | _ + 1, [], _, h => by simp [Spec.readBits] at h
  | n + 1, b :: bits, r, h => by
    simp only [Spec.readBits, Option.map_eq_some_iff] at h
    rcases h with ⟨t, ht, hreq⟩
    have ih := readBits_value_lt n bits ht
    cases hreq
    rw [Nat.pow_succ, Nat.mul_comm]
    cases b <;> simp <;> omega

public theorem readBits_of_toBits :
    ∀ (n : Nat) (bits : List Bool) (v : Nat),
      n ≤ bits.length →
        v < 2 ^ n → BitBuf.toBits v n = bits.take n → Spec.readBits n bits = some ⟨v, bits.drop n⟩
  | 0, _, v, _, hv, _ => by
    have : v = 0 := by omega
    subst this
    simp [Spec.readBits]
  | _ + 1, [], _, hle, _, _ => by simp at hle
  | n + 1, b :: bits, v, hle, hv, hbits => by
    simp only [BitBuf.toBits, List.take_succ_cons, List.cons.injEq] at hbits
    have hdiv : v / 2 < 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm] at hv
      omega
    have ih :=
      readBits_of_toBits n bits (v / 2)
        (by
          simp at hle
          omega)
        hdiv hbits.2
    simp only [Spec.readBits, ih, Option.map_some, List.drop_succ_cons]
    have hb : b.toNat = v % 2 := by
      rw [← hbits.1]
      cases h : decide (v % 2 = 1) <;> simp_all <;> omega
    congr 2
    omega

public theorem readExtra_of_short {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {base extra : Nat} (hlt : (BitBuf.stream (Window.rest d c) b).length < extra) :
    Spec.readExtra base extra (BitBuf.stream (Window.rest d c) b) = none := by
  simp only [Spec.readExtra, (readBits_eq_none_iff extra _).mpr hlt, Option.map_none]

public theorem readExtra_rest_length {base extra : Nat} {bits : List Bool} {r : Spec.Taken Nat}
    (h : Spec.readExtra base extra bits = some r) : r.rest.length + extra = bits.length := by
  simp only [Spec.readExtra, Option.map_eq_some_iff] at h
  rcases h with ⟨t, ht, hreq⟩
  have h1 := readBits_rest_length extra bits ht
  cases hreq
  exact h1

public theorem readExtra_eq_none_iff {base extra : Nat} {bits : List Bool} :
    Spec.readExtra base extra bits = none ↔ bits.length < extra := by
  simp only [Spec.readExtra, Option.map_eq_none_iff, readBits_eq_none_iff]

public theorem readBytes_add :
    ∀ (m n : Nat) (bits : List Bool),
      Spec.readBytes (m + n) bits = do
        let a ← Spec.readBytes m bits
        let b ← Spec.readBytes n a.rest
        some ⟨a.value ++ b.value, b.rest⟩
  | 0, n, bits => by
    simp only [Nat.zero_add, Spec.readBytes, Option.bind_eq_bind, Option.bind_some]
    cases Spec.readBytes n bits <;> rfl
  | m + 1, n, bits => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [Spec.readBytes, Option.bind_eq_bind]
    cases h : Spec.readBits 8 bits with
    | none => simp
    | some b =>
      simp only [Option.bind_some]
      rw [readBytes_add m n b.rest]
      cases Spec.readBytes m b.rest with
      | none => simp only [Option.bind_eq_bind, Option.bind_none]
      | some a =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_assoc]
        cases Spec.readBytes n a.rest with
        | none => simp only [Option.bind_none]
        | some b => simp only [Option.bind_some, List.cons_append]

public theorem readBytes_of_bytes {n : Nat} {xs : List UInt8} (hle : n ≤ xs.length) :
    Spec.readBytes n (BitBuf.bytesBits xs) = some ⟨xs.take n, BitBuf.bytesBits (xs.drop n)⟩ := by
  induction n generalizing xs with
  | zero => simp [Spec.readBytes]
  | succ n ih =>
    cases xs with
    | nil => simp at hle
    | cons x xs' =>
      rw [bytesBits_cons]
      have h8 : 8 ≤ (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').length := by simp
      have htake :
        (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').take 8 = BitBuf.toBits x.toNat 8 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop :
        (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').drop 8 = BitBuf.bytesBits xs' := by
        rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
        simp
      have hbits :
        Spec.readBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs') =
          some ⟨x.toNat, BitBuf.bytesBits xs'⟩ := by
        simpa [hdrop] using
          readBits_of_toBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs') x.toNat h8
            x.toNat_lt htake
      simp [Spec.readBytes, hbits,
        ih
            (by
              simp at hle
              omega)]

public theorem readBytes_of_empty {n : Nat} (hn : 0 < n) : Spec.readBytes n [] = none := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Spec.readBytes, Spec.readBits]

public theorem readBytes_bytesBits_eq_none :
    ∀ (n : Nat) (xs : List UInt8), xs.length < n → Spec.readBytes n (BitBuf.bytesBits xs) = none
  | 0, _, h => by omega
  | _ + 1, [], _ => by simp [BitBuf.bytesBits, Spec.readBytes, Spec.readBits]
  | n + 1, x :: xs, h => by
    rw [bytesBits_cons]
    have h8 : 8 ≤ (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).length := by simp
    have htake :
      (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).take 8 = BitBuf.toBits x.toNat 8 := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).drop 8 = BitBuf.bytesBits xs := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
      simp
    have hbits :
      Spec.readBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs) =
        some ⟨x.toNat, BitBuf.bytesBits xs⟩ := by
      simpa [hdrop] using readBits_of_toBits 8 _ x.toNat h8 x.toNat_lt htake
    simp [Spec.readBytes, hbits,
      readBytes_bytesBits_eq_none n xs
          (by
            simp at h
            omega)]

public theorem readBytes_of_empty_count_zero {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {n : Nat} (hc : b.count.toNat = 0) (hle : n ≤ (Window.rest d c).length) :
    Spec.readBytes n (BitBuf.stream (Window.rest d c) b) =
      some ⟨(Window.rest d c).take n, BitBuf.stream ((Window.rest d c).drop n) b⟩ := by
  have hb0 : BitBuf.toBits b.bits.toNat b.count.toNat = [] := by
    rw [hc]
    rfl
  simp only [BitBuf.stream, hb0, List.nil_append]
  exact readBytes_of_bytes hle

public theorem readBytes_short_count_zero {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {n : Nat} (hc : b.count.toNat = 0) (hlt : (Window.rest d c).length < n) :
    Spec.readBytes n (BitBuf.stream (Window.rest d c) b) = none := by
  have hb0 : BitBuf.toBits b.bits.toNat b.count.toNat = [] := by
    rw [hc]
    rfl
  simp only [BitBuf.stream, hb0, List.nil_append]
  exact readBytes_bytesBits_eq_none n _ hlt

public theorem readBytes_rest_length :
    ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken (List UInt8)},
      Spec.readBytes n bits = some r → r.rest.length + 8 * n = bits.length
  | 0, _, _, h => by
    simp [Spec.readBytes] at h
    cases h
    simp
  | n + 1, bits, r, h => by
    simp only [Spec.readBytes, Option.bind_eq_bind] at h
    cases h1 : Spec.readBits 8 bits with
    | none => simp [h1] at h
    | some b =>
      rw [h1, Option.bind_some] at h
      cases h2 : Spec.readBytes n b.rest with
      | none => simp [h2] at h
      | some more =>
        rw [h2, Option.bind_some] at h
        obtain ⟨rfl⟩ := h
        have hb := readBits_rest_length 8 bits h1
        have hm := readBytes_rest_length n b.rest h2
        dsimp only
        omega

/-! ## `Spec.readList`, `Spec.readLengths`, `Spec.codes`, `Spec.blocks` -/

public theorem readList_add (w : Nat) :
    ∀ (m n : Nat) (bits : List Bool),
      Spec.readList w (m + n) bits = do
        let a ← Spec.readList w m bits
        let b ← Spec.readList w n a.rest
        some ⟨a.value ++ b.value, b.rest⟩
  | 0, n, bits => by
    simp only [Nat.zero_add, Spec.readList, Option.bind_eq_bind, Option.bind_some]
    cases Spec.readList w n bits <;> rfl
  | m + 1, n, bits => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [Spec.readList, Option.bind_eq_bind]
    cases h : Spec.readBits w bits with
    | none => simp
    | some x =>
      simp only [Option.bind_some]
      rw [readList_add w m n x.rest]
      cases Spec.readList w m x.rest with
      | none => simp only [Option.bind_eq_bind, Option.bind_none]
      | some a =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_assoc]
        cases Spec.readList w n a.rest with
        | none => simp only [Option.bind_none]
        | some b => simp only [Option.bind_some, List.cons_append]

public theorem readList_one (w : Nat) (bits : List Bool) :
    Spec.readList w 1 bits = (Spec.readBits w bits).map fun x => ⟨[x.value], x.rest⟩ := by
  simp only [Spec.readList, Option.bind_eq_bind]
  cases Spec.readBits w bits <;> rfl

public theorem readList_length (w : Nat) :
    ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken (List Nat)},
      Spec.readList w n bits = some r → r.value.length = n ∧ r.rest.length + w * n = bits.length
  | 0, _, _, h => by
    simp [Spec.readList] at h
    cases h
    simp
  | n + 1, bits, r, h => by
    simp only [Spec.readList, Option.bind_eq_bind] at h
    cases h1 : Spec.readBits w bits with
    | none => simp [h1] at h
    | some x =>
      rw [h1, Option.bind_some] at h
      cases h2 : Spec.readList w n x.rest with
      | none => simp [h2] at h
      | some more =>
        rw [h2, Option.bind_some] at h
        obtain ⟨rfl⟩ := h
        have hx := readBits_rest_length w bits h1
        have hm := readList_length w n x.rest h2
        refine ⟨by simp [hm.1], ?_⟩
        dsimp only
        rw [Nat.mul_add]
        omega

public theorem readLengths_fuel_mono (cl : List Nat) (total : Nat) :
    ∀ {fuel₁ fuel₂ : Nat} {acc : List Nat} {bits : List Bool},
      bits.length + 1 ≤ fuel₁ →
        fuel₁ ≤ fuel₂ →
        Spec.readLengths cl total fuel₁ acc bits = Spec.readLengths cl total fuel₂ acc bits
  | 0, _, _, _, h1, _ => by omega
  | fuel₁ + 1, fuel₂, acc, bits, h1, hle => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
    simp only [Spec.readLengths]
    split
    · rfl
    · cases hdec : Spec.decodeSymbol cl bits with
      | none => rfl
      | some sym =>
        have hpos := decodeFrom_pos_len cl 15 0 0 bits sym hdec
        have h1' : sym.rest.length + 1 ≤ fuel₁ := by omega
        have hle' : fuel₁ ≤ f₂ := by omega
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        · exact readLengths_fuel_mono cl total h1' hle'
        · split
          · cases acc.getLast? with
            | none => rfl
            | some prev =>
              simp only [Option.bind_some]
              cases hre : Spec.readExtra 3 2 sym.rest with
              | none => rfl
              | some r =>
                have hr := readExtra_rest_length hre
                simp only [Option.bind_some]
                exact readLengths_fuel_mono cl total (by omega) hle'
          · split
            · cases hre : Spec.readExtra 3 3 sym.rest with
              | none => rfl
              | some r =>
                have hr := readExtra_rest_length hre
                simp only [Option.bind_some]
                exact readLengths_fuel_mono cl total (by omega) hle'
            · split
              · cases hre : Spec.readExtra 11 7 sym.rest with
                | none => rfl
                | some r =>
                  have hr := readExtra_rest_length hre
                  simp only [Option.bind_some]
                  exact readLengths_fuel_mono cl total (by omega) hle'
              · rfl

public theorem codes_fuel_mono (litLens distLens : List Nat) :
    ∀ {fuel₁ fuel₂ : Nat} {bits : List Bool} {out : List UInt8},
      bits.length + 1 ≤ fuel₁ →
        fuel₁ ≤ fuel₂ →
        Spec.codes litLens distLens fuel₁ bits out = Spec.codes litLens distLens fuel₂ bits out
  | 0, _, _, _, h1, _ => by omega
  | fuel₁ + 1, fuel₂, bits, out, h1, hle => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
    conv =>
      lhs
      rw [Spec.codes.eq_2]
    conv =>
      rhs
      rw [Spec.codes.eq_2]
    cases hdec : Spec.decodeSymbol litLens bits with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some sym =>
      have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hdec
      have h1' : sym.rest.length + 1 ≤ fuel₁ := by omega
      have hle' : fuel₁ ≤ f₂ := by omega
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · exact codes_fuel_mono litLens distLens h1' hle'
      · split
        · rfl
        · split
          · cases hre1 :
              Spec.readExtra (Spec.lengthBase.getD (sym.value - 257) 0)
                (Spec.lengthExtra.getD (sym.value - 257) 0) sym.rest with
            | none => rfl
            | some len =>
              have hrl := readExtra_rest_length hre1
              simp only [Option.bind_some]
              cases hdec2 : Spec.decodeSymbol distLens len.rest with
              | none => rfl
              | some dsym =>
                have hpos2 := decodeFrom_pos_len distLens 15 0 0 len.rest dsym hdec2
                simp only [Option.bind_some]
                split
                · cases hre2 :
                    Spec.readExtra (Spec.distBase.getD dsym.value 0)
                      (Spec.distExtra.getD dsym.value 0) dsym.rest with
                  | none => rfl
                  | some dist =>
                    have hrd := readExtra_rest_length hre2
                    simp only [Option.bind_some]
                    split
                    · exact codes_fuel_mono litLens distLens (by omega) hle'
                    · rfl
                · rfl
          · rfl

public theorem readBits_append :
    ∀ (n : Nat) {bits more : List Bool} {r : Spec.Taken Nat},
      Spec.readBits n bits = some r →
        Spec.readBits n (bits ++ more) = some ⟨r.value, r.rest ++ more⟩
  | 0, _, more, r, h => by
    simp only [Spec.readBits, Option.some.injEq] at h ⊢
    cases h
    rfl
  | _ + 1, [], _, _, h => by simp [Spec.readBits] at h
  | n + 1, b :: bits, more, r, h => by
    simp only [Spec.readBits, List.cons_append, Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨t, ht, hreq⟩
    have ih := readBits_append n ht (more := more)
    cases hreq
    exact ⟨⟨t.value, t.rest ++ more⟩, ih, rfl⟩

public theorem readExtra_append {base extra : Nat} {bits more : List Bool} {r : Spec.Taken Nat}
    (h : Spec.readExtra base extra bits = some r) :
    Spec.readExtra base extra (bits ++ more) = some ⟨r.value, r.rest ++ more⟩ := by
  simp only [Spec.readExtra, Option.map_eq_some_iff] at h ⊢
  rcases h with ⟨t, ht, hreq⟩
  cases hreq
  exact ⟨⟨t.value, t.rest ++ more⟩, readBits_append extra ht, rfl⟩

public theorem readBytes_append :
    ∀ (n : Nat) {bits more : List Bool} {r : Spec.Taken (List UInt8)},
      Spec.readBytes n bits = some r →
        Spec.readBytes n (bits ++ more) = some ⟨r.value, r.rest ++ more⟩
  | 0, _, _, _, h => by
    simp only [Spec.readBytes, Option.some.injEq] at h ⊢
    cases h
    rfl
  | n + 1, bits, more, r, h => by
    simp only [Spec.readBytes, Option.bind_eq_bind] at h ⊢
    cases hb : Spec.readBits 8 bits with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.bind_some] at h
      cases hm : Spec.readBytes n b.rest with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, Option.bind_some, Option.some.injEq] at h
        cases h
        rw [readBits_append 8 hb, Option.bind_some, readBytes_append n hm]
        rfl

public theorem align_append {bits more : List Bool} (hm : more.length % 8 = 0) :
    Spec.align (bits ++ more) = Spec.align bits ++ more := by
  simp only [Spec.align, List.length_append]
  have hmod : (bits.length + more.length) % 8 = bits.length % 8 := by omega
  rw [hmod, List.drop_append_of_le_length (Nat.le_trans (Nat.mod_le _ _) (Nat.le_refl _))]

public theorem decodeFrom_none_append (lens : List Nat) :
    ∀ (fuel len code : Nat) {bits : List Bool} (more : List Bool),
      fuel ≤ bits.length →
        Spec.decodeFrom lens fuel len code bits = none →
        Spec.decodeFrom lens fuel len code (bits ++ more) = none
  | 0, _, _, _, _, _, _ => by simp [Spec.decodeFrom]
  | _ + 1, _, _, [], _, hle, _ => by simp at hle
  | fuel + 1, len, code, b :: bits, more, hle, h => by
    rw [List.cons_append, Spec.decodeFrom.eq_3]
    rw [Spec.decodeFrom.eq_3] at h
    cases hs : Spec.symbolOf lens (len + 1) (2 * code + b.toNat) with
    | some sym => simp [hs] at h
    | none =>
      simp only [hs] at h ⊢
      exact
        decodeFrom_none_append lens fuel (len + 1) (2 * code + b.toNat) more
          (by
            simp at hle
            omega)
          h

public theorem decodeSymbol_append {lens : List Nat} {bits more : List Bool} {t : Spec.Taken Nat}
    (h : Spec.decodeSymbol lens bits = some t) :
    Spec.decodeSymbol lens (bits ++ more) = some ⟨t.value, t.rest ++ more⟩ := by
  obtain ⟨_, _, hdrop_app⟩ := decodeFrom_prefix lens 15 0 0 bits t h
  obtain ⟨hdrop, happ⟩ := hdrop_app
  have hsp : bits = bits.take (bits.length - t.rest.length) ++ t.rest := by
    calc
      bits = bits.take (bits.length - t.rest.length) ++ bits.drop (bits.length - t.rest.length) :=
        (List.take_append_drop _ _).symm
      _ = bits.take (bits.length - t.rest.length) ++ t.rest := by rw [← hdrop]
  have harg : bits ++ more = bits.take (bits.length - t.rest.length) ++ (t.rest ++ more) := by
    rw [← List.append_assoc, ← hsp]
  rw [Spec.decodeSymbol, harg]
  exact happ (t.rest ++ more)

private theorem decodeSymbol_len_bounds {lens : List Nat} {bits : List Bool} {t : Spec.Taken Nat}
    (h : Spec.decodeSymbol lens bits = some t) :
    bits.length - 15 ≤ t.rest.length ∧ t.rest.length < bits.length := by
  obtain ⟨_, hle, -⟩ := decodeFrom_prefix lens 15 0 0 bits t h
  have hpos := decodeFrom_pos_len lens 15 0 0 bits t h
  omega

public theorem decodeSymbol_none_append {lens : List Nat} {bits : List Bool} (more : List Bool)
    (hlen : 15 ≤ bits.length) (h : Spec.decodeSymbol lens bits = none) :
    Spec.decodeSymbol lens (bits ++ more) = none :=
  decodeFrom_none_append lens 15 0 0 more hlen h

public theorem readList_append (w : Nat) :
    ∀ (n : Nat) {bits more : List Bool} {r : Spec.Taken (List Nat)},
      Spec.readList w n bits = some r →
        Spec.readList w n (bits ++ more) = some ⟨r.value, r.rest ++ more⟩
  | 0, _, _, _, h => by
    simp only [Spec.readList, Option.some.injEq] at h ⊢
    cases h
    rfl
  | n + 1, bits, more, r, h => by
    simp only [Spec.readList, Option.bind_eq_bind] at h ⊢
    cases hx : Spec.readBits w bits with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.bind_some] at h
      cases hm : Spec.readList w n x.rest with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, Option.bind_some, Option.some.injEq] at h
        cases h
        rw [readBits_append w hx, Option.bind_some, readList_append w n hm]
        rfl

public theorem readLengths_append_some (cl : List Nat) (total : Nat) :
    ∀ (fuel : Nat) (acc : List Nat) {bits more : List Bool} {r : Spec.Taken (List Nat)},
      Spec.readLengths cl total fuel acc bits = some r →
        Spec.readLengths cl total (fuel + more.length) acc (bits ++ more) =
          some ⟨r.value, r.rest ++ more⟩
  | 0, _, _, _, _, h => by simp [Spec.readLengths] at h
  | fuel + 1, acc, bits, more, r, h => by
    rw [show fuel + 1 + more.length = (fuel + more.length) + 1 by omega, Spec.readLengths]
    rw [Spec.readLengths] at h
    split at h <;> rename_i hcmp
    · simp only [hcmp, ↓reduceIte]
      split at h <;> rename_i heq
      · cases h
        simp [heq]
      · cases h
    · simp only [hcmp, ↓reduceIte, Option.bind_eq_bind]
      simp only [Option.bind_eq_bind] at h
      cases hdec : Spec.decodeSymbol cl bits with
      | none => simp [hdec] at h
      | some sym =>
        simp only [hdec, Option.bind_some] at h
        rw [decodeSymbol_append hdec, Option.bind_some]
        split at h <;> rename_i h16
        · simp only [h16, ↓reduceIte]
          exact readLengths_append_some cl total fuel _ h
        · simp only [h16, ↓reduceIte]
          split at h <;> rename_i h16e
          · simp only [h16e, ↓reduceIte]
            cases hprev : acc.getLast? with
            | none => simp [hprev] at h
            | some prev =>
              simp only [hprev, Option.bind_some] at h ⊢
              cases hre : Spec.readExtra 3 2 sym.rest with
              | none => simp [hre] at h
              | some rx =>
                simp only [hre, Option.bind_some] at h
                rw [readExtra_append hre, Option.bind_some]
                exact readLengths_append_some cl total fuel _ h
          · simp only [h16e, ↓reduceIte]
            split at h <;> rename_i h17
            · simp only [h17, ↓reduceIte]
              cases hre : Spec.readExtra 3 3 sym.rest with
              | none => simp [hre] at h
              | some rx =>
                simp only [hre, Option.bind_some] at h
                rw [readExtra_append hre, Option.bind_some]
                exact readLengths_append_some cl total fuel _ h
            · simp only [h17, ↓reduceIte]
              split at h <;> rename_i h18
              · simp only [h18, ↓reduceIte]
                cases hre : Spec.readExtra 11 7 sym.rest with
                | none => simp [hre] at h
                | some rx =>
                  simp only [hre, Option.bind_some] at h
                  rw [readExtra_append hre, Option.bind_some]
                  exact readLengths_append_some cl total fuel _ h
              · simp at h

private theorem readExtra_value_ge {base extra : Nat} {bits : List Bool} {r : Spec.Taken Nat}
    (h : Spec.readExtra base extra bits = some r) : base ≤ r.value := by
  simp only [Spec.readExtra, Option.map_eq_some_iff] at h
  rcases h with ⟨t, _, rfl⟩
  dsimp only
  omega

/-- Bounds witnessing that a repeat step in `readLengths_none_aux` preserves `none`.
This is proof-only evidence. -/
private structure ReadLengthsRepeatBounds (total k base extra : Nat) (acc : List Nat)
    (bits symRest : List Bool) : Prop where
  /-- remaining count bounded by fuel `k + 1` -/
  kLe : total - acc.length ≤ k + 1
  /-- loop has not reached `total` yet -/
  accLt : acc.length < total
  /-- enough bits remain for any failure without extension -/
  bitsGe : 22 * (total - acc.length) + 22 ≤ bits.length
  /-- decoded symbol consumed at most 15 bits -/
  symLo : bits.length - 15 ≤ symRest.length
  /-- decoded symbol consumed at least 1 bit -/
  symLt : symRest.length < bits.length
  /-- repeat base is at least 3 -/
  baseGe : 3 ≤ base
  /-- extra bit count is at most 7 -/
  extraLe : extra ≤ 7

/-- Preconditions for `readLengths_none_aux`. This is proof-only evidence. -/
private structure ReadLengthsNonePre (cl : List Nat) (total k : Nat) (acc : List Nat)
    (bits : List Bool) : Prop where
  /-- remaining count bounded by fuel `k` -/
  kLe : total - acc.length ≤ k
  /-- enough bits remain for any failure without extension -/
  bitsGe : 22 * (total - acc.length) + 22 ≤ bits.length
  /-- `readLengths` fails on `bits` -/
  isNone : Spec.readLengths cl total (bits.length + 1) acc bits = none

private theorem readLengths_none_repeat {cl acc : List Nat} {total k base extra val : Nat}
    {bits symRest more : List Bool}
    (hrec :
      ∀ acc' (bits' : List Bool),
        ReadLengthsNonePre cl total k acc' bits' →
          Spec.readLengths cl total ((bits' ++ more).length + 1) acc' (bits' ++ more) = none)
    (hbounds : ReadLengthsRepeatBounds total k base extra acc bits symRest)
    (h :
      (Spec.readExtra base extra symRest >>= fun rx =>
          Spec.readLengths cl total bits.length (acc ++ List.replicate rx.value val) rx.rest) =
        none) :
    (Spec.readExtra base extra (symRest ++ more) >>= fun rx =>
        Spec.readLengths cl total (bits ++ more).length (acc ++ List.replicate rx.value val)
          rx.rest) =
      none := by
  have hkLe := hbounds.kLe
  have haccLt := hbounds.accLt
  have hbitsGe := hbounds.bitsGe
  have hsymLo := hbounds.symLo
  have hsymLt := hbounds.symLt
  have hbaseGe := hbounds.baseGe
  have hextraLe := hbounds.extraLe
  cases hre : Spec.readExtra base extra symRest with
  | none =>
    rw [readExtra_eq_none_iff] at hre
    omega
  | some rx =>
    have hrl := readExtra_rest_length hre
    have hvg := readExtra_value_ge hre
    simp only [hre, Option.bind_eq_bind, Option.bind_some] at h
    simp only [readExtra_append hre, Option.bind_eq_bind, Option.bind_some]
    have hm1 : rx.rest.length + 1 ≤ bits.length := by omega
    have hm2 : (rx.rest ++ more).length + 1 ≤ (bits ++ more).length := by
      simp only [List.length_append]
      omega
    rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm1] at h
    rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm2]
    exact
      hrec (acc ++ List.replicate rx.value val) rx.rest
        ⟨by
          simp only [List.length_append, List.length_replicate]
          omega, by
          simp only [List.length_append, List.length_replicate]
          omega, h⟩

private theorem readLengths_none_ge {cl total acc bits more} (hge : total ≤ acc.length)
    (h : Spec.readLengths cl total (bits.length + 1) acc bits = none) :
    Spec.readLengths cl total ((bits ++ more).length + 1) acc (bits ++ more) = none := by
  rw [Spec.readLengths] at h ⊢
  simp only [hge, ↓reduceIte] at h ⊢
  split at h <;> rename_i heq
  · cases h
  · simp [heq]

private theorem readLengths_none_aux {cl total acc bits more} (k : Nat)
    (hpre : ReadLengthsNonePre cl total k acc bits) :
    Spec.readLengths cl total ((bits ++ more).length + 1) acc (bits ++ more) = none := by
  induction k generalizing acc bits with
  | zero =>
    have := hpre.kLe
    exact readLengths_none_ge (by omega) hpre.isNone
  | succ k ih =>
    have hk := hpre.kLe
    have hlen := hpre.bitsGe
    have h := hpre.isNone
    by_cases hge : total ≤ acc.length
    · exact readLengths_none_ge hge h
    · rw [Spec.readLengths] at h ⊢
      simp only [hge, ↓reduceIte, Option.bind_eq_bind] at h ⊢
      cases hdec : Spec.decodeSymbol cl bits with
      | none => rw [decodeSymbol_none_append more (by omega) hdec, Option.bind_none]
      | some sym =>
        have hpos := decodeSymbol_len_bounds hdec
        simp only [hdec, Option.bind_some] at h
        rw [decodeSymbol_append hdec, Option.bind_some]
        have hrec := fun acc' bits' hp => ih (acc := acc') (bits := bits') hp
        split at h <;> rename_i h16
        · simp only [h16, ↓reduceIte] at h ⊢
          have hm2 : (sym.rest ++ more).length + 1 ≤ (bits ++ more).length := by
            simp only [List.length_append]
            omega
          rw [← readLengths_fuel_mono cl total (Nat.le_refl _) (by omega)] at h
          rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm2]
          exact hrec (acc ++ [sym.value]) sym.rest ⟨by grind, by grind, h⟩
        · simp only [h16, ↓reduceIte]
          split at h <;> rename_i h16e
          · simp only [h16e, ↓reduceIte] at h ⊢
            cases hprev : acc.getLast? with
            | none => simp [hprev] at h ⊢
            | some prev =>
              simp only [hprev, Option.bind_some] at h ⊢
              exact
                readLengths_none_repeat hrec
                  ⟨hk, Nat.lt_of_not_ge hge, hlen, hpos.1, hpos.2, by omega, by omega⟩ h
          · simp only [h16e, ↓reduceIte]
            split at h <;> rename_i h17
            · simp only [h17, ↓reduceIte] at h ⊢
              exact
                readLengths_none_repeat hrec
                  ⟨hk, Nat.lt_of_not_ge hge, hlen, hpos.1, hpos.2, by omega, by omega⟩ h
            · simp only [h17, ↓reduceIte]
              split at h <;> rename_i h18
              · simp only [h18, ↓reduceIte] at h ⊢
                exact
                  readLengths_none_repeat hrec
                    ⟨hk, Nat.lt_of_not_ge hge, hlen, hpos.1, hpos.2, by omega, by omega⟩ h
              · simp [h18] at h ⊢

public theorem dynamicHeader_append {bits more : List Bool} {r : Spec.Taken Spec.Codes}
    (h : Spec.dynamicHeader bits = some r) :
    Spec.dynamicHeader (bits ++ more) = some ⟨r.value, r.rest ++ more⟩ := by
  simp only [Spec.dynamicHeader, Option.bind_eq_bind] at h ⊢
  cases h1 : Spec.readExtra 257 5 bits with
  | none => simp [h1] at h
  | some hlit =>
    simp only [h1, Option.bind_some] at h
    cases h2 : Spec.readExtra 1 5 hlit.rest with
    | none => simp [h2] at h
    | some hdist =>
      simp only [h2, Option.bind_some] at h
      cases h3 : Spec.readExtra 4 4 hdist.rest with
      | none => simp [h3] at h
      | some hclen =>
        simp only [h3, Option.bind_some] at h
        cases h4 : Spec.readList 3 hclen.value hclen.rest with
        | none => simp [h4] at h
        | some listed =>
          simp only [h4, Option.bind_some] at h
          rw [readExtra_append h1, Option.bind_some, readExtra_append h2, Option.bind_some,
            readExtra_append h3, Option.bind_some, readList_append 3 hclen.value h4,
            Option.bind_some]
          split at h <;> rename_i hok
          · simp only [eq_true hok, ite_true]
            cases h5 :
              Spec.readLengths (Spec.codeLengthLengths listed.value) (hlit.value + hdist.value)
                (listed.rest.length + 1) [] listed.rest with
            | none => simp [h5] at h
            | some lens =>
              simp only [h5, Option.bind_some] at h
              have hlen_app :
                (listed.rest ++ more).length + 1 = (listed.rest.length + 1) + more.length := by
                simp only [List.length_append]
                omega
              rw [hlen_app,
                readLengths_append_some (Spec.codeLengthLengths listed.value)
                  (hlit.value + hdist.value) (listed.rest.length + 1) [] h5,
                Option.bind_some]
              split at h <;> rename_i hfin
              · cases h
                simp only [eq_true hfin, ite_true]
              · cases h
          · cases h

private theorem readExtra_upper {base extra : Nat} {bits : List Bool} {r : Spec.Taken Nat}
    (h : Spec.readExtra base extra bits = some r) : r.value < base + 2 ^ extra := by
  simp only [Spec.readExtra, Option.map_eq_some_iff] at h
  rcases h with ⟨t, ht, rfl⟩
  have := readBits_value_lt extra bits ht
  dsimp only
  omega

private theorem readList3_isSome_of_le :
    ∀ (m : Nat) (rest : List Bool), 3 * m ≤ rest.length → (Spec.readList 3 m rest).isSome = true
  | 0, _, _ => by simp [Spec.readList]
  | m + 1, rest, hm => by
    cases hrb : Spec.readBits 3 rest with
    | none =>
      rw [readBits_eq_none_iff] at hrb
      omega
    | some t =>
      have := readBits_rest_length 3 _ hrb
      have hih := readList3_isSome_of_le m t.rest (by omega)
      cases hprev : Spec.readList 3 m t.rest with
      | none => simp [hprev] at hih
      | some _ => simp [Spec.readList, hrb, hprev]

public theorem dynamicHeader_none_append {bits : List Bool} (more : List Bool)
    (hlen : 8189 ≤ bits.length) (h : Spec.dynamicHeader bits = none) :
    Spec.dynamicHeader (bits ++ more) = none := by
  simp only [Spec.dynamicHeader, Option.bind_eq_bind] at h ⊢
  cases h1 : Spec.readExtra 257 5 bits with
  | none => exact absurd (readExtra_eq_none_iff.mp h1) (by omega)
  | some hlit =>
    have hl1 := readExtra_rest_length h1
    simp only [h1, Option.bind_some] at h
    rw [readExtra_append h1, Option.bind_some]
    cases h2 : Spec.readExtra 1 5 hlit.rest with
    | none => exact absurd (readExtra_eq_none_iff.mp h2) (by omega)
    | some hdist =>
      have hl2 := readExtra_rest_length h2
      simp only [h2, Option.bind_some] at h
      rw [readExtra_append h2, Option.bind_some]
      cases h3 : Spec.readExtra 4 4 hdist.rest with
      | none => exact absurd (readExtra_eq_none_iff.mp h3) (by omega)
      | some hclen =>
        have hl3 := readExtra_rest_length h3
        have hu3 := readExtra_upper h3
        simp only [h3, Option.bind_some] at h
        rw [readExtra_append h3, Option.bind_some]
        cases h4 : Spec.readList 3 hclen.value hclen.rest with
        | none =>
          have htrue := readList3_isSome_of_le hclen.value hclen.rest (by omega)
          simp [h4] at htrue
        | some listed =>
          have hl4 := (readList_length 3 hclen.value hclen.rest h4).2
          simp only [h4, Option.bind_some] at h
          rw [readList_append 3 hclen.value h4, Option.bind_some]
          split at h <;> rename_i hok
          · simp only [eq_true hok, ite_true]
            cases h5 :
              Spec.readLengths (Spec.codeLengthLengths listed.value) (hlit.value + hdist.value)
                (listed.rest.length + 1) [] listed.rest with
            | none =>
              have hu1 := readExtra_upper h1
              have hu2 := readExtra_upper h2
              rw [readLengths_none_aux (more := more) (hlit.value + hdist.value)
                  ⟨by simp, by grind, h5⟩,
                Option.bind_none]
            | some lens =>
              simp only [h5, Option.bind_some] at h
              rw [show (listed.rest ++ more).length + 1 = (listed.rest.length + 1) + more.length by
                  simp [Nat.add_right_comm],
                readLengths_append_some _ _ (listed.rest.length + 1) [] h5, Option.bind_some]
              split at h <;> rename_i hfin
              · cases h
              · simp only [eq_false hfin, ite_false]
          · simp only [eq_false hok, ite_false]

/-! ## Arithmetic helpers -/

private theorem xor_div_two (a b : Nat) : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_xor]

private theorem xor_mod_two_eq_one_iff (a b : Nat) : (a ^^^ b) % 2 = 1 ↔ a % 2 + b % 2 = 1 := by
  have h0 : (a ^^^ b).testBit 0 = xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc | hc <;>
    simp_all <;>
    omega

public theorem xor_eq_all_ones_iff :
    ∀ (k a b : Nat), a < 2 ^ k → b < 2 ^ k → (a ^^^ b = 2 ^ k - 1 ↔ a + b = 2 ^ k - 1)
  | 0, a, b, ha, hb => by
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars
    simp
  | k + 1, a, b, ha, hb => by
    have ha2 : a / 2 < 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at ha
      omega
    have hb2 : b / 2 < 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hb
      omega
    have ih := xor_eq_all_ones_iff k (a / 2) (b / 2) ha2 hb2
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hpow]
    have h1 := xor_div_two a b
    have h2 := xor_mod_two_eq_one_iff a b
    have hma := Nat.mod_lt a (by decide : 0 < 2)
    have hmb := Nat.mod_lt b (by decide : 0 < 2)
    have hmc := Nat.mod_lt (a ^^^ b) (by decide : 0 < 2)
    constructor
    · intro hx
      have hdiv : (a ^^^ b) / 2 = 2 ^ k - 1 := by omega
      have hmod : (a ^^^ b) % 2 = 1 := by omega
      rw [h1] at hdiv
      have had := ih.mp hdiv
      have hmd := h2.mp hmod
      omega
    · intro hs
      have hmd : a % 2 + b % 2 = 1 := by omega
      have had : a / 2 + b / 2 = 2 ^ k - 1 := by omega
      have hxdiv : (a ^^^ b) / 2 = 2 ^ k - 1 := by
        rw [h1]
        exact ih.mpr had
      have hxmod : (a ^^^ b) % 2 = 1 := h2.mpr hmd
      omega

public theorem xor_eq_65535_iff {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    a ^^^ b = 65535 ↔ a + b = 65535 := by simpa using xor_eq_all_ones_iff 16 a b ha hb

/-! ## `Spec.copy` and `WindowMatches` -/

/-- A buffer window of `98304` bytes holds the active tail `win[0 ..< out]` of the full output
history `hist`. -/
public structure WindowMatches (hist : List UInt8) (out : Nat) (win : Arr UInt8 98304) : Prop where
  /-- `out` never exceeds the total history length -/
  leLen : out ≤ hist.length
  /-- either the entire history fits in the window, or at least `32768` bytes remain in it -/
  reach : out = hist.length ∨ 32768 ≤ out
  /-- `win[0 ..< out]` equals the last `out` bytes of `hist` -/
  bytes : win.toList.take out = hist.drop (hist.length - out)

public theorem WindowMatches.init (win : Arr UInt8 98304) : WindowMatches [] 0 win :=
  ⟨Nat.zero_le _, Or.inl rfl, by simp⟩

public theorem WindowMatches.dist_le_iff {hist : List UInt8} {out dist : Nat}
    {win : Arr UInt8 98304} (hw : WindowMatches hist out win) (hd : dist ≤ 32768) :
    dist ≤ out ↔ dist ≤ hist.length := by
  rcases hw.reach with h | h
  · rw [h]
  · have := hw.leLen
    omega

public theorem WindowMatches.get_back {hist : List UInt8} {out back : Nat} {win : Arr UInt8 98304}
    (hw : WindowMatches hist out win) (hb : 0 < back ∧ back ≤ out ∧ out ≤ 98304) :
    win[out - back]'(by omega) = hist.getD (hist.length - back) 0 := by
  obtain ⟨hpos, hbo, ho⟩ := hb
  have hlen := hw.leLen
  have hwin : win.toList.length = 98304 := by simp
  have h1 : (win.toList.take out)[out - back]? = win.toList[out - back]? := by
    rw [List.getElem?_take_of_lt (by omega)]
  have h2 : (hist.drop (hist.length - out))[out - back]? = hist[hist.length - back]? := by
    rw [List.getElem?_drop, show hist.length - out + (out - back) = hist.length - back by omega]
  have hget : win.toList[out - back]? = hist[hist.length - back]? := by rw [← h1, hw.bytes, h2]
  have hlt : hist.length - back < hist.length := by omega
  have hvec : win.toList[out - back]'(by omega) = win[out - back]'(by omega) := by simp
  have hopt :
    (some (win[out - back]'(by omega)) : Option UInt8) = some (hist[hist.length - back]'hlt) := by
    simpa [List.getElem?_eq_getElem (by omega : out - back < win.toList.length),
      List.getElem?_eq_getElem hlt, hvec] using hget
  have hval : win[out - back]'(by omega) = hist[hist.length - back]'hlt := Option.some.inj hopt
  rw [hval, List.getD, List.getElem?_eq_getElem hlt]
  rfl

private theorem take_succ_set {α : Type} :
    ∀ (l : List α) (i : Nat) (v : α), i < l.length → (l.set i v).take (i + 1) = l.take i ++ [v]
  | [], _, _, h => by simp at h
  | _ :: xs, 0, v, _ => by simp
  | x :: xs, i + 1, v, h => by
    simp only [List.set_cons_succ, List.take_succ_cons,
      take_succ_set xs i v
          (by
            simp at h
            omega),
      List.cons_append]

public theorem WindowMatches.push {hist : List UInt8} {out : Nat} {win : Arr UInt8 98304}
    (hw : WindowMatches hist out win) (ho : out < 98304) (v : UInt8) :
    WindowMatches (hist ++ [v]) (out + 1) (win.set out v ho) := by
  have hlen := hw.leLen
  refine
    ⟨by
      simp
      omega, ?_, ?_⟩
  · rcases hw.reach with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by omega)
  · rw [Vector.toList_set,
      take_succ_set win.toList out v
        (by
          simp
          omega),
      hw.bytes]
    simp only [List.length_append, List.length_singleton]
    rw [show hist.length + 1 - (out + 1) = hist.length - out by omega,
      List.drop_append_of_le_length (Nat.sub_le _ _)]

public theorem copy_add (dist : Nat) :
    ∀ (a b : Nat) (out : List UInt8),
      Spec.copy dist out (a + b) = Spec.copy dist (Spec.copy dist out a) b
  | 0, b, out => by simp [Spec.copy]
  | a + 1, b, out => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [Spec.copy]
    exact copy_add dist a b _

public theorem copy_succ_one (dist a : Nat) (out : List UInt8) :
    Spec.copy dist out (a + 1) =
      Spec.copy dist out a ++
        [(Spec.copy dist out a).getD ((Spec.copy dist out a).length - dist) 0] := by
  rw [copy_add dist a 1 out]
  rfl

public theorem copy_length (dist : Nat) :
    ∀ (count : Nat) (out : List UInt8), (Spec.copy dist out count).length = out.length + count
  | 0, out => by simp [Spec.copy]
  | count + 1, out => by
    simp only [Spec.copy, copy_length dist count]
    simp
    omega

public theorem WindowMatches.slide {hist : List UInt8} {out : Nat} {win win' : Arr UInt8 98304}
    (hw : WindowMatches hist out win) (ho : 32768 ≤ out ∧ out ≤ 98304)
    (hslide : ∀ (k : Nat) (hk : k < 32768), win'[k]'(by omega) = win[out - 32768 + k]'(by omega)) :
    WindowMatches hist 32768 win' := by
  obtain ⟨ho32, ho9⟩ := ho
  have hlen := hw.leLen
  refine ⟨by omega, Or.inr (Nat.le_refl _), ?_⟩
  have hwin : win.toList.length = 98304 := by simp
  have hwin' : win'.toList.length = 98304 := by simp
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < 32768
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
    have hk' : k < win'.toList.length := by omega
    rw [List.getElem?_eq_getElem hk', Vector.getElem_toList, hslide k hk]
    have h1 : (win.toList.take out)[out - 32768 + k]? = win.toList[out - 32768 + k]? := by
      rw [List.getElem?_take_of_lt (by omega)]
    have h2 :
      (hist.drop (hist.length - out))[out - 32768 + k]? = hist[hist.length - 32768 + k]? := by
      rw [List.getElem?_drop,
        show hist.length - out + (out - 32768 + k) = hist.length - 32768 + k by omega]
    have hget := congrArg (·[out - 32768 + k]?) hw.bytes
    rw [h1, h2] at hget
    simpa [List.getElem?_eq_getElem (by omega : out - 32768 + k < win.toList.length)] using hget
  · simp only [List.getElem?_take, hk, reduceIte]
    have hle : hist.length - (hist.length - 32768) ≤ k := by omega
    rw [List.getElem?_eq_none
        (by
          simp
          omega)]

public theorem WindowMatches.eq_hist {hist : List UInt8} {out : Nat} {win : Arr UInt8 98304}
    (hw : WindowMatches hist out win) (heq : out = hist.length) : win.toList.take out = hist := by
  simpa [heq] using hw.bytes

/-! ## Fuel bounds, lengths, and `blocks_fuel_mono` -/

public theorem align_length_le (bits : List Bool) : (Spec.align bits).length ≤ bits.length := by
  simp [Spec.align]

public theorem stored_rest_length {bits : List Bool} {out : List UInt8} {d : Spec.Decoded}
    (h : Spec.stored bits out = some d) : d.rest.length + 32 ≤ bits.length := by
  simp only [Spec.stored, Option.bind_eq_bind] at h
  cases h1 : Spec.readBits 16 (Spec.align bits) with
  | none => simp [h1] at h
  | some len =>
    rw [h1, Option.bind_some] at h
    cases h2 : Spec.readBits 16 len.rest with
    | none => simp [h2] at h
    | some nlen =>
      rw [h2, Option.bind_some] at h
      split at h
      · cases h3 : Spec.readBytes len.value nlen.rest with
        | none => simp [h3] at h
        | some data =>
          rw [h3, Option.bind_some] at h
          cases h
          have h1l := readBits_rest_length 16 (Spec.align bits) h1
          have h2l := readBits_rest_length 16 len.rest h2
          have h3l := readBytes_rest_length len.value nlen.rest h3
          have hal := align_length_le bits
          dsimp only
          omega
      · cases h

public theorem readLengths_rest_length (cl : List Nat) (total : Nat) :
    ∀ {fuel : Nat} {acc : List Nat} {bits : List Bool} {r : Spec.Taken (List Nat)},
      Spec.readLengths cl total fuel acc bits = some r →
        r.rest.length ≤ bits.length ∧ r.value.length = total
  | 0, _, _, _, h => by simp [Spec.readLengths] at h
  | fuel + 1, acc, bits, r, h => by
    rw [Spec.readLengths.eq_2] at h
    split at h
    · split at h
      · cases h
        exact ⟨Nat.le_refl _, ‹_›⟩
      · cases h
    · simp only [Option.bind_eq_bind] at h
      cases hdec : Spec.decodeSymbol cl bits with
      | none => simp [hdec] at h
      | some sym =>
        rw [hdec, Option.bind_some] at h
        have hpos := decodeFrom_pos_len cl 15 0 0 bits sym hdec
        split at h
        · have ih := readLengths_rest_length cl total h
          exact ⟨by omega, ih.2⟩
        · split at h
          · cases hlast : acc.getLast? with
            | none => simp [hlast] at h
            | some prev =>
              rw [hlast, Option.bind_some] at h
              cases hre : Spec.readExtra 3 2 sym.rest with
              | none => simp [hre] at h
              | some rep =>
                rw [hre, Option.bind_some] at h
                have hr := readExtra_rest_length hre
                have ih := readLengths_rest_length cl total h
                exact ⟨by omega, ih.2⟩
          · split at h
            · cases hre : Spec.readExtra 3 3 sym.rest with
              | none => simp [hre] at h
              | some rep =>
                rw [hre, Option.bind_some] at h
                have hr := readExtra_rest_length hre
                have ih := readLengths_rest_length cl total h
                exact ⟨by omega, ih.2⟩
            · split at h
              · cases hre : Spec.readExtra 11 7 sym.rest with
                | none => simp [hre] at h
                | some rep =>
                  rw [hre, Option.bind_some] at h
                  have hr := readExtra_rest_length hre
                  have ih := readLengths_rest_length cl total h
                  exact ⟨by omega, ih.2⟩
              · cases h

public theorem codes_rest_length (litLens distLens : List Nat) :
    ∀ {fuel : Nat} {bits : List Bool} {out : List UInt8} {d : Spec.Decoded},
      Spec.codes litLens distLens fuel bits out = some d → d.rest.length + 1 ≤ bits.length
  | 0, _, _, _, h => by simp [Spec.codes] at h
  | fuel + 1, bits, out, d, h => by
    rw [Spec.codes.eq_2] at h
    simp only [Option.bind_eq_bind] at h
    cases hdec : Spec.decodeSymbol litLens bits with
    | none => simp [hdec] at h
    | some sym =>
      rw [hdec, Option.bind_some] at h
      have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hdec
      split at h
      · have ih := codes_rest_length litLens distLens h
        omega
      · split at h
        · cases h
          exact hpos
        · split at h
          · simp only [List.getD_eq_getElem?_getD] at h
            cases hre1 :
              Spec.readExtra (Spec.lengthBase[sym.value - 257]?.getD 0)
                (Spec.lengthExtra[sym.value - 257]?.getD 0) sym.rest with
            | none => simp [hre1] at h
            | some len =>
              rw [hre1, Option.bind_some] at h
              have hrl :
                len.rest.length + Spec.lengthExtra.getD (sym.value - 257) 0 = sym.rest.length := by
                simpa [List.getD] using readExtra_rest_length hre1
              cases hdec2 : Spec.decodeSymbol distLens len.rest with
              | none => simp [hdec2] at h
              | some dsym =>
                rw [hdec2, Option.bind_some] at h
                have hpos2 := decodeFrom_pos_len distLens 15 0 0 len.rest dsym hdec2
                split at h
                · cases hre2 :
                    Spec.readExtra (Spec.distBase[dsym.value]?.getD 0)
                      (Spec.distExtra[dsym.value]?.getD 0) dsym.rest with
                  | none => simp [hre2] at h
                  | some dist =>
                    rw [hre2, Option.bind_some] at h
                    have hrd :
                      dist.rest.length + Spec.distExtra.getD dsym.value 0 = dsym.rest.length := by
                      simpa [List.getD] using readExtra_rest_length hre2
                    split at h
                    · have ih := codes_rest_length litLens distLens h
                      omega
                    · cases h
                · cases h
          · cases h

public theorem dynamicHeader_rest_length {bits : List Bool} {r : Spec.Taken Spec.Codes}
    (h : Spec.dynamicHeader bits = some r) : r.rest.length + 14 ≤ bits.length := by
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
          · cases h5 :
              Spec.readLengths (Spec.codeLengthLengths listed.value) (hlit.value + hdist.value)
                (listed.rest.length + 1) [] listed.rest with
            | none => simp [h5] at h
            | some lens =>
              rw [h5, Option.bind_some] at h
              split at h
              · cases h
                have l1 := readExtra_rest_length h1
                have l2 := readExtra_rest_length h2
                have l3 := readExtra_rest_length h3
                have l4 := (readList_length 3 hclen.value hclen.rest h4).2
                have l5 := (readLengths_rest_length _ _ h5).1
                dsimp only
                omega
              · cases h
          · cases h

public theorem block_rest_length {bits : List Bool} {out : List UInt8} {d : Spec.Decoded}
    (h : Spec.block bits out = some d) : d.rest.length + 3 ≤ bits.length := by
  simp only [Spec.block, Option.bind_eq_bind] at h
  cases hk : Spec.readBits 2 bits with
  | none => simp [hk] at h
  | some kind =>
    rw [hk, Option.bind_some] at h
    have hkl := readBits_rest_length 2 bits hk
    split at h
    · have hs := stored_rest_length h
      omega
    · split at h
      · have hc := codes_rest_length _ _ h
        omega
      · split at h
        · cases hd : Spec.dynamicHeader kind.rest with
          | none => simp [hd] at h
          | some k =>
            rw [hd, Option.bind_some] at h
            have hdl := dynamicHeader_rest_length hd
            have hc := codes_rest_length _ _ h
            omega
        · cases h

public theorem blocks_fuel_mono :
    ∀ {fuel₁ fuel₂ : Nat} {bits : List Bool} {out : List UInt8},
      bits.length + 1 ≤ fuel₁ →
        fuel₁ ≤ fuel₂ → Spec.blocks fuel₁ bits out = Spec.blocks fuel₂ bits out
  | 0, _, _, _, h1, _ => by omega
  | fuel₁ + 1, fuel₂, bits, out, h1, hle => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
    rw [Spec.blocks.eq_2, Spec.blocks.eq_2]
    simp only [Option.bind_eq_bind]
    cases hb : Spec.readBits 1 bits with
    | none => simp
    | some bfinal =>
      have hbf := readBits_rest_length 1 bits hb
      simp only [Option.bind_some]
      cases hblk : Spec.block bfinal.rest out with
      | none => simp
      | some d =>
        have hbl := block_rest_length hblk
        simp only [Option.bind_some]
        split
        · rfl
        · exact blocks_fuel_mono (by omega) (by omega)

public theorem inflate_eq_blocks (bits : List Bool) :
    Spec.inflate bits = Spec.blocks (bits.length + 1) bits [] :=
  rfl

/-! ## Code-length order and `lensOf` -/

public theorem lensOf_set_lt {lens : Arr UInt8 320} {start len idx : Nat} {v : UInt8}
    (hi : idx < 320) (hlt : idx < start) :
    lensOf (lens.set idx v hi) start len = lensOf lens start len := by
  simp only [lensOf]
  refine List.map_congr_left fun i _ => ?_
  by_cases hs : start + i < 320
  · simp only [hs, reduceDIte]
    have hget : (lens.set idx v hi)[start + i]'hs = lens[start + i]'hs := by
      have hset :
        (lens.set idx v hi).toList[start + i]'(by
              simp [Vector.toList_set]
              omega) =
          lens.toList[start + i]'(by
              simp
              omega) := by
        simp only [Vector.toList_set, List.getElem_set_ne (by omega : idx ≠ start + i)]
      simpa only [Vector.getElem_toList] using hset
    simp [hget]
  · simp [hs]

public theorem lensOf_set_ge {lens : Arr UInt8 320} {start len idx : Nat} {v : UInt8}
    (hi : idx < 320) (hge : start + min len 288 ≤ idx) :
    lensOf (lens.set idx v hi) start len = lensOf lens start len := by
  simp only [lensOf]
  refine List.map_congr_left fun i hi_mem => ?_
  have hlt : i < min len 288 := List.mem_range.mp hi_mem
  by_cases hs : start + i < 320
  · simp only [hs, reduceDIte]
    have hget : (lens.set idx v hi)[start + i]'hs = lens[start + i]'hs := by
      have hset :
        (lens.set idx v hi).toList[start + i]'(by
              simp [Vector.toList_set]
              omega) =
          lens.toList[start + i]'(by
              simp
              omega) := by
        simp only [Vector.toList_set, List.getElem_set_ne (by omega : idx ≠ start + i)]
      simpa only [Vector.getElem_toList] using hset
    simp [hget]
  · simp [hs]

public theorem lensOf_set_inside {lens : Arr UInt8 320} {start len k : Nat} {v : UInt8}
    (hi : start + k < 320) (hk : k < min len 288) (hv : v.toNat < 16) :
    lensOf (lens.set (start + k) v hi) start len = (lensOf lens start len).set k v.toNat := by
  refine List.ext_getElem ?_ ?_
  · simp [lensOf]
  · intro i hi1 _
    have hlt : i < min len 288 := by
      simp [lensOf] at hi1
      exact hi1
    simp only [lensOf, List.getElem_map, List.getElem_range]
    by_cases heq : i = k
    · subst heq
      simp [hi, hv, List.getElem_set_self, Vector.getElem_set_self]
    · by_cases hs : start + i < 320
      · have hget : (lens.set (start + k) v hi)[start + i]'hs = lens[start + i]'hs := by
          have hset :
            (lens.set (start + k) v hi).toList[start + i]'(by
                  simp [Vector.toList_set]
                  omega) =
              lens.toList[start + i]'(by
                  simp
                  omega) := by
            simp only [Vector.toList_set, List.getElem_set_ne (by omega : start + k ≠ start + i)]
          simpa only [Vector.getElem_toList] using hset
        simp [hs, List.getElem_set_ne (Ne.symm heq), hget]
      · simp [hs, List.getElem_set_ne (Ne.symm heq)]

public theorem lensOf_all_zero {lens : Arr UInt8 320} {start len : Nat}
    (hz : ∀ i < min len 288, ∀ (hs : start + i < 320), lens[start + i]'hs = 0) :
    lensOf lens start len = List.replicate (min len 288) 0 := by
  refine List.ext_getElem ?_ ?_
  · simp [lensOf]
  · intro i hi1 _
    have hlt : i < min len 288 := by
      simp [lensOf] at hi1
      exact hi1
    by_cases hs : start + i < 320
    · have hzi := hz i hlt hs
      simp [lensOf, hs, hzi]
    · simp [lensOf, hs]

private theorem idxOf_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : Nat} (hi : i < l.length), l.idxOf l[i] = i
  | [], _, _, hi => by simp at hi
  | _ :: _, _, 0, _ => by simp
  | x :: xs, hnd, i + 1, hi => by
    have hi' : i < xs.length := by
      simp at hi
      omega
    have hne : (x == xs[i]) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h
      apply (List.nodup_cons.mp hnd).1
      rw [h]
      exact List.getElem_mem hi'
    simp [List.idxOf_cons, hne, idxOf_getElem_of_nodup (List.nodup_cons.mp hnd).2 hi']

public theorem codeLengthOrder_length : Spec.codeLengthOrder.length = 19 := by decide

public theorem codeLengthOrder_lt : ∀ i < 19, Spec.codeLengthOrder.getD i 0 < 19 := by decide

public theorem codeLengthOrder_nodup : Spec.codeLengthOrder.Nodup := by decide

public theorem mem_codeLengthOrder : ∀ sym < 19, sym ∈ Spec.codeLengthOrder := by decide

public theorem codeLengthLengths_nil : Spec.codeLengthLengths [] = List.replicate 19 0 := by decide

public theorem codeLengthLengths_append (xs : List Nat) (v : Nat) (hx : xs.length < 19) :
    Spec.codeLengthLengths (xs ++ [v]) =
      (Spec.codeLengthLengths xs).set (Spec.codeLengthOrder.getD xs.length 0) v := by
  refine List.ext_getElem ?_ ?_
  · simp [Spec.codeLengthLengths]
  · intro sym h1 _
    have hsym : sym < 19 := by
      simp [Spec.codeLengthLengths] at h1
      exact h1
    simp only [Spec.codeLengthLengths, List.getElem_map, List.getElem_range]
    have hord_len : Spec.codeLengthOrder.length = 19 := codeLengthOrder_length
    have hord_lt : Spec.codeLengthOrder.getD xs.length 0 < 19 := codeLengthOrder_lt xs.length hx
    have hidx_lt : Spec.codeLengthOrder.idxOf sym < 19 := by
      rw [← hord_len]
      exact List.idxOf_lt_length_iff.mpr (mem_codeLengthOrder sym hsym)
    have hgetD_ord :
      Spec.codeLengthOrder.getD xs.length 0 = Spec.codeLengthOrder[xs.length]'(by omega) := by
      simp [List.getD,
        List.getElem?_eq_getElem (by omega : xs.length < Spec.codeLengthOrder.length)]
    by_cases heq : sym = Spec.codeLengthOrder.getD xs.length 0
    · subst sym
      have hidx :
        Spec.codeLengthOrder.idxOf (Spec.codeLengthOrder[xs.length]'(by omega)) = xs.length :=
        idxOf_getElem_of_nodup codeLengthOrder_nodup
          (by
            rw [hord_len]
            exact hx)
      simp only [List.getD,
        List.getElem?_eq_getElem
            (by
              rw [hord_len]
              exact hx),
        Option.getD_some, hidx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      have hne_idx : Spec.codeLengthOrder.idxOf sym ≠ xs.length := by
        intro hid
        have hmem : sym ∈ Spec.codeLengthOrder := mem_codeLengthOrder sym hsym
        have hgi : Spec.codeLengthOrder[xs.length]'(by omega) = sym := by
          have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
          simpa [hid] using this
        apply heq
        rw [hgetD_ord]
        exact hgi.symm
      rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
      · simp [List.getD, List.getElem?_append_left hlt]
      · simp [List.getD,
          List.getElem?_eq_none (by omega : xs.length ≤ Spec.codeLengthOrder.idxOf sym),
          List.getElem?_eq_none
              (by
                simp
                omega : (xs ++ [v]).length ≤ Spec.codeLengthOrder.idxOf sym)]

/-! ## Fixed Huffman trees and packed tables -/

private theorem all_replicate_le15 (n l : Nat) (hl : l ≤ 15) :
    (List.replicate n l).all (fun x => decide (x ≤ 15)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hl, ih]

private theorem kraft_replicate (n l : Nat) (hl : l ≠ 0) :
    (List.map (fun len => 2 ^ (15 - len))
          (List.filter (fun x => decide (x ≠ 0)) (List.replicate n l))).sum =
      n * 2 ^ (15 - l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.filter_cons]
    simp only [hl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
      ih]
    rw [Nat.succ_mul, Nat.add_comm]

public theorem fits_fixedLit : Spec.fits Spec.fixedLit = true := by
  rw [Spec.fits, Spec.fixedLit]
  simp only [List.all_append, List.filter_append, List.map_append, List.sum_append,
    all_replicate_le15 144 8 (by omega), all_replicate_le15 112 9 (by omega),
    all_replicate_le15 24 7 (by omega), all_replicate_le15 8 8 (by omega),
    kraft_replicate 144 8 (by omega), kraft_replicate 112 9 (by omega),
    kraft_replicate 24 7 (by omega), kraft_replicate 8 8 (by omega)]
  decide

public theorem fits_fixedDist30 : Spec.fits (List.replicate 30 5) = true := by
  rw [Spec.fits]
  simp only [all_replicate_le15 30 5 (by omega), kraft_replicate 30 5 (by omega)]
  decide

public theorem blCount_replicate5 (k n : Nat) (hk : 1 ≤ k) :
    Spec.blCount (List.replicate n 5) k = if k = 5 then n else 0 := by
  simp only [Spec.blCount, show k ≠ 0 by omega, reduceIte, List.count_replicate]
  by_cases h5 : k = 5
  · subst h5
    simp
  · have : (5 == k) = false := beq_false_of_ne (Ne.symm h5)
    simp [h5, this]

private theorem symbolsOf_replicate5 (n : Nat) :
    Spec.symbolsOf (List.replicate n 5) 5 = List.range n := by
  simp only [Spec.symbolsOf]
  have h1 :
    ∀ m,
      (List.range m).filter (fun s => (List.replicate n 5).getD s 0 == 5) =
        List.range (min m n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases hm : m < n
      · have hmin1 : min (m + 1) n = min m n + 1 := by omega
        have hmin2 : min m n = m := by omega
        simp [List.getD, hm, hmin1, hmin2, List.range_succ]
      · have hmin1 : min (m + 1) n = min m n := by omega
        have hnone : (List.replicate n 5)[m]? = none :=
          List.getElem?_eq_none
            (by
              simp
              omega)
        simp [List.getD, hnone, hmin1]
  simpa using h1 n

private theorem symbolsOf_replicate5_ne (n k : Nat) (hne : k ≠ 5) :
    Spec.symbolsOf (List.replicate n 5) k = [] := by
  simp only [Spec.symbolsOf, List.filter_eq_nil_iff, List.mem_range, List.length_replicate]
  intro s hs
  simp [List.getD, hs, show (5 == k) = false from beq_false_of_ne (Ne.symm hne)]

private theorem nextCode_replicate5 (n : Nat) : ∀ k ≤ 5, Spec.nextCode (List.replicate n 5) k = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [Spec.nextCode, nextCode_replicate5 n k (by omega)]
    cases k with
    | zero => rfl
    | succ k' =>
      rw [blCount_replicate5 (k' + 1) n (by omega)]
      simp [show k' + 1 ≠ 5 by omega]

private theorem symbolOf_replicate5_ne (n k code : Nat) (hne : k ≠ 5) :
    Spec.symbolOf (List.replicate n 5) k code = none := by
  simp only [Spec.symbolOf, symbolsOf_replicate5_ne n k hne, List.getElem?_nil, ite_self]

private theorem symbolOf_replicate5_5 (n code : Nat) :
    Spec.symbolOf (List.replicate n 5) 5 code = if code < n then some code else none := by
  simp only [Spec.symbolOf, nextCode_replicate5 n 5 (Nat.le_refl _), Nat.zero_le, reduceIte,
    Nat.sub_zero, symbolsOf_replicate5]
  split
  · next h => simp [h]
  · next h =>
      rw [List.getElem?_eq_none
          (by
            simp
            omega)]

private theorem decodeFrom_rep5_ge5 (n : Nat) :
    ∀ (fuel len code : Nat) (bits : List Bool),
      5 ≤ len → Spec.decodeFrom (List.replicate n 5) fuel len code bits = none
  | 0, _, _, _, _ => by simp [Spec.decodeFrom]
  | _ + 1, _, _, [], _ => by rw [Spec.decodeFrom.eq_2]
  | fuel + 1, len, code, b :: rest, hlen => by
    rw [Spec.decodeFrom.eq_3]
    simp only [symbolOf_replicate5_ne n (len + 1) (2 * code + b.toNat) (by omega)]
    exact decodeFrom_rep5_ge5 n fuel (len + 1) (2 * code + b.toNat) rest (by omega)

private theorem decodeSymbol_replicate5 (n : Nat) (bits : List Bool) :
    Spec.decodeSymbol (List.replicate n 5) bits =
      match bits with
      | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
        let c := 16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat
        if c < n then some ⟨c, rest⟩ else none
      | _ => none := by
  simp only [Spec.decodeSymbol]
  cases bits with
  | nil => rw [Spec.decodeFrom.eq_2]
  | cons b0 r0 =>
    rw [Spec.decodeFrom.eq_3]
    simp only [symbolOf_replicate5_ne n 1 _ (by omega)]
    cases r0 with
    | nil => rw [Spec.decodeFrom.eq_2]
    | cons b1 r1 =>
      rw [Spec.decodeFrom.eq_3]
      simp only [symbolOf_replicate5_ne n 2 _ (by omega)]
      cases r1 with
      | nil => rw [Spec.decodeFrom.eq_2]
      | cons b2 r2 =>
        rw [Spec.decodeFrom.eq_3]
        simp only [symbolOf_replicate5_ne n 3 _ (by omega)]
        cases r2 with
        | nil => rw [Spec.decodeFrom.eq_2]
        | cons b3 r3 =>
          rw [Spec.decodeFrom.eq_3]
          simp only [symbolOf_replicate5_ne n 4 _ (by omega)]
          cases r3 with
          | nil => rw [Spec.decodeFrom.eq_2]
          | cons b4 rest =>
            rw [Spec.decodeFrom.eq_3]
            have hc :
              2 * (2 * (2 * (2 * (2 * 0 + b0.toNat) + b1.toNat) + b2.toNat) + b3.toNat) + b4.toNat =
                16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat := by
              omega
            have h5 : (0 + 1 + 1 + 1 + 1 + 1 : Nat) = 5 := rfl
            simp only [hc, h5, symbolOf_replicate5_5,
              decodeFrom_rep5_ge5 n 10 5 _ rest (Nat.le_refl _)]
            by_cases hcn :
                16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat < n <;>
              simp [hcn]

public theorem decodeSymbol_fixedDist30 (bits : List Bool) :
    Spec.decodeSymbol (List.replicate 30 5) bits =
      (Spec.decodeSymbol Spec.fixedDist bits).bind fun s =>
        if s.value < 30 then some s else none := by
  have hf : Spec.fixedDist = List.replicate 32 5 := rfl
  rw [hf, decodeSymbol_replicate5 30 bits, decodeSymbol_replicate5 32 bits]
  rcases bits with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;> try rfl
  dsimp only
  split
  · next
      h30 =>
      have h32 : 16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat < 32 := by
        omega
      simp [h30, h32]
  · next h30 => split <;> simp [h30]

public theorem codes_fixedDist30 (litLens : List Nat) :
    ∀ (fuel : Nat) (bits : List Bool) (out : List UInt8),
      Spec.codes litLens (List.replicate 30 5) fuel bits out =
        Spec.codes litLens Spec.fixedDist fuel bits out := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits out
    simp [Spec.codes]
  | succ fuel ih =>
    intro bits out
    conv =>
      lhs
      rw [Spec.codes.eq_2]
    conv =>
      rhs
      rw [Spec.codes.eq_2]
    cases hdec : Spec.decodeSymbol litLens bits with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some sym =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · exact ih sym.rest (out ++ [sym.value.toUInt8])
      · split
        · rfl
        · split
          · cases hre1 :
              Spec.readExtra (Spec.lengthBase.getD (sym.value - 257) 0)
                (Spec.lengthExtra.getD (sym.value - 257) 0) sym.rest with
            | none => simp only [Option.bind_none]
            | some
              len =>
              simp only [Option.bind_some, decodeSymbol_fixedDist30 len.rest, Option.bind_assoc]
              cases hdec2 : Spec.decodeSymbol Spec.fixedDist len.rest with
              | none => simp only [Option.bind_none]
              | some dsym =>
                simp only [Option.bind_some]
                by_cases hlt30 : dsym.value < 30
                · simp only [hlt30, reduceIte, Option.bind_some]
                  cases hre2 :
                    Spec.readExtra (Spec.distBase.getD dsym.value 0)
                      (Spec.distExtra.getD dsym.value 0) dsym.rest with
                  | none => simp only [Option.bind_none]
                  | some dist =>
                    simp only [Option.bind_some]
                    split
                    · exact ih dist.rest (Spec.copy dist.value out len.value)
                    · rfl
                · simp only [hlt30, reduceIte, Option.bind_none]
          · rfl

public theorem lengthBase_le (i : Nat) (hi : i < 29) : Spec.lengthBase.getD i 0 ≤ 258 := by
  have : ∀ j < 29, Spec.lengthBase.getD j 0 ≤ 258 := by decide
  exact this i hi

public theorem lengthExtra_le (i : Nat) (hi : i < 29) : Spec.lengthExtra.getD i 0 ≤ 5 := by
  have : ∀ j < 29, Spec.lengthExtra.getD j 0 ≤ 5 := by decide
  exact this i hi

public theorem length_sum_le (i : Nat) (hi : i < 29) (ev : Nat)
    (hev : ev < 2 ^ Spec.lengthExtra.getD i 0) : Spec.lengthBase.getD i 0 + ev ≤ 258 := by
  have : ∀ j < 29, Spec.lengthBase.getD j 0 + (2 ^ Spec.lengthExtra.getD j 0 - 1) ≤ 258 := by decide
  have := this i hi
  have := Nat.one_le_two_pow (n := Spec.lengthExtra.getD i 0)
  omega

public theorem distBase_pos (i : Nat) (hi : i < 30) : 1 ≤ Spec.distBase.getD i 0 := by
  have : ∀ j < 30, 1 ≤ Spec.distBase.getD j 0 := by decide
  exact this i hi

public theorem distExtra_le (i : Nat) (hi : i < 30) : Spec.distExtra.getD i 0 ≤ 13 := by
  have : ∀ j < 30, Spec.distExtra.getD j 0 ≤ 13 := by decide
  exact this i hi

public theorem dist_sum_le (i : Nat) (hi : i < 30) (dv : Nat)
    (hdv : dv < 2 ^ Spec.distExtra.getD i 0) : Spec.distBase.getD i 0 + dv ≤ 32768 := by
  have : ∀ j < 30, Spec.distBase.getD j 0 + (2 ^ Spec.distExtra.getD j 0 - 1) ≤ 32768 := by decide
  have := this i hi
  have := Nat.one_le_two_pow (n := Spec.distExtra.getD i 0)
  omega

/-! ## Abstract decoder phases -/

/-- Abstract protocol state of the incremental DEFLATE decoder. -/
public inductive Phase where
  /-- waiting to read a 3-bit block header, after emitting `hist` -/
  | header (hist : List UInt8)
  /-- inside an uncompressed block with `left` bytes remaining -/
  | stored (last : Bool) (left : Nat) (hist : List UInt8)
  /-- inside a Huffman-coded block using `litLens` and `distLens` -/
  | codes (last : Bool) (litLens distLens : List Nat) (hist : List UInt8)
  /-- finished decoding the final block, emitting `hist` -/
  | done (hist : List UInt8)
  /-- stream failed validation or reached unexpected end of input -/
  | error
  deriving Inhabited

/-- Denotation of a `Phase` on the remaining input bit stream. -/
public def Phase.eval (p : Phase) (bits : List Bool) : Option Spec.Decoded :=
  match p with
  | .error => none
  | .done hist => some ⟨hist, bits⟩
  | .header hist => Spec.blocks (bits.length + 1) bits hist
  | .stored last left hist => do
    let data ← Spec.readBytes left bits
    let out := hist ++ data.value
    if last then
      some ⟨out, data.rest⟩
    else
      Spec.blocks (data.rest.length + 1) data.rest out
  | .codes last litLens distLens hist => do
    let d ← Spec.codes litLens distLens (bits.length + 1) bits hist
    if last then
      some d
    else
      Spec.blocks (d.rest.length + 1) d.rest d.out

/-- Termination measure for non-terminal `Phase` steps. -/
public def Phase.measure (p : Phase) (bits : List Bool) : Nat :=
  2 * bits.length +
    match p with
    | .header _ => 1
    | .stored _ _ _ => 2
    | .codes _ _ _ _ => 2
    | .done _ => 0
    | .error => 0

public theorem Phase.eval_error (bits : List Bool) : Phase.eval .error bits = none :=
  rfl

public theorem Phase.eval_done (hist : List UInt8) (bits : List Bool) :
    Phase.eval (.done hist) bits = some ⟨hist, bits⟩ :=
  rfl

public theorem Phase.eval_header_eq (hist : List UInt8) (bits : List Bool) :
    Phase.eval (.header hist) bits = Spec.blocks (bits.length + 1) bits hist :=
  rfl

public theorem Phase.eval_header_stored {hist : List UInt8} {bits : List Bool}
    {bfinal btype len nlen : Spec.Taken Nat}
    (hhead :
      Spec.readBits 1 bits = some bfinal ∧
        Spec.readBits 2 bfinal.rest = some btype ∧ btype.value = 0)
    (hlen :
      Spec.readBits 16 (Spec.align btype.rest) = some len ∧
        Spec.readBits 16 len.rest = some nlen ∧ len.value + nlen.value = 65535) :
    Phase.eval (.header hist) bits =
      Phase.eval (.stored (bfinal.value == 1) len.value hist) nlen.rest := by
  obtain ⟨hbf, hbt, ht0⟩ := hhead
  obtain ⟨hl, hnl_eq, hsum⟩ := hlen
  have hbfl := readBits_rest_length 1 bits hbf
  have hbtl := readBits_rest_length 2 bfinal.rest hbt
  have hll := readBits_rest_length 16 (Spec.align btype.rest) hl
  have hnl := readBits_rest_length 16 len.rest hnl_eq
  have hal := align_length_le btype.rest
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp only [Option.bind_eq_bind, hbf, Option.bind_some, Spec.block, hbt, ht0, reduceIte,
    Spec.stored, hl, hnl_eq, hsum, Option.bind_assoc]
  cases hdata : Spec.readBytes len.value nlen.rest with
  | none => simp
  | some data =>
    have hdl := readBytes_rest_length len.value nlen.rest hdata
    simp only [Option.bind_some]
    by_cases hfin : bfinal.value = 1
    · simp [hfin]
    · simp only [hfin, beq_iff_eq, reduceIte]
      exact
        (blocks_fuel_mono (fuel₁ := data.rest.length + 1) (fuel₂ := bits.length) (by omega)
            (by omega)).symm

public theorem Phase.eval_stored_zero (last : Bool) (hist : List UInt8) (bits : List Bool) :
    Phase.eval (.stored last 0 hist) bits =
      Phase.eval (if last then .done hist else .header hist) bits := by
  simp only [Phase.eval, Spec.readBytes, Option.bind_eq_bind, Option.bind_some, List.append_nil]
  cases last <;> rfl

public theorem Phase.eval_stored_add {last : Bool} {m n : Nat} {hist : List UInt8}
    {bits : List Bool} {r : Spec.Taken (List UInt8)} (hr : Spec.readBytes m bits = some r) :
    Phase.eval (.stored last (m + n) hist) bits =
      Phase.eval (.stored last n (hist ++ r.value)) r.rest := by
  simp only [Phase.eval, readBytes_add m n bits, hr, Option.bind_eq_bind, Option.bind_some,
    Option.bind_assoc]
  cases Spec.readBytes n r.rest with
  | none => simp only [Option.bind_none]
  | some d => simp only [Option.bind_some, List.append_assoc]

public theorem Phase.eval_codes_lit {last : Bool} {litLens distLens : List Nat} {hist : List UInt8}
    {bits : List Bool} {sym : Spec.Taken Nat}
    (hdec : Spec.decodeSymbol litLens bits = some sym ∧ sym.value < 256) :
    Phase.eval (.codes last litLens distLens hist) bits =
      Phase.eval (.codes last litLens distLens (hist ++ [sym.value.toUInt8])) sym.rest := by
  obtain ⟨hd, hlt⟩ := hdec
  have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hd
  simp only [Phase.eval]
  conv =>
    lhs
    rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, hd, Option.bind_some, hlt, reduceIte]
  rw [(codes_fuel_mono (fuel₁ := sym.rest.length + 1) (fuel₂ := bits.length) litLens distLens
        (by omega) (by omega)).symm]

public theorem Phase.eval_codes_eob {last : Bool} {litLens distLens : List Nat} {hist : List UInt8}
    {bits : List Bool} {sym : Spec.Taken Nat}
    (hdec : Spec.decodeSymbol litLens bits = some sym ∧ sym.value = 256) :
    Phase.eval (.codes last litLens distLens hist) bits =
      Phase.eval (if last then .done hist else .header hist) sym.rest := by
  obtain ⟨hd, heq⟩ := hdec
  have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hd
  simp only [Phase.eval]
  conv =>
    lhs
    rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, hd, Option.bind_some, heq, reduceIte]
  cases last <;> rfl

/-- Parsed copy token witnessing one `Spec.codes` copy step. This is proof-only evidence. -/
public structure CodesCopySpec (litLens distLens : List Nat) (hist : List UInt8) (bits : List Bool)
    (sym len dsym dist : Spec.Taken Nat) : Prop where
  /-- literal/length symbol decoded from `bits` -/
  decLit : Spec.decodeSymbol litLens bits = some sym
  /-- symbol is a length code (`≥ 257`) -/
  symGe : 257 ≤ sym.value
  /-- symbol is a valid length code (`≤ 285`) -/
  symLe : sym.value ≤ 285
  /-- extra length bits decode to `len` -/
  extraLen :
    Spec.readExtra (Spec.lengthBase.getD (sym.value - 257) 0)
        (Spec.lengthExtra.getD (sym.value - 257) 0) sym.rest =
      some len
  /-- distance symbol decoded from `len.rest` -/
  decDist : Spec.decodeSymbol distLens len.rest = some dsym
  /-- distance symbol is in range (`< 30`) -/
  dsymLt : dsym.value < 30
  /-- extra distance bits decode to `dist` -/
  extraDist :
    Spec.readExtra (Spec.distBase.getD dsym.value 0) (Spec.distExtra.getD dsym.value 0) dsym.rest =
      some dist
  /-- distance fits within the history written so far -/
  distLe : dist.value ≤ hist.length

public theorem Phase.eval_codes_copy {last : Bool} {litLens distLens : List Nat} {hist : List UInt8}
    {bits : List Bool} {sym len dsym dist : Spec.Taken Nat}
    (hc : CodesCopySpec litLens distLens hist bits sym len dsym dist) :
    Phase.eval (.codes last litLens distLens hist) bits =
      Phase.eval (.codes last litLens distLens (Spec.copy dist.value hist len.value))
        dist.rest := by
  have hdec1 := hc.decLit
  have hlo := hc.symGe
  have hhi := hc.symLe
  have hrl1 := hc.extraLen
  have hdec2 := hc.decDist
  have hds := hc.dsymLt
  have hrl2 := hc.extraDist
  have hdle := hc.distLe
  have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hdec1
  have hrl := readExtra_rest_length hrl1
  have hpos2 := decodeFrom_pos_len distLens 15 0 0 len.rest dsym hdec2
  have hrd := readExtra_rest_length hrl2
  have hnot1 : ¬sym.value < 256 := by omega
  have hnot2 : sym.value ≠ 256 := by omega
  have hsub : sym.value - 257 < 29 := by omega
  simp only [Phase.eval]
  conv =>
    lhs
    rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, hdec1, Option.bind_some, hnot1, hnot2, hsub, reduceIte, hrl1,
    hdec2, hds, hrl2, hdle]
  rw [(codes_fuel_mono (fuel₁ := dist.rest.length + 1) (fuel₂ := bits.length) litLens distLens
        (by omega) (by omega)).symm]

public theorem Phase.eval_header_fixed {hist : List UInt8} {bits : List Bool}
    {bfinal btype : Spec.Taken Nat}
    (hhead :
      Spec.readBits 1 bits = some bfinal ∧
        Spec.readBits 2 bfinal.rest = some btype ∧ btype.value = 1) :
    Phase.eval (.header hist) bits =
      Phase.eval (.codes (bfinal.value == 1) Spec.fixedLit (List.replicate 30 5) hist)
        btype.rest := by
  obtain ⟨hbf, hbt, ht1⟩ := hhead
  have hbfl := readBits_rest_length 1 bits hbf
  have hbtl := readBits_rest_length 2 bfinal.rest hbt
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  have h10 : ¬(1 : Nat) = 0 := by omega
  simp only [Option.bind_eq_bind, hbf, Option.bind_some, Spec.block, hbt, ht1, h10, reduceIte,
    codes_fixedDist30]
  cases hc : Spec.codes Spec.fixedLit Spec.fixedDist (btype.rest.length + 1) btype.rest hist with
  | none => simp only [Option.bind_none]
  | some d =>
    have hcl := codes_rest_length _ _ hc
    simp only [Option.bind_some]
    by_cases hfin : bfinal.value = 1
    · simp [hfin]
    · simp only [hfin, beq_iff_eq, reduceIte]
      exact
        (blocks_fuel_mono (fuel₁ := d.rest.length + 1) (fuel₂ := bits.length) (by omega)
            (by omega)).symm

public theorem Phase.eval_header_none (hist : List UInt8) (bits : List Bool)
    (hblock : Spec.blocks (bits.length + 1) bits hist = none) :
    Phase.eval (.header hist) bits = none :=
  hblock

/-- The least length of each length code from 257, RFC 1951 section 3.2.5. -/
public def lengthBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258]

/-- The extra bits of each length code from 257. -/
public def lengthExtra : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

/-- The least distance of each distance code. -/
public def distBase : List Nat :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049,
    3073, 4097, 6145, 8193, 12289, 16385, 24577]

/-- The extra bits of each distance code. -/
public def distExtra : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

/-- The order in which a dynamic header gives the lengths of the code-length code. -/
public def codeLengthOrder : List Nat :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- The code lengths of a fixed block: 8, 9, 7 and 8 bits for the literals and lengths from 0, 144,
256 and 280, and 5 bits for each distance. -/
public def fixedLength (i : Nat) : Nat :=
  if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else if i < 288 then 8 else 5

/-- Each length code's least length packed with its extra bits. -/
public def lengthCodesSpec : Arr UInt64 29 :=
  Arr.ofFn fun i => (lengthBase.getD i 0 + lengthExtra.getD i 0 * 65536).toUInt64

/-- Each distance code's least distance packed with its extra bits. -/
public def distCodesSpec : Arr UInt64 30 :=
  Arr.ofFn fun i => (distBase.getD i 0 + distExtra.getD i 0 * 65536).toUInt64

/-- `codeLengthOrder` as a pure array. -/
public def lengthOrderSpec : Arr UInt64 19 :=
  Arr.ofFn fun i => (codeLengthOrder.getD i 0).toUInt64

/-- `fixedLength` as a pure array. -/
public def fixedLengthsSpec : Arr UInt8 320 :=
  Arr.ofFn fun i => (fixedLength i).toUInt8

/-- `lengthCodesSpec` holds `Spec.lengthBase` packed with `Spec.lengthExtra`. -/
public theorem lengthCodesSpec_eq (i : Nat) (hi : i < 29) :
    (lengthCodesSpec[i]'hi).toNat =
      Spec.lengthBase.getD i 0 + Spec.lengthExtra.getD i 0 * 65536 := by
  have h :
    ∀ j (hj : j < 29),
      (lengthCodesSpec[j]'hj).toNat =
        Spec.lengthBase.getD j 0 + Spec.lengthExtra.getD j 0 * 65536 := by
    decide
  exact h i hi

/-- `distCodesSpec` holds `Spec.distBase` packed with `Spec.distExtra`. -/
public theorem distCodesSpec_eq (i : Nat) (hi : i < 30) :
    (distCodesSpec[i]'hi).toNat = Spec.distBase.getD i 0 + Spec.distExtra.getD i 0 * 65536 := by
  have h :
    ∀ j (hj : j < 30),
      (distCodesSpec[j]'hj).toNat = Spec.distBase.getD j 0 + Spec.distExtra.getD j 0 * 65536 := by
    decide
  exact h i hi

/-- `lengthOrderSpec` matches `Spec.codeLengthOrder`. -/
public theorem lengthOrderSpec_eq (i : Nat) (hi : i < 19) :
    (lengthOrderSpec[i]'hi).toNat = Spec.codeLengthOrder.getD i 0 := by
  have h : ∀ j (hj : j < 19), (lengthOrderSpec[j]'hj).toNat = Spec.codeLengthOrder.getD j 0 := by
    decide
  exact h i hi

/-! ## The decoder's state -/

/-- The next bits are a block's header. -/
public def modeHeader : UInt64 :=
  0

/-- The next bits are the bytes of a stored block. -/
public def modeStored : UInt64 :=
  1

/-- The next bits are the codes of a Huffman block. -/
public def modeCodes : UInt64 :=
  2

/-- The last block has ended. -/
public def modeEnd : UInt64 :=
  3

/-- The stream is malformed. -/
public def modeError : UInt64 :=
  4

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

public theorem fixedLength_lt16 (i : Nat) : fixedLength i < 16 := by
  by_cases h1 : i < 144 <;> by_cases h2 : i < 256 <;> by_cases h3 : i < 280 <;>
    by_cases h4 : i < 288 <;>
    simp [fixedLength, h1, h2, h3, h4]

public theorem fixedLengthsSpec_get (i : Nat) (hi : i < 320) :
    (fixedLengthsSpec[i]'hi).toNat = fixedLength i := by
  rw [fixedLengthsSpec, Millipede.Arr.getElem_ofFn _ i hi]
  have hlt : fixedLength i < 256 := Nat.lt_trans (fixedLength_lt16 i) (by omega)
  simp [Nat.toUInt8, hlt]

/-- The first 288 entries of `fixedLengthsSpec` represent `Spec.fixedLit`. -/
public theorem lensOf_fixedLengthsSpec_lit : lensOf fixedLengthsSpec 0 288 = Spec.fixedLit := by
  refine List.ext_getElem ?_ ?_
  · simp only [Spec.fixedLit, lensOf, List.length_append, List.length_replicate, List.length_map,
      List.length_range]
    omega
  · intro i hi1 hi2
    have hi : i < 288 := by
      simp only [lensOf, List.length_map, List.length_range] at hi1
      exact hi1
    have hl : (lensOf fixedLengthsSpec 0 288)[i]'hi1 = fixedLength i := by
      simp only [lensOf, List.getElem_map, List.getElem_range, Nat.zero_add, show i < 320 by omega,
        reduceDIte, fixedLengthsSpec_get i (by omega), fixedLength_lt16 i, reduceIte]
    rw [hl]
    simp only [Spec.fixedLit, fixedLength, List.getElem_append, List.length_append,
      List.length_replicate, List.getElem_replicate]
    by_cases h1 : i < 144 <;> by_cases h2 : i < 256 <;> by_cases h3 : i < 280 <;> (try omega) <;>
      simp [h1, h2, h3, hi]

/-- The 30 entries of `fixedLengthsSpec` from index `288` represent `List.replicate 30 5`. -/
public theorem lensOf_fixedLengthsSpec_dist :
    lensOf fixedLengthsSpec 288 30 = List.replicate 30 5 := by
  refine List.ext_getElem ?_ ?_
  · simp [lensOf]
  · intro i hi1 _
    have hi : i < 30 := by
      simp at hi1
      exact hi1
    have h5 : fixedLength (288 + i) = 5 := by
      simp only [fixedLength, show ¬288 + i < 144 by omega, show ¬288 + i < 256 by omega,
        show ¬288 + i < 280 by omega, show ¬288 + i < 288 by omega, reduceIte]
    simp only [lensOf, List.getElem_map, List.getElem_range, show 288 + i < 320 by omega,
      reduceDIte, fixedLengthsSpec_get (288 + i) (by omega), h5, show 5 < 16 by omega, reduceIte,
      List.getElem_replicate]

/-- The fixed lookup tables of `k` match `lengthCodes` and `distCodes`. -/
public structure CodesInv (k : Codes) : Prop where
  /-- the length extra-bits table equals `lengthCodes` -/
  lenTab : k.lenTab = lengthCodesSpec
  /-- the distance extra-bits table equals `distCodes` -/
  distTab : k.distTab = distCodesSpec

/-- Correspondence between the concrete decoder state and an abstract `Phase`. -/
public inductive StateInv : BitBuf → Block → Codes → Arr UInt8 98304 → Nat → Phase → Prop where
  /-- waiting to read the next block header -/
  |
  header {b blk k win out hist} :
    b.Wf →
      b.ok = true →
      CodesInv k →
      out ≤ 98304 →
      blk.mode = modeHeader → WindowMatches hist out win → StateInv b blk k win out (.header hist)
  /-- copying an uncompressed block -/
  |
  stored {b blk k win out hist} :
    b.Wf →
      b.ok = true →
      CodesInv k →
      out ≤ 98304 →
      blk.mode = modeStored →
      b.count.toNat % 8 = 0 →
      blk.left.toNat < 65536 →
      WindowMatches hist out win → StateInv b blk k win out (.stored blk.last blk.left.toNat hist)
  /-- decoding symbols of a Huffman-coded block -/
  |
  codes {b blk k win out hist litLens distLens} :
    b.Wf →
      b.ok = true →
      CodesInv k →
      out ≤ 98304 →
      blk.mode = modeCodes →
      Models k.lit litLens →
      Models k.dist distLens →
      WindowMatches hist out win → StateInv b blk k win out (.codes blk.last litLens distLens hist)
  /-- finished decoding the final block -/
  |
  done {b blk k win out hist} :
    b.Wf →
      b.ok = true →
      CodesInv k →
      out ≤ 98304 →
      blk.mode = modeEnd → WindowMatches hist out win → StateInv b blk k win out (.done hist)
  /-- malformed input or unexpected end of stream -/
  |
  error {b blk k win out} :
    b.Wf →
      CodesInv k →
      out ≤ 98304 → (b.ok = false ∨ blk.mode = modeError) → StateInv b blk k win out .error

/-- A `Phase` whose history exists (every non-error phase). -/
public def Phase.hist : Phase → List UInt8
  | .header h => h
  | .stored _ _ h => h
  | .codes _ _ _ h => h
  | .done h => h
  | .error => []

/-- Stepping from `p` at `out` to `p'` at `out'` either enters `error` without emitting bytes or
extends `hist` by `out' - out`. -/
public def Phase.StepOut (p p' : Phase) (out out' : Nat) : Prop :=
  match p' with
  | .error => out' = out
  | _ => ∃ added, p'.hist = p.hist ++ added ∧ out' = out + added.length

public theorem StateInv.wf {b blk k win out p} (hs : StateInv b blk k win out p) : b.Wf := by
  cases hs <;> assumption

public theorem StateInv.codesInv {b blk k win out p} (hs : StateInv b blk k win out p) :
    CodesInv k := by cases hs <;> assumption

public theorem StateInv.outLe {b blk k win out p} (hs : StateInv b blk k win out p) :
    out ≤ 98304 := by cases hs <;> assumption

public theorem StateInv.slide {b blk k win win' out p} (hs : StateInv b blk k win out p)
    (ho : 32768 ≤ out)
    (hslide :
      ∀ (i : Nat) (hi : i < 32768),
        win'[i]'(by omega) =
          win[out - 32768 + i]'(by
              have := hs.outLe
              omega)) :
    StateInv b blk k win' 32768 p := by
  cases hs with
  | header hw hok hk ho9 hm hw' =>
    exact .header hw hok hk (by omega) hm (hw'.slide ⟨ho, ho9⟩ hslide)
  | stored hw hok hk ho9 hm hm8 hl hw' =>
    exact .stored hw hok hk (by omega) hm hm8 hl (hw'.slide ⟨ho, ho9⟩ hslide)
  | codes hw hok hk ho9 hm hl hd hw' =>
    exact .codes hw hok hk (by omega) hm hl hd (hw'.slide ⟨ho, ho9⟩ hslide)
  | done hw hok hk ho9 hm hw' => exact .done hw hok hk (by omega) hm (hw'.slide ⟨ho, ho9⟩ hslide)
  | error hw hk _ herr => exact .error hw hk (by omega) herr

/-! ## Block headers -/

/-- Base repeat count for code-length symbol `16`, `17`, or `18`. -/
public def repeatBase (sym : Nat) : Nat :=
  if sym = 16 then 3 else if sym = 17 then 3 else 11

/-- Extra-bit width for code-length symbol `16`, `17`, or `18`. -/
public def repeatBits (sym : Nat) : Nat :=
  if sym = 16 then 2 else if sym = 17 then 3 else 7

public def FillRepeatPost (lens lens' : Arr UInt8 320) (start count : Nat) (val : UInt8) : Prop :=
  (∀ i, (hi : i < 320) → i < start ∨ start + count ≤ i → lens'[i]'hi = lens[i]'hi) ∧
    (∀ i, (hi : i < 320) → start ≤ i → i < start + count → lens'[i]'hi = val)

public def ZeroPrefix (lens : Arr UInt8 320) (n : Nat) : Prop :=
  ∀ i, (hi : i < 320) → i < n → lens[i]'hi = 0

private theorem u64_sym_cases {sym : UInt64} (h16 : 16 ≤ sym.toNat) (h18 : sym.toNat ≤ 18) :
    sym = 16 ∨ sym = 17 ∨ sym = 18 := by
  rcases (by omega : sym.toNat = 16 ∨ sym.toNat = 17 ∨ sym.toNat = 18) with h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (UInt64.toNat_inj.mp h))

public theorem repeatBits_le {sym : Nat} : repeatBits sym ≤ 7 := by
  unfold repeatBits
  split
  · decide
  · split <;> omega

public theorem repeatBase_cases {sym : Nat} : repeatBase sym = 3 ∨ repeatBase sym = 11 := by
  unfold repeatBase
  split
  · omega
  · split <;> omega

public theorem u64_repeatBits {sym : UInt64} (h16 : 16 ≤ sym.toNat) (h18 : sym.toNat ≤ 18) :
    ((2 : UInt64) + (sym - (16 : UInt64)) +
          (3 : UInt64) * ((sym - (16 : UInt64)) >>> (1 : UInt64))).toNat =
      repeatBits sym.toNat := by
  rcases u64_sym_cases h16 h18 with rfl | rfl | rfl <;> decide

public theorem u64_repeatBase {sym : UInt64} (h16 : 16 ≤ sym.toNat) (h18 : sym.toNat ≤ 18) :
    ((3 : UInt64) + (8 : UInt64) * ((sym - (16 : UInt64)) >>> (1 : UInt64))).toNat =
      repeatBase sym.toNat := by
  rcases u64_sym_cases h16 h18 with rfl | rfl | rfl <;> decide

public theorem repeatSum_le {sym v : UInt64} (hv : v.toNat < 2 ^ repeatBits sym.toNat) :
    repeatBase sym.toNat + v.toNat ≤ 138 := by
  have hpow : 2 ^ repeatBits sym.toNat ≤ 128 :=
    Nat.pow_le_pow_right (by decide) (repeatBits_le (sym := sym.toNat))
  have hbc := repeatBase_cases (sym := sym.toNat)
  omega

public theorem u64_repeatSum {sym v : UInt64} (hv : v.toNat < 2 ^ repeatBits sym.toNat)
    (h16 : 16 ≤ sym.toNat) (h18 : sym.toNat ≤ 18) :
    ((3 : UInt64) + (8 : UInt64) * ((sym - (16 : UInt64)) >>> (1 : UInt64)) + v).toNat =
      repeatBase sym.toNat + v.toNat := by
  have hb := u64_repeatBase h16 h18
  have hle := repeatSum_le hv
  rw [UInt64.toNat_add, hb]
  exact Nat.mod_eq_of_lt (by omega)

public theorem rest_advance {d : Slice UInt8} {lo₀ hi₀ : Nat} {c c' : Window lo₀ hi₀} {n : Nat}
    (h1 : c'.lo = c.lo + n) (h2 : c'.hi = c.hi) : Window.rest d c' = (Window.rest d c).drop n := by
  rw [Window.rest, Window.rest, h1, h2, List.drop_take, List.drop_drop, ← Nat.sub_sub]

/-- The first `n` entries of `lens` as `Nat`, without capping at `15`. -/
public def rawLens (lens : Arr UInt8 320) (n : Nat) : List Nat :=
  (List.range n).map fun j => if h : j < 320 then (lens[j]'h).toNat else 0

public theorem rawLens_set_ge {lens : Arr UInt8 320} {n idx : Nat} {v : UInt8} (hidx : idx < 320)
    (hle : n ≤ idx) : rawLens (lens.set idx v hidx) n = rawLens lens n := by
  simp only [rawLens]
  refine List.map_congr_left fun j hj => ?_
  simp only [List.mem_range] at hj
  by_cases h : j < 320
  · simp only [h, reduceDIte]
    rw [Vector.getElem_set_ne]
    omega
  · simp [h]

public theorem rawLens_succ {lens : Arr UInt8 320} {i : Nat} {v : UInt8} (hi : i < 320) :
    rawLens (lens.set i v hi) (i + 1) = rawLens lens i ++ [v.toNat] := by
  simp only [rawLens, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · simpa [rawLens] using rawLens_set_ge (v := v) hi (Nat.le_refl i)
  · simp [hi, Vector.getElem_set_self]

public theorem rawLens_fillRepeat {lens lens' : Arr UInt8 320} {i count : Nat} {val : UInt8}
    (hic : i + count ≤ 320) (hf : FillRepeatPost lens lens' i count val) :
    rawLens lens' (i + count) = rawLens lens i ++ List.replicate count val.toNat := by
  refine List.ext_getElem ?_ ?_
  · simp [rawLens]
  · intro j hj1 hj2
    have hj : j < i + count := by
      simp [rawLens] at hj1
      exact hj1
    have hj320 : j < 320 := by omega
    simp only [rawLens, List.getElem_map, List.getElem_range, hj320, reduceDIte]
    rcases Nat.lt_or_ge j i with hlt | hge
    · have hout := hf.1 j hj320 (Or.inl hlt)
      rw [hout,
        List.getElem_append_left
          (by
            simp only [List.length_map, List.length_range]
            exact hlt)]
      simp [hj320]
    · have hin := hf.2 j hj320 hge hj
      rw [hin,
        List.getElem_append_right
          (by
            simp only [List.length_map, List.length_range]
            exact hge),
        List.getElem_replicate]

public theorem rawLens_getLast? {lens : Arr UInt8 320} {i : Nat} (h0 : 0 < i) (hi : i ≤ 320) :
    (rawLens lens i).getLast? = some (lens[i - 1]'(by omega)).toNat := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp [rawLens, List.range_succ, show m < 320 by omega]

public theorem rawLens_getD {lens : Arr UInt8 320} {n i : Nat} (hi : i < n) (h320 : n ≤ 320) :
    (rawLens lens n).getD i 0 = (lens[i]'(by omega)).toNat := by
  have hlt : i < (rawLens lens n).length := by
    simp [rawLens]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp [rawLens, show i < 320 by omega]

public theorem rawLens_take_drop {lens : Arr UInt8 320} {a b : Nat} (ha : a ≤ 288) (hb : b ≤ 288)
    (hab : a + b ≤ 320) (hlt : ∀ j (hj : j < 320), j < a + b → (lens[j]'hj).toNat < 16) :
    (rawLens lens (a + b)).take a = lensOf lens 0 a ∧
      (rawLens lens (a + b)).drop a = lensOf lens a b := by
  have hma : min a 288 = a := Nat.min_eq_left ha
  have hmb : min b 288 = b := Nat.min_eq_left hb
  refine ⟨List.ext_getElem ?_ ?_, List.ext_getElem ?_ ?_⟩
  · simp [rawLens, lensOf, hma]
  · intro i hi1 hi2
    have hi : i < a := by
      simp [rawLens] at hi1
      exact hi1
    simp only [rawLens, lensOf, List.getElem_take, List.getElem_map, List.getElem_range,
      Nat.zero_add, show i < 320 by omega, reduceDIte, hlt i (by omega) (by omega), reduceIte]
  · simp [rawLens, lensOf, hmb]
  · intro i hi1 hi2
    have hi : i < b := by
      simp [rawLens] at hi1
      omega
    simp only [rawLens, lensOf, List.getElem_drop, List.getElem_map, List.getElem_range,
      show a + i < 320 by omega, reduceDIte, hlt (a + i) (by omega) (by omega), reduceIte]

/-- Reindexing witness matching a callee's `(d', w, a)` against a caller's `(d, c, c')`.
This is data and proof evidence. -/
public structure PosSpan (d : Slice UInt8) where
  /-- caller's starting window lower bound -/
  lo₁ : Nat
  /-- caller's starting window upper bound -/
  hi₁ : Nat
  /-- caller's ending window lower bound -/
  lo₂ : Nat
  /-- caller's ending window upper bound -/
  hi₂ : Nat
  /-- callee's byte slice -/
  d' : Slice UInt8
  /-- caller's starting window -/
  c : Window lo₁ hi₁
  /-- callee's starting window -/
  w : Window 0 d'.len
  /-- callee's ending window -/
  a : Window w.lo w.hi
  /-- caller's ending window -/
  c' : Window lo₂ hi₂
  /-- the two slices carry the same bytes -/
  hd : d'.toList = d.toList
  /-- starting window lower bounds agree -/
  wLo : w.lo = c.lo
  /-- starting window upper bounds agree -/
  wHi : w.hi = c.hi
  /-- ending window lower bounds agree -/
  c'Lo : c'.lo = a.lo
  /-- ending window upper bounds agree -/
  c'Hi : c'.hi = a.hi

/-- Build a `PosSpan` from the three reindexing equalities. -/
public abbrev PosSpan.of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat} {c : Window lo₁ hi₁}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window lo₂ hi₂} (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) : PosSpan d :=
  ⟨lo₁, hi₁, lo₂, hi₂, d', c, w, a, c', hd, hw.1, hw.2, hc.1, hc.2⟩

/-- Reindexing witness for full-slice windows `c : Window 0 d.len` and `c' : Window c.lo c.hi`.
This is data and proof evidence. -/
public structure PosSpan0 (d : Slice UInt8) where
  /-- callee's byte slice -/
  d' : Slice UInt8
  /-- caller's starting window -/
  c : Window 0 d.len
  /-- callee's starting window -/
  w : Window 0 d'.len
  /-- callee's ending window -/
  a : Window w.lo w.hi
  /-- caller's ending window -/
  c' : Window c.lo c.hi
  /-- the two slices carry the same bytes -/
  hd : d'.toList = d.toList
  /-- starting window lower bounds agree -/
  wLo : w.lo = c.lo
  /-- starting window upper bounds agree -/
  wHi : w.hi = c.hi
  /-- ending window lower bounds agree -/
  c'Lo : c'.lo = a.lo
  /-- ending window upper bounds agree -/
  c'Hi : c'.hi = a.hi

/-- Build a `PosSpan0` from the three reindexing equalities. -/
public abbrev PosSpan0.of {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) : PosSpan0 d :=
  ⟨d', c, w, a, c', hd, hw.1, hw.2, hc.1, hc.2⟩

/-- `DecodedAt p q lens res` says decoding a Huffman symbol under `lens` advances bit position `p`
to `q`, producing `res` on success or `65535` with `q.buf.ok = false` on failure.
This is proof-only evidence. -/
public structure DecodedAt {d : Slice UInt8} (p q : BitPos d) (lens : List Nat) (res : Nat) :
    Prop where
  /-- the window upper bound stays unchanged -/
  hi : q.win.hi = p.win.hi
  /-- bit-buffer well-formedness is preserved -/
  wf : p.buf.Wf → q.buf.Wf
  /-- `ok = true` after decoding implies `ok = true` before -/
  okMono : q.buf.ok = true → p.buf.ok = true
  /-- when the spec decodes `t`, `ok` is preserved -/
  decodeOk_ok : p.buf.Wf → ∀ t, Spec.decodeSymbol lens p.stream = some t → q.buf.ok = p.buf.ok
  /-- when the spec decodes `t`, `res = t.value` -/
  decodeOk_val : p.buf.Wf → ∀ t, Spec.decodeSymbol lens p.stream = some t → res = t.value
  /-- when the spec decodes `t`, `q.stream = t.rest` -/
  decodeOk_rest : p.buf.Wf → ∀ t, Spec.decodeSymbol lens p.stream = some t → q.stream = t.rest
  /-- when the spec fails, `q.buf.ok = false` -/
  decodeErr_ok : p.buf.Wf → Spec.decodeSymbol lens p.stream = none → q.buf.ok = false
  /-- when the spec fails, `res = 65535` -/
  decodeErr_val : p.buf.Wf → Spec.decodeSymbol lens p.stream = none → res = 65535

/-- Successful Huffman symbol decode from `p` to `q`. This is data and proof evidence. -/
private structure DecodedHit {d : Slice UInt8} (p q : BitPos d) (lens : List Nat) (res : Nat) where
  /-- decoded symbol and remaining bit stream -/
  t : Spec.Taken Nat
  /-- spec decode succeeds with `t` -/
  hdec : Spec.decodeSymbol lens p.stream = some t
  /-- `ok` flag is preserved -/
  hok : q.buf.ok = p.buf.ok
  /-- decoded value matches `res` -/
  hval : res = t.value
  /-- remaining stream at `q` equals `t.rest` -/
  hrest : q.stream = t.rest

/-- A decoded symbol witness `DecodedAt` whose result is not `65535` succeeded in the spec. -/
private theorem DecodedAt.of_ne {d lens res} {p q : BitPos d} (hd : DecodedAt p q lens res)
    (hwf : p.buf.Wf) (hne : res ≠ 65535) : Nonempty (DecodedHit p q lens res) := by
  cases hs : Spec.decodeSymbol lens p.stream with
  | none => exact absurd (hd.decodeErr_val hwf hs) hne
  | some t =>
    exact ⟨⟨t, hs, hd.decodeOk_ok hwf t hs, hd.decodeOk_val hwf t hs, hd.decodeOk_rest hwf t hs⟩⟩

/-- A decoded symbol witness `DecodedAt` with `q.buf.ok = true` succeeded in the spec. -/
private theorem DecodedAt.of_ok {d lens res} {p q : BitPos d} (hd : DecodedAt p q lens res)
    (hwf : p.buf.Wf) (hok : q.buf.ok = true) : Nonempty (DecodedHit p q lens res) := by
  cases hs : Spec.decodeSymbol lens p.stream with
  | none =>
    rw [hd.decodeErr_ok hwf hs] at hok
    exact absurd hok (by decide)
  | some t =>
    exact ⟨⟨t, hs, hd.decodeOk_ok hwf t hs, hd.decodeOk_val hwf t hs, hd.decodeOk_rest hwf t hs⟩⟩

/-- Reindex a `Huffman.Decoded` postcondition along a `PosSpan`. -/
public theorem decodedAt_of {d : Slice UInt8} (s : PosSpan d) {b b' lens res}
    (h : Huffman.Decoded s.d' s.w b lens res s.a b') :
    DecodedAt (BitPos.of d s.c b) (BitPos.of d s.c' b') lens res := by
  have hst : BitBuf.stream (Window.rest s.d' s.w) b = (BitPos.of d s.c b).stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.wLo, s.wHi]
  have hst' : BitBuf.stream (Window.rest s.d' s.a) b' = (BitPos.of d s.c' b').stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.c'Lo, s.c'Hi]
  refine
    ⟨by rw [s.c'Hi, h.hi, s.wHi], h.wf, h.okMono, fun hwf t ht =>
      (h.decodeOk hwf t (by rwa [hst])).1, fun hwf t ht => (h.decodeOk hwf t (by rwa [hst])).2.1,
      fun hwf t ht => by
      rw [← hst']
      exact (h.decodeOk hwf t (by rwa [hst])).2.2, fun hwf hn => (h.decodeErr hwf (by rwa [hst])).1,
      fun hwf hn => (h.decodeErr hwf (by rwa [hst])).2⟩

/-- `TookAt p q n res` says reading `n` bits advances bit position `p` to `q`, returning `res`
on sufficient input or setting `q.buf.ok = false` and `res = 0` on short input.
This is proof-only evidence. -/
public structure TookAt {d : Slice UInt8} (p q : BitPos d) (n res : Nat) : Prop where
  /-- `ok = true` after reading implies `ok = true` before -/
  okMono : q.buf.ok = true → p.buf.ok = true
  /-- the window upper bound stays unchanged -/
  hi : q.win.hi = p.win.hi
  /-- bit-buffer well-formedness is preserved -/
  wf : p.buf.Wf → q.buf.Wf
  /-- when at least `n` bits remain, `ok` is preserved -/
  takeOk_ok : p.buf.Wf → n ≤ p.stream.length → q.buf.ok = p.buf.ok
  /-- when at least `n` bits remain, `res` holds those `n` bits -/
  takeOk_bits : p.buf.Wf → n ≤ p.stream.length → BitBuf.toBits res n = p.stream.take n
  /-- when at least `n` bits remain, the remaining stream drops `n` bits -/
  takeOk_stream : p.buf.Wf → n ≤ p.stream.length → q.stream = p.stream.drop n
  /-- when fewer than `n` bits remain, `ok` becomes false -/
  takeShort_ok : p.buf.Wf → p.stream.length < n → q.buf.ok = false
  /-- when fewer than `n` bits remain, `res = 0` -/
  takeShort_val : p.buf.Wf → p.stream.length < n → res = 0
  /-- when fewer than `n` bits remain, the cursor reaches its upper bound -/
  takeShort_lo : p.buf.Wf → p.stream.length < n → q.win.lo = q.win.hi
  /-- when fewer than `n` bits remain, the stream is unchanged -/
  takeShort_stream : p.buf.Wf → p.stream.length < n → q.stream = p.stream

/-- Reindex a `BitBuf.Took` postcondition along a `PosSpan`. -/
public theorem tookAt_of {d : Slice UInt8} (s : PosSpan d) {b b' n res}
    (h : BitBuf.Took s.d' s.w b n res s.a b') :
    TookAt (BitPos.of d s.c b) (BitPos.of d s.c' b') n res := by
  have hst : BitBuf.stream (Window.rest s.d' s.w) b = (BitPos.of d s.c b).stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.wLo, s.wHi]
  have hst' : BitBuf.stream (Window.rest s.d' s.a) b' = (BitPos.of d s.c' b').stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.c'Lo, s.c'Hi]
  refine
    ⟨h.okMono, by rw [s.c'Hi, h.hi, s.wHi], h.wf, fun hwf hle => (h.takeOk hwf (by rwa [hst])).1,
      fun hwf hle => by
      rw [← hst]
      exact (h.takeOk hwf (by rwa [hst])).2.1, fun hwf hle => by
      rw [← hst, ← hst']
      exact (h.takeOk hwf (by rwa [hst])).2.2, fun hwf hlt => (h.takeShort hwf (by rwa [hst])).1,
      fun hwf hlt => (h.takeShort hwf (by rwa [hst])).2.1, fun hwf hlt => by
      obtain ⟨_, _, hrest⟩ := h.takeShort hwf (by rwa [hst])
      rw [s.c'Lo, s.c'Hi]
      exact hrest.1, fun hwf hlt => by
      obtain ⟨_, _, hrest⟩ := h.takeShort hwf (by rwa [hst])
      rw [← hst, ← hst']
      exact hrest.2⟩

/-- `TookAt` matches `Spec.readBits` when at least `n` bits remain. -/
public theorem TookAt.readBits {d n v} {p q : BitPos d} (ht : TookAt p q n v) (hwf : p.buf.Wf)
    (hv : v < 2 ^ n) (hle : n ≤ p.stream.length) :
    Spec.readBits n p.stream = some ⟨v, q.stream⟩ := by
  rw [readBits_of_toBits n _ v hle hv (ht.takeOk_bits hwf hle), ht.takeOk_stream hwf hle]

/-- `TookAt` with `q.buf.ok = true` implies at least `n` bits remained and matches `Spec.readBits`. -/
public theorem TookAt.readBits_of_ok {d n v} {p q : BitPos d} (ht : TookAt p q n v) (hwf : p.buf.Wf)
    (hv : v < 2 ^ n) (hok : q.buf.ok = true) : Spec.readBits n p.stream = some ⟨v, q.stream⟩ := by
  rcases Nat.lt_or_ge p.stream.length n with hlt | hle
  · rw [ht.takeShort_ok hwf hlt] at hok
    exact absurd hok (by decide)
  · exact ht.readBits hwf hv hle

/-- `TookAt` with a nonzero result implies at least `n` bits remained. -/
private theorem TookAt.le_of_ne_zero {d n v} {p q : BitPos d} (ht : TookAt p q n v) (hwf : p.buf.Wf)
    (hne : v ≠ 0) : n ≤ p.stream.length := by
  rcases Nat.lt_or_ge p.stream.length n with hlt | hle
  · exact absurd (ht.takeShort_val hwf hlt) hne
  · exact hle

/-- `TookAt` preserves `ok = false`. -/
public theorem TookAt.ok_false {d n v} {p q : BitPos d} (ht : TookAt p q n v)
    (hf : p.buf.ok = false) : q.buf.ok = false :=
  Bool.eq_false_iff.mpr fun h => by
    rw [ht.okMono h] at hf
    cases hf

/-- `TookAt` matches `Spec.readExtra` when at least `extra` bits remain. -/
public theorem TookAt.readExtra {d base extra v} {p q : BitPos d} (ht : TookAt p q extra v)
    (hwf : p.buf.Wf) (hv : v < 2 ^ extra) (hle : extra ≤ p.stream.length) :
    Spec.readExtra base extra p.stream = some ⟨base + v, q.stream⟩ := by
  simp only [Spec.readExtra, ht.readBits hwf hv hle, Option.map_some]

/-- `TookAt` with `q.buf.ok = true` matches `Spec.readExtra`. -/
private theorem TookAt.readExtra_of_ok {d base extra v} {p q : BitPos d} (ht : TookAt p q extra v)
    (hwf : p.buf.Wf) (hv : v < 2 ^ extra) (hok : q.buf.ok = true) :
    Spec.readExtra base extra p.stream = some ⟨base + v, q.stream⟩ := by
  simp only [Spec.readExtra, ht.readBits_of_ok hwf hv hok, Option.map_some]

/-- Valid bit-buffer precondition at a bit position `p`. This is proof-only evidence. -/
private structure BufOk {d : Slice UInt8} (p : BitPos d) : Prop where
  /-- bit buffer is well-formed -/
  wf : p.buf.Wf
  /-- bit buffer has not signaled an error -/
  ok : p.buf.ok = true

/-- When `Spec.readExtra` succeeds on a valid bit buffer, `TookAt` preserves `ok` and matches `r`. -/
private theorem TookAt.readExtra_of_some {d base extra v r} {p q : BitPos d}
    (ht : TookAt p q extra v) (hp : BufOk p) (hv : v < 2 ^ extra)
    (hr : Spec.readExtra base extra p.stream = some r) :
    q.buf.ok = true ∧ r = ⟨base + v, q.stream⟩ := by
  rcases Nat.lt_or_ge p.stream.length extra with hlt | hle
  · rw [(readExtra_eq_none_iff (base := base) (extra := extra)).mpr hlt] at hr
    cases hr
  · have hex := ht.readExtra (base := base) hp.wf hv hle
    have hok := ht.takeOk_ok hp.wf hle
    rw [hex] at hr
    cases hr
    exact ⟨by rw [hok, hp.ok], rfl⟩

/-- `TookAt` of 8 bits matches `Spec.readBytes 1` when at least 8 bits remain. -/
private theorem TookAt.readBytes_one {d v} {p q : BitPos d} (ht : TookAt p q 8 v) (hwf : p.buf.Wf)
    (hv : v < 2 ^ 8) (hle : 8 ≤ p.stream.length) :
    Spec.readBytes 1 p.stream = some ⟨[UInt8.ofNat v], q.stream⟩ := by
  simp [Spec.readBytes, ht.readBits hwf hv hle]

/-- Uniformly step `Spec.readBits` over `p.stream ++ more` when either `more = []` or enough bits
already lie in `p.stream`. -/
private theorem TookAt.readBits_cases_append {d n v more} {p q : BitPos d} (ht : TookAt p q n v)
    (hwf : p.buf.Wf) (hv : v < 2 ^ n) (hmode : more = [] ∨ n ≤ p.stream.length) :
    Spec.readBits n (p.stream ++ more) = none ∨
      (Spec.readBits n (p.stream ++ more) = some ⟨v, q.stream ++ more⟩ ∧
        q.buf.ok = p.buf.ok ∧ q.stream.length + n = p.stream.length) := by
  rcases Nat.lt_or_ge p.stream.length n with hlt | hle
  · rcases hmode with rfl | hge
    · exact Or.inl (by simpa using (readBits_eq_none_iff n p.stream).mpr hlt)
    · omega
  · have hr := ht.readBits hwf hv hle
    have hl := readBits_rest_length n _ hr
    exact Or.inr ⟨readBits_append n hr, ht.takeOk_ok hwf hle, hl⟩

/-- Uniformly step `Spec.readExtra` over `p.stream ++ more` when either `more = []` or enough bits
already lie in `p.stream`. -/
private theorem TookAt.readExtra_cases_append {d base extra v more} {p q : BitPos d}
    (ht : TookAt p q extra v) (hwf : p.buf.Wf) (hv : v < 2 ^ extra)
    (hmode : more = [] ∨ extra ≤ p.stream.length) :
    Spec.readExtra base extra (p.stream ++ more) = none ∨
      (Spec.readExtra base extra (p.stream ++ more) = some ⟨base + v, q.stream ++ more⟩ ∧
        q.buf.ok = p.buf.ok ∧ q.stream.length + extra = p.stream.length) := by
  rcases ht.readBits_cases_append hwf hv hmode with hnone | ⟨hr, hok, hl⟩
  · exact Or.inl (by simp [Spec.readExtra, hnone])
  · exact Or.inr ⟨by simp [Spec.readExtra, hr], hok, hl⟩

/-- Uniformly step `Spec.decodeSymbol` over `p.stream ++ more` when either `more = []` or at least
15 bits already lie in `p.stream`. -/
private theorem DecodedAt.decode_cases_append {d lens res more} {p q : BitPos d}
    (hd : DecodedAt p q lens res) (hwf : p.buf.Wf) (hmode : more = [] ∨ 15 ≤ p.stream.length) :
    Spec.decodeSymbol lens (p.stream ++ more) = none ∨
      (Spec.decodeSymbol lens (p.stream ++ more) = some ⟨res, q.stream ++ more⟩ ∧
        q.buf.ok = p.buf.ok ∧ p.stream.length ≤ q.stream.length + 15) := by
  cases hs : Spec.decodeSymbol lens p.stream with
  | none =>
    rcases hmode with rfl | h15
    · exact Or.inl (by simpa using hs)
    · exact Or.inl (decodeSymbol_none_append more h15 hs)
  | some t =>
    have hok := hd.decodeOk_ok hwf t hs
    have hval := hd.decodeOk_val hwf t hs
    have hrest := hd.decodeOk_rest hwf t hs
    have hbd := decodeSymbol_len_bounds hs
    refine
      Or.inr
        ⟨?_, hok, by
          rw [hrest]
          omega⟩
    rw [decodeSymbol_append hs, hval, hrest]

public theorem slice_list_of_ite {d' d : Slice UInt8}
    (h :
      if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
      else d'.toList = List.take d.toList.length (List.drop 0 (Vector.toList d.toVector))) :
    d'.toList = d.toList := by simpa only [Slice.toList_toVector, and_self, ↓reduceIte] using h

public theorem window_pack_bounds {d d' : Slice UInt8} {c : Window 0 d.len} (w' : Window c.lo c.hi)
    (hd : d'.toList = d.toList) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ d'.len ∧ d'.len ≤ sizeMax := by
  have := c.inside
  have := w'.inside
  simp only [Slice.len, hd] at *
  omega

public theorem window_pack_bounds_ite {d d' : Slice UInt8} {c : Window 0 d.len}
    (w' : Window c.lo c.hi)
    (hd :
      if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
      else d'.toList = List.take d.toList.length (List.drop 0 (Vector.toList d.toVector))) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ d'.len ∧ d'.len ≤ sizeMax :=
  window_pack_bounds w' (slice_list_of_ite hd)

public theorem window_repack_bounds {d d' : Slice UInt8} {c : Window 0 d.len}
    {w' : Window c.lo c.hi} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    (hw : w.lo = w'.lo ∧ w.hi = w'.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ sizeMax := by
  have := c.inside
  have := w'.inside
  have := a.inside
  omega

/-- `RepeatedAt p q sym rep` records reading the repeat-count extra bits for symbol `sym ∈ 16..18`
from bit position `p` to `q`, yielding repeat count `rep ∈ 3..138`. This is proof-only evidence. -/
public structure RepeatedAt {d : Slice UInt8} (p q : BitPos d) (sym rep : Nat) : Prop where
  /-- repeat count is at least 3 -/
  lo_ge : 3 ≤ rep
  /-- repeat count is at most 138 -/
  hi_le : rep ≤ 138
  /-- window upper bound stays unchanged -/
  hi : q.win.hi = p.win.hi
  /-- bit-buffer well-formedness is preserved -/
  wf : p.buf.Wf → q.buf.Wf
  /-- `ok = true` after reading implies `ok = true` before -/
  okMono : q.buf.ok = true → p.buf.ok = true
  /-- when `Spec.readExtra` succeeds, `ok` is preserved -/
  repOk_ok :
    p.buf.Wf →
      ∀ r, Spec.readExtra (repeatBase sym) (repeatBits sym) p.stream = some r → q.buf.ok = p.buf.ok
  /-- when `Spec.readExtra` succeeds, `rep = r.value` -/
  repOk_val :
    p.buf.Wf →
      ∀ r, Spec.readExtra (repeatBase sym) (repeatBits sym) p.stream = some r → rep = r.value
  /-- when `Spec.readExtra` succeeds, `q.stream = r.rest` -/
  repOk_rest :
    p.buf.Wf →
      ∀ r, Spec.readExtra (repeatBase sym) (repeatBits sym) p.stream = some r → q.stream = r.rest
  /-- when `Spec.readExtra` fails, `q.buf.ok = false` -/
  repErr :
    p.buf.Wf → Spec.readExtra (repeatBase sym) (repeatBits sym) p.stream = none → q.buf.ok = false

/-- Build a `RepeatedAt` witness from a `TookAt` witness for `repeatBits sym`. -/
public theorem repeatedAt_of_took {d} {p q : BitPos d} {sym v} (hv : v < 2 ^ repeatBits sym)
    (htk : TookAt p q (repeatBits sym) v) : RepeatedAt p q sym (repeatBase sym + v) := by
  have hmax : 2 ^ repeatBits sym ≤ 128 :=
    Nat.pow_le_pow_right (by decide) (repeatBits_le (sym := sym))
  have hbc := repeatBase_cases (sym := sym)
  have hstep :
    ∀ (hwf : p.buf.Wf) r,
      Spec.readExtra (repeatBase sym) (repeatBits sym) p.stream = some r →
        repeatBits sym ≤ p.stream.length ∧ r = ⟨repeatBase sym + v, q.stream⟩ := by
    intro hwf r hr
    rcases Nat.lt_or_ge p.stream.length (repeatBits sym) with hlt | hle
    · rw [(readExtra_eq_none_iff (base := repeatBase sym) (extra := repeatBits sym)).mpr hlt] at hr
      cases hr
    · have hexr := htk.readExtra (base := repeatBase sym) hwf hv hle
      rw [hexr] at hr
      cases hr
      exact ⟨hle, rfl⟩
  refine
    ⟨by omega, by omega, htk.hi, htk.wf, htk.okMono, fun hwf r hr =>
      htk.takeOk_ok hwf (hstep hwf r hr).1, fun hwf r hr => by rw [(hstep hwf r hr).2],
      fun hwf r hr => by rw [(hstep hwf r hr).2], fun hwf hn =>
      htk.takeShort_ok hwf ((readExtra_eq_none_iff).mp hn)⟩

end Millipede.Examples.Deflate

end

public section

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-- Per-code-length-table agreement in `ReadLengthsInv` while the loop is still running.
This is proof-only evidence. -/
private structure ReadLengthsRun {d : Slice UInt8} (p0 p' : BitPos d) (cl : List Nat)
    (total i : Nat) (lens' : Arr UInt8 320) : Prop where
  /-- window upper bound stays unchanged -/
  hi : p'.win.hi = p0.win.hi
  /-- well-formedness is preserved -/
  wf : p0.buf.Wf → p'.buf.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : p'.buf.ok = true → p0.buf.ok = true
  /-- `ok = false` before implies `ok = false` after -/
  okFalse : p0.buf.Wf → p0.buf.ok = false → p'.buf.ok = false
  /-- when `p'.buf.ok = true`, the remaining stream does not grow -/
  okLenLe : p0.buf.Wf → p0.buf.ok = true → p'.buf.ok = true → p'.stream.length ≤ p0.stream.length
  /-- when `p'.buf.ok = true`, the remaining spec matches from `p'` -/
  okEval :
    p0.buf.Wf →
      p0.buf.ok = true →
      p'.buf.ok = true →
      Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream =
        Spec.readLengths cl total (p'.stream.length + 1) (rawLens lens' i) p'.stream
  /-- when `p'.buf.ok = false`, the spec returns `none` -/
  errEq :
    p0.buf.Wf →
      p0.buf.ok = true →
      p'.buf.ok = false → Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = none

/-- Per-code-length-table agreement in `ReadLengthsInv` after an early `false` return.
This is proof-only evidence. -/
private structure ReadLengthsFail {d : Slice UInt8} (p0 p' : BitPos d) (cl : List Nat)
    (total : Nat) : Prop where
  /-- window upper bound stays unchanged -/
  hi : p'.win.hi = p0.win.hi
  /-- well-formedness is preserved -/
  wf : p0.buf.Wf → p'.buf.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : p'.buf.ok = true → p0.buf.ok = true
  /-- `ok = false` before implies `ok = false` after -/
  okFalse : p0.buf.Wf → p0.buf.ok = false → p'.buf.ok = false
  /-- either the input was already bad or the spec returns `none` -/
  failed :
    p0.buf.Wf →
      p0.buf.ok = false ∨ Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = none

/-- Running-state payload of `ReadLengthsInvBody`. This is proof-only evidence. -/
private structure ReadLengthsRunning (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (total step i : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) : Prop where
  /-- written count does not exceed `total` -/
  iLe : i ≤ total
  /-- loop progress bound before finishing -/
  stepLe : i < total → step ≤ i
  /-- written lengths are all below 16 -/
  lt16 : ∀ j (hj : j < 320), j < i → (k'.lens[j]'hj).toNat < 16
  /-- specification agreement for every modeled code-length table -/
  spec :
    ∀ cl, Models k.dist cl → ReadLengthsRun (BitPos.of d c b) (BitPos.of d c' b') cl total i k'.lens

/-- Structured body of `ReadLengthsInv`. This is proof-only evidence. -/
private structure ReadLengthsInvBody (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (total step i : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) (res : Option Bool) :
    Prop where
  /-- length table unchanged -/
  lenTab : k'.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k'.distTab = k.distTab
  /-- code-length Huffman table unchanged -/
  dist : k'.dist = k.dist
  /-- running state when no early return has fired -/
  onNone : res = none → ReadLengthsRunning d c b k total step i c' b' k'
  /-- any early return value is `false` -/
  onSome_false : ∀ r, res = some r → r = false
  /-- early return establishes `ReadLengthsFail` for every modeled code-length table -/
  onSome_fail :
    ∀ r,
      res = some r →
        ∀ cl, Models k.dist cl → ReadLengthsFail (BitPos.of d c b) (BitPos.of d c' b') cl total

@[irreducible]
public def ReadLengthsInv (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (total step i : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) (res : Option Bool) :
    Prop :=
  ReadLengthsInvBody d c b k total step i c' b' k' res

public theorem readLengths_i_le {d c b k total step i c' b' k'}
    (h : ReadLengthsInv d c b k total step i c' b' k' none) : i ≤ total := by
  rw [ReadLengthsInv] at h
  exact (h.onNone rfl).iLe

public theorem readLengths_skip {d c b k total step i c' b' k' r}
    (h : ReadLengthsInv d c b k total step i c' b' k' (some r)) :
    ReadLengthsInv d c b k total (step + 1) i c' b' k' (some r) := by
  rw [ReadLengthsInv] at h ⊢
  exact ⟨h.lenTab, h.distTab, h.dist, (fun hr => by cases hr), h.onSome_false, h.onSome_fail⟩

public theorem readLengths_base {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k : Codes}
    {total : Nat} : ReadLengthsInv d c b k total 0 0 c.start b k none := by
  rw [ReadLengthsInv]
  refine ⟨rfl, rfl, rfl, fun _ => ?_, (fun _ h => by cases h), fun _ h => by cases h⟩
  refine
    ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _), fun cl _ =>
      ⟨Window.start_hi c, id, id, fun _ hf => hf, fun _ _ _ => Nat.le_refl _, fun _ _ _ => by
        simp only [rawLens, List.range_zero, List.map_nil]
        rfl, fun _ hb0 hf => by
        rw [hb0] at hf
        cases hf⟩⟩

public theorem readLengths_break {d c b k total step i c' b' k' res}
    (h : ReadLengthsInv d c b k total step i c' b' k' res) (hdone : total ≤ i ∨ total ≤ step) :
    ReadLengthsInv d c b k total 320 i c' b' k' res := by
  rw [ReadLengthsInv] at h ⊢
  refine ⟨h.lenTab, h.distTab, h.dist, fun hr => ?_, h.onSome_false, h.onSome_fail⟩
  have hrun := h.onNone hr
  have hi_le := hrun.iLe
  have hieq : i = total := by
    rcases hdone with hti | hts
    · omega
    · by_cases hlt : i < total
      · have := hrun.stepLe hlt
        omega
      · omega
  exact ⟨hrun.iLe, fun hlt => absurd hieq (by omega), hrun.lt16, hrun.spec⟩

/-- Per-table failure frame for `readLengths_step_fail`. This is proof-only evidence. -/
private structure ReadLengthsFailFrame {d : Slice UInt8} (p' p'' : BitPos d) (cl : List Nat)
    (total i : Nat) (lens' : Arr UInt8 320) : Prop where
  /-- window upper bound stays unchanged -/
  hi : p''.win.hi = p'.win.hi
  /-- well-formedness is preserved -/
  wf : p'.buf.Wf → p''.buf.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : p''.buf.ok = true → p'.buf.ok = true
  /-- spec returns `none` from `p'` -/
  isNone :
    p'.buf.Wf →
      p'.buf.ok = true →
      Spec.readLengths cl total (p'.stream.length + 1) (rawLens lens' i) p'.stream = none

/-- Shared failure-exit builder for `Inflate.readLengths`. -/
private theorem readLengths_step_fail {d c b k total step i c' b' k' c'' b''}
    (hinv : ReadLengthsInv d c b k total step i c' b' k' none)
    (hframe :
      ∀ cl,
        Models k.dist cl →
          ReadLengthsFailFrame (BitPos.of d c' b') (BitPos.of d c'' b'') cl total i k'.lens) :
    ReadLengthsInv d c b k total 320 i c'' b'' k' (some false) := by
  rw [ReadLengthsInv] at hinv ⊢
  have hrun := hinv.onNone rfl
  refine
    ⟨hinv.lenTab, hinv.distTab, hinv.dist, (fun h0 => by cases h0), fun r hr => by
      cases hr
      rfl, fun r hr cl hm => ?_⟩
  cases hr
  have hf := hframe cl hm
  have hs := hrun.spec cl hm
  refine
    ⟨hf.hi.trans hs.hi, fun hw => hf.wf (hs.wf hw), fun ho => hs.okMono (hf.okMono ho),
      (fun _ hf0 =>
        Bool.eq_false_iff.mpr fun h2 => by
          have := hs.okMono (hf.okMono h2)
          rw [hf0] at this
          cases this),
      fun hw => ?_⟩
  by_cases hb0 : b.ok = true
  · right
    cases hb1 : b'.ok
    · exact hs.errEq hw hb0 hb1
    · rw [hs.okEval hw hb0 hb1]
      exact hf.isNone (hs.wf hw) hb1
  · exact Or.inl (Bool.eq_false_iff.mpr hb0)

/-- Decoded symbol step in `Inflate.readLengths`. This is proof-only evidence. -/
public structure ReadLengthsDecStep {d : Slice UInt8} {lo hi : Nat} (c' c'' : Window lo hi)
    (b' b'' : BitBuf) (k' : Codes) (total i sym : Nat) : Prop where
  /-- loop index is below `total` -/
  ltTotal : i < total
  /-- symbol decode from `c', b'` to `c'', b''` -/
  dec : ∀ cl, Models k'.dist cl → DecodedAt (BitPos.of d c' b') (BitPos.of d c'' b'') cl sym

/-- Literal code-length step payload for `readLengths_step_lit`. This is proof-only evidence. -/
public structure ReadLengthsLit (total sym : Nat) (b'' : BitBuf) (v : UInt8) : Prop where
  /-- `total` fits in the 320-entry length buffer -/
  totalLe : total ≤ 320
  /-- bit buffer stayed `ok` after decoding -/
  ok : b''.ok = true
  /-- decoded length symbol is a literal (`< 16`) -/
  symLt : sym < 16
  /-- stored byte equals `sym` -/
  valEq : v.toNat = sym

/-- Invalid repeat-previous-at-zero payload for `readLengths_step_zeroErr`.
This is proof-only evidence. -/
public structure ReadLengthsZeroErr (i sym : Nat) (b'' : BitBuf) : Prop where
  /-- bit buffer stayed `ok` after decoding -/
  ok : b''.ok = true
  /-- decoded symbol is `16` -/
  symEq : sym = 16
  /-- no previous code length exists (`i = 0`) -/
  iZero : i = 0

public theorem readLengths_step_decErr {d c b k total step i c' b' k' c'' b'' sym}
    (hinv : ReadLengthsInv d c b k total step i c' b' k' none)
    (hstep : ReadLengthsDecStep (d := d) c' c'' b' b'' k' total i sym)
    (herr : b''.ok = false ∨ sym > 18) :
    ReadLengthsInv d c b k total 320 i c'' b'' k' (some false) := by
  have hdist : k'.dist = k.dist := by
    have h := hinv
    rw [ReadLengthsInv] at h
    exact h.dist
  refine readLengths_step_fail hinv fun cl hm => ?_
  have hd :=
    hstep.dec cl
      (by
        rw [hdist]
        exact hm)
  refine ⟨hd.hi, hd.wf, hd.okMono, fun hw hb1 => ?_⟩
  have hnot : ¬total ≤ (rawLens k'.lens i).length := by
    simp [rawLens]
    exact hstep.ltTotal
  rw [Spec.readLengths]
  simp only [hnot, reduceIte, Option.bind_eq_bind]
  cases hds : Spec.decodeSymbol cl (BitPos.of d c' b').stream with
  | none => rfl
  | some t =>
    rcases herr with hbf | hsgt
    · rw [hd.decodeOk_ok hw t hds, hb1] at hbf
      cases hbf
    · have hval := hd.decodeOk_val hw t hds
      simp [show ¬t.value < 16 by omega, show t.value ≠ 16 by omega, show t.value ≠ 17 by omega,
        show t.value ≠ 18 by omega]

public theorem readLengths_step_lit {d c b k total step i c' b' k' c'' b'' sym v}
    (hinv : ReadLengthsInv d c b k total step i c' b' k' none)
    (hstep : ReadLengthsDecStep (d := d) c' c'' b' b'' k' total i sym)
    (hlit : ReadLengthsLit total sym b'' v) :
    ReadLengthsInv d c b k total (step + 1) (i + 1) c'' b''
      { k' with
        lens :=
          k'.lens.set i v
            (by
              have := hstep.ltTotal
              have := hlit.totalLe
              omega) }
      none := by
  rw [ReadLengthsInv] at hinv ⊢
  have ht := hlit.totalLe
  have hb2 := hlit.ok
  have hrun := hinv.onNone rfl
  have hi := hstep.ltTotal
  refine
    ⟨hinv.lenTab, hinv.distTab, hinv.dist, fun _ => ?_, (fun _ h0 => by cases h0), fun _ h0 => by
      cases h0⟩
  refine
    ⟨by omega, fun _ => by
      have := hrun.stepLe hi
      omega, fun j hj hlt => ?_, fun cl hm => ?_⟩
  · by_cases heq : j = i
    · subst heq
      simp [Vector.getElem_set_self, hlit.valEq, hlit.symLt]
    · dsimp only
      rw [Vector.getElem_set_ne (by omega) hj (by omega)]
      exact hrun.lt16 j hj (by omega)
  · have hd := hstep.dec cl (by simpa only [hinv.dist] using hm)
    have hs := hrun.spec cl hm
    refine
      ⟨hd.hi.trans hs.hi, fun hw => hd.wf (hs.wf hw), fun ho => hs.okMono (hd.okMono ho),
        fun _ hf => absurd (hs.okMono (hd.okMono hb2)) (Bool.eq_false_iff.mp hf), fun hw hb0 _ =>
        ?_, fun hw hb0 _ => ?_, fun _ _ hf => by simp [hb2] at hf⟩
    · have hsle := hs.okLenLe hw hb0 (hd.okMono hb2)
      obtain ⟨hit⟩ := hd.of_ok (hs.wf hw) hb2
      have hpos := decodeFrom_pos_len cl 15 0 0 _ hit.t hit.hdec
      rw [hit.hrest]
      omega
    · have hseq := hs.okEval hw hb0 (hd.okMono hb2)
      obtain ⟨hit⟩ := hd.of_ok (hs.wf hw) hb2
      have hpos := decodeFrom_pos_len cl 15 0 0 _ hit.t hit.hdec
      have hnot : ¬total ≤ (rawLens k'.lens i).length := by simpa [rawLens] using hi
      have hgood := hlit.symLt
      have hv := hlit.valEq
      have htv : hit.t.value = v.toNat := by
        have := hit.hval
        omega
      have hpos' : (BitPos.of d c'' b'').stream.length < (BitPos.of d c' b').stream.length := by
        rw [hit.hrest]
        exact hpos
      rw [hseq]
      conv =>
        lhs
        rw [Spec.readLengths]
      simp only [hnot, reduceIte, Option.bind_eq_bind, hit.hdec, Option.bind_some,
        show hit.t.value < 16 by omega, reduceIte]
      rw [htv, ← rawLens_succ (by omega : i < 320), ← hit.hrest]
      exact (readLengths_fuel_mono cl total (Nat.le_refl _) hpos').symm

public theorem readLengths_step_zeroErr {d c b k total step i c' b' k' c'' b'' sym}
    (hinv : ReadLengthsInv d c b k total step i c' b' k' none)
    (hstep : ReadLengthsDecStep (d := d) c' c'' b' b'' k' total i sym)
    (hbad : ReadLengthsZeroErr i sym b'') :
    ReadLengthsInv d c b k total 320 i c'' b'' k' (some false) := by
  have hdist : k'.dist = k.dist := by
    have h := hinv
    rw [ReadLengthsInv] at h
    exact h.dist
  refine readLengths_step_fail hinv fun cl hm => ?_
  have hd :=
    hstep.dec cl
      (by
        rw [hdist]
        exact hm)
  refine ⟨hd.hi, hd.wf, hd.okMono, fun hw _ => ?_⟩
  have hnot : ¬total ≤ (rawLens k'.lens i).length := by
    simp [rawLens]
    exact hstep.ltTotal
  rw [Spec.readLengths]
  simp only [hnot, reduceIte, Option.bind_eq_bind]
  obtain ⟨hit⟩ := hd.of_ok hw hbad.ok
  have ht16 : hit.t.value = 16 := by
    have := hit.hval
    have := hbad.symEq
    omega
  simp [hit.hdec, ht16, hbad.iZero, rawLens]

public theorem readLengths_gt_none {cl : List Nat} {total fuel : Nat} {acc : List Nat}
    {bits : List Bool} (hgt : total < acc.length) :
    Spec.readLengths cl total (fuel + 1) acc bits = none := by
  simp only [Spec.readLengths, show total ≤ acc.length by omega, reduceIte]
  simp [show acc.length ≠ total by omega]

/-- Index and symbol bounds for a repeat symbol `16..18` in `Spec.readLengths`.
This is proof-only evidence. -/
private structure RepeatSymBounds (total i sym : Nat) : Prop where
  /-- loop index is below `total` -/
  ltTotal : i < total
  /-- `total` fits in the 320-entry length buffer -/
  totalLe : total ≤ 320
  /-- symbol is at least `16` -/
  symGe : 16 ≤ sym
  /-- symbol is at most `18` -/
  symLe : sym ≤ 18
  /-- symbol `16` requires a previous entry (`0 < i`) -/
  pos16 : sym = 16 → 0 < i

/-- Decoded repeat symbol and successful `Spec.readExtra` result. This is proof-only evidence. -/
private structure RepeatEvalHit (cl : List Nat) (sym : Nat) (bits : List Bool)
    (t r : Spec.Taken Nat) : Prop where
  /-- code-length symbol decoded to `t` -/
  dec : Spec.decodeSymbol cl bits = some t
  /-- `sym = t.value` -/
  valEq : sym = t.value
  /-- extra repeat-count bits decoded to `r` -/
  extra : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = some r

/-- Decoded repeat symbol whose `Spec.readExtra` failed. This is proof-only evidence. -/
private structure RepeatEvalMiss (cl : List Nat) (sym : Nat) (bits : List Bool)
    (t : Spec.Taken Nat) : Prop where
  /-- code-length symbol decoded to `t` -/
  dec : Spec.decodeSymbol cl bits = some t
  /-- `sym = t.value` -/
  valEq : sym = t.value
  /-- extra repeat-count bits failed -/
  extraNone : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = none

/-- Unfold one repeat-symbol (`16..18`) step of `Spec.readLengths` when `readExtra` returns `r`. -/
private theorem readLengths_repeat_eval_some {cl lens total i sym val bits t r}
    (h1 : RepeatSymBounds total i sym)
    (hval :
      val =
        if sym = 16 then
          (lens[i - 1]'(by
                have := h1.ltTotal; have := h1.totalLe; omega)).toNat
        else 0)
    (h2 : RepeatEvalHit cl sym bits t r) :
    Spec.readLengths cl total (bits.length + 1) (rawLens lens i) bits =
      Spec.readLengths cl total bits.length (rawLens lens i ++ List.replicate r.value val)
        r.rest := by
  have hlt := h1.ltTotal
  have htle := h1.totalLe
  have h16ge := h1.symGe
  have h18le := h1.symLe
  have htv_eq := h2.valEq
  have hnot : ¬total ≤ (rawLens lens i).length := by
    simp [rawLens]
    exact hlt
  have hn16 : ¬t.value < 16 := by omega
  conv =>
    lhs
    rw [Spec.readLengths]
  simp only [hnot, reduceIte, Option.bind_eq_bind, h2.dec, Option.bind_some, hn16]
  rcases show sym = 16 ∨ sym = 17 ∨ sym = 18 by omega with h16 | h17 | h18
  · have hgl := rawLens_getLast? (lens := lens) (h1.pos16 h16) (by omega)
    have hr' : Spec.readExtra 3 2 t.rest = some r := by
      simpa [h16, repeatBase, repeatBits] using h2.extra
    have hval' : val = (lens[i - 1]'(by omega)).toNat := by simp [hval, h16]
    have htv : t.value = 16 := by omega
    simp [htv, hgl, hr', hval']
  · have hr' : Spec.readExtra 3 3 t.rest = some r := by
      simpa [h17, repeatBase, repeatBits] using h2.extra
    have hval' : val = 0 := by simp [hval, h17]
    have htv : t.value = 17 := by omega
    simp [htv, hr', hval']
  · have hr' : Spec.readExtra 11 7 t.rest = some r := by
      simpa [h18, repeatBase, repeatBits] using h2.extra
    have hval' : val = 0 := by simp [hval, h18]
    have htv : t.value = 18 := by omega
    simp [htv, hr', hval']

/-- Unfold one repeat-symbol (`16..18`) step of `Spec.readLengths` when `readExtra` fails. -/
private theorem readLengths_repeat_eval_none {cl lens total i sym bits t}
    (h1 : RepeatSymBounds total i sym) (h2 : RepeatEvalMiss cl sym bits t) :
    Spec.readLengths cl total (bits.length + 1) (rawLens lens i) bits = none := by
  have hlt := h1.ltTotal
  have htle := h1.totalLe
  have h16ge := h1.symGe
  have h18le := h1.symLe
  have htv_eq := h2.valEq
  have hnot : ¬total ≤ (rawLens lens i).length := by
    simp [rawLens]
    exact hlt
  have hn16 : ¬t.value < 16 := by omega
  rw [Spec.readLengths]
  simp only [hnot, reduceIte, Option.bind_eq_bind, h2.dec, Option.bind_some, hn16]
  rcases show sym = 16 ∨ sym = 17 ∨ sym = 18 by omega with h16 | h17 | h18
  · have hgl := rawLens_getLast? (lens := lens) (h1.pos16 h16) (by omega)
    have hr' : Spec.readExtra 3 2 t.rest = none := by
      simpa [h16, repeatBase, repeatBits] using h2.extraNone
    have htv : t.value = 16 := by omega
    simp [htv, hgl, hr']
  · have hr' : Spec.readExtra 3 3 t.rest = none := by
      simpa [h17, repeatBase, repeatBits] using h2.extraNone
    have htv : t.value = 17 := by omega
    simp [htv, hr']
  · have hr' : Spec.readExtra 11 7 t.rest = none := by
      simpa [h18, repeatBase, repeatBits] using h2.extraNone
    have htv : t.value = 18 := by omega
    simp [htv, hr']

/-- Decoded repeat symbol (`16..18`) across all modeled code-length tables in `Inflate.readLengths`.
This is proof-only evidence. -/
public structure ReadLengthsRepStep {d : Slice UInt8} (c : Window 0 d.len)
    (c' c'' : Window c.lo c.hi) (b' b'' : BitBuf) (k' : Codes) (total i sym : Nat) : Prop where
  /-- `total` fits in the 320-entry length buffer -/
  totalLe : total ≤ 320
  /-- loop index is below `total` -/
  ltTotal : i < total
  /-- symbol decode from `c', b'` to `c'', b''` -/
  dec :
    ∀ cl,
      Models k'.dist cl →
        DecodedAt (BitPos.of d c' b') (BitPos.of d (lo := c.lo) (hi := c.hi) c'' b'') cl sym
  /-- bit buffer stayed `ok` after decoding -/
  ok : b''.ok = true
  /-- symbol is at least `16` -/
  symGe : 16 ≤ sym
  /-- symbol is at most `18` -/
  symLe : sym ≤ 18
  /-- symbol `16` requires a previous entry (`0 < i`) -/
  pos16 : sym = 16 → 0 < i

/-- Single-table repeat-symbol step for `readLengths_step_repOk_spec`.
This is proof-only evidence. -/
private structure ReadLengthsRepSingle {d : Slice UInt8} (c : Window 0 d.len)
    (c' c'' : Window c.lo c.hi) (b' b'' : BitBuf) (cl : List Nat) (total i sym : Nat) : Prop where
  /-- `total` fits in the 320-entry length buffer -/
  totalLe : total ≤ 320
  /-- loop index is below `total` -/
  ltTotal : i < total
  /-- symbol decode for `cl` -/
  dec :
    DecodedAt (BitPos.of d (lo := c.lo) (hi := c.hi) c' b')
      (BitPos.of d (lo := c.lo) (hi := c.hi) c'' b'') cl sym
  /-- bit buffer stayed `ok` after decoding -/
  ok : b''.ok = true
  /-- symbol is at least `16` -/
  symGe : 16 ≤ sym
  /-- symbol is at most `18` -/
  symLe : sym ≤ 18
  /-- symbol `16` requires a previous entry (`0 < i`) -/
  pos16 : sym = 16 → 0 < i

/-- Repeat-fill postcondition payload for `readLengths_step_repOk`. This is proof-only evidence. -/
public structure ReadLengthsRepFill (lens lens''' : Arr UInt8 320) (total i sym rep : Nat)
    (val : UInt8) (hi : i < total) (ht : total ≤ 320) : Prop where
  /-- repeat run stays within `total` -/
  leTotal : i + rep ≤ total
  /-- repeated byte matches previous length for `sym = 16` or zero otherwise -/
  valEq : val.toNat = if sym = 16 then (lens[i - 1]'(by omega)).toNat else 0
  /-- `fillRepeat` updated entries `i ..< i + rep` with `val` -/
  fillPost : FillRepeatPost lens lens''' i rep val

public theorem readLengths_step_repErr {d c b k total step i c' b' k' c'' b'' sym c''' b''' rep}
    (hinv : ReadLengthsInv d c b k total step i c' b' k' none)
    (hstep : ReadLengthsRepStep (d := d) c c' c'' b' b'' k' total i sym)
    (hrep :
      RepeatedAt (BitPos.of d (lo := c.lo) (hi := c.hi) c'' b'') (BitPos.of d c''' b''') sym rep)
    (herr : total < i + rep) : ReadLengthsInv d c b k total 320 i c''' b''' k' (some false) := by
  have hdist : k'.dist = k.dist := by
    have h := hinv
    rw [ReadLengthsInv] at h
    exact h.dist
  refine readLengths_step_fail hinv fun cl hm => ?_
  have hd :=
    hstep.dec cl
      (by
        rw [hdist]
        exact hm)
  refine
    ⟨hrep.hi.trans hd.hi, fun hw => hrep.wf (hd.wf hw), fun ho => hd.okMono (hrep.okMono ho),
      fun hw _ => ?_⟩
  obtain ⟨hit⟩ := hd.of_ok hw hstep.ok
  have hpos := decodeFrom_pos_len cl 15 0 0 _ hit.t hit.hdec
  have hbd : RepeatSymBounds total i sym :=
    ⟨hstep.ltTotal, hstep.totalLe, hstep.symGe, hstep.symLe, hstep.pos16⟩
  cases hex : Spec.readExtra (repeatBase sym) (repeatBits sym) hit.t.rest with
  | none => exact readLengths_repeat_eval_none hbd ⟨hit.hdec, hit.hval, hex⟩
  | some
    rx =>
    have hval :=
      hrep.repOk_val (hd.wf hw) rx
        (by
          rw [hit.hrest]
          exact hex)
    rw [readLengths_repeat_eval_some hbd rfl ⟨hit.hdec, hit.hval, hex⟩]
    rw [show (BitPos.of d c' b').stream.length = ((BitPos.of d c' b').stream.length - 1) + 1 by
        omega]
    refine readLengths_gt_none ?_
    simp [rawLens]
    omega

/-- Spec-invariant preservation for one valid repeat step in `Inflate.readLengths`. -/
private theorem readLengths_step_repOk_spec
    {d c b total i c' b' k' c'' b'' sym c''' b''' rep cl val lens'''}
    (hstep : ReadLengthsRepSingle (d := d) c c' c'' b' b'' cl total i sym)
    (hrep :
      RepeatedAt (BitPos.of d (lo := c.lo) (hi := c.hi) c'' b'')
        (BitPos.of d (lo := c.lo) (hi := c.hi) c''' b''') sym rep)
    (hs :
      ReadLengthsRun (BitPos.of d (lo := 0) (hi := d.len) c b)
        (BitPos.of d (lo := c.lo) (hi := c.hi) c' b') cl total i (Codes.lens k'))
    (hfill : ReadLengthsRepFill k'.lens lens''' total i sym rep val hstep.ltTotal hstep.totalLe) :
    ReadLengthsRun (BitPos.of d (lo := 0) (hi := d.len) c b)
      (BitPos.of d (lo := c.lo) (hi := c.hi) c''' b''') cl total (i + rep) lens''' := by
  have hd := hstep.dec
  have hb2 := hstep.ok
  have hbd : RepeatSymBounds total i sym :=
    ⟨hstep.ltTotal, hstep.totalLe, hstep.symGe, hstep.symLe, hstep.pos16⟩
  refine
    ⟨hrep.hi.trans (hd.hi.trans hs.hi), fun hw => hrep.wf (hd.wf (hs.wf hw)), fun ho =>
      hs.okMono (hd.okMono (hrep.okMono ho)),
      (fun _ hf =>
        Bool.eq_false_iff.mpr fun h3 =>
          Bool.false_ne_true (hf.symm.trans (hs.okMono (hd.okMono (hrep.okMono h3))))),
      fun hw hb0 hb3 => ?_, fun hw hb0 hb3 => ?_, fun hw hb0 hb3f => ?_⟩
  · have hsle := hs.okLenLe hw hb0 (hd.okMono hb2)
    obtain ⟨hit⟩ := hd.of_ok (hs.wf hw) hb2
    have hpos := decodeFrom_pos_len cl 15 0 0 _ hit.t hit.hdec
    cases hex : Spec.readExtra (repeatBase sym) (repeatBits sym) hit.t.rest with
    | none =>
      exact
        absurd hb3
          (Bool.eq_false_iff.mp (hrep.repErr (hd.wf (hs.wf hw)) (by simpa [hit.hrest] using hex)))
    | some rx =>
      have hrl := readExtra_rest_length hex
      have hre_len :
        (BitPos.of d (lo := c.lo) (hi := c.hi) c''' b''').stream.length = rx.rest.length :=
        congrArg List.length
          (hrep.repOk_rest (hd.wf (hs.wf hw)) rx (by simpa [hit.hrest] using hex))
      omega
  · have hseq := hs.okEval hw hb0 (hd.okMono hb2)
    obtain ⟨hit⟩ := hd.of_ok (hs.wf hw) hb2
    have hpos := decodeFrom_pos_len cl 15 0 0 _ hit.t hit.hdec
    cases hex : Spec.readExtra (repeatBase sym) (repeatBits sym) hit.t.rest with
    | none =>
      exact
        absurd hb3
          (Bool.eq_false_iff.mp (hrep.repErr (hd.wf (hs.wf hw)) (by simpa [hit.hrest] using hex)))
    | some
      rx =>
      have hrv := hrep.repOk_val (hd.wf (hs.wf hw)) rx (by simpa [hit.hrest] using hex)
      have hrr := hrep.repOk_rest (hd.wf (hs.wf hw)) rx (by simpa [hit.hrest] using hex)
      have hrl := readExtra_rest_length hex
      have hfill_lens :=
        rawLens_fillRepeat (Nat.le_trans hfill.leTotal hstep.totalLe) hfill.fillPost
      have hre_len :
        (BitPos.of d (lo := c.lo) (hi := c.hi) c''' b''').stream.length = rx.rest.length :=
        congrArg List.length hrr
      rw [hseq, readLengths_repeat_eval_some hbd hfill.valEq ⟨hit.hdec, hit.hval, hex⟩, ← hrv, ←
        hfill_lens, ← hrr]
      exact (readLengths_fuel_mono cl total (Nat.le_refl _) (by omega)).symm
  · rw [hs.okEval hw hb0 (hd.okMono hb2)]
    obtain ⟨hit⟩ := hd.of_ok (hs.wf hw) hb2
    cases hex : Spec.readExtra (repeatBase sym) (repeatBits sym) hit.t.rest with
    | none => exact readLengths_repeat_eval_none hbd ⟨hit.hdec, hit.hval, hex⟩
    | some
      rx =>
      have hok3 := hrep.repOk_ok (hd.wf (hs.wf hw)) rx (by simpa [hit.hrest] using hex)
      exact absurd (hok3.trans hb2) (Bool.eq_false_iff.mp hb3f)

public theorem readLengths_step_repOk
    {d c b k total step i c' b' k' c'' b'' sym c''' b''' rep val lens'''}
    (hinv : ReadLengthsInv d c b k total step i c' b' k' none)
    (hstep : ReadLengthsRepStep (d := d) c c' c'' b' b'' k' total i sym)
    (hrep :
      RepeatedAt (BitPos.of d (lo := c.lo) (hi := c.hi) c'' b'') (BitPos.of d c''' b''') sym rep)
    (hfill : ReadLengthsRepFill k'.lens lens''' total i sym rep val hstep.ltTotal hstep.totalLe) :
    ReadLengthsInv d c b k total (step + 1) (i + rep) c''' b''' { k' with lens := lens''' }
      none := by
  rw [ReadLengthsInv] at hinv ⊢
  have hrun := hinv.onNone rfl
  refine
    ⟨hinv.lenTab, hinv.distTab, hinv.dist, fun _ => ?_, (fun _ h0 => by cases h0), fun _ h0 => by
      cases h0⟩
  refine
    ⟨hfill.leTotal, fun _ => by
      have := hrun.stepLe hstep.ltTotal
      have := hrep.lo_ge
      omega, fun j hj hlt => ?_, fun cl hm => ?_⟩
  · rcases Nat.lt_or_ge j i with hji | hij
    · rw [hfill.fillPost.1 j hj (Or.inl hji)]
      exact hrun.lt16 j hj hji
    · rw [hfill.fillPost.2 j hj hij hlt, hfill.valEq]
      split
      · next he =>
          have := hstep.totalLe
          have := hstep.pos16 he
          exact hrun.lt16 (i - 1) (by omega) (by omega)
      · decide
  · exact
      readLengths_step_repOk_spec
        ⟨hstep.totalLe, hstep.ltTotal,
          hstep.dec cl
            (by
              rw [hinv.dist]
              exact hm),
          hstep.ok, hstep.symGe, hstep.symLe, hstep.pos16⟩
        hrep (hrun.spec cl hm) hfill

/-- Per-code-length-table agreement in `ReadLengthsPost`. This is proof-only evidence. -/
public structure ReadLengthsSpec {d : Slice UInt8} (p0 p' : BitPos d) (cl : List Nat) (total : Nat)
    (result : Bool) (lens' : Arr UInt8 320) : Prop where
  /-- window upper bound stays unchanged -/
  hi : p'.win.hi = p0.win.hi
  /-- bit-buffer well-formedness is preserved -/
  wf : p0.buf.Wf → p'.buf.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : p'.buf.ok = true → p0.buf.ok = true
  /-- `ok = false` before implies `ok = false` after -/
  okFalse : p0.buf.Wf → p0.buf.ok = false → p'.buf.ok = false
  /-- when the spec succeeds, `result = true` -/
  onSome_res :
    p0.buf.Wf →
      p0.buf.ok = true →
      ∀ r, Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = some r → result = true
  /-- when the spec succeeds, `p'.buf.ok = true` -/
  onSome_ok :
    p0.buf.Wf →
      p0.buf.ok = true →
      ∀ r, Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = some r → p'.buf.ok = true
  /-- when the spec succeeds, `r.value = rawLens lens' total` -/
  onSome_val :
    p0.buf.Wf →
      p0.buf.ok = true →
      ∀ r,
        Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = some r →
          r.value = rawLens lens' total
  /-- when the spec succeeds, `p'.stream = r.rest` -/
  onSome_rest :
    p0.buf.Wf →
      p0.buf.ok = true →
      ∀ r,
        Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = some r → p'.stream = r.rest
  /-- when the spec succeeds, all `total` stored lengths are below 16 -/
  onSome_lt16 :
    p0.buf.Wf →
      p0.buf.ok = true →
      ∀ r,
        Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = some r →
          ∀ j (hj : j < 320), j < total → (lens'[j]'hj).toNat < 16
  /-- when the input was bad or the spec fails, `result = false` -/
  onNone :
    p0.buf.Wf →
      (p0.buf.ok = false ∨ Spec.readLengths cl total (p0.stream.length + 1) [] p0.stream = none) →
      result = false

/-- Structured body of `ReadLengthsPost`. This is proof-only evidence. -/
private structure ReadLengthsPostBody (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (k : Codes) (total : Nat) (result : Bool) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) :
    Prop where
  /-- length table unchanged -/
  lenTab : k'.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k'.distTab = k.distTab
  /-- code-length Huffman table unchanged -/
  dist : k'.dist = k.dist
  /-- specification agreement for every modeled code-length list -/
  spec :
    ∀ cl,
      Models k.dist cl →
        ReadLengthsSpec (BitPos.of d c b) (BitPos.of d c' b') cl total result k'.lens

@[irreducible]
public def ReadLengthsPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (total : Nat) (result : Bool) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) : Prop :=
  ReadLengthsPostBody d c b k total result c' b' k'

public theorem readLengths_exit_none {d c b k total i c' b' k'} (ht : total ≤ 320)
    (h : ReadLengthsInv d c b k total 320 i c' b' k' none) :
    ReadLengthsPost d c b k total b'.ok c' b' k' := by
  rw [ReadLengthsInv] at h
  rw [ReadLengthsPost]
  have hrun := h.onNone rfl
  have hieq : i = total := by
    have := hrun.iLe
    by_cases hlt : i < total
    · have := hrun.stepLe hlt
      omega
    · omega
  subst hieq
  refine ⟨h.lenTab, h.distTab, h.dist, fun cl hm => ?_⟩
  have hs := hrun.spec cl hm
  have hmatch :
    ∀ (hwf : b.Wf) (hok0 : b.ok = true) r,
      Spec.readLengths cl i ((BitPos.of d c b).stream.length + 1) [] (BitPos.of d c b).stream =
          some r →
        b'.ok = true ∧ r = ⟨rawLens k'.lens i, (BitPos.of d c' b').stream⟩ := by
    intro hwf hok0 r hr
    cases hb'ok : b'.ok
    · rw [hs.errEq hwf hok0 hb'ok] at hr
      cases hr
    · rw [hs.okEval hwf hok0 hb'ok] at hr
      have hl : (rawLens k'.lens i).length = i := by simp [rawLens]
      simp only [Spec.readLengths, hl, Nat.le_refl, reduceIte] at hr
      cases hr
      exact ⟨rfl, rfl⟩
  refine
    ⟨hs.hi, hs.wf, hs.okMono, hs.okFalse, fun hwf hok0 r hr => (hmatch hwf hok0 r hr).1,
      fun hwf hok0 r hr => (hmatch hwf hok0 r hr).1, fun hwf hok0 r hr => by
      rw [(hmatch hwf hok0 r hr).2], fun hwf hok0 r hr => by rw [(hmatch hwf hok0 r hr).2],
      fun _ _ _ hr => by
      have _ := hr
      exact hrun.lt16, fun hwf hbad => ?_⟩
  rcases hbad with hf | hrl
  · exact hs.okFalse hwf hf
  · by_cases hok0 : b.ok = true
    · cases hb' : b'.ok
      · rfl
      · rw [hs.okEval hwf hok0 hb'] at hrl
        have hl : (rawLens k'.lens i).length = i := by simp [rawLens]
        simp only [Spec.readLengths, hl, Nat.le_refl, reduceIte] at hrl
        cases hrl
    · exact hs.okFalse hwf (Bool.eq_false_iff.mpr hok0)

public theorem readLengths_exit_some {d c b k total step i c' b' k' res}
    (h : ReadLengthsInv d c b k total step i c' b' k' (some res)) :
    ReadLengthsPost d c b k total res c' b' k' := by
  rw [ReadLengthsInv] at h
  rw [ReadLengthsPost]
  have hrf := h.onSome_false res rfl
  subst hrf
  refine ⟨h.lenTab, h.distTab, h.dist, fun cl hm => ?_⟩
  have hs := h.onSome_fail false rfl cl hm
  have habs :
    ∀ (hwf : b.Wf) (hok0 : b.ok = true) r,
      Spec.readLengths cl total ((BitPos.of d c b).stream.length + 1) [] (BitPos.of d c b).stream =
          some r →
        False := by
    intro hwf hok0 r hr
    rcases hs.failed hwf with hf | hn
    · rw [hf] at hok0
      cases hok0
    · rw [hn] at hr
      cases hr
  refine
    ⟨hs.hi, hs.wf, hs.okMono, hs.okFalse, fun hwf hok0 r hr =>
      absurd (habs hwf hok0 r hr) False.elim, fun hwf hok0 r hr =>
      absurd (habs hwf hok0 r hr) False.elim, fun hwf hok0 r hr =>
      absurd (habs hwf hok0 r hr) False.elim, fun hwf hok0 r hr =>
      absurd (habs hwf hok0 r hr) False.elim, fun hwf hok0 r hr =>
      absurd (habs hwf hok0 r hr) False.elim, fun _ _ => rfl⟩

public theorem arr320_getD {v : Arr UInt8 320} {k : Nat} (hk : k < 320) :
    v.toList.getD k 0 = v[k]'hk := by simp [List.getD, hk]

public theorem u64_beq_iff (x y : UInt64) : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff]
  simp [beq_iff_eq, UInt64.toNat_inj]

public theorem u64_eq_16 {x : UInt64} (h : x = 16) : x.toNat = 16 :=
  congrArg UInt64.toNat h

public theorem u64_ne_16 {x : UInt64} (h : ¬x = 16) : x.toNat ≠ 16 := fun he =>
  h (UInt64.toNat_inj.mp (by simpa using he))

public theorem ne_false_iff (x : Bool) : (x ≠ false) ↔ x = true := by cases x <;> decide

public theorem not_eq_true_iff (x : Bool) : (!x) = true ↔ x = false := by cases x <;> decide

public theorem slice_start_self (d : Slice UInt8) :
    0 + d.toList.length ≤ d.toList.length ∧ d.toList.length ≤ sizeMax :=
  ⟨by omega, d.bounded⟩

public theorem window_list_bounds {d d' : Slice UInt8} {lo hi : Nat} (w' : Window lo hi)
    (hd : d'.toList = d.toList) (hhi : hi ≤ d.toList.length) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ d'.toList.length ∧ d'.toList.length ≤ sizeMax := by
  have := w'.inside
  have := d.bounded
  rw [hd]
  omega

public theorem window_list_bounds_ite {d d' : Slice UInt8} {lo hi : Nat} (w' : Window lo hi)
    (hd :
      if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
      else d'.toList = List.take d.toList.length (List.drop 0 (Vector.toList d.toVector)))
    (hhi : hi ≤ d.toList.length) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ d'.toList.length ∧ d'.toList.length ≤ sizeMax :=
  window_list_bounds w' (slice_list_of_ite hd) hhi

@[expose, irreducible]
public def LengthCodeInv (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (count n : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) : Prop :=
  c'.hi = c.hi ∧
    (b.Wf → b'.Wf) ∧
    (b'.ok = true → b.ok = true) ∧
    (b.Wf → b.ok = false → b'.ok = false) ∧
    k'.lenTab = k.lenTab ∧
    k'.distTab = k.distTab ∧
    k'.lit = k.lit ∧
    k'.dist = k.dist ∧
    (b.Wf →
      b.ok = true →
      (∀ r,
          Spec.readList 3 (min n count) (BitBuf.stream (Window.rest d c) b) = some r →
            b'.ok = true ∧
              lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value ∧
              BitBuf.stream (Window.rest d c') b' = r.rest) ∧
        (Spec.readList 3 (min n count) (BitBuf.stream (Window.rest d c) b) = none → b'.ok = false))

@[expose, irreducible]
public def LengthCodePost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (count : Nat) (result : Bool) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) : Prop :=
  c'.hi = c.hi ∧
    (b.Wf → b'.Wf) ∧
    (b'.ok = true → b.ok = true) ∧
    (b.Wf → b.ok = false → b'.ok = false) ∧
    k'.lenTab = k.lenTab ∧
    k'.distTab = k.distTab ∧
    k'.lit = k.lit ∧
    (result = true → Models k'.dist (lensOf k'.lens 0 19)) ∧
    (b.Wf →
      b.ok = true →
      (∀ r,
          Spec.readList 3 count (BitBuf.stream (Window.rest d c) b) = some r →
            b'.ok = true ∧
              lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value ∧
              BitBuf.stream (Window.rest d c') b' = r.rest ∧
              (result = true ↔ Spec.fits (Spec.codeLengthLengths r.value) = true)) ∧
        (Spec.readList 3 count (BitBuf.stream (Window.rest d c) b) = none → b'.ok = false))

/-- `LengthCodeAt p q k count k' res` records reading `count` 3-bit code-length lengths and
building the code-length Huffman table into `k'.dist`. This is proof-only evidence. -/
public structure LengthCodeAt {d : Slice UInt8} (p q : BitPos d) (k : Codes) (count : Nat)
    (k' : Codes) (res : Bool) : Prop where
  /-- window upper bound stays unchanged -/
  hi : q.win.hi = p.win.hi
  /-- well-formedness is preserved -/
  wf : p.buf.Wf → q.buf.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : q.buf.ok = true → p.buf.ok = true
  /-- `ok = false` before implies `ok = false` after -/
  okFalse : p.buf.Wf → p.buf.ok = false → q.buf.ok = false
  /-- length table unchanged -/
  lenTab : k'.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k'.distTab = k.distTab
  /-- literal Huffman table unchanged -/
  lit : k'.lit = k.lit
  /-- on `true`, `k'.dist` models the 19 code-length lengths -/
  models : res = true → Models k'.dist (lensOf k'.lens 0 19)
  /-- when `readList 3 count` succeeds, `q.buf.ok = true` -/
  onSome_ok :
    p.buf.Wf → p.buf.ok = true → ∀ r, Spec.readList 3 count p.stream = some r → q.buf.ok = true
  /-- when `readList 3 count` succeeds, stored lengths equal `Spec.codeLengthLengths r.value` -/
  onSome_lens :
    p.buf.Wf →
      p.buf.ok = true →
      ∀ r,
        Spec.readList 3 count p.stream = some r →
          lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value
  /-- when `readList 3 count` succeeds, `q.stream = r.rest` -/
  onSome_rest :
    p.buf.Wf → p.buf.ok = true → ∀ r, Spec.readList 3 count p.stream = some r → q.stream = r.rest
  /-- when `readList 3 count` succeeds, `res = true` matches `Spec.fits` -/
  onSome_fits :
    p.buf.Wf →
      p.buf.ok = true →
      ∀ r,
        Spec.readList 3 count p.stream = some r →
          (res = true ↔ Spec.fits (Spec.codeLengthLengths r.value) = true)
  /-- when `readList 3 count` fails, `q.buf.ok = false` -/
  onNone : p.buf.Wf → p.buf.ok = true → Spec.readList 3 count p.stream = none → q.buf.ok = false

/-- Reindex a `LengthCodePost` along a `PosSpan`. -/
public theorem lengthCodeAt_of {d : Slice UInt8} (s : PosSpan d) {b b' k k' count res}
    (h : LengthCodePost s.d' s.w b k count res s.a b' k') :
    LengthCodeAt (BitPos.of d s.c b) (BitPos.of d s.c' b') k count k' res := by
  rw [LengthCodePost] at h
  have hst : BitBuf.stream (Window.rest s.d' s.w) b = (BitPos.of d s.c b).stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.wLo, s.wHi]
  have hst' : BitBuf.stream (Window.rest s.d' s.a) b' = (BitPos.of d s.c' b').stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.c'Lo, s.c'Hi]
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := h3
  obtain ⟨h7, h8, h9⟩ := h6
  obtain ⟨h10, h11, hspec⟩ := h9
  refine
    ⟨by rw [s.c'Hi, h1, s.wHi], h2, h4, h5, h7, h8, h10, h11, fun hwf hok r hr =>
      ((hspec hwf hok).1 r (by rwa [hst])).1, fun hwf hok r hr =>
      ((hspec hwf hok).1 r (by rwa [hst])).2.1, fun hwf hok r hr => by
      obtain ⟨_, _, hrest⟩ := (hspec hwf hok).1 r (by rwa [hst])
      rw [← hst']
      exact hrest.1, fun hwf hok r hr => by
      obtain ⟨_, _, hrest⟩ := (hspec hwf hok).1 r (by rwa [hst])
      exact hrest.2, fun hwf hok hn => (hspec hwf hok).2 (by rwa [hst])⟩

/-- `ReadLengthsAt p q k total k' res` records reading `total` code lengths from `p` to `q`
into `k'.lens`. This is proof-only evidence. -/
public structure ReadLengthsAt {d : Slice UInt8} (p q : BitPos d) (k : Codes) (total : Nat)
    (k' : Codes) (res : Bool) : Prop where
  /-- length table unchanged -/
  lenTab : k'.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k'.distTab = k.distTab
  /-- code-length Huffman table unchanged -/
  dist : k'.dist = k.dist
  /-- specification agreement for every modeled code-length list -/
  spec : ∀ cl, Models k.dist cl → ReadLengthsSpec p q cl total res k'.lens

/-- Reindex a `ReadLengthsPost` along a `PosSpan`. -/
public theorem readLengthsAt_of {d : Slice UInt8} (s : PosSpan d) {b b' k k' total res}
    (h : ReadLengthsPost s.d' s.w b k total res s.a b' k') :
    ReadLengthsAt (BitPos.of d s.c b) (BitPos.of d s.c' b') k total k' res := by
  rw [ReadLengthsPost] at h
  have hst : (BitPos.of s.d' s.w b).stream = (BitPos.of d s.c b).stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.wLo, s.wHi]
  have hst' : (BitPos.of s.d' s.a b').stream = (BitPos.of d s.c' b').stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.c'Lo, s.c'Hi]
  refine ⟨h.lenTab, h.distTab, h.dist, fun cl hm => ?_⟩
  have hs := h.spec cl hm
  refine
    ⟨by rw [s.c'Hi, hs.hi, s.wHi], hs.wf, hs.okMono, hs.okFalse, fun hwf hok r hr =>
      hs.onSome_res hwf hok r (by rwa [hst]), fun hwf hok r hr =>
      hs.onSome_ok hwf hok r (by rwa [hst]), fun hwf hok r hr =>
      hs.onSome_val hwf hok r (by rwa [hst]), fun hwf hok r hr => by
      rw [← hst']
      exact hs.onSome_rest hwf hok r (by rwa [hst]), fun hwf hok r hr =>
      hs.onSome_lt16 hwf hok r (by rwa [hst]), fun hwf hbad => hs.onNone hwf ?_⟩
  rcases hbad with hf | hn
  · exact Or.inl hf
  · exact Or.inr (by rwa [hst])

public theorem getD_take_256 {xs : List Nat} {n : Nat} (hn : 256 < n) :
    (xs.take n).getD 256 0 = xs.getD 256 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte]

/-- Parsed parts witnessing `Spec.dynamicHeader bits = some d`. This is data and proof evidence. -/
private structure DynHeaderParts (bits : List Bool) (d : Spec.Taken Spec.Codes) where
  /-- parsed `hlit` count -/
  hlit : Spec.Taken Nat
  /-- parsed `hdist` count -/
  hdist : Spec.Taken Nat
  /-- parsed `hclen` count -/
  hclen : Spec.Taken Nat
  /-- parsed 3-bit code-length code lengths -/
  listed : Spec.Taken (List Nat)
  /-- parsed literal+distance code lengths -/
  lens : Spec.Taken (List Nat)
  /-- reading `hlit` -/
  h1 : Spec.readExtra 257 5 bits = some hlit
  /-- reading `hdist` -/
  h2 : Spec.readExtra 1 5 hlit.rest = some hdist
  /-- reading `hclen` -/
  h3 : Spec.readExtra 4 4 hdist.rest = some hclen
  /-- reading the code-length code lengths -/
  h4 : Spec.readList 3 hclen.value hclen.rest = some listed
  /-- `hlit ≤ 286` -/
  h286 : hlit.value ≤ 286
  /-- `hdist ≤ 30` -/
  h30 : hdist.value ≤ 30
  /-- code-length table fits -/
  hfitc : Spec.fits (Spec.codeLengthLengths listed.value) = true
  /-- reading all `hlit + hdist` lengths -/
  h5 :
    Spec.readLengths (Spec.codeLengthLengths listed.value) (hlit.value + hdist.value)
        (listed.rest.length + 1) [] listed.rest =
      some lens
  /-- end-of-block symbol 256 has nonzero length -/
  heob : (lens.value.take hlit.value).getD 256 0 ≠ 0
  /-- literal/length table fits -/
  hfitl : Spec.fits (lens.value.take hlit.value) = true
  /-- distance table fits -/
  hfitd : Spec.fits (lens.value.drop hlit.value) = true
  /-- output equals the split lengths and remaining bits -/
  hd : d = ⟨⟨lens.value.take hlit.value, lens.value.drop hlit.value⟩, lens.rest⟩

private theorem dynamicHeader_some_elim {bits : List Bool} {d : Spec.Taken Spec.Codes}
    (h : Spec.dynamicHeader bits = some d) : Nonempty (DynHeaderParts bits d) := by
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
              cases h5 :
                Spec.readLengths (Spec.codeLengthLengths listed.value) (hlit.value + hdist.value)
                  (listed.rest.length + 1) [] listed.rest with
              | none => simp [h5] at h
              | some lens =>
                rw [h5, Option.bind_some] at h
                split at h
                · next hk =>
                    simp only [Option.some.injEq] at h
                    exact
                      ⟨⟨hlit, hdist, hclen, listed, lens, h1, h2, h3, h4, hc.1, hc.2.1, hc.2.2, h5,
                          hk.1, hk.2.1, hk.2.2, h.symm⟩⟩
                · cases h
          · cases h

/-- Matched dynamic-header prefix when `Spec.dynamicHeader` succeeds.
This is data and proof evidence. -/
private structure DynHeadMatch {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p1 p2 p3 : BitPos d) (v1 v2 v3 : Nat) (r : Spec.Taken Spec.Codes) where
  /-- full parsed dynamic header parts -/
  parts : DynHeaderParts (BitPos.of d c b).stream r
  /-- bit buffer stayed `ok` after reading the three counts -/
  hb3 : p3.buf.ok = true
  /-- `257 + v1 ≤ 286` -/
  h286 : 257 + v1 ≤ 286
  /-- `1 + v2 ≤ 30` -/
  h30 : 1 + v2 ≤ 30
  /-- `hlit` matches the first read -/
  he1 : parts.hlit = ⟨257 + v1, p1.stream⟩
  /-- `hdist` matches the second read -/
  he2 : parts.hdist = ⟨1 + v2, p2.stream⟩
  /-- `hclen` matches the third read -/
  he3 : parts.hclen = ⟨4 + v3, p3.stream⟩

/-- Three bit reads giving `(hlit - 257, hdist - 1, hclen - 4)` in `Inflate.dynamicCodes`.
This is proof-only evidence. -/
public structure DynHeadBits {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p1 p2 p3 : BitPos d) (v1 v2 v3 : Nat) : Prop where
  /-- 5-bit read for `hlit - 257` -/
  t1 : TookAt (BitPos.of d c b) p1 5 v1
  /-- `v1 < 2 ^ 5` -/
  v1Lt : v1 < 2 ^ 5
  /-- 5-bit read for `hdist - 1` -/
  t2 : TookAt p1 p2 5 v2
  /-- `v2 < 2 ^ 5` -/
  v2Lt : v2 < 2 ^ 5
  /-- 4-bit read for `hclen - 4` -/
  t3 : TookAt p2 p3 4 v3
  /-- `v3 < 2 ^ 4` -/
  v3Lt : v3 < 2 ^ 4

/-- Summary of the three initial reads of a dynamic block header. This is proof-only evidence. -/
private structure DynHeadFacts {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p1 p2 p3 : BitPos d) (v1 v2 v3 : Nat) : Prop where
  /-- window upper bound stays unchanged -/
  hi : p3.win.hi = c.hi
  /-- well-formedness is preserved -/
  wf : b.Wf → p3.buf.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : p3.buf.ok = true → b.ok = true
  /-- `ok = false` before implies `ok = false` after -/
  okFalse : b.Wf → b.ok = false → p3.buf.ok = false
  /-- any successful `Spec.dynamicHeader` matches the three reads -/
  onSome :
    b.Wf →
      b.ok = true →
      ∀ r,
        Spec.dynamicHeader (BitPos.of d c b).stream = some r →
          Nonempty (DynHeadMatch c b p1 p2 p3 v1 v2 v3 r)
  /-- when `p3.buf.ok = true`, `readExtra 257 5` matches `p1` -/
  read1 :
    b.Wf →
      b.ok = true →
      p3.buf.ok = true → Spec.readExtra 257 5 (BitPos.of d c b).stream = some ⟨257 + v1, p1.stream⟩
  /-- when `p3.buf.ok = true`, `readExtra 1 5` matches `p2` -/
  read2 :
    b.Wf → b.ok = true → p3.buf.ok = true → Spec.readExtra 1 5 p1.stream = some ⟨1 + v2, p2.stream⟩
  /-- when `p3.buf.ok = true`, `readExtra 4 4` matches `p3` -/
  read3 :
    b.Wf → b.ok = true → p3.buf.ok = true → Spec.readExtra 4 4 p2.stream = some ⟨4 + v3, p3.stream⟩

private theorem dynamicCodes_head {d : Slice UInt8} {c : Window 0 d.len} {b p1 p2 p3 v1 v2 v3}
    (hok : DynHeadBits c b p1 p2 p3 v1 v2 v3) : DynHeadFacts c b p1 p2 p3 v1 v2 v3 := by
  have ht1 := hok.t1
  have ht2 := hok.t2
  have ht3 := hok.t3
  have okm : p3.buf.ok = true → b.ok = true := fun ho => ht1.okMono (ht2.okMono (ht3.okMono ho))
  refine
    ⟨ht3.hi.trans (ht2.hi.trans ht1.hi), fun hw => ht3.wf (ht2.wf (ht1.wf hw)), okm, fun _ hf =>
      ht3.ok_false (ht2.ok_false (ht1.ok_false hf)), fun hw hbok r hr => ?_, fun hw _ hb3 =>
      ht1.readExtra_of_ok hw hok.v1Lt (ht2.okMono (ht3.okMono hb3)), fun hw _ hb3 =>
      ht2.readExtra_of_ok (ht1.wf hw) hok.v2Lt (ht3.okMono hb3), fun hw _ hb3 =>
      ht3.readExtra_of_ok (ht2.wf (ht1.wf hw)) hok.v3Lt hb3⟩
  obtain ⟨parts⟩ := dynamicHeader_some_elim hr
  obtain ⟨hb1, he1⟩ := ht1.readExtra_of_some (base := 257) ⟨hw, hbok⟩ hok.v1Lt parts.h1
  have hp2 := parts.h2
  rw [he1] at hp2
  obtain ⟨hb2, he2⟩ := ht2.readExtra_of_some (base := 1) ⟨ht1.wf hw, hb1⟩ hok.v2Lt hp2
  have hp3 := parts.h3
  rw [he2] at hp3
  obtain ⟨hb3, he3⟩ := ht3.readExtra_of_some (base := 4) ⟨ht2.wf (ht1.wf hw), hb2⟩ hok.v3Lt hp3
  have h286 := parts.h286
  have h30 := parts.h30
  rw [he1] at h286
  rw [he2] at h30
  exact ⟨⟨parts, hb3, h286, h30, he1, he2, he3⟩⟩

/-- Structured body of `DynamicCodesPost`. This is proof-only evidence. -/
private structure DynamicCodesBody (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat} (c : Window lo₁ hi₁)
    (b : BitBuf) (k : Codes) (res : Bool) (c' : Window lo₂ hi₂) (b' : BitBuf) (k' : Codes) :
    Prop where
  /-- window upper bound stays unchanged -/
  hi : c'.hi = c.hi
  /-- well-formedness is preserved -/
  wf : b.Wf → b'.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : b'.ok = true → b.ok = true
  /-- `ok = false` before implies `ok = false` after -/
  okFalse : b.Wf → b.ok = false → b'.ok = false
  /-- length table unchanged -/
  lenTab : k'.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k'.distTab = k.distTab
  /-- when `Spec.dynamicHeader` succeeds, `res = true` -/
  onSome_res :
    b.Wf → b.ok = true → ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → res = true
  /-- when `Spec.dynamicHeader` succeeds, `b'.ok = true` -/
  onSome_ok :
    b.Wf → b.ok = true → ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → b'.ok = true
  /-- when `Spec.dynamicHeader` succeeds, `k'.lit` models `r.value.lit` -/
  onSome_lit :
    b.Wf →
      b.ok = true →
      ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → Models k'.lit r.value.lit
  /-- when `Spec.dynamicHeader` succeeds, `k'.dist` models `r.value.dist` -/
  onSome_dist :
    b.Wf →
      b.ok = true →
      ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → Models k'.dist r.value.dist
  /-- when `Spec.dynamicHeader` succeeds, remaining stream matches `r.rest` -/
  onSome_rest :
    b.Wf →
      b.ok = true →
      ∀ r,
        Spec.dynamicHeader (BitPos.of d c b).stream = some r → (BitPos.of d c' b').stream = r.rest
  /-- when the input was bad or `Spec.dynamicHeader` fails, `res = false` -/
  onNone : b.Wf → (b.ok = false ∨ Spec.dynamicHeader (BitPos.of d c b).stream = none) → res = false

@[irreducible]
public def DynamicCodesPost (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat} (c : Window lo₁ hi₁)
    (b : BitBuf) (k : Codes) (res : Bool) (c' : Window lo₂ hi₂) (b' : BitBuf) (k' : Codes) : Prop :=
  DynamicCodesBody d c b k res c' b' k'

public theorem dynamicCodesPost_of {d : Slice UInt8} (s : PosSpan d) {b b' k k' res}
    (h : DynamicCodesPost s.d' s.w b k res s.a b' k') :
    DynamicCodesPost d s.c b k res s.c' b' k' := by
  rw [DynamicCodesPost] at h ⊢
  have hst : (BitPos.of s.d' s.w b).stream = (BitPos.of d s.c b).stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.wLo, s.wHi]
  have hst' : (BitPos.of s.d' s.a b').stream = (BitPos.of d s.c' b').stream := by
    simp only [BitPos.stream, BitBuf.stream, Window.rest, s.hd, s.c'Lo, s.c'Hi]
  refine
    ⟨by rw [s.c'Hi, h.hi, s.wHi], h.wf, h.okMono, h.okFalse, h.lenTab, h.distTab,
      fun hbw hbok r hr => h.onSome_res hbw hbok r (by rwa [hst]), fun hbw hbok r hr =>
      h.onSome_ok hbw hbok r (by rwa [hst]), fun hbw hbok r hr =>
      h.onSome_lit hbw hbok r (by rwa [hst]), fun hbw hbok r hr =>
      h.onSome_dist hbw hbok r (by rwa [hst]), fun hbw hbok r hr => by
      rw [← hst']
      exact h.onSome_rest hbw hbok r (by rwa [hst]), fun hbw hor => h.onNone hbw ?_⟩
  rcases hor with hf | hnone
  · exact Or.inl hf
  · exact Or.inr (by rwa [hst])

public theorem dynamicCodes_fail_bounds {d : Slice UInt8} {c : Window 0 d.len}
    {b k p1 p2 p3 v1 v2 v3} (hok : DynHeadBits c b p1 p2 p3 v1 v2 v3)
    (hbad : 286 < v1 + 257 ∨ 30 < v2 + 1) : DynamicCodesPost d c b k false p3.win p3.buf k := by
  have hs := dynamicCodes_head hok
  have habs :
    b.Wf → b.ok = true → ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → False := by
    intro hw hbok r hr
    obtain ⟨m⟩ := hs.onSome hw hbok r hr
    have := m.h286
    have := m.h30
    omega
  rw [DynamicCodesPost]
  refine
    ⟨hs.hi, hs.wf, hs.okMono, hs.okFalse, rfl, rfl, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun hw hb r hr => absurd (habs hw hb r hr) False.elim, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun _ _ => rfl⟩

public theorem dynamicCodes_fail_lc {d : Slice UInt8} {c : Window 0 d.len}
    {b k k4 p1 p2 p3 p4 v1 v2 v3} (hok : DynHeadBits c b p1 p2 p3 v1 v2 v3)
    (hlc : LengthCodeAt p3 p4 k (v3 + 4) k4 false) :
    DynamicCodesPost d c b k false p4.win p4.buf k4 := by
  have hs := dynamicCodes_head hok
  have habs :
    b.Wf → b.ok = true → ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → False := by
    intro hw hbok r hr
    obtain ⟨m⟩ := hs.onSome hw hbok r hr
    have hlist' : Spec.readList 3 (v3 + 4) p3.stream = some m.parts.listed := by
      have h4 := m.parts.h4
      rw [m.he3, Nat.add_comm 4 v3] at h4
      exact h4
    exact
      absurd ((hlc.onSome_fits (hs.wf hw) m.hb3 m.parts.listed hlist').mpr m.parts.hfitc)
        (by decide)
  rw [DynamicCodesPost]
  refine
    ⟨hlc.hi.trans hs.hi, fun hw => hlc.wf (hs.wf hw), fun ho => hs.okMono (hlc.okMono ho),
      fun hw hf => hlc.okFalse (hs.wf hw) (hs.okFalse hw hf), hlc.lenTab, hlc.distTab,
      fun hw hb r hr => absurd (habs hw hb r hr) False.elim, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun hw hb r hr => absurd (habs hw hb r hr) False.elim, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun _ _ => rfl⟩

public theorem dynamicCodes_fail_rl {d : Slice UInt8} {c : Window 0 d.len}
    {b k k4 k5 p1 p2 p3 p4 p5 v1 v2 v3} (hok : DynHeadBits c b p1 p2 p3 v1 v2 v3)
    (hlc : LengthCodeAt p3 p4 k (v3 + 4) k4 true)
    (hrl : ReadLengthsAt p4 p5 k4 ((v1 + 257) + (v2 + 1)) k5 false) :
    DynamicCodesPost d c b k false p5.win p5.buf k5 := by
  have hs := dynamicCodes_head hok
  have hrls := hrl.spec _ (hlc.models rfl)
  have habs :
    b.Wf → b.ok = true → ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → False := by
    intro hw hbok r hr
    obtain ⟨m⟩ := hs.onSome hw hbok r hr
    have hlist' : Spec.readList 3 (v3 + 4) p3.stream = some m.parts.listed := by
      have h4 := m.parts.h4
      rw [m.he3, Nat.add_comm 4 v3] at h4
      exact h4
    have hok4 := hlc.onSome_ok (hs.wf hw) m.hb3 m.parts.listed hlist'
    have hrl_spec' :
      Spec.readLengths (lensOf k4.lens 0 19) ((v1 + 257) + (v2 + 1)) (p4.stream.length + 1) []
          p4.stream =
        some m.parts.lens := by
      have h5 := m.parts.h5
      rw [m.he1, m.he2, Nat.add_comm 257 v1, Nat.add_comm 1 v2] at h5
      rw [hlc.onSome_lens (hs.wf hw) m.hb3 m.parts.listed hlist',
        hlc.onSome_rest (hs.wf hw) m.hb3 m.parts.listed hlist']
      exact h5
    exact absurd (hrls.onSome_res (hlc.wf (hs.wf hw)) hok4 m.parts.lens hrl_spec') (by decide)
  rw [DynamicCodesPost]
  refine
    ⟨hrls.hi.trans (hlc.hi.trans hs.hi), fun hw => hrls.wf (hlc.wf (hs.wf hw)), fun ho =>
      hs.okMono (hlc.okMono (hrls.okMono ho)), fun hw hf =>
      hrls.okFalse (hlc.wf (hs.wf hw)) (hlc.okFalse (hs.wf hw) (hs.okFalse hw hf)),
      hrl.lenTab.trans hlc.lenTab, hrl.distTab.trans hlc.distTab, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun hw hb r hr => absurd (habs hw hb r hr) False.elim, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun _ _ => rfl⟩

/-- Bounds and code-length table steps after reading `hlit, hdist, hclen`.
This is proof-only evidence. -/
public structure DynTailSteps {d : Slice UInt8} (p3 p4 p5 : BitPos d) (k k4 k5 : Codes)
    (v1 v2 v3 : Nat) : Prop where
  /-- `hlit ≤ 286` -/
  litLe : v1 + 257 ≤ 286
  /-- `hdist ≤ 30` -/
  distLe : v2 + 1 ≤ 30
  /-- code-length table read and built successfully -/
  lc : LengthCodeAt p3 p4 k (v3 + 4) k4 true
  /-- literal+distance lengths read successfully -/
  rl : ReadLengthsAt p4 p5 k4 ((v1 + 257) + (v2 + 1)) k5 true

/-- Outcome of the dynamic-header prefix when `Spec.dynamicHeader` succeeds.
This is proof-only evidence. -/
private structure DynTailSome {d : Slice UInt8} (p5 : BitPos d) (k5 : Codes) (v1 v2 : Nat)
    (r : Spec.Taken Spec.Codes) : Prop where
  /-- bit buffer stayed `ok` -/
  ok : p5.buf.ok = true
  /-- literal lengths match `k5.lens` -/
  litEq : r.value.lit = lensOf k5.lens 0 (v1 + 257)
  /-- distance lengths match `k5.lens` -/
  distEq : r.value.dist = lensOf k5.lens (v1 + 257) (v2 + 1)
  /-- remaining stream matches `r.rest` -/
  restEq : p5.stream = r.rest
  /-- end-of-block symbol 256 has nonzero length -/
  eobNe : (k5.lens[256]'(by decide)).toNat ≠ 0
  /-- literal lengths fit a Huffman tree -/
  litFits : Spec.fits (lensOf k5.lens 0 (v1 + 257)) = true
  /-- distance lengths fit a Huffman tree -/
  distFits : Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1)) = true

/-- Frame and buffer preservation for the dynamic-header prefix. This is proof-only evidence. -/
private structure DynTailFrame {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf) (p5 : BitPos d)
    (k k5 : Codes) : Prop where
  /-- window upper bound stays unchanged -/
  hi : p5.win.hi = c.hi
  /-- well-formedness is preserved -/
  wf : b.Wf → p5.buf.Wf
  /-- `ok = true` after implies `ok = true` before -/
  okMono : p5.buf.ok = true → b.ok = true
  /-- `ok = false` before implies `ok = false` after -/
  okFalse : b.Wf → b.ok = false → p5.buf.ok = false
  /-- length table unchanged -/
  lenTab : k5.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k5.distTab = k.distTab
  /-- a well-formed input cannot have `b.ok = false` when `readLengths` returned `true` -/
  notFalse : b.Wf → b.ok = false → False

/-- Final literal and distance Huffman tree builds in `Inflate.dynamicCodes`.
This is proof-only evidence. -/
public structure DynFinBuild (k5 : Codes) (v1 v2 : Nat) (lit6 dist6 : Huffman) (res : Bool) :
    Prop where
  /-- end-of-block symbol 256 has nonzero length -/
  eobNe : ¬k5.lens[256]'(by decide) = 0
  /-- literal/length tree built successfully -/
  litPost : fromLengths.Post k5.lit k5.lens 0 (v1 + 257) true lit6
  /-- distance tree build result -/
  distPost : fromLengths.Post k5.dist k5.lens (v1 + 257) (v2 + 1) res dist6

/-- Outcome of the dynamic-header prefix when `Spec.dynamicHeader` succeeds. -/
private theorem dynamicCodes_tail_some {d c b k k4 k5 p1 p2 p3 p4 p5 v1 v2 v3 r}
    (hok : DynHeadBits (d := d) c b p1 p2 p3 v1 v2 v3)
    (htail : DynTailSteps p3 p4 p5 k k4 k5 v1 v2 v3) (hb : BufOk (BitPos.of d c b))
    (hr : Spec.dynamicHeader (BitPos.of d c b).stream = some r) : DynTailSome p5 k5 v1 v2 r := by
  have hs := dynamicCodes_head hok
  have h286 := htail.litLe
  have h30 := htail.distLe
  have hlc := htail.lc
  have hrls := htail.rl.spec _ (hlc.models rfl)
  obtain ⟨m⟩ := hs.onSome hb.wf hb.ok r hr
  have hlist' : Spec.readList 3 (v3 + 4) p3.stream = some m.parts.listed := by
    have h4 := m.parts.h4
    rw [m.he3, Nat.add_comm 4 v3] at h4
    exact h4
  have hok4 := hlc.onSome_ok (hs.wf hb.wf) m.hb3 m.parts.listed hlist'
  have hrl_spec' :
    Spec.readLengths (lensOf k4.lens 0 19) ((v1 + 257) + (v2 + 1)) (p4.stream.length + 1) []
        p4.stream =
      some m.parts.lens := by
    have h5 := m.parts.h5
    rw [m.he1, m.he2, Nat.add_comm 257 v1, Nat.add_comm 1 v2] at h5
    rw [hlc.onSome_lens (hs.wf hb.wf) m.hb3 m.parts.listed hlist',
      hlc.onSome_rest (hs.wf hb.wf) m.hb3 m.parts.listed hlist']
    exact h5
  have hw4 := hlc.wf (hs.wf hb.wf)
  have hval := hrls.onSome_val hw4 hok4 m.parts.lens hrl_spec'
  have hlt16 := hrls.onSome_lt16 hw4 hok4 m.parts.lens hrl_spec'
  obtain ⟨htake, hdrop⟩ :=
    rawLens_take_drop (lens := k5.lens) (a := v1 + 257) (b := v2 + 1) (by omega) (by omega)
      (by omega) hlt16
  have heob := m.parts.heob
  have hfitl := m.parts.hfitl
  have hfitd := m.parts.hfitd
  have hrd := m.parts.hd
  rw [m.he1, Nat.add_comm 257 v1] at heob hfitl hfitd hrd
  rw [← hval] at htake hdrop
  have heob' : (k5.lens[256]'(by decide)).toNat ≠ 0 := by
    rw [← rawLens_getD (n := (v1 + 257) + (v2 + 1)) (i := 256) (by omega) (by omega), ← hval, ←
      getD_take_256 (by omega : 256 < v1 + 257)]
    exact heob
  rw [hrd, htake, hdrop]
  exact
    ⟨hrls.onSome_ok hw4 hok4 m.parts.lens hrl_spec', rfl, rfl,
      hrls.onSome_rest hw4 hok4 m.parts.lens hrl_spec', heob', by rwa [← htake], by rwa [← hdrop]⟩

/-- Outcome of the dynamic-header prefix when `Spec.dynamicHeader` returns `none`. -/
private theorem dynamicCodes_tail_none {d c b k k4 k5 p1 p2 p3 p4 p5 v1 v2 v3}
    (hok : DynHeadBits (d := d) c b p1 p2 p3 v1 v2 v3)
    (htail : DynTailSteps p3 p4 p5 k k4 k5 v1 v2 v3) (hb : BufOk (BitPos.of d c b))
    (hnone : Spec.dynamicHeader (BitPos.of d c b).stream = none) :
    (k5.lens[256]'(by decide)).toNat = 0 ∨
      Spec.fits (lensOf k5.lens 0 (v1 + 257)) = false ∨
      Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1)) = false := by
  by_cases h256 : (k5.lens[256]'(by decide)).toNat = 0
  · exact Or.inl h256
  cases hflit : Spec.fits (lensOf k5.lens 0 (v1 + 257))
  · exact Or.inr (Or.inl rfl)
  cases hfdist : Spec.fits (lensOf k5.lens (v1 + 257) (v2 + 1))
  · exact Or.inr (Or.inr rfl)
  exfalso
  have hs := dynamicCodes_head hok
  have h286 := htail.litLe
  have h30 := htail.distLe
  have hlc := htail.lc
  have hrls := htail.rl.spec _ (hlc.models rfl)
  have hb4 : p4.buf.ok = true := by
    cases h4 : p4.buf.ok
    · exact absurd (hrls.onNone (hlc.wf (hs.wf hb.wf)) (Or.inl h4)) (by decide)
    · rfl
  have hb3 : p3.buf.ok = true := hlc.okMono hb4
  have hr1 := hs.read1 hb.wf hb.ok hb3
  have hr2 := hs.read2 hb.wf hb.ok hb3
  have hr3 := hs.read3 hb.wf hb.ok hb3
  cases hl : Spec.readList 3 (v3 + 4) p3.stream with
  | none =>
    rw [hlc.onNone (hs.wf hb.wf) hb3 hl] at hb4
    cases hb4
  | some listed =>
    cases hrl_e :
      Spec.readLengths (lensOf k4.lens 0 19) ((v1 + 257) + (v2 + 1)) (p4.stream.length + 1) []
        p4.stream with
    | none => exact absurd (hrls.onNone (hlc.wf (hs.wf hb.wf)) (Or.inr hrl_e)) (by decide)
    | some lens =>
      have hw4 := hlc.wf (hs.wf hb.wf)
      have hval := hrls.onSome_val hw4 hb4 lens hrl_e
      obtain ⟨htake, hdrop⟩ :=
        rawLens_take_drop (lens := k5.lens) (a := v1 + 257) (b := v2 + 1) (by omega) (by omega)
          (by omega) (hrls.onSome_lt16 hw4 hb4 lens hrl_e)
      rw [← hval] at htake hdrop
      have heob_nat : (lensOf k5.lens 0 (v1 + 257)).getD 256 0 ≠ 0 := by
        rw [← htake, getD_take_256 (by omega), hval,
          rawLens_getD (n := (v1 + 257) + (v2 + 1)) (i := 256) (by omega) (by omega)]
        exact h256
      have hlisted' : Spec.readList 3 (4 + v3) p3.stream = some listed := by
        simpa only [Nat.add_comm] using hl
      have hlens' :
        Spec.readLengths (Spec.codeLengthLengths listed.value) ((v1 + 257) + (v2 + 1))
            (listed.rest.length + 1) [] listed.rest =
          some lens := by
        rw [← hlc.onSome_lens (hs.wf hb.wf) hb3 listed hl, ←
          hlc.onSome_rest (hs.wf hb.wf) hb3 listed hl]
        exact hrl_e
      have hcond1 :
        v1 + 257 ≤ 286 ∧ v2 + 1 ≤ 30 ∧ Spec.fits (Spec.codeLengthLengths listed.value) = true :=
        ⟨h286, h30, (hlc.onSome_fits (hs.wf hb.wf) hb3 listed hl).mp rfl⟩
      simp only [Spec.dynamicHeader, Option.bind_eq_bind, hr1, Option.bind_some, hr2, hr3, hlisted',
        Nat.add_comm 257 v1, Nat.add_comm 1 v2, hcond1, and_self, ↓reduceIte, hlens', htake, hdrop,
        eq_true heob_nat, hflit, hfdist] at hnone
      cases hnone

/-- Basic frame and buffer preservation for the dynamic-header prefix. -/
private theorem dynamicCodes_tail_frame {d c b k k4 k5 p1 p2 p3 p4 p5 v1 v2 v3}
    (hok : DynHeadBits (d := d) c b p1 p2 p3 v1 v2 v3)
    (htail : DynTailSteps p3 p4 p5 k k4 k5 v1 v2 v3) : DynTailFrame c b p5 k k5 := by
  have hs := dynamicCodes_head hok
  have hlc := htail.lc
  have hrl := htail.rl
  have hrls := hrl.spec _ (hlc.models rfl)
  refine
    ⟨hrls.hi.trans (hlc.hi.trans hs.hi), fun hw => hrls.wf (hlc.wf (hs.wf hw)), fun ho =>
      hs.okMono (hlc.okMono (hrls.okMono ho)), fun hw hf =>
      hrls.okFalse (hlc.wf (hs.wf hw)) (hlc.okFalse (hs.wf hw) (hs.okFalse hw hf)),
      hrl.lenTab.trans hlc.lenTab, hrl.distTab.trans hlc.distTab, fun hw hf => ?_⟩
  have hf4 := hlc.okFalse (hs.wf hw) (hs.okFalse hw hf)
  exact absurd (hrls.onNone (hlc.wf (hs.wf hw)) (Or.inl hf4)) (by decide)

public theorem dynamicCodes_fail_eob {d : Slice UInt8} {c : Window 0 d.len}
    {b k k4 k5 p1 p2 p3 p4 p5 v1 v2 v3} (hok : DynHeadBits c b p1 p2 p3 v1 v2 v3)
    (htail : DynTailSteps p3 p4 p5 k k4 k5 v1 v2 v3) (heob : k5.lens[256]'(by decide) = 0) :
    DynamicCodesPost d c b k false p5.win p5.buf k5 := by
  have hf := dynamicCodes_tail_frame hok htail
  have habs :
    b.Wf → b.ok = true → ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → False :=
    fun hw hbok r hr =>
    absurd (by simp [heob]) (dynamicCodes_tail_some hok htail ⟨hw, hbok⟩ hr).eobNe
  rw [DynamicCodesPost]
  refine
    ⟨hf.hi, hf.wf, hf.okMono, hf.okFalse, hf.lenTab, hf.distTab, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun hw hb r hr => absurd (habs hw hb r hr) False.elim, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun _ _ => rfl⟩

public theorem dynamicCodes_fail_lit {d : Slice UInt8} {c : Window 0 d.len}
    {b k k4 k5 p1 p2 p3 p4 p5 v1 v2 v3 lit6} (hok : DynHeadBits c b p1 p2 p3 v1 v2 v3)
    (htail : DynTailSteps p3 p4 p5 k k4 k5 v1 v2 v3)
    (hlit : fromLengths.Post k5.lit k5.lens 0 (v1 + 257) false lit6) :
    DynamicCodesPost d c b k false p5.win p5.buf { k5 with lit := lit6 } := by
  have hf := dynamicCodes_tail_frame hok htail
  rw [fromLengths.Post] at hlit
  have habs :
    b.Wf → b.ok = true → ∀ r, Spec.dynamicHeader (BitPos.of d c b).stream = some r → False :=
    fun hw hbok r hr =>
    absurd (hlit.1.mpr (dynamicCodes_tail_some hok htail ⟨hw, hbok⟩ hr).litFits) (by decide)
  rw [DynamicCodesPost]
  refine
    ⟨hf.hi, hf.wf, hf.okMono, hf.okFalse, hf.lenTab, hf.distTab, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun hw hb r hr => absurd (habs hw hb r hr) False.elim, fun hw hb r hr =>
      absurd (habs hw hb r hr) False.elim, fun hw hb r hr => absurd (habs hw hb r hr) False.elim,
      fun _ _ => rfl⟩

public theorem dynamicCodes_fin {d : Slice UInt8} {c : Window 0 d.len}
    {b k k4 k5 p1 p2 p3 p4 p5 v1 v2 v3 lit6 dist6 res} (hok : DynHeadBits c b p1 p2 p3 v1 v2 v3)
    (htail : DynTailSteps p3 p4 p5 k k4 k5 v1 v2 v3) (hfin : DynFinBuild k5 v1 v2 lit6 dist6 res) :
    DynamicCodesPost d c b k res p5.win p5.buf
      { k5 with
        lit := lit6, dist := dist6 } := by
  have hf := dynamicCodes_tail_frame hok htail
  have hlit := hfin.litPost
  have hdist := hfin.distPost
  rw [fromLengths.Post] at hlit hdist
  rw [DynamicCodesPost]
  refine
    ⟨hf.hi, hf.wf, hf.okMono, hf.okFalse, hf.lenTab, hf.distTab, fun hw hb r hr =>
      hdist.1.mpr (dynamicCodes_tail_some hok htail ⟨hw, hb⟩ hr).distFits, fun hw hb r hr =>
      (dynamicCodes_tail_some hok htail ⟨hw, hb⟩ hr).ok, fun hw hb r hr => by
      rw [(dynamicCodes_tail_some hok htail ⟨hw, hb⟩ hr).litEq]
      exact hlit.2 rfl, fun hw hb r hr => by
      have hs := dynamicCodes_tail_some hok htail ⟨hw, hb⟩ hr
      rw [hs.distEq]
      exact hdist.2 (hdist.1.mpr hs.distFits), fun hw hb r hr =>
      (dynamicCodes_tail_some hok htail ⟨hw, hb⟩ hr).restEq, fun hw hbad => ?_⟩
  rcases hbad with hbf | hnone
  · exact absurd hbf (hf.notFalse hw)
  · by_cases hbok : b.ok = true
    · rcases dynamicCodes_tail_none hok htail ⟨hw, hbok⟩ hnone with h0 | hfl | hfd
      · exact absurd (UInt8.toNat_inj.mp (by simpa using h0)) hfin.eobNe
      · rw [hlit.1.mp rfl] at hfl
        cases hfl
      · cases hres : res
        · rfl
        · rw [hdist.1.mp hres] at hfd
          cases hfd
    · exact absurd (Bool.eq_false_iff.mpr hbok) (hf.notFalse hw)

public theorem u64_add_257 {a : Nat} (h : a < 2 ^ 5) : (a + 257) % 2 ^ 64 = a + 257 :=
  Nat.mod_eq_of_lt (by omega)

public theorem u64_add_1 {a : Nat} (h : a < 2 ^ 5) : (a + 1) % 2 ^ 64 = a + 1 :=
  Nat.mod_eq_of_lt (by omega)

public theorem u64_add_4 {a : Nat} (h : a < 2 ^ 4) : (a + 4) % 2 ^ 64 = a + 4 :=
  Nat.mod_eq_of_lt (by omega)

public theorem window_slice_inside {d d' : Slice UInt8} (c : Window 0 d.len)
    (hd : d'.toList = d.toList) : 0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ d'.len ∧ d'.len ≤ sizeMax := by
  have := c.inside
  have : d'.len = d.len := by simp [Slice.len, hd]
  omega

public theorem window_slice_inside_ite {d d' : Slice UInt8} (c : Window 0 d.len)
    (hd :
      if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
      else d'.toList = List.take d.toList.length (List.drop 0 (Vector.toList d.toVector))) :
    0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ d'.len ∧ d'.len ≤ sizeMax :=
  window_slice_inside c (slice_list_of_ite hd)

public theorem took_window_inside {d d' : Slice UInt8} {c : Window 0 d.len} {w b b' n v a}
    (_ : BitBuf.Took d' w b n v a b') (hw : w.lo = c.lo ∧ w.hi = c.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ sizeMax := by
  have := a.inside
  have := c.inside
  simp only [Slice.len] at *
  omega

/-- Evaluating `Phase.header` on a dynamic block header steps directly to `Phase.codes`. -/
public theorem Phase.eval_header_dynamic_of {hist bits bfinal btype r}
    (hbf : Spec.readBits 1 bits = some bfinal) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht2 : btype.value = 2) (hdyn : Spec.dynamicHeader btype.rest = some r) :
    Phase.eval (.header hist) bits =
      Phase.eval (.codes (bfinal.value == 1) r.value.lit r.value.dist hist) r.rest := by
  have hbfl := readBits_rest_length 1 bits hbf
  have hbtl := readBits_rest_length 2 bfinal.rest hbt
  have hdl := dynamicHeader_rest_length hdyn
  have h20 : ¬(2 : Nat) = 0 := by omega
  have h21 : ¬(2 : Nat) = 1 := by omega
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp only [Option.bind_eq_bind, hbf, Option.bind_some, Spec.block, hbt, ht2, h20, h21, reduceIte,
    hdyn]
  cases hc : Spec.codes r.value.lit r.value.dist (r.rest.length + 1) r.rest hist with
  | none => simp only [Option.bind_none]
  | some d =>
    have hcl := codes_rest_length _ _ hc
    simp only [Option.bind_some]
    by_cases hfin : bfinal.value = 1
    · simp [hfin]
    · simp only [hfin, beq_iff_eq, reduceIte]
      exact
        (blocks_fuel_mono (fuel₁ := d.rest.length + 1) (fuel₂ := bits.length) (by omega)
            (by omega)).symm

private theorem eval_header_none_1 (hist : List UInt8) (bits : List Bool)
    (h : Spec.readBits 1 bits = none) : Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [h]

private theorem eval_header_none_block {hist : List UInt8} {bits : List Bool}
    {bfinal : Spec.Taken Nat} (hbf : Spec.readBits 1 bits = some bfinal)
    (hb : Spec.block bfinal.rest hist = none) : Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [hbf, hb]

private theorem list_getD_le_bound {xs : List Nat} {m : Nat} (hb : ∀ x ∈ xs, x ≤ m) (i : Nat) :
    xs.getD i 0 ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => exact Nat.zero_le _
  | some x => exact hb x (List.mem_of_getElem? h)

private theorem lengthExtra_le_5 (i : Nat) : Spec.lengthExtra.getD i 0 ≤ 5 :=
  list_getD_le_bound (by decide) i

private theorem distExtra_le_13 (i : Nat) : Spec.distExtra.getD i 0 ≤ 13 :=
  list_getD_le_bound (by decide) i

private theorem align_length_ge (bits : List Bool) :
    bits.length - 7 ≤ (Spec.align bits).length := by
  simp only [Spec.align, List.length_drop]
  omega

/-- Result of one `Inflate.header` step in the abstract `Phase` machine.
This is proof-only evidence. -/
private structure HeaderStepResult {d : Slice UInt8} (p0 p' : BitPos d) (blk' : Block) (k' : Codes)
    (win : Arr UInt8 98304) (out : Nat) (hist : List UInt8) (p'ph : Phase) : Prop where
  /-- state invariant holds at `p'ph` -/
  inv : StateInv p'.buf blk' k' win out p'ph
  /-- non-error phase preserves history -/
  progress_hist : p'ph ≠ .error → p'ph.hist = hist
  /-- non-error phase strictly decreases measure -/
  progress_meas :
    p'ph ≠ .error → Phase.measure p'ph p'.stream < Phase.measure (.header hist) p0.stream
  /-- phase evaluation agrees on the current stream -/
  evalEq : Phase.eval (.header hist) p0.stream = Phase.eval p'ph p'.stream
  /-- phase evaluation agrees on any byte-aligned extension when non-error or ≥ 8192 bits remain -/
  evalExt :
    (p'ph ≠ .error ∨ 8192 ≤ p0.stream.length) →
      ∀ more : List Bool,
        more.length % 8 = 0 →
          Phase.eval (.header hist) (p0.stream ++ more) = Phase.eval p'ph (p'.stream ++ more)

/-- Structured body of `HeaderPost`. This is proof-only evidence. -/
private structure HeaderBody (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (c' : Window c.lo c.hi) (b' : BitBuf) (blk' : Block) (k' : Codes) : Prop where
  /-- window upper bound stays unchanged -/
  hi : c'.hi = c.hi
  /-- bit-buffer well-formedness is preserved -/
  wf : b.Wf → b'.Wf
  /-- length table unchanged -/
  lenTab : k'.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k'.distTab = k.distTab
  /-- advancing from `.header hist` yields a matching phase step -/
  step :
    b.Wf →
      b.ok = true →
      CodesInv k →
      ∀ win out hist,
        out ≤ 98304 →
          WindowMatches hist out win →
          ∃ p', HeaderStepResult (BitPos.of d c b) (BitPos.of d c' b') blk' k' win out hist p'

@[irreducible]
public def HeaderPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (c' : Window c.lo c.hi) (b' : BitBuf) (blk' : Block) (k' : Codes) : Prop :=
  HeaderBody d c b k c' b' blk' k'

public theorem nat_beq_iff (a b : Nat) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp

/-- Common 3-bit block header (`bfinal`, `btype`) reads in `Inflate.header`.
This is proof-only evidence. -/
public structure HeaderKindBits {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p1 p2 : BitPos d) (vlast vkind : Nat) : Prop where
  /-- 1-bit read for `bfinal` -/
  tLast : TookAt (BitPos.of d c b) p1 1 vlast
  /-- `vlast < 2` -/
  lastLt : vlast < 2 ^ 1
  /-- 2-bit read for `btype` -/
  tKind : TookAt p1 p2 2 vkind
  /-- `vkind < 4` -/
  kindLt : vkind < 2 ^ 2

/-- Stored-block 3-bit header (`btype = 0`). This is proof-only evidence. -/
public structure HeaderStoredKind {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p1 p2 : BitPos d) (vlast vkind : Nat) : Prop where
  /-- 1-bit read for `bfinal` -/
  tLast : TookAt (BitPos.of d c b) p1 1 vlast
  /-- `vlast < 2` -/
  lastLt : vlast < 2 ^ 1
  /-- 2-bit read for `btype` -/
  tKind : TookAt p1 p2 2 vkind
  /-- `vkind < 4` -/
  kindLt : vkind < 2 ^ 2
  /-- block type is stored (`0`) -/
  kindZero : vkind = 0

/-- Alignment and `LEN`/`NLEN` reads of a stored block header. This is proof-only evidence. -/
public structure HeaderStoredRest {d : Slice UInt8} (p2 : BitPos d) (b3 : BitBuf) (p3 p4 : BitPos d)
    (vlen vcheck : Nat) : Prop where
  /-- bit buffer aligned to next byte boundary -/
  aligned : BitBuf.Aligned p2.buf b3
  /-- 16-bit read for `LEN` -/
  tLen : TookAt (BitPos.of d p2.win b3) p3 16 vlen
  /-- `vlen < 2 ^ 16` -/
  lenLt : vlen < 2 ^ 16
  /-- 16-bit read for `NLEN` -/
  tCheck : TookAt p3 p4 16 vcheck
  /-- `vcheck < 2 ^ 16` -/
  checkLt : vcheck < 2 ^ 16

/-- Output block fields written by the stored-block branch of `Inflate.header`.
This is proof-only evidence. -/
public structure HeaderStoredBlk {d : Slice UInt8} (c : Window 0 d.len) (c4 : Window c.lo c.hi)
    (p4 : BitPos d) (blk' : Block) (vlast vlen vcheck : Nat) : Prop where
  /-- final bit position uses `c4` -/
  posEq : p4 = BitPos.of d c4 p4.buf
  /-- `blk'.last` matches `vlast = 1` -/
  lastEq : blk'.last = decide (vlast = 1)
  /-- `blk'.left` stores `vlen` -/
  leftEq : blk'.left.toNat = vlen
  /-- `blk'.mode` is `modeStored` when `LEN ^^^ NLEN = 65535` and `modeError` otherwise -/
  modeEq : blk'.mode = if vlen ^^^ vcheck = 65535 then modeStored else modeError

/-- Valid stored-header context for `header_stored_ok`. This is proof-only evidence. -/
private structure HeaderStoredOkCtx {d : Slice UInt8} (b : BitBuf) (p4 : BitPos d) (k : Codes)
    (win : Arr UInt8 98304) (out : Nat) (hist : List UInt8) (vlen vcheck : Nat) : Prop where
  /-- starting bit buffer is well-formed -/
  wf : b.Wf
  /-- code tables satisfy `CodesInv` -/
  codesInv : CodesInv k
  /-- output offset is within the 96 KiB window -/
  outLe : out ≤ 98304
  /-- output window matches `hist` -/
  winMatches : WindowMatches hist out win
  /-- bit buffer stayed `ok` through `NLEN` -/
  ok : p4.buf.ok = true
  /-- complement check `vlen ^^^ vcheck = 65535` holds -/
  xorEq : vlen ^^^ vcheck = 65535

/-- Block state fields for `header_stored_ok`. This is proof-only evidence. -/
private structure HeaderStoredOkBlk (blk' : Block) (vlast vlen : Nat) : Prop where
  /-- `blk'.last` matches `vlast = 1` -/
  lastEq : blk'.last = decide (vlast = 1)
  /-- `blk'.left` stores `vlen` -/
  leftEq : blk'.left.toNat = vlen
  /-- `blk'.mode = modeStored` -/
  modeEq : blk'.mode = modeStored

/-- Error stored-header context for `header_stored_err`. This is proof-only evidence. -/
private structure HeaderStoredErrCtx {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p4 : BitPos d) (vlen vcheck : Nat) (more : List Bool) : Prop where
  /-- starting bit buffer is well-formed -/
  wf : b.Wf
  /-- starting bit buffer is `ok` -/
  ok : b.ok = true
  /-- stored header check failed or input ran short -/
  notGood : ¬(p4.buf.ok = true ∧ vlen ^^^ vcheck = 65535)
  /-- either no extension or ≥ 8192 bits remain with byte-aligned `more` -/
  mode : more = [] ∨ (8192 ≤ (BitPos.of d c b).stream.length ∧ more.length % 8 = 0)

/-- Success branch of `header_stored`. -/
private theorem header_stored_ok {d c b p1 p2 b3 p3 p4 vlast vkind vlen vcheck k blk' win out hist}
    (hkind : HeaderStoredKind (d := d) c b p1 p2 vlast vkind)
    (hrest : HeaderStoredRest p2 b3 p3 p4 vlen vcheck)
    (h1 : HeaderStoredOkCtx b p4 k win out hist vlen vcheck)
    (hblk : HeaderStoredOkBlk blk' vlast vlen) :
    HeaderStepResult (BitPos.of d (lo := 0) (hi := d.len) c b) p4 blk' k win out hist
      (.stored blk'.last vlen hist) := by
  have ht1 := hkind.tLast
  have ht2 := hkind.tKind
  have hal := hrest.aligned
  have ht3 := hrest.tLen
  have ht4 := hrest.tCheck
  have hb4 : p3.buf.ok = true := ht4.okMono h1.ok
  have hb3 : b3.ok = true := ht3.okMono hb4
  have hb2 : p2.buf.ok = true := hal.ok.symm.trans hb3
  have hw2 := ht2.wf (ht1.wf h1.wf)
  have hw3 := hal.wf hw2
  have hr1 := ht1.readBits_of_ok h1.wf hkind.lastLt (ht2.okMono hb2)
  have hr2 : Spec.readBits 2 p1.stream = some ⟨0, p2.stream⟩ := by
    simpa only [hkind.kindZero] using ht2.readBits_of_ok (ht1.wf h1.wf) hkind.kindLt hb2
  have hal_eq : (BitPos.of d p2.win b3).stream = Spec.align p2.stream := stream_align hw2 hal
  have hr3' : Spec.readBits 16 (Spec.align p2.stream) = some ⟨vlen, p3.stream⟩ := by
    rw [← hal_eq]
    exact ht3.readBits_of_ok hw3 hrest.lenLt hb4
  have hr4 := ht4.readBits_of_ok (ht3.wf hw3) hrest.checkLt h1.ok
  have hsum : vlen + vcheck = 65535 := (xor_eq_65535_iff hrest.lenLt hrest.checkLt).mp h1.xorEq
  have hl1 := readBits_rest_length 1 _ hr1
  have hl2 := readBits_rest_length 2 _ hr2
  have hl3 := readBits_rest_length 16 _ hr3'
  have hl4 := readBits_rest_length 16 _ hr4
  have hlal := align_length_le p2.stream
  have hmod8 : p4.buf.count.toNat % 8 = 0 := by
    rw [← length_stream_mod8 (Window.rest d p4.win) p4.buf]
    have hl3m : (Spec.align p2.stream).length % 8 = 0 := by
      rw [← hal_eq, BitPos.stream, length_stream_mod8]
      exact hal.mod8
    dsimp only [BitPos.stream] at hl3 hl4 hl3m
    omega
  have hst : StateInv p4.buf blk' k win out (.stored blk'.last vlen hist) := by
    have hlt16 : blk'.left.toNat < 65536 := by
      have := hblk.leftEq
      have := hrest.lenLt
      omega
    rw [← hblk.leftEq]
    exact
      .stored (ht4.wf (ht3.wf hw3)) h1.ok h1.codesInv h1.outLe hblk.modeEq hmod8 hlt16 h1.winMatches
  have hext :
    ∀ more : List Bool,
      more.length % 8 = 0 →
        Phase.eval (.header hist) ((BitPos.of d c b).stream ++ more) =
          Phase.eval (.stored blk'.last vlen hist) (p4.stream ++ more) := by
    intro more hm_more
    have hr3a :
      Spec.readBits 16 (Spec.align (p2.stream ++ more)) = some ⟨vlen, p3.stream ++ more⟩ := by
      rw [align_append hm_more]
      exact readBits_append 16 hr3'
    rw [hblk.lastEq, ← nat_beq_iff]
    exact
      Phase.eval_header_stored ⟨readBits_append 1 hr1, readBits_append 2 hr2, rfl⟩
        ⟨hr3a, readBits_append 16 hr4, hsum⟩
  refine
    ⟨hst, fun _ => rfl, fun _ => by
      simp only [Phase.measure]
      dsimp only at hl1 hl2 hl3 hl4
      omega, by simpa using hext [] (by decide), fun _ => hext⟩

/-- Unified error branch of `header_stored` on `stream ++ more`. -/
private theorem header_stored_err {d c b p1 p2 b3 p3 p4 vlast vkind vlen vcheck hist more}
    (hkind : HeaderStoredKind (d := d) c b p1 p2 vlast vkind)
    (hrest : HeaderStoredRest p2 b3 p3 p4 vlen vcheck)
    (h : HeaderStoredErrCtx c b p4 vlen vcheck more) :
    Phase.eval (.header hist) ((BitPos.of d c b).stream ++ more) = none := by
  have ht1 := hkind.tLast
  have ht2 := hkind.tKind
  have hal := hrest.aligned
  have ht3 := hrest.tLen
  have ht4 := hrest.tCheck
  have hw1 := ht1.wf h.wf
  have hw2 := ht2.wf hw1
  have hw3 := hal.wf hw2
  have hw4 := ht3.wf hw3
  rcases ht1.readBits_cases_append h.wf hkind.lastLt (h.mode.imp id (fun h => by omega)) with h1 |
    ⟨hr1, hb1, hl1⟩
  · exact eval_header_none_1 hist _ h1
  rcases ht2.readBits_cases_append hw1 hkind.kindLt (h.mode.imp id (fun h => by omega)) with h2 |
    ⟨hr2, hb2, hl2⟩
  · exact eval_header_none_block hr1 (by simp [Spec.block, h2])
  rw [hkind.kindZero] at hr2
  have hal_eq : (BitPos.of d p2.win b3).stream = Spec.align p2.stream := stream_align hw2 hal
  have hal_app : (BitPos.of d p2.win b3).stream ++ more = Spec.align (p2.stream ++ more) := by
    rw [hal_eq]
    rcases h.mode with rfl | ⟨_, hm⟩
    · simp
    · exact (align_append hm).symm
  have hge3 := align_length_ge p2.stream
  rcases
    ht3.readBits_cases_append hw3 hrest.lenLt
      (h.mode.imp id fun h => by
        rw [hal_eq]
        omega) with
    h3 | ⟨hr3, hb4, hl3⟩
  · rw [hal_app] at h3
    exact eval_header_none_block hr1 (by simp [Spec.block, hr2, Spec.stored, h3])
  rw [hal_app] at hr3
  rcases
    ht4.readBits_cases_append hw4 hrest.checkLt
      (h.mode.imp id fun h => by
        rw [hal_eq] at hl3
        omega) with
    h4 | ⟨hr4, hb5, _⟩
  · exact eval_header_none_block hr1 (by simp [Spec.block, hr2, Spec.stored, hr3, h4])
  have hne_sum : vlen + vcheck ≠ 65535 := fun hs =>
    h.notGood
      ⟨by rw [hb5, hb4, hal.ok, hb2, hb1, h.ok],
        (xor_eq_65535_iff hrest.lenLt hrest.checkLt).mpr hs⟩
  exact eval_header_none_block hr1 (by simp [Spec.block, hr2, Spec.stored, hr3, hr4, hne_sum])

public theorem header_stored {d c b p1 p2 b3 p3 p4 vlast vkind vlen vcheck k blk' c4}
    (hkind : HeaderStoredKind (d := d) c b p1 p2 vlast vkind)
    (hrest : HeaderStoredRest p2 b3 p3 p4 vlen vcheck)
    (hblk : HeaderStoredBlk c c4 p4 blk' vlast vlen vcheck) :
    HeaderPost d c b k c4 p4.buf blk' k := by
  have hwf5 : b.Wf → p4.buf.Wf := fun hw =>
    hrest.tCheck.wf (hrest.tLen.wf (hrest.aligned.wf (hkind.tKind.wf (hkind.tLast.wf hw))))
  have hhi : c4.hi = c.hi :=
    (congrArg (fun p => p.win.hi) hblk.posEq).symm.trans
      (hrest.tCheck.hi.trans (hrest.tLen.hi.trans (hkind.tKind.hi.trans hkind.tLast.hi)))
  rw [HeaderPost]
  refine ⟨hhi, hwf5, rfl, rfl, fun hw hbok hk win out hist ho hm => ?_⟩
  by_cases hgood : p4.buf.ok = true ∧ vlen ^^^ vcheck = 65535
  · refine ⟨.stored blk'.last vlen hist, ?_⟩
    rw [← hblk.posEq]
    exact
      header_stored_ok hkind hrest ⟨hw, hk, ho, hm, hgood.1, hgood.2⟩
        ⟨hblk.lastEq, hblk.leftEq, by simp [hblk.modeEq, hgood.2]⟩
  · refine ⟨.error, ?_⟩
    rw [← hblk.posEq]
    refine
      ⟨.error (hwf5 hw) hk ho ?_, fun hne => absurd rfl hne, fun hne => absurd rfl hne, ?_,
        fun hor more hm_more => ?_⟩
    · by_cases hb5 : p4.buf.ok = true
      · exact
          Or.inr (by simp [hblk.modeEq, show vlen ^^^ vcheck ≠ 65535 from fun h => hgood ⟨hb5, h⟩])
      · exact Or.inl (Bool.eq_false_iff.mpr hb5)
    · rw [Phase.eval_error]
      simpa using header_stored_err (more := []) hkind hrest ⟨hw, hbok, hgood, Or.inl rfl⟩
    · rw [Phase.eval_error]
      exact
        header_stored_err hkind hrest
          ⟨hw, hbok, hgood, Or.inr ⟨hor.resolve_left (fun h => h rfl), hm_more⟩⟩

/-- Fixed-block branch payload for `header_fixed`. This is proof-only evidence. -/
public structure HeaderFixedArgs {d : Slice UInt8} (c : Window 0 d.len) (c2 : Window c.lo c.hi)
    (p2 : BitPos d) (k k' : Codes) (blk' : Block) (vlast vkind : Nat) : Prop where
  /-- block type is fixed (`1`) -/
  kindOne : vkind = 1
  /-- final bit position uses `c2` -/
  posEq : p2 = BitPos.of d c2 p2.buf
  /-- literal tree models `Spec.fixedLit` -/
  litModels : Models k'.lit Spec.fixedLit
  /-- distance tree models `List.replicate 30 5` -/
  distModels : Models k'.dist (List.replicate 30 5)
  /-- length table unchanged -/
  lenTab : k'.lenTab = k.lenTab
  /-- distance table unchanged -/
  distTab : k'.distTab = k.distTab
  /-- `blk'.last` matches `vlast = 1` -/
  lastEq : blk'.last = decide (vlast = 1)
  /-- `blk'.mode = modeCodes` -/
  modeEq : blk'.mode = modeCodes

public theorem header_fixed {d c b p1 p2 vlast vkind k k' blk' c2}
    (hkind : HeaderKindBits (d := d) c b p1 p2 vlast vkind)
    (hfix : HeaderFixedArgs c c2 p2 k k' blk' vlast vkind) :
    HeaderPost d c b k c2 p2.buf blk' k' := by
  have ht1 := hkind.tLast
  have ht2 := hkind.tKind
  have hwf2 : b.Wf → p2.buf.Wf := fun hw => ht2.wf (ht1.wf hw)
  have hhi : c2.hi = c.hi :=
    (congrArg (fun p => p.win.hi) hfix.posEq).symm.trans (ht2.hi.trans ht1.hi)
  rw [HeaderPost]
  refine ⟨hhi, hwf2, hfix.lenTab, hfix.distTab, fun hw hbok hk win out hist ho hm => ?_⟩
  rw [← hfix.posEq]
  have hk' : CodesInv k' :=
    ⟨by
      rw [hfix.lenTab]
      exact hk.lenTab, by
      rw [hfix.distTab]
      exact hk.distTab⟩
  rcases Nat.lt_or_ge (BitPos.of d c b).stream.length 1 with h1 | h1
  · have hb2 := ht2.ok_false (ht1.takeShort_ok hw h1)
    refine
      ⟨.error, .error (hwf2 hw) hk' ho (Or.inl hb2), fun h => absurd rfl h, fun h => absurd rfl h,
        ?_, fun hor _ _ => absurd (hor.resolve_left (fun h => h rfl)) (by omega)⟩
    rw [Phase.eval_error]
    exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
  · have hr1 := ht1.readBits hw hkind.lastLt h1
    have hb1 : p1.buf.ok = true := (ht1.takeOk_ok hw h1).trans hbok
    have h2 :=
      ht2.le_of_ne_zero (ht1.wf hw)
        (by
          rw [hfix.kindOne]
          omega)
    have hr2 : Spec.readBits 2 p1.stream = some ⟨1, p2.stream⟩ := by
      simpa only [hfix.kindOne] using ht2.readBits (ht1.wf hw) hkind.kindLt h2
    have hb2 : p2.buf.ok = true := (ht2.takeOk_ok (ht1.wf hw) h2).trans hb1
    have hl1 := readBits_rest_length 1 _ hr1
    have hl2 := readBits_rest_length 2 _ hr2
    refine
      ⟨.codes blk'.last Spec.fixedLit (List.replicate 30 5) hist,
        .codes (hwf2 hw) hb2 hk' ho hfix.modeEq hfix.litModels hfix.distModels hm, fun _ => rfl,
        fun _ => by
        simp only [Phase.measure]
        dsimp only at hl1 hl2
        omega, ?_, fun _ more _ => ?_⟩
    · rw [hfix.lastEq, ← nat_beq_iff]
      exact Phase.eval_header_fixed ⟨hr1, hr2, rfl⟩
    · rw [hfix.lastEq, ← nat_beq_iff]
      exact Phase.eval_header_fixed ⟨readBits_append 1 hr1, readBits_append 2 hr2, rfl⟩

/-- Dynamic-header spec bit reads for `header_dynamic_some`. This is proof-only evidence. -/
private structure HeaderDynMatch {d : Slice UInt8} (p0 : BitPos d) (s1 s2 : List Bool) (vlast : Nat)
    (r : Spec.Taken Spec.Codes) : Prop where
  /-- 1-bit read for `bfinal` -/
  readLast : Spec.readBits 1 p0.stream = some ⟨vlast, s1⟩
  /-- 2-bit read for `btype = 2` -/
  readKind : Spec.readBits 2 s1 = some ⟨2, s2⟩
  /-- `Spec.dynamicHeader` succeeded with `r` -/
  dynOk : Spec.dynamicHeader s2 = some r

/-- Dynamic-header build outcome for `header_dynamic_some`. This is proof-only evidence. -/
private structure HeaderDynRes {d : Slice UInt8} (p3 : BitPos d) (k' : Codes) (res : Bool)
    (r : Spec.Taken Spec.Codes) : Prop where
  /-- `dynamicCodes` returned `true` -/
  resTrue : res = true
  /-- bit buffer stayed `ok` -/
  ok : p3.buf.ok = true
  /-- literal tree models `r.value.lit` -/
  litModels : Models k'.lit r.value.lit
  /-- distance tree models `r.value.dist` -/
  distModels : Models k'.dist r.value.dist
  /-- remaining bit stream equals `r.rest` -/
  restEq : p3.stream = r.rest

/-- State context for `header_dynamic_some`. This is proof-only evidence. -/
private structure HeaderDynState {d : Slice UInt8} (p3 : BitPos d) (k' : Codes)
    (win : Arr UInt8 98304) (out : Nat) (hist : List UInt8) : Prop where
  /-- resulting bit buffer is well-formed -/
  wf : p3.buf.Wf
  /-- code tables satisfy `CodesInv` -/
  codesInv : CodesInv k'
  /-- output offset is within the 96 KiB window -/
  outLe : out ≤ 98304
  /-- output window matches `hist` -/
  winMatches : WindowMatches hist out win

private theorem header_dynamic_some {d s1 s2 vlast k' blk' res win out hist r} {p0 p3 : BitPos d}
    (hbits : HeaderDynMatch p0 s1 s2 vlast r) (hres : HeaderDynRes p3 k' res r)
    (hblk : blk'.last = decide (vlast = 1) ∧ blk'.mode = if res then modeCodes else modeError)
    (hst : HeaderDynState p3 k' win out hist) :
    ∃ p', HeaderStepResult p0 p3 blk' k' win out hist p' := by
  have hl1 := readBits_rest_length 1 _ hbits.readLast
  have hl2 := readBits_rest_length 2 _ hbits.readKind
  have hdl := dynamicHeader_rest_length hbits.dynOk
  dsimp only at hl1 hl2
  have hext :
    ∀ more : List Bool,
      Phase.eval (.header hist) (p0.stream ++ more) =
        Phase.eval (.codes blk'.last r.value.lit r.value.dist hist) (p3.stream ++ more) :=
    fun more => by
    rw [hblk.1, ← nat_beq_iff, hres.restEq]
    exact
      Phase.eval_header_dynamic_of (r := ⟨r.value, r.rest ++ more⟩)
        (readBits_append 1 hbits.readLast) (readBits_append 2 hbits.readKind) rfl
        (dynamicHeader_append hbits.dynOk)
  refine
    ⟨.codes blk'.last r.value.lit r.value.dist hist,
      .codes hst.wf hres.ok hst.codesInv hst.outLe (by simp [hblk.2, hres.resTrue]) hres.litModels
        hres.distModels hst.winMatches,
      fun _ => rfl, fun _ => by
      simp only [Phase.measure]
      rw [hres.restEq]
      omega, by simpa using hext [], fun _ more _ => hext more⟩

/-- Dynamic-block branch payload for `header_dynamic`. This is proof-only evidence. -/
public structure HeaderDynamicArgs {d : Slice UInt8} (c : Window 0 d.len) (p2 : BitPos d)
    (k k' : Codes) (c3 : Window c.lo c.hi) (b3 : BitBuf) (blk' : Block) (res : Bool)
    (vlast vkind : Nat) : Prop where
  /-- block type is dynamic (`2`) -/
  kindTwo : vkind = 2
  /-- `dynamicCodes` postcondition -/
  dynPost : DynamicCodesPost d p2.win p2.buf k res c3 b3 k'
  /-- `blk'.last` matches `vlast = 1` -/
  lastEq : blk'.last = decide (vlast = 1)
  /-- `blk'.mode` is `modeCodes` on `true` and `modeError` on `false` -/
  modeEq : blk'.mode = if res then modeCodes else modeError

public theorem header_dynamic {d c b p1 p2 vlast vkind k k' c3 b3 blk' res}
    (hkind : HeaderKindBits (d := d) c b p1 p2 vlast vkind)
    (hdyn : HeaderDynamicArgs c p2 k k' c3 b3 blk' res vlast vkind) :
    HeaderPost d c b k c3 b3 blk' k' := by
  have hdc := hdyn.dynPost
  rw [DynamicCodesPost] at hdc
  have hwf3 : b.Wf → b3.Wf := fun hw => hdc.wf (hkind.tKind.wf (hkind.tLast.wf hw))
  rw [HeaderPost]
  refine
    ⟨hdc.hi.trans (hkind.tKind.hi.trans hkind.tLast.hi), hwf3, hdc.lenTab, hdc.distTab,
      fun hw hbok hk win out hist ho hm => ?_⟩
  have hk' : CodesInv k' :=
    ⟨by simpa only [hdc.lenTab] using hk.lenTab, by simpa only [hdc.distTab] using hk.distTab⟩
  rcases Nat.lt_or_ge (BitPos.of d c b).stream.length 1 with h1 | h1
  · have hb3 :=
      hdc.okFalse (hkind.tKind.wf (hkind.tLast.wf hw))
        (hkind.tKind.ok_false (hkind.tLast.takeShort_ok hw h1))
    refine
      ⟨.error, .error (hwf3 hw) hk' ho (Or.inl hb3), fun h => absurd rfl h, fun h => absurd rfl h,
        ?_, fun hor _ _ => absurd (hor.resolve_left (fun h => h rfl)) (by omega)⟩
    rw [Phase.eval_error]
    exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
  have hr1 := hkind.tLast.readBits hw hkind.lastLt h1
  have hb1 : p1.buf.ok = true := (hkind.tLast.takeOk_ok hw h1).trans hbok
  have h2 := hkind.tKind.le_of_ne_zero (hkind.tLast.wf hw) (by simp [hdyn.kindTwo])
  have hr2 : Spec.readBits 2 p1.stream = some ⟨2, p2.stream⟩ := by
    simpa only [hdyn.kindTwo] using hkind.tKind.readBits (hkind.tLast.wf hw) hkind.kindLt h2
  have hb2 : p2.buf.ok = true := (hkind.tKind.takeOk_ok (hkind.tLast.wf hw) h2).trans hb1
  have hl1 := readBits_rest_length 1 _ hr1
  have hl2 := readBits_rest_length 2 _ hr2
  have hw2 := hkind.tKind.wf (hkind.tLast.wf hw)
  cases hd : Spec.dynamicHeader p2.stream with
  | none =>
    have hres : res = false := hdc.onNone hw2 (Or.inr hd)
    refine
      ⟨.error, .error (hwf3 hw) hk' ho (Or.inr (by simp [hdyn.modeEq, hres])), fun h =>
        absurd rfl h, fun h => absurd rfl h, ?_, fun hor more _ => ?_⟩
    · rw [Phase.eval_error]
      exact eval_header_none_block hr1 (by simp [Spec.block, hr2, hd])
    · have hbig := hor.resolve_left (fun h => h rfl)
      dsimp only at hl1 hl2
      have hdn := dynamicHeader_none_append more (by omega) hd
      rw [Phase.eval_error]
      exact
        eval_header_none_block (readBits_append 1 hr1)
          (by simp [Spec.block, readBits_append 2 hr2, hdn])
  | some r =>
    exact
      header_dynamic_some ⟨hr1, hr2, hd⟩
        ⟨hdc.onSome_res hw2 hb2 r hd, hdc.onSome_ok hw2 hb2 r hd, hdc.onSome_lit hw2 hb2 r hd,
          hdc.onSome_dist hw2 hb2 r hd, hdc.onSome_rest hw2 hb2 r hd⟩
        ⟨hdyn.lastEq, hdyn.modeEq⟩ ⟨hwf3 hw, hk', ho, hm⟩

/-- Reserved block-type (`3`) branch payload for `header_bad_kind`.
This is proof-only evidence. -/
public structure HeaderBadKindArgs {d : Slice UInt8} (c : Window 0 d.len) (c2 : Window c.lo c.hi)
    (p2 : BitPos d) (blk' : Block) (vkind : Nat) : Prop where
  /-- final bit position uses `c2` -/
  posEq : p2 = BitPos.of d c2 p2.buf
  /-- block type is not `0` -/
  ne0 : vkind ≠ 0
  /-- block type is not `1` -/
  ne1 : vkind ≠ 1
  /-- block type is not `2` -/
  ne2 : vkind ≠ 2
  /-- `blk'.mode = modeError` -/
  modeErr : blk'.mode = modeError

public theorem header_bad_kind {d c b p1 p2 vlast vkind k blk' c2}
    (hkind : HeaderKindBits (d := d) c b p1 p2 vlast vkind)
    (hbad : HeaderBadKindArgs c c2 p2 blk' vkind) : HeaderPost d c b k c2 p2.buf blk' k := by
  have ht1 := hkind.tLast
  have ht2 := hkind.tKind
  have hwf2 : b.Wf → p2.buf.Wf := fun hw => ht2.wf (ht1.wf hw)
  have hhi : c2.hi = c.hi :=
    (congrArg (fun p => p.win.hi) hbad.posEq).symm.trans (ht2.hi.trans ht1.hi)
  rw [HeaderPost]
  refine ⟨hhi, hwf2, rfl, rfl, fun hw _ hk win out hist ho _ => ?_⟩
  have hnone :
    ∀ more : List Bool,
      more = [] ∨ 8192 ≤ (BitPos.of d c b).stream.length →
        Phase.eval (.header hist) ((BitPos.of d c b).stream ++ more) = none := by
    intro more hm
    rcases ht1.readBits_cases_append hw hkind.lastLt (hm.imp id (fun h => by omega)) with h1 |
      ⟨hr1, _, hl1⟩
    · exact eval_header_none_1 hist _ h1
    rcases ht2.readBits_cases_append (ht1.wf hw) hkind.kindLt (hm.imp id (fun h => by omega)) with
      h2 | ⟨hr2, _, _⟩
    · exact eval_header_none_block hr1 (by simp [Spec.block, h2])
    exact eval_header_none_block hr1 (by simp [Spec.block, hr2, hbad.ne0, hbad.ne1, hbad.ne2])
  rw [← hbad.posEq]
  refine
    ⟨.error, .error (hwf2 hw) hk ho (Or.inr hbad.modeErr), fun h => absurd rfl h, fun h =>
      absurd rfl h, ?_, fun hor more _ => ?_⟩
  · rw [Phase.eval_error]
    simpa using hnone [] (Or.inl rfl)
  · rw [Phase.eval_error]
    exact hnone more (Or.inr (hor.resolve_left (fun h => h rfl)))

public theorem u64_xor_toNat (a b : UInt64) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat :=
  UInt64.toNat_xor a b

public theorem copy_append_prefix (dist : Nat) :
    ∀ (n : Nat) (hist : List UInt8), ∃ added, Spec.copy dist hist n = hist ++ added
  | 0, hist => ⟨[], by simp [Spec.copy]⟩
  | n + 1, hist => by
    obtain ⟨added, h⟩ := copy_append_prefix dist n hist
    rw [copy_succ_one, h, List.append_assoc]
    exact ⟨added ++ _, rfl⟩

public theorem lenTab_parts {k : Codes} (hk : CodesInv k) {i : Nat} (hi : i < 29) :
    (k.lenTab[i]'hi).toNat % 65536 = Spec.lengthBase.getD i 0 ∧
      (k.lenTab[i]'hi).toNat / 65536 % 32 = Spec.lengthExtra.getD i 0 := by
  have heq :
    (k.lenTab[i]'hi).toNat = Spec.lengthBase.getD i 0 + Spec.lengthExtra.getD i 0 * 65536 := by
    rw [hk.lenTab]
    exact lengthCodesSpec_eq i hi
  have hb := lengthBase_le i hi
  have he := lengthExtra_le i hi
  omega

public theorem distTab_parts {k : Codes} (hk : CodesInv k) {i : Nat} (hi : i < 30) :
    (k.distTab[i]'hi).toNat % 65536 = Spec.distBase.getD i 0 ∧
      (k.distTab[i]'hi).toNat / 65536 % 32 = Spec.distExtra.getD i 0 := by
  have heq :
    (k.distTab[i]'hi).toNat = Spec.distBase.getD i 0 + Spec.distExtra.getD i 0 * 65536 := by
    rw [hk.distTab]
    exact distCodesSpec_eq i hi
  have hb := dist_sum_le i hi 0 (Nat.two_pow_pos _)
  have he := distExtra_le i hi
  omega

public theorem u64_mod_65536 (x : UInt64) : (x % 65536).toNat = x.toNat % 65536 := by
  rw [UInt64.toNat_mod]
  rfl

public theorem u64_div_65536_mod_32 (x : UInt64) :
    (x / 65536 % 32).toNat = x.toNat / 65536 % 32 := by
  rw [UInt64.toNat_mod, UInt64.toNat_div]
  rfl

public theorem u64_sub_257 {x : UInt64} (h : 257 ≤ x.toNat) : (x - 257).toNat = x.toNat - 257 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using h))]
  rfl

public theorem vector_getElem_congr_idx {α n} (v : Vector α n) {i j : Nat} (h : i = j) (hi : i < n)
    (hj : j < n) : v[i]'hi = v[j]'hj := by
  have aux : ∀ {a b : Nat} (hab : a = b) (ha : a < n) (hb : b < n), v[a]'ha = v[b]'hb := by
    intro a b hab ha hb
    subst hab
    rfl
  exact aux h hi hj

public theorem lenTab_u64_parts {k : Codes} (hk : CodesInv k) {x : UInt64} (hlo : 257 ≤ x.toNat)
    (hi : (x - 257).toNat < 29) :
    (k.lenTab[(x - 257).toNat]'hi).toNat % 65536 = Spec.lengthBase.getD (x.toNat - 257) 0 ∧
      (k.lenTab[(x - 257).toNat]'hi).toNat / 65536 % 32 =
        Spec.lengthExtra.getD (x.toNat - 257) 0 := by
  have hsub := u64_sub_257 hlo
  have hi' : x.toNat - 257 < 29 := by
    rw [← hsub]
    exact hi
  rw [vector_getElem_congr_idx k.lenTab hsub hi hi']
  exact lenTab_parts hk hi'

public theorem mod_pow64_lt {n : Nat} (hn : n < 2 ^ 64) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt hn

public theorem slice_start_bounds (d : Slice UInt8) (c : Window 0 d.len) :
    0 + d.toList.length ≤ d.toList.length ∧ d.toList.length ≤ 2 ^ 32 - 1 := by
  have := c.inside
  simp only [sizeMax, Slice.len] at *
  omega

public theorem window_inside_step {d : Slice UInt8} (c : Window 0 d.len) {lo₁ hi₁ : Nat}
    {v : Window lo₁ hi₁} (a : Window v.lo v.hi) (h : c.lo ≤ v.lo ∧ v.hi ≤ c.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ 2 ^ 32 - 1 := by
  have := a.inside
  have := c.inside
  simp only [sizeMax] at *
  omega

public theorem window_lo_hi_of_eq {d : Slice UInt8} {c : Window 0 d.len} {lo₁ hi₁ : Nat}
    {v : Window lo₁ hi₁} (hv : v.lo = c.lo ∧ v.hi = c.hi) : c.lo ≤ v.lo ∧ v.hi ≤ c.hi :=
  ⟨Nat.le_of_eq hv.1.symm, Nat.le_of_eq hv.2⟩

public theorem window_lo_hi_of_sub {d : Slice UInt8} {c : Window 0 d.len} {lo₁ hi₁ : Nat}
    {v : Window lo₁ hi₁} (u : Window c.lo c.hi) (hv : v.lo = u.lo ∧ v.hi = u.hi) :
    c.lo ≤ v.lo ∧ v.hi ≤ c.hi := by
  have := u.inside
  omega

/-- Mutable registers threaded through `Inflate.stored` and `Inflate.code`. This is data. -/
public structure StoredRegs where
  /-- bit buffer -/
  buf : BitBuf
  /-- block state -/
  blk : Block
  /-- 96 KiB sliding output window -/
  win : Arr UInt8 98304

/-- All decoder registers threaded through `Inflate.inflate`. This is data. -/
public structure DecodeRegs where
  /-- bit buffer -/
  buf : BitBuf
  /-- block state -/
  blk : Block
  /-- active Huffman codes -/
  codes : Codes
  /-- 96 KiB sliding output window -/
  win : Arr UInt8 98304

/-- Result of one `Inflate.code` step in the abstract `Phase` machine.
This is proof-only evidence. -/
private structure CodeStepResult {d : Slice UInt8} (p0 p' : BitPos d) (k : Codes) (st' : StoredRegs)
    (out res : Nat) (p p'ph : Phase) : Prop where
  /-- window upper bound stays unchanged -/
  hi : p'.win.hi = p0.win.hi
  /-- state invariant holds at `p'ph` -/
  inv : StateInv st'.buf st'.blk k st'.win res p'ph
  /-- output bytes match the phase transition -/
  stepOut : Phase.StepOut p p'ph out res
  /-- phase evaluation agrees on the current stream -/
  evalEq : Phase.eval p p0.stream = Phase.eval p'ph p'.stream
  /-- non-error phase strictly decreases measure -/
  meas : p'ph ≠ .error → Phase.measure p'ph p'.stream < Phase.measure p p0.stream
  /-- phase evaluation agrees on any byte-aligned extension when non-error or ≥ 8192 bits remain -/
  evalExt :
    (p'ph ≠ .error ∨ 8192 ≤ p0.stream.length) →
      ∀ more : List Bool,
        more.length % 8 = 0 → Phase.eval p (p0.stream ++ more) = Phase.eval p'ph (p'.stream ++ more)

/-- Structured body of `CodePost`. This is proof-only evidence. -/
private structure CodeBody (d : Slice UInt8) (c : Window 0 d.len) (st : StoredRegs) (k : Codes)
    (out res : Nat) (c' : Window c.lo c.hi) (st' : StoredRegs) : Prop where
  /-- result stays within the 96 KiB window -/
  resLe : res ≤ 98304
  /-- at most 258 bytes are written -/
  res258 : res ≤ out + 258
  /-- advancing from `.codes` yields a matching phase step -/
  step :
    st.buf.Wf →
      st.buf.ok = true →
      CodesInv k →
      st.blk.mode = modeCodes →
      out + 258 ≤ 98304 →
      ∀ hist litLens distLens,
        Models k.lit litLens →
          Models k.dist distLens →
          WindowMatches hist out st.win →
          ∃ p',
            CodeStepResult (BitPos.of d c st.buf) (BitPos.of d c' st'.buf) k st' out res
              (.codes st.blk.last litLens distLens hist) p'

@[irreducible]
public def CodePost (d : Slice UInt8) (c : Window 0 d.len) (st : StoredRegs) (k : Codes)
    (out res : Nat) (c' : Window c.lo c.hi) (st' : StoredRegs) : Prop :=
  CodeBody d c st k out res c' st'

public theorem code_lit {d c st k out vsym c1 b1}
    (hdec : ∀ l, Models k.lit l → DecodedAt (BitPos.of d c st.buf) (BitPos.of d c1 b1) l vsym)
    (h : vsym < 256 ∧ out + 258 ≤ 98304) :
    CodePost d c st k out (out + 1) c1
      ⟨b1, st.blk, st.win.set out (UInt8.ofNat vsym) (by omega)⟩ := by
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw hbok hk hm _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hdec litLens hml
  obtain ⟨hit⟩ := hd1.of_ne hw (by omega)
  have hpos := decodeFrom_pos_len litLens 15 0 0 _ hit.t hit.hdec
  have hlt : hit.t.value < 256 := by
    have := hit.hval
    omega
  have heval :=
    Phase.eval_codes_lit (last := st.blk.last) (distLens := distLens) (hist := hist) ⟨hit.hdec, hlt⟩
  refine
    ⟨.codes st.blk.last litLens distLens (hist ++ [UInt8.ofNat vsym]), hd1.hi,
      .codes (hd1.wf hw) (hit.hok.trans hbok) hk (by omega) hm hml hmd (hwin.push (by omega) _),
      ⟨[UInt8.ofNat vsym], rfl, rfl⟩, ?_, fun _ => ?_, fun _ more _ => ?_⟩
  · rw [← hit.hval] at heval
    rw [hit.hrest]
    exact heval
  · simp only [Phase.measure]
    rw [hit.hrest]
    omega
  · have hev :=
      Phase.eval_codes_lit (last := st.blk.last) (distLens := distLens) (hist := hist) (sym :=
        ⟨hit.t.value, hit.t.rest ++ more⟩) ⟨decodeSymbol_append hit.hdec, hlt⟩
    rw [← hit.hval] at hev
    simpa only [hit.hrest] using hev

/-- End-of-block branch payload for `code_eob`. This is proof-only evidence. -/
public structure CodeEobArgs (st : StoredRegs) (blk' : Block) (out vsym : Nat) : Prop where
  /-- decoded symbol is end-of-block (`256`) -/
  symEq : vsym = 256
  /-- room remains for up to 258 bytes -/
  outRoom : out + 258 ≤ 98304
  /-- `blk'.last` preserved -/
  lastEq : blk'.last = st.blk.last
  /-- `blk'.mode` switches to `modeEnd` if `last` else `modeHeader` -/
  modeEq : blk'.mode = if st.blk.last then modeEnd else modeHeader

public theorem code_eob {d c st k out vsym c1 b1 blk'}
    (hdec : ∀ l, Models k.lit l → DecodedAt (BitPos.of d c st.buf) (BitPos.of d c1 b1) l vsym)
    (h : CodeEobArgs st blk' out vsym) : CodePost d c st k out out c1 ⟨b1, blk', st.win⟩ := by
  have hout := h.outRoom
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw hbok hk _ _ hist litLens distLens hml _ hwin => ?_⟩
  have hd1 := hdec litLens hml
  obtain ⟨hit⟩ :=
    hd1.of_ne hw
      (by
        have := h.symEq
        omega)
  have hpos := decodeFrom_pos_len litLens 15 0 0 _ hit.t hit.hdec
  have h256 : hit.t.value = 256 := by
    have := hit.hval
    have := h.symEq
    omega
  have heval :=
    Phase.eval_codes_eob (last := st.blk.last) (distLens := distLens) (hist := hist)
      ⟨hit.hdec, h256⟩
  have hst : StateInv b1 blk' k st.win out (if st.blk.last then .done hist else .header hist) := by
    cases hbl : st.blk.last
    · exact
        .header (hd1.wf hw) (hit.hok.trans hbok) hk (by omega)
          (by
            rw [h.modeEq, hbl]
            rfl)
          hwin
    · exact
        .done (hd1.wf hw) (hit.hok.trans hbok) hk (by omega)
          (by
            rw [h.modeEq, hbl]
            rfl)
          hwin
  have hstep :
    Phase.StepOut (.codes st.blk.last litLens distLens hist)
      (if st.blk.last then .done hist else .header hist) out out := by
    cases st.blk.last <;> exact ⟨[], by simp [Phase.hist], rfl⟩
  refine
    ⟨if st.blk.last then .done hist else .header hist, hd1.hi, hst, hstep, ?_, fun _ => ?_,
      fun _ more _ => ?_⟩
  · rw [hit.hrest]
    exact heval
  · cases st.blk.last
    · simp only [Bool.false_eq_true, ↓reduceIte, Phase.measure]
      rw [hit.hrest]
      omega
    · simp only [↓reduceIte, Phase.measure]
      rw [hit.hrest]
      omega
  · have hev :=
      Phase.eval_codes_eob (last := st.blk.last) (distLens := distLens) (hist := hist) (sym :=
        ⟨hit.t.value, hit.t.rest ++ more⟩) ⟨decodeSymbol_append hit.hdec, h256⟩
    simpa only [hit.hrest] using hev

/-- Out-of-range literal/length symbol payload for `code_sym_bad`. This is proof-only evidence. -/
public structure CodeSymBadArgs (blk' : Block) (out vsym : Nat) : Prop where
  /-- decoded symbol exceeds `285` -/
  symGt : 285 < vsym
  /-- room remains for up to 258 bytes -/
  outRoom : out + 258 ≤ 98304
  /-- `blk'.mode = modeError` -/
  modeErr : blk'.mode = modeError

public theorem code_sym_bad {d c st k out vsym c1 b1 blk'}
    (hdec : ∀ l, Models k.lit l → DecodedAt (BitPos.of d c st.buf) (BitPos.of d c1 b1) l vsym)
    (h : CodeSymBadArgs blk' out vsym) : CodePost d c st k out out c1 ⟨b1, blk', st.win⟩ := by
  have hout := h.outRoom
  have hgt := h.symGt
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw _ hk _ _ hist litLens distLens hml _ _ => ?_⟩
  have hd1 := hdec litLens hml
  have hnone :
    ∀ more : List Bool,
      more = [] ∨ 8192 ≤ (BitPos.of d c st.buf).stream.length →
        Phase.eval (.codes st.blk.last litLens distLens hist)
            ((BitPos.of d c st.buf).stream ++ more) =
          none := by
    intro more hm
    have hstep :
      ∀ fuel,
        Spec.codes litLens distLens (fuel + 1) ((BitPos.of d c st.buf).stream ++ more) hist =
          none := by
      intro fuel
      rw [Spec.codes.eq_2]
      rcases hd1.decode_cases_append hw (hm.imp id (fun h => by omega)) with h0 | ⟨hd, _, _⟩
      · simp [Option.bind_eq_bind, h0]
      · simp [Option.bind_eq_bind, hd, show ¬vsym < 256 by omega, show vsym ≠ 256 by omega,
          show ¬vsym - 257 < 29 by omega]
    cases st.blk.last <;> simp [Phase.eval, hstep _]
  refine
    ⟨.error, hd1.hi, .error (hd1.wf hw) hk (by omega) (Or.inr h.modeErr), rfl, ?_, fun hne =>
      absurd rfl hne, fun hor more _ => ?_⟩
  · rw [Phase.eval_error]
    simpa using hnone [] (Or.inl rfl)
  · rw [Phase.eval_error]
    exact hnone more (Or.inr (hor.resolve_left (fun h => h rfl)))

/-- Decoded length token followed by an invalid distance symbol (`> 29`).
This is proof-only evidence. -/
public structure CodeDsymBadLen {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p1 p2 p3 : BitPos d) (k : Codes) (vsym lex ev1 vdsym : Nat) : Prop where
  /-- literal/length symbol decode -/
  decLit : ∀ l, Models k.lit l → DecodedAt (BitPos.of d c b) p1 l vsym
  /-- symbol is at least `257` -/
  symGe : 257 ≤ vsym
  /-- symbol is at most `285` -/
  symLe : vsym ≤ 285
  /-- extra length bits read -/
  tookLex : TookAt p1 p2 lex ev1
  /-- extra length value fits in `lex` bits -/
  ev1Lt : ev1 < 2 ^ lex
  /-- `lex` matches `Spec.lengthExtra` under `CodesInv k` -/
  lexEq : CodesInv k → lex = Spec.lengthExtra.getD (vsym - 257) 0
  /-- distance symbol decode -/
  decDist : ∀ l, Models k.dist l → DecodedAt p2 p3 l vdsym
  /-- distance symbol exceeds `29` -/
  dsymGt : 29 < vdsym

/-- Evaluation context for `code_dsym_bad_eval`. This is proof-only evidence. -/
private structure CodeDsymBadCtx {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf) (k : Codes)
    (litLens distLens : List Nat) (more : List Bool) : Prop where
  /-- starting bit buffer is well-formed -/
  wf : b.Wf
  /-- code tables satisfy `CodesInv` -/
  codesInv : CodesInv k
  /-- literal tree models `litLens` -/
  litModels : Models k.lit litLens
  /-- distance tree models `distLens` -/
  distModels : Models k.dist distLens
  /-- either no extension or ≥ 8192 bits remain -/
  mode : more = [] ∨ 8192 ≤ (BitPos.of d c b).stream.length

/-- Error output payload for `code_dsym_bad`. This is proof-only evidence. -/
public structure CodeDsymBadArgs {d : Slice UInt8} (c : Window 0 d.len) (c3 : Window c.lo c.hi)
    (st : StoredRegs) (b : BitBuf) (p3 : BitPos d) (blk' : Block) (out : Nat) : Prop where
  /-- `b` equals `st.buf` -/
  bufEq : b = st.buf
  /-- final bit position uses `c3` -/
  posEq : p3 = BitPos.of d c3 p3.buf
  /-- room remains for up to 258 bytes -/
  outRoom : out + 258 ≤ 98304
  /-- `blk'.mode = modeError` -/
  modeErr : blk'.mode = modeError

/-- Unified plain and extended error proof for `code_dsym_bad`. -/
private theorem code_dsym_bad_eval
    {d c b p1 p2 p3 vsym lex ev1 vdsym k last litLens distLens hist more}
    (hok : CodeDsymBadLen (d := d) c b p1 p2 p3 k vsym lex ev1 vdsym)
    (h : CodeDsymBadCtx c b k litLens distLens more) :
    Phase.eval (.codes last litLens distLens hist) ((BitPos.of d c b).stream ++ more) = none := by
  have hd1 := hok.decLit litLens h.litModels
  have hlo := hok.symGe
  have hhi := hok.symLe
  have ht1 := hok.tookLex
  have hhex := hok.lexEq h.codesInv
  have hd2 := hok.decDist distLens h.distModels
  have hvds := hok.dsymGt
  have hlex5 := lengthExtra_le_5 (vsym - 257)
  have hnone :
    ∀ fuel,
      Spec.codes litLens distLens (fuel + 1) ((BitPos.of d c b).stream ++ more) hist = none := by
    intro fuel
    rw [Spec.codes.eq_2]
    rcases hd1.decode_cases_append h.wf (h.mode.imp id (fun h => by omega)) with h0 | ⟨hd1', _, hl1⟩
    · simp [Option.bind_eq_bind, h0]
    simp only [Option.bind_eq_bind, hd1', Option.bind_some, show ¬vsym < 256 by omega,
      show vsym ≠ 256 by omega, show vsym - 257 < 29 by omega, reduceIte]
    rw [← hhex]
    rcases
      ht1.readExtra_cases_append (base := Spec.lengthBase.getD (vsym - 257) 0) (hd1.wf h.wf)
        hok.ev1Lt (h.mode.imp id (fun h => by omega)) with
      hre0 | ⟨hre1, _, hl2⟩
    · rw [hre0, Option.bind_none]
    rw [hre1, Option.bind_some]
    rcases hd2.decode_cases_append (ht1.wf (hd1.wf h.wf)) (h.mode.imp id (fun h => by omega)) with
      hds0 | ⟨hds1, _, _⟩
    · rw [hds0, Option.bind_none]
    simp [hds1, show ¬vdsym < 30 by omega]
  cases last <;> simp [Phase.eval, hnone _]

public theorem code_dsym_bad {d c st k out c3 blk' b p1 p2 p3 vsym lex ev1 vdsym}
    (hok : CodeDsymBadLen (d := d) c b p1 p2 p3 k vsym lex ev1 vdsym)
    (h : CodeDsymBadArgs c c3 st b p3 blk' out) :
    CodePost d c st k out out c3 ⟨p3.buf, blk', st.win⟩ := by
  have hout := h.outRoom
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw _ hk _ _ hist litLens distLens hml hmd _ => ?_⟩
  have hd1 := hok.decLit litLens hml
  have ht1 := hok.tookLex
  have hd2 := hok.decDist distLens hmd
  have hw0 : b.Wf := by
    rw [h.bufEq]
    exact hw
  have hwf3 : p3.buf.Wf := hd2.wf (ht1.wf (hd1.wf hw0))
  have hhi : c3.hi = c.hi :=
    (congrArg (fun p => p.win.hi) h.posEq).symm.trans (hd2.hi.trans (ht1.hi.trans hd1.hi))
  refine
    ⟨.error, hhi, .error hwf3 hk (by omega) (Or.inr h.modeErr), rfl, ?_, fun hne => absurd rfl hne,
      fun hor more _ => ?_⟩
  · rw [Phase.eval_error, ← h.bufEq]
    simpa using code_dsym_bad_eval (more := []) hok ⟨hw0, hk, hml, hmd, Or.inl rfl⟩
  · have hbig := hor.resolve_left (fun h => h rfl)
    rw [Phase.eval_error, ← h.bufEq]
    exact code_dsym_bad_eval hok ⟨hw0, hk, hml, hmd, Or.inr (by rwa [h.bufEq])⟩

/-- Length-token fields for `copy_step_bounds`. This is proof-only evidence. -/
private structure CopyLenBoundArgs (k : Codes) (vsym lbase lex ev1 : Nat) : Prop where
  /-- symbol is at least `257` -/
  symGe : 257 ≤ vsym
  /-- symbol is at most `285` -/
  symLe : vsym ≤ 285
  /-- `lbase` matches `Spec.lengthBase` under `CodesInv k` -/
  lbaseEq : CodesInv k → lbase = Spec.lengthBase.getD (vsym - 257) 0
  /-- `lex` matches `Spec.lengthExtra` under `CodesInv k` -/
  lexEq : CodesInv k → lex = Spec.lengthExtra.getD (vsym - 257) 0
  /-- extra length value fits in `lex` bits -/
  ev1Lt : ev1 < 2 ^ lex

/-- Distance-token fields for `copy_step_bounds`. This is proof-only evidence. -/
private structure CopyDistBoundArgs (k : Codes) (vdsym dbase dex ev2 : Nat) : Prop where
  /-- distance symbol is at most `29` -/
  dsymLe : vdsym ≤ 29
  /-- `dbase` matches `Spec.distBase` under `CodesInv k` -/
  dbaseEq : CodesInv k → dbase = Spec.distBase.getD vdsym 0
  /-- `dex` matches `Spec.distExtra` under `CodesInv k` -/
  dexEq : CodesInv k → dex = Spec.distExtra.getD vdsym 0
  /-- extra distance value fits in `dex` bits -/
  ev2Lt : ev2 < 2 ^ dex

/-- Arithmetic bounds on decoded copy length and distance. This is proof-only evidence. -/
private structure CopyBounds (lbase ev1 dbase ev2 : Nat) : Prop where
  /-- decoded copy length is at most `258` -/
  lenLe : lbase + ev1 ≤ 258
  /-- decoded copy distance is positive -/
  distPos : 0 < dbase + ev2
  /-- decoded copy distance is at most `32768` -/
  distLe : dbase + ev2 ≤ 32768
  /-- copy length does not overflow `UInt64` -/
  lenMod : (lbase + ev1) % 2 ^ 64 = lbase + ev1
  /-- copy distance does not overflow `UInt64` -/
  distMod : (dbase + ev2) % 2 ^ 64 = dbase + ev2

/-- Arithmetic bounds on `lbase + ev1` and `dbase + ev2` for a copy token. -/
private theorem copy_step_bounds {k vsym lbase lex ev1 vdsym dbase dex ev2}
    (hlen : CopyLenBoundArgs k vsym lbase lex ev1) (hdist : CopyDistBoundArgs k vdsym dbase dex ev2)
    (hk : CodesInv k) : CopyBounds lbase ev1 dbase ev2 := by
  have hlb := hlen.lbaseEq hk
  have hle := hlen.lexEq hk
  have hdb := hdist.dbaseEq hk
  have hde := hdist.dexEq hk
  have hvs_sub : vsym - 257 < 29 :=
    Nat.sub_lt_left_of_lt_add hlen.symGe (Nat.lt_succ_of_le hlen.symLe)
  have hlen_le : lbase + ev1 ≤ 258 := by
    rw [hlb]
    exact
      length_sum_le (vsym - 257) hvs_sub ev1
        (by
          rw [← hle]
          exact hlen.ev1Lt)
  have hdist_pos : 0 < dbase + ev2 := by
    have := distBase_pos vdsym (Nat.lt_succ_of_le hdist.dsymLe)
    omega
  have hdist_le : dbase + ev2 ≤ 32768 := by
    rw [hdb]
    exact
      dist_sum_le vdsym (Nat.lt_succ_of_le hdist.dsymLe) ev2
        (by
          rw [← hde]
          exact hdist.ev2Lt)
  exact
    ⟨hlen_le, hdist_pos, hdist_le, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen_le (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdist_le (by decide))⟩

/-- Decoded length symbol and extra length bits for a copy token in `Inflate.code`.
This is proof-only evidence. -/
public structure CodeCopyLen {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf) (p1 p2 : BitPos d)
    (k : Codes) (vsym lbase lex ev1 : Nat) : Prop where
  /-- literal/length symbol decode -/
  decLit : ∀ l, Models k.lit l → DecodedAt (BitPos.of d c b) p1 l vsym
  /-- symbol is at least `257` -/
  symGe : 257 ≤ vsym
  /-- symbol is at most `285` -/
  symLe : vsym ≤ 285
  /-- `lbase` matches `Spec.lengthBase` under `CodesInv k` -/
  lbaseEq : CodesInv k → lbase = Spec.lengthBase.getD (vsym - 257) 0
  /-- `lex` matches `Spec.lengthExtra` under `CodesInv k` -/
  lexEq : CodesInv k → lex = Spec.lengthExtra.getD (vsym - 257) 0
  /-- extra length bits read -/
  tookLex : TookAt p1 p2 lex ev1
  /-- extra length value fits in `lex` bits -/
  ev1Lt : ev1 < 2 ^ lex

/-- Decoded distance symbol and extra distance bits for a copy token in `Inflate.code`.
This is proof-only evidence. -/
public structure CodeCopyDist {d : Slice UInt8} (p2 p3 p4 : BitPos d) (k : Codes)
    (vdsym dbase dex ev2 : Nat) : Prop where
  /-- distance symbol decode -/
  decDist : ∀ l, Models k.dist l → DecodedAt p2 p3 l vdsym
  /-- distance symbol is at most `29` -/
  dsymLe : vdsym ≤ 29
  /-- `dbase` matches `Spec.distBase` under `CodesInv k` -/
  dbaseEq : CodesInv k → dbase = Spec.distBase.getD vdsym 0
  /-- `dex` matches `Spec.distExtra` under `CodesInv k` -/
  dexEq : CodesInv k → dex = Spec.distExtra.getD vdsym 0
  /-- extra distance bits read -/
  tookDex : TookAt p3 p4 dex ev2
  /-- extra distance value fits in `dex` bits -/
  ev2Lt : ev2 < 2 ^ dex

/-- Shared decoder state context for copy evaluation helpers. This is proof-only evidence. -/
private structure CodeCopyEvalCtx (b : BitBuf) (k : Codes) (litLens distLens : List Nat) :
    Prop where
  /-- starting bit buffer is well-formed -/
  wf : b.Wf
  /-- starting bit buffer is `ok` -/
  ok : b.ok = true
  /-- code tables satisfy `CodesInv` -/
  codesInv : CodesInv k
  /-- literal tree models `litLens` -/
  litModels : Models k.lit litLens
  /-- distance tree models `distLens` -/
  distModels : Models k.dist distLens

/-- Error context for `code_copy_fail_eval`. This is proof-only evidence. -/
private structure CodeCopyFailCtx {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p4 : BitPos d) (lbase ev1 dbase ev2 out : Nat) (hist : List UInt8) (win : Arr UInt8 98304)
    (more : List Bool) : Prop where
  /-- output window matches `hist` -/
  winMatches : WindowMatches hist out win
  /-- either no extension or ≥ 8192 bits remain -/
  mode : more = [] ∨ 8192 ≤ (BitPos.of d c b).stream.length
  /-- copy precondition failed -/
  notGood :
    ¬(p4.buf.ok = true ∧
        0 < (dbase + ev2) % 2 ^ 64 ∧ (dbase + ev2) % 2 ^ 64 ≤ out ∧ (lbase + ev1) % 2 ^ 64 ≤ 258)

/-- Error branch payload for `code_copy_fail`. This is proof-only evidence. -/
public structure CodeCopyFailArgs {d : Slice UInt8} (c : Window 0 d.len) (c4 : Window c.lo c.hi)
    (st : StoredRegs) (b : BitBuf) (p4 : BitPos d) (blk' : Block) (lbase ev1 dbase ev2 out : Nat) :
    Prop where
  /-- `b` equals `st.buf` -/
  bufEq : b = st.buf
  /-- final bit position uses `c4` -/
  posEq : p4 = BitPos.of d c4 p4.buf
  /-- room remains for up to 258 bytes -/
  outRoom : out + 258 ≤ 98304
  /-- `blk'.mode = modeError` -/
  modeErr : blk'.mode = modeError
  /-- copy precondition failed -/
  notGood :
    ¬(p4.buf.ok = true ∧
        0 < (dbase + ev2) % 2 ^ 64 ∧ (dbase + ev2) % 2 ^ 64 ≤ out ∧ (lbase + ev1) % 2 ^ 64 ≤ 258)

/-- Unified plain and extended error proof for `code_copy_fail`. -/
private theorem code_copy_fail_eval
    {d c b p1 p2 p3 p4 vsym lbase lex ev1 vdsym dbase dex ev2 k last litLens distLens hist out win
      more}
    (hlen : CodeCopyLen (d := d) c b p1 p2 k vsym lbase lex ev1)
    (hdist : CodeCopyDist p2 p3 p4 k vdsym dbase dex ev2)
    (h1 : CodeCopyEvalCtx b k litLens distLens)
    (h2 : CodeCopyFailCtx c b p4 lbase ev1 dbase ev2 out hist win more) :
    Phase.eval (.codes last litLens distLens hist)
        ((BitPos.of d (lo := 0) (hi := d.len) c b).stream ++ more) =
      none := by
  have hk := h1.codesInv
  have hd1 := hlen.decLit litLens h1.litModels
  have ht1 := hlen.tookLex
  have hd2 := hdist.decDist distLens h1.distModels
  have ht2 := hdist.tookDex
  have hbd :=
    copy_step_bounds ⟨hlen.symGe, hlen.symLe, hlen.lbaseEq, hlen.lexEq, hlen.ev1Lt⟩
      ⟨hdist.dsymLe, hdist.dbaseEq, hdist.dexEq, hdist.ev2Lt⟩ hk
  have hlex5 := lengthExtra_le_5 (vsym - 257)
  have hdex13 := distExtra_le_13 vdsym
  have hsymGe := hlen.symGe
  have hsymLe := hlen.symLe
  have hdsymLe := hdist.dsymLe
  have hnone :
    ∀ fuel,
      Spec.codes litLens distLens (fuel + 1) ((BitPos.of d c b).stream ++ more) hist = none := by
    intro fuel
    rw [Spec.codes.eq_2]
    rcases hd1.decode_cases_append h1.wf (h2.mode.imp id (fun h => by omega)) with h0 |
      ⟨hd1', hb1, hl1⟩
    · simp [Option.bind_eq_bind, h0]
    simp only [Option.bind_eq_bind, hd1', Option.bind_some, show ¬vsym < 256 by omega,
      show vsym ≠ 256 by omega, show vsym - 257 < 29 by omega, reduceIte]
    have hhex1 := hlen.lexEq hk
    rw [← hhex1, ← hlen.lbaseEq hk]
    rcases
      ht1.readExtra_cases_append (base := lbase) (hd1.wf h1.wf) hlen.ev1Lt
        (h2.mode.imp id (fun h => by omega)) with
      hre10 | ⟨hre1, hb2, hl2⟩
    · rw [hre10, Option.bind_none]
    rw [hre1, Option.bind_some]
    rcases hd2.decode_cases_append (ht1.wf (hd1.wf h1.wf)) (h2.mode.imp id (fun h => by omega)) with
      hds0 | ⟨hds1, hb3, hl3⟩
    · rw [hds0, Option.bind_none]
    simp only [hds1, Option.bind_some, show vdsym < 30 by omega, reduceIte]
    have hhex2 := hdist.dexEq hk
    rw [← hhex2, ← hdist.dbaseEq hk]
    rcases
      ht2.readExtra_cases_append (base := dbase) (hd2.wf (ht1.wf (hd1.wf h1.wf))) hdist.ev2Lt
        (h2.mode.imp id (fun h => by omega)) with
      hre20 | ⟨hre2, hb4, _⟩
    · rw [hre20, Option.bind_none]
    have hb4t : p4.buf.ok = true := by rw [hb4, hb3, hb2, hb1, h1.ok]
    have hnot_dist : ¬dbase + ev2 ≤ hist.length := by
      have hfail := h2.notGood
      rw [hbd.distMod, hbd.lenMod] at hfail
      exact fun hle_hist =>
        hfail ⟨hb4t, hbd.distPos, (h2.winMatches.dist_le_iff hbd.distLe).mpr hle_hist, hbd.lenLe⟩
    simp [hre2, hnot_dist]
  cases last <;> simp [Phase.eval, hnone _]

public theorem code_copy_fail
    {d c st k out c4 blk' b p1 p2 p3 p4 vsym lbase lex ev1 vdsym dbase dex ev2}
    (hlen : CodeCopyLen (d := d) c b p1 p2 k vsym lbase lex ev1)
    (hdist : CodeCopyDist p2 p3 p4 k vdsym dbase dex ev2)
    (h : CodeCopyFailArgs c c4 st b p4 blk' lbase ev1 dbase ev2 out) :
    CodePost d c st k out out c4 ⟨p4.buf, blk', st.win⟩ := by
  have hout := h.outRoom
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw hbok hk _ _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hlen.decLit litLens hml
  have ht1 := hlen.tookLex
  have hd2 := hdist.decDist distLens hmd
  have ht2 := hdist.tookDex
  have hw0 : b.Wf := by
    rw [h.bufEq]
    exact hw
  have hbok0 : b.ok = true := by
    rw [h.bufEq]
    exact hbok
  have hwf4 : p4.buf.Wf := ht2.wf (hd2.wf (ht1.wf (hd1.wf hw0)))
  have hhi : c4.hi = c.hi :=
    (congrArg (fun p => p.win.hi) h.posEq).symm.trans
      (ht2.hi.trans (hd2.hi.trans (ht1.hi.trans hd1.hi)))
  refine
    ⟨.error, hhi, .error hwf4 hk (by omega) (Or.inr h.modeErr), rfl, ?_, fun hne => absurd rfl hne,
      fun hor more _ => ?_⟩
  · rw [Phase.eval_error, ← h.bufEq]
    simpa using
      code_copy_fail_eval (more := []) hlen hdist ⟨hw0, hbok0, hk, hml, hmd⟩
        ⟨hwin, Or.inl rfl, h.notGood⟩
  · have hbig := hor.resolve_left (fun h => h rfl)
    rw [Phase.eval_error, ← h.bufEq]
    exact
      code_copy_fail_eval hlen hdist ⟨hw0, hbok0, hk, hml, hmd⟩
        ⟨hwin, Or.inr (by rwa [h.bufEq]), h.notGood⟩

/-- Context for `code_copy_ok_eval`. This is proof-only evidence. -/
private structure CodeCopyOkCtx {d : Slice UInt8} (b : BitBuf) (p4 : BitPos d) (k : Codes)
    (litLens distLens : List Nat) (dbase ev2 : Nat) (hist : List UInt8) : Prop where
  /-- starting bit buffer is well-formed -/
  wf : b.Wf
  /-- bit buffer stayed `ok` through the distance extra bits -/
  ok : p4.buf.ok = true
  /-- code tables satisfy `CodesInv` -/
  codesInv : CodesInv k
  /-- literal tree models `litLens` -/
  litModels : Models k.lit litLens
  /-- distance tree models `distLens` -/
  distModels : Models k.dist distLens
  /-- copy distance fits within `hist` -/
  distLeHist : dbase + ev2 ≤ hist.length

/-- Evaluation result for a valid copy step. This is proof-only evidence. -/
private structure CodeCopyOkResult {d : Slice UInt8} (c : Window 0 d.len) (b : BitBuf)
    (p4 : BitPos d) (lbase ev1 dbase ev2 : Nat) (last : Bool) (litLens distLens : List Nat)
    (hist : List UInt8) : Prop where
  /-- phase evaluation agrees on the current stream -/
  evalEq :
    Phase.eval (.codes last litLens distLens hist) (BitPos.of d c b).stream =
      Phase.eval
        (.codes last litLens distLens
          (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64)))
        p4.stream
  /-- phase measure strictly decreases -/
  meas :
    Phase.measure
        (.codes last litLens distLens
          (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64)))
        p4.stream <
      Phase.measure (.codes last litLens distLens hist) (BitPos.of d c b).stream
  /-- phase evaluation agrees on any stream extension `more` -/
  evalExt :
    ∀ more : List Bool,
      Phase.eval (.codes last litLens distLens hist) ((BitPos.of d c b).stream ++ more) =
        Phase.eval
          (.codes last litLens distLens
            (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64)))
          (p4.stream ++ more)

/-- Valid copy branch payload for `code_copy_ok`. This is proof-only evidence. -/
public structure CodeCopyOkArgs {d : Slice UInt8} (c : Window 0 d.len) (c4 : Window c.lo c.hi)
    (st : StoredRegs) (b : BitBuf) (p4 : BitPos d) (win' : Arr UInt8 98304)
    (lbase ev1 dbase ev2 out : Nat) : Prop where
  /-- `b` equals `st.buf` -/
  bufEq : b = st.buf
  /-- final bit position uses `c4` -/
  posEq : p4 = BitPos.of d c4 p4.buf
  /-- bit buffer stayed `ok` -/
  ok : p4.buf.ok = true
  /-- copy distance is positive -/
  distPos : 0 < (dbase + ev2) % 2 ^ 64
  /-- copy distance does not exceed `out` -/
  distLeOut : (dbase + ev2) % 2 ^ 64 ≤ out
  /-- copy length is at most `258` -/
  lenLe258 : (lbase + ev1) % 2 ^ 64 ≤ 258
  /-- room remains for up to 258 bytes -/
  outRoom : out + 258 ≤ 98304
  /-- `copyBytes` preserves `WindowMatches` -/
  winStep :
    ∀ hist,
      WindowMatches hist out st.win →
        WindowMatches (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64))
          (out + (lbase + ev1) % 2 ^ 64) win'

/-- Evaluation, measure decrease, and extension agreement for a valid copy step. -/
private theorem code_copy_ok_eval
    {d c b p1 p2 p3 p4 vsym lbase lex ev1 vdsym dbase dex ev2 k last litLens distLens hist}
    (hlen : CodeCopyLen (d := d) c b p1 p2 k vsym lbase lex ev1)
    (hdist : CodeCopyDist p2 p3 p4 k vdsym dbase dex ev2)
    (h : CodeCopyOkCtx b p4 k litLens distLens dbase ev2 hist) :
    CodeCopyOkResult c b p4 lbase ev1 dbase ev2 last litLens distLens hist := by
  have hk := h.codesInv
  have hd1 := hlen.decLit litLens h.litModels
  have ht1 := hlen.tookLex
  have hd2 := hdist.decDist distLens h.distModels
  have ht2 := hdist.tookDex
  have hb3 : p3.buf.ok = true := ht2.okMono h.ok
  have hb2 : p2.buf.ok = true := hd2.okMono hb3
  have hbd :=
    copy_step_bounds ⟨hlen.symGe, hlen.symLe, hlen.lbaseEq, hlen.lexEq, hlen.ev1Lt⟩
      ⟨hdist.dsymLe, hdist.dbaseEq, hdist.dexEq, hdist.ev2Lt⟩ hk
  have hsymGe := hlen.symGe
  have hsymLe := hlen.symLe
  have hdsymLe := hdist.dsymLe
  obtain ⟨hit1⟩ := hd1.of_ne h.wf (by omega)
  have hvs_eq := hit1.hval
  have hre1 :
    Spec.readExtra (Spec.lengthBase.getD (hit1.t.value - 257) 0)
        (Spec.lengthExtra.getD (hit1.t.value - 257) 0) hit1.t.rest =
      some ⟨lbase + ev1, p2.stream⟩ := by
    rw [← hit1.hrest, ← hvs_eq, ← hlen.lexEq hk, ← hlen.lbaseEq hk]
    exact ht1.readExtra_of_ok (hd1.wf h.wf) hlen.ev1Lt hb2
  obtain ⟨hit2⟩ := hd2.of_ne (ht1.wf (hd1.wf h.wf)) (by omega)
  have hvds_eq := hit2.hval
  have hre2 :
    Spec.readExtra (Spec.distBase.getD hit2.t.value 0) (Spec.distExtra.getD hit2.t.value 0)
        hit2.t.rest =
      some ⟨dbase + ev2, p4.stream⟩ := by
    rw [← hit2.hrest, ← hvds_eq, ← hdist.dexEq hk, ← hdist.dbaseEq hk]
    exact ht2.readExtra_of_ok (hd2.wf (ht1.wf (hd1.wf h.wf))) hdist.ev2Lt h.ok
  have hpos1 := decodeFrom_pos_len litLens 15 0 0 _ hit1.t hit1.hdec
  have hrl1 := readExtra_rest_length hre1
  have hpos2 := decodeFrom_pos_len distLens 15 0 0 _ hit2.t hit2.hdec
  have hrd2 := readExtra_rest_length hre2
  have hext :
    ∀ more : List Bool,
      Phase.eval (.codes last litLens distLens hist) ((BitPos.of d c b).stream ++ more) =
        Phase.eval
          (.codes last litLens distLens
            (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64)))
          (p4.stream ++ more) :=
    fun more => by
    have hev :=
      Phase.eval_codes_copy (last := last) (sym := ⟨hit1.t.value, hit1.t.rest ++ more⟩) (len :=
        ⟨lbase + ev1, p2.stream ++ more⟩) (dsym := ⟨hit2.t.value, hit2.t.rest ++ more⟩) (dist :=
        ⟨dbase + ev2, p4.stream ++ more⟩)
        ⟨decodeSymbol_append hit1.hdec, by
          dsimp only
          omega, by
          dsimp only
          omega, readExtra_append hre1, decodeSymbol_append hit2.hdec, by
          dsimp only
          omega, readExtra_append hre2, h.distLeHist⟩
    simpa only [hbd.distMod, hbd.lenMod] using hev
  exact
    ⟨by simpa using hext [], by
      simp only [Phase.measure]
      dsimp only at hrl1 hrd2
      omega, hext⟩

public theorem code_copy_ok
    {d c st k out c4 win' b p1 p2 p3 p4 vsym lbase lex ev1 vdsym dbase dex ev2}
    (hlen : CodeCopyLen (d := d) c b p1 p2 k vsym lbase lex ev1)
    (hdist : CodeCopyDist p2 p3 p4 k vdsym dbase dex ev2)
    (h : CodeCopyOkArgs c c4 st b p4 win' lbase ev1 dbase ev2 out) :
    CodePost d c st k out (out + (lbase + ev1) % 2 ^ 64) c4 ⟨p4.buf, st.blk, win'⟩ := by
  have hlle := h.lenLe258
  have ho := h.outRoom
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw _ hk hm _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hlen.decLit litLens hml
  have ht1 := hlen.tookLex
  have hd2 := hdist.decDist distLens hmd
  have ht2 := hdist.tookDex
  have hw0 : b.Wf := by
    rw [h.bufEq]
    exact hw
  have hbd :=
    copy_step_bounds ⟨hlen.symGe, hlen.symLe, hlen.lbaseEq, hlen.lexEq, hlen.ev1Lt⟩
      ⟨hdist.dsymLe, hdist.dbaseEq, hdist.dexEq, hdist.ev2Lt⟩ hk
  have hd_hist : dbase + ev2 ≤ hist.length :=
    (hwin.dist_le_iff hbd.distLe).mp
      (by
        rw [← hbd.distMod]
        exact h.distLeOut)
  have hres := code_copy_ok_eval (last := st.blk.last) hlen hdist ⟨hw0, h.ok, hk, hml, hmd, hd_hist⟩
  obtain ⟨added, hcopy⟩ := copy_append_prefix ((dbase + ev2) % 2 ^ 64) ((lbase + ev1) % 2 ^ 64) hist
  have hclen : added.length = (lbase + ev1) % 2 ^ 64 := by
    have := copy_length ((dbase + ev2) % 2 ^ 64) ((lbase + ev1) % 2 ^ 64) hist
    rw [hcopy, List.length_append] at this
    omega
  have hhi : c4.hi = c.hi :=
    (congrArg (fun p => p.win.hi) h.posEq).symm.trans
      (ht2.hi.trans (hd2.hi.trans (ht1.hi.trans hd1.hi)))
  refine
    ⟨.codes st.blk.last litLens distLens
        (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64)),
      hhi,
      .codes (ht2.wf (hd2.wf (ht1.wf (hd1.wf hw0)))) h.ok hk (by omega) hm hml hmd
        (h.winStep hist hwin),
      ⟨added, hcopy, by omega⟩, ?_, fun _ => ?_, fun _ more _ => ?_⟩
  · rw [← h.bufEq, ← h.posEq]
    exact hres.evalEq
  · rw [← h.bufEq, ← h.posEq]
    exact hres.meas
  · rw [← h.bufEq, ← h.posEq]
    exact hres.evalExt more

public theorem window_rest_length (d : Slice UInt8) {lo hi : Nat} (c : Window lo hi)
    (hci : c.hi ≤ d.toList.length) : (Window.rest d c).length = c.hi - c.lo := by
  have hc := c.inside
  simp only [Window.rest, List.length_take, List.length_drop]
  omega

public theorem window_rest_advance (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat} (c : Window lo₁ hi₁)
    (c' : Window lo₂ hi₂) {n : Nat} (h : c'.lo = c.lo + n ∧ c'.hi = c.hi ∧ n ≤ c.hi - c.lo) :
    Window.rest d c' = (Window.rest d c).drop n := by
  simp only [Window.rest, h.1, h.2.1, List.drop_take, List.drop_drop]
  rw [show c.hi - (c.lo + n) = c.hi - c.lo - n by omega, Nat.add_comm c.lo n]

public theorem u64_sub_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

public theorem u64_sub_one {a : UInt64} (h : 1 ≤ a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  simpa using u64_sub_le (a := a) (b := 1) (by simpa using h)

public theorem u64_sub_ofNat {a : UInt64} {n : Nat} (hle : n ≤ a.toNat) (hn : n < 2 ^ 64) :
    (a - UInt64.ofNat n).toNat = a.toNat - n := by
  rw [u64_sub_le
      (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
        exact hle),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- Reindexed `copyFromCursor` postcondition. This is proof-only evidence. -/
public structure CopyFromCursorRes {d : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat} (c : Window lo₁ hi₁)
    (c' : Window lo₂ hi₂) (win win' : Arr UInt8 98304) (out n : Nat) : Prop where
  /-- lower cursor bound preserved before advancing -/
  loEq : c'.lo = c.lo
  /-- upper cursor bound preserved -/
  hiEq : c'.hi = c.hi
  /-- copied `n` bytes append `(Window.rest d c).take n` to `hist` -/
  winStep :
    n ≤ 65536 →
      ∀ hist,
        WindowMatches hist out win → WindowMatches (hist ++ (Window.rest d c).take n) (out + n) win'

public theorem copyFromCursorPost_of {d : Slice UInt8} (s : PosSpan d) {win win' : Arr UInt8 98304}
    {out n : Nat}
    (hc :
      s.a.lo = s.w.lo ∧
        s.a.hi = s.w.hi ∧
        (n ≤ 65536 →
          ∀ hist,
            WindowMatches hist out win →
              WindowMatches (hist ++ (Window.rest s.d' s.w).take n) (out + n) win')) :
    CopyFromCursorRes (d := d) s.c s.c' win win' out n := by
  have hrest : Window.rest s.d' s.w = Window.rest d s.c := by
    simp only [Window.rest, s.hd, s.wLo, s.wHi]
  have h22 := hc.2.2
  rw [hrest] at h22
  exact ⟨by rw [s.c'Lo, hc.1, s.wLo], by rw [s.c'Hi, hc.2.1, s.wHi], h22⟩

public theorem copy_advance_bounds {d : Slice UInt8} (c : Window 0 d.len) {w₂ : Window c.lo c.hi}
    {n : Nat} (h : w₂.lo = c.lo ∧ w₂.hi = c.hi ∧ n ≤ c.hi - c.lo) :
    c.lo ≤ w₂.lo + n ∧ w₂.lo + n ≤ w₂.hi ∧ w₂.hi ≤ c.hi ∧ c.hi ≤ 2 ^ 32 - 1 := by
  have := c.inside
  simp only [sizeMax] at *
  omega

public theorem decide_eq_true_any {p : Prop} {inst : Decidable p} :
    (@decide p inst = true) = p := by cases inst <;> simp

/-- Result of one `Inflate.stored` step in the abstract `Phase` machine.
This is proof-only evidence. -/
private structure StoredStepResult {d : Slice UInt8} (p0 p' : BitPos d) (k : Codes)
    (st' : StoredRegs) (out room res : Nat) (p p'ph : Phase) (left0 : Nat) : Prop where
  /-- state invariant holds at `p'ph` -/
  inv : StateInv st'.buf st'.blk k st'.win res p'ph
  /-- output bytes match the phase transition -/
  stepOut : Phase.StepOut p p'ph out res
  /-- phase evaluation agrees on the current stream -/
  evalEq : Phase.eval p p0.stream = Phase.eval p'ph p'.stream
  /-- non-error phase strictly decreases measure whenever progress is possible -/
  meas :
    p'ph ≠ .error →
      (0 < room ∨ left0 = 0) → Phase.measure p'ph p'.stream < Phase.measure p p0.stream
  /-- phase evaluation agrees on any byte-aligned extension when non-error or ≥ 8192 bits remain -/
  evalExt :
    (p'ph ≠ .error ∨ 8192 ≤ p0.stream.length) →
      ∀ more : List Bool,
        more.length % 8 = 0 → Phase.eval p (p0.stream ++ more) = Phase.eval p'ph (p'.stream ++ more)

/-- Structured body of `StoredPost`. This is proof-only evidence. -/
private structure StoredBody (d : Slice UInt8) (c : Window 0 d.len) (st : StoredRegs)
    (out room res : Nat) {lo' hi' : Nat} (c' : Window lo' hi') (st' : StoredRegs) : Prop where
  /-- window upper bound stays unchanged -/
  hi : c'.hi = c.hi
  /-- bit-buffer well-formedness is preserved -/
  wf : st.buf.Wf → st'.buf.Wf
  /-- result stays within the 96 KiB window -/
  resLe : res ≤ 98304
  /-- at most `room` bytes are written -/
  resRoom : res ≤ out + room
  /-- advancing from `.stored` yields a matching phase step -/
  step :
    st.buf.Wf →
      st.buf.ok = true →
      st.blk.mode = modeStored →
      st.buf.count.toNat % 8 = 0 →
      st.blk.left.toNat < 65536 →
      out + room ≤ 98304 →
      ∀ k hist,
        CodesInv k →
          WindowMatches hist out st.win →
          ∃ p',
            StoredStepResult (BitPos.of d c st.buf) (BitPos.of d c' st'.buf) k st' out room res
              (.stored st.blk.last st.blk.left.toNat hist) p' st.blk.left.toNat

@[irreducible]
public def StoredPost (d : Slice UInt8) (c : Window 0 d.len) (st : StoredRegs) (out room res : Nat)
    {lo' hi' : Nat} (c' : Window lo' hi') (st' : StoredRegs) : Prop :=
  StoredBody d c st out room res c' st'

/-- Stored-block completion payload for `stored_done`. This is proof-only evidence. -/
public structure StoredDoneArgs {d : Slice UInt8} (c : Window 0 d.len) (st : StoredRegs)
    (blk' : Block) (out room : Nat) {lo' hi' : Nat} (c' : Window lo' hi') : Prop where
  /-- remaining stored-block byte count is `0` -/
  leftZero : st.blk.left.toNat = 0
  /-- room stays within the 96 KiB window -/
  outRoom : out + room ≤ 98304
  /-- `blk'.last` preserved -/
  lastEq : blk'.last = st.blk.last
  /-- `blk'.mode` switches to `modeEnd` if `last` else `modeHeader` -/
  modeEq : blk'.mode = if st.blk.last then modeEnd else modeHeader
  /-- cursor lower bound unchanged -/
  loEq : c'.lo = c.lo
  /-- cursor upper bound unchanged -/
  hiEq : c'.hi = c.hi

public theorem stored_done {d c st blk' out room lo' hi' c'}
    (h : StoredDoneArgs (d := d) c st blk' out room (lo' := lo') (hi' := hi') c') :
    StoredPost d c st out room out (lo' := lo') (hi' := hi') c' ⟨st.buf, blk', st.win⟩ := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, h.loEq, h.hiEq]
  have hout := h.outRoom
  rw [StoredPost]
  refine ⟨h.hiEq, id, by omega, by omega, fun hw hbok h0 _ _ _ k hist hk hm => ?_⟩
  have hst :
    StateInv st.buf blk' k st.win out (if st.blk.last then .done hist else .header hist) := by
    cases hbl : st.blk.last
    · exact
        .header hw hbok hk (by omega)
          (by
            rw [h.modeEq, hbl]
            rfl)
          hm
    · exact
        .done hw hbok hk (by omega)
          (by
            rw [h.modeEq, hbl]
            rfl)
          hm
  have hstep :
    Phase.StepOut (.stored st.blk.last st.blk.left.toNat hist)
      (if st.blk.last then .done hist else .header hist) out out := by
    cases st.blk.last <;> exact ⟨[], by simp [Phase.hist], rfl⟩
  refine
    ⟨if st.blk.last then .done hist else .header hist, hst, hstep, ?_, fun _ _ => ?_,
      fun _ more _ => ?_⟩
  · simp only [BitPos.stream, hrest, h.leftZero]
    exact Phase.eval_stored_zero st.blk.last hist _
  · simp only [BitPos.stream, hrest]
    cases st.blk.last <;> simp [Phase.measure]
  · simp only [BitPos.stream, hrest, h.leftZero]
    exact Phase.eval_stored_zero st.blk.last hist _

/-- Zero-room stored-block payload for `stored_no_room`. This is proof-only evidence. -/
public structure StoredNoRoomArgs {d : Slice UInt8} (c : Window 0 d.len) (st : StoredRegs)
    (out : Nat) {lo' hi' : Nat} (c' : Window lo' hi') : Prop where
  /-- remaining stored-block byte count is nonzero -/
  leftNe : st.blk.left.toNat ≠ 0
  /-- output offset is within the 96 KiB window -/
  outLe : out + 0 ≤ 98304
  /-- cursor lower bound unchanged -/
  loEq : c'.lo = c.lo
  /-- cursor upper bound unchanged -/
  hiEq : c'.hi = c.hi

public theorem stored_no_room {d c st out lo' hi' c'}
    (h : StoredNoRoomArgs (d := d) c st out (lo' := lo') (hi' := hi') c') :
    StoredPost d c st out 0 out (lo' := lo') (hi' := hi') c' st := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, h.loEq, h.hiEq]
  have hout := h.outLe
  have hleft := h.leftNe
  rw [StoredPost]
  refine ⟨h.hiEq, id, by omega, by omega, fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  refine
    ⟨.stored st.blk.last st.blk.left.toNat hist, .stored hw hbok hk (by omega) hm hm8 hl hwin,
      ⟨[], by simp [Phase.hist], rfl⟩, by simp only [BitPos.stream, hrest], fun _ hor0 => by omega,
      fun _ more _ => by simp only [BitPos.stream, hrest]⟩

/-- Single buffered stored-byte payload for `stored_buf_byte`. This is proof-only evidence. -/
public structure StoredBufByteArgs (st : StoredRegs) (blk' : Block) (out room v : Nat) : Prop where
  /-- byte value fits in 8 bits -/
  vLt : v < 2 ^ 8
  /-- bit buffer holds at least 8 bits -/
  cntGe : 8 ≤ st.buf.count.toNat
  /-- remaining stored-block byte count is nonzero -/
  leftNe : st.blk.left.toNat ≠ 0
  /-- room is nonzero -/
  roomNe : room ≠ 0
  /-- output plus room stays within 96 KiB -/
  outRoom : out + room ≤ 98304
  /-- block mode preserved -/
  modeEq : blk'.mode = st.blk.mode
  /-- block `last` flag preserved -/
  lastEq : blk'.last = st.blk.last
  /-- remaining count decremented by 1 -/
  leftEq : blk'.left.toNat = st.blk.left.toNat - 1

public theorem stored_buf_byte {d c st blk' out room v p1}
    (ht : TookAt (BitPos.of d c st.buf) p1 8 v) (h : StoredBufByteArgs st blk' out room v) :
    StoredPost d c st out room (out + 1) p1.win
      ⟨p1.buf, blk',
        st.win.set out (UInt8.ofNat v)
          (by
            have := h.outRoom; have := h.roomNe; omega)⟩ := by
  have hcnt := h.cntGe
  have hleft_ne := h.leftNe
  have hroom_ne := h.roomNe
  have hor := h.outRoom
  have hleft' := h.leftEq
  rw [StoredPost]
  refine ⟨ht.hi, ht.wf, by omega, by omega, fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  have h8 : 8 ≤ (BitPos.of d c st.buf).stream.length := by
    rw [BitPos.stream, BitBuf.length_stream]
    dsimp only [BitPos.of]
    omega
  have hb1 := ht.takeOk_ok hw h8
  have hrb := ht.readBytes_one hw h.vLt h8
  have hrl := readBytes_rest_length 1 _ hrb
  have hmod8 : p1.buf.count.toNat % 8 = 0 := by
    rw [← length_stream_mod8 (Window.rest d p1.win) p1.buf]
    have hl0 := length_stream_mod8 (Window.rest d c) st.buf
    dsimp only at hrl
    dsimp only [BitPos.stream, BitPos.of] at hrl
    omega
  have hl_eq : st.blk.left.toNat = 1 + blk'.left.toNat := by omega
  have heval :=
    Phase.eval_stored_add (last := st.blk.last) (n := blk'.left.toNat) (hist := hist) hrb
  rw [← hl_eq] at heval
  have hst :
    StateInv p1.buf blk' k (st.win.set out (UInt8.ofNat v) (by omega)) (out + 1)
      (.stored st.blk.last blk'.left.toNat (hist ++ [UInt8.ofNat v])) := by
    have hst' :=
      StateInv.stored (ht.wf hw) (hb1.trans hbok) hk (by omega) (by rw [h.modeEq, hm]) hmod8
        (by omega) (hwin.push (by omega) (UInt8.ofNat v))
    rw [h.lastEq] at hst'
    exact hst'
  refine
    ⟨.stored st.blk.last blk'.left.toNat (hist ++ [UInt8.ofNat v]), hst,
      ⟨[UInt8.ofNat v], rfl, rfl⟩, heval, fun _ _ => ?_, fun _ more _ => ?_⟩
  · simp only [Phase.measure]
    dsimp only at hrl
    dsimp only [BitPos.stream, BitPos.of] at hrl ⊢
    omega
  · have hev :=
      Phase.eval_stored_add (last := st.blk.last) (n := blk'.left.toNat) (hist := hist)
        (readBytes_append 1 hrb (more := more))
    simpa only [← hl_eq] using hev

/-- Cursor advance witness for `stored_copy`. This is proof-only evidence. -/
public structure StoredCursorAdv {lo₁ hi₁ lo₂ hi₂ : Nat} (c1 : Window lo₁ hi₁) (c2 : Window lo₂ hi₂)
    (n : Nat) : Prop where
  /-- lower bound advanced by `n` -/
  loEq : c2.lo = c1.lo + n
  /-- upper bound unchanged -/
  hiEq : c2.hi = c1.hi

/-- Block decrement witness for `stored_copy`. This is proof-only evidence. -/
public structure StoredBlkStep (blk blk' : Block) (n : Nat) : Prop where
  /-- block mode preserved -/
  modeEq : blk'.mode = blk.mode
  /-- block `last` flag preserved -/
  lastEq : blk'.last = blk.last
  /-- remaining byte count decremented by `n` -/
  leftEq : blk'.left.toNat = blk.left.toNat - n

/-- Combined cursor, window, block, and bit-buffer effects of `stored_copy`.
This is proof-only evidence. -/
public structure StoredCopyEffect {d : Slice UInt8} (c : Window 0 d.len) (st st' : StoredRegs)
    (out n : Nat) {lo₁ hi₁ lo₂ hi₂ : Nat} (c1 : Window lo₁ hi₁) (c2 : Window lo₂ hi₂) : Prop where
  /-- `copyFromCursor` postcondition -/
  copy : CopyFromCursorRes (d := d) c c1 st.win st'.win out n
  /-- cursor advanced by `n` -/
  adv : StoredCursorAdv c1 c2 n
  /-- block state updated -/
  blk : StoredBlkStep st.blk st'.blk n
  /-- `ok` cleared when `n = 0`, unchanged otherwise -/
  bufEq : st'.buf = if n = 0 then { st.buf with ok := false } else st.buf

/-- Preconditions for the positive-count branch of `stored_copy`. This is proof-only evidence. -/
private structure StoredCopyPosPre {d : Slice UInt8} (c : Window 0 d.len) (st : StoredRegs)
    (out room n : Nat) : Prop where
  /-- `n = min (min (c.hi - c.lo) st.blk.left) room` -/
  nEq : n = min (min (c.hi - c.lo) st.blk.left.toNat) room
  /-- output plus room stays within 96 KiB -/
  outRoom : out + room ≤ 98304
  /-- bit buffer is well-formed -/
  wf : st.buf.Wf
  /-- bit buffer is `ok` -/
  ok : st.buf.ok = true
  /-- block mode is `modeStored` -/
  modeEq : st.blk.mode = modeStored
  /-- bit buffer is empty -/
  cntZero : st.buf.count.toNat = 0
  /-- remaining stored-block byte count is below `65536` -/
  leftLt : st.blk.left.toNat < 65536
  /-- copied byte count is nonzero -/
  nNe : n ≠ 0

/-- Preconditions for `stored_copy`. This is proof-only evidence. -/
public structure StoredCopyPre {d : Slice UInt8} (c : Window 0 d.len) (st : StoredRegs)
    (out room n : Nat) : Prop where
  /-- `n = min (min (c.hi - c.lo) st.blk.left) room` -/
  nEq : n = min (min (c.hi - c.lo) st.blk.left.toNat) room
  /-- output plus room stays within 96 KiB -/
  outRoom : out + room ≤ 98304
  /-- room is nonzero -/
  roomNe : room ≠ 0
  /-- remaining stored-block byte count is nonzero -/
  leftNe : st.blk.left.toNat ≠ 0
  /-- bit buffer holds fewer than 8 bits -/
  cntLt : st.buf.count.toNat < 8

/-- Positive-count branch of `stored_copy`. -/
private theorem stored_copy_pos {d c st st' out room n lo₁ hi₁ lo₂ hi₂ c1 c2 k hist}
    (h1 : StoredCopyPosPre (d := d) c st out room n)
    (hcc :
      StoredCopyEffect c st st' out n (lo₁ := lo₁) (hi₁ := hi₁) (lo₂ := lo₂) (hi₂ := hi₂) c1 c2)
    (hk : CodesInv k) (hwin : WindowMatches hist out st.win) :
    StoredStepResult (BitPos.of d (lo := 0) (hi := d.len) c st.buf)
      (BitPos.of d (lo := lo₂) (hi := hi₂) c2 st'.buf) k st' out room (out + n)
      (.stored st.blk.last st.blk.left.toNat hist)
      (.stored st.blk.last st'.blk.left.toNat (hist ++ (Window.rest d c).take n))
      st.blk.left.toNat := by
  have hn := h1.nEq
  have hor := h1.outRoom
  have hleftLt := h1.leftLt
  have hn0 := h1.nNe
  have hblk := hcc.blk
  have hwlen := window_rest_length d c c.inside.2.2.1
  have hb_eq : st'.buf = st.buf := by simp [hcc.bufEq, hn0]
  have hn_le_len : n ≤ (Window.rest d c).length := by omega
  have hwin' := hcc.copy.winStep (by omega) hist hwin
  have hrb := readBytes_of_empty_count_zero (d := d) (c := c) (b := st.buf) h1.cntZero hn_le_len
  have hdrop : Window.rest d c2 = (Window.rest d c).drop n :=
    window_rest_advance d c c2
      ⟨by
        have := hcc.adv.loEq
        have := hcc.copy.loEq
        omega, hcc.adv.hiEq.trans hcc.copy.hiEq, by omega⟩
  have hrl := readBytes_rest_length n _ hrb
  have hl_eq : st.blk.left.toNat = n + st'.blk.left.toNat := by
    have := hblk.leftEq
    omega
  have hst :
    StateInv st'.buf st'.blk k st'.win (out + n)
      (.stored st.blk.last st'.blk.left.toNat (hist ++ (Window.rest d c).take n)) := by
    have hst' :=
      StateInv.stored (b := st'.buf)
        (by
          rw [hb_eq]
          exact h1.wf)
        (by
          rw [hb_eq]
          exact h1.ok)
        hk (by omega) (by rw [hblk.modeEq, h1.modeEq]) (by rw [hb_eq, h1.cntZero]) (by omega) hwin'
    rw [hblk.lastEq] at hst'
    exact hst'
  have hext :
    ∀ more : List Bool,
      Phase.eval (.stored st.blk.last st.blk.left.toNat hist)
          ((BitPos.of d c st.buf).stream ++ more) =
        Phase.eval (.stored st.blk.last st'.blk.left.toNat (hist ++ (Window.rest d c).take n))
          ((BitPos.of d c2 st'.buf).stream ++ more) :=
    fun more => by
    have hev :=
      Phase.eval_stored_add (last := st.blk.last) (n := st'.blk.left.toNat) (hist := hist)
        (readBytes_append n hrb (more := more))
    rw [← hl_eq, ← hdrop] at hev
    simpa only [BitPos.stream, hb_eq] using hev
  refine
    ⟨hst, ⟨(Window.rest d c).take n, rfl, by rw [List.length_take_of_le hn_le_len]⟩, by
      simpa using hext [], fun _ _ => ?_, fun _ more _ => hext more⟩
  rw [← hdrop] at hrl
  simp only [BitPos.stream, hb_eq, Phase.measure]
  dsimp only at hrl
  omega

public theorem stored_copy {d c st st' out room n lo₁ hi₁ lo₂ hi₂ c1 c2}
    (h1 : StoredCopyPre (d := d) c st out room n)
    (hcc :
      StoredCopyEffect c st st' out n (lo₁ := lo₁) (hi₁ := hi₁) (lo₂ := lo₂) (hi₂ := hi₂) c1 c2) :
    StoredPost d c st out room (out + n) (lo' := lo₂) (hi' := hi₂) c2 st' := by
  have hwf' : st.buf.Wf → st'.buf.Wf := fun hw => by
    by_cases hn0 : n = 0 <;> simp only [hcc.bufEq, hn0, reduceIte] <;> exact hw
  have hn := h1.nEq
  have hor := h1.outRoom
  have hroom := h1.roomNe
  have hleft := h1.leftNe
  have hcnt := h1.cntLt
  rw [StoredPost]
  refine
    ⟨hcc.adv.hiEq.trans hcc.copy.hiEq, hwf', by omega, by omega,
      fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  have hb0 : st.buf.count.toNat = 0 := by omega
  have hwlen := window_rest_length d c c.inside.2.2.1
  by_cases hn0 : n = 0
  · have hclen0 : (Window.rest d c).length = 0 := by omega
    have hnone :=
      readBytes_short_count_zero (d := d) (c := c) (b := st.buf) (n := st.blk.left.toNat) hb0
        (by omega)
    have hb_false : st'.buf.ok = false := by simp [hcc.bufEq, hn0]
    refine
      ⟨.error, .error (hwf' hw) hk (by omega) (Or.inl hb_false), by
        rw [hn0]
        rfl, ?_, fun h => absurd rfl h, fun hor _ _ => ?_⟩
    · rw [Phase.eval_error]
      simp [Phase.eval, BitPos.stream, hnone]
    · have hbig := hor.resolve_left (fun h => h rfl)
      simp only [BitPos.stream, BitBuf.length_stream, hb0, hclen0] at hbig
      omega
  · exact ⟨_, stored_copy_pos (c1 := c1) ⟨hn, hor, hw, hbok, hm, hb0, hl, hn0⟩ hcc hk hwin⟩

public theorem headerPost_of {d : Slice UInt8} (s : PosSpan0 d) {b b' : BitBuf} {k k' : Codes}
    {blk' : Block} (hh : HeaderPost s.d' s.w b k s.a b' blk' k') :
    HeaderPost d s.c b k s.c' b' blk' k' := by
  rw [HeaderPost] at hh ⊢
  have hrest₀ : Window.rest s.d' s.w = Window.rest d s.c := by
    simp only [Window.rest, s.hd, s.wLo, s.wHi]
  have hrest₁ : Window.rest s.d' s.a = Window.rest d s.c' := by
    simp only [Window.rest, s.hd, s.c'Lo, s.c'Hi]
  refine
    ⟨by rw [s.c'Hi, hh.hi, s.wHi], hh.wf, hh.lenTab, hh.distTab,
      fun hw0 hbok hk win out hist ho hwin => ?_⟩
  obtain ⟨p', hr⟩ := hh.step hw0 hbok hk win out hist ho hwin
  refine ⟨p', hr.inv, hr.progress_hist, ?_, ?_, ?_⟩
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.progress_meas
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.evalEq
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.evalExt

public theorem storedPost_of {d : Slice UInt8} (s : PosSpan0 d) {st st' : StoredRegs}
    {out room res : Nat} (hs : StoredPost s.d' s.w st out room res s.a st') :
    StoredPost d s.c st out room res s.c' st' := by
  rw [StoredPost] at hs ⊢
  have hrest₀ : Window.rest s.d' s.w = Window.rest d s.c := by
    simp only [Window.rest, s.hd, s.wLo, s.wHi]
  have hrest₁ : Window.rest s.d' s.a = Window.rest d s.c' := by
    simp only [Window.rest, s.hd, s.c'Lo, s.c'Hi]
  refine
    ⟨by rw [s.c'Hi, hs.hi, s.wHi], hs.wf, hs.resLe, hs.resRoom,
      fun hw0 hbok hm hm8 hl hor k hist hk hwin => ?_⟩
  obtain ⟨p', hr⟩ := hs.step hw0 hbok hm hm8 hl hor k hist hk hwin
  refine ⟨p', hr.inv, hr.stepOut, ?_, ?_, ?_⟩
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.evalEq
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.meas
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.evalExt

public theorem codePost_of {d : Slice UInt8} (s : PosSpan0 d) {st st' : StoredRegs} {k : Codes}
    {out res : Nat} (hco : CodePost s.d' s.w st k out res s.a st') :
    CodePost d s.c st k out res s.c' st' := by
  rw [CodePost] at hco ⊢
  have hrest₀ : Window.rest s.d' s.w = Window.rest d s.c := by
    simp only [Window.rest, s.hd, s.wLo, s.wHi]
  have hrest₁ : Window.rest s.d' s.a = Window.rest d s.c' := by
    simp only [Window.rest, s.hd, s.c'Lo, s.c'Hi]
  refine ⟨hco.resLe, hco.res258, fun hw0 hbok hk hm ho hist litLens distLens hml hmd hwin => ?_⟩
  obtain ⟨p', hr⟩ := hco.step hw0 hbok hk hm ho hist litLens distLens hml hmd hwin
  refine ⟨p', by rw [s.c'Hi, hr.hi, s.wHi], hr.inv, hr.stepOut, ?_, ?_, ?_⟩
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.evalEq
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.meas
  · simpa only [BitPos.stream, hrest₀, hrest₁] using hr.evalExt

@[expose, irreducible]
public def InflateStepPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf) (blk : Block)
    (k : Codes) (win : Arr UInt8 98304) (out res : Nat) {lo' hi' : Nat} (c' : Window lo' hi')
    (b' : BitBuf) (blk' : Block) (k' : Codes) (win' : Arr UInt8 98304) : Prop :=
  ∀ p,
    p ≠ .error →
      StateInv b blk k win out p →
      ∃ p',
        StateInv b' blk' k' win' res p' ∧
          c'.hi = c.hi ∧
          Phase.StepOut p p' out res ∧
          Phase.eval p (BitBuf.stream (Window.rest d c) b) =
            Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
          ((∀ h, p ≠ .done h) →
            p' ≠ .error →
            Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
              Phase.measure p (BitBuf.stream (Window.rest d c) b)) ∧
          ((p' ≠ .error ∨ 8192 ≤ (BitBuf.stream (Window.rest d c) b).length) →
            ∀ more : List Bool,
              more.length % 8 = 0 →
                Phase.eval p (BitBuf.stream (Window.rest d c) b ++ more) =
                  Phase.eval p' (BitBuf.stream (Window.rest d c') b' ++ more))

/-- Header-branch preconditions for `inflate_header`. This is proof-only evidence. -/
public structure InflateHeaderArgs {d : Slice UInt8} (c : Window 0 d.len) (c' : Window c.lo c.hi)
    (r r' : DecodeRegs) (out limit : Nat) : Prop where
  /-- at least 258 bytes of output room remain -/
  outRoom : out + 258 ≤ limit
  /-- limit fits in the 96 KiB window -/
  limitLe : limit ≤ 98304
  /-- current block mode is `modeHeader` -/
  modeEq : r.blk.mode = modeHeader
  /-- `header` call postcondition -/
  post : HeaderPost d c r.buf r.codes c' r'.buf r'.blk r'.codes

/-- Stored-branch preconditions for `inflate_stored`. This is proof-only evidence. -/
public structure InflateStoredArgs {d : Slice UInt8} (c : Window 0 d.len) (c' : Window c.lo c.hi)
    (r : DecodeRegs) (st' : StoredRegs) (out limit res : Nat) : Prop where
  /-- at least 258 bytes of output room remain -/
  outRoom : out + 258 ≤ limit
  /-- limit fits in the 96 KiB window -/
  limitLe : limit ≤ 98304
  /-- current block mode is `modeStored` -/
  modeEq : r.blk.mode = modeStored
  /-- `stored` call postcondition -/
  post : StoredPost d c ⟨r.buf, r.blk, r.win⟩ out (limit - out) res c' st'

/-- Code-branch preconditions for `inflate_code`. This is proof-only evidence. -/
public structure InflateCodeArgs {d : Slice UInt8} (c : Window 0 d.len) (c' : Window c.lo c.hi)
    (r : DecodeRegs) (st' : StoredRegs) (out limit res : Nat) : Prop where
  /-- at least 258 bytes of output room remain -/
  outRoom : out + 258 ≤ limit
  /-- limit fits in the 96 KiB window -/
  limitLe : limit ≤ 98304
  /-- current block mode is `modeCodes` -/
  modeEq : r.blk.mode = modeCodes
  /-- `code` call postcondition -/
  post : CodePost d c ⟨r.buf, r.blk, r.win⟩ r.codes out res c' st'

/-- Terminal-branch preconditions for `inflate_done`. This is proof-only evidence. -/
public structure InflateDoneArgs {d : Slice UInt8} (c : Window 0 d.len) {lo' hi' : Nat}
    (c' : Window lo' hi') (r : DecodeRegs) (out limit : Nat) : Prop where
  /-- at least 258 bytes of output room remain -/
  outRoom : out + 258 ≤ limit
  /-- limit fits in the 96 KiB window -/
  limitLe : limit ≤ 98304
  /-- block mode is not `modeHeader` -/
  neHeader : r.blk.mode ≠ modeHeader
  /-- block mode is not `modeStored` -/
  neStored : r.blk.mode ≠ modeStored
  /-- block mode is not `modeCodes` -/
  neCodes : r.blk.mode ≠ modeCodes
  /-- cursor lower bound unchanged -/
  loEq : c'.lo = c.lo
  /-- cursor upper bound unchanged -/
  hiEq : c'.hi = c.hi

public theorem inflate_header {d : Slice UInt8} {c : Window 0 d.len} {c' : Window c.lo c.hi}
    (r r' : DecodeRegs) {out limit : Nat} (h : InflateHeaderArgs c c' r r' out limit) :
    out ≤ limit ∧
      out ≤ 98304 ∧
      InflateStepPost d c r.buf r.blk r.codes r.win out out c' r'.buf r'.blk r'.codes r.win := by
  have hh := h.post
  have hm := h.modeEq
  have hout := h.outRoom
  have hlim := h.limitLe
  rw [HeaderPost] at hh
  rw [InflateStepPost]
  refine ⟨by omega, by omega, fun p hp hs => ?_⟩
  cases hs with
  | header hw hbok hk _ _
    hwin =>
    obtain ⟨p', hr⟩ := hh.step hw hbok hk r.win out _ (by omega) hwin
    refine ⟨p', hr.inv, hh.hi, ?_, hr.evalEq, fun _ hpne => hr.progress_meas hpne, hr.evalExt⟩
    cases p' with
    | error => simp only [Phase.StepOut]
    | _ =>
      have := hr.progress_hist (by simp)
      exact ⟨[], by simpa only [Phase.StepOut, Phase.hist, List.append_nil] using this, rfl⟩
  | stored hw _ _ _ hm' => simp [hm, modeHeader, modeStored] at hm'
  | codes hw _ _ _ hm' => simp [hm, modeHeader, modeCodes] at hm'
  | done hw _ _ _ hm' => simp [hm, modeHeader, modeEnd] at hm'
  | error => exact absurd rfl hp

public theorem inflate_stored {d : Slice UInt8} {c : Window 0 d.len} {c' : Window c.lo c.hi}
    (r : DecodeRegs) {st' out limit res} (h : InflateStoredArgs c c' r st' out limit res) :
    res ≤ limit ∧
      res ≤ 98304 ∧
      InflateStepPost d c r.buf r.blk r.codes r.win out res c' st'.buf st'.blk r.codes st'.win := by
  have hs_post := h.post
  have hm := h.modeEq
  have hout := h.outRoom
  have hlim := h.limitLe
  rw [StoredPost] at hs_post
  rw [InflateStepPost]
  have hres := hs_post.resLe
  have hroom := hs_post.resRoom
  refine ⟨by omega, hres, fun p hp hs => ?_⟩
  cases hs with
  | stored hw hbok hk _ hm' hm8 hl
    hwin =>
    obtain ⟨p', hr⟩ := hs_post.step hw hbok hm' hm8 hl (by omega) r.codes _ hk hwin
    exact
      ⟨p', hr.inv, hs_post.hi, hr.stepOut, hr.evalEq, fun _ hpne =>
        hr.meas hpne (Or.inl (by omega)), hr.evalExt⟩
  | header hw _ _ _ hm' => simp [hm, modeHeader, modeStored] at hm'
  | codes hw _ _ _ hm' => simp [hm, modeStored, modeCodes] at hm'
  | done hw _ _ _ hm' => simp [hm, modeStored, modeEnd] at hm'
  | error => exact absurd rfl hp

public theorem inflate_code {d : Slice UInt8} {c : Window 0 d.len} {c' : Window c.lo c.hi}
    (r : DecodeRegs) {st' out limit res} (h : InflateCodeArgs c c' r st' out limit res) :
    res ≤ limit ∧
      res ≤ 98304 ∧
      InflateStepPost d c r.buf r.blk r.codes r.win out res c' st'.buf st'.blk r.codes st'.win := by
  have hc_post := h.post
  have hm := h.modeEq
  have hout := h.outRoom
  have hlim := h.limitLe
  rw [CodePost] at hc_post
  rw [InflateStepPost]
  have hres := hc_post.resLe
  have h258 := hc_post.res258
  refine ⟨by omega, hres, fun p hp hs => ?_⟩
  cases hs with
  | codes hw hbok hk _ hm' hml hmd
    hwin =>
    obtain ⟨p', hr⟩ := hc_post.step hw hbok hk hm' (by omega) _ _ _ hml hmd hwin
    exact ⟨p', hr.inv, hr.hi, hr.stepOut, hr.evalEq, fun _ hpne => hr.meas hpne, hr.evalExt⟩
  | header hw _ _ _ hm' => simp [hm, modeHeader, modeCodes] at hm'
  | stored hw _ _ _ hm' => simp [hm, modeStored, modeCodes] at hm'
  | done hw _ _ _ hm' => simp [hm, modeCodes, modeEnd] at hm'
  | error => exact absurd rfl hp

public theorem inflate_done {d c lo' hi' c' out limit} (r : DecodeRegs)
    (h : InflateDoneArgs (d := d) c (lo' := lo') (hi' := hi') c' r out limit) :
    out ≤ limit ∧
      out ≤ 98304 ∧
      InflateStepPost d c r.buf r.blk r.codes r.win out out (lo' := lo') (hi' := hi') c' r.buf r.blk
        r.codes r.win := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, h.loEq, h.hiEq]
  have hout := h.outRoom
  have hlim := h.limitLe
  rw [InflateStepPost]
  refine ⟨by omega, by omega, fun p hp hs => ?_⟩
  cases hs with
  | done hw hbok hk _ hme hwin =>
    exact
      ⟨.done _, .done hw hbok hk (by omega) hme hwin, h.hiEq, ⟨[], by simp [Phase.hist], rfl⟩, by
        rw [hrest], fun hnd _ => absurd rfl (hnd _), fun _ _ _ => by rw [hrest]⟩
  | header hw _ _ _ hm' => exact absurd hm' h.neHeader
  | stored hw _ _ _ hm' => exact absurd hm' h.neStored
  | codes hw _ _ _ hm' => exact absurd hm' h.neCodes
  | error => exact absurd rfl hp

end Millipede.Examples.Deflate
