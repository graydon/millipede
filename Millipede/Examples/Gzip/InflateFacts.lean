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
public theorem toBits_eq_map_testBit (v : Nat) : ∀ n,
    BitBuf.toBits v n = (List.range n).map fun i => v.testBit i
  | 0 => rfl
  | n + 1 => by
    simp only [BitBuf.toBits, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [Nat.testBit_zero]; rfl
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
    BitBuf.bytesBits (b :: bs) = BitBuf.toBits b.toNat 8 ++ BitBuf.bytesBits bs := rfl

public theorem bytesBits_append (xs ys : List UInt8) :
    BitBuf.bytesBits (xs ++ ys) = BitBuf.bytesBits xs ++ BitBuf.bytesBits ys := by
  simp [BitBuf.bytesBits]

/-- `BitBuf.take` preserved under cursor re-wrapping. -/
public theorem Took.repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {n v : Nat}
    (h : BitBuf.Took d' w b n v a b') (hd : d'.toList = d.toList)
    (hw1 : w.lo = c.lo) (hw2 : w.hi = c.hi) (hc1 : c'.lo = a.lo) (hc2 : c'.hi = a.hi) :
    BitBuf.Took d c b n v c' b' := by
  refine ⟨h.okMono, by rw [hc2, h.hi, hw2], h.wf, fun hwf hn => ?_, fun hwf hlt => ?_,
    fun hwf hd' => ?_⟩
  · have ht := h.takeOk hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2] using hn)
    simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2, hc1, hc2] using ht
  · have ht := h.takeShort hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2] using hlt)
    refine ⟨ht.1, ht.2.1, by rw [hc1, ht.2.2.1, ← hc2], ?_⟩
    simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2, hc1, hc2] using ht.2.2.2
  · obtain ⟨hlo, hcnt⟩ := h.direct hwf hd'
    exact ⟨by omega, hcnt⟩

/-- Number of bits left in the stream modulo 8 equals `b.count % 8`. -/
public theorem length_stream_mod8 (bytes : List UInt8) (b : BitBuf) :
    (BitBuf.stream bytes b).length % 8 = b.count.toNat % 8 := by
  rw [BitBuf.length_stream]
  omega

/-- `BitBuf.align` matches `Spec.align` on the combined bit stream. -/
public theorem stream_align {bytes : List UInt8} {b b' : BitBuf}
    (hwf : b.Wf) (hal : BitBuf.Aligned b b') :
    BitBuf.stream bytes b' = Spec.align (BitBuf.stream bytes b) := by
  rw [Spec.align, length_stream_mod8]
  have hb := hal.bits hwf
  simp only [BitBuf.stream, hb]
  rw [List.drop_append_of_le_length]
  rw [BitBuf.length_toBits]
  exact Nat.mod_le _ _

/-! ## `Spec.readBits`, `Spec.readExtra`, and `Spec.readBytes` -/

public theorem readBits_eq_none_iff : ∀ (n : Nat) (bits : List Bool),
    Spec.readBits n bits = none ↔ bits.length < n
  | 0, _ => by simp [Spec.readBits]
  | _ + 1, [] => by simp [Spec.readBits]
  | n + 1, b :: bits => by
    simp only [Spec.readBits, Option.map_eq_none_iff]
    simp [readBits_eq_none_iff n bits]

public theorem readBits_rest_length : ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken Nat},
    Spec.readBits n bits = some r → r.rest.length + n = bits.length
  | 0, bits, r, h => by simp [Spec.readBits] at h; cases h; rfl
  | _ + 1, [], _, h => by simp [Spec.readBits] at h
  | n + 1, b :: bits, r, h => by
    simp only [Spec.readBits, Option.map_eq_some_iff] at h
    rcases h with ⟨t, ht, hreq⟩
    have ih := readBits_rest_length n bits ht
    cases hreq; simp; omega

public theorem readBits_value_lt : ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken Nat},
    Spec.readBits n bits = some r → r.value < 2 ^ n
  | 0, _, _, h => by simp [Spec.readBits] at h; cases h; simp
  | _ + 1, [], _, h => by simp [Spec.readBits] at h
  | n + 1, b :: bits, r, h => by
    simp only [Spec.readBits, Option.map_eq_some_iff] at h
    rcases h with ⟨t, ht, hreq⟩
    have ih := readBits_value_lt n bits ht
    cases hreq
    rw [Nat.pow_succ, Nat.mul_comm]
    cases b <;> simp <;> omega

public theorem readBits_of_toBits : ∀ (n : Nat) (bits : List Bool) (v : Nat),
    n ≤ bits.length → v < 2 ^ n → BitBuf.toBits v n = bits.take n →
    Spec.readBits n bits = some ⟨v, bits.drop n⟩
  | 0, _, v, _, hv, _ => by
    have : v = 0 := by omega
    subst this; simp [Spec.readBits]
  | _ + 1, [], _, hle, _, _ => by simp at hle
  | n + 1, b :: bits, v, hle, hv, hbits => by
    simp only [BitBuf.toBits, List.take_succ_cons, List.cons.injEq] at hbits
    have hdiv : v / 2 < 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm] at hv; omega
    have ih := readBits_of_toBits n bits (v / 2) (by simp at hle; omega) hdiv hbits.2
    simp only [Spec.readBits, ih, Option.map_some, List.drop_succ_cons]
    have hb : b.toNat = v % 2 := by
      rw [← hbits.1]
      cases h : decide (v % 2 = 1) <;> simp_all <;> omega
    congr 2; omega

public theorem readBits_of_took {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {c' : Window c.lo c.hi} {b' : BitBuf} {n v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ n) (ht : BitBuf.Took d c b n v c' b')
    (hle : n ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readBits n (BitBuf.stream (Window.rest d c) b) =
      some ⟨v, BitBuf.stream (Window.rest d c') b'⟩ := by
  obtain ⟨_, htake, hdrop⟩ := ht.takeOk hwf hle
  rw [readBits_of_toBits n _ v hle hv htake, hdrop]

public theorem readExtra_of_took {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {c' : Window c.lo c.hi} {b' : BitBuf} {base extra v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ extra) (ht : BitBuf.Took d c b extra v c' b')
    (hle : extra ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readExtra base extra (BitBuf.stream (Window.rest d c) b) =
      some ⟨base + v, BitBuf.stream (Window.rest d c') b'⟩ := by
  simp only [Spec.readExtra, readBits_of_took hwf hv ht hle, Option.map_some]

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

public theorem readBytes_add : ∀ (m n : Nat) (bits : List Bool),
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

public theorem readBytes_one_of_took {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {c' : Window c.lo c.hi} {b' : BitBuf} {v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ 8) (ht : BitBuf.Took d c b 8 v c' b')
    (hle : 8 ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readBytes 1 (BitBuf.stream (Window.rest d c) b) =
      some ⟨[UInt8.ofNat v], BitBuf.stream (Window.rest d c') b'⟩ := by
  simp [Spec.readBytes, readBits_of_took hwf hv ht hle]

public theorem readBytes_of_bytes {n : Nat} {xs : List UInt8} (hle : n ≤ xs.length) :
    Spec.readBytes n (BitBuf.bytesBits xs) =
      some ⟨xs.take n, BitBuf.bytesBits (xs.drop n)⟩ := by
  induction n generalizing xs with
  | zero => simp [Spec.readBytes]
  | succ n ih =>
    cases xs with
    | nil => simp at hle
    | cons x xs' =>
      rw [bytesBits_cons]
      have h8 : 8 ≤ (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').length := by simp
      have htake : (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').take 8 = BitBuf.toBits x.toNat 8 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop : (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').drop 8 = BitBuf.bytesBits xs' := by
        rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]; simp
      have hbits : Spec.readBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs') =
          some ⟨x.toNat, BitBuf.bytesBits xs'⟩ := by
        simpa [hdrop] using readBits_of_toBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs')
          x.toNat h8 x.toNat_lt htake
      simp [Spec.readBytes, hbits, ih (by simp at hle; omega)]

public theorem readBytes_of_empty {n : Nat} (hn : 0 < n) : Spec.readBytes n [] = none := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Spec.readBytes, Spec.readBits]

public theorem readBytes_bytesBits_eq_none : ∀ (n : Nat) (xs : List UInt8),
    xs.length < n → Spec.readBytes n (BitBuf.bytesBits xs) = none
  | 0, _, h => by omega
  | _ + 1, [], _ => by simp [BitBuf.bytesBits, Spec.readBytes, Spec.readBits]
  | n + 1, x :: xs, h => by
    rw [bytesBits_cons]
    have h8 : 8 ≤ (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).length := by simp
    have htake : (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).take 8 = BitBuf.toBits x.toNat 8 := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).drop 8 = BitBuf.bytesBits xs := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]; simp
    have hbits : Spec.readBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs) =
        some ⟨x.toNat, BitBuf.bytesBits xs⟩ := by
      simpa [hdrop] using readBits_of_toBits 8 _ x.toNat h8 x.toNat_lt htake
    simp [Spec.readBytes, hbits, readBytes_bytesBits_eq_none n xs (by simp at h; omega)]

public theorem readBytes_of_empty_count_zero {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {n : Nat} (hc : b.count.toNat = 0) (hle : n ≤ (Window.rest d c).length) :
    Spec.readBytes n (BitBuf.stream (Window.rest d c) b) =
      some ⟨(Window.rest d c).take n, BitBuf.stream ((Window.rest d c).drop n) b⟩ := by
  have hb0 : BitBuf.toBits b.bits.toNat b.count.toNat = [] := by rw [hc]; rfl
  simp only [BitBuf.stream, hb0, List.nil_append]
  exact readBytes_of_bytes hle

public theorem readBytes_short_count_zero {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {n : Nat} (hc : b.count.toNat = 0) (hlt : (Window.rest d c).length < n) :
    Spec.readBytes n (BitBuf.stream (Window.rest d c) b) = none := by
  have hb0 : BitBuf.toBits b.bits.toNat b.count.toNat = [] := by rw [hc]; rfl
  simp only [BitBuf.stream, hb0, List.nil_append]
  exact readBytes_bytesBits_eq_none n _ hlt

public theorem readBytes_rest_length : ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken (List UInt8)},
    Spec.readBytes n bits = some r → r.rest.length + 8 * n = bits.length
  | 0, _, _, h => by simp [Spec.readBytes] at h; cases h; simp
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

public theorem readList_add (w : Nat) : ∀ (m n : Nat) (bits : List Bool),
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

public theorem readList_length (w : Nat) : ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken (List Nat)},
    Spec.readList w n bits = some r → r.value.length = n ∧ r.rest.length + w * n = bits.length
  | 0, _, _, h => by simp [Spec.readList] at h; cases h; simp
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
      bits.length + 1 ≤ fuel₁ → fuel₁ ≤ fuel₂ →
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
      bits.length + 1 ≤ fuel₁ → fuel₁ ≤ fuel₂ →
      Spec.codes litLens distLens fuel₁ bits out = Spec.codes litLens distLens fuel₂ bits out
  | 0, _, _, _, h1, _ => by omega
  | fuel₁ + 1, fuel₂, bits, out, h1, hle => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
    conv => lhs; rw [Spec.codes.eq_2]
    conv => rhs; rw [Spec.codes.eq_2]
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
          · cases hre1 : Spec.readExtra (Spec.lengthBase.getD (sym.value - 257) 0)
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
                · cases hre2 : Spec.readExtra (Spec.distBase.getD dsym.value 0)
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
  simp_all <;> omega

public theorem xor_eq_all_ones_iff : ∀ (k a b : Nat),
    a < 2 ^ k → b < 2 ^ k → (a ^^^ b = 2 ^ k - 1 ↔ a + b = 2 ^ k - 1)
  | 0, a, b, ha, hb => by
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; simp
  | k + 1, a, b, ha, hb => by
    have ha2 : a / 2 < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at ha; omega
    have hb2 : b / 2 < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at hb; omega
    have ih := xor_eq_all_ones_iff k (a / 2) (b / 2) ha2 hb2
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_comm]; omega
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
      have hxdiv : (a ^^^ b) / 2 = 2 ^ k - 1 := by rw [h1]; exact ih.mpr had
      have hxmod : (a ^^^ b) % 2 = 1 := h2.mpr hmd
      omega

public theorem xor_eq_65535_iff {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    a ^^^ b = 65535 ↔ a + b = 65535 := by
  simpa using xor_eq_all_ones_iff 16 a b ha hb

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
  · have := hw.leLen; omega

public theorem WindowMatches.get_back {hist : List UInt8} {out back : Nat}
    {win : Arr UInt8 98304} (hw : WindowMatches hist out win)
    (hpos : 0 < back) (hbo : back ≤ out) (ho : out ≤ 98304) :
    win[out - back]'(by omega) = hist.getD (hist.length - back) 0 := by
  have hlen := hw.leLen
  have hwin : win.toList.length = 98304 := by simp
  have h1 : (win.toList.take out)[out - back]? = win.toList[out - back]? := by
    rw [List.getElem?_take_of_lt (by omega)]
  have h2 : (hist.drop (hist.length - out))[out - back]? = hist[hist.length - back]? := by
    rw [List.getElem?_drop, show hist.length - out + (out - back) = hist.length - back by omega]
  have hget : win.toList[out - back]? = hist[hist.length - back]? := by
    rw [← h1, hw.bytes, h2]
  have hlt : hist.length - back < hist.length := by omega
  have hvec : win.toList[out - back]'(by omega) = win[out - back]'(by omega) := by simp
  have hopt : (some (win[out - back]'(by omega)) : Option UInt8) = some (hist[hist.length - back]'hlt) := by
    simpa [List.getElem?_eq_getElem (by omega : out - back < win.toList.length),
      List.getElem?_eq_getElem hlt, hvec] using hget
  have hval : win[out - back]'(by omega) = hist[hist.length - back]'hlt :=
    Option.some.inj hopt
  rw [hval, List.getD, List.getElem?_eq_getElem hlt]
  rfl

private theorem take_succ_set {α : Type} : ∀ (l : List α) (i : Nat) (v : α),
    i < l.length → (l.set i v).take (i + 1) = l.take i ++ [v]
  | [], _, _, h => by simp at h
  | _ :: xs, 0, v, _ => by simp
  | x :: xs, i + 1, v, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, take_succ_set xs i v (by simp at h; omega),
      List.cons_append]

public theorem WindowMatches.push {hist : List UInt8} {out : Nat}
    {win : Arr UInt8 98304} (hw : WindowMatches hist out win)
    (ho : out < 98304) (v : UInt8) :
    WindowMatches (hist ++ [v]) (out + 1) (win.set out v ho) := by
  have hlen := hw.leLen
  refine ⟨by simp; omega, ?_, ?_⟩
  · rcases hw.reach with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by omega)
  · rw [Vector.toList_set, take_succ_set win.toList out v (by simp; omega), hw.bytes]
    simp only [List.length_append, List.length_singleton]
    rw [show hist.length + 1 - (out + 1) = hist.length - out by omega,
      List.drop_append_of_le_length (Nat.sub_le _ _)]

public theorem copy_add (dist : Nat) : ∀ (a b : Nat) (out : List UInt8),
    Spec.copy dist out (a + b) = Spec.copy dist (Spec.copy dist out a) b
  | 0, b, out => by simp [Spec.copy]
  | a + 1, b, out => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [Spec.copy]
    exact copy_add dist a b _

public theorem copy_succ_one (dist a : Nat) (out : List UInt8) :
    Spec.copy dist out (a + 1) =
      Spec.copy dist out a ++ [(Spec.copy dist out a).getD ((Spec.copy dist out a).length - dist) 0] := by
  rw [copy_add dist a 1 out]
  rfl

public theorem copy_length (dist : Nat) : ∀ (count : Nat) (out : List UInt8),
    (Spec.copy dist out count).length = out.length + count
  | 0, out => by simp [Spec.copy]
  | count + 1, out => by
    simp only [Spec.copy, copy_length dist count]
    simp; omega

public theorem WindowMatches.slide {hist : List UInt8} {out : Nat}
    {win win' : Arr UInt8 98304} (hw : WindowMatches hist out win)
    (ho : 32768 ≤ out) (ho9 : out ≤ 98304)
    (hslide : ∀ (k : Nat) (hk : k < 32768),
      win'[k]'(by omega) = win[out - 32768 + k]'(by omega)) :
    WindowMatches hist 32768 win' := by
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
    have h2 : (hist.drop (hist.length - out))[out - 32768 + k]? =
        hist[hist.length - 32768 + k]? := by
      rw [List.getElem?_drop, show hist.length - out + (out - 32768 + k) = hist.length - 32768 + k by omega]
    have hget := congrArg (·[out - 32768 + k]?) hw.bytes
    rw [h1, h2] at hget
    simpa [List.getElem?_eq_getElem (by omega : out - 32768 + k < win.toList.length)] using hget
  · simp only [List.getElem?_take, hk, reduceIte]
    have hle : hist.length - (hist.length - 32768) ≤ k := by omega
    rw [List.getElem?_eq_none (by simp; omega)]

public theorem WindowMatches.eq_hist {hist : List UInt8} {out : Nat}
    {win : Arr UInt8 98304} (hw : WindowMatches hist out win) (heq : out = hist.length) :
    win.toList.take out = hist := by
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
      · cases h; exact ⟨Nat.le_refl _, ‹_›⟩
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
        · cases h; exact hpos
        · split at h
          · simp only [List.getD_eq_getElem?_getD] at h
            cases hre1 : Spec.readExtra (Spec.lengthBase[sym.value - 257]?.getD 0)
                (Spec.lengthExtra[sym.value - 257]?.getD 0) sym.rest with
            | none => simp [hre1] at h
            | some len =>
              rw [hre1, Option.bind_some] at h
              have hrl : len.rest.length + Spec.lengthExtra.getD (sym.value - 257) 0 = sym.rest.length := by
                simpa [List.getD] using readExtra_rest_length hre1
              cases hdec2 : Spec.decodeSymbol distLens len.rest with
              | none => simp [hdec2] at h
              | some dsym =>
                rw [hdec2, Option.bind_some] at h
                have hpos2 := decodeFrom_pos_len distLens 15 0 0 len.rest dsym hdec2
                split at h
                · cases hre2 : Spec.readExtra (Spec.distBase[dsym.value]?.getD 0)
                      (Spec.distExtra[dsym.value]?.getD 0) dsym.rest with
                  | none => simp [hre2] at h
                  | some dist =>
                    rw [hre2, Option.bind_some] at h
                    have hrd : dist.rest.length + Spec.distExtra.getD dsym.value 0 = dsym.rest.length := by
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
          · cases h5 : Spec.readLengths (Spec.codeLengthLengths listed.value)
                (hlit.value + hdist.value) (listed.rest.length + 1) [] listed.rest with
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
    · have hs := stored_rest_length h; omega
    · split at h
      · have hc := codes_rest_length _ _ h; omega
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
      bits.length + 1 ≤ fuel₁ → fuel₁ ≤ fuel₂ →
      Spec.blocks fuel₁ bits out = Spec.blocks fuel₂ bits out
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
    Spec.inflate bits = Spec.blocks (bits.length + 1) bits [] := rfl

/-! ## Code-length order and `lensOf` -/

public theorem lensOf_set_lt {lens : Arr UInt8 320} {start len idx : Nat}
    {v : UInt8} (hi : idx < 320) (hlt : idx < start) :
    lensOf (lens.set idx v hi) start len = lensOf lens start len := by
  simp only [lensOf]
  refine List.map_congr_left fun i _ => ?_
  by_cases hs : start + i < 320
  · simp only [hs, reduceDIte]
    have hget : (lens.set idx v hi)[start + i]'hs = lens[start + i]'hs := by
      have hset : (lens.set idx v hi).toList[start + i]'(by simp [Vector.toList_set]; omega) =
          lens.toList[start + i]'(by simp; omega) := by
        simp only [Vector.toList_set, List.getElem_set_ne (by omega : idx ≠ start + i)]
      simpa only [Vector.getElem_toList] using hset
    simp [hget]
  · simp [hs]

public theorem lensOf_set_ge {lens : Arr UInt8 320} {start len idx : Nat}
    {v : UInt8} (hi : idx < 320) (hge : start + min len 288 ≤ idx) :
    lensOf (lens.set idx v hi) start len = lensOf lens start len := by
  simp only [lensOf]
  refine List.map_congr_left fun i hi_mem => ?_
  have hlt : i < min len 288 := List.mem_range.mp hi_mem
  by_cases hs : start + i < 320
  · simp only [hs, reduceDIte]
    have hget : (lens.set idx v hi)[start + i]'hs = lens[start + i]'hs := by
      have hset : (lens.set idx v hi).toList[start + i]'(by simp [Vector.toList_set]; omega) =
          lens.toList[start + i]'(by simp; omega) := by
        simp only [Vector.toList_set, List.getElem_set_ne (by omega : idx ≠ start + i)]
      simpa only [Vector.getElem_toList] using hset
    simp [hget]
  · simp [hs]

public theorem lensOf_set_inside {lens : Arr UInt8 320} {start len k : Nat}
    {v : UInt8} (hi : start + k < 320) (hk : k < min len 288) (hv : v.toNat < 16) :
    lensOf (lens.set (start + k) v hi) start len =
      (lensOf lens start len).set k v.toNat := by
  refine List.ext_getElem ?_ ?_
  · simp [lensOf]
  · intro i hi1 _
    have hlt : i < min len 288 := by simp [lensOf] at hi1; exact hi1
    simp only [lensOf, List.getElem_map, List.getElem_range]
    by_cases heq : i = k
    · subst heq
      simp [hi, hv, List.getElem_set_self, Vector.getElem_set_self]
    · by_cases hs : start + i < 320
      · have hget : (lens.set (start + k) v hi)[start + i]'hs = lens[start + i]'hs := by
          have hset : (lens.set (start + k) v hi).toList[start + i]'(by simp [Vector.toList_set]; omega) =
              lens.toList[start + i]'(by simp; omega) := by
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
    have hlt : i < min len 288 := by simp [lensOf] at hi1; exact hi1
    by_cases hs : start + i < 320
    · have hzi := hz i hlt hs
      simp [lensOf, hs, hzi]
    · simp [lensOf, hs]

public theorem lensOf_take_drop (lens : Arr UInt8 320) (a b : Nat)
    (ha : a ≤ 288) (hb : b ≤ 288) (hab : a + b ≤ 288) :
    lensOf lens 0 a = (lensOf lens 0 (a + b)).take a ∧
      lensOf lens a b = (lensOf lens 0 (a + b)).drop a := by
  have hm1 : min a 288 = a := Nat.min_eq_left ha
  have hm2 : min b 288 = b := Nat.min_eq_left hb
  have hm3 : min (a + b) 288 = a + b := Nat.min_eq_left hab
  constructor
  · refine List.ext_getElem ?_ ?_
    · simp [lensOf, hm1, hm3]
    · intro i hi1 _
      have hi : i < a := by simp [lensOf, hm1] at hi1; exact hi1
      simp [lensOf, hm1, hm3]
  · refine List.ext_getElem ?_ ?_
    · simp [lensOf, hm2, hm3]
    · intro i hi1 _
      have hi : i < b := by simp [lensOf, hm2] at hi1; exact hi1
      simp [lensOf, hm2, hm3, Nat.add_comm]

private theorem idxOf_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : Nat} (hi : i < l.length), l.idxOf l[i] = i
  | [], _, _, hi => by simp at hi
  | _ :: _, _, 0, _ => by simp
  | x :: xs, hnd, i + 1, hi => by
    have hi' : i < xs.length := by simp at hi; omega
    have hne : (x == xs[i]) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h
      exact (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem hi')
    simp [List.idxOf_cons, hne, idxOf_getElem_of_nodup (List.nodup_cons.mp hnd).2 hi']

public theorem codeLengthOrder_length : Spec.codeLengthOrder.length = 19 := by decide
public theorem codeLengthOrder_lt : ∀ i < 19, Spec.codeLengthOrder.getD i 0 < 19 := by decide
public theorem codeLengthOrder_nodup : Spec.codeLengthOrder.Nodup := by decide
public theorem mem_codeLengthOrder : ∀ sym < 19, sym ∈ Spec.codeLengthOrder := by decide

public theorem codeLengthLengths_nil :
    Spec.codeLengthLengths [] = List.replicate 19 0 := by decide

public theorem codeLengthLengths_append (xs : List Nat) (v : Nat) (hx : xs.length < 19) :
    Spec.codeLengthLengths (xs ++ [v]) =
      (Spec.codeLengthLengths xs).set (Spec.codeLengthOrder.getD xs.length 0) v := by
  refine List.ext_getElem ?_ ?_
  · simp [Spec.codeLengthLengths]
  · intro sym h1 _
    have hsym : sym < 19 := by simp [Spec.codeLengthLengths] at h1; exact h1
    simp only [Spec.codeLengthLengths, List.getElem_map, List.getElem_range]
    have hord_len : Spec.codeLengthOrder.length = 19 := codeLengthOrder_length
    have hord_lt : Spec.codeLengthOrder.getD xs.length 0 < 19 := codeLengthOrder_lt xs.length hx
    have hidx_lt : Spec.codeLengthOrder.idxOf sym < 19 := by
      rw [← hord_len]
      exact List.idxOf_lt_length_iff.mpr (mem_codeLengthOrder sym hsym)
    have hgetD_ord : Spec.codeLengthOrder.getD xs.length 0 = Spec.codeLengthOrder[xs.length]'(by omega) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : xs.length < Spec.codeLengthOrder.length)]
    by_cases heq : sym = Spec.codeLengthOrder.getD xs.length 0
    · subst sym
      have hidx : Spec.codeLengthOrder.idxOf (Spec.codeLengthOrder[xs.length]'(by omega)) = xs.length :=
        idxOf_getElem_of_nodup codeLengthOrder_nodup (by rw [hord_len]; exact hx)
      simp only [List.getD, List.getElem?_eq_getElem (by rw [hord_len]; exact hx),
        Option.getD_some, hidx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      have hne_idx : Spec.codeLengthOrder.idxOf sym ≠ xs.length := by
        intro hid
        have hmem : sym ∈ Spec.codeLengthOrder := mem_codeLengthOrder sym hsym
        have hgi : Spec.codeLengthOrder[xs.length]'(by omega) = sym := by
          have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
          simpa [hid] using this
        exact heq (hgetD_ord ▸ hgi.symm)
      rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
      · simp [List.getD, List.getElem?_append_left hlt]
      · simp [List.getD, List.getElem?_eq_none (by omega : xs.length ≤ Spec.codeLengthOrder.idxOf sym),
          List.getElem?_eq_none (by simp; omega : (xs ++ [v]).length ≤ Spec.codeLengthOrder.idxOf sym)]

/-! ## Fixed Huffman trees and packed tables -/

private theorem all_replicate_le15 (n l : Nat) (hl : l ≤ 15) :
    (List.replicate n l).all (fun x => decide (x ≤ 15)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hl, ih]

private theorem kraft_replicate (n l : Nat) (hl : l ≠ 0) :
    (List.map (fun len => 2 ^ (15 - len)) (List.filter (fun x => decide (x ≠ 0)) (List.replicate n l))).sum =
      n * 2 ^ (15 - l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.filter_cons]
    simp only [hl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
      List.sum_cons, ih]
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
  · subst h5; simp
  · have : (5 == k) = false := beq_false_of_ne (Ne.symm h5)
    simp [h5, this]

private theorem symbolsOf_replicate5 (n : Nat) :
    Spec.symbolsOf (List.replicate n 5) 5 = List.range n := by
  simp only [Spec.symbolsOf]
  have h1 : ∀ m, (List.range m).filter (fun s => (List.replicate n 5).getD s 0 == 5) =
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
        have hnone : (List.replicate n 5)[m]? = none := List.getElem?_eq_none (by simp; omega)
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
  · next h => rw [List.getElem?_eq_none (by simp; omega)]

private theorem decodeFrom_rep5_ge5 (n : Nat) :
    ∀ (fuel len code : Nat) (bits : List Bool), 5 ≤ len →
      Spec.decodeFrom (List.replicate n 5) fuel len code bits = none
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
            have hc : 2 * (2 * (2 * (2 * (2 * 0 + b0.toNat) + b1.toNat) + b2.toNat) + b3.toNat) + b4.toNat =
                16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat := by omega
            have h5 : (0 + 1 + 1 + 1 + 1 + 1 : Nat) = 5 := rfl
            simp only [hc, h5, symbolOf_replicate5_5, decodeFrom_rep5_ge5 n 10 5 _ rest (Nat.le_refl _)]
            by_cases hcn : 16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat < n <;>
              simp [hcn]

public theorem decodeSymbol_fixedDist30 (bits : List Bool) :
    Spec.decodeSymbol (List.replicate 30 5) bits =
      (Spec.decodeSymbol Spec.fixedDist bits).bind fun s => if s.value < 30 then some s else none := by
  have hf : Spec.fixedDist = List.replicate 32 5 := rfl
  rw [hf, decodeSymbol_replicate5 30 bits, decodeSymbol_replicate5 32 bits]
  rcases bits with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;> try rfl
  dsimp only
  split
  · next h30 =>
    have h32 : 16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat < 32 := by omega
    simp [h30, h32]
  · next h30 =>
    split <;> simp [h30]

public theorem codes_fixedDist30 (litLens : List Nat) :
    ∀ (fuel : Nat) (bits : List Bool) (out : List UInt8),
      Spec.codes litLens (List.replicate 30 5) fuel bits out =
        Spec.codes litLens Spec.fixedDist fuel bits out := by
  intro fuel
  induction fuel with
  | zero => intros; simp [Spec.codes]
  | succ fuel ih =>
    intro bits out
    conv => lhs; rw [Spec.codes.eq_2]
    conv => rhs; rw [Spec.codes.eq_2]
    cases hdec : Spec.decodeSymbol litLens bits with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some sym =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · exact ih sym.rest (out ++ [sym.value.toUInt8])
      · split
        · rfl
        · split
          · cases hre1 : Spec.readExtra (Spec.lengthBase.getD (sym.value - 257) 0)
                (Spec.lengthExtra.getD (sym.value - 257) 0) sym.rest with
            | none => simp only [Option.bind_none]
            | some len =>
              simp only [Option.bind_some, decodeSymbol_fixedDist30 len.rest, Option.bind_assoc]
              cases hdec2 : Spec.decodeSymbol Spec.fixedDist len.rest with
              | none => simp only [Option.bind_none]
              | some dsym =>
                simp only [Option.bind_some]
                by_cases hlt30 : dsym.value < 30
                · simp only [hlt30, reduceIte, Option.bind_some]
                  cases hre2 : Spec.readExtra (Spec.distBase.getD dsym.value 0)
                      (Spec.distExtra.getD dsym.value 0) dsym.rest with
                  | none => simp only [Option.bind_none]
                  | some dist =>
                    simp only [Option.bind_some]
                    split
                    · exact ih dist.rest (Spec.copy dist.value out len.value)
                    · rfl
                · simp only [hlt30, reduceIte, Option.bind_none]
          · rfl

public theorem lengthBase_le (i : Nat) (hi : i < 29) :
    Spec.lengthBase.getD i 0 ≤ 258 := by
  have : ∀ j < 29, Spec.lengthBase.getD j 0 ≤ 258 := by decide
  exact this i hi

public theorem lengthExtra_le (i : Nat) (hi : i < 29) :
    Spec.lengthExtra.getD i 0 ≤ 5 := by
  have : ∀ j < 29, Spec.lengthExtra.getD j 0 ≤ 5 := by decide
  exact this i hi

public theorem length_sum_le (i : Nat) (hi : i < 29) (ev : Nat)
    (hev : ev < 2 ^ Spec.lengthExtra.getD i 0) :
    Spec.lengthBase.getD i 0 + ev ≤ 258 := by
  have : ∀ j < 29, Spec.lengthBase.getD j 0 + (2 ^ Spec.lengthExtra.getD j 0 - 1) ≤ 258 := by
    decide
  have := this i hi
  have := Nat.one_le_two_pow (n := Spec.lengthExtra.getD i 0)
  omega

public theorem distBase_pos (i : Nat) (hi : i < 30) :
    1 ≤ Spec.distBase.getD i 0 := by
  have : ∀ j < 30, 1 ≤ Spec.distBase.getD j 0 := by decide
  exact this i hi

public theorem distExtra_le (i : Nat) (hi : i < 30) :
    Spec.distExtra.getD i 0 ≤ 13 := by
  have : ∀ j < 30, Spec.distExtra.getD j 0 ≤ 13 := by decide
  exact this i hi

public theorem dist_sum_le (i : Nat) (hi : i < 30) (dv : Nat)
    (hdv : dv < 2 ^ Spec.distExtra.getD i 0) :
    Spec.distBase.getD i 0 + dv ≤ 32768 := by
  have : ∀ j < 30, Spec.distBase.getD j 0 + (2 ^ Spec.distExtra.getD j 0 - 1) ≤ 32768 := by
    decide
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
    if last then some ⟨out, data.rest⟩
    else Spec.blocks (data.rest.length + 1) data.rest out
  | .codes last litLens distLens hist => do
    let d ← Spec.codes litLens distLens (bits.length + 1) bits hist
    if last then some d
    else Spec.blocks (d.rest.length + 1) d.rest d.out

/-- Termination measure for non-terminal `Phase` steps. -/
public def Phase.measure (p : Phase) (bits : List Bool) : Nat :=
  2 * bits.length + match p with
    | .header _ => 1
    | .stored _ _ _ => 2
    | .codes _ _ _ _ => 2
    | .done _ => 0
    | .error => 0

public theorem Phase.eval_error (bits : List Bool) : Phase.eval .error bits = none := rfl

public theorem Phase.eval_done (hist : List UInt8) (bits : List Bool) :
    Phase.eval (.done hist) bits = some ⟨hist, bits⟩ := rfl

public theorem Phase.eval_header_eq (hist : List UInt8) (bits : List Bool) :
    Phase.eval (.header hist) bits = Spec.blocks (bits.length + 1) bits hist := rfl

public theorem Phase.eval_header_stored (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht0 : btype.value = 0)
    (len : Spec.Taken Nat) (hlen : Spec.readBits 16 (Spec.align btype.rest) = some len)
    (nlen : Spec.Taken Nat) (hnlen : Spec.readBits 16 len.rest = some nlen)
    (hsum : len.value + nlen.value = 65535) :
    Phase.eval (.header hist) bits =
      Phase.eval (.stored (bfinal.value == 1) len.value hist) nlen.rest := by
  have hbfl := readBits_rest_length 1 bits hbf
  have hbtl := readBits_rest_length 2 bfinal.rest hbt
  have hll := readBits_rest_length 16 (Spec.align btype.rest) hlen
  have hnl := readBits_rest_length 16 len.rest hnlen
  have hal := align_length_le btype.rest
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp only [Option.bind_eq_bind, hbf, Option.bind_some, Spec.block, hbt, ht0, reduceIte,
    Spec.stored, hlen, hnlen, hsum, Option.bind_assoc]
  cases hdata : Spec.readBytes len.value nlen.rest with
  | none => simp
  | some data =>
    have hdl := readBytes_rest_length len.value nlen.rest hdata
    simp only [Option.bind_some]
    by_cases hfin : bfinal.value = 1
    · simp [hfin]
    · simp only [hfin, beq_iff_eq, reduceIte]
      exact (blocks_fuel_mono (fuel₁ := data.rest.length + 1) (fuel₂ := bits.length)
        (by omega) (by omega)).symm

public theorem Phase.eval_stored_zero (last : Bool) (hist : List UInt8) (bits : List Bool) :
    Phase.eval (.stored last 0 hist) bits =
      Phase.eval (if last then .done hist else .header hist) bits := by
  simp only [Phase.eval, Spec.readBytes, Option.bind_eq_bind, Option.bind_some, List.append_nil]
  cases last <;> rfl

public theorem Phase.eval_stored_add (last : Bool) (m n : Nat) (hist : List UInt8)
    (bits : List Bool) (r : Spec.Taken (List UInt8))
    (hr : Spec.readBytes m bits = some r) :
    Phase.eval (.stored last (m + n) hist) bits =
      Phase.eval (.stored last n (hist ++ r.value)) r.rest := by
  simp only [Phase.eval, readBytes_add m n bits, hr, Option.bind_eq_bind, Option.bind_some,
    Option.bind_assoc]
  cases Spec.readBytes n r.rest with
  | none => simp only [Option.bind_none]
  | some d => simp only [Option.bind_some, List.append_assoc]

public theorem Phase.eval_codes_lit (last : Bool) (litLens distLens : List Nat)
    (hist : List UInt8) (bits : List Bool) (sym : Spec.Taken Nat)
    (hdec : Spec.decodeSymbol litLens bits = some sym) (hlt : sym.value < 256) :
    Phase.eval (.codes last litLens distLens hist) bits =
      Phase.eval (.codes last litLens distLens (hist ++ [sym.value.toUInt8])) sym.rest := by
  have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hdec
  simp only [Phase.eval]
  conv => lhs; rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, hdec, Option.bind_some, hlt, reduceIte]
  rw [(codes_fuel_mono (fuel₁ := sym.rest.length + 1) (fuel₂ := bits.length)
    litLens distLens (by omega) (by omega)).symm]

public theorem Phase.eval_codes_eob (last : Bool) (litLens distLens : List Nat)
    (hist : List UInt8) (bits : List Bool) (sym : Spec.Taken Nat)
    (hdec : Spec.decodeSymbol litLens bits = some sym) (heq : sym.value = 256) :
    Phase.eval (.codes last litLens distLens hist) bits =
      Phase.eval (if last then .done hist else .header hist) sym.rest := by
  have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hdec
  simp only [Phase.eval]
  conv => lhs; rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, hdec, Option.bind_some, heq, reduceIte]
  cases last <;> rfl

public theorem Phase.eval_codes_copy (last : Bool) (litLens distLens : List Nat)
    (hist : List UInt8) (bits : List Bool) (sym : Spec.Taken Nat)
    (hdec : Spec.decodeSymbol litLens bits = some sym)
    (hlo : 257 ≤ sym.value) (hhi : sym.value ≤ 285)
    (len : Spec.Taken Nat)
    (hlen : Spec.readExtra (Spec.lengthBase.getD (sym.value - 257) 0)
      (Spec.lengthExtra.getD (sym.value - 257) 0) sym.rest = some len)
    (dsym : Spec.Taken Nat) (hdec2 : Spec.decodeSymbol distLens len.rest = some dsym)
    (hds : dsym.value < 30)
    (dist : Spec.Taken Nat)
    (hdist : Spec.readExtra (Spec.distBase.getD dsym.value 0)
      (Spec.distExtra.getD dsym.value 0) dsym.rest = some dist)
    (hdle : dist.value ≤ hist.length) :
    Phase.eval (.codes last litLens distLens hist) bits =
      Phase.eval (.codes last litLens distLens (Spec.copy dist.value hist len.value)) dist.rest := by
  have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hdec
  have hrl := readExtra_rest_length hlen
  have hpos2 := decodeFrom_pos_len distLens 15 0 0 len.rest dsym hdec2
  have hrd := readExtra_rest_length hdist
  have hnot1 : ¬ sym.value < 256 := by omega
  have hnot2 : sym.value ≠ 256 := by omega
  have hsub : sym.value - 257 < 29 := by omega
  simp only [Phase.eval]
  conv => lhs; rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, hdec, Option.bind_some, hnot1, hnot2, hsub, reduceIte,
    hlen, hdec2, hds, hdist, hdle]
  rw [(codes_fuel_mono (fuel₁ := dist.rest.length + 1) (fuel₂ := bits.length)
    litLens distLens (by omega) (by omega)).symm]

public theorem Phase.eval_header_fixed (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht1 : btype.value = 1) :
    Phase.eval (.header hist) bits =
      Phase.eval (.codes (bfinal.value == 1) Spec.fixedLit (List.replicate 30 5) hist) btype.rest := by
  have hbfl := readBits_rest_length 1 bits hbf
  have hbtl := readBits_rest_length 2 bfinal.rest hbt
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  have h10 : ¬ (1 : Nat) = 0 := by omega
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
      exact (blocks_fuel_mono (fuel₁ := d.rest.length + 1) (fuel₂ := bits.length)
        (by omega) (by omega)).symm

public theorem Phase.eval_header_dynamic (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht2 : btype.value = 2)
    (hlit : Spec.Taken Nat) (hhl : Spec.readExtra 257 5 btype.rest = some hlit)
    (hdist : Spec.Taken Nat) (hhd : Spec.readExtra 1 5 hlit.rest = some hdist)
    (hclen : Spec.Taken Nat) (hhc : Spec.readExtra 4 4 hdist.rest = some hclen)
    (listed : Spec.Taken (List Nat)) (hlist : Spec.readList 3 hclen.value hclen.rest = some listed)
    (hlenok : hlit.value ≤ 286) (hdistok : hdist.value ≤ 30)
    (hfitcl : Spec.fits (Spec.codeLengthLengths listed.value) = true)
    (lens : Spec.Taken (List Nat))
    (hlens : Spec.readLengths (Spec.codeLengthLengths listed.value) (hlit.value + hdist.value)
      (listed.rest.length + 1) [] listed.rest = some lens)
    (heob : (lens.value.take hlit.value).getD 256 0 ≠ 0)
    (hfitlit : Spec.fits (lens.value.take hlit.value) = true)
    (hfitdist : Spec.fits (lens.value.drop hlit.value) = true) :
    Phase.eval (.header hist) bits =
      Phase.eval (.codes (bfinal.value == 1) (lens.value.take hlit.value)
        (lens.value.drop hlit.value) hist) lens.rest := by
  have hbfl := readBits_rest_length 1 bits hbf
  have hbtl := readBits_rest_length 2 bfinal.rest hbt
  have h1l := readExtra_rest_length hhl
  have h2l := readExtra_rest_length hhd
  have h3l := readExtra_rest_length hhc
  have h4l := (readList_length 3 hclen.value hclen.rest hlist).2
  have h5l := (readLengths_rest_length _ _ hlens).1
  have hdyn : Spec.dynamicHeader btype.rest =
      some ⟨⟨lens.value.take hlit.value, lens.value.drop hlit.value⟩, lens.rest⟩ := by
    simp only [Spec.dynamicHeader, Option.bind_eq_bind, hhl, Option.bind_some, hhd, hhc, hlist,
      hlenok, hdistok, hfitcl, hlens, hfitlit, hfitdist]
    simp [List.getD] at heob ⊢
    exact heob
  have h20 : ¬ (2 : Nat) = 0 := by omega
  have h21 : ¬ (2 : Nat) = 1 := by omega
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp only [Option.bind_eq_bind, hbf, Option.bind_some, Spec.block, hbt, ht2, h20, h21,
    reduceIte, hdyn]
  cases hc : Spec.codes (lens.value.take hlit.value) (lens.value.drop hlit.value)
      (lens.rest.length + 1) lens.rest hist with
  | none => simp only [Option.bind_none]
  | some d =>
    have hcl := codes_rest_length _ _ hc
    simp only [Option.bind_some]
    by_cases hfin : bfinal.value = 1
    · simp [hfin]
    · simp only [hfin, beq_iff_eq, reduceIte]
      exact (blocks_fuel_mono (fuel₁ := d.rest.length + 1) (fuel₂ := bits.length)
        (by omega) (by omega)).symm

public theorem Phase.eval_header_none (hist : List UInt8) (bits : List Bool)
    (hblock : Spec.blocks (bits.length + 1) bits hist = none) :
    Phase.eval (.header hist) bits = none := hblock

end Millipede.Examples.Deflate
