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

public theorem readBits_value_lt : ∀ (n : Nat) (bits : List Bool) {r : Spec.Taken Nat},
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

public theorem readBits_of_toBits : ∀ (n : Nat) (bits : List Bool) (v : Nat),
    n ≤ bits.length → v < 2 ^ n → BitBuf.toBits v n = bits.take n →
    Spec.readBits n bits = some ⟨v, bits.drop n⟩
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
    have ih := readBits_of_toBits n bits (v / 2) (by
      simp at hle
      omega) hdiv hbits.2
    simp only [Spec.readBits, ih, Option.map_some, List.drop_succ_cons]
    have hb : b.toNat = v % 2 := by
      rw [← hbits.1]
      cases h : decide (v % 2 = 1) <;> simp_all <;> omega
    congr 2
    omega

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
      have htake :
          (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').take 8 = BitBuf.toBits x.toNat 8 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop :
          (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs').drop 8 = BitBuf.bytesBits xs' := by
        rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
        simp
      have hbits : Spec.readBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs') =
          some ⟨x.toNat, BitBuf.bytesBits xs'⟩ := by
        simpa [hdrop] using readBits_of_toBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs')
          x.toNat h8 x.toNat_lt htake
      simp [Spec.readBytes, hbits, ih (by
        simp at hle
        omega)]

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
    have htake :
        (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).take 8 = BitBuf.toBits x.toNat 8 := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs).drop 8 = BitBuf.bytesBits xs := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
      simp
    have hbits : Spec.readBits 8 (BitBuf.toBits x.toNat 8 ++ BitBuf.bytesBits xs) =
        some ⟨x.toNat, BitBuf.bytesBits xs⟩ := by
      simpa [hdrop] using readBits_of_toBits 8 _ x.toNat h8 x.toNat_lt htake
    simp [Spec.readBytes, hbits, readBytes_bytesBits_eq_none n xs (by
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

public theorem readBytes_rest_length : ∀ (n : Nat) (bits : List Bool)
    {r : Spec.Taken (List UInt8)},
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

public theorem readBits_append : ∀ (n : Nat) {bits more : List Bool} {r : Spec.Taken Nat},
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

public theorem readBytes_append : ∀ (n : Nat) {bits more : List Bool}
    {r : Spec.Taken (List UInt8)},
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
      exact decodeFrom_none_append lens fuel (len + 1) (2 * code + b.toNat) more (by
        simp at hle
        omega) h

public theorem decodeSymbol_append {lens : List Nat} {bits more : List Bool} {t : Spec.Taken Nat}
    (h : Spec.decodeSymbol lens bits = some t) :
    Spec.decodeSymbol lens (bits ++ more) = some ⟨t.value, t.rest ++ more⟩ := by
  obtain ⟨_, _, hdrop, happ⟩ := decodeFrom_prefix lens 15 0 0 bits t h
  have hsp : bits = bits.take (bits.length - t.rest.length) ++ t.rest := by
    calc bits = bits.take (bits.length - t.rest.length) ++
        bits.drop (bits.length - t.rest.length) := (List.take_append_drop _ _).symm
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

private theorem readLengths_none_aux (cl : List Nat) (total : Nat) :
    ∀ k (acc : List Nat) (bits more : List Bool),
      total - acc.length ≤ k →
      22 * (total - acc.length) + 22 ≤ bits.length →
      Spec.readLengths cl total (bits.length + 1) acc bits = none →
      Spec.readLengths cl total ((bits ++ more).length + 1) acc (bits ++ more) = none
  | 0, acc, bits, more, hk, _, h => by
    have hge : total ≤ acc.length := by omega
    rw [Spec.readLengths] at h ⊢
    simp only [hge, ↓reduceIte] at h ⊢
    split at h <;> rename_i heq
    · cases h
    · simp [heq]
  | k + 1, acc, bits, more, hk, hlen, h => by
    by_cases hge : total ≤ acc.length
    · rw [Spec.readLengths] at h ⊢
      simp only [hge, ↓reduceIte] at h ⊢
      split at h <;> rename_i heq
      · cases h
      · simp [heq]
    · rw [Spec.readLengths] at h ⊢
      simp only [hge, ↓reduceIte, Option.bind_eq_bind] at h ⊢
      have hb15 : 15 ≤ bits.length := by omega
      cases hdec : Spec.decodeSymbol cl bits with
      | none =>
        rw [decodeSymbol_none_append more hb15 hdec, Option.bind_none]
      | some sym =>
        have hpos := decodeSymbol_len_bounds hdec
        simp only [hdec, Option.bind_some] at h
        rw [decodeSymbol_append hdec, Option.bind_some]
        split at h <;> rename_i h16
        · simp only [h16, ↓reduceIte] at h ⊢
          have hm1 : sym.rest.length + 1 ≤ bits.length := by omega
          have hm2 : (sym.rest ++ more).length + 1 ≤ (bits ++ more).length := by
            simp only [List.length_append]
            omega
          rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm1] at h
          rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm2]
          exact readLengths_none_aux cl total k (acc ++ [sym.value]) sym.rest more
            (by
              simp only [List.length_append, List.length_singleton]
              omega)
            (by
              simp only [List.length_append, List.length_singleton]
              omega)
            h
        · simp only [h16, ↓reduceIte]
          split at h <;> rename_i h16e
          · simp only [h16e, ↓reduceIte] at h ⊢
            cases hprev : acc.getLast? with
            | none => simp [hprev] at h ⊢
            | some prev =>
              simp only [hprev, Option.bind_some] at h ⊢
              cases hre : Spec.readExtra 3 2 sym.rest with
              | none =>
                rw [readExtra_eq_none_iff] at hre
                omega
              | some rx =>
                have hrl := readExtra_rest_length hre
                have hvg := readExtra_value_ge hre
                simp only [hre, Option.bind_some] at h
                rw [readExtra_append hre, Option.bind_some]
                have hm1 : rx.rest.length + 1 ≤ bits.length := by omega
                have hm2 : (rx.rest ++ more).length + 1 ≤ (bits ++ more).length := by
                  simp only [List.length_append]
                  omega
                rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm1] at h
                rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm2]
                exact readLengths_none_aux cl total k (acc ++ List.replicate rx.value prev)
                  rx.rest more
                  (by
                    simp only [List.length_append, List.length_replicate]
                    omega)
                  (by
                    simp only [List.length_append, List.length_replicate]
                    omega)
                  h
          · simp only [h16e, ↓reduceIte]
            split at h <;> rename_i h17
            · simp only [h17, ↓reduceIte] at h ⊢
              cases hre : Spec.readExtra 3 3 sym.rest with
              | none =>
                rw [readExtra_eq_none_iff] at hre
                omega
              | some rx =>
                have hrl := readExtra_rest_length hre
                have hvg := readExtra_value_ge hre
                simp only [hre, Option.bind_some] at h
                rw [readExtra_append hre, Option.bind_some]
                have hm1 : rx.rest.length + 1 ≤ bits.length := by omega
                have hm2 : (rx.rest ++ more).length + 1 ≤ (bits ++ more).length := by
                  simp only [List.length_append]
                  omega
                rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm1] at h
                rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm2]
                exact readLengths_none_aux cl total k (acc ++ List.replicate rx.value 0)
                  rx.rest more
                  (by
                    simp only [List.length_append, List.length_replicate]
                    omega)
                  (by
                    simp only [List.length_append, List.length_replicate]
                    omega)
                  h
            · simp only [h17, ↓reduceIte]
              split at h <;> rename_i h18
              · simp only [h18, ↓reduceIte] at h ⊢
                cases hre : Spec.readExtra 11 7 sym.rest with
                | none =>
                  rw [readExtra_eq_none_iff] at hre
                  omega
                | some rx =>
                  have hrl := readExtra_rest_length hre
                  have hvg := readExtra_value_ge hre
                  simp only [hre, Option.bind_some] at h
                  rw [readExtra_append hre, Option.bind_some]
                  have hm1 : rx.rest.length + 1 ≤ bits.length := by omega
                  have hm2 : (rx.rest ++ more).length + 1 ≤ (bits ++ more).length := by
                    simp only [List.length_append]
                    omega
                  rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm1] at h
                  rw [← readLengths_fuel_mono cl total (Nat.le_refl _) hm2]
                  exact readLengths_none_aux cl total k (acc ++ List.replicate rx.value 0)
                    rx.rest more
                    (by
                      simp only [List.length_append, List.length_replicate]
                      omega)
                    (by
                      simp only [List.length_append, List.length_replicate]
                      omega)
                    h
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
            cases h5 : Spec.readLengths (Spec.codeLengthLengths listed.value)
                (hlit.value + hdist.value) (listed.rest.length + 1) [] listed.rest with
            | none => simp [h5] at h
            | some lens =>
              simp only [h5, Option.bind_some] at h
              have hlen_app : (listed.rest ++ more).length + 1 =
                  (listed.rest.length + 1) + more.length := by
                simp only [List.length_append]
                omega
              rw [hlen_app, readLengths_append_some _ _ _ _ h5, Option.bind_some]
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

public theorem dynamicHeader_none_append {bits : List Bool} (more : List Bool)
    (hlen : 8189 ≤ bits.length) (h : Spec.dynamicHeader bits = none) :
    Spec.dynamicHeader (bits ++ more) = none := by
  simp only [Spec.dynamicHeader, Option.bind_eq_bind] at h ⊢
  cases h1 : Spec.readExtra 257 5 bits with
  | none =>
    rw [readExtra_eq_none_iff] at h1
    omega
  | some hlit =>
    have hl1 := readExtra_rest_length h1
    simp only [h1, Option.bind_some] at h
    rw [readExtra_append h1, Option.bind_some]
    cases h2 : Spec.readExtra 1 5 hlit.rest with
    | none =>
      rw [readExtra_eq_none_iff] at h2
      omega
    | some hdist =>
      have hl2 := readExtra_rest_length h2
      simp only [h2, Option.bind_some] at h
      rw [readExtra_append h2, Option.bind_some]
      cases h3 : Spec.readExtra 4 4 hdist.rest with
      | none =>
        rw [readExtra_eq_none_iff] at h3
        omega
      | some hclen =>
        have hl3 := readExtra_rest_length h3
        have hu3 := readExtra_upper h3
        simp only [h3, Option.bind_some] at h
        rw [readExtra_append h3, Option.bind_some]
        cases h4 : Spec.readList 3 hclen.value hclen.rest with
        | none =>
          have hll : 3 * hclen.value ≤ hclen.rest.length := by omega
          have hsome : ∀ (m : Nat) (rest : List Bool),
              3 * m ≤ rest.length → (Spec.readList 3 m rest).isSome = true := by
            intro m
            induction m with
            | zero =>
              intro rest _
              simp [Spec.readList]
            | succ m ih =>
              intro rest hm
              cases hrb : Spec.readBits 3 rest with
              | none =>
                rw [readBits_eq_none_iff] at hrb
                omega
              | some t =>
                have := readBits_rest_length 3 _ hrb
                have hih := ih t.rest (by omega)
                cases hprev : Spec.readList 3 m t.rest with
                | none =>
                  simp [hprev] at hih
                | some _ =>
                  simp [Spec.readList, hrb, hprev]
          have htrue := hsome hclen.value hclen.rest hll
          rw [h4] at htrue
          cases htrue
        | some listed =>
          have hl4 := (readList_length 3 hclen.value hclen.rest h4).2
          simp only [h4, Option.bind_some] at h
          rw [readList_append 3 hclen.value h4, Option.bind_some]
          split at h <;> rename_i hok
          · simp only [eq_true hok, ite_true]
            cases h5 : Spec.readLengths (Spec.codeLengthLengths listed.value)
                (hlit.value + hdist.value) (listed.rest.length + 1) [] listed.rest with
            | none =>
              have hlen_rem : 22 * (hlit.value + hdist.value - ([] : List Nat).length) + 22 ≤
                  listed.rest.length := by
                simp only [List.length_nil, Nat.sub_zero]
                omega
              have hrln := readLengths_none_aux (Spec.codeLengthLengths listed.value)
                (hlit.value + hdist.value) (hlit.value + hdist.value) [] listed.rest more
                (by simp) hlen_rem h5
              rw [hrln, Option.bind_none]
            | some lens =>
              simp only [h5, Option.bind_some] at h
              have hlen_app : (listed.rest ++ more).length + 1 =
                  (listed.rest.length + 1) + more.length := by
                simp only [List.length_append]
                omega
              rw [hlen_app, readLengths_append_some _ _ _ _ h5, Option.bind_some]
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
  simp_all <;> omega

public theorem xor_eq_all_ones_iff : ∀ (k a b : Nat),
    a < 2 ^ k → b < 2 ^ k → (a ^^^ b = 2 ^ k - 1 ↔ a + b = 2 ^ k - 1)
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
  · have := hw.leLen
    omega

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
  have hopt :
      (some (win[out - back]'(by omega)) : Option UInt8) =
        some (hist[hist.length - back]'hlt) := by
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
    simp only [List.set_cons_succ, List.take_succ_cons,
      take_succ_set xs i v (by
        simp at h
        omega),
      List.cons_append]

public theorem WindowMatches.push {hist : List UInt8} {out : Nat}
    {win : Arr UInt8 98304} (hw : WindowMatches hist out win)
    (ho : out < 98304) (v : UInt8) :
    WindowMatches (hist ++ [v]) (out + 1) (win.set out v ho) := by
  have hlen := hw.leLen
  refine ⟨by
    simp
    omega, ?_, ?_⟩
  · rcases hw.reach with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by omega)
  · rw [Vector.toList_set, take_succ_set win.toList out v (by
      simp
      omega), hw.bytes]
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
      Spec.copy dist out a ++
        [(Spec.copy dist out a).getD ((Spec.copy dist out a).length - dist) 0] := by
  rw [copy_add dist a 1 out]
  rfl

public theorem copy_length (dist : Nat) : ∀ (count : Nat) (out : List UInt8),
    (Spec.copy dist out count).length = out.length + count
  | 0, out => by simp [Spec.copy]
  | count + 1, out => by
    simp only [Spec.copy, copy_length dist count]
    simp
    omega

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
      rw [List.getElem?_drop,
        show hist.length - out + (out - 32768 + k) = hist.length - 32768 + k by omega]
    have hget := congrArg (·[out - 32768 + k]?) hw.bytes
    rw [h1, h2] at hget
    simpa [List.getElem?_eq_getElem (by omega : out - 32768 + k < win.toList.length)] using hget
  · simp only [List.getElem?_take, hk, reduceIte]
    have hle : hist.length - (hist.length - 32768) ≤ k := by omega
    rw [List.getElem?_eq_none (by
      simp
      omega)]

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
            cases hre1 : Spec.readExtra (Spec.lengthBase[sym.value - 257]?.getD 0)
                (Spec.lengthExtra[sym.value - 257]?.getD 0) sym.rest with
            | none => simp [hre1] at h
            | some len =>
              rw [hre1, Option.bind_some] at h
              have hrl :
                  len.rest.length + Spec.lengthExtra.getD (sym.value - 257) 0 =
                    sym.rest.length := by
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
                    have hrd :
                        dist.rest.length + Spec.distExtra.getD dsym.value 0 =
                          dsym.rest.length := by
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

public theorem lensOf_set_ge {lens : Arr UInt8 320} {start len idx : Nat}
    {v : UInt8} (hi : idx < 320) (hge : start + min len 288 ≤ idx) :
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

public theorem lensOf_set_inside {lens : Arr UInt8 320} {start len k : Nat}
    {v : UInt8} (hi : start + k < 320) (hk : k < min len 288) (hv : v.toNat < 16) :
    lensOf (lens.set (start + k) v hi) start len =
      (lensOf lens start len).set k v.toNat := by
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
      have hi : i < a := by
        simp [lensOf, hm1] at hi1
        exact hi1
      simp [lensOf, hm1, hm3]
  · refine List.ext_getElem ?_ ?_
    · simp [lensOf, hm2, hm3]
    · intro i hi1 _
      have hi : i < b := by
        simp [lensOf, hm2] at hi1
        exact hi1
      simp [lensOf, hm2, hm3, Nat.add_comm]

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
        Spec.codeLengthOrder.getD xs.length 0 =
          Spec.codeLengthOrder[xs.length]'(by omega) := by
      simp [List.getD,
        List.getElem?_eq_getElem (by omega : xs.length < Spec.codeLengthOrder.length)]
    by_cases heq : sym = Spec.codeLengthOrder.getD xs.length 0
    · subst sym
      have hidx :
          Spec.codeLengthOrder.idxOf (Spec.codeLengthOrder[xs.length]'(by omega)) =
            xs.length :=
        idxOf_getElem_of_nodup codeLengthOrder_nodup (by
          rw [hord_len]
          exact hx)
      simp only [List.getD,
        List.getElem?_eq_getElem (by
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
        exact heq (hgetD_ord ▸ hgi.symm)
      rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
      · simp [List.getD, List.getElem?_append_left hlt]
      · simp [List.getD,
          List.getElem?_eq_none (by omega : xs.length ≤ Spec.codeLengthOrder.idxOf sym),
          List.getElem?_eq_none (by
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
  · subst h5
    simp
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
        have hnone : (List.replicate n 5)[m]? = none :=
          List.getElem?_eq_none (by
            simp
            omega)
        simp [List.getD, hnone, hmin1]
  simpa using h1 n

private theorem symbolsOf_replicate5_ne (n k : Nat) (hne : k ≠ 5) :
    Spec.symbolsOf (List.replicate n 5) k = [] := by
  simp only [Spec.symbolsOf, List.filter_eq_nil_iff, List.mem_range, List.length_replicate]
  intro s hs
  simp [List.getD, hs, show (5 == k) = false from beq_false_of_ne (Ne.symm hne)]

private theorem nextCode_replicate5 (n : Nat) :
    ∀ k ≤ 5, Spec.nextCode (List.replicate n 5) k = 0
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
    rw [List.getElem?_eq_none (by
      simp
      omega)]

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
            have hc :
                2 * (2 * (2 * (2 * (2 * 0 + b0.toNat) + b1.toNat) + b2.toNat) + b3.toNat) +
                    b4.toNat =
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
  rcases bits with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    try rfl
  dsimp only
  split
  · next h30 =>
    have h32 :
        16 * b0.toNat + 8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + b4.toNat < 32 := by
      omega
    simp [h30, h32]
  · next h30 =>
    split <;> simp [h30]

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
  conv =>
    lhs
    rw [Spec.codes.eq_2]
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
  conv =>
    lhs
    rw [Spec.codes.eq_2]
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
      Phase.eval (.codes last litLens distLens (Spec.copy dist.value hist len.value))
        dist.rest := by
  have hpos := decodeFrom_pos_len litLens 15 0 0 bits sym hdec
  have hrl := readExtra_rest_length hlen
  have hpos2 := decodeFrom_pos_len distLens 15 0 0 len.rest dsym hdec2
  have hrd := readExtra_rest_length hdist
  have hnot1 : ¬ sym.value < 256 := by omega
  have hnot2 : sym.value ≠ 256 := by omega
  have hsub : sym.value - 257 < 29 := by omega
  simp only [Phase.eval]
  conv =>
    lhs
    rw [Spec.codes.eq_2]
  simp only [Option.bind_eq_bind, hdec, Option.bind_some, hnot1, hnot2, hsub, reduceIte,
    hlen, hdec2, hds, hdist, hdle]
  rw [(codes_fuel_mono (fuel₁ := dist.rest.length + 1) (fuel₂ := bits.length)
    litLens distLens (by omega) (by omega)).symm]

public theorem Phase.eval_header_fixed (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (btype : Spec.Taken Nat) (hbt : Spec.readBits 2 bfinal.rest = some btype)
    (ht1 : btype.value = 1) :
    Phase.eval (.header hist) bits =
      Phase.eval (.codes (bfinal.value == 1) Spec.fixedLit (List.replicate 30 5) hist)
        btype.rest := by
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


/-- The least length of each length code from 257, RFC 1951 section 3.2.5. -/
public def lengthBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 258]

/-- The extra bits of each length code from 257. -/
public def lengthExtra : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

/-- The least distance of each distance code. -/
public def distBase : List Nat :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]

/-- The extra bits of each distance code. -/
public def distExtra : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13]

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
  have h : ∀ j (hj : j < 29), (lengthCodesSpec[j]'hj).toNat =
      Spec.lengthBase.getD j 0 + Spec.lengthExtra.getD j 0 * 65536 := by decide
  exact h i hi

/-- `distCodesSpec` holds `Spec.distBase` packed with `Spec.distExtra`. -/
public theorem distCodesSpec_eq (i : Nat) (hi : i < 30) :
    (distCodesSpec[i]'hi).toNat =
      Spec.distBase.getD i 0 + Spec.distExtra.getD i 0 * 65536 := by
  have h : ∀ j (hj : j < 30), (distCodesSpec[j]'hj).toNat =
      Spec.distBase.getD j 0 + Spec.distExtra.getD j 0 * 65536 := by decide
  exact h i hi

/-- `lengthOrderSpec` matches `Spec.codeLengthOrder`. -/
public theorem lengthOrderSpec_eq (i : Nat) (hi : i < 19) :
    (lengthOrderSpec[i]'hi).toNat = Spec.codeLengthOrder.getD i 0 := by
  have h : ∀ j (hj : j < 19), (lengthOrderSpec[j]'hj).toNat = Spec.codeLengthOrder.getD j 0 := by
    decide
  exact h i hi

/-! ## The decoder's state -/

/-- The next bits are a block's header. -/
public def modeHeader : UInt64 := 0
/-- The next bits are the bytes of a stored block. -/
public def modeStored : UInt64 := 1
/-- The next bits are the codes of a Huffman block. -/
public def modeCodes : UInt64 := 2
/-- The last block has ended. -/
public def modeEnd : UInt64 := 3
/-- The stream is malformed. -/
public def modeError : UInt64 := 4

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
  by_cases h1 : i < 144 <;> by_cases h2 : i < 256 <;>
    by_cases h3 : i < 280 <;> by_cases h4 : i < 288 <;>
    simp [fixedLength, h1, h2, h3, h4]

public theorem fixedLengthsSpec_get (i : Nat) (hi : i < 320) :
    (fixedLengthsSpec[i]'hi).toNat = fixedLength i := by
  rw [fixedLengthsSpec, Millipede.Arr.getElem_ofFn _ i hi]
  have hlt : fixedLength i < 256 := Nat.lt_trans (fixedLength_lt16 i) (by omega)
  simp [Nat.toUInt8, hlt]

/-- The first 288 entries of `fixedLengthsSpec` represent `Spec.fixedLit`. -/
public theorem lensOf_fixedLengthsSpec_lit : lensOf fixedLengthsSpec 0 288 = Spec.fixedLit := by
  refine List.ext_getElem ?_ ?_
  · simp only [Spec.fixedLit, lensOf, List.length_append, List.length_replicate,
      List.length_map, List.length_range]
    omega
  · intro i hi1 hi2
    have hi : i < 288 := by
      simp only [lensOf, List.length_map, List.length_range] at hi1
      exact hi1
    have hl : (lensOf fixedLengthsSpec 0 288)[i]'hi1 = fixedLength i := by
      simp only [lensOf, List.getElem_map, List.getElem_range, Nat.zero_add,
        show i < 320 by omega, reduceDIte, fixedLengthsSpec_get i (by omega),
        fixedLength_lt16 i, reduceIte]
    rw [hl]
    simp only [Spec.fixedLit, fixedLength, List.getElem_append, List.length_append,
      List.length_replicate, List.getElem_replicate]
    by_cases h1 : i < 144 <;> by_cases h2 : i < 256 <;> by_cases h3 : i < 280 <;>
      (try omega) <;> simp [h1, h2, h3, hi]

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
      simp only [fixedLength, show ¬ 288 + i < 144 by omega, show ¬ 288 + i < 256 by omega,
        show ¬ 288 + i < 280 by omega, show ¬ 288 + i < 288 by omega, reduceIte]
    simp only [lensOf, List.getElem_map, List.getElem_range, show 288 + i < 320 by omega,
      reduceDIte, fixedLengthsSpec_get (288 + i) (by omega), h5, show 5 < 16 by omega, reduceIte,
      List.getElem_replicate]

/-- `Huffman.Decoded` preserved under cursor re-wrapping. -/
public theorem Decoded.repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {lens : List Nat} {res : Nat}
    (h : Huffman.Decoded d' w b lens res a b') (hd : d'.toList = d.toList)
    (hw1 : w.lo = c.lo) (hw2 : w.hi = c.hi) (hc1 : c'.lo = a.lo) (hc2 : c'.hi = a.hi) :
    Huffman.Decoded d c b lens res c' b' := by
  refine ⟨by rw [hc2, h.hi, hw2], h.wf, h.okMono, fun hwf t ht => ?_, fun hwf hnone => ?_⟩
  · have hok := h.decodeOk hwf t
      (by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2] using ht)
    exact ⟨hok.1, hok.2.1,
      by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2, hc1, hc2] using hok.2.2⟩
  · exact h.decodeErr hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw1, hw2] using hnone)

/-- The fixed lookup tables of `k` match `lengthCodes` and `distCodes`. -/
public structure CodesInv (k : Codes) : Prop where
  /-- the length extra-bits table equals `lengthCodes` -/
  lenTab : k.lenTab = lengthCodesSpec
  /-- the distance extra-bits table equals `distCodes` -/
  distTab : k.distTab = distCodesSpec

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
    CodesInv k := by
  cases hs <;> assumption

public theorem StateInv.outLe {b blk k win out p} (hs : StateInv b blk k win out p) :
    out ≤ 98304 := by
  cases hs <;> assumption

public theorem StateInv.slide {b blk k win win' out p}
    (hs : StateInv b blk k win out p) (ho : 32768 ≤ out)
    (hslide : ∀ (i : Nat) (hi : i < 32768),
      win'[i]'(by omega) = win[out - 32768 + i]'(by
        have := hs.outLe
        omega)) :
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

public theorem took_inside {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {n v : Nat} {c' : Window c.lo c.hi} {b' : BitBuf} (_ : BitBuf.Took d c b n v c' b') :
    c.lo ≤ c'.lo ∧ c'.lo ≤ c'.hi ∧ c'.hi ≤ c.hi ∧ c.hi ≤ sizeMax := c'.inside

public theorem took_repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {n v : Nat}
    (h : BitBuf.Took d' w b n v a b')
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi)
    (hc : c'.lo = a.lo ∧ c'.hi = a.hi) : BitBuf.Took d c b n v c' b' :=
  Took.repack h hd hw.1 hw.2 hc.1 hc.2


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

public theorem repeatBase_cases {sym : Nat} :
    repeatBase sym = 3 ∨ repeatBase sym = 11 := by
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



public theorem rest_advance {d : Slice UInt8} {lo₀ hi₀ : Nat}
    {c c' : Window lo₀ hi₀} {n : Nat}
    (h1 : c'.lo = c.lo + n) (h2 : c'.hi = c.hi) :
    Window.rest d c' = (Window.rest d c).drop n := by
  rw [Window.rest, Window.rest, h1, h2, List.drop_take, List.drop_drop, ← Nat.sub_sub]

public theorem decoded_repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {lens : List Nat} {res : Nat}
    (h : Huffman.Decoded d' w b lens res a b')
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi)
    (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    Huffman.Decoded d c b lens res c' b' :=
  Decoded.repack h hd hw.1 hw.2 hc.1 hc.2

/-- The first `n` entries of `lens` as `Nat`, without capping at `15`. -/
public def rawLens (lens : Arr UInt8 320) (n : Nat) : List Nat :=
  (List.range n).map fun j => if h : j < 320 then (lens[j]'h).toNat else 0

public theorem rawLens_set_ge {lens : Arr UInt8 320} {n idx : Nat} {v : UInt8}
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
      rw [hout, List.getElem_append_left (by
        simp only [List.length_map, List.length_range]
        exact hlt)]
      simp [hj320]
    · have hin := hf.2 j hj320 hge hj
      rw [hin, List.getElem_append_right (by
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

public theorem rawLens_take_drop {lens : Arr UInt8 320} {a b : Nat}
    (ha : a ≤ 288) (hb : b ≤ 288) (hab : a + b ≤ 320)
    (hlt : ∀ j (hj : j < 320), j < a + b → (lens[j]'hj).toNat < 16) :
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

public theorem decodedAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {lens : List Nat} {res : Nat}
    (h : Huffman.Decoded d' w b lens res a b') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    DecodedAt d c b lens res c' b' := by
  refine ⟨by rw [hc.2, h.hi, hw.2], h.wf, h.okMono, fun hwf t ht => ?_, fun hwf hn => ?_⟩
  · have hok := h.decodeOk hwf t
      (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using ht)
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

public theorem tookAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {n res : Nat}
    (h : BitBuf.Took d' w b n res a b') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    TookAt d c b n res c' b' := by
  refine ⟨h.okMono, by rw [hc.2, h.hi, hw.2], h.wf, fun hwf hle => ?_, fun hwf hlt => ?_⟩
  · have hok := h.takeOk hwf (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hle)
    exact ⟨hok.1, by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hok.2.1,
      by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hok.2.2⟩
  · have hsh := h.takeShort hwf
      (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hlt)
    exact ⟨hsh.1, hsh.2.1, by rw [hc.1, hc.2, hsh.2.2.1],
      by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hsh.2.2.2⟩

public theorem readBits_of_tookAt {d : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {b : BitBuf} {c' : Window lo₂ hi₂} {b' : BitBuf} {n v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ n) (ht : TookAt d c b n v c' b')
    (hle : n ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readBits n (BitBuf.stream (Window.rest d c) b) =
      some ⟨v, BitBuf.stream (Window.rest d c') b'⟩ := by
  obtain ⟨_, htake, hdrop⟩ := ht.takeOk hwf hle
  rw [readBits_of_toBits n _ v hle hv htake, hdrop]

public theorem readExtra_of_tookAt {d : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {b : BitBuf} {c' : Window lo₂ hi₂} {b' : BitBuf}
    {base extra v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ extra) (ht : TookAt d c b extra v c' b')
    (hle : extra ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readExtra base extra (BitBuf.stream (Window.rest d c) b) =
      some ⟨base + v, BitBuf.stream (Window.rest d c') b'⟩ := by
  simp only [Spec.readExtra, readBits_of_tookAt hwf hv ht hle, Option.map_some]
public theorem slice_list_of_ite {d' d : Slice UInt8}
    (h : if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
      else d'.toList = List.take d.toList.length (List.drop 0 (Vector.toList d.toVector))) :
    d'.toList = d.toList := by
  simpa only [Slice.toList_toVector, and_self, ↓reduceIte] using h

public theorem window_pack_bounds {d d' : Slice UInt8} {c : Window 0 d.len}
    (w' : Window c.lo c.hi) (hd : d'.toList = d.toList) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ d'.len ∧ d'.len ≤ sizeMax := by
  have := c.inside
  have := w'.inside
  simp only [Slice.len, hd] at *
  omega

public theorem window_pack_bounds_ite {d d' : Slice UInt8} {c : Window 0 d.len}
    (w' : Window c.lo c.hi)
    (hd : if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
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

public theorem repeatedAt_took {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {sym v : UInt64}
    (hv : v.toNat < 2 ^ repeatBits sym.toNat)
    (htook : BitBuf.Took d' w b (repeatBits sym.toNat) v.toNat a b')
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi)
    (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    RepeatedAt d c b sym.toNat (repeatBase sym.toNat + v.toNat) c' b' := by
  have htk : TookAt d c b (repeatBits sym.toNat) v.toNat c' b' :=
    ⟨htook.okMono, by rw [hc.2, htook.hi, hw.2], htook.wf,
      fun hwf hle => by
        have hok := htook.takeOk hwf
          (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hle)
        exact ⟨hok.1,
          by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hok.2.1,
          by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hok.2.2⟩,
      fun hwf hlt => by
        have hsh := htook.takeShort hwf
          (by simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2] using hlt)
        exact ⟨hsh.1, hsh.2.1, by rw [hc.1, hc.2, hsh.2.2.1],
          by
            simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using
              hsh.2.2.2⟩⟩
  have hmax : 2 ^ repeatBits sym.toNat ≤ 128 :=
    Nat.pow_le_pow_right (by decide) (repeatBits_le (sym := sym.toNat))
  have hbc := repeatBase_cases (sym := sym.toNat)
  refine ⟨by omega, by omega, htk.hi, htk.wf, htk.okMono, fun hwf r hr => ?_, fun hwf hn => ?_⟩
  · rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length (repeatBits sym.toNat) with
        hlt | hle
    · rw [(readExtra_eq_none_iff (base := repeatBase sym.toNat)
        (extra := repeatBits sym.toNat)).mpr hlt] at hr
      cases hr
    · have hexr := readExtra_of_tookAt (base := repeatBase sym.toNat) hwf hv htk hle
      rw [hexr] at hr
      cases hr
      have hok := htk.takeOk hwf hle
      exact ⟨hok.1, rfl, rfl⟩
  · rw [readExtra_eq_none_iff] at hn
    exact (htk.takeShort hwf hn).1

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

public theorem readLengths_i_le {d c b k total step i c' b' k'}
    (h : ReadLengthsInv d c b k total step i c' b' k' none) : i ≤ total := by
  rw [ReadLengthsInv] at h
  exact (h.2.2.2.1 rfl).1

public theorem readLengths_skip {d c b k total step i c' b' k' r}
    (h : ReadLengthsInv d c b k total step i c' b' k' (some r)) :
    ReadLengthsInv d c b k total (step + 1) i c' b' k' (some r) := by
  rw [ReadLengthsInv] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, (fun hr => by cases hr), h.2.2.2.2⟩

public theorem readLengths_base {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k : Codes} {total : Nat} :
    ReadLengthsInv d c b k total 0 0 c.start b k none := by
  rw [ReadLengthsInv]
  refine ⟨rfl, rfl, rfl, fun _ => ?_, fun _ h => by cases h⟩
  refine ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  intro cl _
  refine ⟨Window.start_hi c, fun hw => hw, fun ho => ho, fun _ hf => hf, fun _ hb0 => ?_⟩
  simp only [rawLens, List.range_zero, List.map_nil]
  exact ⟨fun _ => ⟨Nat.le_refl _, rfl⟩, fun h => by
    rw [hb0] at h
    cases h⟩

public theorem readLengths_break {d c b k total step i c' b' k' res}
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
      · have := hstep hlt
        omega
      · omega
  exact ⟨hi_le, fun hlt => absurd hieq (by omega), h16, hspec⟩

public theorem readLengths_step_decErr {d c b k total step i c' b' k'}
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
    · exfalso
      have := hbokm (hd.okMono hb2)
      rw [hf] at this
      cases this
  · by_cases hb0 : b.ok = true
    · right
      cases hb1 : b'.ok
      · exact (hs hw hb0).2 hb1
      · obtain ⟨_, hseq⟩ := (hs hw hb0).1 hb1
        rw [hseq]
        have hnot : ¬ total ≤ (rawLens k'.lens i).length := by
          simp [rawLens]
          exact hi
        rw [Spec.readLengths]
        simp only [hnot, reduceIte, Option.bind_eq_bind]
        cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
        | none => rfl
        | some t =>
          have hok_t := hd.decodeOk (hbwf hw) t hds
          rcases herr with hbf | hsgt
          · rw [hok_t.1, hb1] at hbf
            cases hbf
          · simp [show ¬ t.value < 16 by omega, show t.value ≠ 16 by omega,
              show t.value ≠ 17 by omega, show t.value ≠ 18 by omega]
    · left
      exact Bool.eq_false_iff.mpr hb0

public theorem readLengths_step_lit {d c b k total step i c' b' k'}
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
  refine ⟨by omega, fun _ => by
      have := hstep hi
      omega, fun j hj hlt => ?_, fun cl hm => ?_⟩
  · by_cases heq : j = i
    · subst heq
      simp [Vector.getElem_set_self, hv, hgood]
    · dsimp only
      rw [Vector.getElem_set_ne]
      · exact h16 j hj (by omega)
      · omega
  · have hd := hdec cl (hkdist ▸ hm)
    obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl (hkdist ▸ hm)
    refine ⟨hd.hi.trans hci, fun hw => hd.wf (hbwf hw), fun ho => hbokm (hd.okMono ho),
      fun hw hf => ?_, fun hw hb0 => ?_⟩
    · exfalso
      have := hbokm (hd.okMono hb2)
      rw [hf] at this
      cases this
    · refine ⟨fun _ => ?_, fun hf => by
        rw [hb2] at hf
        cases hf⟩
      have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨hsle, hseq⟩ := (hs hw hb0).1 hb'ok
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have herr := hd.decodeErr (hbwf hw) hds
        rw [herr.1] at hb2
        cases hb2
      | some t =>
        have hok_t := hd.decodeOk (hbwf hw) t hds
        have hpos := decodeFrom_pos_len cl 15 0 0 _ t hds
        refine ⟨(by
          rw [hok_t.2.2]
          omega), ?_⟩
        rw [hseq]
        have hnot : ¬ total ≤ (rawLens k'.lens i).length := by
          simp [rawLens]
          exact hi
        conv =>
          lhs
          rw [Spec.readLengths]
        simp only [hnot, reduceIte, Option.bind_eq_bind, hds, Option.bind_some,
          show t.value < 16 by omega, reduceIte]
        rw [← hok_t.2.1, ← hv, ← rawLens_succ (by omega : i < 320), ← hok_t.2.2]
        exact (readLengths_fuel_mono cl total (Nat.le_refl _) (by
            rw [hok_t.2.2]
            exact hpos)).symm

public theorem readLengths_step_zeroErr {d c b k total step i c' b' k'}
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
  · exfalso
    have := hbokm (hd.okMono hb2)
    rw [hf] at this
    cases this
  · by_cases hb0 : b.ok = true
    · right
      have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨_, hseq⟩ := (hs hw hb0).1 hb'ok
      rw [hseq]
      have hnot : ¬ total ≤ (rawLens k'.lens i).length := by
        simp [rawLens]
        exact hi
      rw [Spec.readLengths]
      simp only [hnot, reduceIte, Option.bind_eq_bind]
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have herr := hd.decodeErr (hbwf hw) hds
        rw [herr.1] at hb2
        cases hb2
      | some t =>
        have hok_t := hd.decodeOk (hbwf hw) t hds
        have ht16 : t.value = 16 := hok_t.2.1 ▸ h16
        simp [ht16, hi0, rawLens]
    · left
      exact Bool.eq_false_iff.mpr hb0

public theorem readLengths_gt_none {cl : List Nat} {total fuel : Nat} {acc : List Nat}
    {bits : List Bool} (hgt : total < acc.length) :
    Spec.readLengths cl total (fuel + 1) acc bits = none := by
  simp only [Spec.readLengths, show total ≤ acc.length by omega, reduceIte]
  simp [show acc.length ≠ total by omega]

public theorem readLengths_step_repErr {d c b k total step i c' b' k'}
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
    · exfalso
      have := hbokm (hd.okMono (hrep.okMono hb3))
      rw [hf] at this
      cases this
  · by_cases hb0 : b.ok = true
    · right
      have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨_, hseq⟩ := (hs hw hb0).1 hb'ok
      rw [hseq]
      have hnot : ¬ total ≤ (rawLens k'.lens i).length := by
        simp [rawLens]
        exact hi
      conv =>
        lhs
        rw [Spec.readLengths]
      simp only [hnot, reduceIte, Option.bind_eq_bind]
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have hbad := hd.decodeErr (hbwf hw) hds
        rw [hbad.1] at hb2
        cases hb2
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
          have hre := hrep.repOk (hd.wf (hbwf hw)) r (by
              rw [hok_t.2.2]
              exact hr)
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
            have hslen := readExtra_rest_length hex
            rw [show (BitBuf.stream (Window.rest d c') b').length =
                ((BitBuf.stream (Window.rest d c') b').length - 1) + 1 by omega]
            refine readLengths_gt_none ?_
            simp [rawLens]
            omega
        · simp only [ht17, Nat.reduceEqDiff, reduceIte]
          have hsym17 : sym = 17 := by rw [hok_t.2.1, ht17]
          cases hex : Spec.readExtra 3 3 t.rest with
          | none => rfl
          | some r =>
            have hre := heq_extra r (by simpa [hsym17, repeatBase, repeatBits] using hex)
            have hslen := readExtra_rest_length hex
            rw [show (BitBuf.stream (Window.rest d c') b').length =
                ((BitBuf.stream (Window.rest d c') b').length - 1) + 1 by omega]
            refine readLengths_gt_none ?_
            simp [rawLens]
            omega
        · simp only [ht18, Nat.reduceEqDiff, reduceIte]
          have hsym18 : sym = 18 := by rw [hok_t.2.1, ht18]
          cases hex : Spec.readExtra 11 7 t.rest with
          | none => rfl
          | some r =>
            have hre := heq_extra r (by simpa [hsym18, repeatBase, repeatBits] using hex)
            have hslen := readExtra_rest_length hex
            rw [show (BitBuf.stream (Window.rest d c') b').length =
                ((BitBuf.stream (Window.rest d c') b').length - 1) + 1 by omega]
            refine readLengths_gt_none ?_
            simp [rawLens]
            omega
    · left
      exact Bool.eq_false_iff.mpr hb0

public theorem readLengths_step_repOk {d c b k total step i c' b' k'}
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
  refine ⟨hle, fun _ => by
      have := hstep hi
      have := hrep.lo_ge
      omega, fun j hj hlt => ?_, fun cl hm => ?_⟩
  · rcases Nat.lt_or_ge j i with hji | hij
    · rw [hfill.1 j hj (Or.inl hji)]
      exact h16 j hj hji
    · rw [hfill.2 j hj hij hlt, hval]
      split
      · next h16eq => exact h16 (i - 1) (by omega) (by
          have := hi16 h16eq
          omega)
      · exact by decide
  · have hd := hdec cl (hkdist ▸ hm)
    obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl (hkdist ▸ hm)
    refine ⟨hrep.hi.trans (hd.hi.trans hci), fun hw => hrep.wf (hd.wf (hbwf hw)),
      fun ho => hbokm (hd.okMono (hrep.okMono ho)), fun hw hf => ?_, fun hw hb0 => ?_⟩
    · cases hb3 : b'''.ok
      · rfl
      · exfalso
        have := hbokm (hd.okMono (hrep.okMono hb3))
        rw [hf] at this
        cases this
    · have hb'ok : b'.ok = true := hd.okMono hb2
      obtain ⟨hsle, hseq⟩ := (hs hw hb0).1 hb'ok
      cases hds : Spec.decodeSymbol cl (BitBuf.stream (Window.rest d c') b') with
      | none =>
        have hbad := hd.decodeErr (hbwf hw) hds
        rw [hbad.1] at hb2
        cases hb2
      | some t =>
        have hok_t := hd.decodeOk (hbwf hw) t hds
        have hpos := decodeFrom_pos_len cl 15 0 0 _ t hds
        have hnot : ¬ total ≤ (rawLens k'.lens i).length := by
          simp [rawLens]
          exact hi
        have hn16 : ¬ t.value < 16 := by omega
        have hfill_lens := rawLens_fillRepeat (by omega : i + rep ≤ 320) hfill
        have hstep_base : ∀ r,
            Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = some r →
            b'''.ok = true ∧ rep = r.value ∧
              BitBuf.stream (Window.rest d c''') b''' = r.rest ∧
              (BitBuf.stream (Window.rest d c''') b''').length <
                (BitBuf.stream (Window.rest d c') b').length := by
          intro r hr
          have hre := hrep.repOk (hd.wf (hbwf hw)) r (by
              rw [hok_t.2.2]
              exact hr)
          have hrl := readExtra_rest_length hr
          exact ⟨by rw [hre.1, hb2], hre.2.1, hre.2.2,
            (by
              rw [hre.2.2]
              omega)⟩
        refine ⟨fun hb3 => ?_, fun hb3f => ?_⟩
        · have hex_some : ∃ r, Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest
            = some r := by
            cases hx : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest with
            | none =>
              have hbad := hrep.repErr (hd.wf (hbwf hw)) (by
                  rw [hok_t.2.2]
                  exact hx)
              rw [hbad] at hb3
              cases hb3
            | some r => exact ⟨r, rfl⟩
          rcases hex_some with ⟨r, hr⟩
          obtain ⟨_, hreq, hrest3, hlen3⟩ := hstep_base r hr
          refine ⟨by omega, ?_⟩
          rw [hseq]
          conv =>
            lhs
            rw [Spec.readLengths]
          simp only [hnot, reduceIte, Option.bind_eq_bind, hds, Option.bind_some, hn16]
          rcases show t.value = 16 ∨ t.value = 17 ∨ t.value = 18 by omega with
            ht16 | ht17 | ht18
          · have hsym16 : sym = 16 := by rw [hok_t.2.1, ht16]
            have hgl := rawLens_getLast? (lens := k'.lens) (hi16 hsym16) (by omega)
            have hval16 : val.toNat = (k'.lens[i - 1]'(by omega)).toNat := by simp [hval, hsym16]
            have hr' : Spec.readExtra 3 2 t.rest = some r := by
              simpa [hsym16, repeatBase, repeatBits] using hr
            simp only [ht16, reduceIte, hgl, Option.bind_some, hr', ← hreq, ← hval16,
              ← hfill_lens, ← hrest3]
            exact (readLengths_fuel_mono cl total (Nat.le_refl _) hlen3).symm
          · have hsym17 : sym = 17 := by rw [hok_t.2.1, ht17]
            have hval17 : val.toNat = 0 := by simp [hval, hsym17]
            have hr' : Spec.readExtra 3 3 t.rest = some r := by
              simpa [hsym17, repeatBase, repeatBits] using hr
            simp only [ht17, Nat.reduceEqDiff, reduceIte, Option.bind_some, hr', ← hreq,
              ← hval17, ← hfill_lens, ← hrest3]
            exact (readLengths_fuel_mono cl total (Nat.le_refl _) hlen3).symm
          · have hsym18 : sym = 18 := by rw [hok_t.2.1, ht18]
            have hval18 : val.toNat = 0 := by simp [hval, hsym18]
            have hr' : Spec.readExtra 11 7 t.rest = some r := by
              simpa [hsym18, repeatBase, repeatBits] using hr
            simp only [ht18, Nat.reduceEqDiff, reduceIte, Option.bind_some, hr', ← hreq,
              ← hval18, ← hfill_lens, ← hrest3]
            exact (readLengths_fuel_mono cl total (Nat.le_refl _) hlen3).symm
        · have hx_none : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest = none := by
            cases hx : Spec.readExtra (repeatBase sym) (repeatBits sym) t.rest with
            | none => rfl
            | some r =>
              have hbad := (hstep_base r hx).1
              rw [hbad] at hb3f
              cases hb3f
          rw [hseq, Spec.readLengths]
          simp only [hnot, reduceIte, Option.bind_eq_bind, hds, Option.bind_some, hn16]
          rcases show t.value = 16 ∨ t.value = 17 ∨ t.value = 18 by omega with
            ht16 | ht17 | ht18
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

@[irreducible] public def ReadLengthsPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (k : Codes) (total : Nat) (result : Bool) (c' : Window c.lo c.hi) (b' : BitBuf)
    (k' : Codes) : Prop :=
  k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.dist = k.dist ∧
  (∀ cl, Models k.dist cl →
    c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
    (b.Wf → b.ok = false → b'.ok = false) ∧
    (b.Wf →
      (b.ok = true → ∀ r, Spec.readLengths cl total
          ((BitBuf.stream (Window.rest d c) b).length + 1) []
          (BitBuf.stream (Window.rest d c) b) = some r →
        result = true ∧ b'.ok = true ∧ r.value = rawLens k'.lens total ∧
          BitBuf.stream (Window.rest d c') b' = r.rest ∧
          ∀ j (hj : j < 320), j < total → (k'.lens[j]'hj).toNat < 16) ∧
      ((b.ok = false ∨ Spec.readLengths cl total
          ((BitBuf.stream (Window.rest d c) b).length + 1) []
          (BitBuf.stream (Window.rest d c) b) = none) →
        result = false)))

public theorem readLengths_exit_none {d c b k total i c' b' k'}
    (ht : total ≤ 320) (h : ReadLengthsInv d c b k total 320 i c' b' k' none) :
    ReadLengthsPost d c b k total b'.ok c' b' k' := by
  rw [ReadLengthsInv] at h
  rw [ReadLengthsPost]
  obtain ⟨hltab, hdtab, hkdist, hnone, -⟩ := h
  obtain ⟨hi_le, hstep, h16, hspec⟩ := hnone rfl
  have hieq : i = total := by
    by_cases hlt : i < total
    · have := hstep hlt
      omega
    · omega
  subst hieq
  refine ⟨hltab, hdtab, hkdist, fun cl hm => ?_⟩
  obtain ⟨hci, hbwf, hbokm, hbokf, hs⟩ := hspec cl hm
  refine ⟨hci, hbwf, hbokm, hbokf, fun hwf => ?_⟩
  refine ⟨fun hok0 r hr => ?_, fun hbad => ?_⟩
  · cases hb'ok : b'.ok
    · rw [(hs hwf hok0).2 hb'ok] at hr
      cases hr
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

public theorem readLengths_exit_some {d c b k total step i c' b' k' res}
    (h : ReadLengthsInv d c b k total step i c' b' k' (some res)) :
    ReadLengthsPost d c b k total res c' b' k' := by
  rw [ReadLengthsInv] at h
  rw [ReadLengthsPost]
  obtain ⟨hltab, hdtab, hkdist, -, hsome⟩ := h
  obtain ⟨rfl, hbad⟩ := hsome res rfl
  refine ⟨hltab, hdtab, hkdist, fun cl hm => ?_⟩
  obtain ⟨hci, hbwf, hbokm, hbokf, hspec⟩ := hbad cl hm
  refine ⟨hci, hbwf, hbokm, hbokf, fun hwf => ?_⟩
  refine ⟨fun hok0 r hr => ?_, fun _ => rfl⟩
  rcases hspec hwf with hf | hn
  · rw [hf] at hok0
    cases hok0
  · rw [hn] at hr
    cases hr

public theorem arr320_getD {v : Arr UInt8 320} {k : Nat} (hk : k < 320) :
    v.toList.getD k 0 = v[k]'hk := by
  simp [List.getD, hk]

public theorem u64_beq_iff (x y : UInt64) : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff]
  simp [beq_iff_eq, UInt64.toNat_inj]

public theorem u64_eq_16 {x : UInt64} (h : x = 16) : x.toNat = 16 :=
  congrArg UInt64.toNat h

public theorem u64_ne_16 {x : UInt64} (h : ¬x = 16) : x.toNat ≠ 16 :=
  fun he => h (UInt64.toNat_inj.mp (by simpa using he))


public theorem ne_false_iff (x : Bool) : (x ≠ false) ↔ x = true := by
  cases x <;> decide

public theorem not_eq_true_iff (x : Bool) : (!x) = true ↔ x = false := by
  cases x <;> decide

public theorem slice_start_self (d : Slice UInt8) :
    0 + d.toList.length ≤ d.toList.length ∧ d.toList.length ≤ sizeMax :=
  ⟨by omega, d.bounded⟩

public theorem window_list_bounds {d d' : Slice UInt8} {lo hi : Nat}
    (w' : Window lo hi) (hd : d'.toList = d.toList) (hhi : hi ≤ d.toList.length) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧
      w'.hi ≤ d'.toList.length ∧ d'.toList.length ≤ sizeMax := by
  have := w'.inside
  have := d.bounded
  rw [hd]
  omega

public theorem window_list_bounds_ite {d d' : Slice UInt8} {lo hi : Nat}
    (w' : Window lo hi)
    (hd : if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
      else d'.toList = List.take d.toList.length (List.drop 0 (Vector.toList d.toVector)))
    (hhi : hi ≤ d.toList.length) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧
      w'.hi ≤ d'.toList.length ∧ d'.toList.length ≤ sizeMax :=
  window_list_bounds w' (slice_list_of_ite hd) hhi


@[irreducible] public def LengthCodeInv (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (k : Codes) (count n : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) (k' : Codes) : Prop :=
  c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
  (b.Wf → b.ok = false → b'.ok = false) ∧
  k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.lit = k.lit ∧ k'.dist = k.dist ∧
  (b.Wf → b.ok = true →
    (∀ r, Spec.readList 3 (min n count) (BitBuf.stream (Window.rest d c) b) = some r →
      b'.ok = true ∧ lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value ∧
      BitBuf.stream (Window.rest d c') b' = r.rest) ∧
    (Spec.readList 3 (min n count) (BitBuf.stream (Window.rest d c) b) = none →
      b'.ok = false))

@[irreducible] public def LengthCodePost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (k : Codes) (count : Nat) (result : Bool) (c' : Window c.lo c.hi) (b' : BitBuf)
    (k' : Codes) : Prop :=
  c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ (b'.ok = true → b.ok = true) ∧
  (b.Wf → b.ok = false → b'.ok = false) ∧
  k'.lenTab = k.lenTab ∧ k'.distTab = k.distTab ∧ k'.lit = k.lit ∧
  (result = true → Models k'.dist (lensOf k'.lens 0 19)) ∧
  (b.Wf → b.ok = true →
    (∀ r, Spec.readList 3 count (BitBuf.stream (Window.rest d c) b) = some r →
      b'.ok = true ∧ lensOf k'.lens 0 19 = Spec.codeLengthLengths r.value ∧
      BitBuf.stream (Window.rest d c') b' = r.rest ∧
      (result = true ↔ Spec.fits (Spec.codeLengthLengths r.value) = true)) ∧
    (Spec.readList 3 count (BitBuf.stream (Window.rest d c) b) = none →
      b'.ok = false))


public structure LengthCodeAt (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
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

public theorem lengthCodeAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {k k' : Codes} {count : Nat} {res : Bool}
    (h : LengthCodePost d' w b k count res a b' k')
    (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    LengthCodeAt d c b k count c' b' k' res := by
  rw [LengthCodePost] at h
  refine ⟨by rw [hc.2, h.1, hw.2], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_⟩
  simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using h.2.2.2.2.2.2.2.2

public structure ReadLengthsAt (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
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

public theorem readLengthsAt_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {w : Window 0 d'.len} {a : Window w.lo w.hi}
    {c' : Window lo₂ hi₂} {b b' : BitBuf} {k k' : Codes} {total : Nat} {res : Bool}
    (h : ReadLengthsPost d' w b k total res a b' k')
    (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    ReadLengthsAt d c b k total c' b' k' res := by
  rw [ReadLengthsPost] at h
  refine ⟨h.1, h.2.1, h.2.2.1, fun cl hm => ?_⟩
  have hs := h.2.2.2 cl hm
  refine ⟨by rw [hc.2, hs.1, hw.2], ?_⟩
  simpa only [BitBuf.stream, Window.rest, hd, hw.1, hw.2, hc.1, hc.2] using hs.2

public theorem getD_take_256 {xs : List Nat} {n : Nat} (hn : 256 < n) :
    (xs.take n).getD 256 0 = xs.getD 256 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte]

public theorem dynamicHeader_some_elim {bits : List Bool} {d : Spec.Taken Spec.Codes}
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

public theorem dynamicCodes_head {d : Slice UInt8} {lo hi : Nat}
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
      · exfalso
        rw [okm hb3] at hbf
        cases hbf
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
        rw [hre_none] at hr
        cases hr
      · have hex := readExtra_of_tookAt (base := base) hxw hv ht hle
        have hok := (ht.takeOk hxw hle).1
        rw [hex] at hr
        cases hr
        exact ⟨by rw [hok, hxo], rfl⟩
    · rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d x) bx).length extra with hlt | hle
      · have hbad := (ht.takeShort hxw hlt).1
        rw [hbad] at hyo
        cases hyo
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

public theorem dynamicCodesPost_of {d d' : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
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

public theorem dynamicCodes_fail_bounds {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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

public theorem dynamicCodes_fail_lc {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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

public theorem dynamicCodes_fail_rl {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {k k4 k5 : Codes} {c1 c2 c3 c4 c5 : Window c.lo c.hi} {b1 b2 b3 b4 b5 : BitBuf}
    {v1 v2 v3 : Nat} {res_lc res_rl : Bool}
    (ht1 : TookAt d c b 5 v1 c1 b1) (hv1 : v1 < 2 ^ 5)
    (ht2 : TookAt d c1 b1 5 v2 c2 b2) (hv2 : v2 < 2 ^ 5)
    (ht3 : TookAt d c2 b2 4 v3 c3 b3) (hv3 : v3 < 2 ^ 4)
    (hlc : LengthCodeAt d c3 b3 k (v3 + 4) c4 b4 k4 res_lc) (hlc_ok : res_lc = true)
    (hrl : ReadLengthsAt d c4 b4 k4 ((v1 + 257) + (v2 + 1)) c5 b5 k5 res_rl)
    (hrl_bad : res_rl = false) :
    DynamicCodesPost d c b k false c5 b5 k5 := by
  subst hlc_ok
  subst hrl_bad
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
    rw [hcl_eq, hrest4, Nat.add_comm v1 257, Nat.add_comm v2 1]
    exact hrl_spec
  have ⟨hres, _⟩ := (hrls (hlc.wf (hbwf3 hw))).1 hb4 lens hrl_spec'
  cases hres

public theorem dynamicCodes_tail_setup {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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
  subst hlc_ok
  subst hrl_ok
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
      rw [hcl_eq, hrest4, Nat.add_comm v1 257, Nat.add_comm v2 1]
      exact hrl_spec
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
            | false =>
              have hc := (hrls (hlc.wf (hbwf3 hw))).2 (Or.inl h4)
              cases hc
            | true => rfl
          have hb3 : b3.ok = true := hlc.okMono hb4
          obtain ⟨r1, r2, r3, hr1, hr1e, hr2, hr2e, hr3, hr3e⟩ := (hspec3 hw hbok).2 hb3
          have hlist_some : ∃ listed, 
              Spec.readList 3 (v3 + 4) (BitBuf.stream (Window.rest d c3) b3) = some listed := by
            cases hl : Spec.readList 3 (v3 + 4) (BitBuf.stream (Window.rest d c3) b3) with
            | none =>
              have hbad := (hlc.spec (hbwf3 hw) hb3).2 hl
              rw [hbad] at hb4
              cases hb4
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
            | none =>
              have hbad := (hrls (hlc.wf (hbwf3 hw))).2 (Or.inr hl)
              cases hbad
            | some lens => exact ⟨lens, rfl⟩
          rcases hrl_some with ⟨lens, hlens⟩
          obtain ⟨_, _, hval, _, hlt16⟩ := (hrls (hlc.wf (hbwf3 hw))).1 hb4 lens hlens
          obtain ⟨htake, hdrop⟩ :=
            rawLens_take_drop (lens := k5.lens) (a := v1 + 257) (b := v2 + 1)
            (by omega) (by omega) (by omega) hlt16
          rw [← hval] at htake hdrop
          have heob_nat : (lens.value.take (v1 + 257)).getD 256 0 ≠ 0 := by
            rw [getD_take_256 (by omega : 256 < v1 + 257), hval,
              rawLens_getD (n := (v1 + 257) + (v2 + 1)) (i := 256) (by omega) (by omega)]
            exact h256_nz
          have hlisted' : Spec.readList 3 (4 + v3) (BitBuf.stream (Window.rest d c3) b3)
              = some listed := by
            simpa only [Nat.add_comm] using hlisted
          have hlens' : Spec.readLengths (Spec.codeLengthLengths listed.value)
              ((v1 + 257) + (v2 + 1))
              (listed.rest.length + 1) [] listed.rest = some lens := by
            rw [← hcl_eq, ← hrest4]
            exact hlens
          have hcond1 : v1 + 257 ≤ 286 ∧ v2 + 1 ≤ 30 ∧
              Spec.fits (Spec.codeLengthLengths listed.value) = true := ⟨h286, h30, hfitc⟩
          have hcond2 : (lens.value.take (v1 + 257)).getD 256 0 ≠ 0 ∧
              Spec.fits (lens.value.take (v1 + 257)) = true ∧
              Spec.fits (lens.value.drop (v1 + 257)) = true :=
            ⟨heob_nat, htake ▸ hflit, hdrop ▸ hfdist⟩
          have hdyn_some : ∃ x, Spec.dynamicHeader (BitBuf.stream (Window.rest d c) b)
            = some x := by
            simp only [Spec.dynamicHeader, Option.bind_eq_bind, hr1, hr1e, Option.bind_some,
              hr2, hr2e,
              hr3, hr3e, hlisted', Nat.add_comm 257 v1, Nat.add_comm 1 v2, hcond1, and_self,
              ↓reduceIte, hlens']
            split
            · exact ⟨_, rfl⟩
            · exact absurd hcond2 ‹_›
          rcases hdyn_some with ⟨_, hx⟩
          rw [hx] at hnone
          cases hnone

public theorem dynamicCodes_fail_eob {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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

public theorem dynamicCodes_fail_lit {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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

public theorem dynamicCodes_fin {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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
    · rw [hrl_lit]
      exact hlit.2 rfl
    · rw [hrl_dist]
      exact hdist.2 hres
  · rcases hbad with hf | hnone
    · exact absurd hf (fun h => hwf_f hw h)
    · by_cases hbok : b.ok = true
      · have hbad2 := (hspec hw hbok).2 hnone
        rcases hbad2 with h0 | hfl | hfd
        · exact absurd (UInt8.toNat_inj.mp (by simpa using h0)) heob
        · have hbad3 := hlit.1.mp rfl
          rw [hbad3] at hfl
          cases hfl
        · cases hres : res
          · rfl
          · have hbad3 := hdist.1.mp hres
            rw [hbad3] at hfd
            cases hfd
      · exact absurd (Bool.eq_false_iff.mpr hbok) (fun h => hwf_f hw h)

public theorem u64_add_257 {a : Nat} (h : a < 2 ^ 5) : (a + 257) % 2 ^ 64 = a + 257 :=
  Nat.mod_eq_of_lt (by omega)

public theorem u64_add_1 {a : Nat} (h : a < 2 ^ 5) : (a + 1) % 2 ^ 64 = a + 1 :=
  Nat.mod_eq_of_lt (by omega)

public theorem u64_add_4 {a : Nat} (h : a < 2 ^ 4) : (a + 4) % 2 ^ 64 = a + 4 :=
  Nat.mod_eq_of_lt (by omega)


public theorem window_slice_inside {d d' : Slice UInt8} (c : Window 0 d.len)
    (hd : d'.toList = d.toList) :
    0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ d'.len ∧ d'.len ≤ sizeMax := by
  have := c.inside
  have : d'.len = d.len := by simp [Slice.len, hd]
  omega

public theorem window_slice_inside_ite {d d' : Slice UInt8} (c : Window 0 d.len)
    (hd : if 0 = 0 ∧ d.toList.length = d.toList.length then d'.toList = Vector.toList d.toVector
      else d'.toList = List.take d.toList.length (List.drop 0 (Vector.toList d.toVector))) :
    0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ d'.len ∧ d'.len ≤ sizeMax :=
  window_slice_inside c (slice_list_of_ite hd)

public theorem took_window_inside {d : Slice UInt8} {c : Window 0 d.len}
    {d' : Slice UInt8} {w : Window 0 d'.len} {b b' : BitBuf} {n v : Nat} {a : Window w.lo w.hi}
    (_ : BitBuf.Took d' w b n v a b') (hw : w.lo = c.lo ∧ w.hi = c.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ sizeMax := by
  have := a.inside
  have := c.inside
  simp only [Slice.len] at *
  omega


public theorem Phase.eval_header_dynamic_of (hist : List UInt8) (bits : List Bool)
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
    (h : Spec.readBits 1 bits = none) :
    Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [h]

private theorem eval_header_none_block (hist : List UInt8) (bits : List Bool)
    (bfinal : Spec.Taken Nat) (hbf : Spec.readBits 1 bits = some bfinal)
    (hb : Spec.block bfinal.rest hist = none) :
    Phase.eval (.header hist) bits = none := by
  simp only [Phase.eval]
  rw [Spec.blocks.eq_2]
  simp [hbf, hb]

private theorem list_getD_le_bound {xs : List Nat} {m : Nat}
    (hb : ∀ x ∈ xs, x ≤ m) (i : Nat) :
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
          Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
        ((p' ≠ .error ∨ 8192 ≤ (BitBuf.stream (Window.rest d c) b).length) →
          ∀ more : List Bool, more.length % 8 = 0 →
            Phase.eval (.header hist) (BitBuf.stream (Window.rest d c) b ++ more) =
              Phase.eval p' (BitBuf.stream (Window.rest d c') b' ++ more)))

public theorem nat_beq_iff (a b : Nat) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp

public theorem header_stored {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k : Codes}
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
    have hb2 : b2.ok = true := by
      rw [← hal.ok]
      exact hb3
    have hb1 : b1.ok = true := ht2.okMono hb2
    have h1l : 1 ≤ (BitBuf.stream (Window.rest d c) b).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with hlt | hle
      · have hbad := (ht1.takeShort hw hlt).1
        rw [hbad] at hb1
        cases hb1
      · exact hle
    have hr1 := readBits_of_tookAt hw hv1 ht1 h1l
    have h2l : 2 ≤ (BitBuf.stream (Window.rest d c1) b1).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length 2 with hlt | hle
      · have hbad := (ht2.takeShort (ht1.wf hw) hlt).1
        rw [hbad] at hb2
        cases hb2
      · exact hle
    have hr2 := readBits_of_tookAt (ht1.wf hw) (by omega) ht2 h2l
    have hal_eq : BitBuf.stream (Window.rest d c2) b3 =
        Spec.align (BitBuf.stream (Window.rest d c2) b2) :=
      stream_align (ht2.wf (ht1.wf hw)) hal
    have h3l : 16 ≤ (BitBuf.stream (Window.rest d c2) b3).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c2) b3).length 16 with hlt | hle
      · have hbad := (ht3.takeShort (hal.wf (ht2.wf (ht1.wf hw))) hlt).1
        rw [hbad] at hb4
        cases hb4
      · exact hle
    have hr3 := readBits_of_tookAt (hal.wf (ht2.wf (ht1.wf hw))) hv3 ht3 h3l
    have h4l : 16 ≤ (BitBuf.stream (Window.rest d c3) b4).length := by
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b4).length 16 with hlt | hle
      · have hbad := (ht4.takeShort (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) hlt).1
        rw [hbad] at hb5
        cases hb5
      · exact hle
    have hr4 := readBits_of_tookAt (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) hv4 ht4 h4l
    have hr3' : Spec.readBits 16 (Spec.align (BitBuf.stream (Window.rest d c2) b2)) =
        some ⟨vlen, BitBuf.stream (Window.rest d c3) b4⟩ := by
      rw [← hal_eq]
      exact hr3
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
        rw [length_stream_mod8]
        exact hal.mod8
      dsimp only at hl3 hl4
      omega
    have heval := Phase.eval_header_stored hist (BitBuf.stream (Window.rest d c) b)
      _ hr1 _ hr2 rfl _ hr3' _ hr4 hsum
    have hst : StateInv b5 blk' k win out (.stored blk'.last vlen hist) := by
      rw [← hleft]
      exact .stored (hwf5 hw) hb5 hk ho (by
          rw [hmode, hxor]
          rfl) hmod8 (by omega) hm
    refine ⟨.stored blk'.last vlen hist, hst,
      fun _ => ⟨rfl, ?_⟩, ?_, fun _ more hm_more => ?_⟩
    · simp only [Phase.measure]
      dsimp only at hl1 hl2 hl3 hl4
      omega
    · rw [hlast, ← nat_beq_iff]
      exact heval
    · have hr3a : Spec.readBits 16 (Spec.align (BitBuf.stream (Window.rest d c2) b2 ++ more)) =
          some ⟨vlen, BitBuf.stream (Window.rest d c3) b4 ++ more⟩ := by
        rw [align_append hm_more]
        exact readBits_append 16 hr3'
      rw [hlast, ← nat_beq_iff]
      exact Phase.eval_header_stored hist _ _ (readBits_append 1 hr1)
        _ (readBits_append 2 hr2) rfl _ hr3a _ (readBits_append 16 hr4) hsum
  · refine ⟨.error, .error (hwf5 hw) hk ho ?_, fun hne => absurd rfl hne, ?_,
      fun hor more hm_more => ?_⟩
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
        · exact eval_header_none_block hist _ _ hr1
            (by simp [Spec.block, (readBits_eq_none_iff 2 _).mpr h2])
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
            exact eval_header_none_block hist _ _ hr1 (by simp [Spec.block, hr2, hs])
          · have hr3 := readBits_of_tookAt (hal.wf (ht2.wf (ht1.wf hw))) hv3 ht3 h3
            have hb4 : b4.ok = true := (ht3.takeOk (hal.wf (ht2.wf (ht1.wf hw))) h3).1 ▸ hb3
            have hr3' : Spec.readBits 16 (Spec.align (BitBuf.stream (Window.rest d c2) b2)) =
                some ⟨vlen, BitBuf.stream (Window.rest d c3) b4⟩ := by
              rw [← hal_eq]
              exact hr3
            rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b4).length 16 with h4 | h4
            · have hs : Spec.stored (BitBuf.stream (Window.rest d c2) b2) hist = none := by
                have hnone := (readBits_eq_none_iff 16 _).mpr h4
                simp [Spec.stored, hr3', hnone]
              exact eval_header_none_block hist _ _ hr1 (by simp [Spec.block, hr2, hs])
            · have hr4 := readBits_of_tookAt (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) hv4 ht4 h4
              have hb5 : b5.ok = true :=
                (ht4.takeOk (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) h4).1 ▸ hb4
              have hne_xor : vlen ^^^ vcheck ≠ 65535 := fun h => hgood ⟨hb5, h⟩
              have hne_sum : vlen + vcheck ≠ 65535 :=
                fun h => hne_xor ((xor_eq_65535_iff hv3 hv4).mpr h)
              have hs : Spec.stored (BitBuf.stream (Window.rest d c2) b2) hist = none := by
                simp [Spec.stored, hr3', hr4, hne_sum]
              exact eval_header_none_block hist _ _ hr1 (by simp [Spec.block, hr2, hs])
    · have hbig : 8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
        rcases hor with hne | h
        · exact absurd rfl hne
        · exact h
      rw [Phase.eval_error]
      have hr1 := readBits_of_tookAt hw hv1 ht1 (by omega)
      have hb1 : b1.ok = true := (ht1.takeOk hw (by omega)).1 ▸ hbok
      have hl1 := readBits_rest_length 1 _ hr1
      dsimp only at hl1
      have hr2 := readBits_of_tookAt (ht1.wf hw) (by omega) ht2 (by omega)
      have hb2 : b2.ok = true := (ht2.takeOk (ht1.wf hw) (by omega)).1 ▸ hb1
      have hl2 := readBits_rest_length 2 _ hr2
      dsimp only at hl2
      have hb3 : b3.ok = true := hal.ok ▸ hb2
      have hal_eq : BitBuf.stream (Window.rest d c2) b3 =
          Spec.align (BitBuf.stream (Window.rest d c2) b2) :=
        stream_align (ht2.wf (ht1.wf hw)) hal
      have hge3 := align_length_ge (BitBuf.stream (Window.rest d c2) b2)
      have hr3 := readBits_of_tookAt (hal.wf (ht2.wf (ht1.wf hw))) hv3 ht3 (by
        rw [hal_eq]
        omega)
      have hb4 : b4.ok = true := (ht3.takeOk (hal.wf (ht2.wf (ht1.wf hw))) (by
        rw [hal_eq]
        omega)).1 ▸ hb3
      have hr3' : Spec.readBits 16 (Spec.align (BitBuf.stream (Window.rest d c2) b2)) =
          some ⟨vlen, BitBuf.stream (Window.rest d c3) b4⟩ := by
        rw [← hal_eq]
        exact hr3
      have hl3 := readBits_rest_length 16 _ hr3'
      have hr4 := readBits_of_tookAt (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) hv4 ht4 (by
        dsimp only at hl1 hl2 hl3
        omega)
      have hb5 : b5.ok = true := (ht4.takeOk (ht3.wf (hal.wf (ht2.wf (ht1.wf hw)))) (by
        dsimp only at hl1 hl2 hl3
        omega)).1 ▸ hb4
      have hne_xor : vlen ^^^ vcheck ≠ 65535 := fun h => hgood ⟨hb5, h⟩
      have hne_sum : vlen + vcheck ≠ 65535 :=
        fun h => hne_xor ((xor_eq_65535_iff hv3 hv4).mpr h)
      have hr3a : Spec.readBits 16 (Spec.align (BitBuf.stream (Window.rest d c2) b2 ++ more)) =
          some ⟨vlen, BitBuf.stream (Window.rest d c3) b4 ++ more⟩ := by
        rw [align_append hm_more]
        exact readBits_append 16 hr3'
      have hs : Spec.stored (BitBuf.stream (Window.rest d c2) b2 ++ more) hist = none := by
        simp [Spec.stored, hr3a, readBits_append 16 hr4, hne_sum]
      exact eval_header_none_block hist _ _ (readBits_append 1 hr1)
        (by simp [Spec.block, readBits_append 2 hr2, hs])

public theorem header_fixed {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k k' : Codes}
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
      have := ht2.okMono h
      rw [this] at hb1
      cases hb1
    refine ⟨.error, .error (hwf2 hw) ⟨hlt ▸ hk.lenTab, hdt ▸ hk.distTab⟩ ho (Or.inl hb2),
      fun h => absurd rfl h, ?_, fun hor _ _ => ?_⟩
    · rw [Phase.eval_error]
      exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
    · rcases hor with hne | hbig
      · exact absurd rfl hne
      · omega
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
        fun _ => ⟨rfl, ?_⟩, ?_, fun _ more _ => ?_⟩
      · simp only [Phase.measure]
        dsimp only at hl1 hl2
        omega
      · rw [hlast, ← nat_beq_iff]
        exact heval
      · rw [hlast, ← nat_beq_iff]
        exact Phase.eval_header_fixed hist _ _ (readBits_append 1 hr1)
          _ (readBits_append 2 hr2) rfl

public theorem header_dynamic {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k k' : Codes}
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
  refine ⟨hci3.trans (ht2.hi.trans ht1.hi), hwf3, hlt, hdt,
    fun hw hbok hk win out hist ho hm => ?_⟩
  rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with h1 | h1
  · have hb1 : b1.ok = false := (ht1.takeShort hw h1).1
    have hb2 : b2.ok = false := Bool.eq_false_iff.mpr fun h => by
      have := ht2.okMono h
      rw [this] at hb1
      cases hb1
    have hb3 : b3.ok = false := hbokf3 (ht2.wf (ht1.wf hw)) hb2
    refine ⟨.error, .error (hwf3 hw) ⟨hlt ▸ hk.lenTab, hdt ▸ hk.distTab⟩ ho (Or.inl hb3),
      fun h => absurd rfl h, ?_, fun hor _ _ => ?_⟩
    · rw [Phase.eval_error]
      exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
    · rcases hor with hne | hbig
      · exact absurd rfl hne
      · omega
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
          (Or.inr (by simp [hmode, hres])), fun h => absurd rfl h, ?_, fun hor more _ => ?_⟩
        · rw [Phase.eval_error]
          exact eval_header_none_block hist _ _ hr1 (by simp [Spec.block, hr2, hdyn])
        · have hbig : 8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
            rcases hor with hne | h
            · exact absurd rfl hne
            · exact h
          have hl1 := readBits_rest_length 1 _ hr1
          have hl2 := readBits_rest_length 2 _ hr2
          have hdn := dynamicHeader_none_append more (by
            dsimp only at hl1 hl2
            omega) hdyn
          rw [Phase.eval_error]
          exact eval_header_none_block hist _ _ (readBits_append 1 hr1)
            (by simp [Spec.block, readBits_append 2 hr2, hdn])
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
          fun _ => ⟨rfl, ?_⟩, ?_, fun _ more _ => ?_⟩
        · simp only [Phase.measure]
          rw [hrest]
          dsimp only at hl1 hl2
          omega
        · rw [hlast, ← nat_beq_iff, hrest]
          exact heval
        · rw [hlast, ← nat_beq_iff, hrest]
          exact Phase.eval_header_dynamic_of hist _ _ (readBits_append 1 hr1)
            _ (readBits_append 2 hr2) rfl ⟨r.value, r.rest ++ more⟩ (dynamicHeader_append hdyn)

public theorem header_bad_kind {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {k : Codes}
    {c1 c2 : Window c.lo c.hi} {b1 b2 : BitBuf} {blk' : Block} {vlast vkind : Nat}
    (ht1 : TookAt d c b 1 vlast c1 b1) (hv1 : vlast < 2 ^ 1)
    (ht2 : TookAt d c1 b1 2 vkind c2 b2) (hv2 : vkind < 2 ^ 2)
    (hk0 : vkind ≠ 0) (hk1 : vkind ≠ 1) (hk2 : vkind ≠ 2)
    (hmode : blk'.mode = modeError) :
    HeaderPost d c b k c2 b2 blk' k := by
  have hwf2 : b.Wf → b2.Wf := fun hw => ht2.wf (ht1.wf hw)
  rw [HeaderPost]
  refine ⟨ht2.hi.trans ht1.hi, hwf2, rfl, rfl, fun hw _ hk win out hist ho _ => ?_⟩
  refine ⟨.error, .error (hwf2 hw) hk ho (Or.inr hmode), fun h => absurd rfl h, ?_,
    fun hor more _ => ?_⟩
  · rw [Phase.eval_error]
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c) b).length 1 with h1 | h1
    · exact eval_header_none_1 hist _ ((readBits_eq_none_iff 1 _).mpr h1)
    · have hr1 := readBits_of_tookAt hw hv1 ht1 h1
      rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length 2 with h2 | h2
      · exact eval_header_none_block hist _ _ hr1
          (by simp [Spec.block, (readBits_eq_none_iff 2 _).mpr h2])
      · have hr2 := readBits_of_tookAt (ht1.wf hw) hv2 ht2 h2
        exact eval_header_none_block hist _ _ hr1
          (by simp [Spec.block, hr2, hk0, hk1, hk2])
  · have hbig : 8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
      rcases hor with hne | h
      · exact absurd rfl hne
      · exact h
    rw [Phase.eval_error]
    have hr1 := readBits_of_tookAt hw hv1 ht1 (by omega)
    have hl1 := readBits_rest_length 1 _ hr1
    have hr2 := readBits_of_tookAt (ht1.wf hw) hv2 ht2 (by
      dsimp only at hl1
      omega)
    exact eval_header_none_block hist _ _ (readBits_append 1 hr1)
      (by simp [Spec.block, readBits_append 2 hr2, hk0, hk1, hk2])

public theorem u64_xor_toNat (a b : UInt64) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat :=
  UInt64.toNat_xor a b

-- A block's header: the flag of the last block, the kind, and what the kind puts before the data.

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
  have heq : (k.lenTab[i]'hi).toNat =
      Spec.lengthBase.getD i 0 + Spec.lengthExtra.getD i 0 * 65536 := by
    rw [hk.lenTab]
    exact lengthCodesSpec_eq i hi
  have hb := lengthBase_le i hi
  have he := lengthExtra_le i hi
  omega

public theorem distTab_parts {k : Codes} (hk : CodesInv k) {i : Nat} (hi : i < 30) :
    (k.distTab[i]'hi).toNat % 65536 = Spec.distBase.getD i 0 ∧
      (k.distTab[i]'hi).toNat / 65536 % 32 = Spec.distExtra.getD i 0 := by
  have heq : (k.distTab[i]'hi).toNat =
      Spec.distBase.getD i 0 + Spec.distExtra.getD i 0 * 65536 := by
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

public theorem u64_sub_257 {x : UInt64} (h : 257 ≤ x.toNat) :
    (x - 257).toNat = x.toNat - 257 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using h))]
  rfl

public theorem vector_getElem_congr_idx {α : Type} {n : Nat} (v : Vector α n)
    {i j : Nat} (h : i = j) (hi : i < n) (hj : j < n) :
    v[i]'hi = v[j]'hj := by
  have aux : ∀ {a b : Nat} (hab : a = b) (ha : a < n) (hb : b < n), v[a]'ha = v[b]'hb := by
    intro a b hab ha hb
    subst hab
    rfl
  exact aux h hi hj

public theorem lenTab_u64_parts {k : Codes} (hk : CodesInv k) {x : UInt64}
    (hlo : 257 ≤ x.toNat) (hi : (x - 257).toNat < 29) :
    (k.lenTab[(x - 257).toNat]'hi).toNat % 65536 = Spec.lengthBase.getD (x.toNat - 257) 0 ∧
      (k.lenTab[(x - 257).toNat]'hi).toNat / 65536 % 32
        = Spec.lengthExtra.getD (x.toNat - 257) 0 := by
  have hsub := u64_sub_257 hlo
  have hi' : x.toNat - 257 < 29 := hsub ▸ hi
  rw [vector_getElem_congr_idx k.lenTab hsub hi hi']
  exact lenTab_parts hk hi'

public theorem mod_pow64_lt {n : Nat} (hn : n < 2 ^ 64) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt hn

public theorem slice_start_bounds (d : Slice UInt8) (c : Window 0 d.len) :
    0 + d.toList.length ≤ d.toList.length ∧ d.toList.length ≤ 2 ^ 32 - 1 := by
  have := c.inside
  simp only [sizeMax, Slice.len] at *
  omega

public theorem window_inside_step {d : Slice UInt8} (c : Window 0 d.len)
    {lo₁ hi₁ : Nat} {v : Window lo₁ hi₁} (a : Window v.lo v.hi)
    (h : c.lo ≤ v.lo ∧ v.hi ≤ c.hi) :
    c.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ c.hi ∧ c.hi ≤ 2 ^ 32 - 1 := by
  have := a.inside
  have := c.inside
  simp only [sizeMax] at *
  omega

public theorem window_lo_hi_of_eq {d : Slice UInt8} {c : Window 0 d.len}
    {lo₁ hi₁ : Nat} {v : Window lo₁ hi₁} (hv : v.lo = c.lo ∧ v.hi = c.hi) :
    c.lo ≤ v.lo ∧ v.hi ≤ c.hi := ⟨Nat.le_of_eq hv.1.symm, Nat.le_of_eq hv.2⟩

public theorem window_lo_hi_of_sub {d : Slice UInt8} {c : Window 0 d.len}
    {lo₁ hi₁ : Nat} {v : Window lo₁ hi₁} (u : Window c.lo c.hi)
    (hv : v.lo = u.lo ∧ v.hi = u.hi) :
    c.lo ≤ v.lo ∧ v.hi ≤ c.hi := by
  have := u.inside
  omega

@[irreducible] public def CodePost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (blk : Block) (k : Codes) (win : Arr UInt8 98304) (out res : Nat)
    (c' : Window c.lo c.hi) (b' : BitBuf) (blk' : Block) (win' : Arr UInt8 98304) : Prop :=
  res ≤ 98304 ∧ res ≤ out + 258 ∧
  (b.Wf → b.ok = true → CodesInv k → blk.mode = modeCodes → out + 258 ≤ 98304 →
    ∀ hist litLens distLens,
      Models k.lit litLens → Models k.dist distLens → WindowMatches hist out win →
      ∃ p', c'.hi = c.hi ∧ StateInv b' blk' k win' res p' ∧
        Phase.StepOut (.codes blk.last litLens distLens hist) p' out res ∧
        Phase.eval (.codes blk.last litLens distLens hist) (BitBuf.stream (Window.rest d c) b) =
          Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
        (p' ≠ .error →
          Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
            Phase.measure (.codes blk.last litLens distLens hist)
              (BitBuf.stream (Window.rest d c) b)) ∧
        ((p' ≠ .error ∨ 8192 ≤ (BitBuf.stream (Window.rest d c) b).length) →
          ∀ more : List Bool, more.length % 8 = 0 →
            Phase.eval (.codes blk.last litLens distLens hist)
              (BitBuf.stream (Window.rest d c) b ++ more) =
              Phase.eval p' (BitBuf.stream (Window.rest d c') b' ++ more)))

public theorem code_lit {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk : Block}
    {k : Codes} {win : Arr UInt8 98304} {out vsym : Nat}
    {c1 : Window c.lo c.hi} {b1 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hvs : vsym < 256) (ho : out + 258 ≤ 98304) :
    CodePost d c b blk k win out (out + 1) c1 b1 blk
      (win.set out (UInt8.ofNat vsym) (by omega)) := by
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw hbok hk hm _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hsome : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none =>
      have hbad := (hd1.decodeErr hw h).2
      omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome with ⟨t, ht⟩
  obtain ⟨hb1, hval, hrest⟩ := hd1.decodeOk hw t ht
  have hpos := decodeFrom_pos_len litLens 15 0 0 _ t ht
  have heval := Phase.eval_codes_lit blk.last litLens distLens hist _ t ht (by omega)
  refine ⟨.codes blk.last litLens distLens (hist ++ [UInt8.ofNat vsym]), hd1.hi,
    .codes (hd1.wf hw) (hb1.trans hbok) hk (by omega) hm hml hmd (hwin.push (by omega) _),
    ⟨[UInt8.ofNat vsym], rfl, rfl⟩, ?_, fun _ => ?_, fun _ more _ => ?_⟩
  · rw [← hval] at heval
    rw [hrest]
    exact heval
  · simp only [Phase.measure]
    rw [hrest]
    omega
  · have hev := Phase.eval_codes_lit blk.last litLens distLens hist _
      ⟨t.value, t.rest ++ more⟩ (decodeSymbol_append ht) (by
        dsimp only
        omega)
    rw [← hval] at hev
    simpa only [hrest] using hev

public theorem code_eob {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
    {k : Codes} {win : Arr UInt8 98304} {out vsym : Nat}
    {c1 : Window c.lo c.hi} {b1 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hvs : vsym = 256) (ho : out + 258 ≤ 98304)
    (_hlast : blk'.last = blk.last)
    (hmode : blk'.mode = if blk.last then modeEnd else modeHeader) :
    CodePost d c b blk k win out out c1 b1 blk' win := by
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw hbok hk _ _ hist litLens distLens hml _ hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hsome : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none =>
      have hbad := (hd1.decodeErr hw h).2
      omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome with ⟨t, ht⟩
  obtain ⟨hb1, hval, hrest⟩ := hd1.decodeOk hw t ht
  have hpos := decodeFrom_pos_len litLens 15 0 0 _ t ht
  have heval := Phase.eval_codes_eob blk.last litLens distLens hist _ t ht (by omega)
  have hst : StateInv b1 blk' k win out (if blk.last then .done hist else .header hist) := by
    cases hbl : blk.last
    · exact .header (hd1.wf hw) (hb1.trans hbok) hk (by omega) (by
        rw [hmode, hbl]
        rfl) hwin
    · exact .done (hd1.wf hw) (hb1.trans hbok) hk (by omega) (by
        rw [hmode, hbl]
        rfl) hwin
  have hstep : Phase.StepOut (.codes blk.last litLens distLens hist)
      (if blk.last then .done hist else .header hist) out out := by
    cases hbl : blk.last <;> exact ⟨[], by simp [Phase.hist], rfl⟩
  refine ⟨if blk.last then .done hist else .header hist, hd1.hi, hst, hstep, ?_, fun _ => ?_,
    fun _ more _ => ?_⟩
  · rw [hrest]
    exact heval
  · cases blk.last
    · simp only [Bool.false_eq_true, ↓reduceIte, Phase.measure]
      rw [hrest]
      omega
    · simp only [↓reduceIte, Phase.measure]
      rw [hrest]
      omega
  · have hev := Phase.eval_codes_eob blk.last litLens distLens hist _
      ⟨t.value, t.rest ++ more⟩ (decodeSymbol_append ht) (by
        dsimp only
        omega)
    simpa only [hrest] using hev

public theorem code_sym_bad {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
    {k : Codes} {win : Arr UInt8 98304} {out vsym : Nat}
    {c1 : Window c.lo c.hi} {b1 : BitBuf}
    (hdec : ∀ l, Models k.lit l → DecodedAt d c b l vsym c1 b1)
    (hvs : 285 < vsym) (ho : out + 258 ≤ 98304) (hmode : blk'.mode = modeError) :
    CodePost d c b blk k win out out c1 b1 blk' win := by
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw _ hk _ _ hist litLens distLens hml _ _ => ?_⟩
  have hd1 := hdec litLens hml
  refine ⟨.error, hd1.hi, .error (hd1.wf hw) hk (by omega) (Or.inr hmode), rfl, ?_,
    fun h => absurd rfl h, fun hor more _ => ?_⟩
  · rw [Phase.eval_error]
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
  · have hbig : 8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
      rcases hor with hne | h
      · exact absurd rfl hne
      · exact h
    rw [Phase.eval_error]
    simp only [Phase.eval]
    have hnone : ∀ fuel, Spec.codes litLens distLens (fuel + 1)
        (BitBuf.stream (Window.rest d c) b ++ more) hist = none := by
      intro fuel
      rw [Spec.codes.eq_2]
      cases hs : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
      | none =>
        rw [decodeSymbol_none_append more (by omega) hs]
        simp [Option.bind_eq_bind]
      | some t =>
        have hval := (hd1.decodeOk hw t hs).2.1
        rw [decodeSymbol_append hs]
        have h1 : ¬ t.value < 256 := by omega
        have h2 : t.value ≠ 256 := by omega
        have h3 : ¬ t.value - 257 < 29 := by omega
        simp [Option.bind_eq_bind, h1, h2, h3]
    cases blk.last <;> simp [hnone _]

public theorem code_dsym_bad {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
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
  refine ⟨by omega, by omega, fun hw hbok hk _ _ hist litLens distLens hml hmd _ => ?_⟩
  have hd1 := hdec litLens hml
  have hd2 := hdec2 distLens hmd
  have hwf3 : b3.Wf := hd2.wf (ht1.wf (hd1.wf hw))
  refine ⟨.error, hd2.hi.trans (ht1.hi.trans hd1.hi), .error hwf3 hk (by omega) (Or.inr hmode),
    rfl, ?_, fun h => absurd rfl h, fun hor more _ => ?_⟩
  · rw [Phase.eval_error]
    have hsome1 :
        ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
      cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
      | none =>
        have hbad := (hd1.decodeErr hw h).2
        omega
      | some t => exact ⟨t, rfl⟩
    rcases hsome1 with ⟨tsym, htsym⟩
    obtain ⟨hb1, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
    have hnot1 : ¬ tsym.value < 256 := by omega
    have hnot2 : tsym.value ≠ 256 := by omega
    have hsub : tsym.value - 257 < 29 := by omega
    simp only [Phase.eval]
    conv =>
      lhs
      simp only []
      rw [Spec.codes.eq_2]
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
        rw [← hrest1, ← hex]
        exact hre
      rw [hre', Option.bind_some]
      cases hds : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
      | none => simp only [Option.bind_none]
      | some tdsym =>
        have hds_eq := (hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym hds).2.1
        have hbad : ¬ tdsym.value < 30 := by omega
        simp [hbad]
  · have hbig : 8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
      rcases hor with hne | h
      · exact absurd rfl hne
      · exact h
    have hsome1 :
        ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
      cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
      | none =>
        have hbad := (hd1.decodeErr hw h).2
        omega
      | some t => exact ⟨t, rfl⟩
    rcases hsome1 with ⟨tsym, htsym⟩
    obtain ⟨_, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
    have hpos1 := decodeSymbol_len_bounds htsym
    have hnot1 : ¬ tsym.value < 256 := by omega
    have hnot2 : tsym.value ≠ 256 := by omega
    have hsub : tsym.value - 257 < 29 := by omega
    have hex := hlex hk
    have hlex5 := lengthExtra_le_5 (vsym - 257)
    have hre := readExtra_of_tookAt (base := Spec.lengthBase.getD (tsym.value - 257) 0)
      (hd1.wf hw) hv1 ht1 (by
        rw [hrest1]
        omega)
    have hex' : Spec.lengthExtra.getD (tsym.value - 257) 0 = lex := by
      rw [← hvs_eq, ← hex]
    have hre' : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
        (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest =
        some ⟨Spec.lengthBase.getD (tsym.value - 257) 0 + ev1,
          BitBuf.stream (Window.rest d c2) b2⟩ := by
      rw [← hrest1, hex']
      exact hre
    have hrl := readExtra_rest_length hre'
    rw [← hvs_eq] at hrl
    dsimp only at hrl
    rw [Phase.eval_error]
    simp only [Phase.eval]
    have hnone : ∀ fuel, Spec.codes litLens distLens (fuel + 1)
        (BitBuf.stream (Window.rest d c) b ++ more) hist = none := by
      intro fuel
      rw [Spec.codes.eq_2]
      simp only [Option.bind_eq_bind, decodeSymbol_append htsym, Option.bind_some, hnot1, hnot2,
        hsub, reduceIte, readExtra_append hre']
      cases hds : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
      | none =>
        rw [decodeSymbol_none_append more (by omega) hds]
        simp
      | some tdsym =>
        have hds_eq := (hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym hds).2.1
        have hbad : ¬ tdsym.value < 30 := by omega
        simp [decodeSymbol_append hds, hbad]
    cases blk.last <;> simp [hnone _]

public theorem code_copy_fail {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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
    (hfail : ¬(b4.ok = true ∧ 0 < (dbase + ev2) % 2 ^ 64 ∧
      (dbase + ev2) % 2 ^ 64 ≤ out ∧ (lbase + ev1) % 2 ^ 64 ≤ 258))
    (ho : out + 258 ≤ 98304) (hmode : blk'.mode = modeError) :
    CodePost d c b blk k win out out c4 b4 blk' win := by
  rw [CodePost]
  refine ⟨by omega, by omega, fun hw hbok hk _ _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hd2 := hdec2 distLens hmd
  have hwf4 : b4.Wf := ht2.wf (hd2.wf (ht1.wf (hd1.wf hw)))
  refine ⟨.error, ht2.hi.trans (hd2.hi.trans (ht1.hi.trans hd1.hi)),
    .error hwf4 hk (by omega) (Or.inr hmode), rfl, ?_, fun h => absurd rfl h,
    fun hor more _ => ?_⟩
  · rw [Phase.eval_error]
    have hsome1 :
        ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
      cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
      | none =>
        have hbad := (hd1.decodeErr hw h).2
        omega
      | some t => exact ⟨t, rfl⟩
    rcases hsome1 with ⟨tsym, htsym⟩
    obtain ⟨hb1, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
    have hnot1 : ¬ tsym.value < 256 := by omega
    have hnot2 : tsym.value ≠ 256 := by omega
    have hsub : tsym.value - 257 < 29 := by omega
    have hlb := hlbase hk
    have hle := hlex hk
    have hdb := hdbase hk
    have hde := hdex hk
    have hvs_sub : vsym - 257 < 29 := Nat.sub_lt_left_of_lt_add hlo (Nat.lt_succ_of_le hhi)
    have hlen_le := length_sum_le (vsym - 257) hvs_sub ev1 (by
        rw [← hle]
        exact hv1)
    have hdist_pos := distBase_pos vdsym (Nat.lt_succ_of_le hvds)
    have hdist_le := dist_sum_le vdsym (Nat.lt_succ_of_le hvds) ev2 (by
        rw [← hde]
        exact hv2)
    have hlen_le' : lbase + ev1 ≤ 258 := by
      rw [hlb]
      exact hlen_le
    have hdist_le' : dbase + ev2 ≤ 32768 := by
      rw [hdb]
      exact hdist_le
    have hmod_len : (lbase + ev1) % 2 ^ 64 = lbase + ev1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen_le' (by decide))
    have hmod_dist : (dbase + ev2) % 2 ^ 64 = dbase + ev2 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdist_le' (by decide))
    simp only [Phase.eval]
    conv =>
      lhs
      simp only []
      rw [Spec.codes.eq_2]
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
        rw [← hrest1, ← hvs_eq, ← hle, ← hlb]
        exact hre1
      have hb2 : b2.ok = b1.ok := (ht1.takeOk (hd1.wf hw) hlen1).1
      rw [hre1', Option.bind_some]
      cases hds : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
      | none => simp only [Option.bind_none]
      | some tdsym =>
        obtain ⟨hb3, hvds_eq, hrest3⟩ := hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym hds
        have hds_lt : tdsym.value < 30 := by omega
        simp only [Option.bind_some, hds_lt, reduceIte]
        rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b3).length dex
            with hshort2 | hlen2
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
            rw [← hrest3, ← hvds_eq, ← hde, ← hdb]
            exact hre2
          have hb4 : b4.ok = b3.ok := (ht2.takeOk (hd2.wf (ht1.wf (hd1.wf hw))) hlen2).1
          rw [hre2', Option.bind_some]
          have hnot_dist : ¬ dbase + ev2 ≤ hist.length := by
            have hb4t : b4.ok = true := by rw [hb4, hb3, hb2, hb1, hbok]
            rw [hmod_dist, hmod_len] at hfail
            simp only [hb4t, true_and] at hfail
            have hgt : out < dbase + ev2 := by omega
            intro hle_hist
            have := (hwin.dist_le_iff (by omega : dbase + ev2 ≤ 32768)).mpr hle_hist
            omega
          simp only [hnot_dist, reduceIte]
          cases blk.last <;> rfl
  · have hbig : 8192 ≤ (BitBuf.stream (Window.rest d c) b).length := by
      rcases hor with hne | h
      · exact absurd rfl hne
      · exact h
    have hsome1 :
        ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
      cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
      | none =>
        have hbad := (hd1.decodeErr hw h).2
        omega
      | some t => exact ⟨t, rfl⟩
    rcases hsome1 with ⟨tsym, htsym⟩
    obtain ⟨hb1, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
    have hpos1 := decodeSymbol_len_bounds htsym
    have hnot1 : ¬ tsym.value < 256 := by omega
    have hnot2 : tsym.value ≠ 256 := by omega
    have hsub : tsym.value - 257 < 29 := by omega
    have hlb := hlbase hk
    have hle := hlex hk
    have hdb := hdbase hk
    have hde := hdex hk
    have hvs_sub : vsym - 257 < 29 := Nat.sub_lt_left_of_lt_add hlo (Nat.lt_succ_of_le hhi)
    have hlen_le := length_sum_le (vsym - 257) hvs_sub ev1 (by
        rw [← hle]
        exact hv1)
    have hdist_pos := distBase_pos vdsym (Nat.lt_succ_of_le hvds)
    have hdist_le := dist_sum_le vdsym (Nat.lt_succ_of_le hvds) ev2 (by
        rw [← hde]
        exact hv2)
    have hlen_le' : lbase + ev1 ≤ 258 := by
      rw [hlb]
      exact hlen_le
    have hdist_le' : dbase + ev2 ≤ 32768 := by
      rw [hdb]
      exact hdist_le
    have hmod_len : (lbase + ev1) % 2 ^ 64 = lbase + ev1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen_le' (by decide))
    have hmod_dist : (dbase + ev2) % 2 ^ 64 = dbase + ev2 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdist_le' (by decide))
    have hlex5 := lengthExtra_le_5 (vsym - 257)
    have hre1 := readExtra_of_tookAt (base := lbase) (hd1.wf hw) hv1 ht1 (by
      rw [hrest1]
      omega)
    have hre1' : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
        (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest =
        some ⟨lbase + ev1, BitBuf.stream (Window.rest d c2) b2⟩ := by
      rw [← hrest1, ← hvs_eq, ← hle, ← hlb]
      exact hre1
    have hrl1 := readExtra_rest_length hre1'
    rw [← hvs_eq] at hrl1
    dsimp only at hrl1
    have hb2 : b2.ok = b1.ok := (ht1.takeOk (hd1.wf hw) (by
      rw [hrest1]
      omega)).1
    rw [Phase.eval_error]
    simp only [Phase.eval]
    have hnone : ∀ fuel, Spec.codes litLens distLens (fuel + 1)
        (BitBuf.stream (Window.rest d c) b ++ more) hist = none := by
      intro fuel
      rw [Spec.codes.eq_2]
      simp only [Option.bind_eq_bind, decodeSymbol_append htsym, Option.bind_some, hnot1, hnot2,
        hsub, reduceIte, readExtra_append hre1']
      cases hds : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
      | none =>
        rw [decodeSymbol_none_append more (by omega) hds]
        simp
      | some tdsym =>
        obtain ⟨hb3, hvds_eq, hrest3⟩ := hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym hds
        have hpos2 := decodeSymbol_len_bounds hds
        have hds_lt : tdsym.value < 30 := by omega
        have hdex13 := distExtra_le_13 vdsym
        have hre2 := readExtra_of_tookAt (base := dbase) (hd2.wf (ht1.wf (hd1.wf hw))) hv2 ht2 (by
          rw [hrest3]
          omega)
        have hre2' : Spec.readExtra (Spec.distBase.getD tdsym.value 0)
            (Spec.distExtra.getD tdsym.value 0) tdsym.rest =
            some ⟨dbase + ev2, BitBuf.stream (Window.rest d c4) b4⟩ := by
          rw [← hrest3, ← hvds_eq, ← hde, ← hdb]
          exact hre2
        have hb4 : b4.ok = b3.ok := (ht2.takeOk (hd2.wf (ht1.wf (hd1.wf hw))) (by
          rw [hrest3]
          omega)).1
        have hnot_dist : ¬ dbase + ev2 ≤ hist.length := by
          have hb4t : b4.ok = true := by rw [hb4, hb3, hb2, hb1, hbok]
          rw [hmod_dist, hmod_len] at hfail
          simp only [hb4t, true_and] at hfail
          have hgt : out < dbase + ev2 := by omega
          intro hle_hist
          have := (hwin.dist_le_iff (by omega : dbase + ev2 ≤ 32768)).mpr hle_hist
          omega
        simp only [decodeSymbol_append hds, Option.bind_some, hds_lt,
          reduceIte, readExtra_append hre2', hnot_dist]
    cases blk.last <;> simp [hnone _]

public theorem code_copy_ok {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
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
  refine ⟨by omega, by omega, fun hw hbok hk hm _ hist litLens distLens hml hmd hwin => ?_⟩
  have hd1 := hdec litLens hml
  have hd2 := hdec2 distLens hmd
  have hwf4 : b4.Wf := ht2.wf (hd2.wf (ht1.wf (hd1.wf hw)))
  have hb3 : b3.ok = true := ht2.okMono hb4
  have hb2 : b2.ok = true := hd2.okMono hb3
  have hb1 : b1.ok = true := ht1.okMono hb2
  have hlb := hlbase hk
  have hle := hlex hk
  have hdb := hdbase hk
  have hde := hdex hk
  have hvs_sub : vsym - 257 < 29 := Nat.sub_lt_left_of_lt_add hlo (Nat.lt_succ_of_le hhi)
  have hlen_le := length_sum_le (vsym - 257) hvs_sub ev1 (by
      rw [← hle]
      exact hv1)
  have hdist_le := dist_sum_le vdsym (Nat.lt_succ_of_le hvds) ev2 (by
      rw [← hde]
      exact hv2)
  have hlen_le' : lbase + ev1 ≤ 258 := by
    rw [hlb]
    exact hlen_le
  have hdist_le' : dbase + ev2 ≤ 32768 := by
    rw [hdb]
    exact hdist_le
  have hmod_len : (lbase + ev1) % 2 ^ 64 = lbase + ev1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen_le' (by decide))
  have hmod_dist : (dbase + ev2) % 2 ^ 64 = dbase + ev2 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdist_le' (by decide))
  have hsome1 : ∃ t, Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) = some t := by
    cases h : Spec.decodeSymbol litLens (BitBuf.stream (Window.rest d c) b) with
    | none =>
      have hbad := (hd1.decodeErr hw h).2
      omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome1 with ⟨tsym, htsym⟩
  obtain ⟨_, hvs_eq, hrest1⟩ := hd1.decodeOk hw tsym htsym
  have hlen1 : lex ≤ (BitBuf.stream (Window.rest d c1) b1).length := by
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c1) b1).length lex with hlt | hle1
    · have hbad := (ht1.takeShort (hd1.wf hw) hlt).1
      rw [hbad] at hb2
      cases hb2
    · exact hle1
  have hre1 : Spec.readExtra (Spec.lengthBase.getD (tsym.value - 257) 0)
      (Spec.lengthExtra.getD (tsym.value - 257) 0) tsym.rest =
      some ⟨lbase + ev1, BitBuf.stream (Window.rest d c2) b2⟩ := by
    rw [← hrest1, ← hvs_eq, ← hle, ← hlb]
    exact readExtra_of_tookAt (hd1.wf hw) hv1 ht1 hlen1
  have hsome2 : ∃ t, Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2)
        = some t := by
    cases h : Spec.decodeSymbol distLens (BitBuf.stream (Window.rest d c2) b2) with
    | none =>
      have hbad := (hd2.decodeErr (ht1.wf (hd1.wf hw)) h).2
      omega
    | some t => exact ⟨t, rfl⟩
  rcases hsome2 with ⟨tdsym, htdsym⟩
  obtain ⟨_, hvds_eq, hrest3⟩ := hd2.decodeOk (ht1.wf (hd1.wf hw)) tdsym htdsym
  have hlen2 : dex ≤ (BitBuf.stream (Window.rest d c3) b3).length := by
    rcases Nat.lt_or_ge (BitBuf.stream (Window.rest d c3) b3).length dex with hlt | hle2
    · have hbad := (ht2.takeShort (hd2.wf (ht1.wf (hd1.wf hw))) hlt).1
      rw [hbad] at hb4
      cases hb4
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
  obtain ⟨added, hcopy⟩ :=
    copy_append_prefix ((dbase + ev2) % 2 ^ 64) ((lbase + ev1) % 2 ^ 64) hist
  have hclen : added.length = (lbase + ev1) % 2 ^ 64 := by
    have := copy_length ((dbase + ev2) % 2 ^ 64) ((lbase + ev1) % 2 ^ 64) hist
    rw [hcopy, List.length_append] at this
    omega
  refine ⟨.codes blk.last litLens distLens
      (Spec.copy ((dbase + ev2) % 2 ^ 64) hist ((lbase + ev1) % 2 ^ 64)),
    ht2.hi.trans (hd2.hi.trans (ht1.hi.trans hd1.hi)),
    .codes hwf4 hb4 hk (by omega) hm hml hmd (hcb hist hwin),
    ⟨added, hcopy, by omega⟩, ?_, fun _ => ?_, fun _ more _ => ?_⟩
  · simpa only [hmod_dist, hmod_len] using heval
  · simp only [Phase.measure]
    dsimp only at hrl1 hrd2
    omega
  · have hev := Phase.eval_codes_copy blk.last litLens distLens hist
      (BitBuf.stream (Window.rest d c) b ++ more)
      ⟨tsym.value, tsym.rest ++ more⟩ (decodeSymbol_append htsym) (by
        dsimp only
        omega)
      (by
        dsimp only
        omega)
      ⟨lbase + ev1, BitBuf.stream (Window.rest d c2) b2 ++ more⟩ (readExtra_append hre1)
      ⟨tdsym.value, tdsym.rest ++ more⟩ (decodeSymbol_append htdsym) (by
        dsimp only
        omega)
      ⟨dbase + ev2, BitBuf.stream (Window.rest d c4) b4 ++ more⟩ (readExtra_append hre2) hd_hist
    simpa only [hmod_dist, hmod_len] using hev


public theorem window_rest_length (d : Slice UInt8) {lo hi : Nat} (c : Window lo hi)
    (hci : c.hi ≤ d.toList.length) :
    (Window.rest d c).length = c.hi - c.lo := by
  have hc := c.inside
  simp only [Window.rest, List.length_take, List.length_drop]
  omega

public theorem window_rest_advance (d : Slice UInt8) {lo₁ hi₁ lo₂ hi₂ : Nat}
    (c : Window lo₁ hi₁) (c' : Window lo₂ hi₂) {n : Nat}
    (hlo : c'.lo = c.lo + n) (hhi : c'.hi = c.hi) (_hle : n ≤ c.hi - c.lo) :
    Window.rest d c' = (Window.rest d c).drop n := by
  simp only [Window.rest, hlo, hhi, List.drop_take, List.drop_drop]
  rw [show c.hi - (c.lo + n) = c.hi - c.lo - n by omega, Nat.add_comm c.lo n]

public theorem readBytes_one_of_tookAt {d : Slice UInt8} {lo₁ hi₁ lo₂ hi₂ : Nat}
    {c : Window lo₁ hi₁} {b : BitBuf} {c' : Window lo₂ hi₂} {b' : BitBuf} {v : Nat}
    (hwf : b.Wf) (hv : v < 2 ^ 8) (ht : TookAt d c b 8 v c' b')
    (hle : 8 ≤ (BitBuf.stream (Window.rest d c) b).length) :
    Spec.readBytes 1 (BitBuf.stream (Window.rest d c) b) =
      some ⟨[UInt8.ofNat v], BitBuf.stream (Window.rest d c') b'⟩ := by
  simp [Spec.readBytes, readBits_of_tookAt hwf hv ht hle]

public theorem u64_sub_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

public theorem u64_sub_one {a : UInt64} (h : 1 ≤ a.toNat) :
    (a - 1).toNat = a.toNat - 1 := by
  simpa using u64_sub_le (a := a) (b := 1) (by simpa using h)

public theorem u64_sub_ofNat {a : UInt64} {n : Nat} (hle : n ≤ a.toNat) (hn : n < 2 ^ 64) :
    (a - UInt64.ofNat n).toNat = a.toNat - n := by
  rw [u64_sub_le (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
      exact hle),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

public theorem copyFromCursorPost_of {d d' : Slice UInt8} {lo hi lo₁ hi₁ : Nat}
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

public theorem copy_advance_bounds {d : Slice UInt8} (c : Window 0 d.len)
    {lo₀ hi₀ lo₁ hi₁ : Nat} {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁}
    {w₂ : Window c.lo c.hi}
    {P : Prop} {n : Nat}
    (hw₀ : w₀.lo = c.lo ∧ w₀.hi = c.hi) (hc : w₁.lo = w₀.lo ∧ w₁.hi = w₀.hi ∧ P)
    (hw₂ : w₂.lo = w₁.lo ∧ w₂.hi = w₁.hi) (hn : n ≤ c.hi - c.lo) :
    c.lo ≤ w₂.lo + n ∧ w₂.lo + n ≤ w₂.hi ∧
      w₂.hi ≤ c.hi ∧ c.hi ≤ 2 ^ 32 - 1 := by
  have := c.inside
  simp only [sizeMax] at *
  omega

public theorem decide_eq_true_any {p : Prop} {inst : Decidable p} :
    (@decide p inst = true) = p := by
  cases inst <;> simp

@[irreducible] public def StoredPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (blk : Block) (win : Arr UInt8 98304) (out room res : Nat)
    {lo' hi' : Nat} (c' : Window lo' hi') (b' : BitBuf) (blk' : Block)
    (win' : Arr UInt8 98304) : Prop :=
  c'.hi = c.hi ∧ (b.Wf → b'.Wf) ∧ res ≤ 98304 ∧ res ≤ out + room ∧
  (b.Wf → b.ok = true → blk.mode = modeStored → b.count.toNat % 8 = 0 →
    blk.left.toNat < 65536 → out + room ≤ 98304 →
    ∀ k hist, CodesInv k → WindowMatches hist out win →
      ∃ p', StateInv b' blk' k win' res p' ∧
        Phase.StepOut (.stored blk.last blk.left.toNat hist) p' out res ∧
        Phase.eval (.stored blk.last blk.left.toNat hist) (BitBuf.stream (Window.rest d c) b) =
          Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
        (p' ≠ .error → (0 < room ∨ blk.left.toNat = 0) →
          Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
            Phase.measure (.stored blk.last blk.left.toNat hist)
              (BitBuf.stream (Window.rest d c) b)) ∧
        ((p' ≠ .error ∨ 8192 ≤ (BitBuf.stream (Window.rest d c) b).length) →
          ∀ more : List Bool, more.length % 8 = 0 →
            Phase.eval (.stored blk.last blk.left.toNat hist)
              (BitBuf.stream (Window.rest d c) b ++ more) =
              Phase.eval p' (BitBuf.stream (Window.rest d c') b' ++ more)))

public theorem stored_done {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {win : Arr UInt8 98304} {out room : Nat}
    {lo' hi' : Nat} {c' : Window lo' hi'}
    (hleft : blk.left.toNat = 0) (hor : out + room ≤ 98304)
    (_hlast : blk'.last = blk.last) (hmode : blk'.mode = if blk.last then modeEnd else modeHeader)
    (hc' : c'.lo = c.lo ∧ c'.hi = c.hi) :
    StoredPost d c b blk win out room out c' b blk' win := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, hc'.1, hc'.2]
  rw [StoredPost]
  refine ⟨hc'.2, id, by omega, by omega, fun hw hbok _ _ _ _ k hist hk hm => ?_⟩
  have hst : StateInv b blk' k win out (if blk.last then .done hist else .header hist) := by
    cases hbl : blk.last
    · exact .header hw hbok hk (by omega) (by
        rw [hmode, hbl]
        rfl) hm
    · exact .done hw hbok hk (by omega) (by
        rw [hmode, hbl]
        rfl) hm
  have hstep : Phase.StepOut (.stored blk.last blk.left.toNat hist)
      (if blk.last then .done hist else .header hist) out out := by
    cases blk.last <;> exact ⟨[], by simp [Phase.hist], rfl⟩
  refine ⟨if blk.last then .done hist else .header hist, hst, hstep, ?_, fun _ _ => ?_,
    fun _ more _ => ?_⟩
  · rw [hleft, hrest]
    exact Phase.eval_stored_zero blk.last hist _
  · rw [hrest]
    cases blk.last <;> simp [Phase.measure]
  · rw [hleft, hrest]
    exact Phase.eval_stored_zero blk.last hist _

public theorem stored_no_room {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk : Block} {win : Arr UInt8 98304} {out : Nat}
    {lo' hi' : Nat} {c' : Window lo' hi'}
    (hleft_ne : blk.left.toNat ≠ 0) (hor : out + 0 ≤ 98304)
    (hc' : c'.lo = c.lo ∧ c'.hi = c.hi) :
    StoredPost d c b blk win out 0 out c' b blk win := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, hc'.1, hc'.2]
  rw [StoredPost]
  refine ⟨hc'.2, id, by omega, by omega, fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  refine ⟨.stored blk.last blk.left.toNat hist, .stored hw hbok hk (by omega) hm hm8 hl hwin,
    ⟨[], by simp [Phase.hist], rfl⟩, ?_, fun _ hor0 => by omega, fun _ more _ => ?_⟩
  · rw [hrest]
  · rw [hrest]

public theorem stored_buf_byte {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {win : Arr UInt8 98304} {out room v : Nat}
    {lo₁ hi₁ : Nat} {c1 : Window lo₁ hi₁} {b1 : BitBuf}
    (ht : TookAt d c b 8 v c1 b1) (hv : v < 2 ^ 8) (hcnt : 8 ≤ b.count.toNat)
    (hleft_ne : blk.left.toNat ≠ 0) (hroom_ne : room ≠ 0) (hor : out + room ≤ 98304)
    (hblk : blk'.mode = blk.mode ∧ blk'.last = blk.last ∧
      blk'.left.toNat = blk.left.toNat - 1) :
    StoredPost d c b blk win out room (out + 1) c1 b1 blk'
      (win.set out (UInt8.ofNat v) (by omega)) := by
  rcases hblk with ⟨hm', hlast, hleft'⟩
  rw [StoredPost]
  refine ⟨ht.hi, ht.wf, by omega, by omega, fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  have h8 : 8 ≤ (BitBuf.stream (Window.rest d c) b).length := by
    rw [BitBuf.length_stream]
    omega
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
    ⟨[UInt8.ofNat v], rfl, rfl⟩, heval, fun _ _ => ?_, fun _ more _ => ?_⟩
  · simp only [Phase.measure]
    dsimp only at hrl
    omega
  · have hev := Phase.eval_stored_add blk.last 1 blk'.left.toNat hist _ _
      (readBytes_append 1 hrb (more := more))
    simpa only [← hl_eq] using hev

public theorem stored_copy {d : Slice UInt8} {c : Window 0 d.len} {b b' : BitBuf}
    {blk blk' : Block} {win win' : Arr UInt8 98304} {out room n : Nat}
    {lo₁ hi₁ lo₂ hi₂ : Nat} {c1 : Window lo₁ hi₁} {c2 : Window lo₂ hi₂}
    (hn_eq : n = min (min (c.hi - c.lo) blk.left.toNat) room)
    (hor : out + room ≤ 98304) (hroom_ne : room ≠ 0) (hleft_ne : blk.left.toNat ≠ 0)
    (hcnt : b.count.toNat < 8)
    (hcc : c1.lo = c.lo ∧ c1.hi = c.hi ∧
      (n ≤ 65536 → ∀ hist, WindowMatches hist out win →
      WindowMatches (hist ++ (Window.rest d c).take n) (out + n) win'))
    (hadv : c2.lo = c1.lo + n ∧ c2.hi = c1.hi)
    (hblk : blk'.mode = blk.mode ∧ blk'.last = blk.last ∧ blk'.left.toNat = blk.left.toNat - n)
    (hb' : b' = if n = 0 then { b with ok := false } else b) :
    StoredPost d c b blk win out room (out + n) c2 b' blk' win' := by
  rcases hblk with ⟨hm', hlast, hleft'⟩
  have hwf' : b.Wf → b'.Wf := fun hw => by
    by_cases hn0 : n = 0
    · simp only [hb', hn0, reduceIte]
      exact hw
    · simp only [hb', hn0, reduceIte]
      exact hw
  rw [StoredPost]
  refine ⟨hadv.2.trans hcc.2.1, hwf', by omega, by omega,
    fun hw hbok hm hm8 hl _ k hist hk hwin => ?_⟩
  have hb0 : b.count.toNat = 0 := by omega
  have hci : c.hi ≤ d.toList.length := c.inside.2.2.1
  have hwlen := window_rest_length d c hci
  by_cases hn0 : n = 0
  · have hclen0 : (Window.rest d c).length = 0 := by omega
    have hnone : Spec.readBytes blk.left.toNat (BitBuf.stream (Window.rest d c) b) = none :=
      readBytes_short_count_zero hb0 (by omega)
    have hb_false : b'.ok = false := by simp [hb', hn0]
    refine ⟨.error, .error (hwf' hw) hk (by omega) (Or.inl hb_false),
      (by
        rw [hn0]
        rfl), ?_, fun h => absurd rfl h, fun hor _ _ => ?_⟩
    · rw [Phase.eval_error]
      simp [Phase.eval, hnone]
    · exfalso
      rcases hor with hne | hbig
      · exact absurd rfl hne
      · simp only [BitBuf.length_stream, hb0, hclen0] at hbig
        omega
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
      have hst' := StateInv.stored (hwf' hw) (by
          rw [hb_eq]
          exact hbok) hk (by omega)
        (by rw [hm', hm]) (by
            rw [hb_eq]
            exact hm8) (by omega) hwin'
      rw [hlast] at hst'
      exact hst'
    refine ⟨.stored blk.last blk'.left.toNat (hist ++ (Window.rest d c).take n), hst,
      ⟨(Window.rest d c).take n, rfl, by rw [List.length_take_of_le hn_le_len]⟩,
      ?_, fun _ _ => ?_, fun _ more _ => ?_⟩
    · rw [hb_eq]
      exact heval
    · rw [← hdrop] at hrl
      rw [hb_eq]
      simp only [Phase.measure]
      dsimp only at hrl
      omega
    · have hev := Phase.eval_stored_add blk.last n blk'.left.toNat hist _ _
        (readBytes_append n hrb (more := more))
      rw [← hl_eq, ← hdrop] at hev
      simpa only [hb_eq] using hev


public theorem headerPost_of {d d' : Slice UInt8} {c : Window 0 d.len}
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
  obtain ⟨p', hs', hp', heval, hext⟩ := hspec hw0 hbok hk win out hist ho hwin
  rw [hrest₀, hrest₁] at hp' heval hext
  exact ⟨p', hs', hp', heval, hext⟩

public theorem storedPost_of {d d' : Slice UInt8} {c : Window 0 d.len}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window c.lo c.hi}
    {b b' : BitBuf} {blk blk' : Block} {win win' : Arr UInt8 98304} {out room res : Nat}
    (hs : StoredPost d' w b blk win out room res a b' blk' win') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    StoredPost d c b blk win out room res c' b' blk' win' := by
  rw [StoredPost] at hs ⊢
  have hrest₀ : Window.rest d' w = Window.rest d c := by simp only [Window.rest, hd, hw.1, hw.2]
  have hrest₁ : Window.rest d' a = Window.rest d c' := by simp only [Window.rest, hd, hc.1, hc.2]
  obtain ⟨hci, hwf, hres, hroom, hspec⟩ := hs
  refine ⟨by rw [hc.2, hci, hw.2], hwf, hres, hroom,
    fun hw0 hbok hm hm8 hl hor k hist hk hwin => ?_⟩
  obtain ⟨p', hs', hstep, heval, hmeas, hext⟩ := hspec hw0 hbok hm hm8 hl hor k hist hk hwin
  rw [hrest₀, hrest₁] at heval hmeas hext
  exact ⟨p', hs', hstep, heval, hmeas, hext⟩

public theorem codePost_of {d d' : Slice UInt8} {c : Window 0 d.len}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window c.lo c.hi}
    {b b' : BitBuf} {blk blk' : Block} {k : Codes} {win win' : Arr UInt8 98304} {out res : Nat}
    (hco : CodePost d' w b blk k win out res a b' blk' win') (hd : d'.toList = d.toList)
    (hw : w.lo = c.lo ∧ w.hi = c.hi) (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    CodePost d c b blk k win out res c' b' blk' win' := by
  rw [CodePost] at hco ⊢
  have hrest₀ : Window.rest d' w = Window.rest d c := by simp only [Window.rest, hd, hw.1, hw.2]
  have hrest₁ : Window.rest d' a = Window.rest d c' := by simp only [Window.rest, hd, hc.1, hc.2]
  obtain ⟨hres, h258, hspec⟩ := hco
  refine ⟨hres, h258, fun hw0 hbok hk hm ho hist litLens distLens hml hmd hwin => ?_⟩
  obtain ⟨p', hci, hs', hstep, heval, hmeas, hext⟩ := hspec
    hw0 hbok hk hm ho hist litLens distLens hml hmd hwin
  rw [hrest₀, hrest₁] at heval hmeas hext
  exact ⟨p', by rw [hc.2, hci, hw.2], hs', hstep, heval, hmeas, hext⟩

@[irreducible] public def InflateStepPost (d : Slice UInt8) (c : Window 0 d.len) (b : BitBuf)
    (blk : Block) (k : Codes) (win : Arr UInt8 98304) (out res : Nat)
    {lo' hi' : Nat} (c' : Window lo' hi') (b' : BitBuf) (blk' : Block) (k' : Codes)
    (win' : Arr UInt8 98304) : Prop :=
  ∀ p, p ≠ .error → StateInv b blk k win out p →
    ∃ p', StateInv b' blk' k' win' res p' ∧ c'.hi = c.hi ∧
      Phase.StepOut p p' out res ∧
      Phase.eval p (BitBuf.stream (Window.rest d c) b) =
        Phase.eval p' (BitBuf.stream (Window.rest d c') b') ∧
      ((∀ h, p ≠ .done h) → p' ≠ .error →
        Phase.measure p' (BitBuf.stream (Window.rest d c') b') <
          Phase.measure p (BitBuf.stream (Window.rest d c) b)) ∧
      ((p' ≠ .error ∨ 8192 ≤ (BitBuf.stream (Window.rest d c) b).length) →
        ∀ more : List Bool, more.length % 8 = 0 →
          Phase.eval p (BitBuf.stream (Window.rest d c) b ++ more) =
            Phase.eval p' (BitBuf.stream (Window.rest d c') b' ++ more))

public theorem inflate_header {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf} {blk blk' : Block}
    {k k' : Codes} {win : Arr UInt8 98304} {out limit : Nat} {c' : Window c.lo c.hi}
    {b' : BitBuf}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304) (hm : blk.mode = modeHeader)
    (hh : HeaderPost d c b k c' b' blk' k') :
    out ≤ limit ∧ out ≤ 98304 ∧
      InflateStepPost d c b blk k win out out c' b' blk' k' win := by
  rw [HeaderPost] at hh
  rw [InflateStepPost]
  obtain ⟨hci, _, _, _, hspec⟩ := hh
  refine ⟨by omega, by omega, fun p hp hs => ?_⟩
  cases hs with
  | header hw hbok hk _ _ hwin =>
    obtain ⟨p', hs', hp', heval, hext⟩ := hspec hw hbok hk win out _ (by omega) hwin
    refine ⟨p', hs', hci, ?_, heval, fun _ hpne => (hp' hpne).2, hext⟩
    cases p' with
    | error => simp only [Phase.StepOut]
    | _ =>
      have := (hp' (by simp)).1
      exact ⟨[], by simpa only [Phase.StepOut, Phase.hist, List.append_nil] using this, rfl⟩
  | stored _ _ _ _ hm' => simp [hm, modeHeader, modeStored] at hm'
  | codes _ _ _ _ hm' => simp [hm, modeHeader, modeCodes] at hm'
  | done _ _ _ _ hm' => simp [hm, modeHeader, modeEnd] at hm'
  | error => exact absurd rfl hp

public theorem inflate_stored {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {k : Codes} {win win' : Arr UInt8 98304} {out limit res : Nat}
    {c' : Window c.lo c.hi} {b' : BitBuf}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304) (hm : blk.mode = modeStored)
    (hs_post : StoredPost d c b blk win out (limit - out) res c' b' blk' win') :
    res ≤ limit ∧ res ≤ 98304 ∧
      InflateStepPost d c b blk k win out res c' b' blk' k win' := by
  rw [StoredPost] at hs_post
  rw [InflateStepPost]
  obtain ⟨hci, _, hres, hroom, hspec⟩ := hs_post
  refine ⟨by omega, hres, fun p hp hs => ?_⟩
  cases hs with
  | stored hw hbok hk _ hm' hm8 hl hwin =>
    obtain ⟨p', hs', hstep, heval, hmeas, hext⟩ :=
      hspec hw hbok hm' hm8 hl (by omega) k _ hk hwin
    exact ⟨p', hs', hci, hstep, heval, fun _ hpne => hmeas hpne (Or.inl (by omega)), hext⟩
  | header _ _ _ _ hm' => simp [hm, modeHeader, modeStored] at hm'
  | codes _ _ _ _ hm' => simp [hm, modeStored, modeCodes] at hm'
  | done _ _ _ _ hm' => simp [hm, modeStored, modeEnd] at hm'
  | error => exact absurd rfl hp

public theorem inflate_code {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk blk' : Block} {k : Codes} {win win' : Arr UInt8 98304} {out limit res : Nat}
    {c' : Window c.lo c.hi} {b' : BitBuf}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304) (hm : blk.mode = modeCodes)
    (hc_post : CodePost d c b blk k win out res c' b' blk' win') :
    res ≤ limit ∧ res ≤ 98304 ∧
      InflateStepPost d c b blk k win out res c' b' blk' k win' := by
  rw [CodePost] at hc_post
  rw [InflateStepPost]
  obtain ⟨hres, h258, hspec⟩ := hc_post
  refine ⟨by omega, hres, fun p hp hs => ?_⟩
  cases hs with
  | codes hw hbok hk _ hm' hml hmd hwin =>
    obtain ⟨p', hci, hs', hstep, heval, hmeas, hext⟩ :=
      hspec hw hbok hk hm' (by omega) _ _ _ hml hmd hwin
    exact ⟨p', hs', hci, hstep, heval, fun _ hpne => hmeas hpne, hext⟩
  | header _ _ _ _ hm' => simp [hm, modeHeader, modeCodes] at hm'
  | stored _ _ _ _ hm' => simp [hm, modeStored, modeCodes] at hm'
  | done _ _ _ _ hm' => simp [hm, modeCodes, modeEnd] at hm'
  | error => exact absurd rfl hp

public theorem inflate_done {d : Slice UInt8} {c : Window 0 d.len} {b : BitBuf}
    {blk : Block} {k : Codes} {win : Arr UInt8 98304} {out limit : Nat}
    {lo' hi' : Nat} {c' : Window lo' hi'}
    (ho : out + 258 ≤ limit ∧ limit ≤ 98304)
    (hm0 : blk.mode ≠ modeHeader) (hm1 : blk.mode ≠ modeStored) (hm2 : blk.mode ≠ modeCodes)
    (hc' : c'.lo = c.lo ∧ c'.hi = c.hi) :
    out ≤ limit ∧ out ≤ 98304 ∧ InflateStepPost d c b blk k win out out c' b blk k win := by
  have hrest : Window.rest d c' = Window.rest d c := by simp [Window.rest, hc'.1, hc'.2]
  rw [InflateStepPost]
  refine ⟨by omega, by omega, fun p hp hs => ?_⟩
  cases hs with
  | done hw hbok hk _ hme hwin =>
    exact ⟨.done _, .done hw hbok hk (by omega) hme hwin, hc'.2,
      ⟨[], by simp [Phase.hist], rfl⟩, by rw [hrest], fun hnd _ => absurd rfl (hnd _),
      fun _ _ _ => by rw [hrest]⟩
  | header _ _ _ _ hm' => exact absurd hm' hm0
  | stored _ _ _ _ hm' => exact absurd hm' hm1
  | codes _ _ _ _ hm' => exact absurd hm' hm2
  | error => exact absurd rfl hp


end Millipede.Examples.Deflate
