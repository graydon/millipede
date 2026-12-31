module

public import Millipede.Examples.Gzip.DeflateEncodeProof
public import Millipede.Lib.BitReader

/-!
# The bits the compressor's writes append

The compressor of `Deflate` writes bits through a sticky writer of bytes and a `BitOut` that holds
the bits not yet filling a byte, so the bits written so far are the bits of the bytes written,
each byte's lowest bit first, followed by the bits held. `BitState` is a view of the two as plain
numbers and lists, and `BitAppends` says that a run of writes appends a list of bits to that
stream: while the flag holds, the bytes written and the bits held afterwards are the ones before
followed by the bits, and a writer with room for the bytes the bits complete keeps its flag.

`BitAppends.put` turns the contract of `BitOut.put` into this form, and `BitAppends.trans`
composes two runs, so the contracts of the compressor's parts are each one `BitAppends`.
`numBits_reverseBits` says that a code reversed by `reverseBits` and sent lowest bit first is the
code sent from its most significant bit, as RFC 1951 sends a Huffman code.
-/

@[expose] public section

namespace Millipede.Examples.Deflate

open Millipede Millipede.Examples.Deflate.Spec Millipede.Lib Millipede.Lib.BitOut

/-! ## Bridging `Spec.numBits`/`Spec.bitsOf` to `BitReader`'s `BitAppends` monoid -/

/-- `BitBuf.toBits` agrees with `Spec.numBits` for every value and bit width. -/
theorem toBits_eq_numBits (v : Nat) : ∀ n, BitBuf.toBits v n = numBits v n := by
  intro n
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [BitBuf.toBits, numBits, ih]

/-- `BitBuf.bytesBits` agrees with `Spec.bitsOf` on every byte list. -/
theorem bytesBits_eq_bitsOf (bytes : List UInt8) : BitBuf.bytesBits bytes = bitsOf bytes := by
  unfold BitBuf.bytesBits bitsOf
  congr 1
  funext b
  rw [toBits_eq_numBits, byteBits_eq]

theorem numBits_mod (v : Nat) (n : Nat) : numBits (v % 2 ^ n) n = numBits v n := by
  rw [← toBits_eq_numBits, ← toBits_eq_numBits]
  exact BitBuf.toBits_mod v n

/-- A number made of bits `b` below `2 ^ c` and then the number `x` has the bits of both. -/
theorem numBits_add_mul {b c x : Nat} (n : Nat) (hb : b < 2 ^ c) :
    numBits (b + 2 ^ c * x) (c + n) = numBits b c ++ numBits x n := by
  rw [← toBits_eq_numBits, ← toBits_eq_numBits, ← toBits_eq_numBits]
  exact BitBuf.toBits_add_mul n hb

/-! ## Appending bits (re-exported from `Millipede.Lib.BitOut`) -/

/-- Shared bit-writer state view from `Millipede.Lib.BitOut`. -/
abbrev BitState :=
  BitOut.BitState

/-- Shared composable `BitOut` bit-append monoid from `Millipede.Lib.BitOut`. -/
abbrev BitAppends :=
  BitOut.BitAppends

/-- Shared bit-writer call window bundle from `Millipede.Lib.BitOut`. -/
abbrev BitWriteWin :=
  BitOut.BitWriteWin

/-- Shared sticky byte-write postcondition bundle from `Millipede.Lib.BitOut`. -/
abbrev StickyByteWrite :=
  BitOut.StickyByteWrite

/-- Zero-bit identity transition, delegated to `BitOut.BitAppends.refl`. -/
abbrev BitAppends.refl :=
  @BitOut.BitAppends.refl

/-- Byte-boundary flush transition, delegated to `BitOut.BitAppends.ofFlush`. -/
abbrev BitAppends.ofFlush :=
  @BitOut.BitAppends.ofFlush

/-- Zero pending bits when count reaches zero, delegated to `BitOut.BitAppends.bits_zero`. -/
abbrev bitAppends_bits_zero :=
  @BitOut.BitAppends.bits_zero

/-! ## Codes sent from their last bit -/

/-- The low `n` bits of `c` in the reverse order. A Huffman code is sent from its most significant
bit, and the bit writer sends the lowest bit first. -/
def reverseBits : Nat → Nat → Nat
  | _, 0 => 0
  | c, n + 1 => (c % 2) * 2 ^ n + reverseBits (c / 2) n

theorem reverseBits_lt (c : Nat) : ∀ n, reverseBits c n < 2 ^ n := by
  intro n
  induction n generalizing c with
  | zero => simp [reverseBits]
  | succ n ih =>
    have := ih (c / 2)
    have : c % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [reverseBits, Nat.pow_succ]
    have : c % 2 * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

/-- A code reversed by `reverseBits` and sent lowest bit first is the code sent from its most
significant bit. -/
theorem numBits_reverseBits (c : Nat) : ∀ n, numBits (reverseBits c n) n = codeBits c n := by
  intro n
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hlt := reverseBits_lt (c / 2) n
    have : c % 2 < 2 := Nat.mod_lt _ (by omega)
    rw [reverseBits, Nat.add_comm, Nat.mul_comm, numBits_add_mul 1 hlt, ih]
    unfold codeBits
    simp only [numBits, List.reverse_cons]
    congr 2
    cases h : c % 2 == 1 <;> simp at h <;> simp <;> omega

/-! ## Distance symbols past 256 -/

/-- Above 256, every distance symbol's range starts one past a multiple of 128, so a distance's
symbol depends only on its distance less one divided by 128. -/
theorem slotOf_distBase_high {d : Nat} (h1 : 256 ≤ d) :
    slotOf distBase (d / 128 * 128 + 1) = slotOf distBase (d + 1) := by
  unfold slotOf
  congr 2
  apply List.filter_congr
  intro b hb
  have h128 : ∀ b ∈ distBase, b ≤ 256 ∨ (b - 1) % 128 = 0 := by decide
  simp only [decide_eq_decide]
  rcases h128 b hb with hle | hmod
  · constructor <;> omega
  · omega

/-- The contract of `BitOut.put`, read as an append of `Spec.numBits v.toNat n.toNat` via
`BitOut.BitAppends.ofPut`. -/
theorem BitAppends.ofPut (bw : BitWriteWin) {ok ok' : Bool} {o o' : BitOut} {v n : UInt64}
    {u : Unit} (h : BitOut.put.Post bw.src bw.win ok o v n u bw.dst bw.win' ok' o') :
    BitAppends
      ⟨ok, Millipede.written (bw.src.toList.map UInt8.toNat) bw.win.lo, bw.win.lo, o.bits.toNat,
        o.count.toNat⟩
      bw.win.hi (numBits v.toNat n.toNat)
      ⟨ok', Millipede.written (bw.dst.toList.map UInt8.toNat) bw.win'.lo, bw.win'.lo, o'.bits.toNat,
        o'.count.toNat⟩ := by
  rw [← toBits_eq_numBits]
  exact BitOut.BitAppends.ofPut bw h

/-- A number below `2 ^ 64` as a word is itself. -/
theorem toNat_ofNat_small {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  exact UInt64.toNat_ofNat_of_lt' h

/-- A table entry of a base below `2 ^ 16` with its extra bits above bit 16 gives both back. -/
theorem entry_parts {base extra : Nat} (hb : base < 65536) (he : extra < 32) :
    (UInt64.ofNat (base + extra * 65536) % 65536).toNat = base ∧
      (UInt64.ofNat (base + extra * 65536) / 65536 % 32).toNat = extra := by
  have hx := toNat_ofNat_small (x := base + extra * 65536) (by omega)
  simp only [UInt64.toNat_mod, UInt64.toNat_div, hx, UInt64.reduceToNat]
  constructor <;> omega

/-- A successful `BitAppends` from an empty byte list writes `Spec.bitsOf bytes` followed by the
held bits, via `BitOut.BitAppends.stream_eq`. -/
theorem BitAppends.stream_eq {o o' : BitOut} {wend pos : Nat} {bits : List Bool}
    {bytes : List UInt8}
    (h :
      BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ wend bits
        ⟨true, bytes.map UInt8.toNat, pos, o'.bits.toNat, o'.count.toNat⟩)
    (hb : o.bits.toNat < 2 ^ o.count.toNat) :
    o'.bits.toNat < 2 ^ o'.count.toNat ∧
      bitsOf bytes ++ numBits o'.bits.toNat o'.count.toNat =
        numBits o.bits.toNat o.count.toNat ++ bits := by
  rw [← bytesBits_eq_bitsOf, ← toBits_eq_numBits, ← toBits_eq_numBits]
  exact BitOut.BitAppends.stream_eq h hb

/-- Complementing a 16-bit number with `65535` gives `65535 - n`. -/
theorem xor_65535 {n : Nat} (h : n < 65536) : n ^^^ 65535 = 65535 - n := by
  have h1 := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 16 n))
  simp [Nat.mod_eq_of_lt h] at h1
  exact h1

/-- Two little-endian bytes of a 16-bit number hold its 16 bits. -/
theorem bitsOf_u16 {n : Nat} (h : n < 65536) :
    bitsOf [(n % 256).toUInt8, (n / 256).toUInt8] = numBits n 16 := by
  have h0 : ((n % 256).toUInt8).toNat = n % 256 := by simp [Nat.toUInt8]
  have h1 : ((n / 256).toUInt8).toNat = n / 256 := by
    simp [Nat.toUInt8]
    omega
  have heq : n % 256 + 2 ^ 8 * (n / 256) = n := by omega
  simp only [bitsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, byteBits_eq, h0, h1]
  rw [← numBits_add_mul 8 (by omega), heq]

/-- Two little-endian bytes of a 16-bit number, masked mod 256, hold its 16 bits. -/
theorem bitsOf_u16_mod {n : Nat} (h : n < 65536) :
    bitsOf [(n % 256).toUInt8, (n / 256 % 256).toUInt8] = numBits n 16 := by
  rw [show n / 256 % 256 = n / 256 by omega]
  exact bitsOf_u16 h

/-- Four little-endian bytes of a word hold its low 32 bits. -/
theorem bitsOf_u32 (n : Nat) :
    bitsOf
        [(n % 256).toUInt8, (n / 256 % 256).toUInt8, (n / 65536 % 256).toUInt8,
          (n / 16777216 % 256).toUInt8] =
      numBits (n % 2 ^ 32) 32 := by
  have h0 : ((n % 256).toUInt8).toNat = n % 256 := by simp [Nat.toUInt8]
  have h1 : ((n / 256 % 256).toUInt8).toNat = n / 256 % 256 := by simp [Nat.toUInt8]
  have h2 : ((n / 65536 % 256).toUInt8).toNat = n / 65536 % 256 := by simp [Nat.toUInt8]
  have h3 : ((n / 16777216 % 256).toUInt8).toNat = n / 16777216 % 256 := by simp [Nat.toUInt8]
  simp only [bitsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, byteBits_eq, h0, h1, h2,
    h3]
  rw [← numBits_add_mul 8 (by omega), ← numBits_add_mul 16 (by omega), ←
    numBits_add_mul 24 (by omega)]
  congr 1
  omega

theorem numBits_if_last_3 (last : Bool) :
    numBits (if last then 1 else 0) 3 = [last, false, false] := by cases last <;> rfl

theorem numBits_2_3 : numBits 2 3 = [false, true, false] :=
  rfl

theorem numBits_3_3 : numBits 3 3 = [true, true, false] :=
  rfl

theorem numBits_0_7 : numBits 0 7 = symbolBits fixedLit 256 := by decide +kernel

theorem numBits_3_10 : Spec.numBits 3 10 = Spec.fixedBlockBits true [] := by
  rw [show Spec.numBits 3 10 = Spec.numBits (3 + 2 ^ 3 * 0) (3 + 7) from rfl,
    numBits_add_mul 7 (by decide)]
  simp [Spec.fixedBlockBits, numBits_3_3, numBits_0_7]

/-! ## Compressor proof helpers -/

/-- The fixed code of the literal or length symbol `i`, RFC 1951 section 3.2.6. -/
def fixedCode (i : Nat) : Nat :=
  if i < 144 then 48 + i
  else if i < 256 then 400 + (i - 144) else if i < 280 then i - 256 else 192 + (i - 280)

theorem fixedLitLen_le9 (sym : Nat) : Spec.fixedLitLength sym ≤ 9 := by
  unfold Spec.fixedLitLength
  repeat' split
  all_goals omega

theorem win_inside_all {lo hi : Nat} {w : Window lo hi} :
    w.lo ≤ w.hi ∧ w.hi ≤ hi ∧ hi ≤ sizeMax := by
  obtain ⟨-, h1, hrest⟩ := w.inside
  exact ⟨h1, hrest⟩

theorem win_repack {lo₁ hi₁ lo₂ hi₂ : Nat} (w₁ : Window lo₁ hi₁) (w₂ : Window lo₂ hi₂)
    (hlo : w₂.lo ≤ lo₁) (hhi : hi₁ ≤ w₂.hi) :
    w₂.lo ≤ w₁.lo ∧ w₁.lo ≤ w₁.hi ∧ w₁.hi ≤ w₂.hi ∧ w₂.hi ≤ sizeMax := by
  have := w₁.inside
  have := w₂.inside
  simp only [sizeMax] at *
  omega

theorem win_repack_range {lo hi lo' hi' : Nat} (w : Window lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hmax : hi' ≤ 4294967295) : lo' ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ hi' ∧ hi' ≤ 4294967295 := by
  have := w.inside
  rw [sizeMax_eq] at this
  omega

theorem win_inside_slice_bound {lo : Nat} {s : Slice UInt8} {v : Vector UInt8 81920}
    {w : Window lo s.toList.length} (w' : Window w.lo w.hi) (hs : s.toList = v.toList) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ 81920 ∧ 81920 ≤ 4294967295 := by
  have := w.inside
  have := w'.inside
  have := congrArg List.length hs
  have := v.length_toList
  rw [sizeMax_eq] at *
  omega

theorem win_inside_vec {n : Nat} {w : Window 0 n} (w' : Window w.lo w.hi) {s : Slice UInt8}
    {v : Vector UInt8 n} (h : s.toList = v.toList) :
    0 ≤ w'.lo ∧ w'.lo ≤ w'.hi ∧ w'.hi ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have := w.inside
  have := w'.inside
  have := congrArg List.length h
  have := v.length_toList
  rw [sizeMax_eq] at *
  omega

theorem win_repack_self {lo₀ hi₀ lo₁ hi₁ : Nat} {w₂ : Window lo₀ hi₀} (w₁ : Window lo₁ hi₁)
    (hlo : lo₁ = w₂.lo) (hhi : hi₁ = w₂.hi) :
    lo₀ ≤ w₁.lo ∧ w₁.lo ≤ w₁.hi ∧ w₁.hi ≤ hi₀ ∧ hi₀ ≤ 4294967295 := by
  have := w₁.inside
  have := w₂.inside
  rw [sizeMax_eq] at *
  omega

theorem slice_eq_vec_len {n : Nat} {s : Slice UInt8} {v : Vector UInt8 n}
    (h : s.toList = v.toList) : n ≤ n ∧ s.toList.length = n :=
  ⟨Nat.le_refl _, (congrArg List.length h).trans v.length_toList⟩

theorem win_inside_slice {lo : Nat} {s₁ s₂ : Slice UInt8} (w : Window lo s₂.toList.length)
    (h : s₁.toList = s₂.toList) :
    lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ s₁.toList.length ∧ s₁.toList.length ≤ sizeMax := by
  have hl := congrArg List.length h
  rw [hl]
  exact w.inside

theorem list_len_eq {l₁ l₂ : List UInt8} (h : l₁ = l₂) :
    l₂.length ≤ l₂.length ∧ l₁.length = l₂.length :=
  ⟨Nat.le_refl _, congrArg List.length h⟩

theorem len_step {l₁ l₂ : List UInt8} (h : l₁ = l₂) : l₁.length = l₂.length :=
  congrArg List.length h

theorem win81920_init : 0 ≤ 0 ∧ 0 ≤ 81920 ∧ 81920 ≤ 81920 ∧ 81920 ≤ sizeMax := by
  rw [sizeMax_eq]
  decide

theorem slice81920_span : 0 + (81920 - 0) ≤ 81920 ∧ 81920 ≤ sizeMax := by
  rw [sizeMax_eq]
  decide

theorem slice81920_ofVec {s : Slice UInt8} (v : Arr UInt8 s.len) (h : s.len = 81920) :
    0 + (81920 - 0) ≤ 81920 ∧ (Slice.ofVector v).toList.length = 81920 - 0 := by
  simp [Slice.toList_ofVector, h]

theorem flushPre_ok (d : Slice UInt8) (w : Window 0 d.len) (ok : Bool) (o : BitOut) :
    BitOut.flush.Pre d w ok o :=
  trivial

theorem stickyPutPre_ok (d : Slice UInt8) (w : Window 0 d.len) (ok : Bool) (b : UInt8) :
    Writer.stickyPut.Pre d w ok b :=
  trivial

theorem bitPutPre_lit {d : Slice UInt8} {w : Window 0 d.len} {ok : Bool} {o : BitOut} {v n : UInt64}
    (hn : n.toNat ≤ 32) : BitOut.put.Pre d w ok o v n :=
  hn

theorem bitPutPre_mod33 {d : Slice UInt8} {w : Window 0 d.len} {ok : Bool} {o : BitOut}
    {v n : UInt64} : BitOut.put.Pre d w ok o v (n % 33) := by
  have h := Nat.mod_lt n.toNat (by decide : 0 < 33)
  change (n % 33).toNat ≤ 32
  rw [UInt64.toNat_mod]
  simp only [UInt64.reduceToNat] at *
  omega

theorem bitPutPre_mod32 {d : Slice UInt8} {w : Window 0 d.len} {ok : Bool} {o : BitOut}
    {v n : UInt64} : BitOut.put.Pre d w ok o v (n % 32) := by
  have h := Nat.mod_lt n.toNat (by decide : 0 < 32)
  change (n % 32).toNat ≤ 32
  rw [UInt64.toNat_mod]
  simp only [UInt64.reduceToNat] at *
  omega

open Std.WP in
theorem bot_false {α : Type _} {x : α} (h : False) : (Lean.Order.bot : α → Prop) x :=
  False.elim h

theorem range_0_65535_le :
    Scalar.toNat ({ lo := 0, hi := 65535 } : Range usize).hi -
        Scalar.toNat ({ lo := 0, hi := 65535 } : Range usize).lo ≤
      65535 := by
  decide

theorem win_inside_of_len {lo m n : Nat} (w : Window lo m) (hm : m = n) :
    lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ n ∧ n ≤ sizeMax := by
  subst hm
  exact w.inside

theorem win_inside_step_of {lo hi lo₀ n : Nat} (w : Window lo hi)
    (h : lo₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ n ∧ n ≤ sizeMax) :
    lo₀ ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ n ∧ n ≤ sizeMax := by
  obtain ⟨hlo, hmid, hrest⟩ := h
  obtain ⟨hhi, hmax⟩ := hrest
  have hw := w.inside
  exact ⟨by omega, hw.2.1, by omega, hmax⟩

theorem win_repack_sub {lo₀ hi₀ lo₁ hi₁ : Nat} {w₂ : Window lo₀ hi₀} (w₁ : Window lo₁ hi₁)
    (h : lo₁ = w₂.lo ∧ hi₁ = w₂.hi) :
    w₂.lo ≤ w₁.lo ∧ w₁.lo ≤ w₁.hi ∧ w₁.hi ≤ w₂.hi ∧ w₂.hi ≤ 4294967295 := by
  have := w₁.inside
  have := w₂.inside
  rw [sizeMax_eq] at *
  omega

theorem win_inside_429 {lo hi : Nat} (w : Window lo hi) :
    lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ hi ∧ hi ≤ 4294967295 := by
  simpa only [sizeMax_eq] using w.inside

theorem win_loop_429 {lo₀ hi₀ lo₁ hi₁ : Nat} {w₀ : Window lo₀ hi₀} (w₁ : Window w₀.lo w₀.hi)
    {w₂ : Window lo₁ hi₁} (w₃ : Window w₂.lo w₂.hi) (h : w₂.lo = w₁.lo ∧ w₂.hi = w₁.hi) :
    w₀.lo ≤ w₃.lo ∧ w₃.lo ≤ w₃.hi ∧ w₃.hi ≤ w₀.hi ∧ w₀.hi ≤ 4294967295 := by
  have := w₀.inside
  have := w₁.inside
  have := w₃.inside
  rw [sizeMax_eq] at *
  omega

/-- A word subtracted from a number below `2 ^ 64` that it does not exceed. -/
theorem toNat_ofNat_sub {x : Nat} {e : UInt64} (hx : x < 2 ^ 64) (h : e.toNat ≤ x) :
    (UInt64.ofNat x - e).toNat = x - e.toNat := by
  have hle : e ≤ UInt64.ofNat x :=
    UInt64.le_iff_toNat_le.mpr
      (by
        rw [toNat_ofNat_small hx]
        exact h)
  rw [UInt64.toNat_sub_of_le _ _ hle, toNat_ofNat_small hx]

theorem lenExtra_le5 {i : Nat} (h : i < 29) : Spec.lengthExtra.getD i 0 ≤ 5 := by
  have hb : ∀ k < 29, Spec.lengthExtra.getD k 0 ≤ 5 := by decide
  exact hb i h

theorem distExtra_le13 {j : Nat} (h : j < 30) : Spec.distExtra.getD j 0 ≤ 13 := by
  have hb : ∀ k < 30, Spec.distExtra.getD k 0 ≤ 13 := by decide
  exact hb j h

theorem packPair_toNat {a b n64 : UInt64} {n m : Nat} (hn : n64.toNat = n) (ha : a.toNat < 2 ^ n)
    (hb : b.toNat < 2 ^ m) (hnm : n + m ≤ 32) :
    (a + (b <<< n64)).toNat = a.toNat + 2 ^ n * b.toNat ∧
      (a + (b <<< n64)).toNat < 2 ^ (n + m) := by
  have hlt : 2 ^ n * b.toNat < 2 ^ (n + m) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _)
  have hcn : 2 ^ n ≤ 2 ^ (n + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ (n + m) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hnm
  have hsh : (b <<< n64).toNat = 2 ^ n * b.toNat := by
    rw [UInt64.toNat_shiftLeft, hn, Nat.mod_eq_of_lt (by omega : n < 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt
        (by
          rw [Nat.mul_comm]
          omega),
      Nat.mul_comm]
  have hadd : (a + (b <<< n64)).toNat = a.toNat + 2 ^ n * b.toNat := by
    rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
  have hsum : a.toNat + 2 ^ n * b.toNat < 2 ^ (n + m) := by
    rw [Nat.pow_add]
    have hmul : 2 ^ n * (b.toNat + 1) ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ hb
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  exact
    ⟨hadd, by
      rw [hadd]
      exact hsum⟩

theorem bitAppends_ofSticky {ok₁ ok₂ d₁ d₂ bytes pos₁ pos₂ hi₁} {o : BitOut} (hb : o.bits.toNat = 0)
    (hc : o.count.toNat = 0) (h : StickyByteWrite ok₁ ok₂ d₁ d₂ bytes pos₁ pos₂ hi₁) :
    BitAppends ⟨ok₁, written (d₁.map UInt8.toNat) pos₁, pos₁, o.bits.toNat, o.count.toNat⟩ hi₁
      (Spec.bitsOf bytes)
      ⟨ok₂, written (d₂.map UInt8.toNat) pos₂, pos₂, o.bits.toNat, o.count.toNat⟩ := by
  rw [← bytesBits_eq_bitsOf]
  exact BitOut.BitAppends.ofSticky hb hc h

theorem storedLen_toNat {len : Nat} (h : len ≤ 65535) :
    (UInt64.ofNat len + ((65535 : UInt64) - UInt64.ofNat len) * 65536).toNat =
      len + (65535 - len) * 65536 := by
  have hlen : (UInt64.ofNat len).toNat = len := toNat_ofNat_small (by omega)
  have hsub : ((65535 : UInt64) - UInt64.ofNat len).toNat = 65535 - len := by
    rw [show (65535 : UInt64) = UInt64.ofNat 65535 from rfl]
    rw [toNat_ofNat_sub (by decide : 65535 < 2 ^ 64)
        (by
          rw [hlen]
          exact h),
      hlen]
  rw [UInt64.toNat_add, UInt64.toNat_mul, hlen, hsub]
  simp only [UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem numBits_storedLen {len : Nat} (h : len ≤ 65535) :
    Spec.numBits (UInt64.ofNat len + ((65535 : UInt64) - UInt64.ofNat len) * 65536).toNat 32 =
      Spec.numBits len 16 ++ Spec.numBits (65535 - len) 16 := by
  rw [storedLen_toNat h, show len + (65535 - len) * 65536 = len + 2 ^ 16 * (65535 - len) by omega,
    show (32 : Nat) = 16 + 16 from rfl, numBits_add_mul 16 (by omega)]

theorem packBlock_slice {len : Nat} {raw : Vector UInt8 65535} {x : Slice UInt8}
    (h :
      if 0 = 0 ∧ len - 0 = 65535 then x.toList = raw.toList
      else x.toList = List.take (len - 0) (List.drop 0 raw.toList)) :
    x.toList = List.take len raw.toList := by
  by_cases h65 : len = 65535
  · simp [h65] at h
    simp [h, h65, List.take_of_length_le, Vector.length_toList]
  · simp [h65] at h
    exact h

private theorem getD_mono {l : List Nat} (hp : l.Pairwise (· < ·)) :
    ∀ {a b}, a ≤ b → b < l.length → l.getD a 0 ≤ l.getD b 0 := by
  intro a b hab hb
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : a < l.length),
    List.getElem?_eq_getElem hb, Option.getD_some]
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hp) a b (by omega) hb hlt)

/-- Conditions characterizing a strictly increasing non-empty base table starting at or below `x`.
This is proof-only evidence. -/
private structure BaseTableOk (l : List Nat) (x : Nat) : Prop where
  /-- entries are strictly increasing -/
  pairwise : l.Pairwise (· < ·)
  /-- table is non-empty -/
  neNil : l ≠ []
  /-- first entry does not exceed `x` -/
  headLe : l.getD 0 0 ≤ x

private theorem slotOf_of_bounds {x i : Nat} {l : List Nat} (hp : BaseTableOk l x)
    (hiLt : i < l.length) (hle : l.getD i 0 ≤ x) (hnext : i + 1 < l.length → x < l.getD (i + 1) 0) :
    Spec.slotOf l x = i := by
  obtain ⟨hj_lt, hj_le, hj_next⟩ := slotOf_spec x l hp.pairwise hp.neNil hp.headLe
  rcases Nat.lt_trichotomy (Spec.slotOf l x) i with hlt | heq | hgt
  · have := Nat.le_trans (hj_next (by omega)) (getD_mono hp.pairwise (by omega) hiLt)
    omega
  · exact heq
  · have := Nat.le_trans (hnext (by omega)) (getD_mono hp.pairwise (by omega) hj_lt)
    omega

/-- Fast lookup of the length code, less 257, for length `x`. -/
def lenSlotFast (x : Nat) : Nat :=
  if x < 19 then
    if x < 11 then
      if x ≤ 3 then 0
      else
        if x ≤ 4 then 1
        else
          if x ≤ 5 then 2
          else if x ≤ 6 then 3 else if x ≤ 7 then 4 else if x ≤ 8 then 5 else if x ≤ 9 then 6 else 7
    else if x < 13 then 8 else if x < 15 then 9 else if x < 17 then 10 else 11
  else
    if x < 67 then
      if x < 35 then if x < 23 then 12 else if x < 27 then 13 else if x < 31 then 14 else 15
      else if x < 43 then 16 else if x < 51 then 17 else if x < 59 then 18 else 19
    else
      if x < 131 then if x < 99 then if x < 83 then 20 else 21 else if x < 115 then 22 else 23
      else
        if x < 195 then if x < 163 then 24 else 25
        else if x < 227 then 26 else if x < 258 then 27 else 28

/-- Fast lookup of the distance code for distance `x`. -/
def distSlotFast (x : Nat) : Nat :=
  if x < 257 then
    if x < 17 then
      if x < 5 then if x ≤ 1 then 0 else if x ≤ 2 then 1 else if x ≤ 3 then 2 else 3
      else if x < 9 then if x < 7 then 4 else 5 else if x < 13 then 6 else 7
    else
      if x < 65 then if x < 33 then (if x < 25 then 8 else 9) else (if x < 49 then 10 else 11)
      else if x < 129 then if x < 97 then 12 else 13 else if x < 193 then 14 else 15
  else
    if x < 4097 then
      if x < 1025 then
        if x < 513 then (if x < 385 then 16 else 17) else (if x < 769 then 18 else 19)
      else if x < 2049 then if x < 1537 then 20 else 21 else if x < 3073 then 22 else 23
    else
      if x < 16385 then
        if x < 8193 then (if x < 6145 then 24 else 25) else (if x < 12289 then 26 else 27)
      else if x < 24577 then 28 else 29

/-- Distance representative queried by index `i` of `distSlots`. -/
def distIdx (i : Nat) : Nat :=
  if i < 256 then i + 1 else (i - 256) * 128 + 1

theorem lenSlotFast_eq {x : Nat} (h1 : 3 ≤ x) (h2 : x ≤ 258) :
    lenSlotFast x = Spec.slotOf Spec.lengthBase x := by
  have hb :
    ∀ i : Fin 259,
      3 ≤ i.1 →
        lenSlotFast i.1 < 29 ∧
          Spec.lengthBase.getD (lenSlotFast i.1) 0 ≤ i.1 ∧
          (lenSlotFast i.1 + 1 < 29 → i.1 < Spec.lengthBase.getD (lenSlotFast i.1 + 1) 0) := by
    decide +kernel
  have ⟨h1', h2', h3'⟩ := hb ⟨x, by omega⟩ h1
  have h0 : Spec.lengthBase.getD 0 0 ≤ x := by
    have hfirst : Spec.lengthBase.getD 0 0 = 3 := by decide
    omega
  have hlt : Spec.lengthBase.getD (lenSlotFast x) 0 ≤ x := h2'
  have hi : lenSlotFast x < Spec.lengthBase.length := by simpa [lengthBase] using h1'
  have hnext :
    lenSlotFast x + 1 < Spec.lengthBase.length →
      x < Spec.lengthBase.getD (lenSlotFast x + 1) 0 := by
    simpa [lengthBase] using h3'
  exact (slotOf_of_bounds ⟨by decide, by decide, h0⟩ hi hlt hnext).symm

theorem distSlotFast_idx {i : Nat} (hi : i < 512) :
    distSlotFast (distIdx i) = Spec.slotOf Spec.distBase (distIdx i) := by
  have hb :
    ∀ k : Fin 512,
      distSlotFast (distIdx k.1) < 30 ∧
        Spec.distBase.getD (distSlotFast (distIdx k.1)) 0 ≤ distIdx k.1 ∧
        (distSlotFast (distIdx k.1) + 1 < 30 →
          distIdx k.1 < Spec.distBase.getD (distSlotFast (distIdx k.1) + 1) 0) := by
    decide +kernel
  have h0 : Spec.distBase.getD 0 0 ≤ distIdx i := by
    simp only [distBase, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      distIdx]
    split <;> omega
  have ⟨h1', h2', h3'⟩ := hb ⟨i, hi⟩
  have hhi : distSlotFast (distIdx i) < Spec.distBase.length := by simpa [distBase] using h1'
  have hnext :
    distSlotFast (distIdx i) + 1 < Spec.distBase.length →
      distIdx i < Spec.distBase.getD (distSlotFast (distIdx i) + 1) 0 := by
    simpa [distBase] using h3'
  exact (slotOf_of_bounds ⟨by decide, by decide, h0⟩ hhi h2' hnext).symm

end Millipede.Examples.Deflate
