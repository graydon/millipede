module

public import Millipede.Lib.Writer

/-!
# Bit readers

A bit reader reads a byte slice as a stream of bits, each byte's lowest bit first, as DEFLATE and
most other compressed formats read their input. It is a read reader over the bytes and a `BitBuf`
of the bits loaded from them and not yet read, and a function that reads bits takes both, as
`(c : &mut Reader UInt8) (b : &mut BitBuf)`.

- `fill` loads whole bytes until the buffer holds at least 57 bits or the input ends.
- `need` fills when fewer than `n` bits are held, and `peek` gives the next `n` bits without
  reading them, zero beyond the end of the input.
- `skip` reads `n` bits, and `take` reads them and gives their value, the first bit lowest.
- `align` drops the bits up to the next byte boundary.

The reader fails as a sticky writer does: a read of more bits than the input holds clears the flag
`b.ok`, reads nothing and gives zero, and no function sets the flag again, so a decoder reads a
whole header and tests the flag once.

A bit writer is the other direction: a sticky writer of bytes and a `BitOut` of fewer than eight
bits that do not yet fill a byte. `put` appends bits, the lowest first, and writes out each byte
they complete, and `flush` pads the last bits with zeros to a byte and writes it.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-- The bits a bit reader has loaded from its bytes and not yet read. This is data. -/
public structure BitBuf where
  /-- the loaded bits, the next one to read lowest -/
  bits : UInt64
  /-- how many bits `bits` holds -/
  count : UInt64
  /-- false once a read has asked for more bits than the input holds -/
  ok : Bool
  deriving Data

/-- Masking a word to its low `n` bits takes its remainder by `2 ^ n`. -/
theorem toNat_and_mask (x n : UInt64) (h : n.toNat ≤ 32) :
    (x &&& ((1 <<< n) - 1)).toNat = x.toNat % 2 ^ n.toNat := by
  have h1 : ((1 : UInt64) <<< n).toNat = 2 ^ n.toNat := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n.toNat < 64), Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hle : (1 : UInt64) ≤ (1 : UInt64) <<< n := by
    rw [UInt64.le_iff_toNat_le, h1]
    exact Nat.one_le_two_pow
  have h2 : ((1 : UInt64) <<< n - 1).toNat = 2 ^ n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ hle, h1]
    rfl
  rw [UInt64.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]

namespace BitBuf

/-- The low `n` bits of `v`, least significant bit first. -/
@[expose]
public def toBits (v : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => (v % 2 == 1) :: toBits (v / 2) n

/-- The bits of a list of bytes, each byte's lowest bit first. -/
@[expose]
public def bytesBits (bytes : List UInt8) : List Bool :=
  bytes.flatMap fun b => toBits b.toNat 8

/-- The bits held by a bit reader and its unread bytes `bytes`: the buffered bits followed by the
bytes' bits. -/
@[expose]
public def stream (bytes : List UInt8) (b : BitBuf) : List Bool :=
  toBits b.bits.toNat b.count.toNat ++ bytesBits bytes

/-- A bit buffer holds at most 64 bits and no bits above its count. This is proof-only evidence. -/
@[expose]
public def Wf (b : BitBuf) : Prop :=
  b.count.toNat ≤ 64 ∧ b.bits.toNat < 2 ^ b.count.toNat

/-- What `fill` establishes for a bit reader. This is proof-only evidence. -/
public structure Filled (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf)
    (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the end of the reader's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- the buffered and unread bits together are unchanged -/
  streamEq : b.Wf → stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- at least 57 bits are buffered, or the reader is empty -/
  ready : b.Wf → 56 < b'.count.toNat ∨ c'.lo = c'.hi
  /-- the buffered bit count keeps its remainder modulo 8 -/
  mod8 : b.Wf → b'.count.toNat % 8 = b.count.toNat % 8

/-- What `need` establishes for a bit reader asking for `n` bits. This is proof-only evidence. -/
public structure Needed (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf) (n : Nat)
    (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the end of the reader's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- the buffered and unread bits together are unchanged -/
  streamEq : b.Wf → stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- when at most 57 bits are asked for, either they are buffered or the reader is empty -/
  ready : b.Wf → n ≤ 57 → n ≤ b'.count.toNat ∨ c'.lo = c'.hi
  /-- when enough bits were already buffered, nothing changes -/
  direct : n ≤ b.count.toNat → c'.lo = c.lo ∧ b' = b

/-- What `peek` establishes when peeking `n` bits. This is proof-only evidence. -/
public structure Peeked (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf)
    (n result : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the end of the reader's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- the buffered and unread bits together are unchanged -/
  streamEq : b.Wf → stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- either `n` bits are buffered or the reader is empty -/
  ready : b.Wf → n ≤ b'.count.toNat ∨ c'.lo = c'.hi
  /-- the peeked bits are the next `n` bits of the stream, padded with zeros past the end -/
  bits : b.Wf → toBits result n = (stream (Window.rest c_data c) b ++ List.replicate n false).take n

/-- What `skip` establishes when skipping `n` bits. This is proof-only evidence. -/
public structure Skipped (b : BitBuf) (n : Nat) (b' : BitBuf) : Prop where
  /-- the flag holds iff it held and enough bits were buffered -/
  ok : b'.ok = (b.ok && decide (n ≤ b.count.toNat))
  /-- if fewer than `n` bits were buffered, the bits and count are unchanged -/
  short : b.count.toNat < n → b'.bits = b.bits ∧ b'.count = b.count
  /-- if at least `n` bits were buffered, the count decreases by `n` -/
  count : n ≤ b.count.toNat → b'.count.toNat = b.count.toNat - n
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → n ≤ b.count.toNat → b'.Wf
  /-- the first `n` buffered bits are dropped -/
  bits :
    b.Wf →
      n ≤ b.count.toNat →
      toBits b'.bits.toNat b'.count.toNat = (toBits b.bits.toNat b.count.toNat).drop n

/-- What `take` establishes when taking `n` bits. This is proof-only evidence. -/
public structure Took (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf) (n result : Nat)
    (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag never rises -/
  okMono : b'.ok = true → b.ok = true
  /-- the end of the reader's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- when enough bits remain, `n` bits are read and dropped from the stream -/
  takeOk :
    b.Wf →
      n ≤ (stream (Window.rest c_data c) b).length →
      b'.ok = b.ok ∧
        toBits result n = (stream (Window.rest c_data c) b).take n ∧
        stream (Window.rest c_data c') b' = (stream (Window.rest c_data c) b).drop n
  /-- when fewer than `n` bits remain, the flag clears, result is zero, and the stream stays -/
  takeShort :
    b.Wf →
      (stream (Window.rest c_data c) b).length < n →
      b'.ok = false ∧
        result = 0 ∧
        c'.lo = c'.hi ∧ stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- when `n` bits were already buffered, the reader does not move and the count drops by `n` -/
  direct : b.Wf → n ≤ b.count.toNat → c'.lo = c.lo ∧ b'.count.toNat = b.count.toNat - n

/-- What `align` establishes when aligning to a byte boundary. This is proof-only evidence. -/
public structure Aligned (b b' : BitBuf) : Prop where
  /-- the flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the buffered count drops by its remainder modulo 8 -/
  count : b'.count.toNat = b.count.toNat - b.count.toNat % 8
  /-- the buffered count becomes a multiple of 8 -/
  mod8 : b'.count.toNat % 8 = 0
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- the low `b.count % 8` buffered bits are dropped -/
  bits :
    b.Wf →
      toBits b'.bits.toNat b'.count.toNat =
        (toBits b.bits.toNat b.count.toNat).drop (b.count.toNat % 8)

@[simp]
public theorem length_toBits (v n : Nat) : (toBits v n).length = n := by
  induction n generalizing v <;> simp_all [toBits]

@[simp]
public theorem length_bytesBits (bytes : List UInt8) :
    (bytesBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b bs
    ih =>
    rw [show bytesBits (b :: bs) = toBits b.toNat 8 ++ bytesBits bs from rfl, List.length_append,
      length_toBits, List.length_cons, ih]
    omega

public theorem length_stream (bytes : List UInt8) (b : BitBuf) :
    (stream bytes b).length = b.count.toNat + 8 * bytes.length := by simp [stream]

public theorem toBits_mod (v : Nat) : ∀ n, toBits (v % 2 ^ n) n = toBits v n := by
  intro n
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [toBits]
    rw [← ih (v / 2), ← ih (v % 2 ^ (n + 1) / 2)]
    congr 2
    · rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    · rw [Nat.pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]

public theorem toBits_add (c a : Nat) :
    ∀ b, toBits c (a + b) = toBits c a ++ toBits (c / 2 ^ a) b := by
  induction a generalizing c with
  | zero =>
    intro b
    simp [toBits]
  | succ a ih =>
    intro b
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [toBits, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

public theorem toBits_add_mul {b c x : Nat} (n : Nat) (hb : b < 2 ^ c) :
    toBits (b + 2 ^ c * x) (c + n) = toBits b c ++ toBits x n := by
  rw [toBits_add, ← toBits_mod (b + 2 ^ c * x) c, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb, Nat.zero_add]

public theorem toBits_drop (x : Nat) :
    ∀ (k c : Nat), k ≤ c → toBits (x / 2 ^ k) (c - k) = (toBits x c).drop k := by
  intro k
  induction k generalizing x with
  | zero =>
    intro c _
    simp
  | succ k ih =>
    intro c hk
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_add_right, toBits, List.drop_succ_cons]
    rw [← ih (x / 2) c (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

public theorem toBits_take (x : Nat) : ∀ (n c : Nat), n ≤ c → toBits x n = (toBits x c).take n := by
  intro n
  induction n generalizing x with
  | zero =>
    intro c _
    rfl
  | succ n ih =>
    intro c hn
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [toBits, List.take_succ_cons, ih (x / 2) c (by omega)]

public theorem toBits_zero : ∀ k, toBits 0 k = List.replicate k false := by
  intro k
  induction k <;> simp_all [toBits, List.replicate_succ]

public theorem toBits_extend {x c n : Nat} (hx : x < 2 ^ c) (hcn : c ≤ n) :
    toBits x n = toBits x c ++ List.replicate (n - c) false := by
  rw [show n = c + (n - c) by omega, toBits_add, Nat.div_eq_of_lt hx, toBits_zero]
  simp

theorem toBits_take_pad {x m n : Nat} (hx : x < 2 ^ m) :
    toBits x n = (toBits x m ++ List.replicate n false).take n := by
  by_cases h : m ≤ n
  · have hlen : (toBits x m).length ≤ n := by
      simp
      omega
    rw [toBits_extend hx h, List.take_append, List.take_of_length_le hlen, List.take_replicate,
      length_toBits, Nat.min_eq_left (by omega)]
  · have hle : n ≤ m := by omega
    have hlen : n ≤ (toBits x m).length := by
      simp
      exact hle
    rw [toBits_take _ n m hle, List.take_append_of_le_length hlen]

/-- Shifting a byte up by `b.count` and or-ing into a well-formed buffer adds `x * 2 ^ b.count`. -/
theorem pushByte_toNat (b : BitBuf) (hwf : b.Wf) (hc : b.count.toNat ≤ 56) (x : UInt8) :
    (b.bits ||| (x.toUInt64 <<< b.count)).toNat = b.bits.toNat + 2 ^ b.count.toNat * x.toNat := by
  have hx := x.toNat_lt
  have hpow : 2 ^ b.count.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc
  have hmul : x.toNat * 2 ^ b.count.toNat < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_lt_of_le hx hpow (Nat.two_pow_pos _)
    omega
  have hsh : (x.toUInt64 <<< b.count).toNat = x.toNat * 2 ^ b.count.toNat := by
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega : b.count.toNat < 64), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hmul
  rw [UInt64.toNat_or, hsh, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hwf.2]
  omega

/-- Evidence that `c''` advances window `c'` by one byte inside slice `d`. This is proof-only
evidence. -/
private structure AdvanceOne {lo hi : usize} (d : Slice UInt8) (c' c'' : Window lo hi) : Prop where
  /-- the window end lies within `d` -/
  hiLe : c'.hi ≤ d.toList.length
  /-- at least one byte remains in `c'` -/
  hasByte : c'.lo < c'.hi
  /-- the start advances by one -/
  loEq : c''.lo = c'.lo + 1
  /-- the end is unchanged -/
  hiEq : c''.hi = c'.hi

/-- Advancing a reader by one byte peels the first byte from `Window.rest`. -/
theorem rest_advance_one {d : Slice UInt8} {lo hi : usize} {c' c'' : Window lo hi}
    (h : AdvanceOne d c' c'') :
    Window.rest d c' =
      d.toList[c'.lo]'(Nat.lt_of_lt_of_le h.hasByte h.hiLe) :: Window.rest d c'' := by
  have hlo := h.hasByte
  have hhi := h.hiLe
  have hdrop : d.toList.drop c'.lo = d.toList[c'.lo]'(by omega) :: d.toList.drop (c'.lo + 1) :=
    List.drop_eq_getElem_cons (by omega)
  simp only [Window.rest, h.loEq, h.hiEq, hdrop]
  rw [show c'.hi - c'.lo = (c'.hi - (c'.lo + 1)) + 1 by omega, List.take_succ_cons]

/-- The low `n` bits of a word, as `peek` and `take` mask them, are below `2 ^ n`. -/
public theorem mask_lt (x n : UInt64) (h : n.toNat ≤ 32) :
    (x &&& ((1 <<< n) - 1)).toNat < 2 ^ n.toNat := by
  rw [toNat_and_mask x n h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem mask_toNat (x n : UInt64) (h : n.toNat ≤ 32) :
    (x &&& ((1 <<< n) - 1)).toNat = x.toNat % 2 ^ n.toNat :=
  toNat_and_mask x n h

attribute [local grind .] mask_lt

/-- Loop invariant of `fill` after `steps` iterations. This is proof-only evidence. -/
private structure FillInv (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf)
    (steps : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the sticky flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the end of the reader's window is unchanged -/
  hi : c'.hi = c.hi
  /-- well-formedness is preserved -/
  wf : b.Wf → b'.Wf
  /-- the concatenated bit stream is preserved -/
  streamEq : b.Wf → stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- either the buffer is ready, the reader is empty, or `steps` bytes have been loaded -/
  progress : b.Wf → 56 < b'.count.toNat ∨ c'.lo = c'.hi ∨ b'.count.toNat = b.count.toNat + 8 * steps

/-- Evidence for one byte-loading iteration of `fill`. This is proof-only evidence. -/
private structure FillStepHyps {c_data : Slice UInt8} {c : Window 0 c_data.len} (b b' : BitBuf)
    (steps : Nat) (c' c'' : Window c.lo c.hi) : Prop where
  /-- the loop invariant holds before loading the byte -/
  inv : FillInv c_data c b steps c' b'
  /-- at most 56 bits are currently buffered -/
  countLe : b'.count.toNat ≤ 56
  /-- `c''` advances `c'` by one byte -/
  adv : AdvanceOne c_data c' c''

/-- The byte at the head of reader window `c'` inside `c_data`. -/
private def peekByte {c_data : Slice UInt8} {c : Window 0 c_data.len} {c' c'' : Window c.lo c.hi}
    (hadv : AdvanceOne c_data c' c'') : UInt8 :=
  c_data.toVector[0 + c'.lo + 0]'(by
      have := hadv.hasByte
      have := hadv.hiLe
      simp only [Slice.len]
      omega)

/-- Pushing one byte from `c'` into `b'` preserves `FillInv` and advances the step counter. -/
private theorem fill_push_step {c_data : Slice UInt8} {c : Window 0 c_data.len} {b b' : BitBuf}
    {steps : Nat} {c' c'' : Window c.lo c.hi} (hs : FillStepHyps b b' steps c' c'') :
    FillInv c_data c b (steps + 1) c''
      ⟨b'.bits ||| ((peekByte hs.adv).toUInt64 <<< b'.count), b'.count + 8, b'.ok⟩ := by
  have hinv := hs.inv
  have hcnt_le := hs.countLe
  have hadv := hs.adv
  have hlo_lt := hadv.hasByte
  have hhi_le := hadv.hiLe
  have hcnt8 : (b'.count + 8).toNat = b'.count.toNat + 8 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    omega
  have hbyte : peekByte hs.adv = c_data.toList[c'.lo]'(by omega) := by
    simp [peekByte, Slice.toVector]
  have hrest := rest_advance_one hadv
  refine ⟨hinv.ok, hadv.hiEq.trans hinv.hi, ?_, ?_, ?_⟩
  · intro hwf
    have hwf' := hinv.wf hwf
    have hpush := pushByte_toNat b' hwf' hcnt_le (c_data.toList[c'.lo]'(by omega))
    have hlt :
      b'.bits.toNat + 2 ^ b'.count.toNat * (c_data.toList[c'.lo]'(by omega)).toNat <
        2 ^ (b'.count.toNat + 8) := by
      have hx := (c_data.toList[c'.lo]'(by omega)).toNat_lt
      rw [Nat.pow_add]
      have hmul :
        2 ^ b'.count.toNat * ((c_data.toList[c'.lo]'(by omega)).toNat + 1) ≤
          2 ^ b'.count.toNat * 2 ^ 8 :=
        Nat.mul_le_mul_left _ hx
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have := hwf'.2
      omega
    refine ⟨?_, ?_⟩
    · rw [hcnt8]
      omega
    · dsimp only
      rw [hcnt8, hbyte, hpush]
      exact hlt
  · intro hwf
    have hwf' := hinv.wf hwf
    have hpush := pushByte_toNat b' hwf' hcnt_le (c_data.toList[c'.lo]'(by omega))
    simp only [stream, hcnt8, hbyte, hpush, toBits_add_mul 8 hwf'.2]
    change
      (toBits b'.bits.toNat b'.count.toNat ++ toBits (c_data.toList[c'.lo]'(by omega)).toNat 8) ++
          bytesBits (Window.rest c_data c'') =
        toBits b.bits.toNat b.count.toNat ++ bytesBits (Window.rest c_data c)
    rw [List.append_assoc]
    show
      toBits b'.bits.toNat b'.count.toNat ++
          bytesBits ((c_data.toList[c'.lo]'(by omega)) :: Window.rest c_data c'') =
        _
    rw [← hrest]
    exact hinv.streamEq hwf
  · intro hwf
    rcases hinv.progress hwf with h | h | h
    · exact absurd h (Nat.not_lt_of_ge hcnt_le)
    · exact absurd h (Nat.ne_of_lt hlo_lt)
    · right
      right
      dsimp only
      rw [hcnt8]
      omega

/-- After 8 loop iterations, `FillInv` establishes `Filled`. -/
private theorem fill_exit_filled {c_data : Slice UInt8} {c : Window 0 c_data.len} {b b' : BitBuf}
    {c' : Window c.lo c.hi} (hinv : FillInv c_data c b 8 c' b') : Filled c_data c b c' b' := by
  refine ⟨hinv.ok, hinv.hi, hinv.wf, hinv.streamEq, fun hwf => ?_, fun hwf => ?_⟩
  · have hwf' := hinv.wf hwf
    rcases hinv.progress hwf with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have := hwf'.1
      exact Or.inl (by omega)
  · have hlen := congrArg List.length (hinv.streamEq hwf)
    simp only [length_stream, List.length_take, List.length_drop] at hlen
    omega

set_option mp.autoProve false in
-- Loads bytes from `c` until `b` holds at least 57 bits or `c` is empty.
mp def fill (c : &mut Reader UInt8) (b : &mut BitBuf) ensures Filled c_data c b c' b' : Unit := do
  for _ in 0...<8
      invariant pref _ => FillInv c_data c b pref.length c' b' do
    if b.count > 56 || c.len == 0 then
      break
    let x := c.peek
    b.bits := b.bits ||| (x.toUInt64 <<< b.count)
    c.advance 1
    b.count := b.count + 8

mp prove fill by
  mp_vcgen
  -- short-circuit branch where `56 < b'.count` makes `true = false` in the inner else
  all_goals try exact absurd rfl h_else
  mp_case loop_entry =>
    exact
      ⟨rfl, Window.start_hi c, id, fun _ => by simp [Window.rest, Window.start_lo, Window.start_hi],
        fun _ => Or.inr (Or.inr (by simp))⟩
  mp_case
    loop_step.then.then =>
    have hbrk : 56 < b'.count.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_then
    exact ⟨hinv.ok, hinv.hi, hinv.wf, hinv.streamEq, fun _ => Or.inl hbrk⟩
  mp_case loop_step.else.then =>
    have hc' := c'.inside
    have hzero : c'.lo = c'.hi := by
      simp only [beq_iff_eq] at h_then
      omega
    exact ⟨hinv.ok, hinv.hi, hinv.wf, hinv.streamEq, fun _ => Or.inr (Or.inl hzero)⟩
  case loop_step.else.else =>
    have := c'.inside
    omega
  case
    loop_step.else.else =>
    have hcnt_le : b'.count.toNat ≤ 56 := by
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_else
      omega
    have hlo_lt : c'.lo < c'.hi := by
      simp only [beq_iff_eq] at h_else_2
      have := c'.inside
      omega
    have hhi_le : c'.hi ≤ c_data.toList.length := by
      have hc' := c'.inside
      have hc := c.inside
      omega
    have hadv : x.lo = c'.lo + 1 ∧ x.hi = c'.hi := ‹x.lo = c'.lo + 1 ∧ x.hi = c'.hi›
    simpa only [peekByte, List.length_append, List.length_singleton] using
      fill_push_step ⟨hinv, hcnt_le, ⟨hhi_le, hlo_lt, hadv.1, hadv.2⟩⟩
  mp_case obligation =>
    have := c.inside
    have := c'.inside
    simp_all [Scalar.toNat_u64, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] <;> omega
  mp_case loop_exit =>
    simp only [fill.Post]
    simp only [length_range_usize] at hinv
    exact fill_exit_filled hinv

set_option mp.autoProve false in
-- Ensures at least `n` bits are buffered, when the reader holds enough bytes.
mp def need (c : &mut Reader UInt8) (b : &mut BitBuf) (n : UInt64) ensures
  Needed c_data c b n c' b' : Unit := do
  if b.count < n then
    fill (&mut c) (&mut b)

mp prove need by
  mp_vcgen
  all_goals
    try
      simp only [need.Post, fill.Pre, Window.start_lo, Window.start_hi, Slice.toList_toVector,
        and_self, ↓reduceIte] at *
  all_goals mp_split_hyps
  case post.then =>
    have := c.inside
    mp_split_hyps
    omega
  case post.then =>
    have := c.inside
    have := c.start.inside
    have hxl : x.toList = c_data.toList := ‹_›
    simp only [hxl]
    mp_split_hyps
    omega
  case post.then =>
    have := c.inside
    have := ‹Window _ _›.inside
    mp_split_hyps
    omega
  case
    post.then =>
    have hlt : b.count.toNat < n.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_then
    refine ⟨h_fill.ok, ?_, h_fill.wf, fun hwf => ?_, fun hwf hn => ?_, fun h => absurd h (by omega)⟩
    · have := h_fill.hi
      omega
    · have h := h_fill.streamEq hwf
      have e1 : x.toList = c_data.toList := ‹_›
      have e2 : (_ : Window 0 x.toList.length).lo = c.lo := ‹_›
      have e3 : (_ : Window 0 x.toList.length).hi = c.hi := ‹_›
      have e4 : w.lo = _ := ‹w.lo = _›
      have e5 : w.hi = _ := ‹w.hi = _›
      simpa only [Window.rest, e1, e2, e3, e4, e5] using h
    · rcases h_fill.ready hwf with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  case
    post.else =>
    have hle : n.toNat ≤ b.count.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_else
    exact
      ⟨rfl, rfl, id, fun _ => by simp [Window.rest, Window.start_lo, Window.start_hi], fun _ _ =>
        Or.inl hle, fun _ => ⟨by simp [Window.start_lo], rfl⟩⟩

/-- Outer and inner slice windows matched across a re-framed `Reader` call. This is data. -/
private structure SliceWindowPair where
  /-- outer slice -/
  outer : Slice UInt8
  /-- inner slice passed to the callee -/
  inner : Slice UInt8
  /-- outer window before the call -/
  before : Window 0 outer.len
  /-- inner window before the call -/
  innerBefore : Window 0 inner.len
  /-- inner window after the call -/
  innerAfter : Window innerBefore.lo innerBefore.hi
  /-- outer window after the call -/
  after : Window before.lo before.hi

/-- Evidence that the outer and inner slices and windows of `p` represent the same bytes and
endpoints. This is proof-only evidence. -/
private structure WindowMatch (p : SliceWindowPair) : Prop where
  /-- the two slices hold the same bytes -/
  bytesEq : p.inner.toList = p.outer.toList
  /-- the starting offsets match -/
  startLoEq : p.innerBefore.lo = p.before.lo
  /-- the starting ends match -/
  startHiEq : p.innerBefore.hi = p.before.hi
  /-- the ending offsets match -/
  endLoEq : p.after.lo = p.innerAfter.lo
  /-- the ending ends match -/
  endHiEq : p.after.hi = p.innerAfter.hi

private theorem Needed.repack {p : SliceWindowPair} {b b' : BitBuf} {n : Nat}
    (h : Needed p.inner p.innerBefore b n p.innerAfter b') (hm : WindowMatch p) :
    Needed p.outer p.before b n p.after b' := by
  have he1 := hm.bytesEq
  have he2 := hm.startLoEq
  have he3 := hm.startHiEq
  have he4 := hm.endLoEq
  have he5 := hm.endHiEq
  refine ⟨h.ok, by rw [he5, h.hi, he3], h.wf, fun hwf => ?_, fun hwf hn => ?_, fun hle => ?_⟩
  · have hst := h.streamEq hwf
    simpa only [Window.rest, he1, he2, he3, he4, he5] using hst
  · rcases h.ready hwf hn with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · obtain ⟨hlo, hb⟩ := h.direct hle
    exact ⟨by omega, hb⟩

/-- Build `peek`'s postcondition directly from `Needed` and a matching outer window. -/
private theorem peek_of_needed {p : SliceWindowPair} {b b' : BitBuf} {n : UInt64}
    (hn : n.toNat ≤ 32) (h : Needed p.inner p.innerBefore b n.toNat p.innerAfter b')
    (hm : WindowMatch p) :
    (b'.bits &&& ((1 <<< n) - 1)).toNat < 2 ^ n.toNat ∧
      Peeked p.outer p.before b n.toNat (b'.bits &&& ((1 <<< n) - 1)).toNat p.after b' := by
  have h_need' := h.repack hm
  refine
    ⟨mask_lt _ _ hn, h_need'.ok, h_need'.hi, h_need'.wf, h_need'.streamEq, fun hwf =>
      h_need'.ready hwf (by omega), fun hwf => ?_⟩
  have hwf' := h_need'.wf hwf
  have hst := h_need'.streamEq hwf
  rw [mask_toNat _ n hn, toBits_mod, ← hst]
  rcases h_need'.ready hwf (by omega) with hc | hemp
  · rw [toBits_take _ n.toNat _ hc]
    simp only [stream, List.append_assoc]
    have hlen : n.toNat ≤ (toBits b'.bits.toNat b'.count.toNat).length := by
      simp
      exact hc
    rw [List.take_append_of_le_length hlen]
  · have hr : Window.rest p.outer p.after = [] := by simp [Window.rest, hemp]
    simp only [stream, hr, bytesBits, List.flatMap_nil, List.append_nil]
    exact toBits_take_pad hwf'.2

set_option mp.autoProve false in
-- Peeks the next `n` bits without advancing, zero beyond the end of input.
public mp def peek (c : &mut Reader UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32 ensures
  result < 2 ^ n ∧ Peeked c_data c b n result c' b' : UInt64 := do
  need (&mut c) (&mut b) n
  b.bits &&& ((1 <<< n) -% 1)

mp prove peek by
  mp_vcgen
  all_goals
    try
      simp only [peek.Pre, peek.Post, need.Pre, need.Post, Window.start_lo, Window.start_hi,
        Slice.toList_toVector, and_self, ↓reduceIte] at *
  all_goals mp_split_hyps
  case post =>
    have := c.inside
    mp_split_hyps
    omega
  case post =>
    have := c.inside
    have := c.start.inside
    have hxl : x.toList = c_data.toList := ‹_›
    simp only [hxl]
    mp_split_hyps
    omega
  case post =>
    have := c.inside
    have := ‹Window _ _›.inside
    mp_split_hyps
    omega
  case post =>
    refine peek_of_needed (p := ⟨c_data, x, c, _, _, w⟩) h_pre h_need ?_
    exact
      { bytesEq := ‹_›
        startLoEq := ‹_›
        startHiEq := ‹_›
        endLoEq := ‹_›
        endHiEq := ‹_› }
  mp_case obligation => simp_all [Scalar.toNat_u64] <;> omega

set_option mp.autoProve false in
-- Skips `n` buffered bits, or clears `b.ok` if fewer than `n` bits are buffered.
public mp def skip (b : &mut BitBuf) (n : UInt64) requires n ≤ 32 ensures Skipped b n b' : Unit :=
  do
  if b.count < n then
    b.ok := false
  else
    b.bits := b.bits >>> n
    b.count := b.count - n

mp prove skip by
  mp_vcgen
  all_goals
    try (
        simp only [skip.Pre, decide_eq_true_eq, Scalar.toNat_u64, UInt64.lt_iff_toNat_lt] at *
        omega)
  case
    post.then =>
    have hlt : b.count.toNat < n.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_then
    have hdec : decide (n.toNat ≤ b.count.toNat) = false := decide_eq_false (by omega)
    simp only [skip.Post]
    exact
      ⟨by simp [hdec], fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega), fun _ h =>
        absurd h (by omega), fun _ h => absurd h (by omega)⟩
  case
    post.else =>
    have hle : n.toNat ≤ b.count.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_else
    have hdec : decide (n.toNat ≤ b.count.toNat) = true := decide_eq_true hle
    have hc : (b.count - n).toNat = b.count.toNat - n.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)
    have hsh : (b.bits >>> n).toNat = b.bits.toNat / 2 ^ n.toNat := by
      simp only [skip.Pre] at h_pre
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega : n.toNat < 64),
        Nat.shiftRight_eq_div_pow]
    simp only [skip.Post]
    refine ⟨by simp [hdec], fun h => absurd h (by omega), fun _ => hc, ?_, ?_⟩
    · intro hwf _
      simp only [Wf]
      refine ⟨?_, ?_⟩
      · have := hwf.1
        omega
      · rw [hc, hsh, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          show b.count.toNat - n.toNat + n.toNat = b.count.toNat by omega]
        exact hwf.2
    · intro _ _
      rw [hc, hsh]
      exact toBits_drop _ _ _ hle

/-- Hypotheses for the short-input branch of `take`. This is proof-only evidence. -/
private structure TookShortHyps {c_data : Slice UInt8} {c : Window 0 c_data.len} (b bMid : BitBuf)
    (c' : Window c.lo c.hi) (n : UInt64) : Prop where
  /-- requested width fits in 32 bits -/
  widthLe : n.toNat ≤ 32
  /-- `need` postcondition holds -/
  needed : Needed c_data c b n.toNat c' bMid
  /-- fewer than `n` bits are buffered after `need` -/
  short : bMid.count.toNat < n.toNat

/-- Build `Took` for the short-input branch where fewer than `n` bits remain after `need`. -/
private theorem took_short {c_data : Slice UInt8} {c : Window 0 c_data.len} {b bMid : BitBuf}
    {c' : Window c.lo c.hi} {n : UInt64} (h : TookShortHyps b bMid c' n) :
    Took c_data c b n.toNat 0 c' ⟨bMid.bits, bMid.count, false⟩ := by
  have hn := h.widthLe
  have h_need := h.needed
  have hshort := h.short
  refine
    ⟨fun hf => absurd hf Bool.false_ne_true, h_need.hi, h_need.wf, fun hwf hlen => ?_, fun hwf _ =>
      ?_, fun _ hc => ?_⟩
  · exfalso
    rcases h_need.ready hwf (by omega) with h | hemp
    · omega
    · have hr : Window.rest c_data c' = [] := by simp [Window.rest, hemp]
      rw [← h_need.streamEq hwf, length_stream, hr] at hlen
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hlen
      omega
  · have hemp : c'.lo = c'.hi := by
      rcases h_need.ready hwf (by omega) with h | h
      · omega
      · exact h
    exact ⟨rfl, rfl, hemp, h_need.streamEq hwf⟩
  · exfalso
    obtain ⟨_, heq⟩ := h_need.direct hc
    rw [heq] at hshort
    omega

/-- Hypotheses for the success branch of `take`. This is proof-only evidence. -/
private structure TookOkHyps {c_data : Slice UInt8} {c : Window 0 c_data.len} (b bMid : BitBuf)
    (c' : Window c.lo c.hi) (n : UInt64) : Prop where
  /-- requested width fits in 32 bits -/
  widthLe : n.toNat ≤ 32
  /-- `need` postcondition holds -/
  needed : Needed c_data c b n.toNat c' bMid
  /-- at least `n` bits are buffered after `need` -/
  enough : n.toNat ≤ bMid.count.toNat

/-- Build `Took` for the success branch where at least `n` bits are buffered after `need`. -/
private theorem took_ok {c_data : Slice UInt8} {c : Window 0 c_data.len} {b bMid : BitBuf}
    {c' : Window c.lo c.hi} {n : UInt64} (h : TookOkHyps b bMid c' n) :
    Took c_data c b n.toNat (bMid.bits &&& ((1 <<< n) - 1)).toNat c'
      ⟨bMid.bits >>> n, bMid.count - n, bMid.ok⟩ := by
  have hn := h.widthLe
  have h_need := h.needed
  have hge := h.enough
  have hc : (bMid.count - n).toNat = bMid.count.toNat - n.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hge)
  have hsh : (bMid.bits >>> n).toNat = bMid.bits.toNat / 2 ^ n.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega : n.toNat < 64),
      Nat.shiftRight_eq_div_pow]
  have hok_iff : bMid.ok = true → b.ok = true := by
    intro hok
    rw [← h_need.ok]
    exact hok
  refine ⟨hok_iff, h_need.hi, ?_, ?_, ?_, ?_⟩
  · intro hwf
    have hwf' := h_need.wf hwf
    simp only [Wf, hc, hsh]
    refine ⟨?_, ?_⟩
    · have := hwf'.1
      omega
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hge]
      exact hwf'.2
  · intro hwf _
    have hst := h_need.streamEq hwf
    have hlen : n.toNat ≤ (toBits bMid.bits.toNat bMid.count.toNat).length := by
      simp
      exact hge
    refine ⟨h_need.ok, ?_, ?_⟩
    · rw [mask_toNat _ n hn, toBits_mod, ← hst, toBits_take _ n.toNat _ hge]
      simp only [stream]
      rw [List.take_append_of_le_length hlen]
    · rw [← hst]
      simp only [stream, hc, hsh, toBits_drop _ _ _ hge]
      rw [List.drop_append_of_le_length hlen]
  · intro hwf hshort
    exfalso
    rw [← h_need.streamEq hwf, length_stream] at hshort
    omega
  · intro _ hdirect
    obtain ⟨hlo, heq⟩ := h_need.direct hdirect
    refine ⟨hlo, ?_⟩
    rw [hc, heq]

set_option mp.autoProve false in
-- Reads `n` bits, lowest bit first, or clears `b.ok` and gives zero when fewer remain.
public mp def take (c : &mut Reader UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32 ensures
  result < 2 ^ n ∧ Took c_data c b n result c' b' : UInt64 := do
  need (&mut c) (&mut b) n
  if b.count < n then
    b.ok := false
    return 0
  let v := b.bits &&& ((1 <<< n) -% 1)
  b.bits := b.bits >>> n
  b.count := b.count - n
  v

mp prove take by
  mp_vcgen
  all_goals
    try
      simp only [take.Pre, take.Post, need.Pre, need.Post, Window.start_lo, Window.start_hi,
        Slice.toList_toVector, and_self, ↓reduceIte] at *
  all_goals mp_split_hyps
  case post.then =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_then
    have hm : WindowMatch ⟨c_data, x, c, _, _, _⟩ :=
      { bytesEq := ‹_›
        startLoEq := ‹_›
        startHiEq := ‹_›
        endLoEq := ‹_›
        endHiEq := ‹_› }
    have h_need' : Needed c_data c b n.toNat ‹Window c.lo c.hi› _ := h_need.repack hm
    exact ⟨by simp [Nat.two_pow_pos], took_short ⟨h_pre, h_need', h_then⟩⟩
  case post.else =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
    have hm : WindowMatch ⟨c_data, x, c, _, _, _⟩ :=
      { bytesEq := ‹_›
        startLoEq := ‹_›
        startHiEq := ‹_›
        endLoEq := ‹_›
        endHiEq := ‹_› }
    have h_need' : Needed c_data c b n.toNat ‹Window c.lo c.hi› _ := h_need.repack hm
    exact ⟨mask_lt _ _ h_pre, took_ok ⟨h_pre, h_need', Nat.le_of_not_lt h_else⟩⟩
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
  mp_case obligation =>
    simp_all [Scalar.toNat_u64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] <;> omega

set_option mp.autoProve false in
-- Drops the buffered bits up to the next byte boundary.
public mp def align (b : &mut BitBuf) ensures Aligned b b' : Unit := do
  let n := b.count % 8
  b.bits := b.bits >>> n
  b.count := b.count - n

mp prove align by
  mp_vcgen
  case post =>
    simp only [align.Post]
    have hn : (b.count % 8).toNat = b.count.toNat % 8 := by simp [UInt64.toNat_mod]
    have hle : b.count.toNat % 8 ≤ b.count.toNat := Nat.mod_le _ _
    have hc : (b.count - b.count % 8).toNat = b.count.toNat - b.count.toNat % 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hn]
    have hsh : (b.bits >>> (b.count % 8)).toNat = b.bits.toNat / 2 ^ (b.count.toNat % 8) := by
      rw [UInt64.toNat_shiftRight, hn, Nat.mod_eq_of_lt (by omega : b.count.toNat % 8 < 64),
        Nat.shiftRight_eq_div_pow]
    have hmod8 : (b.count - b.count % 8).toNat % 8 = 0 := by
      rw [hc]
      omega
    refine ⟨rfl, hc, hmod8, fun hwf => ?_, fun _hwf => ?_⟩
    · simp only [Wf]
      refine ⟨?_, ?_⟩
      · have := hwf.1
        omega
      · rw [hc, hsh, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          show b.count.toNat - b.count.toNat % 8 + b.count.toNat % 8 = b.count.toNat by omega]
        exact hwf.2
    · rw [hc, hsh]
      exact toBits_drop _ _ _ hle
  mp_case obligation =>
    have := Nat.mod_lt b.count.toNat (by omega : 0 < 8)
    simp [Scalar.toNat_u64, UInt64.toNat_mod, UInt64.reduceToNat] at * <;> omega

end BitBuf

/-- The bits a bit writer holds until they fill a byte. This is data with one ghost field. -/
public structure BitOut where
  /-- the bits, the first one written lowest -/
  bits : UInt64
  /-- how many bits `bits` holds -/
  count : UInt64
  /-- fewer than a byte's worth -/
  small : count.toNat < 8
  deriving Data

namespace BitOut

/-- The number held by a list of bytes, the first byte least significant, which is how a bit
writer's bytes hold the bits written through it. -/
@[expose]
public def leValue : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * leValue rest

/-- A byte written after `bytes` adds its value at their end. -/
public theorem leValue_append (bytes : List UInt8) (b : UInt8) :
    leValue (bytes ++ [b]) = leValue bytes + 2 ^ (8 * bytes.length) * b.toNat := by
  induction bytes with
  | nil => simp [leValue]
  | cons a rest
    ih =>
    simp only [List.cons_append, leValue, ih, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.pow_add, Nat.add_assoc]
    rw [show 2 ^ 8 = 256 by rfl, ← Nat.mul_assoc, Nat.mul_comm 256 (2 ^ (8 * rest.length))]

/-- The bits a write puts after the bits held, as `put` computes them before writing out bytes:
the bits held, then the low `n` bits of `v` above them. -/
public theorem toNat_putBits (b c v n : UInt64) (hb : b.toNat < 2 ^ c.toNat) (hc : c.toNat < 8)
    (hn : n.toNat ≤ 32) :
    (b ||| (v &&& (1 <<< n) - 1) <<< c).toNat =
      b.toNat + 2 ^ c.toNat * (v.toNat % 2 ^ n.toNat) := by
  -- the mask keeps the low `n` bits, the shift does not overflow, and the two parts do not overlap
  have hmask := toNat_and_mask v n hn
  have hlt : v.toNat % 2 ^ n.toNat < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hn)
  have hshift : ((v &&& (1 <<< n) - 1) <<< c).toNat = (v.toNat % 2 ^ n.toNat) * 2 ^ c.toNat := by
    rw [UInt64.toNat_shiftLeft, hmask, Nat.mod_eq_of_lt (by omega : c.toNat < 64), Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    have : 2 ^ c.toNat ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      (v.toNat % 2 ^ n.toNat) * 2 ^ c.toNat < 2 ^ 32 * 2 ^ 8 :=
        Nat.mul_lt_mul_of_lt_of_le hlt this (Nat.two_pow_pos _)
      _ ≤ 2 ^ 64 := by decide
  rw [UInt64.toNat_or, hshift, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  omega

/-- A byte taken from the bottom of a number at place `p` keeps the number's value. -/
public theorem split_byte (p x : Nat) : p * (x % 256) + p * 256 * (x / 256) = p * x := by
  rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

/-- Bits held below their count, followed by `n` bits, are below the count of both. -/
public theorem lt_two_pow_add {b c m n : Nat} (hb : b < 2 ^ c) (hm : m < 2 ^ n) :
    b + 2 ^ c * m < 2 ^ (c + n) := by
  rw [Nat.pow_add]
  have : 2 ^ c * (m + 1) ≤ 2 ^ c * 2 ^ n := Nat.mul_le_mul_left _ hm
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- Loop invariant of `BitOut.put` after `steps` byte-flushing iterations. This is proof-only
evidence. -/
private structure PutInv (w_data : Slice UInt8) (w_data' : Arr UInt8 w_data.len)
    (w : Window 0 w_data.len) (w' : Window w.lo w.hi) (w_ok w_ok' : Bool) (o : BitOut)
    (v n bits' count' : UInt64) (steps : Nat) : Prop where
  /-- either fewer than 8 bits remain or `steps` bytes have been emitted -/
  stopOrStep : count'.toNat < 8 ∨ (o.count.toNat + n.toNat - count'.toNat) / 8 = steps
  /-- the remaining bit count never exceeds the initial total -/
  countLe : count'.toNat ≤ o.count.toNat + n.toNat
  /-- the number of flushed bits is a multiple of 8 -/
  flushedMod8 : (o.count.toNat + n.toNat - count'.toNat) % 8 = 0
  /-- remaining bits fit in `count'` bits when input bits fit in `o.count` -/
  bitsLt : o.bits.toNat < 2 ^ o.count.toNat → bits'.toNat < 2 ^ count'.toNat
  /-- when the writer stays healthy, the emitted bytes and remaining bits equal the input bits -/
  bytesEq :
    o.bits.toNat < 2 ^ o.count.toNat →
      w_ok' →
      w_ok ∧
        ∃ bytes : List UInt8,
          written (w_data'.toList.map UInt8.toNat) w'.lo =
              written (w_data.toList.map UInt8.toNat) w.lo ++ bytes.map UInt8.toNat ∧
            8 * bytes.length + count'.toNat = o.count.toNat + n.toNat ∧
            leValue bytes + 2 ^ (8 * bytes.length) * bits'.toNat =
              o.bits.toNat + 2 ^ o.count.toNat * (v.toNat % 2 ^ n.toNat)
  /-- when enough room existed initially, the writer stays healthy and tracks bytes emitted -/
  roomOk :
    w_ok →
      w.lo + (o.count.toNat + n.toNat) / 8 ≤ w.hi →
      w_ok' ∧ 8 * (w'.lo - w.lo) + count'.toNat = o.count.toNat + n.toNat ∧ w.lo ≤ w'.lo
  /-- the writer window end is unchanged -/
  hiEq : w'.hi = w.hi

/-- State carried across one byte-flushing iteration of `BitOut.put`. This is data. -/
private structure PutStepState where
  /-- initial backing slice of the writer -/
  w_data : Slice UInt8
  /-- backing array before this byte write -/
  w_data' : Arr UInt8 w_data.len
  /-- backing array after this byte write -/
  w_data'' : Arr UInt8 w_data.len
  /-- initial writer window -/
  w : Window 0 w_data.len
  /-- writer window before this byte write -/
  w' : Window w.lo w.hi
  /-- writer window after this byte write -/
  w'' : Window w.lo w.hi
  /-- initial writer health flag -/
  w_ok : Bool
  /-- writer health flag before this byte write -/
  w_ok' : Bool
  /-- writer health flag after this byte write -/
  w_ok'' : Bool
  /-- initial bit buffer -/
  o : BitOut
  /-- input word being written -/
  v : UInt64
  /-- number of bits being written -/
  n : UInt64
  /-- buffered bits before this byte write -/
  bits' : UInt64
  /-- buffered bit count before this byte write -/
  count' : UInt64
  /-- number of bytes already emitted -/
  steps : Nat

/-- Evidence for one byte-flushing iteration of `BitOut.put`. This is proof-only evidence. -/
private structure PutStepHyps (s : PutStepState) : Prop where
  /-- loop invariant before emitting the byte -/
  inv : PutInv s.w_data s.w_data' s.w s.w' s.w_ok s.w_ok' s.o s.v s.n s.bits' s.count' s.steps
  /-- at least 8 bits are held -/
  geEight : 8 ≤ s.count'.toNat
  /-- healthy write appends the low byte of `s.bits'` -/
  putOk :
    s.w_ok'' = true →
      s.w_ok' = true ∧
        written (s.w_data''.toList.map UInt8.toNat) s.w''.lo =
          written (s.w_data'.toList.map UInt8.toNat) s.w'.lo ++ [(s.bits' % 256).toUInt8.toNat]
  /-- write with room keeps healthy and advances `lo` by one -/
  putRoom : s.w_ok' = true → s.w'.lo < s.w'.hi → s.w_ok'' = true ∧ s.w''.lo = s.w'.lo + 1
  /-- the writer window end is unchanged -/
  endEq : s.w''.hi = s.w'.hi

/-- Emitting one byte from `(s.bits', s.count')` advances `PutInv` by one step. -/
private theorem put_step {s : PutStepState} (hs : PutStepHyps s) :
    PutInv s.w_data s.w_data'' s.w s.w'' s.w_ok s.w_ok'' s.o s.v s.n (s.bits' >>> 8) (s.count' - 8)
      (s.steps + 1) := by
  have hinv := hs.inv
  have h8 := hs.geEight
  have hc8 : (s.count' - 8).toNat = s.count'.toNat - 8 := by
    apply UInt64.toNat_sub_of_le
    rw [UInt64.le_iff_toNat_le]
    simpa using h8
  have hsh : (s.bits' >>> 8).toNat = s.bits'.toNat / 256 := by
    rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  have hbyte : (s.bits' % 256).toUInt8.toNat = s.bits'.toNat % 256 := by simp [UInt64.toNat_toUInt8]
  have hstop := hinv.stopOrStep
  have hle := hinv.countLe
  have hmod := hinv.flushedMod8
  have hend := hinv.hiEq
  have hhi := hs.endEq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [hc8]
    omega
  · rw [hc8]
    omega
  · rw [hc8]
    omega
  · intro hsmall
    rw [hc8, hsh, Nat.div_lt_iff_lt_mul (by decide), show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add,
      show s.count'.toNat - 8 + 8 = s.count'.toNat by omega]
    exact hinv.bitsLt hsmall
  · intro hsmall hb'
    obtain ⟨hok', hwr⟩ := hs.putOk hb'
    obtain ⟨hok, bytes, hrest⟩ := hinv.bytesEq hsmall hok'
    obtain ⟨hw1, hlen1, hval1⟩ := hrest
    refine ⟨hok, bytes ++ [(s.bits' % 256).toUInt8], ?_, ?_, ?_⟩
    · rw [hwr, hw1]
      simp
    · rw [hc8]
      simp
      omega
    · rw [hsh, leValue_append, ← hval1, hbyte, List.length_append, List.length_singleton,
        Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.add_assoc, split_byte]
  · intro hok hroom
    obtain ⟨hok', hpos, hlo⟩ := hinv.roomOk hok hroom
    obtain ⟨hb', hnext⟩ := hs.putRoom hok' (by omega)
    rw [hc8]
    exact ⟨hb', by omega, by omega⟩

set_option mp.autoProve false in
-- Appends the low `n` bits of `v` to the bits `o` holds and writes out each byte they complete.
-- The bits held stay below their count, and the bytes written and the bits held after it are the
-- bits held before it followed by the `n` bits, read as one number.
public mp def put (w : &mut StickyWriter UInt8) (o : &mut BitOut) (v : UInt64) (n : UInt64) requires
  n ≤ 32 ensures
  o'.count.toNat = (o.count.toNat + n) % 8 ∧
    (o.bits.toNat < 2 ^ o.count.toNat →
      o'.bits.toNat < 2 ^ o'.count.toNat ∧
        (w'.ok →
          w.ok ∧
            ∃ bytes : List UInt8,
              w'.written = w.written ++ bytes.map UInt8.toNat ∧
                bytes.length = (o.count.toNat + n) / 8 ∧
                leValue bytes + 2 ^ (8 * bytes.length) * o'.bits.toNat =
                  o.bits.toNat + 2 ^ o.count.toNat * (v % 2 ^ n))) ∧
    (w.ok →
      w.pos + (o.count.toNat + n) / 8 ≤ w.end → w'.ok ∧ w'.pos = w.pos + (o.count.toNat + n) / 8) ∧
    w'.end = w.end :
  Unit := do
  let mut bits := o.bits ||| ((v &&& ((1 <<< n) -% 1)) <<< o.count)
  let mut count := o.count + n
  for _ in 0...<5
      invariant pref _ => PutInv w_data w_data' w w' w_ok w_ok' o v n bits' count' pref.length do
    if count < 8 then
      break
    w.put (bits % 256).toUInt8
    bits := bits >>> 8
    count := count - 8
  if count < 8 then
    o := ⟨bits, count⟩

/-- Initial `PutInv` at loop entry before any byte has been emitted. -/
private theorem put_entry {w_data : Slice UInt8} {w : Window 0 w_data.len} {w_ok : Bool}
    {o : BitOut} {v n : UInt64} (hn : n.toNat ≤ 32) :
    PutInv w_data w_data.toVector w w.start w_ok w_ok o v n
      (o.bits ||| (v &&& ((1 <<< n) - 1)) <<< o.count) (o.count + n) 0 := by
  have hsum : (o.count + n).toNat = o.count.toNat + n.toNat := by
    rw [UInt64.toNat_add]
    have := o.small
    omega
  have hsmall := o.small
  have hstartLo : w.start.lo = w.lo := Window.start_lo w
  refine
    { stopOrStep := by omega
      countLe := by omega
      flushedMod8 := by omega
      bitsLt := ?_
      bytesEq := ?_
      roomOk := fun hok _ => ⟨hok, by omega, by omega⟩
      hiEq := Window.start_hi w }
  · intro hb
    rw [toNat_putBits o.bits o.count v n hb hsmall hn, hsum]
    exact lt_two_pow_add hb (Nat.mod_lt _ (Nat.two_pow_pos _))
  · intro hb hok
    refine ⟨hok, [], by simp, by simp [hsum], ?_⟩
    rw [toNat_putBits o.bits o.count v n hb hsmall hn]
    simp [leValue]

/-- Final loop state of `BitOut.put` when fewer than 8 bits remain. This is data. -/
private structure PutExitState where
  /-- initial backing slice of the writer -/
  w_data : Slice UInt8
  /-- final backing array of the writer -/
  w_data' : Arr UInt8 w_data.len
  /-- initial writer window -/
  w : Window 0 w_data.len
  /-- final writer window -/
  w' : Window w.lo w.hi
  /-- initial writer health flag -/
  w_ok : Bool
  /-- final writer health flag -/
  w_ok' : Bool
  /-- initial bit buffer -/
  o : BitOut
  /-- input word being written -/
  v : UInt64
  /-- number of bits being written -/
  n : UInt64
  /-- remaining buffered bits -/
  bits' : UInt64
  /-- remaining buffered bit count -/
  count' : UInt64
  /-- loop iteration count -/
  steps : Nat

/-- Derive `put`'s postcondition once fewer than 8 bits remain in `PutInv`. -/
private theorem put_exit_then {s : PutExitState}
    (hinv : PutInv s.w_data s.w_data' s.w s.w' s.w_ok s.w_ok' s.o s.v s.n s.bits' s.count' s.steps)
    (hlt8 : s.count'.toNat < 8) :
    put.Post s.w_data s.w s.w_ok s.o s.v s.n () s.w_data' s.w' s.w_ok'
      ⟨s.bits', s.count', hlt8⟩ := by
  have hle := hinv.countLe
  have hmod := hinv.flushedMod8
  simp only [put.Post, Window.pos, Window.end]
  refine ⟨by omega, fun hb => ⟨hinv.bitsLt hb, fun hok => ?_⟩, fun hok hroom => ?_, hinv.hiEq⟩
  · obtain ⟨hok0, bytes, hrest⟩ := hinv.bytesEq hb hok
    obtain ⟨hw, hbl, hval⟩ := hrest
    exact ⟨hok0, bytes, hw, by omega, hval⟩
  · obtain ⟨hok', hpos, hlo⟩ := hinv.roomOk hok hroom
    exact ⟨hok', by omega⟩

/-- Five iterations cannot finish with `8 ≤ count'` because `o.count < 8` and `n ≤ 32`. -/
private theorem put_exit_else {s : PutExitState}
    (hinv : PutInv s.w_data s.w_data' s.w s.w' s.w_ok s.w_ok' s.o s.v s.n s.bits' s.count' 5)
    (hn : s.n.toNat ≤ 32) (hge : ¬s.count' < 8) : False := by
  have hstop := hinv.stopOrStep
  have hle := hinv.countLe
  have hnot : ¬s.count'.toNat < 8 := fun h => hge (UInt64.lt_iff_toNat_lt.mpr h)
  have hsmall := s.o.small
  omega

mp prove put by
  mp_vcgen
  all_goals
    try
      simp only [Writer.stickyPut.Post, Writer.stickyPut.Pre, put.Pre, Nat.zero_add, Nat.add_zero,
        Nat.sub_zero, Slice.toList_ofVector, and_self, ↓reduceIte, Window.start_lo, Window.start_hi,
        Window.pos, Window.end, decide_eq_true_eq, Nat.not_lt, Scalar.toNat_u64,
        Slice.toList_toVector, List.length_nil] at *
  all_goals
    try (
        mp_split_hyps
        subst_vars
        grind [sizeMax])
  -- nothing is written yet, and the bits are those held followed by the `n` new ones
  case loop_entry => exact put_entry h_pre
  -- a byte written out moves eight bits from those held to the bytes
  case loop_step.else =>
    obtain ⟨hput, hputRoom, hputEnd⟩ := h_stickyPut.1
    mp_split_hyps
    have e1 : x.toList = w_data'.toList := ‹_›
    have e2 : a.toList = _ := ‹a.toList = _›
    have e3 := ‹(_ : Window 0 x.toList.length).lo = w'.lo›
    have e4 := ‹(_ : Window 0 x.toList.length).hi = w'.hi›
    have h8 : 8 ≤ count'.toNat := by simpa using ‹UInt64.toNat 8 ≤ count'.toNat›
    have hhi := hinv.hiEq
    rw [List.length_append, List.length_singleton]
    refine
      put_step (s :=
        ⟨w_data, w_data', _, ‹Window 0 w_data.len›, w', _, w_ok, w_ok', _, o, v, n, bits', count',
          pref.length⟩)
        ⟨hinv, h8, fun hb' => ?_, fun hok hlt => ?_, ?_⟩
    · dsimp only at hb' ⊢
      obtain ⟨hok', hwr⟩ := hput hb'
      refine ⟨hok', ?_⟩
      rw [e2, show w.lo = _ from ‹w.lo = _›, hwr, e1, e3]
      try simp
    · dsimp only at hok hlt ⊢
      obtain ⟨hb', hnext⟩ := hputRoom hok (by omega)
      exact ⟨hb', by omega⟩
    · dsimp only
      omega
  -- early break keeps `PutInv` unchanged
  case
    loop_step.then =>
    have hlt8 : count'.toNat < 8 := by simpa [UInt64.lt_iff_toNat_lt] using ‹count' < 8›
    exact
      ⟨Or.inl hlt8, hinv.countLe, hinv.flushedMod8, hinv.bitsLt, hinv.bytesEq, hinv.roomOk,
        hinv.hiEq⟩
  -- the loop ends with fewer than eight bits held, so the last test does not fail
  case loop_exit.else =>
    simp only [Millipede.length_range_usize] at hinv
    exact
      False.elim
        (put_exit_else (s := ⟨w_data, w_data', w, w', w_ok, w_ok', o, v, n, bits', count', 5⟩) hinv
          h_pre ‹¬count' < 8›)
  -- after the loop, fewer than 8 bits remain and `o` is updated
  case
    loop_exit.then =>
    have hlt8 : count'.toNat < 8 := by simpa [UInt64.lt_iff_toNat_lt] using ‹count' < 8›
    exact
      put_exit_then (s := ⟨w_data, w_data', w, w', w_ok, w_ok', o, v, n, bits', count', _⟩) hinv
        hlt8

/-- Postcondition of `BitOut.flush`: any buffered bits are padded to a byte and written, `o'` is
emptied, and the writer tracks the emitted byte count and end. -/
public abbrev FlushPost (w_data : Slice UInt8) (w_data' : Arr UInt8 w_data.len)
    (w : Window 0 w_data.len) (w' : Window w.lo w.hi) (w_ok w_ok' : Bool) (o o' : BitOut) :
    Prop :=
  (o.bits.toNat < 2 ^ o.count.toNat →
      (w_ok' →
        w_ok ∧
          ∃ bytes : List UInt8,
            written (w_data'.toList.map UInt8.toNat) w'.lo =
                written (w_data.toList.map UInt8.toNat) w.lo ++ bytes.map UInt8.toNat ∧
              bytes.length = (o.count.toNat + 7) / 8 ∧ leValue bytes = o.bits.toNat)) ∧
    o'.bits.toNat = 0 ∧
    o'.count.toNat = 0 ∧
    (w_ok →
      w.lo + (o.count.toNat + 7) / 8 ≤ w.hi → w_ok' ∧ w'.lo = w.lo + (o.count.toNat + 7) / 8) ∧
    w'.hi = w.hi

set_option mp.autoProve false in
-- Pads the bits `o` holds with zeros to a byte and writes it, when it holds any, and empties `o`.
public mp def flush (w : &mut StickyWriter UInt8) (o : &mut BitOut) ensures
  FlushPost w_data w_data' w w' w_ok w_ok' o o' : Unit := do
  if o.count > 0 then
    w.put (o.bits % 256).toUInt8
  o := ⟨0, 0⟩

mp prove flush by
  mp_vcgen
  all_goals
    try
      simp only [Writer.stickyPut.Post, Writer.stickyPut.Pre, flush.Post, FlushPost, flush.Pre,
        Nat.zero_add, Nat.add_zero, Nat.sub_zero, Slice.toList_ofVector, and_self, ↓reduceIte,
        Window.start_lo, Window.start_hi, Window.pos, Window.end, decide_eq_true_eq, Nat.not_lt,
        Scalar.toNat_u64, Slice.toList_toVector, UInt64.reduceToNat] at *
  all_goals
    try (
        mp_split_hyps
        subst_vars
        simp_all
        done)
  all_goals
    try (
        mp_split_hyps
        subst_vars
        grind [sizeMax])
  -- one byte holds the bits, which are fewer than eight
  case post.then =>
    obtain ⟨hput, hroomput, _⟩ := h_stickyPut.1
    mp_split_hyps
    have := o.small
    have hpos : 0 < o.count.toNat := UInt64.lt_iff_toNat_lt.mp ‹0 < o.count›
    have ea : a.toList = _ := ‹a.toList = _›
    have ex : x.toList = w_data.toList := ‹_›
    have ewlo : w.lo = _ := ‹w.lo = _›
    have e4 := ‹(_ : Window 0 x.toList.length).lo = _›
    refine ⟨fun hb hok => ?_, trivial, trivial, fun hok hroom => ?_, by omega⟩
    · obtain ⟨hok', hw⟩ := hput hok
      refine ⟨hok', [(o.bits % 256).toUInt8], ?_, ?_, ?_⟩
      · rw [ea, ewlo, hw, ex, e4]
        simp
      · simp
        omega
      · have : o.bits.toNat < 256 :=
          Nat.lt_of_lt_of_le hb
            (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ o.count.toNat ≤ 2 ^ 8)
        simp [leValue, UInt64.toNat_toUInt8]
        omega
    · obtain ⟨hok', hnext⟩ := hroomput ‹_› (by omega)
      exact ⟨hok', by omega⟩
  -- with no bits held, nothing is written
  case post.else =>
    mp_split_hyps
    have h0 : o.count.toNat = 0 := by
      have : ¬0 < o.count.toNat := fun h => ‹¬0 < o.count› (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    refine
      ⟨fun hb hok => ⟨hok, [], by simp, ?_, ?_⟩, trivial, trivial, fun hok _ => ⟨hok, by simp [h0]⟩,
        trivial⟩
    · simp
      omega
    · simp only [h0, Nat.pow_zero] at hb
      simp [leValue]
      omega

/-! ## Composable `BitOut` `BitAppends` monoid -/

/-- The bits of bytes given as natural numbers, each byte's lowest bit first. -/
@[expose]
public def bitsOfNats (bytes : List Nat) : List Bool :=
  bytes.flatMap fun b => BitBuf.toBits b 8

/-- `bitsOfNats` distributes over list concatenation. -/
public theorem bitsOfNats_append (a b : List Nat) :
    bitsOfNats (a ++ b) = bitsOfNats a ++ bitsOfNats b := by
  simp [bitsOfNats]

/-- Mapping `UInt8.toNat` and applying `bitsOfNats` agrees with `BitBuf.bytesBits`. -/
public theorem bitsOfNats_map (bytes : List UInt8) :
    bitsOfNats (bytes.map UInt8.toNat) = BitBuf.bytesBits bytes := by
  unfold bitsOfNats BitBuf.bytesBits
  rw [List.flatMap_map]

/-- Bytes followed by bits held above them, as one number, have the bytes' bits followed by the
bits held. Proved by structural induction on `bytes` using `BitBuf.toBits_add_mul`. -/
public theorem toBits_leValue (b' c' : Nat) :
    ∀ bytes : List UInt8,
      BitBuf.toBits (leValue bytes + 2 ^ (8 * bytes.length) * b') (8 * bytes.length + c') =
        BitBuf.bytesBits bytes ++ BitBuf.toBits b' c' := by
  intro bytes
  induction bytes with
  | nil => simp [leValue, BitBuf.bytesBits]
  | cons a rest ih =>
    have ha := a.toNat_lt
    have hsplit :
      leValue (a :: rest) + 2 ^ (8 * (rest.length + 1)) * b' =
        a.toNat + 2 ^ 8 * (leValue rest + 2 ^ (8 * rest.length) * b') := by
      simp only [leValue, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_assoc]
      rw [show (2 : Nat) ^ 8 = 256 by rfl]
      rw [Nat.mul_left_comm 256 (2 ^ (8 * rest.length))]
      omega
    rw [List.length_cons, hsplit,
      show 8 * (rest.length + 1) + c' = 8 + (8 * rest.length + c') by omega,
      BitBuf.toBits_add_mul _ (by omega), ih]
    simp [BitBuf.bytesBits]

/-- A view of a bit writer as plain numbers and lists: the sticky writer's flag, the bytes it has
written, its write position, and the pending bits held by `BitOut` and their count. This is data. -/
public structure BitState where
  /-- The sticky writer's health flag. -/
  ok : Bool
  /-- The bytes written so far as natural numbers. -/
  out : List Nat
  /-- The position of the next byte to write. -/
  pos : Nat
  /-- The pending bits held in `BitOut`, least significant bit first. -/
  bits : Nat
  /-- How many pending bits are held. -/
  count : Nat

/-- The bits written through a bit writer: the bytes' bits followed by the pending bits held. -/
@[expose]
public def BitState.stream (s : BitState) : List Bool :=
  bitsOfNats s.out ++ BitBuf.toBits s.bits s.count

/-- Composable transition relation for a sequence of `BitOut` writes through a sticky writer whose
capacity limit is `wend`: when pending bits fit their count before, they do after, and while the
writer stays ok the output stream appends `bits`, the pending bit count advances modulo 8, and a
writer with enough room for all completed bytes stays ok and advances `pos`. -/
@[expose]
public def BitAppends (s : BitState) (wend : Nat) (bits : List Bool) (s' : BitState) : Prop :=
  (s.bits < 2 ^ s.count →
      s'.bits < 2 ^ s'.count ∧
        (s'.ok → s.ok ∧ ∃ more, s'.out = s.out ++ more ∧ s'.stream = s.stream ++ bits)) ∧
    s'.count = (s.count + bits.length) % 8 ∧
    (s.ok →
      s.pos + (s.count + bits.length) / 8 ≤ wend →
      s'.ok ∧ s'.pos = s.pos + (s.count + bits.length) / 8)

/-- Zero-bit identity law of the `BitAppends` monoid for a state with fewer than 8 pending bits. -/
public theorem BitAppends.refl {s : BitState} {wend : Nat} (hc : s.count < 8) :
    BitAppends s wend [] s := by
  refine
    ⟨fun hs => ⟨hs, fun hok => ⟨hok, [], by simp, by simp⟩⟩, by
      simp
      omega, fun hok _ =>
      ⟨hok, by
        simp
        omega⟩⟩

/-- Restate the endpoints and capacity limit of a `BitAppends` transition across equalities. -/
public theorem BitAppends.congr {s t s' t' wend wend' bits} (h : BitAppends s wend bits s')
    (hs : s = t) (hwend : wend = wend') (hs' : s' = t') : BitAppends t wend' bits t' := by
  subst hs
  subst hwend
  subst hs'
  exact h

/-- Extract `s'.ok = true` and the advanced byte position when the appended bits fit below `wend`.
-/
public theorem BitAppends.room {s s' : BitState} {wend : Nat} {bits : List Bool}
    (ha : BitAppends s wend bits s') (hok : s.ok = true)
    (hle : s.pos + (s.count + bits.length) / 8 ≤ wend) :
    s'.ok = true ∧ s'.pos = s.pos + (s.count + bits.length) / 8 :=
  ha.2.2 hok hle

/-- Sequential composition law of the `BitAppends` monoid. Proved by chaining byte appends, bit
counts modulo 8, and completed-byte room bounds. -/
public theorem BitAppends.trans {s s₁ s₂ : BitState} {wend : Nat} {b₁ b₂ : List Bool}
    (h₁ : BitAppends s wend b₁ s₁) (h₂ : BitAppends s₁ wend b₂ s₂) :
    BitAppends s wend (b₁ ++ b₂) s₂ := by
  obtain ⟨e₁, c₁, r₁⟩ := h₁
  obtain ⟨e₂, c₂, r₂⟩ := h₂
  refine ⟨fun hs => ?_, ?_, fun hok hroom => ?_⟩
  · obtain ⟨hs₁, a₁⟩ := e₁ hs
    obtain ⟨hs₂, a₂⟩ := e₂ hs₁
    refine ⟨hs₂, fun hok₂ => ?_⟩
    obtain ⟨hok₁, more₂, hpair₂⟩ := a₂ hok₂
    obtain ⟨hok, more₁, hpair₁⟩ := a₁ hok₁
    exact
      ⟨hok, more₁ ++ more₂, by rw [hpair₂.1, hpair₁.1, List.append_assoc], by
        rw [hpair₂.2, hpair₁.2, List.append_assoc]⟩
  · rw [c₂, c₁, List.length_append]
    omega
  · simp only [List.length_append] at hroom ⊢
    obtain ⟨hok₁, hpos₁⟩ := r₁ hok (by omega)
    obtain ⟨hok₂, hpos₂⟩ :=
      r₂ hok₁
        (by
          rw [c₁, hpos₁]
          omega)
    exact
      ⟨hok₂, by
        rw [hpos₂, hpos₁, c₁]
        omega⟩

/-- Lift the abstract postcondition of `BitOut.put` of the low `n` bits of `v` into `BitAppends`.
Proved using `toBits_leValue`, `BitBuf.toBits_add_mul`, and `BitBuf.toBits_mod`. -/
public theorem BitAppends.put {s s' : BitState} {wend v n : Nat}
    (hcount : s'.count = (s.count + n) % 8)
    (hval :
      s.bits < 2 ^ s.count →
        s'.bits < 2 ^ s'.count ∧
          (s'.ok →
            s.ok ∧
              ∃ bytes : List UInt8,
                s'.out = s.out ++ bytes.map UInt8.toNat ∧
                  bytes.length = (s.count + n) / 8 ∧
                  leValue bytes + 2 ^ (8 * bytes.length) * s'.bits =
                    s.bits + 2 ^ s.count * (v % 2 ^ n)))
    (hroom : s.ok → s.pos + (s.count + n) / 8 ≤ wend → s'.ok ∧ s'.pos = s.pos + (s.count + n) / 8) :
    BitAppends s wend (BitBuf.toBits v n) s' := by
  refine ⟨fun hs => ?_, by simpa using hcount, by simpa using hroom⟩
  obtain ⟨hs', hw⟩ := hval hs
  refine ⟨hs', fun hok => ?_⟩
  obtain ⟨hok, bytes, hrest⟩ := hw hok
  obtain ⟨hout, hlen, hv⟩ := hrest
  refine ⟨hok, _, hout, ?_⟩
  unfold BitState.stream
  rw [hout, bitsOfNats_append, bitsOfNats_map, List.append_assoc, ← toBits_leValue,
    show 8 * bytes.length + s'.count = s.count + n by omega, hv, BitBuf.toBits_add_mul _ hs,
    BitBuf.toBits_mod, List.append_assoc]

/-- Flush reset properties: the input bit count is under a byte and the flushed state holds no
pending bits. This is proof-only evidence. -/
public structure FlushReset (s s' : BitState) : Prop where
  /-- The input bit buffer holds fewer than 8 bits. -/
  countLt : s.count < 8
  /-- The flushed bit buffer value is 0. -/
  bitsZero : s'.bits = 0
  /-- The flushed bit buffer count is 0. -/
  countZero : s'.count = 0

/-- Lift the abstract postcondition of `BitOut.flush` into `BitAppends` of the zero padding bits
needed to reach the next byte boundary. -/
public theorem BitAppends.flush {s s' : BitState} {wend : Nat} (hc : FlushReset s s')
    (hval :
      s.bits < 2 ^ s.count →
        (s'.ok →
          s.ok ∧
            ∃ bytes : List UInt8,
              s'.out = s.out ++ bytes.map UInt8.toNat ∧
                bytes.length = (s.count + 7) / 8 ∧ leValue bytes = s.bits))
    (hroom : s.ok → s.pos + (s.count + 7) / 8 ≤ wend → s'.ok ∧ s'.pos = s.pos + (s.count + 7) / 8) :
    BitAppends s wend (List.replicate ((8 - s.count) % 8) false) s' := by
  have hcSmall := hc.countLt
  have hbits := hc.bitsZero
  have hcount := hc.countZero
  have hpad : s.count + (8 - s.count) % 8 = 8 * ((s.count + 7) / 8) := by omega
  refine
    ⟨fun hs => ⟨by simp [hbits, hcount], fun hok => ?_⟩, by
      simp [hcount]
      omega, fun hok hr => ?_⟩
  · obtain ⟨hok, bytes, hrest⟩ := hval hs hok
    obtain ⟨hout, hlen, hv⟩ := hrest
    refine ⟨hok, _, hout, ?_⟩
    have hb := toBits_leValue 0 0 bytes
    simp only [Nat.mul_zero, Nat.add_zero, BitBuf.toBits, List.append_nil] at hb
    unfold BitState.stream
    rw [hout, bitsOfNats_append, bitsOfNats_map, ← hb, hv, hbits, hcount, hlen, ← hpad,
      BitBuf.toBits_add, Nat.div_eq_of_lt hs, BitBuf.toBits_zero]
    simp [BitBuf.toBits]
  · have heq : (s.count + (8 - s.count) % 8) / 8 = (s.count + 7) / 8 := by omega
    simp only [List.length_replicate, heq] at hr ⊢
    exact hroom hok hr

/-- The buffer and windows before and after a `BitOut.put` or `BitOut.flush` call. This is data. -/
public structure BitWriteWin where
  /-- The backing slice passed to the bit writer. -/
  src : Millipede.Slice UInt8
  /-- The write window before the call. -/
  win : Millipede.Window 0 src.toList.length
  /-- The updated output buffer after the call. -/
  dst : Vector UInt8 src.toList.length
  /-- The narrowed write window after the call. -/
  win' : Millipede.Window win.lo win.hi

/-- Lift `BitOut.put.Post` directly into `BitAppends` of `BitBuf.toBits v.toNat n.toNat`. -/
public theorem BitAppends.ofPut (bw : BitWriteWin) {ok ok' : Bool} {o o' : BitOut} {v n : UInt64}
    {u : Unit} (h : BitOut.put.Post bw.src bw.win ok o v n u bw.dst bw.win' ok' o') :
    BitAppends
      ⟨ok, Millipede.written (bw.src.toList.map UInt8.toNat) bw.win.lo, bw.win.lo, o.bits.toNat,
        o.count.toNat⟩
      bw.win.hi (BitBuf.toBits v.toNat n.toNat)
      ⟨ok', Millipede.written (bw.dst.toList.map UInt8.toNat) bw.win'.lo, bw.win'.lo, o'.bits.toNat,
        o'.count.toNat⟩ := by
  obtain ⟨hcount, hval, hrest⟩ := h
  exact BitAppends.put hcount hval hrest.1

/-- Lift `BitOut.flush.Post` directly into `BitAppends` of zero padding to the next byte boundary.
-/
public theorem BitAppends.ofFlush (bw : BitWriteWin) {ok ok' : Bool} {o o' : BitOut} {u : Unit}
    (h : BitOut.flush.Post bw.src bw.win ok o u bw.dst bw.win' ok' o') :
    BitAppends
      ⟨ok, Millipede.written (bw.src.toList.map UInt8.toNat) bw.win.lo, bw.win.lo, o.bits.toNat,
        o.count.toNat⟩
      bw.win.hi (List.replicate ((8 - o.count.toNat) % 8) false)
      ⟨ok', Millipede.written (bw.dst.toList.map UInt8.toNat) bw.win'.lo, bw.win'.lo, o'.bits.toNat,
        o'.count.toNat⟩ := by
  obtain ⟨hval, hb', hrest⟩ := h
  obtain ⟨hc', hroom, -⟩ := hrest
  exact BitAppends.flush ⟨o.small, hb', hc'⟩ hval hroom

/-- Extract the preserved window upper bound from `BitOut.put.Post`. -/
public theorem put_win_hi {src dst w w' ok ok' o o' v n u}
    (h : put.Post src w ok o v n u dst w' ok' o') : w'.hi = w.hi := by
  obtain ⟨-, -, hrest⟩ := h
  exact hrest.2

/-- Extract the preserved window upper bound from `BitOut.flush.Post`. -/
public theorem flush_win_hi {src dst w w' ok ok' o o' u}
    (h : flush.Post src w ok o u dst w' ok' o') : w'.hi = w.hi := by
  obtain ⟨-, -, hrest⟩ := h
  exact hrest.2.2

/-- Both bit states hold zero pending bits. This is proof-only evidence. -/
public structure EmptyBits (s s' : BitState) : Prop where
  /-- Source bit accumulator is 0. -/
  bits : s.bits = 0
  /-- Source bit count is 0. -/
  count : s.count = 0
  /-- Destination bit accumulator is 0. -/
  bits' : s'.bits = 0
  /-- Destination bit count is 0. -/
  count' : s'.count = 0

/-- Writing whole bytes when no partial byte is held appends `BitBuf.bytesBits bytes`. -/
public theorem BitAppends.ofBytes {s s' : BitState} {wend : Nat} {bytes : List UInt8}
    (hempty : EmptyBits s s') (hout : s'.ok → s.ok ∧ s'.out = s.out ++ bytes.map UInt8.toNat)
    (hroom : s.ok → s.pos + bytes.length ≤ wend → s'.ok ∧ s'.pos = s.pos + bytes.length) :
    BitAppends s wend (BitBuf.bytesBits bytes) s' := by
  have hb := hempty.bits
  have hc := hempty.count
  have hb' := hempty.bits'
  have hc' := hempty.count'
  refine ⟨fun _ => ⟨by simp [hb', hc'], fun hok => ?_⟩, ?_, ?_⟩
  · obtain ⟨hok0, hw⟩ := hout hok
    refine ⟨hok0, bytes.map UInt8.toNat, hw, ?_⟩
    simp only [BitState.stream, hw, bitsOfNats_append, bitsOfNats_map, hb, hc, hb', hc',
      BitBuf.toBits, List.append_nil]
  · simp [hc, hc', BitBuf.length_bytesBits]
  · simpa [hc, BitBuf.length_bytesBits] using hroom

/-- Sticky byte-write postcondition inputs for `BitAppends.ofSticky`. This is proof-only evidence. -/
public structure StickyByteWrite (ok₁ ok₂ : Bool) (d₁ d₂ bytes : List UInt8) (pos₁ pos₂ hi₁ : Nat) :
    Prop where
  /-- When the write succeeds, the prior state succeeded and `bytes` were appended. -/
  onOk :
    ok₂ = true →
      ok₁ = true ∧
        written (d₂.map UInt8.toNat) pos₂ =
          written (d₁.map UInt8.toNat) pos₁ ++ bytes.map UInt8.toNat
  /-- When the prior state succeeded and room remained, the write succeeds and advances `pos`. -/
  onRoom : ok₁ = true → pos₁ + bytes.length ≤ hi₁ → ok₂ = true ∧ pos₂ = pos₁ + bytes.length

/-- Lift a byte-aligned `StickyByteWrite` transition into `BitAppends` of `BitBuf.bytesBits bytes`.
-/
public theorem BitAppends.ofSticky {ok₁ ok₂ d₁ d₂ bytes pos₁ pos₂ hi₁} {o : BitOut}
    (hb : o.bits.toNat = 0) (hc : o.count.toNat = 0)
    (h : StickyByteWrite ok₁ ok₂ d₁ d₂ bytes pos₁ pos₂ hi₁) :
    BitAppends ⟨ok₁, written (d₁.map UInt8.toNat) pos₁, pos₁, o.bits.toNat, o.count.toNat⟩ hi₁
      (BitBuf.bytesBits bytes)
      ⟨ok₂, written (d₂.map UInt8.toNat) pos₂, pos₂, o.bits.toNat, o.count.toNat⟩ :=
  BitAppends.ofBytes ⟨hb, hc, hb, hc⟩ h.onOk h.onRoom

/-- A successful `BitAppends` from an empty byte list produces `BitBuf.bytesBits bytes` followed by
the ending pending bits. -/
public theorem BitAppends.stream_eq {o o' : BitOut} {wend pos : Nat} {bits : List Bool}
    {bytes : List UInt8}
    (h :
      BitAppends ⟨true, [], 0, o.bits.toNat, o.count.toNat⟩ wend bits
        ⟨true, bytes.map UInt8.toNat, pos, o'.bits.toNat, o'.count.toNat⟩)
    (hb : o.bits.toNat < 2 ^ o.count.toNat) :
    o'.bits.toNat < 2 ^ o'.count.toNat ∧
      BitBuf.bytesBits bytes ++ BitBuf.toBits o'.bits.toNat o'.count.toNat =
        BitBuf.toBits o.bits.toNat o.count.toNat ++ bits := by
  obtain ⟨hval, -, -⟩ := h
  obtain ⟨hb', a⟩ := hval hb
  obtain ⟨-, more, hpair⟩ := a rfl
  refine ⟨hb', ?_⟩
  have hst := hpair.2
  simp only [BitState.stream] at hst
  rwa [bitsOfNats_map] at hst

/-- A `BitAppends` ending with zero pending bits has `s₂.bits = 0`. -/
public theorem BitAppends.bits_zero {s₁ s₂ : BitState} {hi : Nat} {bits : List Bool}
    (ha : BitAppends s₁ hi bits s₂) (hs1 : s₁.bits < 2 ^ s₁.count) (hcnt : s₂.count = 0) :
    s₂.bits = 0 := by
  have hlt := (ha.1 hs1).1
  rw [hcnt, Nat.pow_zero] at hlt
  exact Nat.lt_one_iff.mp hlt

end BitOut

end Millipede.Lib

mp unit
