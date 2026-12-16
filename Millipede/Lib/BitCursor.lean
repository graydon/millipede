module

public import Millipede.Lib.Writer

/-!
# Bit cursors

A bit cursor reads a byte slice as a stream of bits, each byte's lowest bit first, as DEFLATE and
most other compressed formats read their input. It is a read cursor over the bytes and a `BitBuf`
of the bits loaded from them and not yet read, and a function that reads bits takes both, as
`(c : &mut Cursor UInt8) (b : &mut BitBuf)`.

- `fill` loads whole bytes until the buffer holds at least 57 bits or the input ends.
- `need` fills when fewer than `n` bits are held, and `peek` gives the next `n` bits without
  reading them, zero beyond the end of the input.
- `skip` reads `n` bits, and `take` reads them and gives their value, the first bit lowest.
- `align` drops the bits up to the next byte boundary.

The cursor fails as a sticky writer does: a read of more bits than the input holds clears the flag
`b.ok`, reads nothing and gives zero, and no function sets the flag again, so a decoder reads a
whole header and tests the flag once.

A bit writer is the other direction: a sticky writer of bytes and a `BitOut` of fewer than eight
bits that do not yet fill a byte. `put` appends bits, the lowest first, and writes out each byte
they complete, and `flush` pads the last bits with zeros to a byte and writes it.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-- The bits a bit cursor has loaded from its bytes and not yet read. This is data. -/
public structure BitBuf where
  /-- the loaded bits, the next one to read lowest -/
  bits : UInt64
  /-- how many bits `bits` holds -/
  count : UInt64
  /-- false once a read has asked for more bits than the input holds -/
  ok : Bool
  deriving Data

namespace BitBuf

/-- The low `n` bits of `v`, least significant bit first. -/
@[expose] public def toBits (v : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => (v % 2 == 1) :: toBits (v / 2) n

/-- The bits of a list of bytes, each byte's lowest bit first. -/
@[expose] public def bytesBits (bytes : List UInt8) : List Bool :=
  bytes.flatMap fun b => toBits b.toNat 8

/-- The bits held by a bit cursor and its unread bytes `bytes`: the buffered bits followed by the
bytes' bits. -/
@[expose] public def stream (bytes : List UInt8) (b : BitBuf) : List Bool :=
  toBits b.bits.toNat b.count.toNat ++ bytesBits bytes

/-- A bit buffer holds at most 64 bits and no bits above its count. This is proof-only evidence. -/
@[expose] public def Wf (b : BitBuf) : Prop :=
  b.count.toNat ≤ 64 ∧ b.bits.toNat < 2 ^ b.count.toNat

/-- What `fill` establishes for a bit cursor. This is proof-only evidence. -/
public structure Filled (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf)
    (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the end of the cursor's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- the buffered and unread bits together are unchanged -/
  streamEq : b.Wf → stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- at least 57 bits are buffered, or the cursor is empty -/
  ready : b.Wf → 56 < b'.count.toNat ∨ c'.lo = c'.hi
  /-- the buffered bit count keeps its remainder modulo 8 -/
  mod8 : b.Wf → b'.count.toNat % 8 = b.count.toNat % 8

/-- What `need` establishes for a bit cursor asking for `n` bits. This is proof-only evidence. -/
public structure Needed (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf)
    (n : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the end of the cursor's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- the buffered and unread bits together are unchanged -/
  streamEq : b.Wf → stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- when at most 57 bits are asked for, either they are buffered or the cursor is empty -/
  ready : b.Wf → n ≤ 57 → n ≤ b'.count.toNat ∨ c'.lo = c'.hi
  /-- when enough bits were already buffered, nothing changes -/
  direct : n ≤ b.count.toNat → c'.lo = c.lo ∧ b' = b

/-- What `peek` establishes when peeking `n` bits. This is proof-only evidence. -/
public structure Peeked (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf)
    (n result : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag is unchanged -/
  ok : b'.ok = b.ok
  /-- the end of the cursor's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- the buffered and unread bits together are unchanged -/
  streamEq : b.Wf → stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- either `n` bits are buffered or the cursor is empty -/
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
  bits : b.Wf → n ≤ b.count.toNat →
    toBits b'.bits.toNat b'.count.toNat = (toBits b.bits.toNat b.count.toNat).drop n

/-- What `take` establishes when taking `n` bits. This is proof-only evidence. -/
public structure Took (c_data : Slice UInt8) (c : Window 0 c_data.len) (b : BitBuf)
    (n result : Nat) (c' : Window c.lo c.hi) (b' : BitBuf) : Prop where
  /-- the flag never rises -/
  okMono : b'.ok = true → b.ok = true
  /-- the end of the cursor's window is unchanged -/
  hi : c'.hi = c.hi
  /-- a well-formed buffer stays well-formed -/
  wf : b.Wf → b'.Wf
  /-- when enough bits remain, `n` bits are read and dropped from the stream -/
  takeOk : b.Wf → n ≤ (stream (Window.rest c_data c) b).length →
    b'.ok = b.ok ∧ toBits result n = (stream (Window.rest c_data c) b).take n ∧
      stream (Window.rest c_data c') b' = (stream (Window.rest c_data c) b).drop n
  /-- when fewer than `n` bits remain, the flag clears, result is zero, and the stream stays -/
  takeShort : b.Wf → (stream (Window.rest c_data c) b).length < n →
    b'.ok = false ∧ result = 0 ∧ c'.lo = c'.hi ∧
      stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b
  /-- when `n` bits were already buffered, the cursor does not move and the count drops by `n` -/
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
  bits : b.Wf →
    toBits b'.bits.toNat b'.count.toNat = (toBits b.bits.toNat b.count.toNat).drop (b.count.toNat % 8)

@[simp] public theorem length_toBits (v n : Nat) : (toBits v n).length = n := by
  induction n generalizing v <;> simp_all [toBits]

@[simp] public theorem length_bytesBits (bytes : List UInt8) :
    (bytesBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    rw [show bytesBits (b :: bs) = toBits b.toNat 8 ++ bytesBits bs from rfl,
      List.length_append, length_toBits, List.length_cons, ih]
    omega

public theorem length_stream (bytes : List UInt8) (b : BitBuf) :
    (stream bytes b).length = b.count.toNat + 8 * bytes.length := by
  simp [stream]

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

public theorem toBits_add (c a : Nat) : ∀ b,
    toBits c (a + b) = toBits c a ++ toBits (c / 2 ^ a) b := by
  induction a generalizing c with
  | zero => intro b; simp [toBits]
  | succ a ih =>
    intro b
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [toBits, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

public theorem toBits_add_mul {b c x : Nat} (n : Nat) (hb : b < 2 ^ c) :
    toBits (b + 2 ^ c * x) (c + n) = toBits b c ++ toBits x n := by
  rw [toBits_add, ← toBits_mod (b + 2 ^ c * x) c, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb,
    Nat.zero_add]

public theorem toBits_drop (x : Nat) : ∀ (k c : Nat), k ≤ c →
    toBits (x / 2 ^ k) (c - k) = (toBits x c).drop k := by
  intro k
  induction k generalizing x with
  | zero => intro c _; simp
  | succ k ih =>
    intro c hk
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_add_right, toBits, List.drop_succ_cons]
    rw [← ih (x / 2) c (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

public theorem toBits_take (x : Nat) : ∀ (n c : Nat), n ≤ c →
    toBits x n = (toBits x c).take n := by
  intro n
  induction n generalizing x with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hn
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [toBits, List.take_succ_cons, ih (x / 2) c (by omega)]

public theorem toBits_zero : ∀ k, toBits 0 k = List.replicate k false := by
  intro k; induction k <;> simp_all [toBits, List.replicate_succ]

public theorem toBits_extend {x c n : Nat} (hx : x < 2 ^ c) (hcn : c ≤ n) :
    toBits x n = toBits x c ++ List.replicate (n - c) false := by
  rw [show n = c + (n - c) by omega, toBits_add, Nat.div_eq_of_lt hx, toBits_zero]
  simp

theorem toBits_take_pad {x m n : Nat} (hx : x < 2 ^ m) :
    toBits x n = (toBits x m ++ List.replicate n false).take n := by
  by_cases h : m ≤ n
  · rw [toBits_extend hx h, List.take_append, List.take_of_length_le (by simp; omega),
      List.take_replicate, length_toBits, Nat.min_eq_left (by omega)]
  · have hle : n ≤ m := by omega
    rw [toBits_take _ n m hle, List.take_append_of_le_length (by simp; exact hle)]

/-- Shifting a byte up by `b.count` and or-ing into a well-formed buffer adds `x * 2 ^ b.count`. -/
theorem pushByte_toNat (b : BitBuf) (hwf : b.Wf) (hc : b.count.toNat ≤ 56) (x : UInt8) :
    (b.bits ||| (x.toUInt64 <<< b.count)).toNat = b.bits.toNat + 2 ^ b.count.toNat * x.toNat := by
  have hx := x.toNat_lt
  have hpow : 2 ^ b.count.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc
  have hsh : (x.toUInt64 <<< b.count).toNat = x.toNat * 2 ^ b.count.toNat := by
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by omega : b.count.toNat < 64),
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_lt_of_le hx hpow (Nat.two_pow_pos _); omega)
  rw [UInt64.toNat_or, hsh, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hwf.2]
  omega

/-- Advancing a cursor by one byte peels the first byte from `Window.rest`. -/
theorem rest_advance_one {d : Slice UInt8} {lo hi : usize} {c' c'' : Window lo hi}
    (hhi : c'.hi ≤ d.toList.length) (hlo : c'.lo < c'.hi)
    (h1 : c''.lo = c'.lo + 1) (h2 : c''.hi = c'.hi) :
    Window.rest d c' = d.toList[c'.lo]'(Nat.lt_of_lt_of_le hlo hhi) :: Window.rest d c'' := by
  have hdrop : d.toList.drop c'.lo =
      d.toList[c'.lo]'(by omega) :: d.toList.drop (c'.lo + 1) :=
    List.drop_eq_getElem_cons (by omega)
  simp only [Window.rest, h1, h2, hdrop]
  rw [show c'.hi - c'.lo = (c'.hi - (c'.lo + 1)) + 1 by omega, List.take_succ_cons]

/-- The low `n` bits of a word, as `peek` and `take` mask them, are below `2 ^ n`. -/
public theorem mask_lt (x n : UInt64) (h : n.toNat ≤ 32) :
    (x &&& ((1 <<< n) - 1)).toNat < 2 ^ n.toNat := by
  -- the mask is `2 ^ n - 1`, and a number masked so is its remainder by `2 ^ n`
  have h1 : ((1 : UInt64) <<< n).toNat = 2 ^ n.toNat := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n.toNat < 64), Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : ((1 : UInt64) <<< n - 1).toNat = 2 ^ n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact Nat.one_le_two_pow), h1]
    rfl
  rw [UInt64.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem mask_toNat (x n : UInt64) (h : n.toNat ≤ 32) :
    (x &&& ((1 <<< n) - 1)).toNat = x.toNat % 2 ^ n.toNat := by
  have h1 : ((1 : UInt64) <<< n).toNat = 2 ^ n.toNat := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n.toNat < 64), Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : ((1 : UInt64) <<< n - 1).toNat = 2 ^ n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact Nat.one_le_two_pow), h1]
    rfl
  rw [UInt64.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]

attribute [local grind .] mask_lt

set_option mp.autoProve false in
-- Loads bytes from `c` until `b` holds at least 57 bits or `c` is empty.
mp def fill (c : &mut Cursor UInt8) (b : &mut BitBuf)
    ensures Filled c_data c b c' b' : Unit := do
  for _ in 0...<8 invariant pref _ =>
      b'.ok = b.ok ∧ c'.hi = c.hi ∧
      (b.Wf → b'.Wf ∧ stream (Window.rest c_data c') b' = stream (Window.rest c_data c) b ∧
        (56 < b'.count.toNat ∨ c'.lo = c'.hi ∨ b'.count.toNat = b.count.toNat + 8 * pref.length)) do
    if b.count > 56 || c.len == 0 then break
    let x := c.peek
    b.bits := b.bits ||| (x.toUInt64 <<< b.count)
    c.advance 1
    b.count := b.count + 8

mp prove fill by
  mp_vcgen
  -- short-circuit branch where `56 < b'.count` makes `true = false` in the inner else
  all_goals try exact absurd rfl h_else
  mp_case loop_entry =>
    simp [Window.start_lo, Window.start_hi]
  mp_case loop_step.then.then =>
    have hbrk : 56 < b'.count.toNat := by
      simpa [UInt64.lt_iff_toNat_lt] using h_then
    exact ⟨hinv.1, hinv.2.1, fun hwf =>
      ⟨(hinv.2.2 hwf).1, (hinv.2.2 hwf).2.1, Or.inl hbrk⟩⟩
  mp_case loop_step.else.then =>
    have hc' := c'.inside
    have hzero : c'.lo = c'.hi := by
      simp only [beq_iff_eq] at h_then
      omega
    exact ⟨hinv.1, hinv.2.1, fun hwf =>
      ⟨(hinv.2.2 hwf).1, (hinv.2.2 hwf).2.1, Or.inr (Or.inl hzero)⟩⟩
  case loop_step.else.else =>
    have := c'.inside; omega
  case loop_step.else.else =>
    have hcnt_le : b'.count.toNat ≤ 56 := by
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_else
      omega
    have hlo_lt : c'.lo < c'.hi := by
      simp only [beq_iff_eq] at h_else_2
      have := c'.inside
      omega
    have hc' := c'.inside
    have hc := c.inside
    have hadv : x.lo = c'.lo + 1 ∧ x.hi = c'.hi := ‹x.lo = c'.lo + 1 ∧ x.hi = c'.hi›
    obtain ⟨hw_ok, hw_hi, hw_wf⟩ := hinv
    refine ⟨hw_ok, hadv.2.trans hw_hi, fun hwf => ?_⟩
    obtain ⟨hwf', hst, hprog⟩ := hw_wf hwf
    have hcnt8 : (b'.count + 8).toNat = b'.count.toNat + 8 := by
      rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have hbyte : c_data.toVector[0 + c'.lo + 0] = c_data.toList[c'.lo] := by
      simp [Slice.toVector]
    have hpush := pushByte_toNat b' hwf' hcnt_le (c_data.toList[c'.lo])
    have hrest := rest_advance_one (d := c_data) (c' := c') (c'' := x)
      (Nat.le_trans hc'.2.2.1 hc.2.2.1) hlo_lt hadv.1 hadv.2
    have hlt : b'.bits.toNat + 2 ^ b'.count.toNat * c_data.toList[c'.lo].toNat <
        2 ^ (b'.count.toNat + 8) := by
      have hx := c_data.toList[c'.lo].toNat_lt
      rw [Nat.pow_add]
      have : 2 ^ b'.count.toNat * (c_data.toList[c'.lo].toNat + 1) ≤ 2 ^ b'.count.toNat * 2 ^ 8 :=
        Nat.mul_le_mul_left _ hx
      rw [Nat.mul_add, Nat.mul_one] at this
      have := hwf'.2
      omega
    refine ⟨⟨show (b'.count + 8).toNat ≤ 64 from hcnt8 ▸ Nat.add_le_add_right hcnt_le 8,
        by dsimp only; rw [hcnt8, hbyte, hpush]; exact hlt⟩, ?_, ?_⟩
    · simp only [stream, hcnt8, hbyte, hpush, toBits_add_mul 8 hwf'.2]
      change (toBits b'.bits.toNat b'.count.toNat ++ toBits c_data.toList[c'.lo].toNat 8) ++
          bytesBits (Window.rest c_data x) =
        toBits b.bits.toNat b.count.toNat ++ bytesBits (Window.rest c_data c)
      rw [List.append_assoc]
      show toBits b'.bits.toNat b'.count.toNat ++
          bytesBits (c_data.toList[c'.lo] :: Window.rest c_data x) = _
      rw [← hrest]
      exact hst
    · rcases hprog with h | h | h
      · exact absurd h (Nat.not_lt_of_ge hcnt_le)
      · exact absurd h (Nat.ne_of_lt hlo_lt)
      · right; right; simp only [List.length_append, List.length_singleton]; rw [hcnt8]; omega
  mp_case obligation =>
    rcases c.inside with ⟨_, _, hchi, _⟩
    rcases c'.inside with ⟨_, _, _, _⟩
    simp_all [Scalar.toNat_u64, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] <;> omega
  mp_case loop_exit =>
    simp only [fill.Post]
    obtain ⟨hok, hhi, hw⟩ := hinv
    simp only [length_range_usize] at hw
    rcases c.inside with ⟨_, _hclo, _hchi, _⟩
    rcases c'.inside with ⟨_, _hc'lo, _hc'hi, _⟩
    refine ⟨hok, hhi, fun hwf => (hw hwf).1, fun hwf => (hw hwf).2.1, fun hwf => ?_, fun hwf => ?_⟩
    · obtain ⟨hwf', _, hprog⟩ := hw hwf
      rcases hprog with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have := hwf'.1; exact Or.inl (by omega)
    · obtain ⟨hwf', hst, _⟩ := hw hwf
      have hlen := congrArg List.length hst
      simp only [length_stream, List.length_take, List.length_drop] at hlen
      have := hwf'.1
      omega

set_option mp.autoProve false in
-- Ensures at least `n` bits are buffered, when the cursor holds enough bytes.
mp def need (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64)
    ensures Needed c_data c b n c' b' : Unit := do
  if b.count < n then fill (&mut c) (&mut b)

mp prove need by
  mp_vcgen
  all_goals try simp only [need.Post, fill.Pre, Window.start_lo, Window.start_hi,
    Slice.toList_toVector, and_self, ↓reduceIte] at *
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
  case post.then =>
    have hlt : b.count.toNat < n.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_then
    refine ⟨h_fill.ok, ?_, h_fill.wf, fun hwf => ?_, fun hwf hn => ?_, fun h => absurd h (by omega)⟩
    · have := h_fill.hi; omega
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
  case post.else =>
    have hle : n.toNat ≤ b.count.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_else
    exact ⟨rfl, rfl, id, fun _ => by simp [Window.rest, Window.start_lo, Window.start_hi],
      fun _ _ => Or.inl hle, fun _ => ⟨by simp [Window.start_lo], rfl⟩⟩

private theorem Needed.repack {d d' : Slice UInt8} {c : Window 0 d.len} {w : Window 0 d'.len}
    {a : Window w.lo w.hi} {c' : Window c.lo c.hi} {b b' : BitBuf} {n : Nat}
    (h : Needed d' w b n a b') (hd : d'.toList = d.toList)
    (hw1 : w.lo = c.lo) (hw2 : w.hi = c.hi) (hc1 : c'.lo = a.lo) (hc2 : c'.hi = a.hi) :
    Needed d c b n c' b' := by
  refine ⟨h.ok, by rw [hc2, h.hi, hw2], h.wf, fun hwf => ?_, fun hwf hn => ?_, fun hle => ?_⟩
  · have hst := h.streamEq hwf
    simpa only [Window.rest, hd, hw1, hw2, hc1, hc2] using hst
  · rcases h.ready hwf hn with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · obtain ⟨hlo, hb⟩ := h.direct hle
    exact ⟨by omega, hb⟩

set_option mp.autoProve false in
-- Peeks the next `n` bits without advancing, zero beyond the end of input.
mp def peek (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32
    ensures result < 2 ^ n ∧ Peeked c_data c b n result c' b' : UInt64 := do
  need (&mut c) (&mut b) n
  b.bits &&& ((1 <<< n) -% 1)

mp prove peek by
  mp_vcgen
  all_goals try simp only [peek.Pre, peek.Post, need.Pre, Window.start_lo, Window.start_hi,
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
    have h_need' : Needed c_data c b n.toNat ‹Window c.lo c.hi› _ :=
      h_need.repack ‹_› ‹_› ‹_› ‹_› ‹_›
    refine ⟨mask_lt _ _ h_pre, h_need'.ok, h_need'.hi, h_need'.wf, h_need'.streamEq,
      fun hwf => h_need'.ready hwf (by omega), fun hwf => ?_⟩
    have hwf' := h_need'.wf hwf
    have hst := h_need'.streamEq hwf
    rw [mask_toNat _ n h_pre, toBits_mod, ← hst]
    rcases h_need'.ready hwf (by omega) with hc | hemp
    · rw [toBits_take _ n.toNat _ hc]
      simp only [stream, List.append_assoc]
      rw [List.take_append_of_le_length (by simp; exact hc)]
    · have hr : Window.rest c_data ‹Window c.lo c.hi› = [] := by
        simp [Window.rest, hemp]
      simp only [stream, hr, bytesBits, List.flatMap_nil, List.append_nil]
      exact toBits_take_pad hwf'.2
  mp_case obligation =>
    simp_all [Scalar.toNat_u64] <;> omega

set_option mp.autoProve false in
-- Skips `n` buffered bits, or clears `b.ok` if fewer than `n` bits are buffered.
mp def skip (b : &mut BitBuf) (n : UInt64) requires n ≤ 32
    ensures Skipped b n b' : Unit := do
  if b.count < n then
    b.ok := false
  else
    b.bits := b.bits >>> n
    b.count := b.count - n

mp prove skip by
  mp_vcgen
  all_goals try (simp only [skip.Pre, decide_eq_true_eq, Scalar.toNat_u64, UInt64.lt_iff_toNat_lt] at *; omega)
  case post.then =>
    have hlt : b.count.toNat < n.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_then
    have hdec : decide (n.toNat ≤ b.count.toNat) = false := decide_eq_false (by omega)
    simp only [skip.Post]
    exact ⟨by simp [hdec], fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega),
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  case post.else =>
    have hle : n.toNat ≤ b.count.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h_else
    have hdec : decide (n.toNat ≤ b.count.toNat) = true := decide_eq_true hle
    have hc : (b.count - n).toNat = b.count.toNat - n.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)
    have hsh : (b.bits >>> n).toNat = b.bits.toNat / 2 ^ n.toNat := by
      simp only [skip.Pre] at h_pre
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega : n.toNat < 64), Nat.shiftRight_eq_div_pow]
    simp only [skip.Post]
    refine ⟨by simp [hdec], fun h => absurd h (by omega),
      fun _ => hc, fun hwf _ => ?_, fun _hwf _ => ?_⟩
    · simp only [Wf]
      refine ⟨by have := hwf.1; omega, ?_⟩
      rw [hc, hsh, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show b.count.toNat - n.toNat + n.toNat = b.count.toNat by omega]
      exact hwf.2
    · rw [hc, hsh]; exact toBits_drop _ _ _ hle

set_option mp.autoProve false in
-- Reads `n` bits, lowest bit first, or clears `b.ok` and gives zero when fewer remain.
mp def take (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32
    ensures result < 2 ^ n ∧ Took c_data c b n result c' b' : UInt64 := do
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
  all_goals try simp only [take.Pre, take.Post, need.Pre, Window.start_lo, Window.start_hi,
    Slice.toList_toVector, and_self, ↓reduceIte] at *
  all_goals mp_split_hyps
  case post.then =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_then
    have h_need' : Needed c_data c b n.toNat ‹Window c.lo c.hi› _ :=
      h_need.repack ‹_› ‹_› ‹_› ‹_› ‹_›
    refine ⟨by simp [Nat.two_pow_pos], ⟨fun h => absurd h Bool.false_ne_true,
        h_need'.hi, h_need'.wf, fun hwf hlen => ?_, fun hwf _ => ?_, fun _ hc => ?_⟩⟩
    · exfalso
      rcases h_need'.ready hwf (by omega) with h | hemp
      · omega
      · have hr : Window.rest c_data ‹Window c.lo c.hi› = [] := by simp [Window.rest, hemp]
        rw [← h_need'.streamEq hwf, length_stream, hr] at hlen
        simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hlen
        omega
    · have hst := h_need'.streamEq hwf
      have hemp : (‹Window c.lo c.hi›).lo = (‹Window c.lo c.hi›).hi := by
        rcases h_need'.ready hwf (by omega) with h | h
        · omega
        · exact h
      exact ⟨rfl, rfl, hemp, hst⟩
    · exfalso
      obtain ⟨_, heq⟩ := h_need'.direct hc
      rw [heq] at h_then
      omega
  case post.else =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
    have h_need' : Needed c_data c b n.toNat ‹Window c.lo c.hi› _ :=
      h_need.repack ‹_› ‹_› ‹_› ‹_› ‹_›
    refine ⟨mask_lt _ _ h_pre, ⟨fun h => by rw [← h_need'.ok]; exact h, h_need'.hi, ?_, ?_, ?_, ?_⟩⟩
    · intro hwf
      have hwf' := h_need'.wf hwf
      simp only [Wf]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
        UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega : n.toNat < 64), Nat.shiftRight_eq_div_pow]
      refine ⟨by have := hwf'.1; omega, ?_⟩
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        Nat.sub_add_cancel (Nat.le_of_not_lt h_else)]
      exact hwf'.2
    · intro hwf _
      have hst := h_need'.streamEq hwf
      refine ⟨h_need'.ok, ?_, ?_⟩
      · rw [mask_toNat _ n h_pre, toBits_mod, ← hst,
          toBits_take _ n.toNat _ (Nat.le_of_not_lt h_else)]
        simp only [stream]
        rw [List.take_append_of_le_length (by simp; omega)]
      · rw [← hst]
        simp only [stream]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
          UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega : n.toNat < 64),
          Nat.shiftRight_eq_div_pow, toBits_drop _ _ _ (Nat.le_of_not_lt h_else),
          List.drop_append_of_le_length (by simp; omega)]
    · intro hwf hshort
      exfalso
      rw [← h_need'.streamEq hwf, length_stream] at hshort
      omega
    · intro _ hdirect
      obtain ⟨hlo, heq⟩ := h_need'.direct hdirect
      refine ⟨hlo, ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), heq]
  case post =>
    have := c.inside; omega
  case post =>
    have := c.inside; have := c.start.inside
    have hxl : x.toList = c_data.toList := ‹_›
    simp only [hxl]; omega
  case post =>
    have := c.inside; have := ‹Window _ _›.inside; omega
  mp_case obligation =>
    simp_all [Scalar.toNat_u64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] <;> omega

set_option mp.autoProve false in
-- Drops the buffered bits up to the next byte boundary.
mp def align (b : &mut BitBuf)
    ensures Aligned b b' : Unit := do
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
    refine ⟨rfl, hc, by rw [hc]; omega, fun hwf => ?_, fun _hwf => ?_⟩
    · simp only [Wf]
      refine ⟨by have := hwf.1; omega, ?_⟩
      rw [hc, hsh, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show b.count.toNat - b.count.toNat % 8 + b.count.toNat % 8 = b.count.toNat by omega]
      exact hwf.2
    · rw [hc, hsh]; exact toBits_drop _ _ _ hle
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
@[expose] public def leValue : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * leValue rest

/-- A byte written after `bytes` adds its value at their end. -/
public theorem leValue_append (bytes : List UInt8) (b : UInt8) :
    leValue (bytes ++ [b]) = leValue bytes + 2 ^ (8 * bytes.length) * b.toNat := by
  induction bytes with
  | nil => simp [leValue]
  | cons a rest ih =>
    simp only [List.cons_append, leValue, ih, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.pow_add, Nat.add_assoc]
    rw [show 2 ^ 8 = 256 by rfl, ← Nat.mul_assoc, Nat.mul_comm 256 (2 ^ (8 * rest.length))]

/-- The bits a write puts after the bits held, as `put` computes them before writing out bytes:
the bits held, then the low `n` bits of `v` above them. -/
public theorem toNat_putBits (b c v n : UInt64) (hb : b.toNat < 2 ^ c.toNat) (hc : c.toNat < 8)
    (hn : n.toNat ≤ 32) :
    (b ||| (v &&& (1 <<< n) - 1) <<< c).toNat = b.toNat + 2 ^ c.toNat * (v.toNat % 2 ^ n.toNat) := by
  -- the mask keeps the low `n` bits, the shift does not overflow, and the two parts do not overlap
  have h1 : ((1 : UInt64) <<< n).toNat = 2 ^ n.toNat := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n.toNat < 64), Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : ((1 : UInt64) <<< n - 1).toNat = 2 ^ n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact Nat.one_le_two_pow), h1]
    rfl
  have hmask : (v &&& (1 <<< n) - 1).toNat = v.toNat % 2 ^ n.toNat := by
    rw [UInt64.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : v.toNat % 2 ^ n.toNat < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hn)
  have hshift : ((v &&& (1 <<< n) - 1) <<< c).toNat = (v.toNat % 2 ^ n.toNat) * 2 ^ c.toNat := by
    rw [UInt64.toNat_shiftLeft, hmask, Nat.mod_eq_of_lt (by omega : c.toNat < 64), Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    have : 2 ^ c.toNat ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    calc (v.toNat % 2 ^ n.toNat) * 2 ^ c.toNat < 2 ^ 32 * 2 ^ 8 :=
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

set_option mp.autoProve false in
-- Appends the low `n` bits of `v` to the bits `o` holds and writes out each byte they complete.
-- The bits held stay below their count, and the bytes written and the bits held after it are the
-- bits held before it followed by the `n` bits, read as one number.
mp def put (w : &mut Sticky UInt8) (o : &mut BitOut) (v : UInt64) (n : UInt64) requires n ≤ 32
    ensures o'.count.toNat = (o.count.toNat + n) % 8 ∧ (o.bits.toNat < 2 ^ o.count.toNat →
        o'.bits.toNat < 2 ^ o'.count.toNat ∧
        (w'.ok → w.ok ∧ ∃ bytes : List UInt8, w'.written = w.written ++ bytes.map UInt8.toNat ∧
          bytes.length = (o.count.toNat + n) / 8 ∧
          leValue bytes + 2 ^ (8 * bytes.length) * o'.bits.toNat =
            o.bits.toNat + 2 ^ o.count.toNat * (v % 2 ^ n))) ∧
      (w.ok → w.pos + (o.count.toNat + n) / 8 ≤ w.end →
        w'.ok ∧ w'.pos = w.pos + (o.count.toNat + n) / 8) ∧ w'.end = w.end : Unit := do
  let mut bits := o.bits ||| ((v &&& ((1 <<< n) -% 1)) <<< o.count)
  let mut count := o.count + n
  for _ in 0...<5 invariant pref _ =>
      (count'.toNat < 8 ∨ (o.count.toNat + n.toNat - count'.toNat) / 8 = pref.length) ∧
      count'.toNat ≤ o.count.toNat + n.toNat ∧ (o.count.toNat + n.toNat - count'.toNat) % 8 = 0 ∧
      (o.bits.toNat < 2 ^ o.count.toNat →
        bits'.toNat < 2 ^ count'.toNat ∧
        (w_ok' → w_ok ∧ ∃ bytes : List UInt8,
          written (w_data'.toList.map UInt8.toNat) w'.lo =
            written (w_data.toList.map UInt8.toNat) w.lo ++ bytes.map UInt8.toNat ∧
          8 * bytes.length + count'.toNat = o.count.toNat + n.toNat ∧
          leValue bytes + 2 ^ (8 * bytes.length) * bits'.toNat =
            o.bits.toNat + 2 ^ o.count.toNat * (v.toNat % 2 ^ n.toNat))) ∧
      (w_ok → w.lo + (o.count.toNat + n.toNat) / 8 ≤ w.hi →
        w_ok' ∧ 8 * (w'.lo - w.lo) + count'.toNat = o.count.toNat + n.toNat ∧ w.lo ≤ w'.lo) ∧
      w'.hi = w.hi do
    if count < 8 then break
    w.put (bits % 256).toUInt8
    bits := bits >>> 8
    count := count - 8
  if count < 8 then o := ⟨bits, count⟩

mp prove put by
  mp_vcgen
  all_goals try simp only [Writer.stickyPut.Post, Writer.stickyPut.Pre, put.Post, put.Pre,
    Nat.zero_add, Nat.add_zero, Nat.sub_zero, Slice.toList_ofVector, and_self, ↓reduceIte,
    Window.start_lo, Window.start_hi, Window.pos, Window.end, decide_eq_true_eq, Nat.not_lt,
    Scalar.toNat_u64, Slice.toList_toVector, List.length_nil] at *
  -- the preconditions of the writes and the checks of the arithmetic hold on every path
  all_goals try (mp_split_hyps; subst_vars; (first | omega | (simp_all; done) | grind [sizeMax]); done)
  -- nothing is written yet, and the bits are those held followed by the `n` new ones
  case loop_entry =>
    have hsum : (o.count + n).toNat = o.count.toNat + n.toNat := by
      rw [UInt64.toNat_add]; have := o.small; omega
    have hsmall := o.small
    refine ⟨by omega, by omega, by omega, fun hb => ⟨?_, fun hok => ⟨hok, [], by simp, by simp; omega,
      ?_⟩⟩, fun hok _ => ⟨hok, by omega, Nat.le_refl _⟩, trivial⟩
    · rw [toNat_putBits _ _ _ _ hb hsmall h_pre, hsum]
      exact lt_two_pow_add hb (Nat.mod_lt _ (Nat.two_pow_pos _))
    · rw [toNat_putBits _ _ _ _ hb hsmall h_pre]; simp [leValue]
  -- a byte written out moves eight bits from those held to the bytes
  case loop_step.else =>
    obtain ⟨hstop, hle, hmod, hbits, hprog, hend⟩ := hinv
    obtain ⟨⟨hput, hputRoom, hputEnd⟩, -⟩ := h_stickyPut
    mp_split_hyps
    have e1 : x.toList = w_data'.toList := ‹_›
    have e2 : a.toList = _ := ‹a.toList = _›
    have h8 : 8 ≤ count'.toNat := by simpa using ‹UInt64.toNat 8 ≤ count'.toNat›
    have hc8 : (count' - 8).toNat = count'.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using h8)
    have hsh : (bits' >>> 8).toNat = bits'.toNat / 256 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have hbyte : (bits' % 256).toUInt8.toNat = bits'.toNat % 256 := by
      simp [UInt64.toNat_toUInt8]
    rw [hc8, hsh, List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, by omega, fun hsmall => ?_, fun hok hroom => ?_, by omega⟩
    · obtain ⟨hb, hw⟩ := hbits hsmall
      refine ⟨?_, fun hb' => ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by decide), show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add,
          show count'.toNat - 8 + 8 = count'.toNat by omega]
        exact hb
      · obtain ⟨hok', hwr⟩ := hput hb'
        obtain ⟨hok, bytes, hw1, hl, hv⟩ := hw hok'
        refine ⟨hok, bytes ++ [(bits' % 256).toUInt8], ?_, by simp; omega, ?_⟩
        · have e3 := ‹(_ : Window 0 x.toList.length).lo = w'.lo›
          rw [e2, show w.lo = _ from ‹w.lo = _›, hwr, e1, e3, hw1]
          simp
        · rw [leValue_append, ← hv, hbyte, List.length_append, List.length_singleton,
            Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.add_assoc, split_byte]
    · obtain ⟨hok', hpos, hlo⟩ := hprog hok hroom
      obtain ⟨hb', hnext⟩ := hputRoom hok' (by omega)
      exact ⟨hb', by omega, by omega⟩
  -- the loop ends with fewer than eight bits held, so the last test does not fail
  case loop_exit.else =>
    obtain ⟨hstop, hle, -⟩ := hinv
    simp only [Millipede.length_range_usize] at hstop
    have : ¬count'.toNat < 8 := fun h => ‹¬count' < 8› (UInt64.lt_iff_toNat_lt.mpr h)
    have := o.small
    have : n.toNat ≤ 32 := h_pre
    omega

set_option mp.autoProve false in
-- Pads the bits `o` holds with zeros to a byte and writes it, when it holds any, and empties `o`.
mp def flush (w : &mut Sticky UInt8) (o : &mut BitOut)
    ensures (o.bits.toNat < 2 ^ o.count.toNat →
        (w'.ok → w.ok ∧ ∃ bytes : List UInt8, w'.written = w.written ++ bytes.map UInt8.toNat ∧
          bytes.length = (o.count.toNat + 7) / 8 ∧ leValue bytes = o.bits.toNat)) ∧
      o'.bits.toNat = 0 ∧ o'.count.toNat = 0 ∧
      (w.ok → w.pos + (o.count.toNat + 7) / 8 ≤ w.end →
        w'.ok ∧ w'.pos = w.pos + (o.count.toNat + 7) / 8) ∧ w'.end = w.end : Unit := do
  if o.count > 0 then w.put (o.bits % 256).toUInt8
  o := ⟨0, 0⟩

mp prove flush by
  mp_vcgen
  all_goals try simp only [Writer.stickyPut.Post, Writer.stickyPut.Pre, flush.Post, flush.Pre,
    Nat.zero_add, Nat.add_zero, Nat.sub_zero, Slice.toList_ofVector, and_self, ↓reduceIte,
    Window.start_lo, Window.start_hi, Window.pos, Window.end, decide_eq_true_eq, Nat.not_lt,
    Scalar.toNat_u64, Slice.toList_toVector, UInt64.reduceToNat] at *
  all_goals mp_split_hyps
  -- the preconditions of the write and the checks hold on every path
  all_goals try (subst_vars; (first | omega | (simp_all; done) | grind [sizeMax]); done)
  -- one byte holds the bits, which are fewer than eight
  case post.then =>
    have := o.small
    have hpos : 0 < o.count.toNat := UInt64.lt_iff_toNat_lt.mp ‹0 < o.count›
    have hput := ‹_ = true → _ = true ∧ written _ _ = _ ++ [_]›
    have hroomput := ‹_ = true → _ < _ → _ = true ∧ _ = _ + 1›
    have ea : a.toList = _ := ‹a.toList = _›
    have ex : x.toList = w_data.toList := ‹_›
    have ewlo : w.lo = _ := ‹w.lo = _›
    have e4 := ‹(_ : Window 0 x.toList.length).lo = _›
    refine ⟨fun hb hok => ?_, trivial, trivial, fun hok hroom => ?_, by omega⟩
    · obtain ⟨hok', hw⟩ := hput hok
      refine ⟨hok', [(o.bits % 256).toUInt8], ?_, by simp; omega, ?_⟩
      · rw [ea, ewlo, hw, ex, e4]; simp
      · have : o.bits.toNat < 256 :=
          Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ o.count.toNat ≤ 2 ^ 8)
        simp [leValue, UInt64.toNat_toUInt8]; omega
    · obtain ⟨hok', hnext⟩ := hroomput ‹_› (by omega)
      exact ⟨hok', by omega⟩
  -- with no bits held, nothing is written
  case post.else =>
    have : o.count.toNat = 0 := by
      have : ¬0 < o.count.toNat := fun h => ‹¬0 < o.count› (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    refine ⟨fun hb hok => ⟨hok, [], by simp, by simp; omega, ?_⟩, trivial, trivial, fun hok _ =>
      ⟨hok, by simp [this]⟩, trivial⟩
    simp only [this, Nat.pow_zero] at hb
    simp [leValue]; omega

end BitOut

end Millipede.Lib

mp unit
