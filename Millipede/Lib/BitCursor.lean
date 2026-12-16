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

attribute [local grind .] mask_lt

mp def fill (c : &mut Cursor UInt8) (b : &mut BitBuf) : Unit := do
  for _ in 0...<8 do
    if b.count > 56 || c.len == 0 then break
    let x := c.peek
    b.bits := b.bits ||| (x.toUInt64 <<< b.count)
    c.advance 1
    b.count := b.count + 8

mp def need (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64) : Unit := do
  if b.count < n then fill (&mut c) (&mut b)

public mp def peek (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32
    ensures result < 2 ^ n : UInt64 := do
  need (&mut c) (&mut b) n
  b.bits &&& ((1 <<< n) -% 1)

public mp def skip (b : &mut BitBuf) (n : UInt64) requires n ≤ 32 : Unit := do
  if b.count < n then
    b.ok := false
  else
    b.bits := b.bits >>> n
    b.count := b.count - n

public mp def take (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32
    ensures result < 2 ^ n : UInt64 := do
  need (&mut c) (&mut b) n
  if b.count < n then
    b.ok := false
    return 0
  let v := b.bits &&& ((1 <<< n) -% 1)
  b.bits := b.bits >>> n
  b.count := b.count - n
  v

public mp def align (b : &mut BitBuf) : Unit := do
  let n := b.count % 8
  b.bits := b.bits >>> n
  b.count := b.count - n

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
public mp def put (w : &mut Sticky UInt8) (o : &mut BitOut) (v : UInt64) (n : UInt64) requires n ≤ 32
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
public mp def flush (w : &mut Sticky UInt8) (o : &mut BitOut)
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
