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

mp def peek (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32
    ensures result < 2 ^ n : UInt64 := do
  need (&mut c) (&mut b) n
  b.bits &&& ((1 <<< n) -% 1)

mp def skip (b : &mut BitBuf) (n : UInt64) requires n ≤ 32 : Unit := do
  if b.count < n then
    b.ok := false
  else
    b.bits := b.bits >>> n
    b.count := b.count - n

mp def take (c : &mut Cursor UInt8) (b : &mut BitBuf) (n : UInt64) requires n ≤ 32
    ensures result < 2 ^ n : UInt64 := do
  need (&mut c) (&mut b) n
  if b.count < n then
    b.ok := false
    return 0
  let v := b.bits &&& ((1 <<< n) -% 1)
  b.bits := b.bits >>> n
  b.count := b.count - n
  v

mp def align (b : &mut BitBuf) : Unit := do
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

mp def put (w : &mut Sticky UInt8) (o : &mut BitOut) (v : UInt64) (n : UInt64) requires n ≤ 32 :
    Unit := do
  let mut bits := o.bits ||| ((v &&& ((1 <<< n) -% 1)) <<< o.count)
  let mut count := o.count + n
  for _ in 0...<5 do
    if count < 8 then break
    w.put (bits % 256).toUInt8
    bits := bits >>> 8
    count := count - 8
  if count < 8 then o := ⟨bits, count⟩

mp def flush (w : &mut Sticky UInt8) (o : &mut BitOut) : Unit := do
  if o.count > 0 then w.put (o.bits % 256).toUInt8
  o := ⟨0, 0⟩

end BitOut

end Millipede.Lib

mp unit
