module

public import Examples.Httpd.Spec
public import Examples.Httpd.Policy

@[expose] public section

/-!
# A bounded input buffer for a byte stream

`InBuf cap` accumulates the bytes of a stream across reads. Its array has `cap` bytes, of which
the first `len` are the bytes read and not yet used, and `eof` records that the stream has ended.
The invariant `InBuf.Inv` is `len ≤ cap`.

`fill` makes one `read` into the free space. A count from 1 to the free space appends that many
bytes; a count of 0, or one above the free space, which is an error, ends the stream and appends
nothing. `consume` drops the first `n` bytes and moves the rest to the front, so a pipelined
request that follows the one just answered starts at 0. `findEnd` searches a slice for the empty
line that ends a header block. The module is generic over the capacity.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-- `read(fd, buf, len)` into a mutable byte slice. -/
mp extern "read" ibRead (fd : UInt64) (buf : &mut [U8]) : UInt64

/-- An input buffer of `cap` bytes: the first `len` are the bytes read and not yet used. The bytes
are a client's, so they are untrusted; the length and the end flag come from the counts `read`
returns. -/
structure InBuf (cap : Nat) where
  bytes : Sec .untrusted (Arr UInt8 cap)
  len : UInt64
  eof : Bool
deriving Data

/-- The bytes read and not yet used. -/
def InBuf.content {cap : Nat} (b : InBuf cap) : List UInt8 := b.bytes.toList.take b.len.toNat

/-- `len ≤ cap`. -/
@[mp_auto] def InBuf.Inv {cap : Nat} (b : InBuf cap) : Prop := b.len.toNat ≤ cap

section
variable (cap : Nat) (hcap : cap < 2 ^ 32)
include hcap

/-- An empty buffer. -/
mp def InBuf.new ensures InBuf.Inv result ∧ result.len = 0 ∧ result.eof = false : InBuf cap :=
  { bytes := Vector.replicate cap 0, len := 0, eof := false }

/-- Read once into the free space. A count from 1 to the free space appends that many bytes, and
any other count ends the stream. -/
mp def InBuf.fill (b : &mut InBuf cap)
    requires b.Inv
    ensures InBuf.Inv b' ∧ b.len ≤ b'.len : Unit := do
  let n := b.len
  let k := ibRead 0 (&mut b.bytes[n.toUsize...<cap])
  if k == 0 || k > cap - n then
    b.eof := true
  else
    b.len := n + k

set_option mp.autoSpec false in
/-- Drop the first `n` bytes and move the rest to the front. -/
mp def InBuf.consume (b : &mut InBuf cap) (n : UInt64)
    requires b.Inv ∧ n ≤ b.len
    ensures InBuf.Inv b' ∧ b'.len = b.len - n ∧ b'.eof = b.eof : Unit := do
  let rem := b.len - n
  for i in (0 : UInt64)...<cap do
    if i >= rem then break
    b.bytes[i.toUsize] := b.bytes[(n +% i).toUsize]
  b.len := rem

mp prove InBuf.consume.spec := by
  intro b n
  mp_auto [InBuf.Inv] invariants
  · fun _ _ (_, st, _) => st.len = b.len ∧ st.eof = b.eof

end

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

set_option mp.autoSpec false in
/-- The index of the first CR LF CR LF in the slice, or its length. -/
mp def findEnd (s : &[UInt8; N])
    ensures result ≤ s.len ∧ (result < s.len → result + 4 ≤ s.len) : UInt64 := do
  for i in (0 : UInt64)...<s.len do
    if s.len.toUInt64 -% i > 3 then
      if s[i.toUsize] == '\r' && s[(i +% 1).toUsize] == '\n' && s[(i +% 2).toUsize] == '\r' &&
          s[(i +% 3).toUsize] == '\n' then
        return i
  return s.len.toUInt64

mp prove findEnd.spec := by
  intro s sl
  mp_auto invariants
  · fun _ _ (_, fl, v, _) => fl = true → v + 4 ≤ sl

end

end Httpd
