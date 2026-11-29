module

public import Examples.Httpd.Spec
public import Examples.Httpd.Policy

@[expose] public section

/-!
# A bounded input buffer for a byte stream

`InBuf cap` accumulates the bytes of a stream across reads. Its array has `cap` bytes, of which
those from `start` up to `len` are the bytes read and not yet used, and `eof` records that the
stream has ended. The invariant `InBuf.Inv` is `start ≤ len ≤ cap`.

`consume` drops the first `n` bytes not yet used by advancing `start`, so answering a request does
not copy the pipelined requests behind it. `fill` makes one `read` into the free space after
`len`, and when `start` is above 0 it first moves the bytes not yet used to the front. A count from
1 to the free space appends that many bytes; a count of 0, or one above the free space, which is
an error, ends the stream and appends nothing. `findEnd` searches a slice for the empty line that
ends a header block. The module is generic over the capacity.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-- `read(fd, buf, len)` into a mutable byte slice. -/
mp extern "read" ibRead (fd : UInt64) (buf : &mut [U8]) : UInt64

/-- An input buffer of `cap` bytes: those from `start` up to `len` are the bytes read and not yet
used. The bytes are a client's, so they are untrusted; the positions and the end flag come from the
counts `read` returns. -/
structure InBuf (cap : Nat) where
  bytes : Sec .untrusted (Arr UInt8 cap)
  start : UInt64
  len : UInt64
  eof : Bool
deriving Data

/-- The bytes read and not yet used. -/
def InBuf.content {cap : Nat} (b : InBuf cap) : List UInt8 :=
  (b.bytes.toList.take b.len.toNat).drop b.start.toNat

/-- `start ≤ len ≤ cap`. -/
@[mp_auto] def InBuf.Inv {cap : Nat} (b : InBuf cap) : Prop :=
  b.start.toNat ≤ b.len.toNat ∧ b.len.toNat ≤ cap

section
variable (cap : Nat) (hcap : cap < 2 ^ 32)
include hcap

/-- An empty buffer. -/
mp def InBuf.new ensures InBuf.Inv result ∧ result.len = 0 ∧ result.eof = false : InBuf cap :=
  { bytes := Vector.replicate cap 0, start := 0, len := 0, eof := false }

set_option mp.autoSpec false in
/-- Move the bytes not yet used to the front. -/
mp def InBuf.compact (b : &mut InBuf cap)
    requires b.Inv
    ensures InBuf.Inv b' ∧ b'.start = 0 ∧ b'.len = b.len - b.start ∧ b'.eof = b.eof : Unit := do
  let lo := b.start
  let rem := b.len - lo
  for i in (0 : UInt64)...<cap do
    if i >= rem then break
    b.bytes[i.toUsize] := b.bytes[(lo +% i).toUsize]
  b.start := 0
  b.len := rem

mp prove InBuf.compact.spec := by
  intro b
  mp_auto [InBuf.Inv] invariants
  · fun _ _ (_, st, _) => st.start = b.start ∧ st.len = b.len ∧ st.eof = b.eof

/-- Read once into the free space, after moving the bytes not yet used to the front when they do
not start there. A count from 1 to the free space appends that many bytes, and any other count
ends the stream. -/
mp def InBuf.fill (b : &mut InBuf cap)
    requires b.Inv
    ensures InBuf.Inv b' ∧ b.len - b.start ≤ b'.len - b'.start : Unit := do
  if b.start > 0 then InBuf.compact (&mut b)
  let n := b.len
  let k := ibRead 0 (&mut b.bytes[n.toUsize...<cap])
  if k == 0 || k > cap - n then
    b.eof := true
  else
    b.len := n + k

/-- Drop the first `n` bytes not yet used. When none are left, both positions return to 0. -/
mp def inline InBuf.consume (b : &mut InBuf cap) (n : UInt64)
    requires b.Inv ∧ n ≤ b.len - b.start
    ensures InBuf.Inv b' ∧ b'.len - b'.start = b.len - b.start - n ∧ b'.eof = b.eof : Unit := do
  let s := b.start + n
  if s == b.len then
    b.start := 0
    b.len := 0
  else
    b.start := s

end

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

/-- Whether the first `sl` cells of `s` hold CR LF CR LF from `j`. -/
def crlf2At {N : Nat} (s : Slots UInt8 N) (sl j : Nat) : Prop :=
  j + 4 ≤ sl ∧ (s.cell j).getD 0 = 13 ∧ (s.cell (j + 1)).getD 0 = 10 ∧
    (s.cell (j + 2)).getD 0 = 13 ∧ (s.cell (j + 3)).getD 0 = 10

set_option mp.autoSpec false in
/-- The index of the first CR LF CR LF in the slice, or its length. -/
mp def findEnd (s : &[UInt8; N])
    ensures result ≤ s.len ∧ (result < s.len → crlf2At s s.len result.toNat) ∧
      ∀ j, j < result.toNat → ¬ crlf2At s s.len j : UInt64 := do
  for i in (0 : UInt64)...<s.len do
    if s.len.toUInt64 -% i > 3 then
      if s[i.toUsize] == '\r' && s[(i +% 1).toUsize] == '\n' && s[(i +% 2).toUsize] == '\r' &&
          s[(i +% 3).toUsize] == '\n' then
        return i
  return s.len.toUInt64

mp prove findEnd.spec := by
  intro s sl
  vcgen [findEnd] invariants
  · fun done _ (_, fl, v, _) =>
      (fl = true → crlf2At s sl.toNat v.toNat ∧ ∀ j, j < v.toNat → ¬ crlf2At s sl.toNat j) ∧
      (fl = false → ∀ j, j < done.length → ¬ crlf2At s sl.toNat j)
  case vc1 => simp
  case vc2 =>
    rename_i _ _ fl v _ hinv hfl
    simp only at hinv hfl ⊢
    obtain ⟨h1, h2⟩ := hinv.1 hfl
    exact ⟨by simp only [crlf2At] at h1; omega, fun _ => h1, h2⟩
  case vc3 =>
    rename_i hpre _ fl v _ hinv hfl
    simp only [Bool.not_eq_true] at hinv hfl ⊢
    have := hinv.2 hfl
    simp only [List.length_range] at this
    exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun j hj => this j (by omega)⟩
  all_goals
    obtain ⟨hc, hlt⟩ := range_split ‹List.range _ = _ ++ _ :: _›
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    have hsl := sl.toNat_lt
    simp (disch := first | omega | (simp only [UInt64.toNat_ofNat', UInt64.reduceToNat]; omega))
      only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat,
      Nat.mod_eq_of_lt, decide_eq_true_eq, show (default : UInt8) = 0 from rfl] at *
    try simp only [UInt64.toNat_sub] at *
    subst hc
    simp only [crlf2At] at *
    grind

end

end Httpd
