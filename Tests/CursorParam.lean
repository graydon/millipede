module

public import Millipede.Lib.SliceView
meta import Millipede.Lib.SliceView

@[expose] public section

/-!
# Tests for cursor parameters and view results

A parameter `(rest : &mut cursor [T; n])` takes the caller's cursor, which the callee narrows in
place, and a result type `view s` returns a view of the parameter `s`, which the caller receives
as a new cursor. A contract states a cursor's contents as the list `rest.toList`, its final
contents as `rest'.toList` and the returned view's as `result.toList`. This suite writes the
parsers `takeUntil` and `skip`, proves their contracts, and calls them on a request line, where
the callers' obligations are proved automatically from those contracts.
-/

namespace Millipede.Tests.CursorParam

open Millipede Millipede.Format Std.WP

set_option experimental.vcgen true

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

set_option mp.autoSpec false in
/-- The part of `rest` before the first byte `c`, after which `rest` starts at that byte. -/
mp def takeUntil (rest : &mut cursor [UInt8; N]) (c : UInt8)
    ensures result.toList = rest.toList.takeWhile (· ≠ c) ∧
      rest'.toList = rest.toList.drop result.len.toNat : view rest := do
  let mut m := rest
  let mut k : usize := 0
  for _ in 0...<N do
    if k >= rest.len then break
    if rest[k] == c then break
    k := k + 1
  m.truncate k
  rest.advance k
  m

set_option mp.autoSpec false in
/-- Whether `rest` starts with the byte `c`, which it then skips. -/
mp def skip (rest : &mut cursor [UInt8; N]) (c : UInt8)
    ensures result = (rest.toList.head? == some c) ∧
      rest'.toList = (if result then rest.toList.drop 1 else rest.toList) : Bool := do
  if rest.len == 0 then return false
  if rest[0] != c then return false
  rest.advance 1
  true

mp prove skip.spec := by
  intro r rl lo hi c
  vcgen [skip]
  all_goals simp only [Slots.bytes_drop_head?, List.drop_drop, show (default : UInt8) = 0 from rfl] at *
  all_goals grind

mp prove takeUntil.spec := by
  intro r rl lo hi c
  vcgen [takeUntil] invariants
  · fun done _ (k, brk, _) => k.toNat ≤ (hi - lo).toNat ∧ (brk = false → k.toNat < (hi - lo).toNat → k.toNat = done.length) ∧
      (∀ i, i < k.toNat → (r.cell (lo.toNat + i)).getD 0 ≠ c) ∧
      (brk = true → k.toNat < (hi - lo).toNat → (r.cell (lo.toNat + k.toNat)).getD 0 = c)
  all_goals obtain ⟨⟨_hlh, _hhr⟩, _hrN, -⟩ := ‹(_ ∧ _) ∧ _›
  all_goals (try have := range_split ‹List.range _ = _ ++ _ :: _›)
  all_goals have hl : (hi - lo).toNat = hi.toNat - lo.toNat := by grind
  all_goals simp only [show (default : UInt8) = 0 from rfl, List.length_range, hl,
    UInt64.lt_iff_toNat_lt] at *
  case vc2 k brk _ inv =>
    obtain ⟨h1, h2, h3, h4⟩ := inv
    have hk : (lo + k).toNat = lo.toNat + k.toNat := by grind
    rw [hk]
    refine ⟨by grind, by grind, (Slots.bytes_drop_takeWhile r _ k.toNat (by grind)
      (fun i h => by simpa using h3 i h) (fun h => ?_)).symm, by rw [List.drop_drop]; congr 1; grind⟩
    cases brk <;> grind
  case vc4 k brk _ inv _ _ =>
    have hk : (lo + k).toNat = lo.toNat + k.toNat := by grind
    have hk1 : (k + 1).toNat = k.toNat + 1 := by grind
    simp only [hk, hk1] at *
    grind
  all_goals grind

/-- The length of the first word of `line` and the offset and length of the second, as
`10000 * first + 100 * offset + length`, or 0 when the first word is not followed by a space.
Its obligations are proved automatically from the contracts of `takeUntil` and `skip`, whose
bounds on the cursor each call's `requires` needs. -/
mp def secondWord (line : &[UInt8; N]) requires line.len ≤ 100 : usize := do
  let mut rest := line
  let m := rest.takeUntil ' '
  if !rest.skip ' ' then return 0
  let t := rest.takeUntil ' '
  m.len * 10000 + t.offset * 100 + t.len

example : secondWord.SafeGoal N hN := secondWord.safe N hN

/-- Whether the slice `s` starts with the byte `c`. A function that only reads a cursor takes it
as a slice, and the caller passes `&x` for a cursor `x`. -/
mp def startsWith (s : &[UInt8; N]) (c : UInt8) : Bool := do
  if s.len == 0 then return false
  s[0] == c

/-- Whether `line` starts with the bytes `c` and `d`. -/
mp def startsWith2 (line : &[UInt8; N]) (c d : UInt8) : Bool := do
  let mut rest := line
  if !rest.skip c then return false
  startsWith (&rest) d

example : startsWith2.SafeGoal N hN := startsWith2.safe N hN

/-- The part of `s` after its first byte, as a view of `s`. -/
mp def tail1 (s : &[UInt8; N]) requires 1 ≤ s.len : view s := do
  let mut r := s
  r.advance 1
  r

/-- The offset and length of the part of `line` after its first two bytes, as `10 * offset +
length`, computed through a cursor that the caller narrows and `tail1` views. -/
mp def afterTwo (line : &[UInt8; N]) requires 2 ≤ line.len ∧ line.len ≤ 100 : usize := do
  let mut rest := line
  rest.advance 1
  let t := tail1 (&rest)
  t.offset * 10 + t.len

end

/-! ## Values

The normal forms run on a slice of eight bytes. A function with a cursor parameter returns the
final bounds of the cursor after its result, the upper bound first. -/

/-- The slice of the eight bytes `l`, padded with spaces. -/
def slots8 (l : List UInt8) : Slots UInt8 8 :=
  Vector.ofFn fun i => some ((l ++ List.replicate 8 32)[i.val]!)

/-- The bytes of `GET /x` followed by spaces. -/
def getX : Slots UInt8 8 := slots8 [71, 69, 84, 32, 47, 120]

#guard (takeUntil 8 (by decide) getX 8 0 8 32).run == ((0, 3), 8, 3, ())
#guard (takeUntil 8 (by decide) getX 8 4 8 32).run == ((4, 6), 8, 6, ())
#guard (takeUntil 8 (by decide) getX 6 4 6 32).run == ((4, 6), 6, 6, ())
#guard (skip 8 (by decide) getX 8 3 8 32).run == (true, 8, 4, ())
#guard (skip 8 (by decide) getX 8 4 8 32).run == (false, 8, 4, ())
#guard (skip 8 (by decide) getX 8 8 8 32).run == (false, 8, 8, ())
#guard (secondWord 8 (by decide) getX 8).run.1 == 30402
#guard (secondWord 8 (by decide) getX 3).run.1 == 0
#guard (tail1 8 (by decide) getX 8).run.1 == (1, 8)
#guard (afterTwo 8 (by decide) getX 8).run.1 == 26
#guard (startsWith2 8 (by decide) getX 8 71 69).run.1 == true
#guard (startsWith2 8 (by decide) getX 8 71 71).run.1 == false
#guard (startsWith2 8 (by decide) getX 8 69 84).run.1 == false

/-! ## Seeded bugs

With the seeded bug `cursor-arg-swap`, a call passes the cursor's bounds in the wrong order.
The copy `secondWordBug` of `secondWord` then computes another value, and its obligations are
not proved, since the swapped bounds break the callee's `requires`. -/

/--
info: the obligations of `secondWordBug` were not discharged automatically; prove them with `mp prove secondWordBug.safe := …` (the goal is `secondWordBug.SafeGoal`); left:
line.len : UInt64
h : ↑line.len ≤ 100 ∧ ↑line.len ≤ 8 ∧ ∀ (k : Nat), k < ↑line.len → line.isFull k = true
hwf : ↑line.len ≤ Word.max ∧ Data.wf line
⊢ ↑line.len = 0
-/
#guard_msgs in
set_option mp.selftest.doMutant "cursor-arg-swap" in
mp def secondWordBug (line : &[UInt8; 8]) requires line.len ≤ 100 : usize := do
  let mut rest := line
  let m := rest.takeUntil ' '
  if !rest.skip ' ' then return 0
  let t := rest.takeUntil ' '
  m.len * 10000 + t.offset * 100 + t.len

#guard (secondWordBug getX 8).run.1 != 30402

/-- error: Unknown constant `Millipede.Tests.CursorParam.secondWordBug.safe` -/
#guard_msgs in
example := secondWordBug.safe

/-! With the seeded bug `cursor-whole-from-0`, `&x` for a cursor `x` passes the slice under `x`
from its first element, and the copy `startsWith2Bug` of `startsWith2` tests the first byte
twice. -/

#guard_msgs in
set_option mp.selftest.doMutant "cursor-whole-from-0" in
set_option mp.autoSafe false in
mp def startsWith2Bug (line : &[UInt8; 8]) (c d : UInt8) : Bool := do
  let mut rest := line
  if !rest.skip c then return false
  startsWith (&rest) d

#guard (startsWith2Bug getX 8 71 69).run.1 == false
#guard (startsWith2Bug getX 8 71 71).run.1 == true

/-! ## Refusals -/

/--
error: a cursor parameter narrows the caller's cursor: write `&mut cursor [UInt8;
  8]`, or take the slice `&[UInt8; 8]`, to which a caller passes `&x` for a cursor `x`, when the function only reads it
-/
#guard_msgs in
mp def sharedCursor (rest : &cursor [UInt8; 8]) : usize := rest.len

/-- error: parameter `rest` of `skip` is a cursor: pass `&mut x` for a cursor `x`, which `let mut x := s` binds over a slice `s` -/
#guard_msgs in
mp def sliceForCursor (s : &[UInt8; 8]) : Bool := skip (&s) ' '

/-- error: cannot write `rest.hi` here: it is bound outside the current block (the value of a `let`, a borrow body, a loop), so the update would not be visible after the block; write it at statement level -/
#guard_msgs in
mp def skipBoth (line : &[UInt8; 8]) : Bool := do
  let mut rest := line
  if rest.skip ' ' && rest.skip ' ' then return true
  false

/-- error: a result `view s` is a view of a slice or cursor parameter `s` -/
#guard_msgs in
mp def viewOfOther (s : &[UInt8; 8]) : view t := s

/-- error: the cursor `m` does not narrow: bind it with `let mut` to narrow it -/
#guard_msgs in
mp def narrowLet (line : &[UInt8; 8]) : usize := do
  let mut rest := line
  let m := rest.takeUntil ' '
  m.advance 1
  m.len

/-- error: the result is a view of `s`: return a cursor over `s` -/
#guard_msgs in
mp def viewOfWrong (s t : &[UInt8; 8]) : view s := do
  let mut x := t
  x

/-- error: `s.toList` is the list of a byte slice's elements; `s` is a slice of UInt64 -/
#guard_msgs in
mp def wordList (s : &[UInt64; 8]) ensures s.toList.length = s.len.toNat : usize := s.len

end Millipede.Tests.CursorParam
