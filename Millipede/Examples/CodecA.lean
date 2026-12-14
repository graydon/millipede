module

public import Millipede.Meta

/-!
# A codec of arrays generic in the element type: the generic functions

The functions of this module copy runs of elements of any type `T` through writers and cursors,
which a caller lends as `&mut w` or `&mut c`, so one body serves a stream of bytes, of words or of
records. Each is checked and proved once for every `T` and every length, and the driver compiles
an instance for each type and length a program calls it at. `Millipede.Examples.CodecB` calls
them at a structure of two words and at bytes.

- `putAll` writes every element of a slice, and its contract is that the elements written are
  those written before followed by the slice's.
- `putArr` writes every element of an array, by lending a slice of all of it to `putAll`.
- `getAll` reads elements from a cursor into an exclusive slice until either runs out, and gives
  how many it read.
- `getArr` reads elements from a cursor into an array, by lending a slice of all of it to
  `getAll`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Examples.Codec

open Millipede

-- the type of the elements
variable {T : Type}
-- the length of an array
variable {n : Nat}

mp def putAll (w : &mut Writer T) (src : &[T]) requires w.pos + src.len ≤ w.end
    ensures w'.written = w.written ++ src.toList : Unit := do
  for x in src do
    w.put x

/-- A loop over the positions of a slice of `n` elements runs `n` times. -/
theorem range_length (n : Nat) : ({ lo := 0, hi := n } : Range usize).toList.length = n := by
  simp [Range.toList]

/-- An element of a slice read in the body is the element of its list. -/
theorem getElem_toVector {α : Type} (s : Slice α) (i : Nat) (h : i < s.len) :
    s.toVector[i] = s.toList[i] := by
  simp [Slice.toVector]

mp prove putAll by
  intro T w_data w src
  vcgen [putAll, putAll.Pre, putAll.Post] invariants
    · fun pref _ (s : Option Empty × Arr T w_data.len × Window w.lo w.hi) =>
        s.2.2.lo = w.lo + pref.length ∧ s.2.2.hi = w.hi ∧
        written s.2.1.toList s.2.2.lo = written w_data.toList w.lo ++ src.toList.take pref.length
  -- the loop over the positions of `src` has written the elements before the current one, and
  -- has room for the current one
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [range_length, getElem_toVector] at *
  all_goals grind [putAll.Pre, putAll.Post, List.take_succ_eq_append_getElem]

mp def putArr (w : &mut Writer T) (a : &(Arr T n)) requires w.pos + n ≤ w.end ∧ n ≤ sizeMax
    ensures w'.written = w.written ++ a.toList : Unit := do
  putAll (&mut w) (&a[0...<n])

mp def getAll (c : &mut Cursor T) (dst : &mut [T]) ensures result ≤ dst.len : usize := do
  let mut k : usize := 0
  for x in &mut dst do
    if c.len == 0 then break
    x := c.peek
    c.advance 1
    k := k + 1
  k

mp prove getAll by
  intro T c_data c dst
  vcgen [getAll, getAll.Pre, getAll.Post] invariants
    · fun pref _ (s : Option Empty × Window c.lo c.hi × Arr T dst.len × usize) =>
        s.2.2.2 ≤ pref.length
  -- the count is at most the number of elements the loop has passed, also after a `break`, whose
  -- invariant is that of the whole loop
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [range_length] at *
  all_goals grind [getAll.Pre, getAll.Post]

mp def getArr (c : &mut Cursor T) (a : &mut (Arr T n)) requires n ≤ sizeMax
    ensures result ≤ n : usize := do
  getAll (&mut c) (&mut a[0...<n])

end Millipede.Examples.Codec

mp unit
