module

public import Millipede.Examples.Features.StackA

/-!
# A generic stack

`Stack T n` holds at most `n` elements of type `T` in an array, with the number held and the
ghost fact that it fits. Its type and size parameters give its layout, so `Stack UInt64 32` is an
array of 32 words and a size, and its `Data` instance takes the one of `T`. The contracts of
`push`, `pop`, `peek` and `size` speak of `toList`, the elements held from the bottom up, and are
proved once for every element type and length. `push` writes through `put` of `StackA` at its own
type and length, and `tryPush` calls `size` and `push` in the same way, so each of their instances
calls the instances of those functions at the same arguments.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Examples.Stack

/-- A stack of at most `n` elements of type `T`, the first `len` of `data` from the bottom up. -/
public structure Stack (T : Type) (n : Nat) where
  /-- the elements, of which the first `len` are held -/
  data : Arr T n
  /-- the number of elements held -/
  len : usize
  /-- they fit the array, whose length is a size, so one more than any number held is one too -/
  fits : len ≤ n ∧ n ≤ sizeMax
  deriving Data

-- the type of the elements
variable {T : Type}
-- the most elements a stack holds
variable {n : Nat}

/-- The elements a stack holds, from the bottom up. -/
@[expose] public def Stack.toList (s : Stack T n) : List T := s.data.toList.take s.len

/-- The elements of a stack are the first `len` of its array. -/
@[grind =] public theorem Stack.toList_eq (s : Stack T n) : s.toList = s.data.toList.take s.len := rfl

/-- A stack holds as many elements as its length says. -/
@[grind =] public theorem Stack.length_toList (s : Stack T n) : s.toList.length = s.len := by
  simp [Stack.toList, s.fits.1]

/-- Writing the element just above the first `k` of a list and taking one more appends it. -/
@[grind =] public theorem take_set_succ (l : List T) (k : Nat) (x : T) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp; omega)]
  simp [h]

/-- The first `k - 1` elements of an array and its element `k - 1` are its first `k`. -/
@[grind =] public theorem take_pred_append (a : Arr T n) (k : Nat) (h : k - 1 < n) (pos : 0 < k) :
    a.toList.take (k - 1) ++ [a[k - 1]] = a.toList.take k := by
  have := List.take_concat_get (l := a.toList) (i := k - 1) (by simpa using h)
  simpa [Nat.sub_add_cancel pos] using this

/-- The last of the first `k` elements of an array is its element `k - 1`. -/
@[grind =] public theorem getLast?_take_arr (a : Arr T n) (k : Nat) (h : k - 1 < n) (pos : 0 < k) :
    (a.toList.take k).getLast? = some a[k - 1] := by
  simp [List.getLast?_take, Nat.pos_iff_ne_zero.mp pos, h]

public mp def size (s : &(Stack T n)) ensures result = s.toList.length : usize := s.len

public mp def push (s : &mut (Stack T n)) (x : T) requires s.toList.length < n
    ensures s'.toList = s.toList ++ [x] : Unit := do
  put (&mut s.data) s.len x
  s.len := s.len + 1

public mp def pop (s : &mut (Stack T n)) requires 0 < s.toList.length
    ensures s'.toList ++ [result] = s.toList : T := do
  s.len := s.len - 1
  s.data[s.len]

public mp def peek (s : &(Stack T n)) requires 0 < s.toList.length
    ensures s.toList.getLast? = some result : T := s.data[s.len - 1]

public mp def tryPush (s : &mut (Stack T n)) (x : T)
    ensures (result = true ∧ s'.toList = s.toList ++ [x]) ∨ (result = false ∧ s' = s) :
    Bool := do
  if size (&s) < n then
    push (&mut s) x
    true
  else
    false

end Millipede.Examples.Stack

mp unit
