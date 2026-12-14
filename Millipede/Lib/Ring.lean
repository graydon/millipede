module

public import Millipede.Meta

/-!
# Ring buffers

A `Ring T n` is a queue of at most `n` elements of type `T`, held in an array from the element
`head` on, wrapping around at the end of the array. Every contract speaks of `Ring.toList`, the
elements from the front to the back, so a caller's proofs about the queue are proofs about lists:

- `pushBack` appends an element at the back, and `popFront` removes the one at the front;
- `peekFront` reads the front, `get` reads the element `i` places behind it, and `len` counts them;
- `clear` empties the queue.

Like a vector, a ring counts with words, so it holds no `usize` and may be an element of another
container, and it takes a value to store by shared reference.

The wraparound is proved once. `Ring.slot h k n` is the array position `k` places after position
`h`, and the function `index` computes it without a division and without passing `n`, so no
sum overflows. The model is the list of the array's elements at the slots of `0` to `count - 1`
from `head`, and each operation's proof compares positions with `slot_eq`, which states
the slot as a plain sum or difference that `omega` reads.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Lib

/-- A queue of at most `n` elements of type `T`, the `count` elements of `data` from `head` on,
wrapping around at the end. This is data with one ghost field. -/
structure Ring (T : Type) (n : Nat) where
  /-- the elements, of which `count` from `head` on are held -/
  data : Arr T n
  /-- the position of the front element -/
  head : UInt64
  /-- the number of elements held -/
  count : UInt64
  /-- the front is a position of the array, the elements fit it, and its length is a size -/
  fits : head.toNat < n ∧ count.toNat ≤ n ∧ n ≤ sizeMax
  deriving Data

namespace Ring

-- the type of the elements
variable {T : Type}
-- the most elements a ring holds
variable {n : Nat}

/-- The array position `k` places after position `h` in an array of `n` elements, for `h` below
`n` and `k` at most `n`. -/
def slot (h k n : Nat) : Nat := if h + k < n then h + k else h + k - n

/-- The slot as a sum or a difference, which `omega` reads. -/
theorem slot_eq (h k n : Nat) : slot h k n = if h + k < n then h + k else h + k - n := rfl

/-- A slot of positions below `n` is a position of the array. -/
theorem slot_lt {h k n : Nat} (hh : h < n) (hk : k ≤ n) : slot h k n < n := by
  unfold slot; split <;> omega

/-- The elements a ring holds, from the front to the back. -/
def toList (r : Ring T n) : List T :=
  List.ofFn (n := r.count.toNat) fun k =>
    r.data[slot r.head.toNat k n]'(slot_lt r.fits.1 (by have := r.fits; omega))

/-- A ring holds at most `n` elements. -/
theorem length_toList_le (r : Ring T n) : r.toList.length ≤ n := by
  simp [toList, r.fits.2.1]

grind_pattern length_toList_le => r.toList

/-! The representation, which the proofs of this module unfold and a caller never sees. -/

theorem length_toList (r : Ring T n) : r.toList.length = r.count.toNat := by
  simp [toList]

/-- Element `k` of the list is the array's element at the slot `k` after the front. -/
theorem getElem?_toList (r : Ring T n) (k : Nat) :
    r.toList[k]? = if k < r.count.toNat then r.data[slot r.head.toNat k n]? else none := by
  have := r.fits
  split
  · rw [Vector.getElem?_eq_getElem (slot_lt this.1 (by omega))]
    simp [toList, *]
  · simp [toList]; omega

attribute [local grind =] slot_eq length_toList getElem?_toList

/-- The front of a ring that holds an element is the element at `head`. -/
theorem head?_toList (r : Ring T n) (h : 0 < r.count.toNat) :
    r.toList.head? = some (r.data[r.head.toNat]'r.fits.1) := by
  rw [List.head?_eq_getElem?, getElem?_toList]
  simp [h, slot, r.fits.1]

/-- Writing `x` at the slot `count` after the front and counting one more appends `x`. -/
theorem toList_push (r s : Ring T n) (x : T) (hc : r.count.toNat < n)
    (hdata : s.data = r.data.set (slot r.head.toNat r.count.toNat n) x
      (slot_lt r.fits.1 (Nat.le_of_lt hc)))
    (hhead : s.head = r.head) (hcount : s.count.toNat = r.count.toNat + 1) :
    s.toList = r.toList ++ [x] := by
  have := r.fits
  apply List.ext_getElem?
  intro k
  rw [getElem?_toList, List.getElem?_append, getElem?_toList, hdata, hhead, hcount,
    Vector.getElem?_set, length_toList]
  simp only [slot]
  grind

/-- Moving the front one slot on and counting one fewer removes the front. -/
theorem toList_pop (r s : Ring T n) (h : 0 < r.count.toNat) (hdata : s.data = r.data)
    (hhead : s.head.toNat = slot r.head.toNat 1 n)
    (hcount : s.count.toNat = r.count.toNat - 1) :
    r.toList = r.data[r.head.toNat]'r.fits.1 :: s.toList := by
  have := r.fits
  apply List.ext_getElem?
  intro k
  cases k with
  | zero => rw [getElem?_toList]; simp [h, slot, this.1]
  | succ k =>
    rw [getElem?_toList, List.getElem?_cons_succ, getElem?_toList, hdata, hhead, hcount]
    simp only [slot]
    grind

grind_pattern fits => toList self
grind_pattern fits => self.head
grind_pattern fits => self.count

/-! The operations. -/

mp def len (r : &(Ring T n)) ensures result = r.toList.length : usize := r.count.toUsize

-- the position `k` places after the front, which wraps around without a sum above `n`
mp def index (r : &(Ring T n)) (k : usize) requires k ≤ n
    ensures result = slot r.head.toNat k n : usize := do
  let h := r.head.toUsize
  if k < n - h then h + k else k - (n - h)

mp def get (r : &(Ring T n)) (i : usize) requires i < r.toList.length
    ensures r.toList[i]? = some result : T := r.data[index (&r) i]

set_option mp.autoProve false in
mp def peekFront (r : &(Ring T n)) requires 0 < r.toList.length
    ensures r.toList.head? = some result : T := r.data[r.head.toUsize]

set_option mp.autoProve false in
mp def pushBack (r : &mut (Ring T n)) (x : &T) requires r.toList.length < n
    ensures r'.toList = r.toList ++ [x] : Unit := do
  r.data[index (&r) r.count.toUsize] := x
  r.count := r.count + 1

set_option mp.autoProve false in
mp def popFront (r : &mut (Ring T n)) requires 0 < r.toList.length
    ensures r.toList = result :: r'.toList : T := do
  let x := r.data[r.head.toUsize]
  r.head := (index (&r) 1).toUInt64
  r.count := r.count - 1
  x

mp prove peekFront by
  intro T n r
  vcgen [peekFront, peekFront.Pre, peekFront.Post]
  case vc1 => exact head?_toList r (by grind [peekFront.Pre])
  all_goals grind [peekFront.Pre]

mp prove pushBack by
  intro T n r x
  vcgen [pushBack, pushBack.Pre, pushBack.Post]
  -- `x` is written at the slot `count` after the front, which `toList_push` reads
  case vc2 _ _ _ k hk _ _ _ =>
    simp only [index.Post] at hk
    subst hk
    exact toList_push _ _ _ (by grind [pushBack.Pre]) rfl rfl (by grind)
  all_goals grind [pushBack.Pre, index.Pre, index.Post]

mp prove popFront by
  intro T n r
  vcgen [popFront, popFront.Pre, popFront.Post]
  -- the front moves one slot on, which `toList_pop` reads
  case vc2 _ _ _ _ k hk hk' _ _ _ =>
    simp only [index.Post] at hk
    exact toList_pop _ _ (by grind [popFront.Pre]) rfl (by grind) (by grind)
  all_goals grind [popFront.Pre, index.Pre, index.Post]

mp def clear (r : &mut (Ring T n)) ensures r'.toList = [] : Unit := do
  r.count := 0

end Ring

end Millipede.Lib

mp unit
