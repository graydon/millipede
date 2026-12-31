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

namespace Millipede.Lib

/-- A queue of at most `n` elements of type `T`, the `count` elements of `data` from `head` on,
wrapping around at the end. This is data with one ghost field. -/
public structure Ring (T : Type) (n : Nat) where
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

/-- The array position `k` places after position `h` in an array of `n` elements, for `h` below
`n` and `k` at most `n`. -/
@[expose]
public def slot (h k n : Nat) : Nat :=
  if h + k < n then h + k else h + k - n

/-- The slot as a sum or a difference, which `omega` reads. -/
theorem slot_eq (h k n : Nat) : slot h k n = if h + k < n then h + k else h + k - n :=
  rfl

/-- A slot of positions below `n` is a position of the array, proved by splitting on wraparound. -/
public theorem slot_lt {h k n : Nat} (hh : h < n) (hk : k ≤ n) : slot h k n < n := by
  unfold slot
  split <;> omega

-- the type of the elements
variable {T : Type}
-- the most elements a ring holds
variable {n : Nat}

/-- The elements a ring holds, from the front to the back. -/
@[expose]
public def toList (r : Ring T n) : List T :=
  List.ofFn (n := r.count.toNat) fun k =>
    r.data[slot r.head.toNat k n]'(slot_lt r.fits.1
        (by
          have := r.fits; omega))

/-- A ring holds at most `n` elements, directly from the `fits` invariant. -/
public theorem length_toList_le (r : Ring T n) : r.toList.length ≤ n := by simp [toList, r.fits.2.1]

grind_pattern length_toList_le => r.toList

/-! The representation, which the proofs of this module unfold and a caller never sees. -/

theorem length_toList (r : Ring T n) : r.toList.length = r.count.toNat := by simp [toList]

/-- Element `k` of the list is the array's element at the slot `k` after the front. -/
theorem getElem?_toList (r : Ring T n) (k : Nat) :
    r.toList[k]? = if k < r.count.toNat then r.data[slot r.head.toNat k n]? else none := by
  have := r.fits
  split
  · rw [Vector.getElem?_eq_getElem (slot_lt this.1 (by omega))]
    simp [toList, *]
  · simp [toList]
    omega

attribute [local grind =] slot_eq length_toList getElem?_toList

/-- The front of a ring that holds an element is the element at `head`. -/
theorem head?_toList (r : Ring T n) (h : 0 < r.count.toNat) :
    r.toList.head? = some (r.data[r.head.toNat]'r.fits.1) := by
  rw [List.head?_eq_getElem?, getElem?_toList]
  simp [h, slot, r.fits.1]

/-- Evidence that ring `s` arises from `r` by storing `x` at the back slot and incrementing
`count`. This is proof-only evidence. -/
private structure PushStep (r s : Ring T n) (x : T) : Prop where
  /-- `r` has room for another element -/
  hasRoom : r.count.toNat < n
  /-- `s.data` writes `x` at the slot `r.count` places after `r.head` -/
  dataEq :
    s.data =
      r.data.set (slot r.head.toNat r.count.toNat n) x (slot_lt r.fits.1 (Nat.le_of_lt hasRoom))
  /-- the front position is unchanged -/
  headEq : s.head = r.head
  /-- the count increases by one -/
  countEq : s.count.toNat = r.count.toNat + 1

/-- Evidence that ring `s` arises from non-empty ring `r` by advancing `head` one slot and
decrementing `count`. This is proof-only evidence. -/
private structure PopStep (r s : Ring T n) : Prop where
  /-- `r` holds at least one element -/
  nonEmpty : 0 < r.count.toNat
  /-- the backing array is unchanged -/
  dataEq : s.data = r.data
  /-- the front position advances by one slot with wraparound -/
  headEq : s.head.toNat = slot r.head.toNat 1 n
  /-- the count decreases by one -/
  countEq : s.count.toNat = r.count.toNat - 1

/-- Writing `x` at the slot `count` after the front and counting one more appends `x`. -/
theorem toList_push {r s : Ring T n} {x : T} (h : PushStep r s x) : s.toList = r.toList ++ [x] := by
  have := r.fits
  have hc := h.hasRoom
  apply List.ext_getElem?
  intro k
  rw [getElem?_toList, List.getElem?_append, getElem?_toList, h.dataEq, h.headEq, h.countEq,
    Vector.getElem?_set, length_toList]
  simp only [slot]
  grind

/-- Moving the front one slot on and counting one fewer removes the front. -/
theorem toList_pop {r s : Ring T n} (h : PopStep r s) :
    r.toList = r.data[r.head.toNat]'r.fits.1 :: s.toList := by
  have := r.fits
  have hne := h.nonEmpty
  apply List.ext_getElem?
  intro k
  cases k with
  | zero =>
    rw [getElem?_toList]
    simp [hne, slot, this.1]
  | succ
    k =>
    rw [getElem?_toList, List.getElem?_cons_succ, getElem?_toList, h.dataEq, h.headEq, h.countEq]
    simp only [slot]
    grind

grind_pattern fits => toList self

grind_pattern fits => self.head

grind_pattern fits => self.count

/-! The operations. -/

public mp def len (r : &(Ring T n)) ensures result = r.toList.length : usize := r.count.toUsize

-- the position `k` places after the front, which wraps around without a sum above `n`
mp def index (r : &(Ring T n)) (k : usize) requires k ≤ n ensures result = slot r.head.toNat k n :
  usize := do
  let h := r.head.toUsize
  if k < n - h then
    h + k
  else
    k - (n - h)

public mp def get (r : &(Ring T n)) (i : usize) requires i < r.toList.length ensures
  r.toList[i]? = some result : T := r.data[index (&r) i]

set_option mp.autoProve false in
public mp def peekFront (r : &(Ring T n)) requires 0 < r.toList.length ensures
  r.toList.head? = some result : T := r.data[r.head.toUsize]

set_option mp.autoProve false in
public mp def pushBack (r : &mut (Ring T n)) (x : &T) requires r.toList.length < n ensures
  r'.toList = r.toList ++ [x] : Unit := do
  r.data[index (&r) r.count.toUsize] := x
  r.count := r.count + 1

set_option mp.autoProve false in
public mp def popFront (r : &mut (Ring T n)) requires 0 < r.toList.length ensures
  r.toList = result :: r'.toList : T := do
  let x := r.data[r.head.toUsize]
  r.head := (index (&r) 1).toUInt64
  r.count := r.count - 1
  x

mp prove peekFront by
  mp_vcgen
  case post => exact head?_toList r (by grind [peekFront.Pre])
  all_goals grind [peekFront.Pre]

mp prove pushBack by
  mp_vcgen
  -- `x` is written at the slot `count` after the front, which `toList_push` reads
  case post =>
    simp only [index.Post] at h_index
    subst h_index
    exact toList_push ⟨by grind [pushBack.Pre], rfl, rfl, by grind⟩
  all_goals grind [pushBack.Pre, index.Pre, index.Post]

mp prove popFront by
  mp_vcgen
  -- the front moves one slot on, which `toList_pop` reads
  case post =>
    simp only [index.Post] at h_index
    exact toList_pop ⟨by grind [popFront.Pre], rfl, by grind, by grind⟩
  all_goals grind [popFront.Pre, index.Pre, index.Post]

public mp def clear (r : &mut (Ring T n)) ensures r'.toList = [] : Unit := do
  r.count := 0

end Ring

end Millipede.Lib

mp unit
