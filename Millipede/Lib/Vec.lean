module

public import Millipede.Meta

/-!
# Vectors of bounded length

A `Vec T n` holds at most `n` elements of type `T` in an array, with the number it holds in a word
and its invariant as one ghost field. A word rather than a size counts the elements, so a vector
holds no `usize` and is itself a valid element type, which lets a `Vec (Vec UInt8 64) 16` or a
ring of vectors be written. Every contract speaks of `Vec.toList`, the elements held in order, so
a caller's proofs are proofs about lists:

- `push` appends, `pop` removes the last element, and `clear` and `truncate` shorten the list;
- `get` and `set` read and write one element, `insertAt` and `removeAt` insert or remove one and
  move the elements after it, and `swapRemove` removes one by moving the last into its place,
  which costs no loop when the order does not matter.

A value to store is passed by shared reference, because a parameter passed by value is at most
one word wide and an element may be wider. The operations that move elements, `insertAt` and
`removeAt`, each prove their loop by a pointwise invariant over the array, which
`Vec.take_insertIdx` and `Vec.take_eraseIdx` turn into the list operation.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-- At most `n` elements of type `T`, the first `count` of `data`. This is data with one ghost
field. -/
public structure Vec (T : Type) (n : Nat) where
  /-- the elements, of which the first `count` are held -/
  data : Arr T n
  /-- the number of elements held -/
  count : UInt64
  /-- they fit the array, whose length is a size -/
  fits : count.toNat ≤ n ∧ n ≤ sizeMax
  deriving Data

namespace Vec

-- the type of the elements
variable {T : Type}
-- the most elements a vector holds
variable {n : Nat}

/-- The elements a vector holds, in order. -/
@[expose]
public def toList (v : Vec T n) : List T :=
  v.data.toList.take v.count.toNat

/-- A vector holds at most `n` elements. -/
public theorem length_toList_le (v : Vec T n) : v.toList.length ≤ n := by simp [toList, v.fits.1]

grind_pattern length_toList_le => v.toList

/-- Two lists that each end in one element are equal only when their prefixes and their last
elements are, which a caller needs to read `pop` after `push`. -/
@[grind →]
public theorem append_singleton_inj {α : Type} {l l' : List α} {a b : α}
    (h : l ++ [a] = l' ++ [b]) : l = l' ∧ a = b := by simpa using List.append_inj' h rfl

/-! The representation, which the proofs of this module unfold and a caller never sees. -/

theorem toList_eq (v : Vec T n) : v.toList = v.data.toList.take v.count.toNat :=
  rfl

theorem length_toList (v : Vec T n) : v.toList.length = v.count.toNat := by simp [toList, v.fits.1]

theorem getElem_toList (v : Vec T n) (i : Nat) (h : i < v.toList.length) :
    v.toList[i] = v.data[i]'(by grind [length_toList]) := by simp [toList]

attribute [local grind =] toList_eq length_toList getElem_toList

grind_pattern fits => toList self

/-- Writing the element just above the first `k` of an array and taking one more appends it. -/
theorem take_set_succ {a : Arr T n} {k m : Nat} {x : T} (h : k < n) (hm : m = k + 1) :
    (a.set k x h).toList.take m = a.toList.take k ++ [x] := by
  subst hm
  have hle : (a.toList.take k).length ≤ k := by
    simp
    omega
  rw [Vector.toList_set, List.take_add_one, List.take_set, List.set_eq_of_length_le hle]
  simp [h]

/-- The first `k` elements of an array and its element `k` are its first `k + 1`. -/
theorem take_append_getElem (a : Arr T n) (k m : Nat) (h : k < n) (hm : m = k + 1) :
    a.toList.take k ++ [a[k]] = a.toList.take m := by
  subst hm
  simp [List.take_add_one, h]

/-- Writing an element of an array writes it in every prefix. -/
theorem take_set (a : Arr T n) (k m : Nat) (x : T) (h : k < n) :
    (a.set k x h).toList.take m = (a.toList.take m).set k x := by
  simp [Vector.toList_set, List.take_set]

attribute [local grind =] take_set_succ take_set

grind_pattern take_append_getElem => a.toList.take k ++ [a[k]], a.toList.take m

/-- Pointwise relation saying `b` shifts elements `[i, c - 1)` of `a` down by one. This is
proof-only evidence. -/
private structure EraseShifted (a b : Arr T n) (c i : Nat) : Prop where
  /-- the removed index lies within the live prefix -/
  inRange : i < c
  /-- every element from `i` to `c - 2` reads its successor in `a` -/
  elems : ∀ p, b[p]? = if i ≤ p ∧ p < c - 1 then a[p + 1]? else a[p]?

/-- Pointwise relation saying `b` shifts elements `[i, c)` of `a` up by one and stores `x` at `i`.
This is proof-only evidence. -/
private structure InsertShifted (a b : Arr T n) (c i : Nat) (x : T) : Prop where
  /-- the insertion index lies at or within the live prefix -/
  inRange : i ≤ c
  /-- elements above `i` up to `c` read their predecessor in `a`, and index `i` holds `x` -/
  elems : ∀ p, b[p]? = if i < p ∧ p ≤ c then a[p - 1]? else if p = i then some x else a[p]?

/-- An array whose elements from `i` on are those of `a` moved down by one, up to `c - 1`, holds
in its first `c - 1` the first `c` of `a` without element `i`. -/
theorem take_eraseIdx {a b : Arr T n} {c i : Nat} (h : EraseShifted a b c i) :
    b.toList.take (c - 1) = (a.toList.take c).eraseIdx i := by
  have hi := h.inRange
  apply List.ext_getElem?
  intro p
  have hp := h.elems p
  simp only [List.getElem?_take, List.getElem?_eraseIdx, Vector.getElem?_toList] at *
  grind

/-- An array whose elements from `i + 1` to `c` are those of `a` moved up by one, and whose
element `i` is `x`, holds in its first `c + 1` the first `c` of `a` with `x` inserted at `i`. -/
theorem take_insertIdx {a b : Arr T n} {c i : Nat} {x : T} (h : InsertShifted a b c i x) :
    b.toList.take (c + 1) = (a.toList.take c).insertIdx i x := by
  have hi := h.inRange
  apply List.ext_getElem?
  intro p
  have hp := h.elems p
  simp only [List.getElem?_take, List.getElem?_insertIdx, Vector.getElem?_toList] at *
  grind

/-- Moving the element `c - 1` of an array to `i` and keeping the first `c - 1` sets element `i`
of the first `c` to their last and drops the last. -/
theorem take_swap {a : Arr T n} {c i : Nat} {d : T} (hc : c ≤ n) (hi : i < c) :
    (a.set i (a[c - 1]'(by omega)) (by omega)).toList.take (c - 1) =
      ((a.toList.take c).set i ((a.toList.take c).getLastD d)).dropLast := by
  have hlast : (a.toList.take c).getLastD d = a[c - 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_take]
    simp [show c ≠ 0 by omega, show c - 1 < n by omega]
  rw [hlast]
  apply List.ext_getElem
  · simp
    omega
  · intro j _ _
    simp only [Vector.toList_set, List.getElem_take, List.getElem_set, List.getElem_dropLast,
      Vector.getElem_toList]

/-! The operations. -/

public mp def len (v : &(Vec T n)) ensures result = v.toList.length : usize := v.count.toUsize

public mp def get (v : &(Vec T n)) (i : usize) requires i < v.toList.length ensures
  v.toList[i]? = some result : T := v.data[i]

mp def set (v : &mut (Vec T n)) (i : usize) (x : &T) requires i < v.toList.length ensures
  v'.toList = v.toList.set i x : Unit := do
  v.data[i] := x

public mp def push (v : &mut (Vec T n)) (x : &T) requires v.toList.length < n ensures
  v'.toList = v.toList ++ [x] : Unit := do
  v.data[v.count.toUsize] := x
  v.count := v.count + 1

public mp def pop (v : &mut (Vec T n)) requires 0 < v.toList.length ensures
  v'.toList ++ [result] = v.toList : T := do
  v.count := v.count - 1
  v.data[v.count.toUsize]

set_option mp.autoProve false in
public mp def clear (v : &mut (Vec T n)) ensures v'.toList = [] : Unit := do
  v.count := 0

mp prove clear by
  intro T n v
  have := v.fits
  vcgen [clear, clear.Pre, clear.Post] <;> simp_all [clear.Post, toList_eq]

mp def truncate (v : &mut (Vec T n)) (k : usize) ensures v'.toList = v.toList.take k : Unit := do
  if k < v.count.toUsize then
    v.count := k.toUInt64

set_option mp.autoProve false in
mp def swapRemove (v : &mut (Vec T n)) (i : usize) requires i < v.toList.length ensures
  v.toList[i]? = some result ∧ v'.toList = (v.toList.set i (v.toList.getLastD result)).dropLast :
  T := do
  let last := v.count - 1
  let r := v.data[i]
  v.data[i] := v.data[last.toUsize]
  v.count := last
  r

mp prove swapRemove by
  intro T n v i
  have := v.fits
  vcgen [swapRemove, swapRemove.Pre, swapRemove.Post]
  -- the last element moves to `i`, which `take_swap` states of the list
  case vc1 =>
    have hc : (v.count - 1).toNat = v.count.toNat - 1 := by grind
    have hi : i < v.count.toNat := by grind [swapRemove.Pre]
    simp only [swapRemove.Post, toList_eq, hc]
    exact ⟨by grind, take_swap (by grind) hi⟩
  all_goals grind [swapRemove.Pre]

set_option mp.autoProve false in
public mp def removeAt (v : &mut (Vec T n)) (i : usize) requires i < v.toList.length ensures
  v.toList[i]? = some result ∧ v'.toList = v.toList.eraseIdx i : T := do
  let r := v.data[i]
  let c := v.count.toUsize
  -- after the iterations from `i` that ran, each of their elements holds its successor
  for j in i...<min (c - 1) n
      invariant pref _ =>
      v'.count = v.count ∧
        ∀ p,
          v'.data[p]? =
            if i ≤ p ∧ p < min (i + pref.length) (c - 1) then v.data[p + 1]? else v.data[p]? do
    v.data[j] := v.data[j + 1]
  v.count := v.count - 1
  r

mp prove removeAt by
  mp_vcgen
  all_goals have := v.fits
  -- after the loop the elements above `i` have moved down by one
  mp_case loop_exit =>
    have hc : (v'.count - 1).toNat = v.count.toNat - 1 := by grind
    have hi : i < v.count.toNat := by grind [removeAt.Pre]
    simp only [removeAt.Post, toList_eq, hc]
    refine ⟨by grind, take_eraseIdx ⟨hi, fun p => ?_⟩⟩
    simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat_usize] at hinv
    rw [hinv.2 p]
    grind
  -- each iteration moves one more element, and the loop's tests keep the indices in range
  all_goals try have := Range.split_eq hsplit
  all_goals
    try
      simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat_usize,
        Scalar.toNat_u64, removeAt.Pre, length_toList] at *
  all_goals grind [Vector.getElem?_set]

set_option mp.autoProve false in
public mp def insertAt (v : &mut (Vec T n)) (i : usize) (x : &T) requires
  i ≤ v.toList.length ∧ v.toList.length < n ensures v'.toList = v.toList.insertIdx i x : Unit := do
  let c := v.count.toUsize
  -- after `k` iterations the top `k` elements from `i` on have moved up by one
  for j in 0...<min (c - i) n
      invariant pref _ =>
      v'.count = v.count ∧
        ∀ p,
          v'.data[p]? =
            if c - min pref.length (c - i) < p ∧ p ≤ c then v.data[p - 1]? else v.data[p]? do
    v.data[c - j] := v.data[c - j - 1]
  v.data[i] := x
  v.count := v.count + 1

mp prove insertAt by
  mp_vcgen
  all_goals have := v.fits
  -- after the loop every element from `i` on has moved up by one, and `x` is written at `i`
  mp_case loop_exit =>
    have hc : (v'.count + 1).toNat = v.count.toNat + 1 := by grind
    have hi : i ≤ v.count.toNat := by grind [insertAt.Pre]
    simp only [insertAt.Post, toList_eq, hc]
    refine take_insertIdx ⟨hi, fun p => ?_⟩
    simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat_usize] at hinv
    rw [Vector.getElem?_set, hinv.2 p]
    grind
  -- each iteration moves one more element, and the loop's tests keep the indices in range
  all_goals try have := Range.split_eq hsplit
  all_goals
    try
      simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat_usize,
        Scalar.toNat_u64, insertAt.Pre, length_toList] at *
  all_goals grind [Vector.getElem?_set]

end Vec

end Millipede.Lib

mp unit
