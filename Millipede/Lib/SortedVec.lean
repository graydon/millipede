module

public import Millipede.Lib.Vec

/-!
# Sorted vectors

A `SortedVec T n` holds at most `n` entries, each a word key with a value of type `T`, in order of
their keys, which suits a timer queue ordered by deadline or a table searched by an identifier.
It is a `Vec (Keyed T) n` with the ghost field that its list is sorted, so the order is a fact
wherever a sorted vector is read and an obligation only inside this module. Every contract speaks
of `SortedVec.toList`, the entries in order:

- `insert` puts an entry after every entry whose key is at most its own, at the position
  `Keyed.rank` gives, so entries with equal keys leave in the order they came;
- `upperBound` finds that position by binary search, and `find` the first entry with a given key;
- `get`, `len`, `remove`, `popFirst` and `clear` read and shorten the list as a vector's do.

Binary search runs at most 32 rounds, since a size is below `2^32` and each round halves the range
left, so its cost is a constant. Its proof keeps the range's length times two to the number of
rounds below the length of the list, which ends the range in a single position, and
`Keyed.rank_eq_of_split` turns that position into the rank. `Keyed.sorted_insertIdx` and
`Keyed.sorted_eraseIdx` keep the list sorted.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-- A value of type `T` with a word key. This is data. -/
public structure Keyed (T : Type) where
  /-- the key the entries are ordered by -/
  key : UInt64
  /-- the value -/
  val : T
  deriving Data

namespace Keyed

-- the type of the values
variable {T : Type}

/-- Entries in order of their keys, equal keys allowed. -/
@[expose]
public def Sorted (l : List (Keyed T)) : Prop :=
  l.Pairwise (fun a b => a.key ≤ b.key)

/-- Whether a list is sorted is decided by comparing its keys, so a checked constructor can test
it. -/
public instance (l : List (Keyed T)) : Decidable (Sorted l) :=
  inferInstanceAs (Decidable (l.Pairwise (fun a b => a.key ≤ b.key)))

/-- The number of entries whose key is at most `k`, which in a sorted list is the position just
after the last of them. -/
@[expose]
public def rank (l : List (Keyed T)) (k : Nat) : Nat :=
  l.countP (fun e => e.key.toNat ≤ k)

/-- Indices and proofs witnessing that entry `a` sits at or before entry `b` in list `l`. This is
a mix of data (`loIdx`, `hiIdx`) and proof-only evidence (`le`, `loAt`, `hiAt`). -/
private structure OrderedAt (l : List (Keyed T)) (a b : Keyed T) where
  /-- index of the earlier entry -/
  loIdx : Nat
  /-- index of the later entry -/
  hiIdx : Nat
  /-- the earlier index is at most the later index -/
  le : loIdx ≤ hiIdx
  /-- the earlier entry sits at `loIdx` -/
  loAt : l[loIdx]? = some a
  /-- the later entry sits at `hiIdx` -/
  hiAt : l[hiIdx]? = some b

/-- In a sorted list an entry's key is at most the key of every later entry. -/
theorem Sorted.key_le {l : List (Keyed T)} (hs : Sorted l) {a b : Keyed T} (h : OrderedAt l a b) :
    a.key.toNat ≤ b.key.toNat := by
  rcases Nat.lt_or_eq_of_le h.le with hij | heq
  · obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp h.loAt
    obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.mp h.hiAt
    have hle := List.pairwise_iff_getElem.mp hs h.loIdx h.hiIdx hi hj hij
    rw [ha, hb] at hle
    exact UInt64.le_iff_toNat_le.mp hle
  · have hsame : l[h.hiIdx]? = some a := by
      rw [← heq]
      exact h.loAt
    have heqab : a = b := Option.some.inj (hsame.symm.trans h.hiAt)
    rw [heqab]
    exact Nat.le_refl _

/-- In a non-empty sorted list the first entry's key is at most every later entry's key. -/
@[grind →]
public theorem Sorted.head_le {a : Keyed T} {l : List (Keyed T)} (hs : Sorted (a :: l))
    {e : Keyed T} (he : e ∈ l) : a.key ≤ e.key :=
  (List.pairwise_cons.mp hs).1 e he

/-- The rank is at most the length of the list. -/
public theorem rank_le (l : List (Keyed T)) (k : Nat) : rank l k ≤ l.length :=
  List.countP_le_length

grind_pattern rank_le => rank l k

/-- An entry inserted at its rank is in the list, with the entries that were there. -/
@[grind =]
public theorem mem_insertIdx_rank {l : List (Keyed T)} {k : Nat} {e x : Keyed T} :
    x ∈ l.insertIdx (rank l k) e ↔ x = e ∨ x ∈ l :=
  List.mem_insertIdx (rank_le l k)

/-- Inserting an entry at its rank increases the length by one. -/
@[simp, grind =]
public theorem length_insertIdx_rank {l : List (Keyed T)} (k : Nat) (e : Keyed T) :
    (l.insertIdx (rank l k) e).length = l.length + 1 := by simp [List.length_insertIdx, rank_le]

/-- Inserting an entry at its rank preserves all existing entries with their multiplicities. -/
public theorem perm_insertIdx_rank {l : List (Keyed T)} (k : Nat) (e : Keyed T) :
    (l.insertIdx (rank l k) e).Perm (e :: l) :=
  List.perm_insertIdx e l (rank_le l k)

/-- The empty list is sorted. -/
@[simp, grind .]
public theorem sorted_nil : Sorted ([] : List (Keyed T)) :=
  List.Pairwise.nil

/-- Evidence that index `r` splits `l` between keys at most `k` and keys above `k`. This is
proof-only evidence. -/
private structure RankSplit (l : List (Keyed T)) (k r : Nat) : Prop where
  /-- the split position lies within `l` -/
  leLen : r ≤ l.length
  /-- every entry before `r` has key at most `k` -/
  loLe : ∀ j e, j < r → l[j]? = some e → e.key.toNat ≤ k
  /-- every entry from `r` on has key above `k` -/
  hiGt : ∀ j e, r ≤ j → l[j]? = some e → k < e.key.toNat

/-- A position before which every key is at most `k` and from which every key is above it is the
rank of `k`. -/
theorem rank_eq_of_split {l : List (Keyed T)} {k r : Nat} (h : RankSplit l k r) : rank l k = r := by
  -- the list is its first `r` entries, all counted, and the rest, none counted
  rw [rank, ← List.take_append_drop r l, List.countP_append, List.countP_eq_length.mpr,
    List.countP_eq_zero.mpr]
  · simp [h.leLen]
  · intro e he
    obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_drop] at hget
    have := h.hiGt _ _ (by omega) hget
    simp
    omega
  · intro e he
    obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_take] at hget
    split at hget
    · simpa using h.loLe _ _ (by omega) hget
    · simp at hget

/-- In a sorted list the key after one above `k` is above `k` too, so no entry counts. -/
theorem rank_cons_of_lt {a : Keyed T} {l : List (Keyed T)} (hs : Sorted (a :: l)) {k : Nat}
    (ha : ¬a.key.toNat ≤ k) : rank (a :: l) k = 0 := by
  simp only [Sorted, List.pairwise_cons] at hs
  simp only [rank, List.countP_eq_zero, List.mem_cons]
  rintro e (rfl | he)
  · simpa using ha
  · have hle := hs.1 e he
    simp [UInt64.le_iff_toNat_le] at hle ⊢
    omega

/-- Every entry before the rank of `k` in a sorted list has a key at most `k`, proved by
induction on the list. -/
public theorem take_rank {l : List (Keyed T)} (hs : Sorted l) (k : Nat) :
    ∀ e ∈ l.take (rank l k), e.key.toNat ≤ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a.key.toNat ≤ k
    · simp only [Sorted, List.pairwise_cons] at hs
      simp only [rank, List.countP_cons, ha, decide_true, ite_true, List.take_succ_cons,
        List.mem_cons, forall_eq_or_imp] at ih ⊢
      exact ⟨trivial, ih hs.2⟩
    · simp [rank_cons_of_lt hs ha]

/-- Every entry from the rank of `k` on in a sorted list has a key above `k`, proved by
induction on the list. -/
public theorem drop_rank {l : List (Keyed T)} (hs : Sorted l) (k : Nat) :
    ∀ e ∈ l.drop (rank l k), k < e.key.toNat := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hs' := hs
    simp only [Sorted, List.pairwise_cons] at hs
    by_cases ha : a.key.toNat ≤ k
    · simp only [rank, List.countP_cons, ha, decide_true, ite_true, List.drop_succ_cons] at ih ⊢
      exact ih hs.2
    · simp only [rank_cons_of_lt hs' ha, List.drop_zero, List.mem_cons]
      rintro e (rfl | he)
      · omega
      · have hle := hs.1 e he
        simp [UInt64.le_iff_toNat_le] at hle
        omega

/-- What binary search for the rank of `k` knows after `t` rounds, with `lo` and `hi` the range
left: every entry before `lo` has a key at most `k`, every entry from `hi` on a key above it, and
the range has halved in each round. This is proof-only evidence. -/
public structure Bisect (l : List (Keyed T)) (k lo hi t : Nat) : Prop where
  /-- the lower bound never exceeds the upper bound -/
  loLeHi : lo ≤ hi
  /-- the upper bound lies within the list length -/
  hiLeLen : hi ≤ l.length
  /-- every entry before `lo` has key at most `k` -/
  loLeKey : ∀ j e, j < lo → l[j]? = some e → e.key.toNat ≤ k
  /-- every entry from `hi` on has key above `k` -/
  hiGtKey : ∀ j e, hi ≤ j → l[j]? = some e → k < e.key.toNat
  /-- the remaining interval width has halved `t` times -/
  spanBound : (hi - lo) * 2 ^ t ≤ l.length

/-- Evidence for advancing the lower bound past the midpoint of `[lo, hi)` in a sorted list. This
is proof-only evidence. -/
private structure MidLoStep (l : List (Keyed T)) (k lo hi : Nat) (e : Keyed T) : Prop where
  /-- the list is sorted -/
  sorted : Sorted l
  /-- the interval is non-empty -/
  nonEmpty : lo < hi
  /-- the midpoint entry is `e` -/
  atMid : l[lo + (hi - lo) / 2]? = some e
  /-- the midpoint key is at most `k` -/
  keyLe : e.key.toNat ≤ k

/-- Evidence for pulling the upper bound down to the midpoint of `[lo, hi)` in a sorted list. This
is proof-only evidence. -/
private structure MidHiStep (l : List (Keyed T)) (k lo hi : Nat) (e : Keyed T) : Prop where
  /-- the list is sorted -/
  sorted : Sorted l
  /-- the interval is non-empty -/
  nonEmpty : lo < hi
  /-- the midpoint entry is `e` -/
  atMid : l[lo + (hi - lo) / 2]? = some e
  /-- the midpoint key is above `k` -/
  keyGt : k < e.key.toNat

/-- Before the first round the range is the whole list. -/
theorem bisect_init (l : List (Keyed T)) (k : Nat) : Bisect l k 0 l.length 0 := by
  refine ⟨by omega, by omega, by simp, fun j e hj he => ?_, by simp⟩
  simp [List.getElem?_eq_none hj] at he

/-- The middle of a range that is not empty is a position of the list. -/
theorem bisect_mid {l : List (Keyed T)} {k lo hi t : Nat} (h : Bisect l k lo hi t) (hlt : lo < hi) :
    lo + (hi - lo) / 2 < l.length := by
  have := h.hiLeLen
  omega

/-- Halving a range preserves the bound on its length across one round. -/
theorem bisect_halve {a b c d t : Nat} (h : (b - a) * 2 ≤ c) (hc : c * 2 ^ t ≤ d) :
    (b - a) * 2 ^ (t + 1) ≤ d := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ t) h) hc

/-- A middle entry whose key is at most `k` moves the range's start past it. -/
theorem bisect_lo {l : List (Keyed T)} {k lo hi t : Nat} {e : Keyed T} (h : Bisect l k lo hi t)
    (hs : MidLoStep l k lo hi e) : Bisect l k (lo + (hi - lo) / 2 + 1) hi (t + 1) := by
  have hlt := hs.nonEmpty
  have hle := hs.keyLe
  refine ⟨by omega, h.hiLeLen, fun j a hj ha => ?_, h.hiGtKey, bisect_halve (by omega) h.spanBound⟩
  -- an entry before the middle has a key at most the middle's
  have := hs.sorted.key_le ⟨j, lo + (hi - lo) / 2, by omega, ha, hs.atMid⟩
  omega

/-- A middle entry whose key is above `k` moves the range's end to it. -/
theorem bisect_hi {l : List (Keyed T)} {k lo hi t : Nat} {e : Keyed T} (h : Bisect l k lo hi t)
    (hs : MidHiStep l k lo hi e) : Bisect l k lo (lo + (hi - lo) / 2) (t + 1) := by
  have hlt := hs.nonEmpty
  have hhi := h.hiLeLen
  have hgt := hs.keyGt
  refine ⟨by omega, by omega, h.loLeKey, fun j a hj ha => ?_, bisect_halve (by omega) h.spanBound⟩
  -- an entry from the middle on has a key at least the middle's
  have := hs.sorted.key_le ⟨lo + (hi - lo) / 2, j, hj, hs.atMid, ha⟩
  omega

/-- A round on an empty range leaves it as it is. -/
theorem bisect_done {l : List (Keyed T)} {k lo hi t : Nat} (h : Bisect l k lo hi t)
    (hge : ¬lo < hi) : Bisect l k lo hi (t + 1) := by
  have hlo := h.loLeHi
  refine ⟨hlo, h.hiLeLen, h.loLeKey, h.hiGtKey, ?_⟩
  rw [show hi - lo = 0 by omega]
  simp

/-- After 32 rounds over a list shorter than `2^32` the range is one position, the rank. -/
theorem bisect_rank {l : List (Keyed T)} {k lo hi : Nat} (h : Bisect l k lo hi 32)
    (hl : l.length < 2 ^ 32) : rank l k = lo := by
  have hlo := h.loLeHi
  have hhi := h.hiLeLen
  have hspan := h.spanBound
  have hdiff : hi - lo = 0 := by
    rcases Nat.eq_zero_or_pos (hi - lo) with h0 | h0
    · exact h0
    · have := Nat.mul_le_mul_right (2 ^ 32) h0
      omega
  exact rank_eq_of_split ⟨by omega, h.loLeKey, fun j e hj he => h.hiGtKey j e (by omega) he⟩

/-- Inserting at a position within the list puts the entry between the two parts. -/
theorem insertIdx_eq_take_drop {α : Type} (l : List α) (i : Nat) (x : α) (h : i ≤ l.length) :
    l.insertIdx i x = l.take i ++ x :: l.drop i := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_insertIdx, List.getElem?_append]
  simp only [List.length_take, List.getElem?_take, List.getElem?_cons, List.getElem?_drop]
  grind

/-- Inserting an entry at the rank of its key keeps a list sorted. -/
theorem sorted_insertIdx {l : List (Keyed T)} (hs : Sorted l) (e : Keyed T) :
    Sorted (l.insertIdx (rank l e.key.toNat) e) := by
  -- the entries before the rank have keys at most `e`'s, and those after have larger keys
  rw [insertIdx_eq_take_drop l (rank l e.key.toNat) e (rank_le l e.key.toNat)]
  have ht := take_rank hs e.key.toNat
  have hd := drop_rank hs e.key.toNat
  have hs' := hs
  rw [← List.take_append_drop (rank l e.key.toNat) l] at hs'
  simp only [Sorted, List.pairwise_append, List.pairwise_cons] at hs' ⊢
  refine ⟨hs'.1, ⟨fun b hb => ?_, hs'.2.1⟩, fun a ha b hb => ?_⟩
  · have hlt := hd b hb
    simp [UInt64.le_iff_toNat_le]
    omega
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · have hle := ht a ha
      simp [UInt64.le_iff_toNat_le]
      omega
    · exact hs'.2.2 a ha b hb

/-- Removing an entry keeps a list sorted. -/
theorem sorted_eraseIdx {l : List (Keyed T)} (hs : Sorted l) (i : Nat) : Sorted (l.eraseIdx i) :=
  hs.sublist (List.eraseIdx_sublist l i)

/-- A position before which every key is below `k` and from which every key is at least `k`:
the first position where an entry with key `k` can be. -/
@[expose]
public def Below (l : List (Keyed T)) (k i : Nat) : Prop :=
  (∀ e ∈ l.take i, e.key.toNat < k) ∧ ∀ e ∈ l.drop i, k ≤ e.key.toNat

/-- The first position is where a key of zero can be. -/
theorem below_zero (l : List (Keyed T)) : Below l 0 0 := by simp [Below]

/-- The rank of `k - 1` is where the key `k` can be. -/
theorem below_rank {l : List (Keyed T)} (hs : Sorted l) {k : Nat} (hk : 0 < k) :
    Below l k (rank l (k - 1)) := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · have := take_rank hs (k - 1) e he
    omega
  · have := drop_rank hs (k - 1) e he
    omega

/-- When the entry at the position where `k` can be has another key, or there is none, no entry
has the key `k`. -/
theorem not_mem_of_below {l : List (Keyed T)} (hs : Sorted l) {k i : Nat} (h : Below l k i)
    (hne : ∀ e, l[i]? = some e → e.key.toNat ≠ k) : ∀ e ∈ l, e.key.toNat ≠ k := by
  intro e he
  rw [← List.take_append_drop i l, List.mem_append] at he
  rcases he with he | he
  · have := h.1 e he
    omega
  · -- an entry from `i` on has a key at least the one at `i`, which is above `k`
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_drop] at hj
    have hi : i < l.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    obtain ⟨a, ha⟩ : ∃ a, l[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    have hle := hs.key_le ⟨i, i + j, Nat.le_add_right i j, ha, hj⟩
    have hka : k ≤ a.key.toNat :=
      h.2 a (List.mem_iff_getElem?.mpr ⟨0, by simpa [List.getElem?_drop] using ha⟩)
    have := hne a ha
    omega

end Keyed

/-- At most `n` entries with values of type `T`, in order of their keys. This is data with one
ghost field. -/
public structure SortedVec (T : Type) (n : Nat) where
  /-- the entries -/
  items : Vec (Keyed T) n
  /-- they are in order of their keys -/
  sorted : Keyed.Sorted items.toList
  deriving Data

namespace SortedVec

-- the type of the values
variable {T : Type}
-- the most entries a sorted vector holds
variable {n : Nat}

/-- The entries a sorted vector holds, in order of their keys. -/
@[expose]
public def toList (s : SortedVec T n) : List (Keyed T) :=
  s.items.toList

/-- A sorted vector holds at most `n` entries. -/
public theorem length_toList_le (s : SortedVec T n) : s.toList.length ≤ n :=
  Vec.length_toList_le _

/-- The entries of a sorted vector are sorted. -/
public theorem sorted_toList (s : SortedVec T n) : Keyed.Sorted s.toList :=
  s.sorted

grind_pattern length_toList_le => s.toList

grind_pattern sorted_toList => s.toList

/-! The representation, which the proofs of this module unfold and a caller never sees. -/

theorem toList_eq (s : SortedVec T n) : s.toList = s.items.toList :=
  rfl

attribute [local grind =] toList_eq

/-! The operations. -/

public mp def len (s : &(SortedVec T n)) ensures result = s.toList.length : usize :=
  Vec.len (&s.items)

public mp def get (s : &(SortedVec T n)) (i : usize) requires i < s.toList.length ensures
  s.toList[i]? = some result : Keyed T := Vec.get (&s.items) i

set_option mp.autoProve false in
mp def upperBound (s : &(SortedVec T n)) (k : UInt64) ensures result = Keyed.rank s.toList k :
  usize := do
  let mut lo : usize := 0
  let mut hi : usize := Vec.len (&s.items)
  -- each round keeps what `Keyed.Bisect` says of the range left
  for _ in 0...<32
      invariant pref _ => Keyed.Bisect s.toList k.toNat lo' hi' pref.length do
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      let e := Vec.get (&s.items) mid
      if e.key ≤ k then
        lo := mid + 1
      else
        hi := mid
  lo

mp prove upperBound by
  mp_vcgen
  all_goals have hs := s.sorted_toList
  all_goals
    have hl : s.toList.length < 2 ^ 32 := by
      have := s.length_toList_le
      have := s.items.fits.2
      simp only [sizeMax] at *
      omega
  all_goals try have := Range.split_eq hsplit
  all_goals
    try
      simp only [Range.toList, List.length_map, List.length_range', List.length_append,
        List.length_singleton, Scalar.toNat_usize, Vec.len.Post, Vec.get.Pre, Vec.get.Post,
        upperBound.Post, decide_eq_true_eq, UInt64.le_iff_toNat_le, ← toList_eq] at *
  case pre.Millipede.Lib.Vec.len => trivial
  case loop_entry =>
    subst h_len
    exact Keyed.bisect_init _ _
  case loop_exit => exact (Keyed.bisect_rank hinv hl).symm
  case loop_step.then.then => exact Keyed.bisect_lo hinv ⟨hs, ‹_›, ‹_›, ‹_›⟩
  case loop_step.then.else => exact Keyed.bisect_hi hinv ⟨hs, ‹_›, ‹_›, by omega⟩
  case loop_step.else => exact Keyed.bisect_done hinv ‹_›
  -- the middle is a position of the list, so its successor is a size
  all_goals try have := Keyed.bisect_mid hinv ‹_›
  all_goals try simp only [sizeMax, Scalar.bound_usize] at *
  all_goals omega

-- the first entry with the key `k`, found by binary search for the rank of `k - 1`
set_option mp.autoProve false in
public mp def find (s : &(SortedVec T n)) (k : UInt64) ensures
  (∀ i,
      result = ok i →
        (s.toList[i]?.map (·.key.toNat)) = some k ∧ ∀ e ∈ s.toList.take i, e.key.toNat < k) ∧
    (result = err () → ∀ e ∈ s.toList, e.key.toNat ≠ k) :
  Result Unit usize := do
  let mut i : usize := 0
  if 0 < k then
    i := upperBound (&s) (k - 1)
  if i < Vec.len (&s.items) then
    let e := Vec.get (&s.items) i
    if e.key == k then
      return ok i
  return err ()

/-- Build `Keyed.Below` for `k` at `rank l (k - 1)` when `0 < k`. -/
private theorem below_sub_one {l : List (Keyed T)} (hs : Keyed.Sorted l) {k : UInt64}
    (hk : 0 < k.toNat) : Keyed.Below l k.toNat (Keyed.rank l (k - 1).toNat) := by
  have hle : (1 : UInt64) ≤ k := by
    simp [UInt64.le_iff_toNat_le]
    omega
  rw [UInt64.toNat_sub_of_le k 1 hle]
  exact Keyed.below_rank hs hk

/-- Build `find`'s postcondition when the candidate position holds key `k`. -/
private theorem find_post_ok {s : SortedVec T n} {k : UInt64} {i : Nat}
    (hb : Keyed.Below s.toList k.toNat i) (hkey : (s.toList[i]?.map (·.key)) = some k) :
    find.Post s k (ok i) := by
  simp only [find.Post]
  refine ⟨fun j hj => ?_, fun h => nomatch h⟩
  cases hj
  refine ⟨?_, hb.1⟩
  have hnat : (s.toList[i]?.map (·.key.toNat)) = (s.toList[i]?.map (·.key)).map UInt64.toNat := by
    cases s.toList[i]? <;> rfl
  rw [hnat, hkey]
  rfl

/-- Build `find`'s postcondition when no entry at the candidate position holds key `k`. -/
private theorem find_post_err {s : SortedVec T n} {k : UInt64} {i : Nat}
    (hb : Keyed.Below s.toList k.toNat i)
    (hne : ∀ e, s.toList[i]? = some e → e.key.toNat ≠ k.toNat) : find.Post s k (err ()) := by
  simp only [find.Post]
  refine ⟨fun _ h => (nomatch h), fun _ => Keyed.not_mem_of_below s.sorted_toList hb hne⟩

mp prove find by
  mp_vcgen
  all_goals have hs := s.sorted_toList
  all_goals
    simp only [upperBound.Post, Vec.len.Post, Vec.get.Pre, Vec.get.Post, ← toList_eq,
      decide_eq_true_eq, beq_iff_eq, Scalar.toNat_u64, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat,
      Nat.zero_mod] at *
  -- success cases: candidate entry matches `k`
  mp_case post.then.then.then =>
    have hb := below_sub_one hs h_then
    subst_vars
    exact find_post_ok hb (by simp [h_get])
  mp_case post.else.then.then =>
    have hk0 : k.toNat = 0 := by omega
    have hb : Keyed.Below s.toList k.toNat 0 := by
      rw [hk0]
      exact Keyed.below_zero _
    subst_vars
    exact find_post_ok hb (by simp [h_get])
  -- failure cases: candidate position is out of range or holds a different key
  mp_case post.then.then.else =>
    have hb := below_sub_one hs h_then
    subst_vars
    exact find_post_err hb fun e he => by grind
  mp_case post.then.else =>
    have hb := below_sub_one hs h_then
    subst_vars
    exact find_post_err hb fun e he => by grind
  mp_case post.else.then.else =>
    have hk0 : k.toNat = 0 := by omega
    have hb : Keyed.Below s.toList k.toNat 0 := by
      rw [hk0]
      exact Keyed.below_zero _
    subst_vars
    exact find_post_err hb fun e he => by grind
  mp_case post.else.else =>
    have hk0 : k.toNat = 0 := by omega
    have hb : Keyed.Below s.toList k.toNat 0 := by
      rw [hk0]
      exact Keyed.below_zero _
    subst_vars
    exact find_post_err hb fun e he => by grind
  -- side obligations and callee preconditions
  all_goals try trivial
  all_goals try omega
  all_goals
    have := s.length_toList_le
    have := s.items.fits.2
    unfold sizeMax at *
    exact ⟨by omega, by omega⟩

/-- A list whose first entry is `a` is `a` followed by the list without its first entry. -/
theorem eq_cons_eraseIdx_zero {l : List (Keyed T)} {a : Keyed T} (h : l[0]? = some a) :
    l = a :: l.eraseIdx 0 := by cases l <;> simp_all

attribute [local grind .] Keyed.sorted_insertIdx Keyed.sorted_eraseIdx

attribute [local grind →] eq_cons_eraseIdx_zero

public mp def insert (s : &mut (SortedVec T n)) (e : &(Keyed T)) requires
  s.toList.length < n ensures s'.toList = s.toList.insertIdx (Keyed.rank s.toList e.key.toNat) e :
  Unit := do
  let i := upperBound (&s) e.key
  Vec.insertAt (&mut s.items) i (&e)

public mp def remove (s : &mut (SortedVec T n)) (i : usize) requires i < s.toList.length ensures
  s.toList[i]? = some result ∧ s'.toList = s.toList.eraseIdx i : Keyed T :=
  Vec.removeAt (&mut s.items) i

public mp def popFirst (s : &mut (SortedVec T n)) requires 0 < s.toList.length ensures
  s.toList = result :: s'.toList : Keyed T := Vec.removeAt (&mut s.items) 0

public mp def clear (s : &mut (SortedVec T n)) ensures s'.toList = [] : Unit :=
  Vec.clear (&mut s.items)

end SortedVec

end Millipede.Lib

mp unit
