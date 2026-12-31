module

public import Millipede.Meta

/-!
# Doubly linked lists of slots

`Links n` threads a list of distinct slots among `n` through two arrays of codes, the successor and
the predecessor of each slot, so a program can keep its slots in an order, such as recency in an
LRU cache or deadlines in a timer list, without a heap. The code `0` is the sentinel and `j + 1` is
slot `j`, so a list whose codes are all `0` is empty. The sentinel's next and prev are the fields
`head` and `tail`.

The contracts speak of the abstract model `Links.toList l`, the slots from first to last, and of
the invariant `Links.Inv l`, that the arrays link exactly the slots of the model. `toList` walks
`n` steps from the head, and `toList_eq` shows that any list the arrays link is that walk, so the
proofs work with positions in a list and never with the walk. `Wf.insert` and `Wf.erase` are the
two hard facts: linking a slot at a position, or unlinking the slot at a position, keeps the
arrays linking the new list. `Links.splice` and `Links.unlink` carry them to every operation.

The bound that every code is at most `n`, of a linked slot or not, is the ghost field `codes`, so
every value of the type meets it, a list in any state can be passed to a call, and each write of a
code proves it again for one code. The rest of the invariant is not a ghost field, because one
operation writes up to four codes and the list is not well formed between them, so each operation
requires `l.Inv` and ensures it.

`Links.pushBack`, `Links.pushFront` and `Links.insertAfter` link a slot that is not in the list,
`Links.unlink` and `Links.popFront` unlink one, `Links.front` reads the first, and `Links.clear`
empties the list by resetting the sentinel, which a program's `init` calls, because the root it is
given is arbitrary.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-- The code of a slot or of the sentinel: `0` for none, and `j + 1` for slot `j`. -/
@[expose]
public def enc (o : Option Nat) : Nat :=
  (o.map (· + 1)).getD 0

/-- The sentinel's code is `0`. -/
@[simp]
public theorem enc_none : enc none = 0 :=
  rfl

/-- Slot `j`'s code is `j + 1`. -/
@[simp]
public theorem enc_some (j : Nat) : enc (some j) = j + 1 :=
  rfl

-- the number of slots a list links
variable {n : Nat}

/-- Every code names a slot of the row or the sentinel, so it fits in a size, and so does `n`. -/
@[expose]
public def Codes (next prev : Arr usize n) (head tail : usize) : Prop :=
  n ≤ sizeMax ∧ head ≤ n ∧ tail ≤ n ∧ ∀ i (h : i < n), next[i] ≤ n ∧ prev[i] ≤ n

public instance (next prev : Arr usize n) (head tail : usize) :
    Decidable (Codes next prev head tail) := by
  unfold Codes; infer_instance

/-- A doubly linked list of distinct slots among `n`, threaded through two arrays of codes, with
`0` the code of the sentinel, whose next is `head` and whose prev is `tail`. This is data. -/
public structure Links (n : Nat) where
  /-- the code of each linked slot's successor -/
  next : Arr usize n
  /-- the code of each linked slot's predecessor -/
  prev : Arr usize n
  /-- the code of the first slot -/
  head : usize
  /-- the code of the last slot -/
  tail : usize
  /-- every code is at most `n`, whether its slot is linked or not -/
  codes : Codes next prev head tail
  deriving Data

namespace Links

/-- The slots reached from code `c` by at most `fuel` steps along `next`. -/
@[expose]
public def walk (next : Arr usize n) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, c => if c = 0 then [] else (c - 1) :: walk next fuel (next[c - 1]?.getD 0)

/-- The abstract model of a list: its slots from the first to the last. -/
@[expose]
public def toList (l : Links n) : List Nat :=
  walk l.next n l.head

/-- The slot before position `i` of `L`, or none at the first. -/
@[expose]
public def before (L : List Nat) (i : Nat) : Option Nat :=
  if i = 0 then none else L[i - 1]?

/-- The arrays of `l` link the slots `L` in order: they are distinct slots of the row, the head
and the tail are the first and the last, and each slot's next and prev are its neighbours. This is
proof-only evidence. -/
public structure Wf (l : Links n) (L : List Nat) : Prop where
  /-- no slot is linked twice -/
  nodup : L.Nodup
  /-- every slot linked is a slot of the row -/
  lt : ∀ x, x ∈ L → x < n
  /-- the sentinel's next is the first slot -/
  head : l.head = enc L.head?
  /-- the sentinel's prev is the last slot -/
  tail : l.tail = enc L.getLast?
  /-- each slot's next is the slot after it -/
  next : ∀ i (h : i < L.length), l.next[L[i]]? = some (enc L[i + 1]?)
  /-- each slot's prev is the slot before it -/
  prev : ∀ i (h : i < L.length), l.prev[L[i]]? = some (enc (before L i))

/-- The walk from position `i` of a linked list gives the rest of the list. -/
theorem walk_drop {l : Links n} {L : List Nat} (hw : l.Wf L) :
    ∀ fuel i, L.length ≤ fuel + i → walk l.next fuel (enc L[i]?) = L.drop i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi
    simp [walk, List.drop_eq_nil_of_le (by omega : L.length ≤ i)]
  | succ fuel ih =>
    intro i hi
    by_cases hl : i < L.length
    · rw [List.getElem?_eq_getElem hl, enc_some, walk, ite_eq_right_of_eq_false _ _ (by simp),
        Nat.add_sub_cancel, hw.next i hl, Option.getD_some, ih (i + 1) (by omega),
        List.drop_eq_getElem_cons hl]
    · rw [List.getElem?_eq_none (by omega), enc_none, List.drop_eq_nil_of_le (by omega)]
      cases fuel <;> simp [walk]

/-- A list's arrays determine its slots: the walk from the head gives them. -/
theorem toList_eq {l : Links n} {L : List Nat} (hw : l.Wf L) : l.toList = L := by
  have hlen : L.length ≤ n := by
    have :=
      hw.nodup.length_le_of_subset (l₂ := List.range n)
        (fun x hx => List.mem_range.mpr (hw.lt x hx))
    simpa using this
  have := walk_drop hw n 0 (by omega)
  simpa [toList, hw.head, List.head?_eq_getElem?] using this

/-- The invariant of a list: its arrays link the slots of its model. -/
@[expose]
public def Inv (l : Links n) : Prop :=
  l.Wf l.toList

/-- A list links each slot at most once. -/
public theorem Inv.nodup {l : Links n} (h : l.Inv) : l.toList.Nodup :=
  Wf.nodup h

/-- A list links only slots of the row. -/
public theorem Inv.lt {l : Links n} (h : l.Inv) (x : Nat) (hx : x ∈ l.toList) : x < n :=
  Wf.lt h x hx

/-- Arrays that link some list meet the invariant, since that list is their walk. -/
theorem Inv.of_wf {l : Links n} {L : List Nat} (hw : l.Wf L) : l.Inv := by
  unfold Inv
  rw [toList_eq hw]
  exact hw

/-- The code of a slot of the list, or of the sentinel, is at most `n`. -/
theorem Wf.enc_le {l : Links n} {L : List Nat} {o : Option Nat} (hw : l.Wf L)
    (ho : ∀ b, o = some b → b ∈ L) : enc o ≤ n := by
  cases o with
  | none => simp
  | some b =>
    simp
    exact hw.lt b (ho b rfl)

/-- Every code fits in a size, directly from `l.codes`. -/
public theorem next_lt (l : Links n) (i : Nat) (hi : i < n) : l.next[i] < 2 ^ 32 := by
  have hc := l.codes
  unfold Codes sizeMax at hc
  obtain ⟨hn, hrest⟩ := hc
  obtain ⟨_, _, hslots⟩ := hrest
  have hslot := (hslots i hi).1
  omega

/-- Every predecessor code fits in a size, directly from `l.codes`. -/
public theorem prev_lt (l : Links n) (i : Nat) (hi : i < n) : l.prev[i] < 2 ^ 32 := by
  have hc := l.codes
  unfold Codes sizeMax at hc
  obtain ⟨hn, hrest⟩ := hc
  obtain ⟨_, _, hslots⟩ := hrest
  have hslot := (hslots i hi).2
  omega

/-- The head's code fits in a size, directly from `l.codes`. -/
public theorem head_lt (l : Links n) : l.head < 2 ^ 32 := by
  have hc := l.codes
  unfold Codes sizeMax at hc
  omega

/-- The tail's code fits in a size, directly from `l.codes`. -/
public theorem tail_lt (l : Links n) : l.tail < 2 ^ 32 := by
  have hc := l.codes
  unfold Codes sizeMax at hc
  omega

grind_pattern next_lt => l.next[i]

grind_pattern prev_lt => l.prev[i]

grind_pattern head_lt => l.head

grind_pattern tail_lt => l.tail

/-- Writing a code of at most `n` keeps every code at most `n`. -/
theorem Codes.set_next {next prev : Arr usize n} {head tail i v : Nat} {hi : i < n}
    (h : Codes next prev head tail) (hv : v ≤ n) : Codes (next.set i v hi) prev head tail := by
  unfold Codes at *
  grind

/-- Writing a predecessor code of at most `n` keeps every code at most `n`. -/
theorem Codes.set_prev {next prev : Arr usize n} {head tail i v : Nat} {hi : i < n}
    (h : Codes next prev head tail) (hv : v ≤ n) : Codes next (prev.set i v hi) head tail := by
  unfold Codes at *
  grind

/-- Writing a head code of at most `n` keeps every code at most `n`. -/
theorem Codes.set_head {next prev : Arr usize n} {head tail v : Nat} (h : Codes next prev head tail)
    (hv : v ≤ n) : Codes next prev v tail := by
  unfold Codes at *
  grind

/-- Writing a tail code of at most `n` keeps every code at most `n`. -/
theorem Codes.set_tail {next prev : Arr usize n} {head tail v : Nat} (h : Codes next prev head tail)
    (hv : v ≤ n) : Codes next prev head v := by
  unfold Codes at *
  grind

/-- A list with no slot: every code is the sentinel's, or any code of the row. -/
theorem Wf.nil {l : Links n} (hh : l.head = 0) (ht : l.tail = 0) : l.Wf [] :=
  ⟨List.nodup_nil, nofun, hh, ht, nofun, nofun⟩

/-- In a list of distinct slots, the slot at `a` is the one before position `k` only when `a` is
`k - 1`. -/
theorem some_eq_before {L : List Nat} {a k : Nat} (hnd : L.Nodup) (ha : a < L.length)
    (hk : k ≤ L.length) : some L[a] = before L k ↔ a + 1 = k := by
  unfold before
  split
  · simp
    omega
  · rw [List.getElem?_eq_getElem (by omega), Option.some.injEq, hnd.getElem_inj]
    omega

/-- In a list of distinct slots, the slot at `a` is the one at `k` only when `a` is `k`. -/
theorem some_eq_at {L : List Nat} {a k : Nat} (hnd : L.Nodup) (ha : a < L.length) :
    some L[a] = L[k]? ↔ a = k := by
  by_cases hkL : k < L.length
  · rw [List.getElem?_eq_getElem hkL, Option.some.injEq, hnd.getElem_inj]
  · rw [List.getElem?_eq_none (by omega)]
    simp
    omega

/-- Only the first position has no slot before it. -/
theorem before_eq_none {L : List Nat} {k : Nat} (hk : k ≤ L.length) :
    before L k = none ↔ k = 0 := by
  unfold before
  split <;> simp [*]
  omega

/-- The slot before a position is a slot of the list. -/
theorem before_mem {L : List Nat} {k b : Nat} (h : before L k = some b) : b ∈ L := by
  unfold before at h
  split at h
  · simp at h
  · exact List.mem_of_getElem? h

/-- A neighbour's code names a slot of the row, or the sentinel. -/
theorem Wf.enc_lt {l : Links n} {L : List Nat} {o : Option Nat} (hw : l.Wf L) (hne : 0 < L.length)
    (ho : ∀ b, o = some b → b ∈ L) : enc o - 1 < n := by
  have hpos : 0 < n := by
    have := hw.lt _ (List.getElem_mem hne)
    omega
  cases o with
  | none =>
    simp
    omega
  | some b => simpa using hw.lt b (ho b rfl)

/-- The slot before the end is the last. -/
theorem before_length (L : List Nat) : before L L.length = L.getLast? := by
  unfold before
  split <;> simp_all [List.getLast?_eq_getElem?]

/-- The slot before the position after `a` is `a`. -/
theorem before_succ (L : List Nat) (k : Nat) : before L (k + 1) = L[k]? :=
  rfl

/-- A prefix has no slot before position `i` exactly at `0`. -/
theorem before_is_none {L : List Nat} {i : Nat} (hi : i ≤ L.length) :
    enc (before L i) = 0 ↔ i = 0 := by
  cases hb : before L i with
  | none => simp [(before_eq_none hi).mp hb]
  | some
    b =>
    have hi0 : i ≠ 0 := by
      intro h
      rw [h] at hb
      simp [before] at hb
    simp [hi0]

/-- A list has no slot at position `i` at or past its end. -/
theorem at_is_none {L : List Nat} {i : Nat} (hi : i ≤ L.length) : enc L[i]? = 0 ↔ i = L.length := by
  cases hc : L[i]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp hc
    simp
    omega
  | some c =>
    have := (List.getElem?_eq_some_iff.mp hc).1
    simp
    omega

/-- Redirecting `j` and a neighbour `o` on `arr` gives `Wf.insert`'s array view. -/
theorem splice_arr {arr : Arr usize n} {j v : Nat} {hj : j < n} {o : Option Nat}
    (ho : ∀ b, o = some b → b ≠ j) (y : Nat) :
    (if enc o = 0 then (arr.set j v hj)[y]?
      else if y = enc o - 1 then some (j + 1) else (arr.set j v hj)[y]?) =
      if y = j then some v else if some y = o then some (j + 1) else arr[y]? := by
  rw [Vector.getElem?_set]
  cases o with
  | none => simp [@eq_comm _ j y]
  | some b =>
    have := ho b rfl
    by_cases hyb : y = b <;> by_cases hyj : y = j <;> simp_all [Ne.symm]

/-- Redirecting a neighbour `o` on `arr` gives `Wf.erase`'s array view. -/
theorem unlink_arr {arr : Arr usize n} {o : Option Nat} {v : Nat} (y : Nat) :
    (if enc o = 0 then arr[y]? else if y = enc o - 1 then some v else arr[y]?) =
      if some y = o then some v else arr[y]? := by
  cases o with
  | none => simp
  | some b => by_cases hyb : y = b <;> simp [hyb]

/-- Evidence that `l'` updates `l` to insert slot `j` at position `k` of `L`. This is proof-only
evidence. -/
private structure InsertRel (l l' : Links n) (L : List Nat) (j k : Nat) : Prop where
  /-- slot `j` is within the row -/
  inRange : j < n
  /-- slot `j` is not yet in `L` -/
  notMem : j ∉ L
  /-- insertion position `k` lies within `L` -/
  posLe : k ≤ L.length
  /-- `l'.next` links `j` to `L[k]?` and redirects the predecessor to `j` -/
  nextEq :
    ∀ y,
      l'.next[y]? =
        if enc (before L k) = 0 then (l.next.set j (enc L[k]?) inRange)[y]?
        else
          if y = enc (before L k) - 1 then some (j + 1) else (l.next.set j (enc L[k]?) inRange)[y]?
  /-- `l'.prev` links `j` to `before L k` and redirects the successor to `j` -/
  prevEq :
    ∀ y,
      l'.prev[y]? =
        if enc L[k]? = 0 then (l.prev.set j (enc (before L k)) inRange)[y]?
        else
          if y = enc L[k]? - 1 then some (j + 1) else (l.prev.set j (enc (before L k)) inRange)[y]?
  /-- `l'.head` becomes `j + 1` when inserting at the front -/
  headEq : l'.head = if enc (before L k) = 0 then j + 1 else l.head
  /-- `l'.tail` becomes `j + 1` when inserting at the back -/
  tailEq : l'.tail = if enc L[k]? = 0 then j + 1 else l.tail

/-- Successor array invariant after inserting slot `j` at position `k` of `L`. -/
private theorem insert_next_wf {l l' : Links n} {L : List Nat} {j k : Nat} (hw : l.Wf L)
    (hr : InsertRel l l' L j k) :
    ∀ i (hi : i < (L.insertIdx k j).length),
      l'.next[(L.insertIdx k j)[i]]? = some (enc (L.insertIdx k j)[i + 1]?) := by
  have hk := hr.posLe
  have hnext' :
    ∀ y,
      l'.next[y]? =
        if y = j then some (enc L[k]?)
        else if some y = before L k then some (j + 1) else l.next[y]? := by
    intro y
    refine (hr.nextEq y).trans (splice_arr ?_ y)
    intro b hb heq
    subst heq
    exact hr.notMem (before_mem hb)
  have hnotj : ∀ a (ha : a < L.length), L[a] ≠ j := by
    intro a ha heq
    have hmem : L[a] ∈ L := List.getElem_mem ha
    rw [heq] at hmem
    exact hr.notMem hmem
  intro i hi
  rw [hnext']
  rcases Nat.lt_trichotomy i k with hik | rfl | hik
  · have hiL : i < L.length := by omega
    rw [List.getElem_insertIdx_of_lt hik]
    simp only [hnotj i hiL, ↓reduceIte, some_eq_before hw.nodup hiL hk]
    by_cases hik' : i + 1 = k
    · simp [hik', List.getElem?_insertIdx_self, hk]
    · simp only [hik', ↓reduceIte]
      rw [List.getElem?_insertIdx_of_lt (by omega), hw.next i hiL]
  · rw [List.getElem_insertIdx_self, List.getElem?_insertIdx_of_gt (by omega)]
    simp
  · have hiL : i - 1 < L.length := by
      simp [List.length_insertIdx_of_le_length hk] at hi
      omega
    rw [List.getElem_insertIdx_of_gt hik, List.getElem?_insertIdx_of_gt (by omega)]
    have hne : ¬i - 1 + 1 = k := by omega
    simp only [hnotj _ hiL, ↓reduceIte, some_eq_before hw.nodup hiL hk, hne, hw.next _ hiL]
    rw [show i - 1 + 1 = i + 1 - 1 by omega]

/-- Predecessor array invariant after inserting slot `j` at position `k` of `L`. -/
private theorem insert_prev_wf {l l' : Links n} {L : List Nat} {j k : Nat} (hw : l.Wf L)
    (hr : InsertRel l l' L j k) :
    ∀ i (hi : i < (L.insertIdx k j).length),
      l'.prev[(L.insertIdx k j)[i]]? = some (enc (before (L.insertIdx k j) i)) := by
  have hk := hr.posLe
  have hprev' :
    ∀ y,
      l'.prev[y]? =
        if y = j then some (enc (before L k))
        else if some y = L[k]? then some (j + 1) else l.prev[y]? := by
    intro y
    refine (hr.prevEq y).trans (splice_arr ?_ y)
    intro b hb heq
    subst heq
    exact hr.notMem (List.mem_of_getElem? hb)
  have hnotj : ∀ a (ha : a < L.length), L[a] ≠ j := by
    intro a ha heq
    have hmem : L[a] ∈ L := List.getElem_mem ha
    rw [heq] at hmem
    exact hr.notMem hmem
  intro i hi
  rw [hprev']
  rcases Nat.lt_trichotomy i k with hik | rfl | hik
  · have hiL : i < L.length := by omega
    rw [List.getElem_insertIdx_of_lt hik]
    simp only [hnotj i hiL, ↓reduceIte, some_eq_at hw.nodup hiL, show i ≠ k by omega, hw.prev i hiL,
      before]
    split
    · rfl
    · rw [List.getElem?_insertIdx_of_lt (by omega)]
  · rw [List.getElem_insertIdx_self]
    simp only [↓reduceIte, before]
    split
    · rfl
    · rw [List.getElem?_insertIdx_of_lt (by omega)]
  · have hiL : i - 1 < L.length := by
      simp [List.length_insertIdx_of_le_length hk] at hi
      omega
    rw [List.getElem_insertIdx_of_gt hik]
    simp only [hnotj _ hiL, ↓reduceIte, some_eq_at hw.nodup hiL]
    by_cases hik' : i - 1 = k
    · simp only [hik', ↓reduceIte, before, show i ≠ 0 by omega]
      rw [List.getElem?_insertIdx_self]
      simp [hk]
    · simp only [hik', ↓reduceIte, hw.prev _ hiL, before, show i ≠ 0 by omega,
        show i - 1 ≠ 0 by omega]
      rw [List.getElem?_insertIdx_of_gt (by omega)]

/-- Linking slot `j` at position `k` of a linked list `L`: `j` takes the neighbours at `k`, which
take `j`, and the head or the tail when `j` is first or last. -/
theorem Wf.insert {l l' : Links n} {L : List Nat} {j k : Nat} (hw : l.Wf L)
    (hr : InsertRel l l' L j k) : l'.Wf (L.insertIdx k j) := by
  have hk := hr.posLe
  have hhead := hr.headEq
  have htail := hr.tailEq
  simp only [before_is_none hk] at hhead
  simp only [at_is_none hk] at htail
  refine
    ⟨(List.perm_insertIdx j L hk).nodup_iff.mpr (List.nodup_cons.mpr ⟨hr.notMem, hw.nodup⟩),
      fun x hx => ?_, ?_, ?_, insert_next_wf hw hr, insert_prev_wf hw hr⟩
  · rw [List.mem_insertIdx hk] at hx
    rcases hx with rfl | hx
    · exact hr.inRange
    · exact hw.lt x hx
  · rw [hhead, hw.head, List.head?_eq_getElem?, List.head?_eq_getElem?]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · simp [hk0, List.getElem?_insertIdx_of_lt (by omega : 0 < k)]
  · rw [htail, hw.tail, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
      List.length_insertIdx_of_le_length hk]
    by_cases hkl : k = L.length
    · subst hkl
      simp
    · simp [hkl, List.getElem?_insertIdx_of_gt (by omega : k < L.length)]

/-- Evidence that `l'` updates `l` to unlink the slot at position `p` of `L`. This is proof-only
evidence. -/
private structure EraseRel (l l' : Links n) (L : List Nat) (p : Nat) : Prop where
  /-- position `p` lies within `L` -/
  inRange : p < L.length
  /-- `l'.next` bypasses position `p` from its predecessor -/
  nextEq :
    ∀ y,
      l'.next[y]? =
        if enc (before L p) = 0 then l.next[y]?
        else if y = enc (before L p) - 1 then some (enc L[p + 1]?) else l.next[y]?
  /-- `l'.prev` bypasses position `p` from its successor -/
  prevEq :
    ∀ y,
      l'.prev[y]? =
        if enc L[p + 1]? = 0 then l.prev[y]?
        else if y = enc L[p + 1]? - 1 then some (enc (before L p)) else l.prev[y]?
  /-- `l'.head` advances to `L[p + 1]?` when unlinking the front -/
  headEq : l'.head = if enc (before L p) = 0 then enc L[p + 1]? else l.head
  /-- `l'.tail` retreats to `before L p` when unlinking the back -/
  tailEq : l'.tail = if enc L[p + 1]? = 0 then enc (before L p) else l.tail

/-- Successor array invariant after unlinking position `p` of `L`. -/
private theorem erase_next_wf {l l' : Links n} {L : List Nat} {p : Nat} (hw : l.Wf L)
    (hr : EraseRel l l' L p) :
    ∀ i (hi : i < (L.eraseIdx p).length),
      l'.next[(L.eraseIdx p)[i]]? = some (enc (L.eraseIdx p)[i + 1]?) := by
  have hp := hr.inRange
  have hnext' :
    ∀ y, l'.next[y]? = if some y = before L p then some (enc L[p + 1]?) else l.next[y]? := fun y =>
    (hr.nextEq y).trans (unlink_arr y)
  have hlen : (L.eraseIdx p).length = L.length - 1 := List.length_eraseIdx_of_lt hp
  intro i hi
  rw [hlen] at hi
  rw [hnext', List.getElem?_eraseIdx, List.getElem_eraseIdx]
  by_cases hip : i < p
  · have hiL : i < L.length := by omega
    simp only [hip, ↓reduceDIte, some_eq_before (k := p) hw.nodup hiL (by omega)]
    by_cases hip' : i + 1 = p
    · subst hip'
      simp only [↓reduceIte, Nat.lt_irrefl]
    · have hlt : i + 1 < p := by omega
      simp only [hip', ↓reduceIte, hlt, hw.next i hiL]
  · have hiL : i + 1 < L.length := by omega
    have hnotlt : ¬i + 1 < p := by omega
    have hne : ¬i + 1 + 1 = p := by omega
    simp only [hip, ↓reduceDIte, some_eq_before (k := p) hw.nodup hiL (by omega), hne, hnotlt,
      ↓reduceIte, hw.next (i + 1) hiL]

/-- Predecessor array invariant after unlinking position `p` of `L`. -/
private theorem erase_prev_wf {l l' : Links n} {L : List Nat} {p : Nat} (hw : l.Wf L)
    (hr : EraseRel l l' L p) :
    ∀ i (hi : i < (L.eraseIdx p).length),
      l'.prev[(L.eraseIdx p)[i]]? = some (enc (before (L.eraseIdx p) i)) := by
  have hp := hr.inRange
  have hprev' :
    ∀ y, l'.prev[y]? = if some y = L[p + 1]? then some (enc (before L p)) else l.prev[y]? :=
    fun y => (hr.prevEq y).trans (unlink_arr y)
  have hlen : (L.eraseIdx p).length = L.length - 1 := List.length_eraseIdx_of_lt hp
  intro i hi
  rw [hprev', List.getElem_eraseIdx]
  by_cases hip : i < p
  · have hiL : i < L.length := by omega
    simp only [hip, ↓reduceDIte, some_eq_at hw.nodup hiL, show i ≠ p + 1 by omega, ↓reduceIte,
      hw.prev i hiL, before]
    split
    · rfl
    · rw [List.getElem?_eraseIdx_of_lt (by omega)]
  · have hiL : i + 1 < L.length := by omega
    simp only [hip, ↓reduceDIte, some_eq_at hw.nodup hiL]
    by_cases hip' : i = p
    · subst hip'
      simp only [↓reduceIte, before]
      split
      · rfl
      · rw [List.getElem?_eraseIdx_of_lt (by omega)]
    · simp only [show i + 1 ≠ p + 1 by omega, ↓reduceIte, hw.prev _ hiL, before,
        show i + 1 ≠ 0 by omega, show i ≠ 0 by omega]
      rw [List.getElem?_eraseIdx_of_ge (by omega), show i - 1 + 1 = i + 1 - 1 by omega]

/-- Unlinking the slot at position `p` of a linked list `L`: its neighbours take each other, and
the head or the tail when it was first or last. -/
theorem Wf.erase {l l' : Links n} {L : List Nat} {p : Nat} (hw : l.Wf L) (hr : EraseRel l l' L p) :
    l'.Wf (L.eraseIdx p) := by
  have hp := hr.inRange
  have hhead := hr.headEq
  have htail := hr.tailEq
  simp only [before_is_none (Nat.le_of_lt hp)] at hhead
  simp only [at_is_none (by omega : p + 1 ≤ L.length)] at htail
  have hlen : (L.eraseIdx p).length = L.length - 1 := List.length_eraseIdx_of_lt hp
  refine
    ⟨hw.nodup.eraseIdx p, fun x hx => hw.lt x (List.mem_of_mem_eraseIdx hx), ?_, ?_,
      erase_next_wf hw hr, erase_prev_wf hw hr⟩
  · rw [hhead, hw.head, List.head?_eq_getElem?, List.head?_eq_getElem?]
    by_cases hp0 : p = 0
    · subst hp0
      simp
    · simp [hp0, List.getElem?_eraseIdx_of_lt (by omega : 0 < p)]
  · rw [htail, hw.tail, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, hlen, before]
    by_cases hp1 : p + 1 = L.length
    · simp only [hp1, ↓reduceIte]
      cases p with
      | zero => simp [show L.length - 1 = 0 by omega]
      | succ p =>
        simp [show L.length - 1 = p + 1 by omega,
          List.getElem?_eraseIdx_of_lt (by omega : p < p + 1)]
    · simp only [hp1, ↓reduceIte]
      rw [List.getElem?_eraseIdx_of_ge (by omega),
        show L.length - 1 - 1 + 1 = L.length - 1 by omega]

end Links

open Links

/-- Precondition for splicing an unlinked slot `j` between neighbour codes `p` and `q`. This is
proof-only evidence. -/
private structure SplicePre (l : Links n) (j p q : Nat) : Prop where
  /-- the list invariant holds -/
  inv : l.Inv
  /-- slot `j` lies within the row -/
  inRange : j < n
  /-- slot `j` is not yet linked -/
  notMem : j ∉ l.toList
  /-- predecessor code `p` names a slot or the sentinel -/
  prevLe : p ≤ n
  /-- successor code `q` names a slot or the sentinel -/
  nextLe : q ≤ n

-- link slot `j` between the slots of codes `p` and `q`, which are neighbours at some position of
-- the list
set_option mp.autoProve false in
mp def Links.splice (l : &mut (Links n)) (j : usize) (p : usize) (q : usize) requires
  SplicePre l j p q ensures
  ∀ k,
    k ≤ l.toList.length →
      p = enc (before l.toList k) →
      q = enc l.toList[k]? → l'.Inv ∧ l'.toList = l.toList.insertIdx k j :
  Unit := do
  l.next[j] := q
  l.prev[j] := p
  if p == 0 then
    l.head := j + 1
  else
    l.next[p - 1] := j + 1
  if q == 0 then
    l.tail := j + 1
  else
    l.prev[q - 1] := j + 1

attribute [local grind .] Codes.set_next Codes.set_prev Codes.set_head Codes.set_tail

mp prove Links.splice by
  mp_vcgen
  all_goals have hsp := h_pre.1
  all_goals have hinv := hsp.inv
  all_goals have hjn := hsp.inRange
  all_goals have hnot := hsp.notMem
  all_goals have hpn := hsp.prevLe
  all_goals have hqn := hsp.nextLe
  all_goals have hcodes := l.codes
  all_goals have hsize := l.codes.1
  -- bounds and `Codes` obligations
  mp_case
    obligation =>
    simp only [Links.splice.Pre, beq_iff_eq, Scalar.toNat_usize, Scalar.bound_usize] at *
    have hjp : j + 1 ≤ n := by omega
    unfold sizeMax at hsize
    grind
  all_goals
    simp only [Links.splice.Post, beq_iff_eq] at *
    intro k hk hp hq
    subst hp hq
    refine
      (fun hw => ⟨Inv.of_wf hw, toList_eq hw⟩)
        (hinv.insert
          { inRange := hjn
            notMem := hnot
            posLe := hk
            nextEq := fun y => ?_
            prevEq := fun y => ?_
            headEq := ?_
            tailEq := ?_ })
    all_goals
      dsimp only
      try rw [if_pos ‹_›]
      try rw [if_neg ‹_›]
      try rw [Vector.getElem?_set]
      try simp only [@eq_comm _ y]

-- unlink slot `x` from the list
set_option mp.autoProve false in
public mp def Links.unlink (l : &mut (Links n)) (x : usize) requires l.Inv ∧ x ∈ l.toList ensures
  l'.Inv ∧ l'.toList = l.toList.erase x : Unit := do
  let p := l.prev[x]
  let q := l.next[x]
  if p == 0 then
    l.head := q
  else
    l.next[p - 1] := q
  if q == 0 then
    l.tail := p
  else
    l.prev[q - 1] := p

mp prove Links.unlink by
  mp_vcgen
  all_goals obtain ⟨hinv, hx, -⟩ := h_pre
  all_goals obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  all_goals
    have hlt := hinv.lt _ hx
    have hpv : l.prev[l.toList[i]] = enc (before l.toList i) := by
      have hp := hinv.prev i hi
      rwa [Vector.getElem?_eq_getElem hlt, Option.some.injEq] at hp
    have hqv : l.next[l.toList[i]] = enc l.toList[i + 1]? := by
      have hq := hinv.next i hi
      rwa [Vector.getElem?_eq_getElem hlt, Option.some.injEq] at hq
  mp_case
    obligation =>
    simp only [Links.unlink.Pre, beq_iff_eq, Scalar.toNat_usize, hpv, hqv] at *
    have hcodes := l.codes
    have hne : 0 < l.toList.length := by omega
    have hle_p := hinv.enc_le (o := before l.toList i) fun _ h => before_mem h
    have hle_q := hinv.enc_le (o := l.toList[i + 1]?) fun _ h => List.mem_of_getElem? h
    have hlt_p := hinv.enc_lt (o := before l.toList i) hne fun _ h => before_mem h
    have hlt_q := hinv.enc_lt (o := l.toList[i + 1]?) hne fun _ h => List.mem_of_getElem? h
    grind
  all_goals
    simp only [Links.unlink.Post, beq_iff_eq, hpv, hqv] at *
    refine
      (fun hw =>
          ⟨Inv.of_wf hw, by
            rw [toList_eq hw, List.erase_eq_eraseIdx_of_idxOf (hinv.nodup.idxOf_getElem _ _)]⟩)
        (hinv.erase
          { inRange := hi
            nextEq := fun y => ?_
            prevEq := fun y => ?_
            headEq := ?_
            tailEq := ?_ })
    all_goals
      dsimp only
      try rw [if_pos ‹_›]
      try rw [if_neg ‹_›]
      try rw [Vector.getElem?_set]
      try simp only [@eq_comm _ y]

-- link slot `j` at the end of the list
set_option mp.autoProve false in
public mp def Links.pushBack (l : &mut (Links n)) (j : usize) requires
  l.Inv ∧ j < n ∧ j ∉ l.toList ensures l'.Inv ∧ l'.toList = l.toList ++ [j] : Unit := do
  Links.splice (&mut l) j l.tail 0

mp prove Links.pushBack by
  mp_vcgen
  all_goals
    try
      simp only [Links.pushBack.Pre, Links.pushBack.Post, Links.splice.Pre, Links.splice.Post] at *
  -- the tail is the code of the slot before the end, and nothing is after it
  case pre.Millipede.Lib.Links.splice =>
    obtain ⟨hinv, hj, hrest⟩ := h_pre
    obtain ⟨hnot, hj32⟩ := hrest
    have hw : l.Wf l.toList := hinv
    have htail_le : l.tail ≤ n := by
      rw [hw.tail]
      exact hw.enc_le (o := l.toList.getLast?) fun _ h => List.mem_of_mem_getLast? h
    exact ⟨⟨hinv, hj, hnot, htail_le, Nat.zero_le _⟩, hj32, tail_lt l, by decide⟩
  case post =>
    rw [← List.insertIdx_length_self]
    have hbef : l.tail = enc (before l.toList l.toList.length) := by
      rw [before_length]
      exact h_pre.1.tail
    exact h_splice _ (Nat.le_refl _) hbef (by simp)

-- link slot `j` at the front of the list
set_option mp.autoProve false in
mp def Links.pushFront (l : &mut (Links n)) (j : usize) requires
  l.Inv ∧ j < n ∧ j ∉ l.toList ensures l'.Inv ∧ l'.toList = j :: l.toList : Unit := do
  Links.splice (&mut l) j 0 l.head

mp prove Links.pushFront by
  mp_vcgen
  all_goals
    try
      simp only [Links.pushFront.Pre, Links.pushFront.Post, Links.splice.Pre,
        Links.splice.Post] at *
  -- the head is the code of the slot at the front, and nothing is before it
  case pre.Millipede.Lib.Links.splice =>
    obtain ⟨hinv, hj, hrest⟩ := h_pre
    obtain ⟨hnot, hj32⟩ := hrest
    have hw : l.Wf l.toList := hinv
    have hhead_le : l.head ≤ n := by
      rw [hw.head]
      exact hw.enc_le (o := l.toList.head?) fun _ h => List.mem_of_mem_head? h
    exact ⟨⟨hinv, hj, hnot, Nat.zero_le _, hhead_le⟩, hj32, by decide, head_lt l⟩
  case post =>
    rw [← List.insertIdx_zero]
    have hhd : l.head = enc l.toList[0]? := by
      rw [← List.head?_eq_getElem?]
      exact h_pre.1.head
    exact h_splice 0 (Nat.zero_le _) rfl hhd

-- link slot `j` after slot `a` of the list
set_option mp.autoProve false in
mp def Links.insertAfter (l : &mut (Links n)) (a : usize) (j : usize) requires
  l.Inv ∧ a ∈ l.toList ∧ j < n ∧ j ∉ l.toList ensures
  l'.Inv ∧ l'.toList = l.toList.insertIdx (l.toList.idxOf a + 1) j : Unit := do
  Links.splice (&mut l) j (a + 1) l.next[a]

mp prove Links.insertAfter by
  mp_vcgen
  all_goals
    try
      simp only [Links.insertAfter.Pre, Links.insertAfter.Post, Links.splice.Pre, Links.splice.Post,
        Scalar.toNat_usize, Scalar.bound_usize] at *
  all_goals obtain ⟨hinv, ha, hrest⟩ := h_pre
  all_goals obtain ⟨hj, hnot, hbounds⟩ := hrest
  all_goals have hj32 := hbounds.2
  all_goals have hw : l.Wf l.toList := hinv
  all_goals have hi := List.idxOf_lt_length_of_mem ha
  all_goals have hai : l.toList[l.toList.idxOf a] = a := List.getElem_idxOf hi
  all_goals have hlt := hw.lt a ha
  -- `a` is linked, and its next is the code of the slot after it
  all_goals
    have hnext : ∀ h : a < n, l.next[a] = enc l.toList[l.toList.idxOf a + 1]? := fun h => by
      have := hw.next _ hi
      rw [hai, Vector.getElem?_eq_getElem h] at this
      exact Option.some.inj this
  case
    pre.Millipede.Lib.Links.splice =>
    have hnext_le : l.next[a] ≤ n := by
      rw [hnext hlt]
      exact hw.enc_le fun _ h => List.mem_of_getElem? h
    have ha1_lt : a + 1 < 2 ^ 32 := by
      have hsize := l.codes.1
      unfold sizeMax at *
      omega
    exact ⟨⟨hinv, hj, hnot, hlt, hnext_le⟩, hj32, ha1_lt, next_lt l a hlt⟩
  case
    post =>
    have hbef : a + 1 = enc (before l.toList (l.toList.idxOf a + 1)) := by
      rw [before_succ, List.getElem?_eq_getElem hi, hai]
      rfl
    exact h_splice _ hi hbef (hnext hlt)
  all_goals
    have hsize := l.codes.1
    unfold sizeMax at *
    omega

-- unlink the slot at the front of the list and give it, or `err` when the list is empty
set_option mp.autoProve false in
public mp def Links.popFront (l : &mut (Links n)) requires l.Inv ensures
  l'.Inv ∧
    (result = err () → l.toList = [] ∧ l'.toList = []) ∧
    (∀ j, result = ok j → l.toList = j :: l'.toList) :
  Result Unit usize := do
  if l.head == 0 then
    return err ()
  let j := l.head - 1
  Links.unlink (&mut l) j
  return ok j

mp prove Links.popFront by
  mp_vcgen
  all_goals
    try
      simp only [Links.popFront.Pre, Links.popFront.Post, Links.unlink.Pre, Links.unlink.Post,
        beq_iff_eq, Scalar.toNat_usize] at *
  -- the head is `0` for an empty list and the code of the first slot otherwise
  all_goals
    have hw : l.Wf l.toList := h_pre
    have hh := hw.head
    have := head_lt l
    generalize l.toList = L at *
    rcases L with _ | ⟨x, t⟩ <;> simp_all <;> omega

-- the slot at the front of the list, or `err` when the list is empty
set_option mp.autoProve false in
mp def Links.front (l : &(Links n)) requires l.Inv ensures
  (result = err () → l.toList = []) ∧ (∀ j, result = ok j → l.toList.head? = some j) :
  Result Unit usize := do
  if l.head == 0 then
    return err ()
  return ok (l.head - 1)

mp prove Links.front by
  mp_vcgen
  all_goals try simp only [Links.front.Pre, Links.front.Post, beq_iff_eq, Scalar.toNat_usize] at *
  -- the head is `0` for an empty list and the code of the first slot otherwise
  all_goals
    have hw : l.Wf l.toList := h_pre
    have hh := hw.head
    generalize l.toList = L at *
    rcases L with _ | ⟨x, t⟩ <;> simp_all

-- make the list empty
set_option mp.autoProve false in
public mp def Links.clear (l : &mut (Links n)) ensures l'.Inv ∧ l'.toList = [] : Unit := do
  l.head := 0
  l.tail := 0

mp prove Links.clear by
  mp_vcgen
  -- each write keeps every code at most `n`
  mp_case obligation =>
    have hcodes := l.codes
    grind
  -- a list whose head and tail are the sentinel is empty
  all_goals exact (fun hw => ⟨Inv.of_wf hw, toList_eq hw⟩) (Wf.nil rfl rfl)

end Millipede.Lib

mp unit
