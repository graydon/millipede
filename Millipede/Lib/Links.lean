module

public import Millipede.Meta

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Lib

/-- The code of a slot or of the sentinel: `0` for none, and `j + 1` for slot `j`. -/
def enc (o : Option Nat) : Nat := (o.map (· + 1)).getD 0

@[simp] theorem enc_none : enc none = 0 := rfl
@[simp] theorem enc_some (j : Nat) : enc (some j) = j + 1 := rfl

-- the number of slots a list links
variable {n : Nat}

/-- A doubly linked list of distinct slots among `n`, threaded through two arrays of codes, with
`0` the code of the sentinel, whose next is `head` and whose prev is `tail`. This is data. -/
structure Links (n : Nat) where
  /-- the code of each linked slot's successor -/
  next : Arr usize n
  /-- the code of each linked slot's predecessor -/
  prev : Arr usize n
  /-- the code of the first slot -/
  head : usize
  /-- the code of the last slot -/
  tail : usize
  deriving Data

namespace Links

/-- The slots reached from code `c` by at most `fuel` steps along `next`. -/
def walk (next : Arr usize n) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, c => if c = 0 then [] else (c - 1) :: walk next fuel (next[c - 1]?.getD 0)

/-- The abstract model of a list: its slots from the first to the last. -/
def toList (l : Links n) : List Nat := walk l.next n l.head

/-- The slot before position `i` of `L`, or none at the first. -/
def before (L : List Nat) (i : Nat) : Option Nat := if i = 0 then none else L[i - 1]?

/-- The arrays of `l` link the slots `L` in order: they are distinct slots of the row, the head
and the tail are the first and the last, and each slot's next and prev are its neighbours. -/
structure Wf (l : Links n) (L : List Nat) : Prop where
  /-- codes fit in a size -/
  size : n ≤ sizeMax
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
    · rw [List.getElem?_eq_getElem hl, enc_some, walk, ite_eq_right_of_eq_false _ _ (by simp), Nat.add_sub_cancel,
        hw.next i hl, Option.getD_some, ih (i + 1) (by omega), List.drop_eq_getElem_cons hl]
    · rw [List.getElem?_eq_none (by omega), enc_none, List.drop_eq_nil_of_le (by omega)]
      cases fuel <;> simp [walk]

/-- A list's arrays determine its slots: the walk from the head gives them. -/
theorem toList_eq {l : Links n} {L : List Nat} (hw : l.Wf L) : l.toList = L := by
  have hlen : L.length ≤ n := by
    have := hw.nodup.length_le_of_subset (l₂ := List.range n)
      (fun x hx => List.mem_range.mpr (hw.lt x hx))
    simpa using this
  have := walk_drop hw n 0 (by omega)
  simpa [toList, hw.head, List.head?_eq_getElem?] using this

/-- The invariant of a list: its arrays link the slots of its model. -/
def Inv (l : Links n) : Prop := l.Wf l.toList

theorem Inv.of_wf {l : Links n} {L : List Nat} (hw : l.Wf L) : l.Inv := by
  unfold Inv; rw [toList_eq hw]; exact hw

/-- In a list of distinct slots, the slot at `a` is the one before position `k` only when `a` is
`k - 1`. -/
theorem some_eq_before {L : List Nat} {a k : Nat} (hnd : L.Nodup) (ha : a < L.length)
    (hk : k ≤ L.length) : some L[a] = before L k ↔ a + 1 = k := by
  unfold before
  split
  · simp; omega
  · rw [List.getElem?_eq_getElem (by omega), Option.some.injEq, hnd.getElem_inj]; omega

/-- In a list of distinct slots, the slot at `a` is the one at `k` only when `a` is `k`. -/
theorem some_eq_at {L : List Nat} {a k : Nat} (hnd : L.Nodup) (ha : a < L.length) :
    some L[a] = L[k]? ↔ a = k := by
  by_cases hkL : k < L.length
  · rw [List.getElem?_eq_getElem hkL, Option.some.injEq, hnd.getElem_inj]
  · rw [List.getElem?_eq_none (by omega)]; simp; omega

/-- Linking slot `j` at position `k` of a linked list `L`: `j` takes the neighbours at `k`, which
take `j`, and the head or the tail when `j` is first or last. -/
theorem Wf.insert {l l' : Links n} {L : List Nat} {j k : Nat} (hw : l.Wf L) (hj : j < n)
    (hnot : j ∉ L) (hk : k ≤ L.length)
    (hnext : ∀ y, l'.next[y]? =
      if y = j then some (enc L[k]?) else if some y = before L k then some (j + 1) else l.next[y]?)
    (hprev : ∀ y, l'.prev[y]? =
      if y = j then some (enc (before L k)) else if some y = L[k]? then some (j + 1) else l.prev[y]?)
    (hhead : l'.head = if k = 0 then j + 1 else l.head)
    (htail : l'.tail = if k = L.length then j + 1 else l.tail) :
    l'.Wf (L.insertIdx k j) := by
  have hnd := hw.nodup
  have hnotj : ∀ a (ha : a < L.length), L[a] ≠ j := fun a ha h => hnot (h ▸ List.getElem_mem ha)
  have hbefore : ∀ a (ha : a < L.length), (some L[a] = before L k ↔ a + 1 = k) :=
    fun a ha => some_eq_before hnd ha hk
  have hat : ∀ a (ha : a < L.length), (some L[a] = L[k]? ↔ a = k) := fun a ha => some_eq_at hnd ha
  refine ⟨hw.size, (List.perm_insertIdx j L hk).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot, hnd⟩),
    fun x hx => ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [List.mem_insertIdx hk] at hx; rcases hx with rfl | hx; exact hj; exact hw.lt x hx
  · rw [hhead, hw.head, List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_insertIdx]
    grind [enc]
  · rw [htail, hw.tail, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_insertIdx,
      List.length_insertIdx_of_le_length hk]
    grind [enc]
  · -- the slot at `i` is one of `L` before `j`, `j`, or one of `L` after it
    rw [hnext]
    rcases Nat.lt_trichotomy i k with hik | rfl | hik
    · have hiL : i < L.length := by omega
      rw [List.getElem_insertIdx_of_lt hik]
      simp only [hnotj i hiL, ↓reduceIte, hbefore i hiL]
      by_cases hik' : i + 1 = k
      · simp [hik', List.getElem?_insertIdx_self, hk]
      · simp only [hik', ↓reduceIte]
        rw [List.getElem?_insertIdx_of_lt (by omega), hw.next i hiL]
    · rw [List.getElem_insertIdx_self, List.getElem?_insertIdx_of_gt (by omega)]; simp
    · have hiL : i - 1 < L.length := by simp [List.length_insertIdx_of_le_length hk] at hi; omega
      rw [List.getElem_insertIdx_of_gt hik, List.getElem?_insertIdx_of_gt (by omega)]
      have hne : ¬ i - 1 + 1 = k := by omega
      simp only [hnotj _ hiL, ↓reduceIte, hbefore _ hiL, hne, hw.next _ hiL]
      rw [show i - 1 + 1 = i + 1 - 1 by omega]
  · -- the slot before position `i` of the new list is the one before it in `L`, or `j`
    rw [hprev]
    rcases Nat.lt_trichotomy i k with hik | rfl | hik
    · have hiL : i < L.length := by omega
      rw [List.getElem_insertIdx_of_lt hik]
      simp only [hnotj i hiL, ↓reduceIte, hat i hiL, show i ≠ k by omega, hw.prev i hiL, before]
      split
      · rfl
      · rw [List.getElem?_insertIdx_of_lt (by omega)]
    · rw [List.getElem_insertIdx_self]
      simp only [↓reduceIte, before]
      split
      · rfl
      · rw [List.getElem?_insertIdx_of_lt (by omega)]
    · have hiL : i - 1 < L.length := by simp [List.length_insertIdx_of_le_length hk] at hi; omega
      rw [List.getElem_insertIdx_of_gt hik]
      simp only [hnotj _ hiL, ↓reduceIte, hat _ hiL]
      by_cases hik' : i - 1 = k
      · simp only [hik', ↓reduceIte, before, show i ≠ 0 by omega]
        rw [List.getElem?_insertIdx_self]; simp [hk]
      · simp only [hik', ↓reduceIte, hw.prev _ hiL, before, show i ≠ 0 by omega,
          show i - 1 ≠ 0 by omega]
        rw [List.getElem?_insertIdx_of_gt (by omega), show i - 1 - 1 = i - 1 - 1 by rfl]

/-- Unlinking the slot at position `p` of a linked list `L`: its neighbours take each other, and
the head or the tail when it was first or last. -/
theorem Wf.erase {l l' : Links n} {L : List Nat} {p : Nat} (hw : l.Wf L) (hp : p < L.length)
    (hnext : ∀ y, l'.next[y]? =
      if some y = before L p then some (enc L[p + 1]?) else l.next[y]?)
    (hprev : ∀ y, l'.prev[y]? =
      if some y = L[p + 1]? then some (enc (before L p)) else l.prev[y]?)
    (hhead : l'.head = if p = 0 then enc L[p + 1]? else l.head)
    (htail : l'.tail = if p + 1 = L.length then enc (before L p) else l.tail) :
    l'.Wf (L.eraseIdx p) := by
  have hnd := hw.nodup
  have hbefore : ∀ a (ha : a < L.length), (some L[a] = before L p ↔ a + 1 = p) :=
    fun a ha => some_eq_before hnd ha (by omega)
  have hat : ∀ a (ha : a < L.length), (some L[a] = L[p + 1]? ↔ a = p + 1) :=
    fun a ha => some_eq_at hnd ha
  have hlen : (L.eraseIdx p).length = L.length - 1 := List.length_eraseIdx_of_lt hp
  refine ⟨hw.size, hnd.eraseIdx p, fun x hx => hw.lt x (List.mem_of_mem_eraseIdx hx), ?_, ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [hhead, hw.head, List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eraseIdx]
    split <;> grind
  · rw [htail, hw.tail, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eraseIdx, hlen, before]
    split <;> grind [before]
  · -- the slot at `i` is one of `L` before `p` or one after it
    rw [hnext, List.getElem?_eraseIdx, List.getElem_eraseIdx]
    by_cases hip : i < p
    · have hiL : i < L.length := by omega
      simp only [hip, ↓reduceDIte, hbefore i hiL]
      by_cases hip' : i + 1 = p
      · simp [hip']
      · simp only [hip', ↓reduceIte, show i + 1 < p by omega, hw.next i hiL]
    · have hiL : i + 1 < L.length := by omega
      simp only [hip, ↓reduceDIte, hbefore _ hiL, show ¬ i + 1 + 1 = p by omega, ↓reduceIte,
        show ¬ i + 1 < p by omega, hw.next _ hiL]
  · -- the slot before position `i` of the new list is the one before it in `L`, or the one
    -- before `p`
    rw [hprev, List.getElem_eraseIdx]
    by_cases hip : i < p
    · have hiL : i < L.length := by omega
      simp only [hip, ↓reduceDIte, hat i hiL, show i ≠ p + 1 by omega, ↓reduceIte, hw.prev i hiL,
        before]
      split
      · rfl
      · rw [List.getElem?_eraseIdx_of_lt (by omega)]
    · have hiL : i + 1 < L.length := by omega
      simp only [hip, ↓reduceDIte, hat _ hiL]
      by_cases hip' : i = p
      · subst hip'
        simp only [↓reduceIte, before]
        split
        · rfl
        · rw [List.getElem?_eraseIdx_of_lt (by omega)]
      · simp only [show i + 1 ≠ p + 1 by omega, ↓reduceIte, hw.prev _ hiL, before,
          show i + 1 ≠ 0 by omega, show i ≠ 0 by omega]
        rw [List.getElem?_eraseIdx_of_ge (by omega), show i - 1 + 1 = i + 1 - 1 by omega]

end Links

end Millipede.Lib

mp unit
