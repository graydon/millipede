module

public import Millipede.Meta

/-!
# A hash map with word keys

`Map V n` maps word keys to values of type `V` in `n` slots, with open addressing and linear
probing. Its contracts speak of its abstract model, `Map.get m k`, the value of key `k` or `none`,
and of `Map.size m`, the number of entries, so a program that uses a map reasons about a finite
map and never about slots or probes.

A key's probe starts at its home slot, the key modulo `n`, and moves one slot at a time, wrapping at
the end of the row. Each slot is vacant, full or removed. Removing an entry marks its slot removed,
a tombstone, so the probes of other keys pass over it, and inserting a key fills the first slot
that is not full on its probe. A probe ends at the key's slot, at a vacant slot or after `n` slots,
which is the bound every operation's cost carries in any case, so tombstones cost no more in the
worst case than backward-shift deletion and need no proof that moving entries keeps every probe
intact.

The invariant `MapWf` is the map's ghost field, so every value of the type meets it and a user
never states it. It says that each key is in at most one full slot and that no slot between a full
slot's home and the slot is vacant. The lemma `absent`, that a probe which stops without finding a
key shows that the map has no entry for it, is the one hard fact about probing, and `probe`'s
contract `Probed` carries it to every operation. `MapWf.fill`, `MapWf.remove` and `MapWf.vacate`
show that each write keeps the invariant, and `Map.get_put` and `Map.get_erase` give the model
after a slot changes.

`Map.insert`, `Map.update` and `Map.remove` are marked `atomic`, so a call that gives `err` leaves
the map as it was. `Map.insert` gives `err` only when the map has no entry for the key and every
slot is full. `Map.clear` empties a map, which a program's `init` calls, because the root it is
given is arbitrary. `Map.find` and `Map.contains` only read.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-! ## Slots in a row that wraps around -/

/-- The slot `d` places after `h` in a row of `n` slots that wraps around. -/
@[expose]
public def slotAt (h d n : Nat) : Nat :=
  if h + d < n then h + d else h + d - n

/-- How many places after `h` the slot `i` is in a row of `n` slots that wraps around. -/
@[expose]
public def dist (h i n : Nat) : Nat :=
  if h ≤ i then i - h else i + n - h

/-- The home slot of key `k` in a map of `n` slots, where its probe starts. -/
@[expose]
public def homeOf (k n : Nat) : Nat :=
  k % n

/-- A slot of the row is in the row. -/
theorem slotAt_lt {h d n : Nat} (hh : h < n) (hd : d < n) : slotAt h d n < n := by
  unfold slotAt
  split <;> omega

/-- The slot at a slot's distance from a home is that slot. -/
theorem slotAt_dist {h i n : Nat} (hh : h < n) (hi : i < n) : slotAt h (dist h i n) n = i := by
  unfold slotAt dist
  split <;> split <;> omega

/-- A distance within the row is less than its length. -/
theorem dist_lt {h i n : Nat} (hh : h < n) (hi : i < n) : dist h i n < n := by
  unfold dist
  split <;> omega

/-- The distance of the slot at distance `d` is `d`. -/
theorem dist_slotAt {h d n : Nat} (hh : h < n) (hd : d < n) : dist h (slotAt h d n) n = d := by
  unfold slotAt dist
  split <;> split <;> omega

/-- The slot at distance `0` is the home. -/
theorem slotAt_zero {h n : Nat} (hh : h < n) : slotAt h 0 n = h := by
  unfold slotAt
  split <;> omega

/-- The slot one further on is the next slot, wrapping at the end of the row. -/
theorem slotAt_succ {h d n : Nat} (hh : h < n) (hd : d < n) :
    slotAt h (d + 1) n = if slotAt h d n + 1 = n then 0 else slotAt h d n + 1 := by
  unfold slotAt
  split <;> split <;> split <;> omega

/-- A key's home is a slot of the row. -/
theorem homeOf_lt {n : Nat} (k : Nat) (hn : 0 < n) : homeOf k n < n :=
  Nat.mod_lt k hn

/-! ## The slots of a map and their invariant -/

/-- Slot `i` holds an entry. A slot's tag is 0 when it never held one, 1 when it holds one, and 2
when the entry it held was removed. -/
@[expose]
public def Full {n : Nat} (tags : Arr UInt8 n) (i : Nat) : Prop :=
  tags[i]? = some 1

/-- Slot `i` never held an entry, so a probe that reaches it stops. -/
@[expose]
public def Vacant {n : Nat} (tags : Arr UInt8 n) (i : Nat) : Prop :=
  tags[i]? = some 0

/-- The key of slot `i`, as a number. -/
@[expose]
public def keyOf {n : Nat} (keys : Arr UInt64 n) (i : Nat) : Nat :=
  (keys[i]?.getD 0).toNat

public instance {n : Nat} (tags : Arr UInt8 n) (i : Nat) : Decidable (Full tags i) := by
  unfold Full; infer_instance

public instance {n : Nat} (tags : Arr UInt8 n) (i : Nat) : Decidable (Vacant tags i) := by
  unfold Vacant; infer_instance

/-- The invariant of a map's slots: the row has at least one slot and its length is a size, each
key is in at most one full slot, and no slot between a full slot's home and the slot itself is
vacant, so a probe from the home reaches the slot. -/
@[expose]
public def MapWf {n : Nat} (keys : Arr UInt64 n) (tags : Arr UInt8 n) : Prop :=
  (0 < n ∧ n ≤ sizeMax) ∧
    (∀ i, i < n → ∀ j, j < n → (Full tags i ∧ Full tags j ∧ keyOf keys i = keyOf keys j) → i = j) ∧
    (∀ i,
      i < n →
        Full tags i →
        ∀ d,
          d < dist (homeOf (keyOf keys i) n) i n →
            ¬Vacant tags (slotAt (homeOf (keyOf keys i) n) d n))

public instance {n : Nat} (keys : Arr UInt64 n) (tags : Arr UInt8 n) :
    Decidable (MapWf keys tags) := by
  unfold MapWf; infer_instance

/-- A slot is full after a write of its tag exactly when the tag written is `1`, proved by
rewriting with `Vector.getElem?_set`. -/
@[simp]
public theorem full_set {n : Nat} {tags : Arr UInt8 n} {i j : Nat} {t : UInt8} (hi : i < n) :
    Full (tags.set i t hi) j ↔ if i = j then t = 1 else Full tags j := by
  unfold Full
  rw [Vector.getElem?_set]
  split <;> simp

/-- A slot is vacant after a write of its tag exactly when the tag written is `0`, proved by
rewriting with `Vector.getElem?_set`. -/
@[simp]
public theorem vacant_set {n : Nat} {tags : Arr UInt8 n} {i j : Nat} {t : UInt8} (hi : i < n) :
    Vacant (tags.set i t hi) j ↔ if i = j then t = 0 else Vacant tags j := by
  unfold Vacant
  rw [Vector.getElem?_set]
  split <;> simp

/-- A slot's key after a write of a key is the key written, at that slot, proved by rewriting with
`Vector.getElem?_set`. -/
@[simp]
public theorem keyOf_set {n : Nat} {keys : Arr UInt64 n} {i j : Nat} {x : UInt64} (hi : i < n) :
    keyOf (keys.set i x hi) j = if i = j then x.toNat else keyOf keys j := by
  unfold keyOf
  rw [Vector.getElem?_set]
  split <;> simp

/-- Evidence that a non-full slot `i` in a well-formed table may take a new key. This is
proof-only evidence. -/
private structure SetKeyOk {n : Nat} (keys : Arr UInt64 n) (tags : Arr UInt8 n) (i : Nat) :
    Prop where
  /-- the table is well-formed -/
  wf : MapWf keys tags
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- slot `i` is not full -/
  notFull : ¬Full tags i

/-- A slot that is not full may take any key. -/
theorem MapWf.setKey {n : Nat} {keys : Arr UInt64 n} {tags : Arr UInt8 n} {i : Nat} {x : UInt64}
    (hs : SetKeyOk keys tags i) : MapWf (keys.set i x hs.inRange) tags := by
  obtain ⟨hsize, huniq, hchain⟩ := hs.wf
  -- a full slot is not slot `i`, so its key is as it was
  have hk : ∀ j, Full tags j → keyOf (keys.set i x hs.inRange) j = keyOf keys j := by
    intro j hj
    rw [keyOf_set, ite_eq_right_iff.mpr]
    rintro rfl
    exact absurd hj hs.notFull
  refine
    ⟨hsize, fun a ha b hb ⟨hfa, hfb, hab⟩ => huniq a ha b hb ⟨hfa, hfb, ?_⟩, fun a ha hfa d hd =>
      ?_⟩
  · rwa [hk a hfa, hk b hfb] at hab
  · rw [hk a hfa] at hd ⊢
    exact hchain a ha hfa d hd

/-- Any slot may be marked removed: no slot becomes vacant and no key is added. -/
theorem MapWf.remove {n : Nat} {keys : Arr UInt64 n} {tags : Arr UInt8 n} {i : Nat}
    (hw : MapWf keys tags) (hi : i < n) : MapWf keys (tags.set i 2 hi) := by
  obtain ⟨hsize, huniq, hchain⟩ := hw
  have hfull : ∀ j, Full (tags.set i 2 hi) j → Full tags j := by
    intro j
    rw [full_set]
    split <;> simp_all
  refine
    ⟨hsize, fun a ha b hb ⟨hfa, hfb, hab⟩ => huniq a ha b hb ⟨hfull a hfa, hfull b hfb, hab⟩,
      fun a ha hfa d hd hvac => ?_⟩
  rw [vacant_set] at hvac
  split at hvac
  · simp at hvac
  · exact hchain a ha (hfull a hfa) d hd hvac

/-- Evidence that slot `i` may be marked full for key `k` without violating `MapWf`. This is
proof-only evidence. -/
private structure FillOk {n : Nat} (keys : Arr UInt64 n) (tags : Arr UInt8 n) (i k : Nat) :
    Prop where
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- slot `i` already holds key `k` -/
  keyEq : keyOf keys i = k
  /-- no currently full slot holds key `k` -/
  absent : ∀ j, j < n → Full tags j → keyOf keys j ≠ k
  /-- no slot strictly between `k`'s home and slot `i` is vacant -/
  chain : ∀ d, d < dist (homeOf k n) i n → ¬Vacant tags (slotAt (homeOf k n) d n)

/-- A slot that is not full takes key `k` when no full slot holds `k` and no slot between `k`'s
home and the slot is vacant. -/
theorem MapWf.fill {n : Nat} {keys : Arr UInt64 n} {tags : Arr UInt8 n} {i k : Nat}
    (hw : MapWf keys tags) (hf : FillOk keys tags i k) : MapWf keys (tags.set i 1 hf.inRange) := by
  obtain ⟨hsize, huniq, hold⟩ := hw
  refine ⟨hsize, fun a ha b hb ⟨hfa, hfb, hab⟩ => ?_, fun a ha hfa d hd hvac => ?_⟩
  · -- slot `i` holds the only `k`, and two other slots are as they were
    rw [full_set] at hfa hfb
    by_cases hai : i = a <;> by_cases hbi : i = b
    · omega
    · simp only [hbi, ↓reduceIte] at hfb
      subst hai
      have hbk : keyOf keys b = k := hab.symm.trans hf.keyEq
      exact absurd hbk (hf.absent b hb hfb)
    · simp only [hai, ↓reduceIte] at hfa
      subst hbi
      have hak : keyOf keys a = k := hab.trans hf.keyEq
      exact absurd hak (hf.absent a ha hfa)
    · simp only [hai, ↓reduceIte] at hfa
      simp only [hbi, ↓reduceIte] at hfb
      exact huniq a ha b hb ⟨hfa, hfb, hab⟩
  · -- the slot filled is not vacant, and the others are as they were
    rw [vacant_set] at hvac
    split at hvac
    · simp at hvac
    · rw [full_set] at hfa
      by_cases hai : i = a
      · subst hai
        rw [hf.keyEq] at hd hvac
        exact hf.chain d hd hvac
      · simp only [hai, ↓reduceIte] at hfa
        exact hold a ha hfa d hd hvac

/-- Evidence that slot `i` may be vacated because no slot in `tags` is full. This is proof-only
evidence. -/
private structure VacateOk {n : Nat} (tags : Arr UInt8 n) (i : Nat) : Prop where
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- no slot in the row is full -/
  noneFull : ∀ j, j < n → ¬Full tags j

/-- A slot of a row with no full slot may be marked vacant. -/
theorem MapWf.vacate {n : Nat} {keys : Arr UInt64 n} {tags : Arr UInt8 n} {i : Nat}
    (hw : MapWf keys tags) (hv : VacateOk tags i) : MapWf keys (tags.set i 0 hv.inRange) := by
  have hnf : ∀ a < n, ¬Full (tags.set i 0 hv.inRange) a := by
    intro a ha hfa
    rw [full_set] at hfa
    have hnone := hv.noneFull
    split at hfa <;> simp_all [Full]
  exact ⟨hw.1, fun a ha _ _ h => absurd h.1 (hnf a ha), fun a ha hfa => absurd hfa (hnf a ha)⟩

/-- A map from word keys to values of type `V` in `n` slots, with open addressing and linear
probing. This is data with a ghost field, the invariant of the slots. -/
public structure Map (V : Type) (n : Nat) where
  /-- the key of each full slot -/
  keys : Arr UInt64 n
  /-- the value of each full slot -/
  vals : Arr V n
  /-- whether each slot is vacant (0), full (1) or removed (2) -/
  tags : Arr UInt8 n
  /-- every full slot is found by a probe from its key's home -/
  wf : MapWf keys tags
  deriving Data

-- the number of slots of a map
variable {n : Nat}
-- the type of the values
variable {V : Type}

namespace Map

/-- The abstract model of a map: the value of key `k`, or `none` when the map has no entry for
it. -/
@[expose]
public def get (m : Map V n) (k : Nat) : Option V :=
  ((List.range n).find? fun i => decide (Full m.tags i ∧ keyOf m.keys i = k)).bind (m.vals[·]?)

/-- The number of entries of a map. -/
@[expose]
public def size (m : Map V n) : Nat :=
  m.tags.toList.count 1

/-- A map has at least one slot. -/
theorem pos (m : Map V n) : 0 < n :=
  m.wf.1.1

/-- A map's length fits in a size. -/
theorem le_sizeMax (m : Map V n) : n ≤ sizeMax :=
  m.wf.1.2

/-- Two lists on whose members two predicates agree find the same element. -/
theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x, x ∈ l → p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (by simp)]
    split
    · rfl
    · exact find?_congr fun y hy => h y (by simp [hy])

/-- Two maps whose slots that hold key `k` are the same, with the same values, give `k` the same
value. -/
theorem get_congr {m m' : Map V n} {k : Nat}
    (hs : ∀ i, i < n → (Full m.tags i ∧ keyOf m.keys i = k ↔ Full m'.tags i ∧ keyOf m'.keys i = k))
    (hv : ∀ i, i < n → Full m.tags i → keyOf m.keys i = k → m.vals[i]? = m'.vals[i]?) :
    m.get k = m'.get k := by
  unfold get
  have hpred :
    ∀ i ∈ List.range n,
      decide (Full m.tags i ∧ keyOf m.keys i = k) =
        decide (Full m'.tags i ∧ keyOf m'.keys i = k) := by
    intro i hi
    simp only [List.mem_range] at hi
    simp [hs i hi]
  rw [find?_congr hpred]
  cases hf : (List.range n).find? (fun i => decide (Full m'.tags i ∧ keyOf m'.keys i = k)) with
  | none => rfl
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [Option.bind_some]
    exact hv i hi ((hs i hi).mpr hp).1 ((hs i hi).mpr hp).2

/-- A map has no entry for `k` exactly when no full slot holds `k`. -/
theorem get_eq_none {m : Map V n} {k : Nat} :
    m.get k = none ↔ ∀ i, i < n → Full m.tags i → keyOf m.keys i ≠ k := by
  unfold get
  cases hf : (List.range n).find? (fun i => decide (Full m.tags i ∧ keyOf m.keys i = k)) with
  | none =>
    simp only [Option.bind_none, true_iff]
    intro i hi hfull hkey
    have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simp_all
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [Option.bind_some, Vector.getElem?_eq_getElem hi, reduceCtorEq, false_iff]
    exact fun h => h i hi hp.1 hp.2

/-- A full slot gives its key its value. -/
theorem get_slot {m : Map V n} {i : Nat} (hi : i < n) (hfull : Full m.tags i) :
    m.get (keyOf m.keys i) = m.vals[i]? := by
  unfold get
  cases hf :
    (List.range n).find? (fun j => decide (Full m.tags j ∧ keyOf m.keys j = keyOf m.keys i)) with
  | none =>
    have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simp_all
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    -- the slot found holds the same key, so it is slot `i`
    rw [m.wf.2.1 j hj i hi ⟨hp.1, hfull, hp.2⟩]
    rfl

/-- Evidence that `m'` differs from `m` only at slot `i`, where it stores key `k` and value `v`.
This is proof-only evidence. -/
private structure SlotPut (m m' : Map V n) (i k : Nat) (v : V) : Prop where
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- all other slots keep their tags -/
  tagsOther : ∀ j, j ≠ i → m'.tags[j]? = m.tags[j]?
  /-- all other slots keep their keys -/
  keysOther : ∀ j, j ≠ i → m'.keys[j]? = m.keys[j]?
  /-- all other slots keep their values -/
  valsOther : ∀ j, j ≠ i → m'.vals[j]? = m.vals[j]?
  /-- slot `i` is full in `m'` -/
  fullAfter : Full m'.tags i
  /-- slot `i` holds key `k` in `m'` -/
  keyAfter : keyOf m'.keys i = k
  /-- slot `i` holds value `v` in `m'` -/
  valAfter : m'.vals[i]? = some v
  /-- if slot `i` was full in `m`, it already held key `k` -/
  keyBefore : Full m.tags i → keyOf m.keys i = k

/-- A map that differs from `m` only in slot `i`, which holds key `k` with value `v` where `m`'s
slot `i` was not full or held `k`, gives `k` the value `v` and every other key its value in
`m`. -/
theorem get_put {m m' : Map V n} {i k : Nat} {v : V} (hp : SlotPut m m' i k v) (x : Nat) :
    m'.get x = if x = k then some v else m.get x := by
  by_cases hxk : x = k
  · subst hxk
    simp only [↓reduceIte]
    rw [← hp.keyAfter, get_slot hp.inRange hp.fullAfter, hp.valAfter]
  · simp only [hxk, ↓reduceIte]
    -- slot `i` holds neither `x` before nor after, and every other slot is as it was
    refine (get_congr (fun j _ => ?_) fun j _ hf hk => ?_).symm
    · by_cases hji : j = i
      · subst hji
        constructor
        · exact fun ⟨hf, hk⟩ => absurd (hk.symm.trans (hp.keyBefore hf)) hxk
        · exact fun ⟨_, hk⟩ => absurd (hk.symm.trans hp.keyAfter) hxk
      · simp only [Full, keyOf, hp.tagsOther j hji, hp.keysOther j hji]
    · have hji : j ≠ i := by
        rintro rfl
        exact hxk (hk.symm.trans (hp.keyBefore hf))
      exact (hp.valsOther j hji).symm

/-- Evidence that `m'` differs from `m` only by vacating or removing full slot `i`. This is
proof-only evidence. -/
private structure SlotErase (m m' : Map V n) (i : Nat) : Prop where
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- all other slots keep their tags -/
  tagsOther : ∀ j, j ≠ i → m'.tags[j]? = m.tags[j]?
  /-- all other slots keep their keys -/
  keysOther : ∀ j, j ≠ i → m'.keys[j]? = m.keys[j]?
  /-- all other slots keep their values -/
  valsOther : ∀ j, j ≠ i → m'.vals[j]? = m.vals[j]?
  /-- slot `i` was full in `m` -/
  fullBefore : Full m.tags i
  /-- slot `i` is not full in `m'` -/
  notFullAfter : ¬Full m'.tags i

/-- A map that differs from `m` only in slot `i`, which was full and is not, has no entry for the
key slot `i` held and gives every other key its value in `m`. -/
theorem get_erase {m m' : Map V n} {i : Nat} (he : SlotErase m m' i) (x : Nat) :
    m'.get x = if x = keyOf m.keys i then none else m.get x := by
  have hslot :
    ∀ j, j ≠ i → (Full m'.tags j ↔ Full m.tags j) ∧ keyOf m'.keys j = keyOf m.keys j := by
    intro j hji
    simp only [Full, keyOf, he.tagsOther j hji, he.keysOther j hji, true_and]
  by_cases hxk : x = keyOf m.keys i
  · subst hxk
    simp only [↓reduceIte]
    -- another slot that held the key would be slot `i`, which holds the key once
    refine get_eq_none.mpr fun j hj hf hk => ?_
    have hji : j ≠ i := by
      rintro rfl
      exact he.notFullAfter hf
    obtain ⟨hfj, hkj⟩ := hslot j hji
    exact hji (m.wf.2.1 j hj i he.inRange ⟨hfj.mp hf, he.fullBefore, hkj.symm.trans hk⟩)
  · simp only [hxk, ↓reduceIte]
    refine (get_congr (fun j _ => ?_) fun j _ hf hk => ?_).symm
    · by_cases hji : j = i
      · subst hji
        exact ⟨fun ⟨_, hk⟩ => absurd hk.symm hxk, fun ⟨hf, _⟩ => absurd hf he.notFullAfter⟩
      · obtain ⟨hfj, hkj⟩ := hslot j hji
        rw [hfj, hkj]
    · have hji : j ≠ i := by
        rintro rfl
        exact hxk hk.symm
      exact (he.valsOther j hji).symm

/-- A map's number of entries after one slot's tag changes from `tags[i]` to `t`. -/
theorem size_set {m m' : Map V n} {i : Nat} {t : UInt8} (hi : i < n)
    (htags : m'.tags = m.tags.set i t hi) :
    m'.size = m.size - (if m.tags[i] = 1 then 1 else 0) + (if t = 1 then 1 else 0) := by
  unfold size
  rw [htags, Vector.toList_set, List.count_set (by simpa using hi)]
  simp [beq_iff_eq]

/-- A map with no full slot has no entries. -/
theorem get_of_none_full {m : Map V n} (h : ∀ j, j < n → ¬Full m.tags j) (x : Nat) :
    m.get x = none :=
  get_eq_none.mpr fun j hj hf => absurd hf (h j hj)

/-- A map with no full slot has no entries. -/
theorem size_of_none_full {m : Map V n} (h : ∀ j, j < n → ¬Full m.tags j) : m.size = 0 := by
  refine List.count_eq_zero.mpr fun hmem => ?_
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
  exact h j (by simpa using hj) (by simp_all [Full])

/-- A map whose every slot is full has `n` entries. -/
theorem size_eq_of_full {m : Map V n} (h : ∀ i, i < n → Full m.tags i) : m.size = n := by
  have : m.tags.toList.count 1 = m.tags.toList.length :=
    List.count_eq_length.mpr fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := h i (by simpa using hi)
      simp_all [Full]
  simpa [size] using this

end Map

/-! ## Probing -/

/-- What a probe for key `k` gives: the full slot that holds `k`, or, when the map has no entry for
`k`, a slot that is not full where `k` may go, with no vacant slot between its home and it, or `n`
when every slot is full. -/
@[expose]
public def Probed (m : Map V n) (k r : Nat) : Prop :=
  (r < n ∧ Full m.tags r ∧ keyOf m.keys r = k) ∨
    (m.get k = none ∧
      r ≤ n ∧
      (r < n →
        ¬Full m.tags r ∧
          ∀ d, d < dist (homeOf k n) r n → ¬Vacant m.tags (slotAt (homeOf k n) d n)) ∧
      (r = n → ∀ i, i < n → Full m.tags i))

/-- A probe for `k` that has passed `d` slots from `k`'s home, none of them vacant or holding `k`,
and then stops at a vacant slot or after every slot, shows that the map has no entry for `k`. This
is the lemma that makes probing correct: a full slot that holds `k` lies some distance from the
home, and every slot before it is not vacant, so the probe would have passed it. -/
theorem absent {m : Map V n} {k d : Nat} (hd : d ≤ n)
    (hseen :
      ∀ e,
        e < d →
          ¬Vacant m.tags (slotAt (homeOf k n) e n) ∧
            ¬(Full m.tags (slotAt (homeOf k n) e n) ∧ keyOf m.keys (slotAt (homeOf k n) e n) = k))
    (hend : d = n ∨ Vacant m.tags (slotAt (homeOf k n) d n)) : m.get k = none := by
  refine Map.get_eq_none.mpr fun j hj hfull hkey => ?_
  have hh := homeOf_lt k m.pos
  -- the slot `j` that holds `k` is `e` places after its home
  have he := dist_lt hh hj
  have hslot := slotAt_dist hh hj
  by_cases hlt : dist (homeOf k n) j n < d
  · apply (hseen _ hlt).2
    rw [hslot]
    exact ⟨hfull, hkey⟩
  · rcases hend with rfl | hvac
    · omega
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with hlt' | heq
      · have hdlt : d < dist (homeOf (keyOf m.keys j) n) j n := by
          rw [hkey]
          exact hlt'
        have hvac' : Vacant m.tags (slotAt (homeOf (keyOf m.keys j) n) d n) := by
          rw [hkey]
          exact hvac
        exact m.wf.2.2 j hj hfull d hdlt hvac'
      · rw [heq, hslot] at hvac
        simp_all [Full, Vacant]

/-- The state of a probe for `k` after `d` steps, at slot `i`, with `free` the first slot that was
not full, or `n`. This is proof-only evidence. -/
public structure ProbeInv (m : Map V n) (k d i free : Nat) : Prop where
  /-- the probe has inspected at most `n` slots -/
  stepsLe : d ≤ n
  /-- slot `i` is `d` steps after `k`'s home -/
  atSlot : i = slotAt (homeOf k n) d n
  /-- `free` is either a slot index or the sentinel `n` -/
  freeLe : free ≤ n
  /-- every slot seen so far is non-vacant and does not hold key `k` -/
  seen :
    ∀ e,
      e < d →
        ¬Vacant m.tags (slotAt (homeOf k n) e n) ∧
          ¬(Full m.tags (slotAt (homeOf k n) e n) ∧ keyOf m.keys (slotAt (homeOf k n) e n) = k)
  /-- when `free` is a slot index, it is not full -/
  freeNotFull : free < n → ¬Full m.tags free
  /-- when `free` is a slot index, it was already visited -/
  freeDistLt : free < n → dist (homeOf k n) free n < d
  /-- when `free = n`, every visited slot is full -/
  allFull : free = n → ∀ e, e < d → Full m.tags (slotAt (homeOf k n) e n)

namespace ProbeInv

/-- A probe starts at the key's home, with no slot passed. -/
theorem start {m : Map V n} {k i : Nat} (hi : i = homeOf k n) : ProbeInv m k 0 i n := by
  refine ⟨Nat.zero_le _, ?_, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
  · rw [slotAt_zero (homeOf_lt k m.pos), hi]
  all_goals
    intros
    omega

/-- A probe that has passed fewer than `n` slots is at a slot of the row. -/
theorem lt {m : Map V n} {k d i free : Nat} (h : ProbeInv m k d i free) (hd : d < n) : i < n := by
  rw [h.atSlot]
  exact slotAt_lt (homeOf_lt k m.pos) hd

/-- The slot after `i`, which wraps to the first. -/
theorem next {m : Map V n} {k d i free : Nat} (h : ProbeInv m k d i free) (hd : d < n) :
    (if i + 1 = n then 0 else i + 1) = slotAt (homeOf k n) (d + 1) n := by
  rw [h.atSlot, slotAt_succ (homeOf_lt k m.pos) hd]

/-- Evidence that probe step `d` at slot `i` observes a full slot holding a key other than `k`.
This is proof-only evidence. -/
private structure PassStep (m : Map V n) (k d i : Nat) : Prop where
  /-- fewer than `n` steps have been taken -/
  stepLt : d < n
  /-- slot `i` lies in the row -/
  slotLt : i < n
  /-- slot `i` is marked full -/
  isFull : m.tags[i]'slotLt = 1
  /-- slot `i` holds a key other than `k` -/
  keyNe : (m.keys[i]'slotLt).toNat ≠ k

/-- A full slot that holds another key is passed. -/
theorem pass {m : Map V n} {k d i free : Nat} (h : ProbeInv m k d i free) (hs : PassStep m k d i) :
    ProbeInv m k (d + 1) (if i + 1 = n then 0 else i + 1) free := by
  have hd := hs.stepLt
  have hi := hs.slotLt
  refine ⟨hd, h.next hd, h.freeLe, fun e he => ?_, h.freeNotFull, fun hf => ?_, fun hf e he => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact h.seen e he
    · rw [← h.atSlot]
      simp [Full, Vacant, keyOf, Vector.getElem?_eq_getElem hi, hs.isFull, hs.keyNe]
  · have := h.freeDistLt hf
    omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact h.allFull hf e he
    · rw [← h.atSlot]
      simp [Full, Vector.getElem?_eq_getElem hi, hs.isFull]

/-- Evidence that probe step `d` at slot `i` observes a removed (tombstone) slot. This is
proof-only evidence. -/
private structure SkipStep (m : Map V n) (d i : Nat) : Prop where
  /-- fewer than `n` steps have been taken -/
  stepLt : d < n
  /-- slot `i` lies in the row -/
  slotLt : i < n
  /-- slot `i` is not vacant -/
  notVacant : m.tags[i]'slotLt ≠ 0
  /-- slot `i` is not full -/
  notFull : m.tags[i]'slotLt ≠ 1

/-- A removed slot is passed, and it is where the key goes if it is the first. -/
theorem skip {m : Map V n} {k d i free : Nat} (h : ProbeInv m k d i free) (hs : SkipStep m d i) :
    ProbeInv m k (d + 1) (if i + 1 = n then 0 else i + 1) (if free = n then i else free) := by
  have hd := hs.stepLt
  have hi := hs.slotLt
  have hfree := h.freeLe
  refine ⟨hd, h.next hd, ?_, fun e he => ?_, fun hf => ?_, fun hf => ?_, fun hf e he => ?_⟩
  · split <;> omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact h.seen e he
    · rw [← h.atSlot]
      simp [Full, Vacant, Vector.getElem?_eq_getElem hi, hs.notFull, hs.notVacant]
  · by_cases hn : free = n
    · simp only [hn, ↓reduceIte]
      simp [Full, Vector.getElem?_eq_getElem hi, hs.notFull]
    · simp only [hn, ↓reduceIte] at hf ⊢
      exact h.freeNotFull hf
  · by_cases hn : free = n
    · simp only [hn, ↓reduceIte]
      rw [h.atSlot, dist_slotAt (homeOf_lt k m.pos) hd]
      omega
    · simp only [hn, ↓reduceIte] at hf ⊢
      have := h.freeDistLt hf
      omega
  · split at hf
    · omega
    · omega

/-- A probe that reaches a vacant slot gives the first slot that was not full. -/
theorem vacant {m : Map V n} {k d i free : Nat} (h : ProbeInv m k d i free) (hd : d < n)
    (hi : i < n) (hvac : m.tags[i] = 0) : Probed m k (if free = n then i else free) := by
  have hh := homeOf_lt k m.pos
  have hfree := h.freeLe
  have hvacAt : Vacant m.tags (slotAt (homeOf k n) d n) := by
    rw [← h.atSlot]
    simp [Vacant, Vector.getElem?_eq_getElem hi, hvac]
  have hnone : m.get k = none := absent (Nat.le_of_lt hd) h.seen (.inr hvacAt)
  refine .inr ⟨hnone, ?_, fun hr => ?_, fun hr => ?_⟩
  · split <;> omega
  · split
    · refine ⟨by simp [Full, Vector.getElem?_eq_getElem hi, hvac], fun e he => ?_⟩
      rw [h.atSlot, dist_slotAt hh hd] at he
      exact (h.seen e he).1
    · have hf : free < n := by omega
      exact ⟨h.freeNotFull hf, fun e he => (h.seen e (Nat.lt_trans he (h.freeDistLt hf))).1⟩
  · split at hr <;> omega

/-- A probe that has passed every slot gives the first slot that was not full, or `n` when every
slot is full. -/
theorem done {m : Map V n} {k i free : Nat} (h : ProbeInv m k n i free) : Probed m k free := by
  have hh := homeOf_lt k m.pos
  refine .inr ⟨absent (Nat.le_refl _) h.seen (.inl rfl), h.freeLe, fun hf => ?_, fun hf j hj => ?_⟩
  · exact ⟨h.freeNotFull hf, fun e he => (h.seen e (Nat.lt_trans he (h.freeDistLt hf))).1⟩
  · have := h.allFull hf _ (dist_lt hh hj)
    rwa [slotAt_dist hh hj] at this

/-- A probe that reaches the key's slot gives it. -/
theorem found {m : Map V n} {k i : Nat} (hi : i < n) (hfull : m.tags[i] = 1)
    (hkey : m.keys[i].toNat = k) : Probed m k i :=
  .inl
    ⟨hi, by simp [Full, Vector.getElem?_eq_getElem hi, hfull], by
      simp [keyOf, Vector.getElem?_eq_getElem hi, hkey]⟩

end ProbeInv

/-- A slot is full exactly when its tag is `1`. -/
theorem full_iff {tags : Arr UInt8 n} {i : Nat} (hi : i < n) : Full tags i ↔ tags[i] = 1 := by
  simp [Full, Vector.getElem?_eq_getElem hi]

namespace Probed

/-- A probe gives a slot of the row or `n`. -/
theorem le {m : Map V n} {k r : Nat} (h : Probed m k r) : r ≤ n := by
  rcases h with ⟨hr, -⟩ | ⟨-, hr, -⟩ <;> omega

/-- A probe that gives a full slot gives the key's slot, whose value is the key's. -/
theorem get_full {m : Map V n} {k r : Nat} (h : Probed m k r) (hr : r < n) (hfull : m.tags[r] = 1) :
    keyOf m.keys r = k ∧ m.get k = some m.vals[r] := by
  have hf := (full_iff hr).mpr hfull
  have hkey : keyOf m.keys r = k := by
    rcases h with ⟨_, _, hk⟩ | hmiss
    · exact hk
    · obtain ⟨_, _, hmissRest⟩ := hmiss
      exact absurd hf (hmissRest.1 hr).1
  refine ⟨hkey, ?_⟩
  rw [← hkey, Map.get_slot hr hf, Vector.getElem?_eq_getElem hr]

/-- A probe that gives `n`, or a slot that is not full, shows that the map has no entry for the
key. -/
theorem get_none {m : Map V n} {k r : Nat} (h : Probed m k r) (hnot : ∀ hr : r < n, m.tags[r] ≠ 1) :
    m.get k = none := by
  rcases h with ⟨hr, hf, _⟩ | ⟨hnone, _⟩
  · exact absurd ((full_iff hr).mp hf) (hnot hr)
  · exact hnone

/-- A probe that gives a slot that is not full gives where the key may go. -/
theorem free {m : Map V n} {k r : Nat} (h : Probed m k r) (hr : r < n) (hnot : m.tags[r] ≠ 1) :
    ∀ d, d < dist (homeOf k n) r n → ¬Vacant m.tags (slotAt (homeOf k n) d n) := by
  rcases h with ⟨_, hf, _⟩ | hmiss
  · exact absurd ((full_iff hr).mp hf) hnot
  · obtain ⟨_, _, hmissRest⟩ := hmiss
    exact (hmissRest.1 hr).2

/-- A probe that gives `n` shows that every slot is full. -/
theorem all_full {m : Map V n} {k : Nat} (h : Probed m k n) : m.size = n := by
  rcases h with ⟨hr, _⟩ | hmiss
  · omega
  · obtain ⟨_, _, hmissRest⟩ := hmiss
    exact Map.size_eq_of_full (hmissRest.2 rfl)

/-- The slot that a probe for a key the map has no entry for gives, when it is not full, takes the
key. -/
theorem wf_fill {m : Map V n} {r : Nat} {k : UInt64} (h : Probed m k.toNat r) (hr : r < n)
    (hnot : m.tags[r] ≠ 1) : MapWf (m.keys.set r k hr) (m.tags.set r 1 hr) := by
  have hnf : ¬Full m.tags r := fun hf => hnot ((full_iff hr).mp hf)
  refine
    (MapWf.setKey ⟨m.wf, hr, hnf⟩).fill ⟨hr, by simp [keyOf_set], fun j hj hf => ?_, h.free hr hnot⟩
  -- a full slot is not slot `r`, and holds a key other than `k`
  have hjr : r ≠ j := by
    rintro rfl
    exact hnf hf
  simp only [keyOf_set, hjr, ↓reduceIte]
  exact Map.get_eq_none.mp (h.get_none fun _ => hnot) j hj hf

end Probed

namespace Map

/-- Evidence that `m'` updates the value at full slot `i` of `m` to `v`. This is proof-only
evidence. -/
private structure SetValStep (m m' : Map V n) (i : Nat) (v : V) : Prop where
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- slot `i` is full in `m` -/
  isFull : m.tags[i]'inRange = 1
  /-- keys are unchanged -/
  keysEq : m'.keys = m.keys
  /-- tags are unchanged -/
  tagsEq : m'.tags = m.tags
  /-- values update slot `i` to `v` -/
  valsEq : m'.vals = m.vals.set i v inRange

/-- Writing the value of a full slot gives its key that value. -/
theorem get_setVal {m m' : Map V n} {i x : Nat} {v : V} (hs : SetValStep m m' i v) :
    m'.get x = if x = keyOf m.keys i then some v else m.get x := by
  have hi := hs.inRange
  have hvalsOther : ∀ j, j ≠ i → m'.vals[j]? = m.vals[j]? := by
    intro j hj
    rw [hs.valsEq]
    simp [Ne.symm hj]
  have hfull : Full m'.tags i := by
    rw [hs.tagsEq]
    exact (full_iff hi).mpr hs.isFull
  have hvalAt : m'.vals[i]? = some v := by
    rw [hs.valsEq]
    simp
  exact
    get_put
      ⟨hi, fun j _ => by rw [hs.tagsEq], fun j _ => by rw [hs.keysEq], hvalsOther, hfull, by
        rw [hs.keysEq], hvalAt, fun _ => rfl⟩
      x

/-- Evidence that `m'` fills non-full slot `i` of `m` with key `k` and value `v`. This is
proof-only evidence. -/
private structure FillMapStep (m m' : Map V n) (i : Nat) (k : UInt64) (v : V) : Prop where
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- slot `i` is not full in `m` -/
  notFull : m.tags[i]'inRange ≠ 1
  /-- keys store `k` at slot `i` -/
  keysEq : m'.keys = m.keys.set i k inRange
  /-- values store `v` at slot `i` -/
  valsEq : m'.vals = m.vals.set i v inRange
  /-- tags mark slot `i` full -/
  tagsEq : m'.tags = m.tags.set i 1 inRange

/-- Filling a slot that is not full with key `k` and value `v` gives `k` that value. -/
theorem get_fill {m m' : Map V n} {i x : Nat} {k : UInt64} {v : V} (hf : FillMapStep m m' i k v) :
    m'.get x = if x = k.toNat then some v else m.get x := by
  have hi := hf.inRange
  have htagsOther : ∀ j, j ≠ i → m'.tags[j]? = m.tags[j]? := by
    intro j hj
    rw [hf.tagsEq]
    simp [Ne.symm hj]
  have hkeysOther : ∀ j, j ≠ i → m'.keys[j]? = m.keys[j]? := by
    intro j hj
    rw [hf.keysEq]
    simp [Ne.symm hj]
  have hvalsOther : ∀ j, j ≠ i → m'.vals[j]? = m.vals[j]? := by
    intro j hj
    rw [hf.valsEq]
    simp [Ne.symm hj]
  have hfull : Full m'.tags i := by
    rw [hf.tagsEq]
    simp [Full]
  have hkeyAt : keyOf m'.keys i = k.toNat := by
    rw [hf.keysEq]
    simp [keyOf]
  have hvalAt : m'.vals[i]? = some v := by
    rw [hf.valsEq]
    simp
  exact
    get_put
      ⟨hi, htagsOther, hkeysOther, hvalsOther, hfull, hkeyAt, hvalAt, fun h =>
        absurd ((full_iff hi).mp h) hf.notFull⟩
      x

/-- Evidence that `m'` marks non-full slot `i` of `m` full. This is proof-only evidence. -/
private structure FillSizeStep (m m' : Map V n) (i : Nat) : Prop where
  /-- slot `i` lies in the row -/
  inRange : i < n
  /-- slot `i` is not full in `m` -/
  notFull : m.tags[i]'inRange ≠ 1
  /-- tags mark slot `i` full -/
  tagsEq : m'.tags = m.tags.set i 1 inRange

/-- Filling a slot that is not full adds one entry. -/
theorem size_fill {m m' : Map V n} {i : Nat} (hf : FillSizeStep m m' i) : m'.size = m.size + 1 := by
  rw [size_set hf.inRange hf.tagsEq]
  simp [hf.notFull]

/-- Marking a full slot removed takes its key out of the map. -/
theorem get_remove {m : Map V n} {i : Nat} {hi : i < n} (hfull : m.tags[i] = 1)
    {w : MapWf m.keys (m.tags.set i 2 hi)} (x : Nat) :
    ({ keys := m.keys, vals := m.vals, tags := m.tags.set i 2 hi, wf := w } : Map V n).get x =
      if x = keyOf m.keys i then none else m.get x :=
  get_erase (m := m) (m' := { keys := m.keys, vals := m.vals, tags := m.tags.set i 2 hi, wf := w })
    ⟨hi, fun j hj => by simp [Ne.symm hj], fun _ _ => rfl, fun _ _ => rfl, (full_iff hi).mpr hfull,
      by simp [Full]⟩
    x

/-- Removing a full slot's entry takes one away. -/
theorem size_remove {m : Map V n} {i : Nat} {hi : i < n} (hfull : m.tags[i] = 1)
    {w : MapWf m.keys (m.tags.set i 2 hi)} :
    ({ keys := m.keys, vals := m.vals, tags := m.tags.set i 2 hi, wf := w } : Map V n).size + 1 =
      m.size := by
  rw [size_set hi rfl]
  simp [hfull]
  have : 1 ≤ m.size := by
    unfold size
    exact List.count_pos_iff.mpr (List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [hfull]⟩)
  omega

end Map

-- the home slot of key `k`, where its probe starts
set_option mp.autoProve false in
mp def Map.home (m : &(Map V n)) (k : UInt64) ensures result = homeOf k n : usize := do
  let c : usize := n
  (k % c.toUInt64).toUsize

mp prove Map.home by
  intro n _ m k
  have h64 : n < 18446744073709551616 := by
    have := m.le_sizeMax
    unfold sizeMax at this
    omega
  have hlt := Nat.mod_lt k.toNat m.pos
  have hle := m.le_sizeMax
  vcgen [Map.home, Map.home.Pre, Map.home.Post]
  all_goals simp_all [Map.home.Post, homeOf, Scalar.toNat, Nat.mod_eq_of_lt h64]
  all_goals omega

set_option mp.autoProve false in
mp def Map.probe (m : &(Map V n)) (k : UInt64) ensures Probed m k result : usize := do
  let c : usize := n
  let mut i := Map.home (&m) k
  let mut free : usize := c
  for _ in 0...<n do
    let t := m.tags[i]
    if t == 0 then
      if free == c then
        return i
      else
        return free
    if t == 1 then
      if m.keys[i] == k then
        return i
    else if free == c then
      free := i
    i := if i + 1 == c then 0 else i + 1
  return free

mp prove Map.probe by
  intro n _ m k
  have := m.pos
  have := m.le_sizeMax
  vcgen [Map.probe, Map.probe.Pre, Map.probe.Post] invariants
  · fun pref suff (s : Option Nat × Nat × Nat) =>
    (suff ≠ [] → s.1 = none) ∧
      (s.1 = none → ProbeInv m k.toNat pref.length s.2.1 s.2.2) ∧
      (∀ r, s.1 = some r → Probed m k.toNat r)
  all_goals
    try
      simp only [beq_iff_eq, List.length_append, List.length_singleton, reduceCtorEq,
        not_false_eq_true, forall_const, Option.some.injEq, true_and, implies_true, forall_eq',
        List.cons_ne_nil, Scalar.toNat_usize, Scalar.bound_usize, length_range_usize] at *
  all_goals try obtain ⟨rfl, hlen⟩ := Range.split_usize ‹Range.toList _ = _ ++ _ :: _›
  all_goals
    try (
        unfold sizeMax at *
        omega)
  -- the slot read is in the row, since fewer than `n` slots were passed
  all_goals
    try (
        obtain ⟨hnone, hinv, -⟩ := ‹_ = none ∧ _›
        exact absurd ((hinv hnone).lt (by omega)) ‹_›)
  -- each step and each return keeps the invariant or meets the postcondition by a lemma above
  all_goals
    grind [ProbeInv.start, ProbeInv.pass, ProbeInv.skip, ProbeInv.vacant, ProbeInv.done,
      ProbeInv.found, ProbeInv.PassStep, ProbeInv.SkipStep, Map.home.Pre, Map.probe.Post,
      Map.home.Post]

-- whether the map has an entry for `k`
set_option mp.autoProve false in
mp def Map.contains (m : &(Map V n)) (k : UInt64) ensures (result = true ↔ m.get k ≠ none) : Bool :=
  do
  let i := Map.probe (&m) k
  let c : usize := n
  if i < c then
    return m.tags[i] == 1
  return false

mp prove Map.contains by
  mp_vcgen
  all_goals simp only [Map.contains.Post, Map.probe.Post, Map.probe.Pre, decide_eq_true_eq] at *
  -- a full slot holds the key's entry, and otherwise the map has none
  case post.then =>
    by_cases hfull : m.tags[r] = 1
    · simp [hfull, (h_probe.get_full h_then hfull).2]
    · simp [hfull, h_probe.get_none fun _ => hfull]
  all_goals grind [Probed.get_none]

-- the value of key `k`, or `err` when the map has none
set_option mp.autoProve false in
public mp def Map.find (m : &(Map V n)) (k : UInt64) ensures
  (∀ v, result = ok v → m.get k = some v) ∧ (result = err () → m.get k = none) : Result Unit V := do
  let i := Map.probe (&m) k
  let c : usize := n
  if i < c then
    if m.tags[i] == 1 then
      return ok m.vals[i]
  return err ()

mp prove Map.find by
  mp_vcgen
  all_goals
    simp only [Map.find.Post, Map.probe.Post, Map.probe.Pre, beq_iff_eq, decide_eq_true_eq] at *
  -- a full slot holds the key's entry, and otherwise the map has none
  case post.then.then =>
    refine ⟨fun v hv => ?_, fun h => nomatch h⟩
    cases hv
    exact (h_probe.get_full h_then h_then_2).2
  all_goals grind [Probed.get_none]

-- give key `k` the value `v`, which fails when the map has no entry for `k` and no slot left
set_option mp.autoProve false in
public mp def atomic Map.insert (m : &mut (Map V n)) (k : UInt64) (v : &V) ensures
  (result = ok () →
      (∀ x, m'.get x = if x = k then some v else m.get x) ∧
        m'.size = if m.get k = none then m.size + 1 else m.size) ∧
    (result = err () → m.get k = none ∧ m.size = n) :
  Result Unit Unit := do
  let i := Map.probe (&m) k
  let c : usize := n
  if i == c then
    return err ()
  if m.tags[i] == 1 then
    m.vals[i] := v
  else
    m.keys[i] := k
    m.vals[i] := v
    m.tags[i] := 1
  return ok ()

mp prove Map.insert by
  mp_vcgen
  all_goals simp only [Map.insert.Post, Map.probe.Post, Map.probe.Pre, beq_iff_eq] at *
  -- every slot is full, so the map has no entry for the key and no room for one
  case post.then =>
    subst h_then
    exact ⟨⟨nofun, fun _ => ⟨h_probe.get_none (by omega), h_probe.all_full⟩⟩, fun _ _ => trivial⟩
  -- the key's slot takes the new value
  case post.else.then =>
    obtain ⟨hkey, hget⟩ := h_probe.get_full ‹r < n› h_then
    have hstep : Map.SetValStep m ⟨m.keys, m.vals.set r v ‹r < n›, m.tags, m.wf⟩ r v :=
      ⟨‹r < n›, h_then, rfl, rfl, rfl⟩
    refine ⟨⟨fun _ => ⟨fun x => ?_, by simp [hget, Map.size]⟩, nofun⟩, nofun⟩
    rw [Map.get_setVal hstep, hkey]
  -- a slot that is not full takes the key and the value
  case post.else.else =>
    have hnone := h_probe.get_none fun _ => h_else_2
    refine
      ⟨⟨fun _ => ⟨fun x => Map.get_fill (m := m) ⟨‹r < n›, h_else_2, rfl, rfl, rfl⟩, ?_⟩, nofun⟩,
        nofun⟩
    rw [Map.size_fill (m := m) ⟨‹r < n›, h_else_2, rfl⟩]
    simp [hnone]
  -- the probe gives a slot of the row or `n`, and filling the slot or writing its key keeps the
  -- map well formed
  mp_case obligation =>
    have hle := h_probe.le
    try omega
    try exact absurd (h_probe.wf_fill ‹r < n› h_else_2) ‹¬MapWf _ _›
    try
      exact
        absurd (MapWf.setKey ⟨m.wf, ‹r < n›, fun hf => h_else_2 ((full_iff ‹r < n›).mp hf)⟩)
          ‹¬MapWf _ _›

-- give key `k` the value `v`, which fails when the map has no entry for `k`
set_option mp.autoProve false in
mp def atomic Map.update (m : &mut (Map V n)) (k : UInt64) (v : &V) ensures
  (result = ok () → (∀ x, m'.get x = if x = k then some v else m.get x) ∧ m'.size = m.size) ∧
    (result = err () → m.get k = none) :
  Result Unit Unit := do
  let i := Map.probe (&m) k
  let c : usize := n
  if i < c then
    if m.tags[i] == 1 then
      m.vals[i] := v
      return ok ()
  return err ()

mp prove Map.update by
  mp_vcgen
  all_goals simp only [Map.probe.Post, Map.probe.Pre, beq_iff_eq, decide_eq_true_eq] at *
  -- the key's slot takes the new value
  case
    post.then.then =>
    have hstep : Map.SetValStep m ⟨m.keys, m.vals.set r v h_then, m.tags, m.wf⟩ r v :=
      ⟨h_then, h_then_2, rfl, rfl, rfl⟩
    refine ⟨fun _ => ⟨fun x => ?_, rfl⟩, nofun⟩
    rw [Map.get_setVal hstep, (h_probe.get_full h_then h_then_2).1]
  -- the probe gives a slot that is not full, or `n`, so the map has no entry for the key
  case post.then.else => exact ⟨nofun, fun _ => h_probe.get_none fun _ => h_else⟩
  case post.else => exact ⟨nofun, fun _ => h_probe.get_none (absurd · h_else)⟩
  all_goals omega

-- remove the entry of key `k`, which fails when the map has none
set_option mp.autoProve false in
public mp def atomic Map.remove (m : &mut (Map V n)) (k : UInt64) ensures
  (result = ok () → (∀ x, m'.get x = if x = k then none else m.get x) ∧ m'.size + 1 = m.size) ∧
    (result = err () → m.get k = none) :
  Result Unit Unit := do
  let i := Map.probe (&m) k
  let c : usize := n
  if i < c then
    if m.tags[i] == 1 then
      m.tags[i] := 2
      return ok ()
  return err ()

mp prove Map.remove by
  mp_vcgen
  all_goals
    simp only [Map.remove.Post, Map.probe.Post, Map.probe.Pre, beq_iff_eq, decide_eq_true_eq,
      reduceCtorEq, false_implies, implies_true, and_true, true_and, forall_const] at *
  -- the key's slot is marked removed
  case post.then.then =>
    refine ⟨fun x => ?_, Map.size_remove h_then_2⟩
    rw [Map.get_remove h_then_2, (h_probe.get_full h_then h_then_2).1]
  case obligation.then.then => exact absurd (m.wf.remove h_then) ‹_›
  -- the probe gives a slot that is not full, or `n`, so the map has no entry for the key
  case post.then.else => exact h_probe.get_none fun _ => h_else
  case post.else => exact h_probe.get_none (absurd · h_else)
  all_goals omega

-- remove every entry: mark every slot removed, then vacant
set_option mp.autoProve false in
public mp def Map.clear (m : &mut (Map V n)) ensures (∀ x, m'.get x = none) ∧ m'.size = 0 : Unit :=
  do
  for i in 0...<n do
    m.tags[i] := 2
  for i in 0...<n do
    m.tags[i] := 0

mp prove Map.clear by
  intro n V m
  have := m.le_sizeMax
  vcgen [Map.clear, Map.clear.Pre, Map.clear.Post] invariants
  · fun pref _ (s : Option Empty × Map V n) => ∀ j, j < pref.length → s.2.tags[j]? = some 2
  · fun pref _ (s : Option Empty × Map V n) =>
    (∀ j, j < n → ¬Full s.2.tags j) ∧ ∀ j, j < pref.length → s.2.tags[j]? = some 0
  all_goals
    simp only [length_range_usize, List.length_append, List.length_singleton, List.length_nil,
      Scalar.toNat_usize, Nat.sub_zero] at *
  all_goals try obtain ⟨rfl, hlen⟩ := Range.split_usize ‹Range.toList _ = _ ++ _ :: _›
  all_goals
    try (
        unfold sizeMax at *
        omega)
  -- the first loop marks a slot removed per step, the second marks one vacant, and a map without
  -- a full slot has no entries
  all_goals
    grind [Map.clear.Post, Full, Map.get_of_none_full, Map.size_of_none_full, MapWf.remove,
      MapWf.vacate, VacateOk, Vector.getElem?_set]

/-! ## Pure functional model and refinement -/

namespace Map

/-- Pure association-list model of a map, listing each full slot's `(key, val)` pair. -/
@[expose]
public def toAssoc (m : Map V n) : List (Nat × V) :=
  (List.range n).filterMap fun i =>
    if Full m.tags i then (m.vals[i]?).map fun v => (keyOf m.keys i, v) else none

/-- Pure functional insertion into an association list, replacing any existing entry for `k`. -/
@[expose]
public def assocInsert (l : List (Nat × V)) (k : Nat) (v : V) : List (Nat × V) :=
  (k, v) :: l.filter (fun p => p.1 != k)

/-- Pure functional deletion from an association list, removing any entry for `k`. -/
@[expose]
public def assocDelete (l : List (Nat × V)) (k : Nat) : List (Nat × V) :=
  l.filter (fun p => p.1 != k)

private theorem nodupKeys_filterMap {l : List Nat} (hl : l.Nodup) {f : Nat → Option (Nat × V)}
    (hinj : ∀ i ∈ l, ∀ j ∈ l, ∀ p q, f i = some p → f j = some q → p.1 = q.1 → i = j) :
    ((l.filterMap f).map Prod.fst).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.nodup_cons] at hl
    have ih' := ih hl.2 fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])
    simp only [List.filterMap_cons]
    cases hi : f i with
    | none => exact ih'
    | some p =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      simp only [List.mem_map, List.mem_filterMap] at hmem
      rcases hmem with ⟨q, ⟨j, hj, hfj⟩, hq⟩
      have heq := hinj i (by simp) j (by simp [hj]) p q hi hfj hq.symm
      rw [← heq] at hj
      exact hl.1 hj

/-- Every key appears at most once in `m.toAssoc`. -/
public theorem toAssoc_nodupKeys (m : Map V n) : (m.toAssoc.map Prod.fst).Nodup := by
  refine nodupKeys_filterMap List.nodup_range fun i hi j hj p q hp hq hpk => ?_
  simp only [List.mem_range] at hi hj
  by_cases hfi : Full m.tags i <;> by_cases hfj : Full m.tags j
  · simp only [hfi, hfj, ↓reduceIte, Option.map_eq_some_iff] at hp hq
    rcases hp with ⟨vi, _, rfl⟩
    rcases hq with ⟨vj, _, rfl⟩
    exact m.wf.2.1 i hi j hj ⟨hfi, hfj, hpk⟩
  · simp [hfj] at hq
  · simp [hfi] at hp
  · simp [hfi] at hp

/-- A pair `(k, v)` is in `m.toAssoc` iff `m.get k = some v`. -/
public theorem mem_toAssoc_iff (m : Map V n) (k : Nat) (v : V) :
    (k, v) ∈ m.toAssoc ↔ m.get k = some v := by
  constructor
  · intro hmem
    simp only [toAssoc, List.mem_filterMap, List.mem_range] at hmem
    rcases hmem with ⟨i, hi, hfi⟩
    by_cases hfull : Full m.tags i
    · simp only [hfull, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfi
      obtain ⟨v', hv', hpair⟩ := hfi
      obtain ⟨rfl, rfl⟩ := hpair
      rw [get_slot hi hfull, hv']
    · simp [hfull] at hfi
  · intro hget
    unfold get at hget
    simp only [Bool.decide_and] at hget
    cases hf :
      (List.range n).find? (fun i => decide (Full m.tags i) && decide (keyOf m.keys i = k)) with
    | none => simp [hf] at hget
    | some i =>
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [hf] at hget
      simp only [Option.bind_some] at hget
      simp only [toAssoc, List.mem_filterMap, List.mem_range]
      exact ⟨i, hi, by simp [hp.1, hp.2, hget]⟩

private theorem lookup_eq_some_iff_of_nodup :
    ∀ {l : List (Nat × V)}, (l.map Prod.fst).Nodup → ∀ k v, List.lookup k l = some v ↔ (k, v) ∈ l
  | [], _, _, _ => by simp [List.lookup]
  | (a, b) :: l, hnd, k, v => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup, List.mem_cons, Prod.mk.injEq]
    by_cases hka : k == a
    · have hka' : k = a := beq_iff_eq.mp hka
      subst hka'
      simp only [beq_self_eq_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact Or.inl ⟨trivial, rfl⟩
      · rintro (⟨_, rfl⟩ | hmem)
        · rfl
        · exact absurd (List.mem_map.mpr ⟨(k, v), hmem, rfl⟩) hnd.1
    · have hne : k ≠ a := fun h => hka (beq_iff_eq.mpr h)
      simp only [hka, lookup_eq_some_iff_of_nodup hnd.2 k v]
      simp [hne]

/-- Looking up `k` in `m.toAssoc` agrees with `m.get k`. -/
public theorem lookup_toAssoc (m : Map V n) (k : Nat) : List.lookup k m.toAssoc = m.get k := by
  apply Option.ext
  intro v
  rw [lookup_eq_some_iff_of_nodup (toAssoc_nodupKeys m) k v, mem_toAssoc_iff]

private theorem length_filterMap_ite {l : List Nat} (p : Nat → Bool) (g : Nat → Option (Nat × V))
    (hg : ∀ i ∈ l, p i = true → (g i).isSome) :
    (l.filterMap (fun i => if p i then g i else none)).length = l.countP p := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih' := ih fun j hj hp => hg j (by simp [hj]) hp
    by_cases hp : p i = true
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hg i (by simp) hp)
      simp [hp, hv, ih']
    · have hpf : p i = false := Bool.eq_false_iff.mpr hp
      simp [hpf, ih']

/-- The length of `m.toAssoc` equals `m.size`. -/
public theorem toAssoc_length (m : Map V n) : m.toAssoc.length = m.size := by
  unfold toAssoc
  have hfn :
    (fun i =>
        if Full m.tags i then Option.map (fun v => (keyOf m.keys i, v)) m.vals[i]? else none) =
      (fun i =>
        if decide (Full m.tags i) = true then Option.map (fun v => (keyOf m.keys i, v)) m.vals[i]?
        else none) := by
    funext i
    simp
  rw [hfn]
  rw [length_filterMap_ite (fun i => decide (Full m.tags i))
      (fun i => (m.vals[i]?).map fun v => (keyOf m.keys i, v))]
  · suffices h :
      ∀ k ≤ n,
        (List.range k).countP (fun i => decide (Full m.tags i)) = (m.tags.toList.take k).count 1
      by
      have hn := h n (Nat.le_refl n)
      rw [List.take_of_length_le (by simp)] at hn
      exact hn
    intro k hk
    induction k with
    | zero => simp
    | succ k
      ih =>
      have hk' : k < m.tags.toList.length := by
        simp
        omega
      rw [List.range_succ, List.countP_append, ih (by omega), List.take_succ_eq_append_getElem hk',
        List.count_append]
      simp [Full, Vector.getElem?_eq_getElem (by omega : k < n), List.count_cons, beq_iff_eq]
  · intro i hi hfull
    rw [List.mem_range] at hi
    simp [Vector.getElem?_eq_getElem hi]

/-- Looking up `x` after `assocInsert` returns `some v` for `k` and delegates otherwise. -/
public theorem lookup_assocInsert (l : List (Nat × V)) (k : Nat) (v : V) (x : Nat) :
    List.lookup x (assocInsert l k v) = if x = k then some v else List.lookup x l := by
  unfold assocInsert
  by_cases hxk : x = k
  · subst hxk
    simp [List.lookup]
  · have hxb : (x == k) = false := beq_false_of_ne hxk
    simp only [List.lookup, hxb, hxk]
    induction l with
    | nil => simp [List.lookup]
    | cons p l ih =>
      rcases p with ⟨a, b⟩
      by_cases hak : a = k
      · subst hak
        simp [List.lookup, hxb, ih]
      · have hab : (a != k) = true := bne_iff_ne.mpr hak
        simp only [List.filter_cons, hab, ↓reduceIte, List.lookup]
        by_cases hxa : x == a <;> simp [hxa, ih]

/-- Looking up `x` after `assocDelete` returns `none` for `k` and delegates otherwise. -/
public theorem lookup_assocDelete (l : List (Nat × V)) (k : Nat) (x : Nat) :
    List.lookup x (assocDelete l k) = if x = k then none else List.lookup x l := by
  unfold assocDelete
  induction l with
  | nil => simp [List.lookup]
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases hak : a = k
    · subst hak
      by_cases hxa : x = a
      · subst hxa
        simp [ih]
      · have hxb' : (x == a) = false := beq_false_of_ne hxa
        simp [List.lookup, hxb', hxa, ih]
    · have hab : (a != k) = true := bne_iff_ne.mpr hak
      simp only [List.filter_cons, hab, ↓reduceIte, List.lookup]
      by_cases hxa : x == a
      · have hxa' : x = a := beq_iff_eq.mp hxa
        subst hxa'
        simp [hak]
      · simp [hxa, ih]

/-- An insertion update preserves key uniqueness, never loses live entries, and refines
`assocInsert`, proved via `lookup_toAssoc` and `mem_toAssoc_iff`. -/
public theorem toAssoc_insert_refines {m m' : Map V n} {k : Nat} {v : V}
    (hget : ∀ x, m'.get x = if x = k then some v else m.get x) :
    (∀ x, List.lookup x m'.toAssoc = List.lookup x (assocInsert m.toAssoc k v)) ∧
      (∀ x w, (x, w) ∈ m'.toAssoc ↔ (x = k ∧ w = v) ∨ (x ≠ k ∧ (x, w) ∈ m.toAssoc)) ∧
      (m'.toAssoc.map Prod.fst).Nodup := by
  refine ⟨fun x => ?_, fun x w => ?_, toAssoc_nodupKeys m'⟩
  · rw [lookup_toAssoc, hget x, lookup_assocInsert, lookup_toAssoc]
  · rw [mem_toAssoc_iff, hget x]
    by_cases hxk : x = k
    · subst hxk
      simp [mem_toAssoc_iff, eq_comm]
    · simp [hxk, mem_toAssoc_iff]

/-- A deletion update preserves key uniqueness, never loses live entries, and refines
`assocDelete`, proved via `lookup_toAssoc` and `mem_toAssoc_iff`. -/
public theorem toAssoc_delete_refines {m m' : Map V n} {k : Nat}
    (hget : ∀ x, m'.get x = if x = k then none else m.get x) :
    (∀ x, List.lookup x m'.toAssoc = List.lookup x (assocDelete m.toAssoc k)) ∧
      (∀ x w, (x, w) ∈ m'.toAssoc ↔ x ≠ k ∧ (x, w) ∈ m.toAssoc) ∧
      (m'.toAssoc.map Prod.fst).Nodup := by
  refine ⟨fun x => ?_, fun x w => ?_, toAssoc_nodupKeys m'⟩
  · rw [lookup_toAssoc, hget x, lookup_assocDelete, lookup_toAssoc]
  · rw [mem_toAssoc_iff, hget x]
    by_cases hxk : x = k
    · subst hxk
      simp
    · simp [hxk, mem_toAssoc_iff]

/-- A cleared map has an empty association-list model. -/
public theorem toAssoc_clear_eq {m' : Map V n} (hget : ∀ x, m'.get x = none) : m'.toAssoc = [] := by
  cases h : m'.toAssoc with
  | nil => rfl
  | cons p l =>
    exfalso
    have hmem : p ∈ m'.toAssoc := by simp [h]
    have hg := (mem_toAssoc_iff m' p.1 p.2).mp hmem
    rw [hget p.1] at hg
    simp at hg

/-- `Map.find`'s postcondition refines `List.lookup` on `m.toAssoc`. -/
public theorem find_refines_toAssoc {m : Map V n} {k : UInt64} {res : Result Unit V}
    (h : Map.find.Post m k res) :
    (∀ v, res = ok v → List.lookup k.toNat m.toAssoc = some v) ∧
      (res = err () → List.lookup k.toNat m.toAssoc = none) := by
  simpa [Map.find.Post, lookup_toAssoc] using h

/-- `Map.insert`'s postcondition refines `assocInsert` on `m.toAssoc`. -/
public theorem insert_refines_toAssoc {m m' : Map V n} {k : UInt64} {v : V} {res : Result Unit Unit}
    (h : Map.insert.Post m k v res m') :
    (res = ok () →
        (∀ x, List.lookup x m'.toAssoc = List.lookup x (assocInsert m.toAssoc k.toNat v)) ∧
          m'.toAssoc.length =
            if List.lookup k.toNat m.toAssoc = none then m.toAssoc.length + 1
            else m.toAssoc.length) ∧
      (res = err () → List.lookup k.toNat m.toAssoc = none ∧ m.toAssoc.length = n) := by
  simp only [Map.insert.Post] at h
  refine ⟨fun hok => ?_, fun herr => ?_⟩
  · obtain ⟨hget, hsz⟩ := h.1.1 hok
    refine ⟨(toAssoc_insert_refines hget).1, ?_⟩
    rw [toAssoc_length, toAssoc_length, lookup_toAssoc]
    exact hsz
  · obtain ⟨hnone, hsz⟩ := h.1.2 herr
    rw [lookup_toAssoc, toAssoc_length]
    exact ⟨hnone, hsz⟩

/-- `Map.remove`'s postcondition refines `assocDelete` on `m.toAssoc`. -/
public theorem remove_refines_toAssoc {m m' : Map V n} {k : UInt64} {res : Result Unit Unit}
    (h : Map.remove.Post m k res m') :
    (res = ok () →
        (∀ x, List.lookup x m'.toAssoc = List.lookup x (assocDelete m.toAssoc k.toNat)) ∧
          m'.toAssoc.length + 1 = m.toAssoc.length) ∧
      (res = err () → List.lookup k.toNat m.toAssoc = none) := by
  simp only [Map.remove.Post] at h
  refine ⟨fun hok => ?_, fun herr => ?_⟩
  · obtain ⟨hget, hsz⟩ := h.1.1 hok
    refine ⟨(toAssoc_delete_refines hget).1, ?_⟩
    rw [toAssoc_length, toAssoc_length]
    exact hsz
  · rw [lookup_toAssoc]
    exact h.1.2 herr

/-- `Map.clear`'s postcondition empties `m'.toAssoc`. -/
public theorem clear_refines_toAssoc {m m' : Map V n} (h : Map.clear.Post m () m') :
    m'.toAssoc = [] :=
  toAssoc_clear_eq h.1

end Map

end Millipede.Lib

mp unit
