module

public import Millipede.Meta
public import Millipede.Lib.Bytes
public import Millipede.Lib.Writer

/-!
# Wire serialization over writers and readers

Reusable big-endian and little-endian wire codecs over `Writer UInt8` and `Reader UInt8`, built on
`Millipede.Lib.Bytes` (`BE2`, `LE2`, `BE4`, `LE4`, `BE8`, `LE8`) and `Millipede.Lib.Writer`
(`Writer.stickyPut`), together with pure `List UInt8` wire models (`encodeU32`, `encodeU64`,
`takeU32`, `takeU64`) and reader/slice list lemmas.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Lib

/-! ## Pure wire models and lemmas -/

/-- Encode a `UInt32` as 4 big-endian bytes. -/
@[expose]
public def encodeU32 (v : UInt32) : List UInt8 :=
  encodeBE 4 v.toNat

/-- Encode a `UInt64` as 8 big-endian bytes. -/
@[expose]
public def encodeU64 (v : UInt64) : List UInt8 :=
  encodeBE 8 v.toNat

/-- Decode a big-endian `UInt32` from the front of a byte list. -/
@[expose]
public def takeU32 (b : List UInt8) : Option (UInt32 × List UInt8) :=
  if b.length < 4 then none else some (UInt32.ofNat (decodeBE (b.take 4)), b.drop 4)

/-- Decode a big-endian `UInt64` from the front of a byte list. -/
@[expose]
public def takeU64 (b : List UInt8) : Option (UInt64 × List UInt8) :=
  if b.length < 8 then none else some (UInt64.ofNat (decodeBE (b.take 8)), b.drop 8)

@[simp]
public theorem length_encodeBE (w v : Nat) : (encodeBE w v).length = w := by
  induction w generalizing v <;> simp_all [encodeBE]

@[simp]
public theorem length_encodeLE (w v : Nat) : (encodeLE w v).length = w := by simp [encodeLE]

@[simp]
public theorem length_encodeU32 (v : UInt32) : (encodeU32 v).length = 4 :=
  length_encodeBE 4 v.toNat

@[simp]
public theorem length_encodeU64 (v : UInt64) : (encodeU64 v).length = 8 :=
  length_encodeBE 8 v.toNat

@[simp]
public theorem takeU32_encode (v : UInt32) (r : List UInt8) :
    takeU32 (encodeU32 v ++ r) = some (v, r) := by
  unfold takeU32 encodeU32
  simp [length_encodeBE, List.take_left', List.drop_left', Nat.mod_eq_of_lt v.toNat_lt]

@[simp]
public theorem takeU32_encode_nil (v : UInt32) : takeU32 (encodeU32 v) = some (v, []) := by
  simpa using takeU32_encode v []

@[simp]
public theorem takeU64_encode (v : UInt64) (r : List UInt8) :
    takeU64 (encodeU64 v ++ r) = some (v, r) := by
  unfold takeU64 encodeU64
  simp [length_encodeBE, List.take_left', List.drop_left', Nat.mod_eq_of_lt v.toNat_lt]

@[simp]
public theorem takeU64_encode_nil (v : UInt64) : takeU64 (encodeU64 v) = some (v, []) := by
  simpa using takeU64_encode v []

public theorem takeU32_length {b r : List UInt8} {v : UInt32} (h : takeU32 b = some (v, r)) :
    b.length = 4 + r.length := by
  unfold takeU32 at h
  split at h <;>
    (first
      | contradiction
      | (cases h; simp; omega))

public theorem takeU64_length {b r : List UInt8} {v : UInt64} (h : takeU64 b = some (v, r)) :
    b.length = 8 + r.length := by
  unfold takeU64 at h
  split at h <;>
    (first
      | contradiction
      | (cases h; simp; omega))

/-! ## Reader and slice list lemmas -/

public theorem nat_le_of_decide_lt_false {a b : Nat} (h : decide (b < a) = false) : a ≤ b := by
  by_cases hm : b < a <;>
    (first
      | omega
      | simp [hm] at h)

public theorem slice_toList_getElem (s : Slice UInt8) (i : Nat) (h1 : i < s.toList.length)
    (h2 : i < s.len) : s.toList[i]'h1 = s.toVector[i]'h2 :=
  rfl

theorem slice_vec2_eq (s : Slice UInt8) (k : Nat) (h0 : k < s.len) (h1 : k + 1 < s.len) :
    [s.toVector[k]'h0, s.toVector[k + 1]'h1] =
      [s.toList[k]'(by simpa using h0), s.toList[k + 1]'(by simpa using h1)] :=
  rfl

theorem slice_vec4_eq (s : Slice UInt8) (k : Nat) (h0 : k < s.len) (h1 : k + 1 < s.len)
    (h2 : k + 2 < s.len) (h3 : k + 3 < s.len) :
    [s.toVector[k]'h0, s.toVector[k + 1]'h1, s.toVector[k + 2]'h2, s.toVector[k + 3]'h3] =
      [s.toList[k]'(by simpa using h0), s.toList[k + 1]'(by simpa using h1),
        s.toList[k + 2]'(by simpa using h2), s.toList[k + 3]'(by simpa using h3)] :=
  rfl

theorem slice_vec8_eq (s : Slice UInt8) (k : Nat) (h0 : k < s.len) (h1 : k + 1 < s.len)
    (h2 : k + 2 < s.len) (h3 : k + 3 < s.len) (h4 : k + 4 < s.len) (h5 : k + 5 < s.len)
    (h6 : k + 6 < s.len) (h7 : k + 7 < s.len) :
    [s.toVector[k]'h0, s.toVector[k + 1]'h1, s.toVector[k + 2]'h2, s.toVector[k + 3]'h3,
        s.toVector[k + 4]'h4, s.toVector[k + 5]'h5, s.toVector[k + 6]'h6, s.toVector[k + 7]'h7] =
      [s.toList[k]'(by simpa using h0), s.toList[k + 1]'(by simpa using h1),
        s.toList[k + 2]'(by simpa using h2), s.toList[k + 3]'(by simpa using h3),
        s.toList[k + 4]'(by simpa using h4), s.toList[k + 5]'(by simpa using h5),
        s.toList[k + 6]'(by simpa using h6), s.toList[k + 7]'(by simpa using h7)] :=
  rfl

public theorem list_take_take_2 {α : Type} (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length)
    (h2 : 2 ≤ hi - lo) :
    List.take 2 (List.take (hi - lo) (List.drop lo xs)) =
      [xs[lo]'(by omega), xs[lo + 1]'(by omega)] := by
  rw [List.take_take, Nat.min_eq_left h2]
  apply
    List.ext_getElem
      (by
        simp [List.length_take, List.length_drop]; omega)
  intro i h1 _
  rcases i with _ | _ | i <;>
    (first
      | (simp only [List.length_take, List.length_drop] at h1; omega)
      | simp [List.getElem_take, List.getElem_drop])

public theorem list_take_take_4 {α : Type} (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length)
    (h4 : 4 ≤ hi - lo) :
    List.take 4 (List.take (hi - lo) (List.drop lo xs)) =
      [xs[lo]'(by omega), xs[lo + 1]'(by omega), xs[lo + 2]'(by omega), xs[lo + 3]'(by omega)] := by
  rw [List.take_take, Nat.min_eq_left h4]
  apply
    List.ext_getElem
      (by
        simp [List.length_take, List.length_drop]; omega)
  intro i h1 _
  rcases i with _ | _ | _ | _ | i <;>
    (first
      | (simp only [List.length_take, List.length_drop] at h1; omega)
      | simp [List.getElem_take, List.getElem_drop])

public theorem list_take_take_8 {α : Type} (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length)
    (h8 : 8 ≤ hi - lo) :
    List.take 8 (List.take (hi - lo) (List.drop lo xs)) =
      [xs[lo]'(by omega), xs[lo + 1]'(by omega), xs[lo + 2]'(by omega), xs[lo + 3]'(by omega),
        xs[lo + 4]'(by omega), xs[lo + 5]'(by omega), xs[lo + 6]'(by omega),
        xs[lo + 7]'(by omega)] := by
  rw [List.take_take, Nat.min_eq_left h8]
  apply
    List.ext_getElem
      (by
        simp [List.length_take, List.length_drop]; omega)
  intro i h1 _
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    (first
      | (simp only [List.length_take, List.length_drop] at h1; omega)
      | simp [List.getElem_take, List.getElem_drop])

public theorem list_take_min_succ {α : Type} (xs : List α) (lo hi i : Nat) (hhi : hi ≤ xs.length)
    (hiLt : i < hi - lo) :
    List.take (i + 1) (List.take (hi - lo) (List.drop lo xs)) =
      List.take i (List.take (hi - lo) (List.drop lo xs)) ++ [xs[i + lo]'(by omega)] := by
  have hlen : (List.take (hi - lo) (List.drop lo xs)).length = hi - lo := by
    simp [List.length_take, List.length_drop]; omega
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.getElem_take,
    List.getElem_drop]
  congr 2
  have hadd : lo + i = i + lo := Nat.add_comm _ _
  simp only [hadd]

public theorem list_take_drop_forall_ne {α : Type} (xs : List α) (lo hi : Nat)
    (hhi : hi ≤ xs.length) (x : α) (h : ∀ j : Nat, j < hi - lo → xs[lo + j]? ≠ some x) :
    ∀ b ∈ List.take (hi - lo) (List.drop lo xs), b ≠ x := by
  intro b hb
  rw [List.mem_iff_getElem] at hb
  rcases hb with ⟨j, hj, rfl⟩
  have hj' : j < hi - lo := Nat.lt_of_lt_of_le hj (List.length_take_le _ _)
  have hne := h j hj'
  rw [List.getElem?_eq_getElem (by omega)] at hne
  simp only [List.getElem_take, List.getElem_drop, ne_eq, Option.some.injEq] at hne ⊢
  exact hne

/-! ## Sticky writer codecs -/

-- Write a 2-byte big-endian integer to `w`.
public mp def putBE2 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt64) requires
  v < 2 ^ 16 ensures
  (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeBE 2 v).map UInt8.toNat) : Unit := do
  let f := BE2.of v
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[0]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[1]

mp prove putBE2 by
  mp_vcgen
  all_goals
    simp_all [putBE2.Pre, putBE2.Post, BE2.of.Pre, BE2.of.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post]
  all_goals
    try (
        rw [toList_two] at h_of
        simp [← h_of])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

-- Write a 2-byte little-endian integer to `w`.
public mp def putLE2 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt64) requires
  v < 2 ^ 16 ensures
  (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeLE 2 v).map UInt8.toNat) : Unit := do
  let f := LE2.of v
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[0]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[1]

mp prove putLE2 by
  mp_vcgen
  all_goals
    simp_all [putLE2.Pre, putLE2.Post, LE2.of.Pre, LE2.of.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post]
  all_goals
    try (
        rw [toList_two] at h_of
        simp [← h_of])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

-- Write a 4-byte big-endian integer to `w`.
public mp def putBE4 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt64) requires
  v < 2 ^ 32 ensures
  (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeBE 4 v).map UInt8.toNat) : Unit := do
  let f := BE4.of v
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[0]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[1]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[2]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[3]

mp prove putBE4 by
  mp_vcgen
  all_goals
    simp_all [putBE4.Pre, putBE4.Post, BE4.of.Pre, BE4.of.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post]
  all_goals
    try (
        intro hok
        rw [toList_four] at h_of
        obtain ⟨hb2, _hw2⟩ := h_stickyPut_4.1.1 hok
        obtain ⟨hb1, _hw1⟩ := h_stickyPut_3.1.1 hb2
        obtain ⟨hb0, hw0⟩ := h_stickyPut_2.1.1 hb1
        obtain ⟨hok0, hw⟩ := h_stickyPut.1.1 hb0
        simp [hok0, hw, hw0, ← h_of, List.append_assoc])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

-- Write a 4-byte little-endian integer to `w`.
public mp def putLE4 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt64) requires
  v < 2 ^ 32 ensures
  (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeLE 4 v).map UInt8.toNat) : Unit := do
  let f := LE4.of v
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[0]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[1]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[2]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[3]

mp prove putLE4 by
  mp_vcgen
  all_goals
    simp_all [putLE4.Pre, putLE4.Post, LE4.of.Pre, LE4.of.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post]
  all_goals
    try (
        intro hok
        rw [toList_four] at h_of
        obtain ⟨hb2, _hw2⟩ := h_stickyPut_4.1.1 hok
        obtain ⟨hb1, _hw1⟩ := h_stickyPut_3.1.1 hb2
        obtain ⟨hb0, hw0⟩ := h_stickyPut_2.1.1 hb1
        obtain ⟨hok0, hw⟩ := h_stickyPut.1.1 hb0
        simp [hok0, hw, hw0, ← h_of, List.append_assoc])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

-- Write an 8-byte big-endian integer to `w`.
public mp def putBE8 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt64) ensures
  (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeBE 8 v).map UInt8.toNat) : Unit := do
  let f := BE8.of v
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[0]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[1]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[2]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[3]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[4]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[5]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[6]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[7]

mp prove putBE8 by
  mp_vcgen
  all_goals
    simp_all [putBE8.Pre, putBE8.Post, BE8.of.Pre, BE8.of.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post]
  all_goals
    try (
        intro hok
        rw [toList_eight] at h_of
        obtain ⟨hb6, _hw6⟩ := h_stickyPut_8.1.1 hok
        obtain ⟨hb5, _hw5⟩ := h_stickyPut_7.1.1 hb6
        obtain ⟨hb4, hw4⟩ := h_stickyPut_6.1.1 hb5
        obtain ⟨hb3, hw3⟩ := h_stickyPut_5.1.1 hb4
        obtain ⟨hb2, hw2⟩ := h_stickyPut_4.1.1 hb3
        obtain ⟨hb1, hw1⟩ := h_stickyPut_3.1.1 hb2
        obtain ⟨hb0, hw0⟩ := h_stickyPut_2.1.1 hb1
        obtain ⟨hok0, hw⟩ := h_stickyPut.1.1 hb0
        simp [hok0, hw, hw0, hw1, hw2, hw3, hw4, ← h_of, List.append_assoc])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

-- Write an 8-byte little-endian integer to `w`.
public mp def putLE8 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt64) ensures
  (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeLE 8 v).map UInt8.toNat) : Unit := do
  let f := LE8.of v
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[0]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[1]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[2]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[3]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[4]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[5]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[6]
  Writer.stickyPut (&mut w) (&mut ok) f.bytes[7]

mp prove putLE8 by
  mp_vcgen
  all_goals
    simp_all [putLE8.Pre, putLE8.Post, LE8.of.Pre, LE8.of.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post]
  all_goals
    try (
        intro hok
        rw [toList_eight] at h_of
        obtain ⟨hb6, _hw6⟩ := h_stickyPut_8.1.1 hok
        obtain ⟨hb5, _hw5⟩ := h_stickyPut_7.1.1 hb6
        obtain ⟨hb4, hw4⟩ := h_stickyPut_6.1.1 hb5
        obtain ⟨hb3, hw3⟩ := h_stickyPut_5.1.1 hb4
        obtain ⟨hb2, hw2⟩ := h_stickyPut_4.1.1 hb3
        obtain ⟨hb1, hw1⟩ := h_stickyPut_3.1.1 hb2
        obtain ⟨hb0, hw0⟩ := h_stickyPut_2.1.1 hb1
        obtain ⟨hok0, hw⟩ := h_stickyPut.1.1 hb0
        simp [hok0, hw, hw0, hw1, hw2, hw3, hw4, ← h_of, List.append_assoc])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

-- Copy at most `maxLen` bytes from `src` to `w`, clearing `ok` if `src.len > maxLen`.
public mp def putSliceBounded (w : &mut Writer UInt8) (ok : &mut Bool) (src : &mut Reader UInt8)
  (maxLen : usize) ensures
  (ok' = true →
    ok = true ∧
      src.len ≤ maxLen ∧ w'.written = w.written ++ (Window.rest src_data src).map UInt8.toNat) :
  Unit := do
  if src.len > maxLen then
    ok := false
    return
  for i in 0...<min src.len sizeMax
      invariant pref _ =>
      w'.hi = w.hi ∧
        (ok' = true →
          ok = true ∧
            w'.written =
              w.written ++
                ((Window.rest src_data src).take (min pref.length src.len)).map UInt8.toNat) do
    Writer.stickyPut (&mut w) (&mut ok) src[i]

mp prove putSliceBounded by
  mp_vcgen
  all_goals try have := Range.split_usize hsplit
  all_goals
    simp_all [putSliceBounded.Pre, putSliceBounded.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post, Range.toList, Window.len, Slice.len, Vector.length_toList]
  all_goals
    try (
        intro _hok
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
          list_take_min_succ (src_data.toList.map UInt8.toNat) src.lo src.hi pref.length
            (by
              simp; omega)
            (by omega)]
        simp only [List.getElem_map]
        have hcl : (src_data.len : Nat) = src_data.toList.length := rfl
        rw [slice_toList_getElem src_data (pref.length + src.lo) (by omega) (by omega)])
  all_goals
    try (
        intro _hok
        have _hsm := sizeMax_eq
        have hlen := nat_le_of_decide_lt_false h_else
        refine ⟨by omega, ?_⟩
        rw [Nat.min_eq_right (by omega), List.take_take, Nat.min_self])
  all_goals try (intro _hok; omega)
  all_goals grind only [Window.inside, Slice.bounded]

/-! ## Reader codecs -/

-- Read a 2-byte big-endian integer from `c` and advance by 2 bytes.
public mp def takeBE2 (c : &mut Reader UInt8) (ok : &mut Bool) ensures
  (ok' = true →
    ok = true ∧
      2 ≤ c.len ∧
      result = decodeBE ((Window.rest c_data c).take 2) ∧
      result < 2 ^ 16 ∧ c'.lo = c.lo + 2 ∧ c'.hi = c.hi) :
  UInt64 := do
  if c.len < 2 then
    ok := false
    return 0
  let u := BE2.get (Bytes2.mk #v[c[0], c[1]])
  c.advance 2
  return u

mp prove takeBE2 by
  mp_vcgen
  all_goals simp_all [takeBE2.Pre, takeBE2.Post, BE2.get.Pre, BE2.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals
    try (
        have _ := c.inside
        have _ := Slice.bounded c_data
        have _ : (c_data.len : Nat) = c_data.toList.length := rfl
        have _ := nat_le_of_decide_lt_false h_else
        omega)
  · intro _hok
    have _ := c.inside
    have _ := Slice.bounded c_data
    have _ : (c_data.len : Nat) = c_data.toList.length := rfl
    have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec2_eq c_data c.lo (by omega) (by omega)] at h_get ⊢
    rw [list_take_take_2 c_data.toList c.lo c.hi (by omega) (by omega)]
    exact
      ⟨by omega, rfl, by
        rw [← h_get.1]; exact h_get.2⟩

-- Read a 2-byte little-endian integer from `c` and advance by 2 bytes.
public mp def takeLE2 (c : &mut Reader UInt8) (ok : &mut Bool) ensures
  (ok' = true →
    ok = true ∧
      2 ≤ c.len ∧
      result = decodeLE ((Window.rest c_data c).take 2) ∧
      result < 2 ^ 16 ∧ c'.lo = c.lo + 2 ∧ c'.hi = c.hi) :
  UInt64 := do
  if c.len < 2 then
    ok := false
    return 0
  let u := LE2.get (Bytes2.mk #v[c[0], c[1]])
  c.advance 2
  return u

mp prove takeLE2 by
  mp_vcgen
  all_goals simp_all [takeLE2.Pre, takeLE2.Post, LE2.get.Pre, LE2.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals
    try (
        have _ := c.inside
        have _ := Slice.bounded c_data
        have _ : (c_data.len : Nat) = c_data.toList.length := rfl
        have _ := nat_le_of_decide_lt_false h_else
        omega)
  · intro _hok
    have _ := c.inside
    have _ := Slice.bounded c_data
    have _ : (c_data.len : Nat) = c_data.toList.length := rfl
    have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec2_eq c_data c.lo (by omega) (by omega)] at h_get ⊢
    rw [list_take_take_2 c_data.toList c.lo c.hi (by omega) (by omega)]
    exact
      ⟨by omega, rfl, by
        rw [← h_get.1]; exact h_get.2⟩

-- Read a 4-byte big-endian integer from `c` and advance by 4 bytes.
public mp def takeBE4 (c : &mut Reader UInt8) (ok : &mut Bool) ensures
  (ok' = true →
    ok = true ∧
      4 ≤ c.len ∧
      result = decodeBE ((Window.rest c_data c).take 4) ∧
      result < 2 ^ 32 ∧ c'.lo = c.lo + 4 ∧ c'.hi = c.hi) :
  UInt64 := do
  if c.len < 4 then
    ok := false
    return 0
  let u := BE4.get (Bytes4.mk #v[c[0], c[1], c[2], c[3]])
  c.advance 4
  return u

mp prove takeBE4 by
  mp_vcgen
  all_goals simp_all [takeBE4.Pre, takeBE4.Post, BE4.get.Pre, BE4.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals
    try (
        have _ := c.inside
        have _ := Slice.bounded c_data
        have _ : (c_data.len : Nat) = c_data.toList.length := rfl
        have _ := nat_le_of_decide_lt_false h_else
        omega)
  · intro _hok
    have _ := c.inside
    have _ := Slice.bounded c_data
    have _ : (c_data.len : Nat) = c_data.toList.length := rfl
    have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec4_eq c_data c.lo (by omega) (by omega) (by omega) (by omega)] at h_get ⊢
    rw [list_take_take_4 c_data.toList c.lo c.hi (by omega) (by omega)]
    exact
      ⟨by omega, rfl, by
        rw [← h_get.1]; exact h_get.2⟩

-- Read a 4-byte little-endian integer from `c` and advance by 4 bytes.
public mp def takeLE4 (c : &mut Reader UInt8) (ok : &mut Bool) ensures
  (ok' = true →
    ok = true ∧
      4 ≤ c.len ∧
      result = decodeLE ((Window.rest c_data c).take 4) ∧
      result < 2 ^ 32 ∧ c'.lo = c.lo + 4 ∧ c'.hi = c.hi) :
  UInt64 := do
  if c.len < 4 then
    ok := false
    return 0
  let u := LE4.get (Bytes4.mk #v[c[0], c[1], c[2], c[3]])
  c.advance 4
  return u

mp prove takeLE4 by
  mp_vcgen
  all_goals simp_all [takeLE4.Pre, takeLE4.Post, LE4.get.Pre, LE4.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals
    try (
        have _ := c.inside
        have _ := Slice.bounded c_data
        have _ : (c_data.len : Nat) = c_data.toList.length := rfl
        have _ := nat_le_of_decide_lt_false h_else
        omega)
  · intro _hok
    have _ := c.inside
    have _ := Slice.bounded c_data
    have _ : (c_data.len : Nat) = c_data.toList.length := rfl
    have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec4_eq c_data c.lo (by omega) (by omega) (by omega) (by omega)] at h_get ⊢
    rw [list_take_take_4 c_data.toList c.lo c.hi (by omega) (by omega)]
    exact
      ⟨by omega, rfl, by
        rw [← h_get.1]; exact h_get.2⟩

-- Read an 8-byte big-endian integer from `c` and advance by 8 bytes.
public mp def takeBE8 (c : &mut Reader UInt8) (ok : &mut Bool) ensures
  (ok' = true →
    ok = true ∧
      8 ≤ c.len ∧
      result = decodeBE ((Window.rest c_data c).take 8) ∧ c'.lo = c.lo + 8 ∧ c'.hi = c.hi) :
  UInt64 := do
  if c.len < 8 then
    ok := false
    return 0
  let u := BE8.get (Bytes8.mk #v[c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]])
  c.advance 8
  return u

mp prove takeBE8 by
  mp_vcgen
  all_goals simp_all [takeBE8.Pre, takeBE8.Post, BE8.get.Pre, BE8.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals
    try (
        have _ := c.inside
        have _ := Slice.bounded c_data
        have _ : (c_data.len : Nat) = c_data.toList.length := rfl
        have _ := nat_le_of_decide_lt_false h_else
        omega)
  · intro _hok
    have _ := c.inside
    have _ := Slice.bounded c_data
    have _ : (c_data.len : Nat) = c_data.toList.length := rfl
    have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec8_eq c_data c.lo (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)] at h_get ⊢
    rw [list_take_take_8 c_data.toList c.lo c.hi (by omega) (by omega)]
    exact ⟨by omega, rfl⟩

-- Read an 8-byte little-endian integer from `c` and advance by 8 bytes.
public mp def takeLE8 (c : &mut Reader UInt8) (ok : &mut Bool) ensures
  (ok' = true →
    ok = true ∧
      8 ≤ c.len ∧
      result = decodeLE ((Window.rest c_data c).take 8) ∧ c'.lo = c.lo + 8 ∧ c'.hi = c.hi) :
  UInt64 := do
  if c.len < 8 then
    ok := false
    return 0
  let u := LE8.get (Bytes8.mk #v[c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]])
  c.advance 8
  return u

mp prove takeLE8 by
  mp_vcgen
  all_goals simp_all [takeLE8.Pre, takeLE8.Post, LE8.get.Pre, LE8.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals
    try (
        have _ := c.inside
        have _ := Slice.bounded c_data
        have _ : (c_data.len : Nat) = c_data.toList.length := rfl
        have _ := nat_le_of_decide_lt_false h_else
        omega)
  · intro _hok
    have _ := c.inside
    have _ := Slice.bounded c_data
    have _ : (c_data.len : Nat) = c_data.toList.length := rfl
    have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec8_eq c_data c.lo (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)] at h_get ⊢
    rw [list_take_take_8 c_data.toList c.lo c.hi (by omega) (by omega)]
    exact ⟨by omega, rfl⟩

end Millipede.Lib

mp unit
