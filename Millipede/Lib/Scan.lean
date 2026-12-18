module

public import Millipede.Lib.Wire

/-!
# Reader, slice, and framing combinators

Reusable, verified primitives for bounded slice copying, non-sticky `Writer UInt8` encoding,
length-prefixed `Reader UInt8` framing, prefix matching, line-ending stripping, byte scanning,
and constant-time byte-slice comparison.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Lib

/-! ## Pure list and framing lemmas -/

/-- `List.isPrefixOf` holds iff `p` is no longer than `s` and `s.take p.length = p`. -/
public theorem isPrefixOf_iff_take {α : Type} [DecidableEq α] (p s : List α) :
    p.isPrefixOf s = true ↔ p.length ≤ s.length ∧ s.take p.length = p := by
  constructor
  · intro h
    induction p generalizing s with
    | nil => simp
    | cons a p ih =>
      cases s with
      | nil => simp at h
      | cons b s =>
        simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, hp⟩
        obtain ⟨hlen, htake⟩ := ih s hp
        simp [hlen, htake]
  · rintro ⟨hlen, htake⟩
    induction p generalizing s with
    | nil => simp
    | cons a p ih =>
      cases s with
      | nil => simp_all
      | cons b s =>
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at htake
        rcases htake with ⟨rfl, htake'⟩
        simp only [List.isPrefixOf_cons_cons, beq_self_eq_true, Bool.true_and]
        exact
          ih s
            (by
              simp only [List.length_cons] at hlen; omega)
            htake'

/-- If `∀ j < p.length, s[j]? = p[j]?` and `p.length ≤ s.length`,
then `p.isPrefixOf s = true`. -/
public theorem isPrefixOf_of_getElem? {α : Type} [DecidableEq α] (p s : List α)
    (hlen : p.length ≤ s.length) (h : ∀ j, j < p.length → s[j]? = p[j]?) :
    p.isPrefixOf s = true := by
  rw [isPrefixOf_iff_take]
  refine ⟨hlen, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro j hj _
  simp only [List.length_take] at hj
  have hj' : j < p.length := by omega
  have hget := h j hj'
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj'] at hget
  simp only [Option.some.injEq] at hget
  simp [List.getElem_take, hget]

/-- `(l.takeWhile p).length = i` when `l[0..i)` satisfy `p` and `l[i]` fails `p`. -/
public theorem takeWhile_length_eq_at {α : Type} (l : List α) (p : α → Bool) (i : Nat)
    (hi : i < l.length)
    (hprev : ∀ j, j < i → l[j]? ≠ none ∧ ∀ x, l[j]? = some x → p x = true)
    (hfail : p (l[i]'hi) = false) : (l.takeWhile p).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfail
      simp [hfail]
    | succ i =>
      have ha : p a = true := (hprev 0 (Nat.zero_lt_succ i)).2 a rfl
      simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons]
      congr 1
      apply ih i (by simpa using hi)
      · intro j hj
        simpa using hprev (j + 1) (Nat.succ_lt_succ hj)
      · simpa using hfail

/-- `(l.takeWhile p).length = l.length` when every element satisfies `p`. -/
public theorem takeWhile_length_eq_all {α : Type} (l : List α) (p : α → Bool)
    (hall : ∀ j, j < l.length → ∃ x, l[j]? = some x ∧ p x = true) :
    (l.takeWhile p).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, hx, hpx⟩ := hall 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    simp only [List.takeWhile_cons, hpx, ↓reduceIte, List.length_cons]
    congr 1
    apply ih
    intro j hj
    simpa using hall (j + 1) (Nat.succ_lt_succ hj)

/-- Helper for `copySlice`: `dst.take (off + src.length) = orig.take off ++ src` from elementwise
equalities. -/
public theorem copySlice_take {α : Type} (orig dst src : List α) (off : Nat)
    (hlen : dst.length = orig.length) (hbound : off + src.length ≤ orig.length)
    (hpre : ∀ j, j < off → dst[j]? = orig[j]?)
    (hsrc : ∀ j, j < src.length → dst[off + j]? = src[j]?) :
    dst.take (off + src.length) = orig.take off ++ src := by
  apply List.ext_getElem
  · simp [hlen, hbound]; omega
  intro j hj _
  simp only [List.length_take, hlen] at hj
  have hj' : j < off + src.length := by omega
  rw [List.getElem_take]
  by_cases hlt : j < off
  · have h1 := hpre j hlt
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    simp only [Option.some.injEq] at h1
    rw [h1,
      List.getElem_append_left
        (by
          simp; omega),
      List.getElem_take]
  · have h2 := hsrc (j - off) (by omega)
    have hadd : off + (j - off) = j := by omega
    rw [hadd, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h2
    simp only [Option.some.injEq] at h2
    rw [h2,
      List.getElem_append_right
        (by
          simp; omega)]
    simp [List.length_take, Nat.min_eq_left (by omega : off ≤ orig.length)]

/-! ## Bounded slice copy -/

-- Copy all bytes of `src` into `dst` starting at `off`.
public mp def copySlice (dst : &mut [UInt8]) (off : usize) (src : &[UInt8]) requires
  off + src.len ≤ dst.len ensures
  dst'.toList.length = dst.len ∧
    (∀ j, j < off → dst'.toList[j]? = dst.toList[j]?) ∧
    (∀ j, j < src.len → dst'.toList[off + j]? = src.toList[j]?) :
  Unit := do
  let mut i : usize := 0
  for _ in src
      invariant pref _ =>
      dst'.toList.length = dst.len ∧
        i' = pref.length ∧
        i' ≤ src.len ∧
        (∀ j, j < off → dst'.toList[j]? = dst.toList[j]?) ∧
        (∀ j, j < i' → dst'.toList[off + j]? = src.toList[j]?) do
    dst[off + i] := src[i]
    i := i + 1

mp prove copySlice by
  mp_vcgen
  mp_case obligation.loop_step =>
    have := Range.split_usize hsplit
    have := Slice.bounded src
    have := Slice.bounded dst
    simp_all [copySlice.Pre, Slice.len, Range.toList, sizeMax_eq] <;> omega
  mp_case
    loop_step =>
    simp only [copySlice.Pre, Slice.len, Slice.toVector, Vector.toList_set, List.getElem?_set] at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try (intro j hj; try (by_cases hij : i' = j <;> simp_all); try (split <;> grind); try omega)
    all_goals grind
  mp_case loop_exit => simp_all [Range.toList, copySlice.Post]
  all_goals try grind

/-! ## Non-sticky Writer helpers -/

-- Write all bytes of `src` to `w`.
public mp def putBytes (w : &mut Writer UInt8) (src : &[UInt8]) requires
  w.pos + src.len ≤ w.end ensures
  w'.written = w.written ++ src.toList.map UInt8.toNat ∧
  w'.pos = w.pos + src.len ∧ w'.end = w.end :
  Unit := do
  for b in src
      invariant pref _ =>
      w'.lo = w.lo + pref.length ∧
        w'.hi = w.hi ∧ w'.written = w.written ++ (src.toList.take pref.length).map UInt8.toNat do
    w.put b

mp prove putBytes by
  mp_vcgen
  all_goals try have hwi := w.inside
  all_goals try have := Range.split_usize ‹_›
  all_goals try have := src.bounded
  all_goals
    try
      simp only [putBytes.Pre, putBytes.Post, Window.start_lo, Window.start_hi, Window.pos,
        Window.end, Slice.len, Slice.toVector, Scalar.bound, sizeMax, Scalar.toNat, id_eq,
        Nat.zero_add, Range.toList, Nat.sub_zero] at *
  all_goals try dsimp only at *
  mp_case obligation =>
    exfalso; (try simp_all) <;> omega
  mp_case loop_limit => omega
  mp_case loop_entry => simp [List.take_zero]
  mp_case loop_exit =>
    rw [hinv.1] at *; simp_all [List.take_of_length_le]
  mp_case loop_step =>
    first
    | ((repeat' (apply And.intro)) <;> omega)
    | ( obtain ⟨rfl, -⟩ := ‹_ ∧ _›
        refine
          ⟨by
            simp; omega, by omega, ?_⟩
        have hxlo : x.lo = w'.lo + 1 := ‹x.lo = w'.lo + 1 ∧ x.hi = w'.hi›.1
        rw [hxlo, written_put, hinv.2.2]; simp only [List.length_append, List.length_singleton]
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          List.map_append, List.map_singleton, List.append_assoc];
        simp)

-- Write a 4-byte big-endian unsigned integer to `w`.
public mp def putU32BE (w : &mut Writer UInt8) (v : UInt64) requires
  v < 2 ^ 32 ∧ w.pos + 4 ≤ w.end ensures
  w'.written = w.written ++ (encodeBE 4 v).map UInt8.toNat ∧
  w'.pos = w.pos + 4 ∧ w'.end = w.end :
  Unit := do
  let f := BE4.of v
  w.put f.bytes[0]
  w.put f.bytes[1]
  w.put f.bytes[2]
  w.put f.bytes[3]

mp prove putU32BE by
  mp_vcgen
  all_goals have := w.inside
  all_goals
    simp_all [putU32BE.Pre, putU32BE.Post, BE4.of.Pre, BE4.of.Post, Window.pos, Window.end,
      written_put, Slice.toList_toVector, List.append_assoc]
  all_goals try omega
  rw [toList_four] at h_of
  simp [← h_of]

-- Write a 4-byte big-endian length prefix followed by `src` to `w`.
public mp def putLengthPrefixed (w : &mut Writer UInt8) (src : &[UInt8]) requires
  w.pos + 4 + src.len ≤ w.end ensures
  w'.written = w.written ++ (encodeBE 4 src.len ++ src.toList).map UInt8.toNat ∧
    w'.pos = w.pos + 4 + src.len ∧ w'.end = w.end :
  Unit := do
  putU32BE (&mut w) src.len.toUInt64
  putBytes (&mut w) src

mp prove putLengthPrefixed by
  mp_vcgen
  all_goals try have := w_data.bounded
  all_goals try have := ‹Window 0 w_data.toList.length›.inside
  all_goals have := src.bounded
  all_goals have := w.inside
  all_goals
    simp_all [putLengthPrefixed.Pre, putLengthPrefixed.Post, putU32BE.Pre, putU32BE.Post,
      putBytes.Pre, putBytes.Post, Window.pos, Window.end, Slice.len, sizeMax_eq,
      UInt64.toNat_ofNat', List.map_append]
  all_goals try omega
  rcases h_putU32BE with ⟨⟨h_u32_w, h_u32_p, _⟩, _⟩
  rcases h_putBytes with ⟨⟨h_bytes_w, _, _⟩, _⟩
  simp_all [Nat.mod_eq_of_lt (by omega : src.toList.length < 18446744073709551616),
    List.append_assoc]

/-! ## Reader framing -/

-- Read a 4-byte big-endian length prefix and copy that many bytes from `c` into `out`.
-- Leaves `c` and `out` unchanged on error.
public mp def takeLengthPrefixed (c : &mut Reader UInt8) (out : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        n ≤ out.len ∧
          4 + n ≤ c.len ∧
          n = decodeBE ((Window.rest c_data c).take 4) ∧
          out'.toList.take n = ((Window.rest c_data c).drop 4).take n ∧
          out'.toList.length = out.len ∧
          c'.lo = c.lo + 4 + n ∧
          c'.hi = c.hi ∧ Window.rest c_data c' = (Window.rest c_data c).drop (4 + n)) ∧
    (result = err () → c'.lo = c.lo ∧ c'.hi = c.hi ∧ out'.toList = out.toList) :
  Result Unit usize := do
  if c.len < 4 then
    return err ()
  let n := (BE4.get (Bytes4.mk #v[c[0], c[1], c[2], c[3]])).toUsize
  if n > out.len then
    return err ()
  if c.len - 4 < n then
    return err ()
  c.advance 4
  let s := c.takeSlice n
  copySlice (&mut out) 0 s
  return ok n

mp prove takeLengthPrefixed by
  mp_vcgen
  all_goals
    try (
        have := c.inside
        have := Slice.bounded c_data
        have := out.bounded
        have _ : (c_data.len : Nat) = c_data.toList.length := rfl)
  all_goals
    simp_all [takeLengthPrefixed.Pre, takeLengthPrefixed.Post, BE4.get.Pre, BE4.get.Post,
      copySlice.Pre, copySlice.Post, Window.len, Window.rest, Slice.len, sizeMax_eq]
  all_goals try have := nat_le_of_decide_lt_false h_else
  all_goals try have := nat_le_of_decide_lt_false h_else_1
  all_goals try have := nat_le_of_decide_lt_false h_else_2
  all_goals try omega
  all_goals try exact ⟨fun _ h => by cases h, fun _ => ⟨rfl, rfl, rfl⟩⟩
  mp_case
    post.else.else.else =>
    try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at *
    have hcd : c_data.len = c_data.toList.length := rfl
    have htake4 :
      List.take 4 (List.take (c.hi - c.lo) (List.drop c.lo c_data.toList)) =
        [c_data.toVector[c.lo]'(by omega), c_data.toVector[c.lo + 1]'(by omega),
          c_data.toVector[c.lo + 2]'(by omega), c_data.toVector[c.lo + 3]'(by omega)] :=
      list_take_take_4 c_data.toList c.lo c.hi (by omega) ‹4 ≤ c.hi - c.lo›
    refine ⟨by omega, by rw [htake4], ?_, ?_⟩
    · apply List.ext_getElem?
      intro j
      let m := r.toNat
      have hm : m = _ := h_get.1
      rw [← hm]
      by_cases hj : j < m
      · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
          List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        have := congrArg List.length ‹_ = out.toList›
        have hget : ∀ (n : Nat) (v : Vector UInt8 n),
            j < n → v.toList[j]? = v[j]? := fun n v hjn =>
          by
          rw [List.getElem?_eq_getElem
              (by
                simp; omega),
            Vector.getElem?_eq_getElem hjn]
          rfl
        rw [hget _ _ (by omega), h_copySlice j (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Nat.add_assoc]
      · simp [List.getElem?_take, hj]
    · rw [List.drop_take, List.drop_drop, Nat.add_assoc, Nat.sub_sub]

/-! ## Prefix matching -/

-- Return `true` iff `s` starts with `pref`.
public mp def sliceStartsWith (s pref : &[UInt8]) ensures
  (result = true ↔ pref.toList.isPrefixOf s.toList = true) : Bool := do
  if s.len < pref.len then
    return false
  let mut ok := true
  let mut i : usize := 0
  for b in pref
      invariant p _ =>
      i' = p.length ∧ i' ≤ pref.len ∧
      (ok' = true ↔ ∀ j, j < i' → s.toList[j]? = pref.toList[j]?) do
    if s[i] != b then
      ok := false
    i := i + 1
  return ok

mp prove sliceStartsWith by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_›
  all_goals try have := s.bounded
  all_goals try have := pref.bounded
  mp_case
    obligation =>
    simp_all [Slice.len, Slice.toVector, Range.toList, Scalar.bound, sizeMax_eq,
      Millipede.Scalar.toNat_usize]
    try
      first
      |
        (apply span_start_zero_lt <;>
            (first
              | rfl
              | omega))
      | omega
  mp_case loop_limit =>
    simp_all [sizeMax_eq, Millipede.Scalar.toNat_usize]
    try omega
  mp_case loop_entry =>
    simp_all
    try omega
  all_goals
    try
      simp only [sliceStartsWith.Pre, sliceStartsWith.Post, Slice.len, Slice.toVector, Range.toList,
        sizeMax_eq, Millipede.Scalar.toNat_usize, Scalar.bound, Nat.zero_add, List.length_map,
        List.length_range', Nat.sub_zero, bne_iff_ne, decide_eq_true_eq] at *
  mp_case post.then =>
    constructor
    · intro h; cases h
    · intro h; rw [isPrefixOf_iff_take] at h; omega
  mp_case loop_step.b.else.then =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    refine
      ⟨by
        simp; omega, by omega, ?_⟩
    constructor
    · intro h; cases h
    · intro hall
      have h1 := hall p.length (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      simp only [Option.some.injEq] at h1
      exact
        False.elim
          ((by simpa [hinv.1] using h_then : s.toList[p.length] ≠ pref.toList[p.length]) h1)
  mp_case loop_step.b.else.else =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    refine
      ⟨by
        simp; omega, by omega, ?_⟩
    constructor
    · intro hok j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hinv.2.2.mp hok j hj
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.some.injEq]
        exact Classical.not_not.mp (by simpa [hinv.1] using h_else_2)
    · intro hall
      exact hinv.2.2.mpr fun j hj => hall j (by omega)
  mp_case loop_exit.b.else =>
    have hle : pref.toList.length ≤ s.toList.length := by omega
    constructor
    · intro hok
      apply isPrefixOf_of_getElem? pref.toList s.toList hle
      intro j hj
      exact
        hinv.2.2.mp hok j
          (by
            rw [hinv.1]; exact hj)
    · intro h
      have h' := (isPrefixOf_iff_take pref.toList s.toList).mp h
      apply hinv.2.2.mpr
      intro j hj
      have h1 := congrArg (fun l : List UInt8 => l[j]?) h'.2
      rw [List.getElem?_take_of_lt
          (by
            rw [hinv.1] at hj; omega)] at h1
      exact h1

-- If the remaining bytes of `c` start with `pref`, advance `c` past `pref` and return `true`;
-- otherwise leave `c` unchanged and return `false`.
public mp def consumePrefix (c : &mut Reader UInt8) (pref : &[UInt8]) ensures
  (result = true →
      pref.toList.isPrefixOf (Window.rest c_data c) = true ∧
        pref.len ≤ c.len ∧
        (Window.rest c_data c).take pref.len = pref.toList ∧
        c'.lo = c.lo + pref.len ∧
        c'.hi = c.hi ∧ Window.rest c_data c' = (Window.rest c_data c).drop pref.len) ∧
    (result = false →
      pref.toList.isPrefixOf (Window.rest c_data c) = false ∧ c'.lo = c.lo ∧ c'.hi = c.hi) :
  Bool := do
  if c.len < pref.len then
    return false
  let mut ok := true
  let mut i : usize := 0
  for b in pref
      invariant p _ =>
      i' = p.length ∧
        i' ≤ pref.len ∧
        (ok' = true ↔ ∀ j, j < i' → c_data.toList[c.lo + j]? = pref.toList[j]?) do
    if c[i] != b then
      ok := false
    i := i + 1
  if ok then
    c.advance pref.len
    return true
  return false

mp prove consumePrefix by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_›
  all_goals try have := c.inside
  all_goals try have := Slice.bounded c_data
  all_goals try have := pref.bounded
  all_goals
    try
      have : pref.toList.length ≤ c.hi - c.lo :=
        Classical.byContradiction fun h =>
          ‹¬decide (c.hi - c.lo < pref.toList.length) = true›
          (decide_eq_true (Nat.lt_of_not_le h))
  all_goals
    try
      have : pref.toList.length ≤ c.hi - c.lo :=
        Nat.not_lt.mp (of_decide_eq_false ‹decide (c.hi - c.lo < pref.toList.length) = false›)
  mp_case
    obligation =>
    simp_all [consumePrefix.Pre, Slice.len, Slice.toVector, Range.toList, Scalar.bound, sizeMax_eq,
      Millipede.Scalar.toNat_usize]
    try
      first
      |
        (apply span_start_eq_lt <;>
            (first
              | rfl
              | omega))
      | omega
  mp_case loop_limit =>
    simp_all [sizeMax_eq, Millipede.Scalar.toNat_usize]
    try omega
  mp_case loop_entry =>
    simp_all
    try omega
  all_goals
    try
      simp only [consumePrefix.Pre, consumePrefix.Post, Window.start_lo, Window.start_hi,
        Window.len, Window.rest, Slice.len, Slice.toVector, Range.toList, sizeMax_eq,
        Millipede.Scalar.toNat_usize, Scalar.bound, Nat.zero_add, List.length_map,
        List.length_range', Nat.sub_zero, bne_iff_ne] at *
  mp_case post.then =>
    refine ⟨fun h => (by cases h), fun _ => ⟨?_, trivial, trivial⟩⟩
    exact
      Bool.eq_false_iff.mpr fun h => by
        have hlt : c.hi - c.lo < pref.toList.length := of_decide_eq_true h_then
        rw [isPrefixOf_iff_take] at h
        simp only [List.length_take, List.length_drop] at h
        omega
  mp_case loop_step.b.else.then =>
    obtain ⟨rfl, -⟩ := ‹b = p.length ∧ _›
    refine
      ⟨by
        simp; omega, by omega, ?_⟩
    constructor
    · intro h; cases h
    · intro hall
      have h1 := hall p.length (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      simp only [Option.some.injEq] at h1
      exact
        False.elim
          ((by
            simpa [hinv.1] using h_then :
              c_data.toList[c.lo + p.length] ≠ pref.toList[p.length])
            h1)
  mp_case loop_step.b.else.else =>
    obtain ⟨rfl, -⟩ := ‹b = p.length ∧ _›
    refine
      ⟨by
        simp; omega, by omega, ?_⟩
    constructor
    · intro hok j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hinv.2.2.mp hok j hj
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.some.injEq]
        exact Classical.not_not.mp (by simpa [hinv.1] using h_else_2)
    · intro hall
      exact hinv.2.2.mpr fun j hj => hall j (by omega)
  mp_case loop_exit.b.else.then =>
    first
    | omega
    | ( have hle : pref.toList.length ≤ c.hi - c.lo := by omega
        have hpref :
          pref.toList.isPrefixOf ((c_data.toList.drop c.lo).take (c.hi - c.lo)) = true := by
          apply
            isPrefixOf_of_getElem? pref.toList ((c_data.toList.drop c.lo).take (c.hi - c.lo))
              (by
                simp [List.length_take, List.length_drop]; try omega)
          intro j hj
          have hj' :=
            hinv.2.2.mp ‹ok' = true› j
              (by
                rw [hinv.1]; exact hj)
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          exact hj'
        have htake :
          ((c_data.toList.drop c.lo).take (c.hi - c.lo)).take pref.toList.length = pref.toList :=
          ((isPrefixOf_iff_take _ _).mp hpref).2
        have hx : x.lo = c.lo + pref.toList.length ∧ x.hi = c.hi := ‹_ ∧ _›
        refine ⟨fun _ => ⟨hpref, hle, htake, hx.1, hx.2, ?_⟩, fun h => (by cases h)⟩
        try rw [hx.1]
        try rw [hx.2]
        try rw [List.drop_take]
        try rw [List.drop_drop]
        try rw [Nat.sub_sub])
  mp_case
    loop_exit.b.else.else =>
    refine ⟨fun h => (by cases h), fun _ => ⟨?_, trivial, trivial⟩⟩
    exact
      Bool.eq_false_iff.mpr fun h => by
        rw [isPrefixOf_iff_take] at h
        have hpref' :
            ∀ j, j < pref.toList.length → c_data.toList[c.lo + j]? = pref.toList[j]? := by
          intro j hj
          have h2 := congrArg (fun l : List UInt8 => l[j]?) h.2
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
            List.getElem?_drop] at h2
          exact h2
        have hok :=
          hinv.2.2.mpr
            (by
              rw [hinv.1]; exact hpref')
        exact ‹¬ok' = true› hok

/-! ## Line-ending stripping and byte scanning -/

-- Return the length of `s` after stripping a trailing `\r\n` or `\n`.
public mp def stripLineEnd (s : &[UInt8]) ensures
  result ≤ s.len ∧
    (s.len > 0 ∧ s.toList[s.len - 1]?.map UInt8.toNat = some 10 →
      (s.len > 1 ∧ s.toList[s.len - 2]?.map UInt8.toNat = some 13 → result = s.len - 2) ∧
        (¬(s.len > 1 ∧ s.toList[s.len - 2]?.map UInt8.toNat = some 13) →
          result = s.len - 1)) ∧
    (¬(s.len > 0 ∧ s.toList[s.len - 1]?.map UInt8.toNat = some 10) → result = s.len) :
  usize := do
  let mut n := s.len
  if n > 0 then
    if s[n - 1] == '\n' then
      n := n - 1
      if n > 0 then
        if s[n - 1] == '\r' then
          n := n - 1
  return n

mp prove stripLineEnd by
  mp_vcgen
  all_goals try have := s.bounded
  mp_case
    obligation =>
    simp_all [stripLineEnd.Pre, Slice.len, Slice.toVector, Millipede.Scalar.toNat_usize]
    try
      first
      |
        (apply span_start_zero_lt <;>
            (first
              | rfl
              | omega))
      | omega
  all_goals
    simp only [stripLineEnd.Pre, stripLineEnd.Post, Slice.len, Slice.toVector, sizeMax_eq,
      Millipede.Scalar.toNat_usize, Nat.zero_add, beq_iff_eq, decide_eq_true_eq] at *
  mp_case
    post.then.then.then.then =>
    refine
      ⟨by omega, fun _ => ⟨fun _ => by omega, fun h => absurd ⟨by omega, ?_⟩ h⟩, fun h =>
        absurd ⟨by omega, ?_⟩ h⟩
    · rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      have h13 : s.toList[s.toList.length - 2] = 13 := by
        have hidx : s.toList.length - 2 = s.toList.length - 1 - 1 := by omega
        simpa [hidx] using h_then_4
      rw [h13]; simp
    · rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      have h10 : s.toList[s.toList.length - 1] = 10 := h_then_2
      rw [h10]; simp
  mp_case
    post.then.then.then.else =>
    refine ⟨by omega, fun _ => ⟨fun h => ?_, fun _ => by omega⟩,
      fun h => absurd ⟨by omega, ?_⟩ h⟩
    · rw [List.getElem?_eq_getElem (by omega)] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hne : ¬s.toList[s.toList.length - 2] = 13 := by
        have hidx : s.toList.length - 2 = s.toList.length - 1 - 1 := by omega
        simpa [hidx] using h_else
      exact absurd (UInt8.toNat_inj.mp h.2) hne
    · rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      have h10 : s.toList[s.toList.length - 1] = 10 := h_then_2
      rw [h10]; simp
  mp_case
    post.then.then.else =>
    refine
      ⟨by omega, fun _ => ⟨fun h => absurd h.1 (by omega), fun _ => by omega⟩, fun h =>
        absurd ⟨by omega, ?_⟩ h⟩
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    have h10 : s.toList[s.toList.length - 1] = 10 := h_then_2
    rw [h10]; simp
  mp_case post.then.else =>
    refine ⟨by omega, fun h => ?_, fun _ => trivial⟩
    rw [List.getElem?_eq_getElem (by omega)] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hne : ¬s.toList[s.toList.length - 1] = 10 := h_else
    exact absurd (UInt8.toNat_inj.mp h.2) hne
  mp_case post.else => refine ⟨by omega, fun h => absurd h.1 (by omega), fun _ => trivial⟩

-- Return the index of the first occurrence of `b` in `s`, or `s.len` if `b` is absent.
public mp def findByte (s : &[UInt8]) (b : UInt8) ensures
  result ≤ s.len ∧
    result = (s.toList.takeWhile (fun x => x.toNat != b)).length ∧
    (result < s.len → s.toList[result]?.map UInt8.toNat = some b) :
  usize := do
  let mut res := s.len
  let mut i : usize := 0
  for x in s
      invariant p _ =>
      i' = p.length ∧
        i' ≤ s.len ∧
        res' ≤ s.len ∧
        (res' < s.len → res' < i' ∧ s.toList[res']? = some b) ∧
        (∀ j, j < min res' i' → s.toList[j]? ≠ some b) do
    if res == s.len then
      if x == b then
        res := i
    i := i + 1
  return res

mp prove findByte by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_›
  all_goals try have := s.bounded
  mp_case
    obligation =>
    simp_all [Slice.len, Slice.toVector, Scalar.bound, sizeMax_eq, Millipede.Scalar.toNat_usize,
      Range.toList]
    try omega
  mp_case loop_limit =>
    simp_all [sizeMax_eq, Millipede.Scalar.toNat_usize]
    try omega
  mp_case loop_entry =>
    simp_all
    try omega
  all_goals
    simp only [findByte.Pre, findByte.Post, Slice.len, Slice.toVector, Range.toList, sizeMax_eq,
      Millipede.Scalar.toNat_usize, Scalar.bound, Nat.zero_add, List.length_map, List.length_range',
      Nat.sub_zero, beq_iff_eq] at *
  mp_case loop_step.x.then.then =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    refine
      ⟨by
        simp; omega, by omega, by omega, fun _ => ⟨by omega, ?_⟩, fun j hj => ?_⟩
    · rw [hinv.1, List.getElem?_eq_getElem (by omega)]
      simp only [Option.some.injEq]
      exact h_then_2
    · exact hinv.2.2.2.2 j (by omega)
  mp_case loop_step.x.then.else =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    refine
      ⟨by
        simp; omega, by omega, by omega, fun h => absurd h (by omega), fun j hj => ?_⟩
    rw [hinv.1, ‹res' = s.toList.length›, Nat.min_eq_right (by omega)] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hinv.2.2.2.2 j (by omega)
    · rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.some.injEq]
      exact h_else
  mp_case loop_step.x.else =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    refine
      ⟨by
        simp; omega, by omega, by omega, fun h => ?_, fun j hj => ?_⟩
    · obtain ⟨hlt, hget⟩ := hinv.2.2.2.1 h
      exact ⟨by omega, hget⟩
    · exact hinv.2.2.2.2 j (by omega)
  mp_case loop_exit =>
    refine ⟨hinv.2.2.1, ?_, fun h => ?_⟩
    · by_cases hlt : res' < s.toList.length
      · obtain ⟨_, hget⟩ := hinv.2.2.2.1 hlt
        symm
        apply takeWhile_length_eq_at s.toList (fun x => x.toNat != b.toNat) res' hlt
        · intro j hj
          have hne := hinv.2.2.2.2 j (by omega)
          rw [List.getElem?_eq_getElem (by omega)] at hne ⊢
          refine ⟨by simp, fun x hx => ?_⟩
          simp only [Option.some.injEq] at hx hne
          subst hx
          simp [UInt8.toNat_inj, hne]
        · rw [List.getElem?_eq_getElem hlt] at hget
          simp only [Option.some.injEq] at hget
          simp [hget]
      · have hres : res' = s.toList.length := by omega
        subst hres
        symm
        apply takeWhile_length_eq_all s.toList (fun x => x.toNat != b.toNat)
        intro j hj
        have hne := hinv.2.2.2.2 j (by omega)
        rw [List.getElem?_eq_getElem hj] at hne ⊢
        refine ⟨s.toList[j], rfl, ?_⟩
        simp only [bne_iff_ne, ne_eq]
        intro hxb
        exact hne (by rw [UInt8.toNat_inj.mp hxb])
    · obtain ⟨_, hget⟩ := hinv.2.2.2.1 h
      rw [hget]
      simp

-- Return `true` iff every byte `b` in `s` satisfies `lo ≤ b ∧ b ≤ hi`.
public mp def allBytesInRange (s : &[UInt8]) (lo hi : UInt8) ensures
  (result = true ↔ ∀ b ∈ s.toList, lo ≤ b.toNat ∧ b.toNat ≤ hi) : Bool := do
  let mut ok := true
  for b in s
      invariant p _ =>
      (ok' = true ↔
        ∀ j, j < p.length → ∃ x, s.toList[j]? = some x ∧ lo ≤ x ∧ x ≤ hi) do
    if b < lo || b > hi then
      ok := false
  return ok

mp prove allBytesInRange by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_›
  all_goals try have := s.bounded
  all_goals
    try
      simp only [allBytesInRange.Pre, allBytesInRange.Post, Slice.len, Range.toList, Slice.toVector,
        sizeMax_eq, Millipede.Scalar.toNat_usize, Nat.zero_add, Nat.sub_zero,
        decide_eq_true_eq] at *
  all_goals try dsimp only at *
  mp_case obligation =>
    first
    |
      (apply span_start_zero_lt <;>
          (first
            | rfl
            | omega))
    | (exfalso; (try simp_all) <;> omega)
  mp_case loop_limit => omega
  mp_case loop_entry => simp
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    try simp_all [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le]
    first
    | done
    | ( refine ⟨p.length, Nat.lt_succ_self _, fun x hx hlo => ?_⟩
        rw [List.getElem?_eq_getElem (by omega)] at hx
        simp only [Option.some.injEq] at hx; subst hx; omega)
    | ( constructor
        · intro hall j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hall j hj
          · rw [List.getElem?_eq_getElem (by omega)]
            exact ⟨s.toList[p.length], rfl, by omega, by omega⟩
        · intro hall j hj; exact hall j (by omega))
  mp_case loop_exit =>
    simp_all
    first
    | done
    | ( constructor
        · intro hall b hb
          rw [List.mem_iff_getElem] at hb
          rcases hb with ⟨j, hj, rfl⟩
          have hj' := hall j hj
          exact ⟨UInt8.le_iff_toNat_le.mp hj'.1, UInt8.le_iff_toNat_le.mp hj'.2⟩
        · intro hall j hj
          have hmem := hall s.toList[j] (List.getElem_mem hj)
          exact ⟨UInt8.le_iff_toNat_le.mpr hmem.1, UInt8.le_iff_toNat_le.mpr hmem.2⟩)

-- Return the length of the longest prefix of `s` whose bytes satisfy `lo ≤ b ∧ b ≤ hi`.
public mp def scanPred (s : &[UInt8]) (lo hi : UInt8) ensures
  result ≤ s.len ∧
    result = (s.toList.takeWhile (fun b => decide (lo ≤ b.toNat ∧ b.toNat ≤ hi))).length ∧
    (∀ j, j < result → ∃ x, s.toList[j]? = some x ∧ lo ≤ x.toNat ∧ x.toNat ≤ hi) :
  usize := do
  let mut res := s.len
  let mut i : usize := 0
  for b in s
      invariant p _ =>
      i' = p.length ∧
        i' ≤ s.len ∧
        res' ≤ s.len ∧
        (res' < s.len →
          res' < i' ∧ ∃ x, s.toList[res']? = some x ∧ ¬(lo ≤ x ∧ x ≤ hi)) ∧
        (∀ j, j < min res' i' → ∃ x, s.toList[j]? = some x ∧ lo ≤ x ∧ x ≤ hi) do
    if res == s.len then
      if b < lo || b > hi then
        res := i
    i := i + 1
  return res

mp prove scanPred by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_›
  all_goals try have := s.bounded
  mp_case
    obligation =>
    simp_all [Slice.len, Slice.toVector, Scalar.bound, sizeMax_eq, Millipede.Scalar.toNat_usize,
      Range.toList]
    try omega
  mp_case loop_limit =>
    simp_all [sizeMax_eq, Millipede.Scalar.toNat_usize]
    try omega
  mp_case loop_entry =>
    simp_all
    try omega
  all_goals
    simp only [scanPred.Pre, scanPred.Post, Slice.len, Slice.toVector, Range.toList, sizeMax_eq,
      Millipede.Scalar.toNat_usize, Scalar.bound, Nat.zero_add, List.length_map, List.length_range',
      Nat.sub_zero, beq_iff_eq, decide_eq_true_eq] at *
  mp_case loop_step.b.then.then.then =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    have h2 : s.toList[p.length].toNat < lo.toNat := UInt8.lt_iff_toNat_lt.mp h_then_2
    refine
      ⟨by
        simp; omega, by omega, by omega, fun _ =>
        ⟨by omega, s.toList[p.length], by rw [hinv.1, List.getElem?_eq_getElem (by omega)],
          fun ⟨hlo, _⟩ => by
          rw [UInt8.le_iff_toNat_le] at hlo; omega⟩,
        fun j hj => hinv.2.2.2.2 j (by omega)⟩
  mp_case loop_step.b.then.then.else =>
    exfalso; exact h_else trivial
  mp_case loop_step.b.then.else.then =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    have h2 : hi.toNat < s.toList[p.length].toNat := UInt8.lt_iff_toNat_lt.mp h_then_2
    refine
      ⟨by
        simp; omega, by omega, by omega, fun _ =>
        ⟨by omega, s.toList[p.length], by rw [hinv.1, List.getElem?_eq_getElem (by omega)],
          fun ⟨_, hhi⟩ => by
          rw [UInt8.le_iff_toNat_le] at hhi; omega⟩,
        fun j hj => hinv.2.2.2.2 j (by omega)⟩
  mp_case loop_step.b.then.else.else =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    have h2 : ¬s.toList[p.length].toNat < lo.toNat := fun h => h_else (UInt8.lt_iff_toNat_lt.mpr h)
    have h3 : ¬hi.toNat < s.toList[p.length].toNat := fun h =>
      h_else_2 (UInt8.lt_iff_toNat_lt.mpr h)
    refine
      ⟨by
        simp; omega, by omega, by omega, fun h => absurd h (by omega), fun j hj => ?_⟩
    rw [hinv.1, ‹res' = s.toList.length›, Nat.min_eq_right (by omega)] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hinv.2.2.2.2 j (by omega)
    · rw [List.getElem?_eq_getElem (by omega)]
      exact
        ⟨s.toList[p.length], rfl, UInt8.le_iff_toNat_le.mpr (by omega),
          UInt8.le_iff_toNat_le.mpr (by omega)⟩
  mp_case loop_step.b.else =>
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    refine
      ⟨by
        simp; omega, by omega, by omega, fun h => ?_, fun j hj => hinv.2.2.2.2 j (by omega)⟩
    obtain ⟨hlt, x, hx, hnot⟩ := hinv.2.2.2.1 h
    exact ⟨by omega, x, hx, hnot⟩
  mp_case loop_exit =>
    refine ⟨hinv.2.2.1, ?_, fun j hj => ?_⟩
    · by_cases hlt : res' < s.toList.length
      · obtain ⟨_, x, hx, hnot⟩ := hinv.2.2.2.1 hlt
        symm
        apply
          takeWhile_length_eq_at s.toList
            (fun b => decide (lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat)) res' hlt
        · intro j hj
          obtain ⟨y, hy, hlo, hhi⟩ := hinv.2.2.2.2 j (by omega)
          refine ⟨by simp [hy], fun z hz => ?_⟩
          rw [hy] at hz
          simp only [Option.some.injEq] at hz; subst hz
          simp [UInt8.le_iff_toNat_le.mp hlo, UInt8.le_iff_toNat_le.mp hhi]
        · rw [List.getElem?_eq_getElem hlt] at hx
          simp only [Option.some.injEq] at hx; subst hx
          simp only [decide_eq_false_iff_not, not_and]
          intro hlo hhi
          exact hnot ⟨UInt8.le_iff_toNat_le.mpr hlo, UInt8.le_iff_toNat_le.mpr hhi⟩
      · have hres : res' = s.toList.length := by omega
        subst hres
        symm
        apply
          takeWhile_length_eq_all s.toList
            (fun b => decide (lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat))
        intro j hj
        obtain ⟨z, hz, hlo, hhi⟩ := hinv.2.2.2.2 j (by omega)
        rw [List.getElem?_eq_getElem hj] at hz ⊢
        simp only [Option.some.injEq] at hz; subst hz
        exact
          ⟨s.toList[j], rfl,
            by simp [UInt8.le_iff_toNat_le.mp hlo, UInt8.le_iff_toNat_le.mp hhi]⟩
    · obtain ⟨x, hx, hlo, hhi⟩ := hinv.2.2.2.2 j (by omega)
      exact ⟨x, hx, UInt8.le_iff_toNat_le.mp hlo, UInt8.le_iff_toNat_le.mp hhi⟩

/-! ## Constant-time byte-slice comparison -/

section ConstantTime

private theorem toNat_isZero (x : UInt64) :
    (((x ||| (0 -% x)) >>> 63) -% 1 : UInt64).toNat = if x.toNat = 0 then 2 ^ 64 - 1 else 0 := by
  by_cases hx : x.toNat = 0
  · have hz : x = 0 := UInt64.toNat_inj.mp hx
    subst hz
    decide
  · have hmsb : ((x ||| (0 -% x)) >>> 63) = 1 := by
      have h1 : x.toNat < 2 ^ 64 := x.toNat_lt
      have hneg : (0 -% x : UInt64).toNat = 2 ^ 64 - x.toNat := by
        rw [UInt64.toNat_sub]
        simp [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - x.toNat < 2 ^ 64)]
      have hge : 2 ^ 63 ≤ (x ||| (0 -% x)).toNat := by
        rw [UInt64.toNat_or]
        have hbit : (x.toNat >>> 63 = 1) ∨ ((2 ^ 64 - x.toNat) >>> 63 = 1) := by
          by_cases h63 : x.toNat < 2 ^ 63
          · right
            rw [Nat.shiftRight_eq_div_pow]
            omega
          · left
            rw [Nat.shiftRight_eq_div_pow]
            omega
        rcases hbit with h | h
        · have : 2 ^ 63 ≤ x.toNat := by
            rw [Nat.shiftRight_eq_div_pow] at h
            omega
          exact Nat.le_trans this Nat.left_le_or
        · have : 2 ^ 63 ≤ (0 -% x : UInt64).toNat := by
            rw [hneg]
            rw [Nat.shiftRight_eq_div_pow] at h
            omega
          exact Nat.le_trans this Nat.right_le_or
      have hlt : (x ||| (0 -% x)).toNat < 2 ^ 64 := (x ||| (0 -% x)).toNat_lt
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmsb]
    simp [hx]

private theorem toNat_isZero_neg (x : UInt64) :
    (((x ||| -x) >>> 63) - 1 : UInt64).toNat = if x.toNat = 0 then 2 ^ 64 - 1 else 0 := by
  simpa [UInt64.zero_sub] using toNat_isZero x

private theorem uint8_xor_eq_zero (a b : UInt8) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a ^^^ 0 := by simp [UInt8.xor_zero]
      _ = a ^^^ (b ^^^ b) := by simp
      _ = (a ^^^ b) ^^^ b := by rw [UInt8.xor_assoc]
      _ = 0 ^^^ b := by rw [h]
      _ = b := by simp [UInt8.zero_xor]
  · rintro rfl
    simp

private theorem or_xor_byte_eq_zero (acc : UInt64) (a b : UInt8) :
    (acc ||| (a ^^^ b).toUInt64) = 0 ↔ acc = 0 ∧ a = b := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_or, UInt64.toNat_zero, Nat.or_eq_zero_iff,
    UInt8.toNat_toUInt64]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (uint8_xor_eq_zero a b).mp (UInt8.toNat_inj.mp (by simpa using h2))⟩
  · rintro ⟨h1, rfl⟩
    simp [h1]

set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Compare two byte slices in constant time, returning all-ones (`2^64 - 1`) iff equal.
public mp def ctEqMask (a b : &[Labeled ℓ UInt8]) ensures
  result = if a.toList = b.toList then 2 ^ 64 - 1 else 0 : Labeled ℓ UInt64 := do
  if a.len != b.len then
    return 0
  let mut acc : Labeled ℓ UInt64 := 0
  for i in 0...<min a.len sizeMax
      invariant pref _ =>
      (acc' = 0 ↔ ∀ j, j < min pref.length a.len → a.toList[j]? = b.toList[j]?) do
    acc := acc ||| (a[i] ^^^ b[i]).toUInt64
  ((acc ||| (0 -% acc)) >>> 63) -% 1

mp prove ctEqMask by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_›
  all_goals try have := a.bounded
  all_goals try have := b.bounded
  all_goals
    try
      simp only [ctEqMask.Pre, ctEqMask.Post, Slice.len, Slice.toVector, Range.toList, sizeMax_eq,
        Millipede.Scalar.toNat_usize, Nat.zero_add, List.length_map, List.length_range',
        List.length_append, List.length_singleton, Nat.sub_zero, bne_iff_ne, decide_eq_true_eq] at *
  mp_case obligation =>
    first
    |
      (apply span_start_zero_lt <;>
          (first
            | rfl
            | omega))
    | (exfalso; simp_all; try omega)
  mp_case loop_entry.i.else => simp
  mp_case
    post.then =>
    have hne : a.toList ≠ b.toList := fun h => h_then (congrArg List.length h)
    simp [hne]
  mp_case loop_step.i.else.then =>
    rw [Nat.min_eq_right (by omega)] at *
    exact hinv
  mp_case loop_step.i.else.else =>
    have h1 := ‹i = pref.length ∧ _›
    have hmin1 : min pref.length a.toList.length = pref.length := Nat.min_eq_left (by omega)
    have hmin2 : min (pref.length + 1) a.toList.length = pref.length + 1 :=
      Nat.min_eq_left (by omega)
    rw [hmin1, hmin2] at *
    rw [or_xor_byte_eq_zero]
    constructor
    · intro ⟨hall, hbyte⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hinv.mp hall j (by omega)
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.some.injEq]
        simpa [h1.1] using hbyte
    · intro hall
      refine ⟨hinv.mpr fun j hj => hall j (by omega), ?_⟩
      have hget := hall pref.length (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
      simpa [h1.1] using hget
  mp_case
    loop_exit.i.else =>
    have hacc : acc' = 0 ↔ a.toList = b.toList := by
      rw [hinv, Nat.min_eq_right (by omega)]
      constructor
      · intro hall
        apply List.ext_getElem (by omega)
        intro j hj _
        have h1 := hall j (by omega)
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at h1
        simpa using h1
      · intro h _ _
        rw [h]
    rw [toNat_isZero]
    by_cases he : a.toList = b.toList
    · have hz : acc'.toNat = 0 := by
        rw [hacc.mpr he]; rfl
      simp [he, hz]
    · have hnz : acc'.toNat ≠ 0 := fun hz => he (hacc.mp (UInt64.toNat_inj.mp hz))
      simp [he, hnz]

-- Constant-time equality check over byte slices, releasing only the final boolean.
public mp def ctEq (expected received : &[Labeled ℓ UInt8]) ensures
  (result = true ↔ expected.toList = received.toList) : Bool :=
  declassify (ctEqMask expected received) != 0

mp prove ctEq by
  mp_vcgen
  all_goals try have := expected.bounded
  all_goals try have := received.bounded
  all_goals simp_all [ctEq.Pre, ctEq.Post, ctEqMask.Pre, ctEqMask.Post, sizeMax_eq]
  split at * <;> simp_all [← UInt64.toNat_inj]

end ConstantTime

end Millipede.Lib

mp unit
