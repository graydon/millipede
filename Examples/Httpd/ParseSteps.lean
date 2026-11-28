module

public import Examples.Httpd.Spec

@[expose] public section

/-!
# The specification in the steps the parsers take

The parsers of the request line and the header lines read a window `[lo, hi)` of their input with
searches and comparisons, and their proofs relate each step to the specification. This module
restates `reqLine`, `hdrLine` and `hdrs` in those steps, with the positions of the searches in the
whole input, and collects the facts about windows, searches and words that the proofs use.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

/-! ## The request line in the steps the code takes -/

theorem inCls_tchar (c : UInt8) : (inCls .tchar c == false) = !tchar c := by
  simp [inCls]
theorem inCls_vchar (c : UInt8) : (inCls .vchar c == false) = !vchar c := by
  simp [inCls]

/-- All bytes of `B` in `[lo, n)` satisfy `q` exactly when the search for one that does not stops
at `n`. -/
theorem all_iff_firstFrom {B : List UInt8} {lo n : Nat} {q : UInt8 → Bool} (h1 : lo ≤ n)
    (h2 : n ≤ B.length) :
    ((B.take n).drop lo).all q = true ↔ firstFrom (B.take n) lo (fun c => !q c) = n := by
  constructor
  · intro ha
    refine firstFrom_eq h1 (by simp; omega) (fun k hk1 hk2 => ?_) (fun h => by simp at h; omega)
    have hk : k - lo < ((B.take n).drop lo).length := by simp; omega
    have := List.all_eq_true.mp ha (((B.take n).drop lo).get ⟨k - lo, hk⟩) (List.get_mem _ _)
    simp only [List.get_eq_getElem, List.getElem_drop, show lo + (k - lo) = k by omega] at this
    rw [List.getElem?_eq_getElem (by simp; omega)]; simpa using this
  · intro he
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop, List.length_take] at hd
    have := firstFrom_before (B := B.take n) (lo := lo) (k := lo + d) (p := fun c => !q c) (by omega)
      (by omega)
    rw [List.getElem?_eq_getElem (by simp; omega)] at this
    simpa using this

/-- The method of the first `i` bytes, by their length and content. -/
theorem methodOf_take (B : List UInt8) (i : Nat) (hi : i ≤ B.length) :
    methodOf (B.take i) = if i = 3 ∧ B.take 3 = bs "GET" then .get
      else if i = 4 ∧ B.take 4 = bs "HEAD" then .head
      else if i = 4 ∧ B.take 4 = bs "POST" then .post else .other := by
  have hl : (B.take i).length = i := by simp; omega
  unfold methodOf
  by_cases hg : B.take i = bs "GET"
  · have : i = 3 := by rw [hg] at hl; simp [bs] at hl; omega
    subst this; simp [hg]
  by_cases hh : B.take i = bs "HEAD"
  · have : i = 4 := by rw [hh] at hl; simp [bs] at hl; omega
    subst this; simp [hh, bs]
  by_cases hp : B.take i = bs "POST"
  · have : i = 4 := by rw [hp] at hl; simp [bs] at hl; omega
    subst this; simp [hp, bs]
  simp only [hg, hh, hp, ↓reduceIte]
  by_cases h3 : i = 3
  · subst h3; simp [hg]
  by_cases h4 : i = 4
  · subst h4; simp [hh, hp]
  simp [h3, h4]

/-- The version code of the bytes after the second space: 0 when they are not `HTTP/d.d`, 1 for
`HTTP/1.0`, 2 for `HTTP/1.1` and 3 for another version. -/
def vcode (v : List UInt8) : Nat :=
  if !versionOk v then 0 else if v[5]? ≠ some 49 ∨ (49 : UInt8) < v[7]?.getD 0 then 3
  else if v[7]?.getD 0 = 48 then 1 else 2

@[simp] theorem foldB_false : foldB false = id := by funext c; rfl

/-- `i + 1` does not wrap below another word. -/
theorem toNat_succ_of_lt {i j : UInt64} (h : i.toNat < j.toNat) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by have := j.toNat_lt; omega)]

/-- The first byte of the window `[i + 1, j)` of a slice's bytes. -/
theorem head_window {N : Nat} (s : Slots UInt8 N) (sl i j : Nat) (hj : j ≤ sl) :
    (((Slots.bytes s sl).take j).drop (i + 1)).head? =
      if i + 1 < j then some ((s.cell (i + 1)).getD 0) else none := by
  rw [List.head?_drop, List.getElem?_take]
  split
  · rw [List.getElem?_eq_getElem (by simp; omega)]; simp [Slots.bytes]
  · rfl

/-- The version code of the bytes after the second space, from the bytes of the slice. -/
theorem vcode_window {N : Nat} (s : Slots UInt8 N) (sl j le : Nat) (hle : le ≤ sl) :
    vcode (((Slots.bytes s sl).take le).drop (j + 1)) =
      if le ≠ j + 9 then 0
      else if (Slots.bytes s sl).drop (j + 1) |>.take 5 |> (· ≠ [72, 84, 84, 80, 47]) then 0
      else if (s.cell (j + 6)).getD 0 < 48 ∨ 57 < (s.cell (j + 6)).getD 0 ∨
          (s.cell (j + 7)).getD 0 ≠ 46 ∨ (s.cell (j + 8)).getD 0 < 48 ∨ 57 < (s.cell (j + 8)).getD 0 then 0
      else if (s.cell (j + 6)).getD 0 ≠ 49 ∨ 49 < (s.cell (j + 8)).getD 0 then 3
      else if (s.cell (j + 8)).getD 0 = 48 then 1 else 2 := by
  have hl : (((Slots.bytes s sl).take le).drop (j + 1)).length = le - (j + 1) := by simp; omega
  by_cases h9 : le ≠ j + 9
  · simp only [h9, ↓reduceIte, ne_eq, not_false_eq_true]
    simp only [vcode, versionOk, hl]; simp; omega
  simp only [ne_eq, Decidable.not_not] at h9; subst h9
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hV : ∀ k, k < 8 → (((Slots.bytes s sl).take (j + 9)).drop (j + 1))[k]? =
      some ((s.cell (j + 1 + k)).getD 0) := by
    intro k hk
    rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by simp; omega)]
    simp [Slots.bytes]
  have h5 : (((Slots.bytes s sl).take (j + 9)).drop (j + 1)).take 5 =
      ((Slots.bytes s sl).drop (j + 1)).take 5 := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  simp only [vcode, versionOk, hl, show j + 9 - (j + 1) = 8 from by omega, h5, hV 5 (by omega),
    hV 6 (by omega), hV 7 (by omega), Option.getD_some, digit]
  simp only [show j + 1 + 5 = j + 6 from rfl, show j + 1 + 6 = j + 7 from rfl,
    show j + 1 + 7 = j + 8 from rfl, show bs "HTTP/" = [72, 84, 84, 80, 47] from rfl]
  by_cases h1 : ((Slots.bytes s sl).drop (j + 1)).take 5 = [72, 84, 84, 80, 47] <;> simp only [h1] <;>
    simp <;> grind

/-- `j - i - 1` does not wrap when `i < j`. -/
theorem sub_sub_one_toNat {i j : UInt64} (h : i.toNat < j.toNat) :
    (j - i - 1).toNat = j.toNat - i.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le, UInt64.toNat_one]
  · exact UInt64.le_iff_toNat_le.mpr (by omega)
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_one]; omega

/-- `x - 1` does not wrap when `x ≠ 0`. -/
theorem sub_one_toNat {x : UInt64} (h : ¬x.toNat = 0) : (x - 1).toNat = x.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), UInt64.toNat_one]

/-- A search that starts past the end of the list ends there or later. -/
theorem len_le_firstFrom {L : List UInt8} {i : Nat} {p : UInt8 → Bool} (h : L.length ≤ i) :
    L.length ≤ firstFrom L (i + 1) p := by
  have := le_firstFrom L (i + 1) p; omega

/-- What the version code says. -/
theorem vcode_zero (v : List UInt8) : vcode v = 0 ↔ versionOk v = false := by
  unfold vcode; cases versionOk v <;> simp; split <;> (try split) <;> simp

theorem vcode_three (v : List UInt8) (h : versionOk v = true) :
    vcode v = 3 ↔ (v[5]? ≠ some 49 ∨ (49 : UInt8) < v[7]?.getD 0) := by
  unfold vcode; simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> (try split) <;> simp_all

theorem vcode_minor (v : List UInt8) (h : versionOk v = true) (h3 : vcode v ≠ 3) :
    vcode v - 1 = (v[7]?.getD 0).toNat - 48 := by
  have hd : (48 : UInt8) ≤ v[7]?.getD 0 := by
    simp only [versionOk, Bool.and_eq_true, decide_eq_true_eq, digit] at h; exact h.2.1
  unfold vcode at h3 ⊢; simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
  grind

/-- `reqLine` with the positions of the two spaces named. -/
theorem reqLine_eq (L : List UInt8) (i j : Nat) (hi : firstFrom L 0 (fun c => inCls (.byte 32) c == true) = i)
    (hj : firstFrom L (i + 1) (fun c => inCls (.byte 32) c == true) = j) :
    reqLine L =
      if L.length ≤ j then .error 400
      else if L.take i = [] ∨ !(L.take i).all tchar then .error 400
      else if ((L.take j).drop (i + 1)).head? ≠ some 47 ∨ !((L.take j).drop (i + 1)).all vchar then
        .error 400
      else if vcode (L.drop (j + 1)) = 0 then .error 400
      else if maxTarget < j - i - 1 then .error 414
      else if vcode (L.drop (j + 1)) = 3 then .error 505
      else if methodOf (L.take i) = .other then .error 501
      else .ok ⟨methodOf (L.take i), (L.take j).drop (i + 1), vcode (L.drop (j + 1)) - 1⟩ := by
  have hsp : (fun c => inCls (.byte 32) c == true) = (· == 32) := funext (inCls_byte 32)
  rw [hsp] at hi hj
  unfold reqLine
  simp only [hi, hj, vcode_zero, List.length_drop, List.length_take]
  by_cases hl : L.length ≤ j
  · simp [hl]
  simp only [hl, ↓reduceIte, show min j L.length = j from by omega, show j - (i + 1) = j - i - 1 from by omega]
  by_cases hv : versionOk (L.drop (j + 1)) <;> simp only [hv, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  simp only [vcode_three _ hv]
  by_cases h3 : (L.drop (j + 1))[5]? ≠ some 49 ∨ (49 : UInt8) < (L.drop (j + 1))[7]?.getD 0
  · simp only [h3, ↓reduceIte, Bool.true_eq_false]
  · simp only [h3, ↓reduceIte, Bool.true_eq_false]
    rw [vcode_minor _ hv (fun e => h3 ((vcode_three _ hv).mp e))]


/-- The class of whitespace, as a search for the first byte outside it uses it. -/
theorem inCls_ows (c : UInt8) : (inCls .ows c == false) = !ows c := by simp [inCls]

@[simp] theorem foldB_true : foldB true = lower := by funext c; rfl

/-- The value of digits followed by one more digit. -/
theorem decVal_snoc (l : List UInt8) (d : UInt8) : decVal (l ++ [d]) = 10 * decVal l + (d.toNat - 48) := by
  simp [decVal, List.foldl_append]

theorem foldl_dec_lt (l : List UInt8) (acc a : Nat) (h : acc < 10 ^ a)
    (hd : ∀ c ∈ l, digit c = true) :
    l.foldl (fun n d => 10 * n + (d.toNat - 48)) acc < 10 ^ (a + l.length) := by
  induction l generalizing acc a with
  | nil => simpa using h
  | cons d l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hd0 := hd d (by simp)
    simp only [digit, Bool.and_eq_true, decide_eq_true_eq] at hd0
    have := UInt8.le_iff_toNat_le.mp hd0.2
    simp at this
    have h' : 10 * acc + (d.toNat - 48) < 10 ^ (a + 1) := by rw [Nat.pow_succ]; omega
    have := ih _ _ h' (fun c hc => hd c (by simp [hc]))
    rwa [show a + 1 + l.length = a + (l.length + 1) by omega] at this

/-- The value of `k` digits is below `10 ^ k`. -/
theorem decVal_lt (l : List UInt8) (h : ∀ c ∈ l, digit c = true) : decVal l < 10 ^ l.length := by
  simpa [decVal] using foldl_dec_lt l 0 0 (by simp) h


/-! ## Header lines in the steps the code takes -/

/-- The colon of a header line whose name is a non-empty token and whose value holds only bytes of
a header value, or nothing. -/
def colonOf (l : List UInt8) : Option Nat :=
  let c := firstFrom l 0 (· == 58)
  if l.length ≤ c ∨ c = 0 then none
  else if !(l.take c).all tchar then none
  else if !(l.drop (c + 1)).all fchar then none
  else some c

/-- The header a name stands for: 1 `Host`, 2 `Content-Length`, 3 `Connection`, 0 another. -/
def nameCode (n : List UInt8) : Nat :=
  if n.map lower = bs "host" then 1 else if n.map lower = bs "content-length" then 2
  else if n.map lower = bs "connection" then 3 else 0

/-- A `Content-Length` value starting at `v` in the line `l`. -/
def clStep (h : Hdrs) (l : List UInt8) (v : Nat) : Except Nat Hdrs :=
  let d := firstFrom l v (fun x => !digit x)
  if d = v ∨ !(l.drop d).all ows ∨ h.cl.isSome then .error 400
  else if 9 < d - v then .error 413
  else .ok { h with cl := some (decVal ((l.take d).drop v)) }

/-- A `Connection` value. -/
def connStep (h : Hdrs) (val : List UInt8) : Hdrs :=
  if isWord val (bs "close") then { h with close := true }
  else if isWord val (bs "keep-alive") then { h with keep := true } else h

/-- A value is the word `b :: w` only when its first byte folds to `b`. -/
theorem isWord_head {val w : List UInt8} {b : UInt8} (h : isWord val (b :: w) = true) :
    ∃ a l, val = a :: l ∧ lower a = b := by
  cases val with
  | nil => simp [isWord] at h
  | cons a l => simp only [isWord, Bool.and_eq_true, beq_iff_eq] at h; simp_all

/-- `connStep` on a value whose first byte is `a` tests only the word whose first letter `a`
folds to. -/
theorem connStep_cons (h : Hdrs) (a : UInt8) (l : List UInt8) :
    connStep h (a :: l) = if lower a = 99 then
        (if isWord (a :: l) (bs "close") then { h with close := true } else h)
      else if lower a = 107 then
        (if isWord (a :: l) (bs "keep-alive") then { h with keep := true } else h) else h := by
  have hc : bs "close" = 99 :: bs "lose" := rfl
  have hk : bs "keep-alive" = 107 :: bs "eep-alive" := rfl
  have c1 : isWord (a :: l) (bs "close") = true → lower a = 99 := fun hw => by
    obtain ⟨_, _, he, hl⟩ := isWord_head (val := a :: l) (hc ▸ hw); cases he; exact hl
  have c2 : isWord (a :: l) (bs "keep-alive") = true → lower a = 107 := fun hw => by
    obtain ⟨_, _, he, hl⟩ := isWord_head (val := a :: l) (hk ▸ hw); cases he; exact hl
  unfold connStep
  by_cases e1 : lower a = 99 <;> by_cases e2 : lower a = 107 <;>
    cases hw1 : isWord (a :: l) (bs "close") <;> cases hw2 : isWord (a :: l) (bs "keep-alive") <;>
    simp_all

theorem connStep_nil (h : Hdrs) : connStep h [] = h := rfl

/-- A non-empty window of the bytes of a slice starts with the byte at its first index. -/
theorem win_cons {N : Nat} {s : Slots UInt8 N} {sl vp hi : Nat} (h1 : vp < hi) (h2 : hi ≤ sl) :
    ((Slots.bytes s sl).take hi).drop vp = (s.cell vp).getD 0 :: ((Slots.bytes s sl).take hi).drop (vp + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [Slots.bytes]

/-- `hdrLine` in the steps the code takes. -/
theorem hdrLine_split (h : Hdrs) (l : List UInt8) :
    hdrLine h l = match colonOf l with
      | none => .error 400
      | some c =>
        let v := firstFrom l (c + 1) (fun x => !ows x)
        if nameCode (l.take c) = 1 then .ok { h with host := true }
        else if nameCode (l.take c) = 2 then clStep h l v
        else if nameCode (l.take c) = 3 then .ok (connStep h (l.drop v))
        else .ok h := by
  unfold hdrLine colonOf
  by_cases h1 : l.length ≤ firstFrom l 0 (· == 58) ∨ firstFrom l 0 (· == 58) = 0
  · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte]
  by_cases h2 : (!(l.take (firstFrom l 0 (· == 58))).all tchar) = true
  · simp only [h2, ↓reduceIte]
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (!(l.drop (firstFrom l 0 (· == 58) + 1)).all fchar) = true
  · simp only [h3, ↓reduceIte]
  simp only [h3, ↓reduceIte, Bool.false_eq_true, nameCode]
  split <;> (try split) <;> (try split) <;> simp_all [clStep, connStep] <;> (split <;> (try split) <;> simp_all)

/-- The search from `lo` in the first `hi` bytes, as a search in the line `[lo, hi)`. -/
theorem firstFrom_drop (L : List UInt8) (lo k : Nat) (p : UInt8 → Bool) :
    firstFrom L (lo + k) p = lo + firstFrom (L.drop lo) k p := by
  simp [firstFrom, List.drop_drop, Nat.add_assoc]

theorem inCls_fchar (c : UInt8) : (inCls .fchar c == false) = !fchar c := by simp [inCls]
theorem inCls_digit (c : UInt8) : (inCls .digit c == false) = !digit c := by simp [inCls]

/-- The search from `k` in the bytes after `lo`, from the search from `lo + k`. -/
theorem firstFrom_rel' {T : List UInt8} {lo k r : Nat} {p : UInt8 → Bool}
    (h : firstFrom T (lo + k) p = r) : firstFrom (T.drop lo) k p = r - lo := by
  have := firstFrom_drop T lo k p
  omega


/-- `colonOf` of the line `[lo, hi)` of `B`, in absolute positions. -/
theorem colonOf_abs {B : List UInt8} {lo c hi : Nat} (hlo : lo ≤ c) (hc : c ≤ hi) (hhi : hi ≤ B.length)
    (hf : firstFrom (B.take hi) lo (· == 58) = c) :
    colonOf ((B.take hi).drop lo) =
      if hi ≤ c ∨ c = lo then none
      else if !((B.take c).drop lo).all tchar then none
      else if !((B.take hi).drop (c + 1)).all fchar then none
      else some (c - lo) := by
  have h0 := firstFrom_drop (B.take hi) lo 0 (· == 58)
  simp only [Nat.add_zero, hf] at h0
  have hl : ((B.take hi).drop lo).length = hi - lo := by simp; omega
  have ht : ((B.take hi).drop lo).take (c - lo) = (B.take c).drop lo := by
    rw [List.take_drop, show lo + (c - lo) = c by omega, List.take_take, Nat.min_eq_left hc]
  have hd : ((B.take hi).drop lo).drop (c - lo + 1) = (B.take hi).drop (c + 1) := by
    rw [List.drop_drop]; congr 1; omega
  unfold colonOf
  simp only [show firstFrom ((B.take hi).drop lo) 0 (· == 58) = c - lo by omega, hl, ht, hd]
  by_cases h1 : hi ≤ c ∨ c = lo
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_right h1]

/-- A check that all bytes of `[lo, c)` are in a class fails when the search for one outside it
stopped early. -/
theorem cls_fail {B : List UInt8} {lo c r : Nat} {k : Cls} {q : UInt8 → Bool}
    (hq : ∀ x, (inCls k x == false) = !q x) (h1 : lo ≤ c) (h2 : c ≤ B.length)
    (hr : firstFrom (B.take c) lo (fun x => inCls k x == false) = r) (hlt : r < c) :
    (!((B.take c).drop lo).all q) = true := by
  have := all_iff_firstFrom (B := B) (lo := lo) (n := c) (q := q) h1 h2
  rw [show (fun x => !q x) = (fun x => inCls k x == false) from (funext hq).symm, hr] at this
  cases h : ((B.take c).drop lo).all q <;> simp_all

/-- The same check succeeds when the search reached `c`. -/
theorem cls_ok {B : List UInt8} {lo c r : Nat} {k : Cls} {q : UInt8 → Bool}
    (hq : ∀ x, (inCls k x == false) = !q x) (h1 : lo ≤ c) (h2 : c ≤ B.length)
    (hr : firstFrom (B.take c) lo (fun x => inCls k x == false) = r) (hlt : ¬ r < c) (hle : r ≤ c) :
    ¬ (!((B.take c).drop lo).all q) = true := by
  have := all_iff_firstFrom (B := B) (lo := lo) (n := c) (q := q) h1 h2
  rw [show (fun x => !q x) = (fun x => inCls k x == false) from (funext hq).symm, hr] at this
  simp [this.mpr (by omega)]

/-- `nameCode` with the lengths of the names tested first. -/
theorem nameCode_eq (n : List UInt8) :
    nameCode n = if n.length = 4 ∧ n.map lower = bs "host" then 1
      else if n.length = 14 ∧ n.map lower = bs "content-length" then 2
      else if n.length = 10 ∧ n.map lower = bs "connection" then 3 else 0 := by
  have hl : ∀ P : List UInt8, n.map lower = P → n.length = P.length := fun P h => by
    rw [← h, List.length_map]
  unfold nameCode
  by_cases h1 : n.map lower = bs "host"
  · simp [h1, hl _ h1, bs]
  by_cases h2 : n.map lower = bs "content-length"
  · simp [h2, hl _ h2, bs]
  by_cases h3 : n.map lower = bs "connection"
  · simp [h3, hl _ h3, bs]
  simp [h1, h2, h3]

/-- `nameCode` of the first `n` bytes, from the bytes compared with each name. -/
theorem nameCode_take (D : List UInt8) (n : Nat) (hn : n ≤ D.length) :
    nameCode (D.take n) = if n = 4 ∧ (D.take 4).map lower = bs "host" then 1
      else if n = 14 ∧ (D.take 14).map lower = bs "content-length" then 2
      else if n = 10 ∧ (D.take 10).map lower = bs "connection" then 3 else 0 := by
  rw [nameCode_eq]
  have hl : (D.take n).length = n := by simp; omega
  simp only [hl]
  by_cases h4 : n = 4
  · subst h4; simp
  by_cases h14 : n = 14
  · subst h14; simp
  by_cases h10 : n = 10
  · subst h10; simp
  simp [h4, h14, h10]

/-- The name of a line, `[lo, c)`, as the bytes after `lo`. -/
theorem name_window (B : List UInt8) (lo c : Nat) (_h : lo ≤ c) :
    (B.take c).drop lo = (B.drop lo).take (c - lo) := by
  rw [List.drop_take]

/-- A search stops at the same place in a prefix that ends where it stopped. -/
theorem firstFrom_prefix {L : List UInt8} {lo d : Nat} {p : UInt8 → Bool} (hlo : lo ≤ d)
    (hd : firstFrom L lo p = d) : firstFrom (L.take d) lo p = d := by
  have hle := firstFrom_le (B := L) (lo := lo) (p := p)
  by_cases hL : lo ≤ L.length
  · have := hle hL
    refine firstFrom_eq hlo (by simp; omega) (fun k h1 h2 => ?_) (fun h => by simp at h; omega)
    have := firstFrom_before (B := L) (lo := lo) (k := k) (p := p) h1 (by omega)
    rwa [List.getElem?_take_of_lt h2]
  · have h1 : L.drop lo = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : (L.take d).drop lo = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp only [firstFrom, h1, h2, List.findIdx_nil] at hd ⊢; omega

/-- `clStep` of the line `[lo, hi)` of `B`, in absolute positions. -/
theorem clStep_abs (h : Hdrs) {B : List UInt8} {lo vp hi d : Nat} (hl : lo ≤ vp) (hvd : vp ≤ d)
    (hdh : d ≤ hi) (_hh : hi ≤ B.length)
    (hd : firstFrom (B.take hi) vp (fun x => inCls .digit x == false) = d) :
    clStep h ((B.take hi).drop lo) (vp - lo) =
      if d = vp ∨ !((B.take hi).drop d).all ows ∨ h.cl.isSome then .error 400
      else if 9 < d - vp then .error 413
      else .ok { h with cl := some (decVal ((B.take d).drop vp)) } := by
  have hr := firstFrom_rel' (T := B.take hi) (lo := lo) (k := vp - lo) (p := fun x => inCls .digit x == false)
    (r := d) (by rw [show lo + (vp - lo) = vp by omega]; exact hd)
  rw [show (fun x => inCls .digit x == false) = (fun x => !digit x) from funext inCls_digit] at hr
  unfold clStep
  simp only [hr]
  have e1 : ((B.take hi).drop lo).drop (d - lo) = (B.take hi).drop d := by
    rw [List.drop_drop]; congr 1; omega
  have e2 : (((B.take hi).drop lo).take (d - lo)).drop (vp - lo) = (B.take d).drop vp := by
    rw [List.take_drop, show lo + (d - lo) = d by omega, List.take_take, Nat.min_eq_left hdh,
      List.drop_drop, show lo + (vp - lo) = vp by omega]
  rw [e1, e2, show d - lo - (vp - lo) = d - vp by omega]
  by_cases h1 : d = vp
  · simp [h1]
  · simp only [show ¬ (d - lo = vp - lo) from by omega, h1, false_or]

/-- The bytes before where a search for a non-digit stopped are digits. -/
theorem digits_before {B : List UInt8} {lo d hi : Nat} (hlo : lo ≤ d) (hdh : d ≤ hi) (hh : hi ≤ B.length)
    (hd : firstFrom (B.take hi) lo (fun x => inCls .digit x == false) = d) :
    ((B.take d).drop lo).all digit = true := by
  have hp := firstFrom_prefix hlo hd
  rw [List.take_take, Nat.min_eq_left hdh] at hp
  rw [all_iff_firstFrom hlo (by omega),
    show (fun x => !digit x) = (fun x => inCls .digit x == false) from (funext inCls_digit).symm, hp]

/-- `hdrLine` of the line `[lo, hi)` of `B`, from where its colon is and where its value starts. -/
theorem hdrLine_abs (h : Hdrs) {B : List UInt8} {lo hi c vp : Nat} (_hlh : lo ≤ hi) (_hhB : hi ≤ B.length)
    (hc : lo < c ∧ c < hi ∧ colonOf ((B.take hi).drop lo) = some (c - lo))
    (hv : c + 1 ≤ vp ∧ firstFrom (B.take hi) (c + 1) (fun x => inCls .ows x == false) = vp) :
    hdrLine h ((B.take hi).drop lo) =
      if nameCode ((B.take c).drop lo) = 1 then .ok { h with host := true }
      else if nameCode ((B.take c).drop lo) = 2 then clStep h ((B.take hi).drop lo) (vp - lo)
      else if nameCode ((B.take c).drop lo) = 3 then .ok (connStep h ((B.take hi).drop vp))
      else .ok h := by
  rw [hdrLine_split, hc.2.2]
  have hr := firstFrom_rel' (T := B.take hi) (lo := lo) (k := c - lo + 1) (p := fun x => inCls .ows x == false)
    (r := vp) (by rw [show lo + (c - lo + 1) = c + 1 by omega]; exact hv.2)
  rw [show (fun x => inCls .ows x == false) = (fun x => !ows x) from funext inCls_ows] at hr
  have ht : ((B.take hi).drop lo).take (c - lo) = (B.take c).drop lo := by
    rw [List.take_drop, show lo + (c - lo) = c by omega, List.take_take, Nat.min_eq_left (by omega)]
  have hd : ((B.take hi).drop lo).drop (vp - lo) = (B.take hi).drop vp := by
    rw [List.drop_drop]; congr 1; omega
  simp only [hr, ht, hd]

/-- Byte `k` of a slice's bytes, below the length. -/
theorem bytes_getElem? {N : Nat} {s : Slots UInt8 N} {len k : Nat} (h : k < len) :
    (Slots.bytes s len)[k]? = some ((s.cell k).getD 0) := by
  simp [Slots.bytes, h]

theorem toNat_add_two {a hb : UInt64} (h : ¬ hb.toNat - a.toNat ≤ 1) : (a + 2).toNat = a.toNat + 2 := by
  have := hb.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl

theorem succ_of_gap {a hb : UInt64} (h : ¬ hb.toNat - a.toNat ≤ 1) : (a + 1).toNat = a.toNat + 1 :=
  toNat_succ_of_lt (j := hb) (by omega)

theorem bytes_gap {N : Nat} {s : Slots UInt8 N} {a hb sl : UInt64} (h : ¬ hb.toNat - a.toNat ≤ 1)
    (hhs : hb.toNat ≤ sl.toNat) :
    (Slots.bytes s sl.toNat)[a.toNat + 1]? = some ((s.cell (a + 1).toNat).getD 0) := by
  rw [succ_of_gap h]; exact bytes_getElem? (by omega)

/-- `hdrs` with one more line left, from where the next CR is, in absolute positions. -/
theorem hdrs_abs (f : Nat) (h : Hdrs) {B : List UInt8} {p hb i : Nat} (hpi : p ≤ i) (hih : i ≤ hb)
    (hhB : hb ≤ B.length) (hi : firstFrom (B.take hb) p (· == 13) = i) :
    hdrs (f + 1) h ((B.take hb).drop p) =
      if hb ≤ i + 1 ∨ B[i + 1]? ≠ some 10 then .error 400
      else if i = p then .ok h
      else match hdrLine h ((B.take i).drop p) with
        | .ok h' => hdrs f h' ((B.take hb).drop (i + 2))
        | .error e => .error e := by
  have hr := firstFrom_rel' (T := B.take hb) (lo := p) (k := 0) (p := (· == 13)) (by simpa using hi)
  have hl : ((B.take hb).drop p).length = hb - p := by simp; omega
  have hg : ((B.take hb).drop p)[i - p + 1]? = if i + 1 < hb then B[i + 1]? else none := by
    rw [List.getElem?_drop, show p + (i - p + 1) = i + 1 by omega, List.getElem?_take]
  have ht : ((B.take hb).drop p).take (i - p) = (B.take i).drop p := by
    rw [List.take_drop, show p + (i - p) = i by omega, List.take_take, Nat.min_eq_left hih]
  have hd : ((B.take hb).drop p).drop (i - p + 2) = (B.take hb).drop (i + 2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrs.eq_2]
  simp only [hr, hl, hg, ht, hd]
  by_cases h1 : hb ≤ i + 1
  · simp only [show hb - p ≤ i - p + 1 from by omega, true_or, ↓reduceIte, h1]
  · simp only [show ¬ hb - p ≤ i - p + 1 from by omega, false_or, h1, show i + 1 < hb from by omega,
      ↓reduceIte, show (i - p = 0) = (i = p) from by apply propext; omega]
    rfl

end Httpd
