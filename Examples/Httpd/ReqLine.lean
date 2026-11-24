import Examples.Httpd.Spec
import Examples.Httpd.Text

/-!
# The request-line parser

`parseReqLine s le` reads the request line held in the bytes `[0, le)` of the slice `s` and
returns an `RL`: the status, 0 when the line is accepted, and otherwise the code `reqLine` gives,
and for an accepted line the method's number, the bounds of the target in `s` and the minor
version. Its contract `RL.Rel` says that it agrees with `reqLine` on the bytes of the line.

The code follows the specification step by step. Two searches find the spaces, a third and a
fourth check that the method is a token and the target visible characters, and `eqAt` compares
the version's prefix and the method with constants.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-- The result of the request-line parser: a status (0 when the line is accepted), the method's
number (0 GET, 1 HEAD, 2 POST), the bounds of the target, and the minor version. -/
structure RL where
  status : UInt64
  meth : UInt64
  tlo : UInt64
  thi : UInt64
  minor : UInt64
deriving Data

/-- The number of a method. -/
def Method.code : Method → Nat
  | .get => 0
  | .head => 1
  | .post => 2
  | .other => 3

/-- The parser's result `r` stands for `x`, the specification's answer on the line `l` taken from
the bytes `B`: the status of a refused line, or the method, the target's bytes and the minor
version of an accepted one. -/
def RL.Rel (B : List UInt8) (r : RL) (x : Except Nat ReqLine) : Prop :=
  match x with
  | .error c => r.status.toNat = c ∧ c ≠ 0
  | .ok rl => r.status = 0 ∧ r.meth.toNat = rl.method.code ∧ r.tlo.toNat ≤ r.thi.toNat ∧
      (B.take r.thi.toNat).drop r.tlo.toNat = rl.target ∧ r.minor.toNat = rl.minor

mp_text tHTTP := "HTTP/"
mp_text tGET := "GET"
mp_text tHEAD := "HEAD"
mp_text tPOST := "POST"

/-- A refused line. -/
mp def RL.err (code : UInt64) : RL := { status := code, meth := 3, tlo := 0, thi := 0, minor := 0 }

/-! ## The parser's steps, against the specification -/

set_option maxRecDepth 8192 in
theorem inCls_byte (c : UInt8) : (inCls 32 c == true) = (c == 32) := by
  revert c; exact forall_byte (by decide)
theorem inCls_tchar (c : UInt8) : (inCls 256 c == false) = !tchar c := by
  simp [inCls]
theorem inCls_vchar (c : UInt8) : (inCls 257 c == false) = !vchar c := by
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
    (methodOf (B.take i)).code = if i = 3 ∧ B.take 3 = bs "GET" then 0
      else if i = 4 ∧ B.take 4 = bs "HEAD" then 1 else if i = 4 ∧ B.take 4 = bs "POST" then 2 else 3 := by
  have hl : (B.take i).length = i := by simp; omega
  unfold methodOf
  by_cases hg : B.take i = bs "GET"
  · have : i = 3 := by rw [hg] at hl; simp [bs] at hl; omega
    subst this; simp [hg, Method.code]
  by_cases hh : B.take i = bs "HEAD"
  · have : i = 4 := by rw [hh] at hl; simp [bs] at hl; omega
    subst this; simp [hh, Method.code, bs]
  by_cases hp : B.take i = bs "POST"
  · have : i = 4 := by rw [hp] at hl; simp [bs] at hl; omega
    subst this; simp [hp, Method.code, bs]
  simp only [hg, hh, hp, ↓reduceIte, Method.code]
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

/-- The method numbered 3 is the one the server does not implement. -/
theorem Method.code_eq_three (m : Method) : m.code = 3 ↔ m = .other := by
  cases m <;> simp [Method.code]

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
theorem reqLine_eq (L : List UInt8) (i j : Nat) (hi : firstFrom L 0 (fun c => inCls 32 c == true) = i)
    (hj : firstFrom L (i + 1) (fun c => inCls 32 c == true) = j) :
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
  have hsp : (fun c => inCls 32 c == true) = (· == 32) := funext inCls_byte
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

section
variable (N : Nat) (hN : N < 2 ^ 64)
include hN

set_option mp.autoSpec false in
/-- The number of the method in `[0, i)`: 0 for GET, 1 for HEAD, 2 for POST, 3 for another. -/
mp def methodAt (s : &[UInt8; N]) (i : UInt64) requires i.toNat ≤ s.len.toNat
    ensures result.toNat = (methodOf ((Slots.bytes s s.len.toNat).take i.toNat)).code : UInt64 := do
  let g := tGET
  let h := tHEAD
  let p := tPOST
  if i == 3 && eqAt (&s) 0 (&g[0..3]) false then return 0
  if i == 4 && eqAt (&s) 0 (&h[0..4]) false then return 1
  if i == 4 && eqAt (&s) 0 (&p[0..4]) false then return 2
  3

mp prove methodAt.spec := by
  intro s sl i
  vcgen [methodAt, tGET, tHEAD, tPOST]
  all_goals simp only [UInt64.reduceToNat, Nat.zero_add, List.drop_zero, foldB_false, List.map_id] at *
  all_goals try simp only [Slots.bytes_vview _ (Nat.le_refl _), vview_isFull] at *
  all_goals try simp only [Vector.toList_mk, List.take_succ_cons, List.take_zero] at *
  all_goals rename_i hpre
  all_goals (try simp only [← UInt64.toNat_inj] at *)
  all_goals (try simp only [UInt64.reduceToNat] at *)
  all_goals try rw [methodOf_take _ _ (by simp; omega)]
  all_goals try simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
  all_goals simp_all [bs]
  all_goals grind

set_option mp.autoSpec false in
/-- Whether `[0, i)` is a method: a non-empty token. -/
mp def methodOk (s : &[UInt8; N]) (i : UInt64) requires i.toNat ≤ s.len.toNat
    ensures result = (decide ((Slots.bytes s s.len.toNat).take i.toNat ≠ []) &&
      ((Slots.bytes s s.len.toNat).take i.toNat).all tchar) : Bool :=
  i != 0 && scan (&s) 0 i 256 false == i

set_option mp.autoSpec false in
/-- Whether `[i + 1, j)` is a target: a slash and visible characters. -/
mp def targetOk (s : &[UInt8; N]) (i j : UInt64) requires i.toNat < j.toNat ∧ j.toNat ≤ s.len.toNat
    ensures result = (decide ((((Slots.bytes s s.len.toNat).take j.toNat).drop (i.toNat + 1)).head? =
      some 47) && (((Slots.bytes s s.len.toNat).take j.toNat).drop (i.toNat + 1)).all vchar) : Bool :=
  j != i +% 1 && s[i +% 1] == 47 && scan (&s) (i +% 1) j 257 false == j

set_option mp.autoSpec false in
/-- The version code of `[j + 1, le)`, as `vcode`. -/
mp def versionAt (s : &[UInt8; N]) (j le : UInt64) requires j.toNat < le.toNat ∧ le.toNat ≤ s.len.toNat
    ensures result.toNat = vcode (((Slots.bytes s s.len.toNat).take le.toNat).drop (j.toNat + 1))
    : UInt64 := do
  if le -% j != 9 then return 0
  let ht := tHTTP
  if !eqAt (&s) (j +% 1) (&ht[0..5]) false then return 0
  let ma := s[j +% 6]
  let dot := s[j +% 7]
  let mi := s[j +% 8]
  if ma < 48 || ma > 57 || dot != 46 || mi < 48 || mi > 57 then return 0
  if ma != 49 || mi > 49 then return 3
  if mi == 48 then 1 else 2

set_option mp.autoSpec false in
/-- The request line in `[0, le)` of `s`, against `reqLine`. -/
mp def parseReqLine (s : &[UInt8; N]) (le : UInt64) requires le.toNat ≤ s.len.toNat
    ensures RL.Rel (Slots.bytes s s.len.toNat) result (reqLine ((Slots.bytes s s.len.toNat).take le.toNat)) ∧
      result.thi.toNat ≤ le.toNat : RL := do
  let i := scan (&s) 0 le 32 true
  if i >= le then return RL.err 400
  let j := scan (&s) (i +% 1) le 32 true
  if j >= le then return RL.err 400
  if !methodOk (&s) i then return RL.err 400
  if !targetOk (&s) i j then return RL.err 400
  let v := versionAt (&s) j le
  if v == 0 then return RL.err 400
  if j -% i -% 1 > 64 then return RL.err 414
  if v == 3 then return RL.err 505
  let m := methodAt (&s) i
  if m == 3 then return RL.err 501
  { status := 0, meth := m, tlo := i +% 1, thi := j, minor := v -% 1 }

mp prove methodOk.spec := by
  intro s sl i
  vcgen [methodOk]
  all_goals (try dsimp only at *)
  case vc1 => rename_i h; subst h; simp
  case vc2 => simp only [UInt64.toNat_zero, Nat.zero_le, true_and]; omega
  case vc3 =>
    rename_i hp hi0 a _ hpre
    have hne : (Slots.bytes s sl.toNat).take i.toNat ≠ [] :=
      List.ne_nil_of_length_pos (by simp [← UInt64.toNat_inj] at hi0; simp; omega)
    have hall := all_iff_firstFrom (B := Slots.bytes s sl.toNat) (lo := 0) (n := i.toNat) (q := tchar)
      (by omega) (by simp; omega)
    rw [show (fun c => !tchar c) = (fun c => inCls 256 c == false) from (funext inCls_tchar).symm,
      List.drop_zero] at hall
    simp only [UInt64.toNat_zero] at hpre
    rw [hpre.2.2] at hall
    simp only [hne, not_false_eq_true, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hall, UInt64.toNat_inj]

mp prove targetOk.spec := by
  intro s sl i j
  vcgen [targetOk]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hij, hjs⟩, hsN, hfull⟩ :=
    ‹(i.toNat < j.toNat ∧ j.toNat ≤ sl.toNat) ∧ sl.toNat ≤ N ∧ _›
  all_goals have hi1 := toNat_succ_of_lt hij
  all_goals have hth := head_window s sl.toNat i.toNat j.toNat hjs
  case vc1 | vc2 => contradiction
  case vc3 =>
    rename_i h _
    subst h
    rw [hth, hi1, ite_eq_right (by omega)]; simp
  case vc4 => rw [hi1]; exact ⟨⟨by omega, hjs⟩, hsN, hfull⟩
  case vc6 =>
    rename_i hne h
    rw [hi1] at h
    rw [hth]; split
    · simp only [Option.some.injEq]
      simp only [decide_eq_true_eq] at h
      simp only [show (default : UInt8) = 0 from rfl] at h
      simp [h]
    · simp
  case vc5 =>
    rename_i hne h a _ hpre
    rw [hi1] at h hpre
    have hlt : i.toNat + 1 < j.toNat := by
      have : j.toNat ≠ i.toNat + 1 := fun e => hne (UInt64.toNat_inj.mp (by rw [e, hi1]))
      omega
    have hall := all_iff_firstFrom (B := Slots.bytes s sl.toNat) (lo := i.toNat + 1) (n := j.toNat)
      (q := vchar) (by omega) (by simp; omega)
    rw [show (fun c => !vchar c) = (fun c => inCls 257 c == false) from (funext inCls_vchar).symm,
      hpre.2.2] at hall
    rw [hth, ite_eq_left hlt]
    simp only [decide_eq_true_eq, show (default : UInt8) = 0 from rfl] at h
    simp only [h, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hall, UInt64.toNat_inj]

mp prove versionAt.spec := by
  intro s sl j le
  vcgen [versionAt, tHTTP]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hjl, hls⟩, hsN, hfull⟩ :=
    ‹(j.toNat < le.toNat ∧ le.toNat ≤ sl.toNat) ∧ sl.toNat ≤ N ∧ _›
  all_goals (try simp only [UInt64.reduceToNat, foldB_false, List.map_id,
    Slots.bytes_vview _ (Nat.le_refl _), Vector.toList_mk, List.take_succ_cons, List.take_zero,
    show (default : UInt8) = 0 from rfl] at *)
  all_goals (try simp only [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
    (Nat.le_of_lt hjl)), UInt64.reduceToNat] at *)
  all_goals (try simp (disch := omega) only [UInt64.toNat_add, UInt64.reduceToNat, Nat.mod_eq_of_lt] at *)
  all_goals (try rw [vcode_window _ _ _ _ hls])
  case vc1 => exact ⟨by omega, ⟨hsN, hfull⟩, by decide, fun k hk => by simp; omega⟩
  case vc7 => rw [ite_eq_left (by omega)]
  all_goals rw [ite_eq_right (by omega)]
  all_goals simp only [Bool.not_eq_true'] at *
  all_goals subst_vars
  all_goals simp only [decide_eq_false_iff_not] at *
  all_goals grind

mp prove parseReqLine.spec := by
  intro s sl le
  vcgen [parseReqLine, RL.err]
  all_goals (try dsimp only at *)
  all_goals (try simp only [UInt64.toNat_zero, Nat.zero_le, true_and] at *)
  all_goals obtain ⟨hls, hsN, hfull⟩ := ‹le.toNat ≤ sl.toNat ∧ sl.toNat ≤ N ∧ _›
  case vc1 => exact ⟨hls, hsN, hfull⟩
  all_goals obtain ⟨hil, hi⟩ :=
    ‹_ ≤ le.toNat ∧ firstFrom (List.take le.toNat (Slots.bytes s sl.toNat)) 0 (fun c => inCls 32 c == true) = _›
  all_goals (try simp only [Bool.not_eq_true', UInt64.not_le, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le] at *)
  all_goals (try simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt,
    UInt64.reduceToNat] at *)
  case vc2 =>
    rw [reqLine_eq _ _ _ hi rfl, ite_eq_left (len_le_firstFrom (by simp; omega))]
    exact ⟨⟨rfl, by decide⟩, trivial⟩
  case vc3 => exact ⟨⟨by omega, hls⟩, hsN, hfull⟩
  all_goals obtain ⟨hij, hjl, hj⟩ :=
    ‹_ ≤ _ ∧ _ ≤ le.toNat ∧ firstFrom (List.take le.toNat (Slots.bytes s sl.toNat)) (_ + 1)
      (fun c => inCls 32 c == true) = _›
  case vc4 =>
    rw [reqLine_eq _ _ _ hi hj, ite_eq_left (by simp; omega)]
    exact ⟨⟨rfl, by decide⟩, trivial⟩
  case vc5 => exact ⟨by omega, hsN, hfull⟩
  case vc7 => exact ⟨⟨by omega, by omega⟩, hsN, hfull⟩
  case vc9 => exact ⟨⟨by omega, hls⟩, hsN, hfull⟩
  case vc13 => exact ⟨by omega, hsN, hfull⟩
  all_goals subst_vars
  all_goals (try simp only [Bool.and_eq_false_iff, Bool.not_eq_true', decide_eq_false_iff_not,
    Decidable.not_not, Bool.and_eq_true, decide_eq_true_eq] at *)
  all_goals have hL : (List.take le.toNat (Slots.bytes s sl.toNat)).length = le.toNat := by simp; omega
  all_goals rw [reqLine_eq _ _ _ hi hj, ite_eq_right (by omega)]
  all_goals simp only [List.take_take, show ∀ a b : Nat, min a b = if a ≤ b then a else b from
    fun _ _ => rfl]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals simp only [Bool.not_eq_true'] at *
  all_goals (try simp only [← UInt64.toNat_inj, UInt64.reduceToNat] at *)
  all_goals (try rw [sub_sub_one_toNat (by omega)] at *)
  all_goals (repeat' split)
  all_goals first
    | exact ⟨⟨rfl, by decide⟩, trivial⟩
    | (exfalso; grind [maxTarget, Method.code, Method.code_eq_three])
    | skip
  refine ⟨⟨rfl, ‹_ = (methodOf _).code›, ?_, ?_, ?_⟩, by omega⟩
  · simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]; omega
  · simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
  · rw [sub_one_toNat ‹¬_ = 0›]; exact congrArg (· - 1) ‹UInt64.toNat _ = vcode _›

end

end Httpd
