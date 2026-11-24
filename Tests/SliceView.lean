import Examples.Httpd.ReqLine
import Millipede.Lib.SliceView

/-!
# Tests for passing sub-slices to callees

A caller that passes `&s[lo...<hi]` to a callee gives it a slice indexed from 0, and the callee's
contract speaks of its own bytes. This suite checks that the caller's proof can take the callee's
contract back to the parent slice with the lemmas of `Millipede.Lib.SliceView`. `findSpFrom`
searches the rest of a slice through a sub-slice, and its obligations and contract are proved by
`mp def` without a proof. The request-line parser of the HTTP server is written a second time with
each part of the line passed to its checker as a sub-slice, and is proved against the same
specification as the original and checked to agree with it on example lines.
-/

namespace Millipede.Tests.SliceView

open Millipede Millipede.Format Std.WP Httpd

set_option experimental.vcgen true

/-- A search from the start of a suffix, as a search from the suffix's position. -/
@[mp_auto] theorem firstFrom_drop_zero (B : List UInt8) (lo : Nat) (p : UInt8 → Bool) :
    lo + firstFrom (B.drop lo) 0 p = firstFrom B lo p := by
  simp [firstFrom]

/-- All bytes of a slice satisfy `q` when the search for one that does not ends at the end. -/
theorem all_iff_firstFrom0 {N n : Nat} {s : Slots UInt8 N} {q : UInt8 → Bool} :
    (Slots.bytes s n).all q = true ↔ firstFrom (Slots.bytes s n) 0 (fun c => !q c) = n := by
  have := all_iff_firstFrom (B := Slots.bytes s n) (lo := 0) (n := n) (q := q) (Nat.zero_le _) (by simp)
  simpa [Slots.bytes_take_self] using this

/-- A list of a length other than 3 and 4 is no method the server knows. -/
theorem methodOf_len (B : List UInt8) (h : B.length ≠ 3 ∧ B.length ≠ 4) : methodOf B = .other := by
  unfold methodOf
  split <;> (try split) <;> (try split) <;> simp_all [bs]

attribute [local mp_auto] List.take_of_length_le

section
variable (N : Nat) (hN : N < 2 ^ 64)
include hN

/-- The position of the first space at or after `pos`. -/
mp def findSpFrom (s : &[UInt8; N]) (pos : UInt64) requires pos ≤ s.len
    ensures pos ≤ result ∧ result ≤ s.len ∧
      firstFrom (Slots.bytes s s.len) pos (fun c => inCls (.byte 32) c == true) = result : UInt64 :=
  pos + scan (&s[pos...<s.len]) 0 (s.len - pos) (.byte ' ') true

/-! ## The request-line parser on sub-slices -/

set_option mp.autoSpec false in
/-- The method `m`. -/
mp def methodV (m : &[UInt8; N])
    ensures result = methodOf (Slots.bytes m m.len) : Method := do
  if m.len == tGETLen && eqAt (&m) 0 (&tGET) false then return .get
  if m.len == tHEADLen && eqAt (&m) 0 (&tHEAD) false then return .head
  if m.len == tPOSTLen && eqAt (&m) 0 (&tPOST) false then return .post
  .other

set_option mp.autoSpec false in
/-- Whether `m` is a method: a non-empty token. -/
mp def methodOkV (m : &[UInt8; N])
    ensures result = (decide (Slots.bytes m m.len ≠ []) && (Slots.bytes m m.len).all tchar) : Bool :=
  m.len != 0 && scan (&m) 0 m.len .tchar false == m.len

set_option mp.autoSpec false in
/-- Whether `t` is a target: a slash and visible characters. -/
mp def targetOkV (t : &[UInt8; N])
    ensures result = (decide ((Slots.bytes t t.len).head? = some 47) &&
      (Slots.bytes t t.len).all vchar) : Bool :=
  t.len != 0 && t[0] == '/' && scan (&t) 0 t.len .vchar false == t.len

set_option mp.autoSpec false in
/-- The version code of `v`, as `vcode`. -/
mp def versionV (v : &[UInt8; N])
    ensures result = vcode (Slots.bytes v v.len) : UInt64 := do
  if v.len != 8 then return 0
  if !eqAt (&v) 0 (&tHTTP) false then return 0
  let ma := v[5]
  let dot := v[6]
  let mi := v[7]
  if ma < '0' || ma > '9' || dot != '.' || mi < '0' || mi > '9' then return 0
  if ma != '1' || mi > '1' then return 3
  if mi == '0' then 1 else 2

set_option mp.autoSpec false in
/-- The request line in `[0, le)` of `s`, against `reqLine`. -/
mp def parseReqLineV (s : &[UInt8; N]) (le : UInt64)
    requires le ≤ s.len
    ensures RL.Rel (Slots.bytes s s.len) result (reqLine ((Slots.bytes s s.len).take le)) ∧
      result.thi ≤ le : RL := do
  let i := scan (&s) 0 le (.byte ' ') true
  if i >= le then return RL.err 400
  let j := scan (&s) (i + 1) le (.byte ' ') true
  if j >= le then return RL.err 400
  if !methodOkV (&s[0...<i]) then return RL.err 400
  if !targetOkV (&s[i + 1...<j]) then return RL.err 400
  let v := versionV (&s[j + 1...<le])
  if v == 0 then return RL.err 400
  if j - i - 1 > maxTargetW then return RL.err 414
  if v == 3 then return RL.err 505
  let m := methodV (&s[0...<i])
  if m == .other then return RL.err 501
  { status := 0, meth := m, tlo := i + 1, thi := j, minor := v - 1 }

mp prove methodOkV.spec := by
  intro m ml
  vcgen [methodOkV]
  all_goals simp only [Slots.bytes_take_self, Slots.bytes_eq_nil, ← UInt64.toNat_inj, UInt64.toNat_zero,
    show (fun c => inCls .tchar c == false) = (fun c => !tchar c) from funext inCls_tchar] at *
  all_goals grind [all_iff_firstFrom0]

mp prove targetOkV.spec := by
  intro t tl
  vcgen [targetOkV]
  all_goals simp only [Slots.bytes_take_self, Slots.bytes_head?, show (default : UInt8) = 0 from rfl,
    ← UInt64.toNat_inj, UInt64.toNat_zero, show (fun c => inCls .vchar c == false) =
    (fun c => !vchar c) from funext inCls_vchar] at *
  all_goals grind [all_iff_firstFrom0]

mp prove versionV.spec := by
  intro v vl
  vcgen [versionV, tHTTP]
  all_goals simp only [UInt64.reduceToNat, foldB_false, List.map_id, List.drop_zero,
    Slots.bytes_vview _ (Nat.le_refl _), Vector.toList_mk, List.take_succ_cons, List.take_zero,
    show (default : UInt8) = 0 from rfl, ← UInt64.toNat_inj, vview_isFull] at *
  all_goals obtain ⟨hvN, -⟩ := ‹vl.toNat ≤ N ∧ _›
  all_goals by_cases hv : vl.toNat = 8
  all_goals simp only [hv, Slots.bytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
    List.map_cons, List.map_nil, vcode, versionOk, bs, digit, List.length_map, List.length_range] at *
  all_goals simp_all
  all_goals grind

mp prove methodV.spec := by
  intro m ml
  vcgen [methodV, tGET, tHEAD, tPOST]
  all_goals simp only [tGETLen, tHEADLen, tPOSTLen, UInt64.reduceToNat, foldB_false, List.map_id,
    List.drop_zero, Slots.bytes_vview _ (Nat.le_refl _), Vector.toList_mk, List.take_succ_cons,
    List.take_zero, ← UInt64.toNat_inj, vview_isFull] at *
  all_goals obtain ⟨hmN, -⟩ := ‹ml.toNat ≤ N ∧ _›
  all_goals (try simp only [‹ml.toNat = _›] at *)
  all_goals (try rw [methodOf_len _ (by simp; omega)])
  all_goals try simp only [Slots.bytes, show List.range 3 = [0, 1, 2] from rfl,
    show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, methodOf, bs] at *
  all_goals simp_all
  all_goals grind

set_option maxHeartbeats 400000 in
mp prove parseReqLineV.spec := by
  intro s sl le
  vcgen [parseReqLineV, RL.err]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨hls, hsN, hfull⟩ := ‹le.toNat ≤ sl.toNat ∧ sl.toNat ≤ N ∧ _›
  all_goals (try simp only [UInt64.toNat_zero, UInt64.sub_zero, Nat.zero_le, true_and] at *)
  all_goals (try simp only [Bool.not_eq_true', UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le] at *)
  all_goals (try simp (disch := ((try simp only [UInt64.toNat_add, UInt64.toNat_one] at *); omega)) only
    [Slots.bytes_sview_word (s := s) (m := sl.toNat), Slots.bytes_sview_zero (s := s) (m := sl.toNat)] at *)
  case vc5 | vc13 => exact sview_pre_zero hfull (by omega) hsN
  case vc7 | vc9 =>
    exact sview_pre_word hfull (by simp only [UInt64.toNat_add, UInt64.toNat_one] at *; omega)
      (by omega) hsN
  case vc1 => exact ⟨hls, hsN, hfull⟩
  all_goals obtain ⟨hil, hi⟩ :=
    ‹_ ≤ le.toNat ∧ firstFrom (List.take le.toNat (Slots.bytes s sl.toNat)) 0 _ = _›
  case vc2 =>
    rw [reqLine_eq _ _ _ hi rfl, ite_eq_left (len_le_firstFrom (by simp; omega))]
    exact ⟨⟨rfl, by decide⟩, trivial⟩
  case vc3 => exact ⟨⟨by simp only [UInt64.toNat_add, UInt64.toNat_one]; omega, hls⟩, hsN, hfull⟩
  all_goals simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt] at *
  all_goals obtain ⟨hij, hjl, hj⟩ :=
    ‹_ ≤ _ ∧ _ ≤ le.toNat ∧ firstFrom (List.take le.toNat (Slots.bytes s sl.toNat)) (_ + 1) _ = _›
  case vc4 =>
    rw [reqLine_eq _ _ _ hi hj, ite_eq_left (by simp; omega)]
    exact ⟨⟨rfl, by decide⟩, trivial⟩
  all_goals subst_vars
  all_goals (try simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at *)
  all_goals rw [reqLine_eq _ _ _ hi hj, ite_eq_right (by simp; omega)]
  all_goals simp only [List.take_take, show ∀ a b : Nat, min a b = if a ≤ b then a else b from
    fun _ _ => rfl]
  all_goals simp (disch := omega) only [ite_eq_left]
  all_goals simp only [Bool.not_eq_true'] at *
  all_goals (try simp only [← UInt64.toNat_inj, UInt64.reduceToNat] at *)
  all_goals (try rw [sub_sub_one_toNat (by omega)] at *)
  all_goals (repeat' split)
  all_goals first
    | exact ⟨⟨rfl, by decide⟩, trivial⟩
    | (exfalso; grind [maxTarget, maxTargetW])
    | skip
  all_goals refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, by omega⟩
  all_goals first
    | exact ‹methodOf _ = _›.symm
    | (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]; omega)
    | (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]; done)
    | (rw [sub_one_toNat ‹¬_ = 0›]; exact congrArg (· - 1) ‹UInt64.toNat _ = vcode _›)

end

-- A view of a view is one view of the parent, so the bytes of `&(&s[2...<8])[1...<4]` are bytes
-- 3 to 5 of `s`.
example {N : Nat} (s : Slots UInt8 N) :
    Slots.bytes (sview (sview s 2 6) 1 3) 3 = ((Slots.bytes s 8).take 6).drop 3 := by
  rw [sview_sview _ _ _ _ _ (by omega), Slots.bytes_sview _ _ _ 8 (by omega)]

example {N : Nat} (v : Vector UInt8 N) : sview (vview v 2 6) 1 3 = vview v 3 3 :=
  sview_vview _ _ _ _ _ (by omega)

/-- The bytes of a text. -/
def textBytes (t : String) : List UInt8 := t.toList.map (·.toNat.toUInt8)

/-- Whether the request-line parser and its sub-slice version give the same result on a text. -/
def agree (t : String) : Bool :=
  let b := textBytes t
  let v : Vector UInt8 32 := Vector.ofFn fun i => b.getD i.val 0
  let n := b.length.toUInt64
  let r1 := (parseReqLine 32 (by decide) (vview v 0 b.length) n n).run.1
  let r2 := (parseReqLineV 32 (by decide) (vview v 0 b.length) n n).run.1
  r1.status == r2.status && r1.meth == r2.meth && r1.tlo == r2.tlo && r1.thi == r2.thi &&
    r1.minor == r2.minor

#guard ["GET / HTTP/1.1", "HEAD /a/b HTTP/1.0", "POST /x HTTP/1.1", "PUT / HTTP/1.1",
  "GET x HTTP/1.1", "GET / HTTP/2.0", "GET / HTTP/1.1 ", "G@T / HTTP/1.1", "GET /"].all agree

-- The sub-slice version accepts a well-formed line and gives the target's bounds in the parent.
#guard let b := textBytes "GET /ab HTTP/1.1"
  let v : Vector UInt8 32 := Vector.ofFn fun i => b.getD i.val 0
  let r := (parseReqLineV 32 (by decide) (vview v 0 b.length) 16 16).run.1
  r.status == 0 && r.tlo == 4 && r.thi == 7 && r.minor == 1

end Millipede.Tests.SliceView
