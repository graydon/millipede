module

public import Examples.Httpd.Spec
public import Examples.Httpd.Text
public import Examples.Httpd.ParseSteps
meta import Examples.Httpd.Spec
meta import Examples.Httpd.Text
meta import Examples.Httpd.ParseSteps

@[expose] public section

/-!
# The request-line parser

`parseReqLine s le` reads the request line held in the bytes `[0, le)` of the slice `s` and
returns an `RL`: the status, 0 when the line is accepted, and otherwise the code `reqLine` gives,
and for an accepted line the method, the bounds of the target in `s` and the minor
version. Its contract `RL.Rel` says that it agrees with `reqLine` on the bytes of the line.

The code follows the specification step by step. Two searches find the spaces, a third and a
fourth check that the method is a token and the target visible characters, and `eqAt` compares
the version's prefix and the method with constants.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-- The result of the request-line parser: a status (0 when the line is accepted), the method,
the bounds of the target, and the minor version. -/
structure RL where
  status : UInt64
  meth : Method
  tlo : UInt64
  thi : UInt64
  minor : UInt64
deriving Data

/-- The parser's result `r` stands for `x`, the specification's answer on the line `l` taken from
the bytes `B`: the status of a refused line, or the method, the target's bytes and the minor
version of an accepted one. -/
def RL.Rel (B : List UInt8) (r : RL) (x : Except Nat ReqLine) : Prop :=
  match x with
  | .error c => r.status.toNat = c ∧ c ≠ 0
  | .ok rl => r.status = 0 ∧ r.meth = rl.method ∧ r.tlo.toNat ≤ r.thi.toNat ∧
      (B.take r.thi.toNat).drop r.tlo.toNat = rl.target ∧ r.minor.toNat = rl.minor

mp_text tHTTP := "HTTP/"
mp_text tGET := "GET"
mp_text tHEAD := "HEAD"
mp_text tPOST := "POST"

/-- `maxTarget` as a word. -/
def maxTargetW : UInt64 := maxTarget.toUInt64

/-- A refused line. -/
mp def RL.err (code : UInt64) : RL := { status := code, meth := .other, tlo := 0, thi := 0, minor := 0 }

section
variable (N : Nat) (hN : N < 2 ^ 64)
include hN

set_option mp.autoSpec false in
/-- The method in `[0, i)`. -/
mp def methodAt (s : &[UInt8; N]) (i : UInt64)
    requires i ≤ s.len
    ensures result = methodOf ((Slots.bytes s s.len).take i)
    : Method := do
  if i == tGETLen && eqAt (&s) 0 (&tGET) false then return .get
  if i == tHEADLen && eqAt (&s) 0 (&tHEAD) false then return .head
  if i == tPOSTLen && eqAt (&s) 0 (&tPOST) false then return .post
  .other

mp prove methodAt.spec := by
  intro s sl i
  vcgen [methodAt, tGET, tHEAD, tPOST]
  all_goals (try simp only [tGETLen, tHEADLen, tPOSTLen] at *)
  all_goals try simp only [UInt64.reduceToNat, Nat.zero_add, List.drop_zero, foldB_false, List.map_id] at *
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
mp def methodOk (s : &[UInt8; N]) (i : UInt64)
    requires i ≤ s.len
    ensures result = (decide ((Slots.bytes s s.len).take i ≠ []) &&
      ((Slots.bytes s s.len).take i).all tchar) : Bool :=
  i != 0 && scan (&s) 0 i .tchar false == i

set_option mp.autoSpec false in
/-- Whether `[i + 1, j)` is a target: a slash and visible characters. -/
mp def targetOk (s : &[UInt8; N]) (i j : UInt64)
    requires i < j ∧ j ≤ s.len
    ensures result = (decide ((win (Slots.bytes s s.len) (i + 1) j).head? =
      some 47) && (win (Slots.bytes s s.len) (i + 1) j).all vchar) : Bool :=
  j != i +% 1 && s[i +% 1] == '/' && scan (&s) (i +% 1) j .vchar false == j

set_option mp.autoSpec false in
/-- The version code of `[j + 1, le)`, as `vcode`. -/
mp def versionAt (s : &[UInt8; N]) (j le : UInt64)
    requires j < le ∧ le ≤ s.len
    ensures result = vcode (win (Slots.bytes s s.len) (j + 1) le)
    : UInt64 := do
  if le -% j != 9 then return 0
  if !eqAt (&s) (j +% 1) (&tHTTP) false then return 0
  let ma := s[j +% 6]
  let dot := s[j +% 7]
  let mi := s[j +% 8]
  if ma < '0' || ma > '9' || dot != '.' || mi < '0' || mi > '9' then return 0
  if ma != '1' || mi > '1' then return 3
  if mi == '0' then 1 else 2

set_option mp.autoSpec false in
/-- The request line in `[0, le)` of `s`, against `reqLine`. -/
mp def parseReqLine (s : &[UInt8; N]) (le : UInt64)
    requires le ≤ s.len
    ensures RL.Rel (Slots.bytes s s.len) result (reqLine ((Slots.bytes s s.len).take le)) ∧
      result.thi ≤ le : RL := do
  let i := scan (&s) 0 le (.byte ' ') true
  if i >= le then return RL.err 400
  let j := scan (&s) (i +% 1) le (.byte ' ') true
  if j >= le then return RL.err 400
  if !methodOk (&s) i then return RL.err 400
  if !targetOk (&s) i j then return RL.err 400
  let v := versionAt (&s) j le
  if v == 0 then return RL.err 400
  if j -% i -% 1 > maxTargetW then return RL.err 414
  if v == 3 then return RL.err 505
  let m := methodAt (&s) i
  if m == .other then return RL.err 501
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
    rw [show (fun c => !tchar c) = (fun c => inCls .tchar c == false) from (funext inCls_tchar).symm,
      List.drop_zero] at hall
    simp only [UInt64.toNat_zero] at hpre
    rw [hpre.2.2] at hall
    simp only [hne, not_false_eq_true, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hall, UInt64.toNat_inj]

mp prove targetOk.spec := by
  intro s sl i j
  vcgen [targetOk]
  all_goals (try simp only at *)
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
    rw [show (fun c => !vchar c) = (fun c => inCls .vchar c == false) from (funext inCls_vchar).symm,
      hpre.2.2] at hall
    rw [hth, ite_eq_left hlt]
    simp only [decide_eq_true_eq, show (default : UInt8) = 0 from rfl] at h
    simp only [h, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hall, UInt64.toNat_inj]

mp prove versionAt.spec := by
  intro s sl j le
  vcgen [versionAt, tHTTP]
  all_goals (try simp only at *)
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
    ‹_ ≤ le.toNat ∧ firstFrom (List.take le.toNat (Slots.bytes s sl.toNat)) 0 (fun c => inCls (.byte 32) c == true) = _›
  all_goals (try simp only [Bool.not_eq_true', UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le] at *)
  all_goals (try simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt] at *)
  case vc2 =>
    rw [reqLine_eq _ _ _ hi rfl, ite_eq_left (len_le_firstFrom (by simp; omega))]
    exact ⟨⟨rfl, by decide⟩, trivial⟩
  case vc3 => exact ⟨⟨by omega, hls⟩, hsN, hfull⟩
  all_goals obtain ⟨hij, hjl, hj⟩ :=
    ‹_ ≤ _ ∧ _ ≤ le.toNat ∧ firstFrom (List.take le.toNat (Slots.bytes s sl.toNat)) (_ + 1)
      (fun c => inCls (.byte 32) c == true) = _›
  case vc4 =>
    rw [reqLine_eq _ _ _ hi hj, ite_eq_left (by simp; omega)]
    exact ⟨⟨rfl, by decide⟩, trivial⟩
  case vc5 => exact ⟨by omega, hsN, hfull⟩
  case vc7 => exact ⟨⟨by omega, by omega⟩, hsN, hfull⟩
  case vc9 => exact ⟨⟨by omega, hls⟩, hsN, hfull⟩
  case vc13 => exact ⟨by omega, hsN, hfull⟩
  all_goals subst_vars
  all_goals (try simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Decidable.not_not] at *)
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
    | (exfalso; grind [maxTarget, maxTargetW])
    | skip
  all_goals refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, by omega⟩
  all_goals first
    | (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]; omega)
    | (simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]; done)
    | (rw [sub_one_toNat ‹¬_ = 0›]; exact congrArg (· - 1) ‹UInt64.toNat _ = vcode _›)

end

end Httpd
