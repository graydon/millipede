import Examples.Httpd.Spec
import Examples.Httpd.Text
import Examples.Httpd.ReqLine

/-!
# The header parser

`parseHeaders s p hb` reads the header lines of a request, which lie in `[p, hb)` of the slice `s`
and end with the empty line, and returns an `Hd`: a status, 0 when every line is accepted and
otherwise the code `hdrLine` or `hdrs` gives, and what the lines said about `Host`,
`Content-Length` and `Connection`. Its contract `Hd.Rel` says that the result stands for what
`hdrs` answers on the bytes of the block.

The parser follows the specification in small steps, each with its own contract. `hdrStep` reads
the line at a position as `hdrs` reads its next line, and `hdrLineAt` reads one line as `hdrLine`
does: `hdrColon` checks the name and the value and finds the colon, `hdrName` says which of the
three headers the name is, and `hdrCl` and `hdrConn` read a `Content-Length` and a `Connection`
value. The lines are read in a loop of at most 1024 iterations, one per line, which is more than
a header block of 1024 bytes can hold, since every line takes at least two bytes, and which is
the number of lines `hdrs` is given in `answer`.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-- What the header lines said: a status (0 while every line is accepted), whether `Host` came,
whether and with what value `Content-Length` came, and whether `Connection` asked to close or to
keep the connection. -/
structure Hd where
  status : UInt64
  host : Bool
  hasCl : Bool
  cl : UInt64
  close : Bool
  keep : Bool
deriving Data

mp_text tHost := "host"
mp_text tCLen := "content-length"
mp_text tConn := "connection"
mp_text tClose := "close"
mp_text tKeep := "keep-alive"

/-- No header line read yet. -/
mp def Hd.none : Hd :=
  { status := 0, host := false, hasCl := false, cl := 0, close := false, keep := false }

/-! ## Facts the contracts use -/

/-- The class of whitespace, as a search for the first byte outside it uses it. -/
theorem inCls_ows (c : UInt8) : (inCls 259 c == false) = !ows c := by simp [inCls]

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

section
variable (N : Nat) (hN : N < 2 ^ 64) (M : Nat) (hM : M < 2 ^ 64)
include hN hM

set_option mp.autoSpec false in
/-- Whether `[v, hi)` is the word `w`, in any case, followed by optional whitespace, as `isWord`. -/
mp def wordAt (s : &[UInt8; N]) (v hi : UInt64) (w : &[UInt8; M])
    requires v.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
    ensures result = isWord (((Slots.bytes s s.len.toNat).take hi.toNat).drop v.toNat)
      (Slots.bytes w w.len.toNat) : Bool :=
  hi -% v >= w.len && eqAt (&s) v (&w) true && scan (&s) (v +% w.len) hi 259 false == hi

mp prove wordAt.spec := by
  intro s sl v hi w wl
  vcgen [wordAt]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hvh, hhs⟩, ⟨hsN, hsf⟩, hwM, hwf⟩ := ‹(v.toNat ≤ hi.toNat ∧ _) ∧ _›
  all_goals have hhv : (hi - v).toNat = hi.toNat - v.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hvh)
  all_goals have hval : ((Slots.bytes s sl.toNat).take hi.toNat).drop v.toNat =
      ((Slots.bytes s sl.toNat).drop v.toNat).take (hi.toNat - v.toNat) := by rw [List.drop_take]
  all_goals simp only [UInt64.le_iff_toNat_le, hhv] at *
  all_goals have hW : (Slots.bytes w wl.toNat).length = wl.toNat := by simp
  all_goals have hL : (((Slots.bytes s sl.toNat).take hi.toNat).drop v.toNat).length =
      hi.toNat - v.toNat := by simp; omega
  case vc1 => exact ⟨by omega, ⟨hsN, hsf⟩, hwM, hwf⟩
  case vc2 =>
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)]
    exact ⟨⟨by omega, hhs⟩, hsN, hsf⟩
  case vc3 =>
    subst_vars
    simp only [decide_eq_true_eq] at *
    obtain ⟨-, -, hsc⟩ := ‹(v + wl).toNat ≤ _ ∧ _ ∧ _›
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)] at hsc
    have hall := all_iff_firstFrom (B := Slots.bytes s sl.toNat) (lo := v.toNat + wl.toNat)
      (n := hi.toNat) (q := ows) (by omega) (by simp; omega)
    rw [show (fun c => !ows c) = (fun c => inCls 259 c == false) from (funext inCls_ows).symm,
      hsc] at hall
    have htake : (((Slots.bytes s sl.toNat).take hi.toNat).drop v.toNat).take wl.toNat =
        ((Slots.bytes s sl.toNat).drop v.toNat).take wl.toNat := by
      rw [hval, List.take_take]; congr 1; omega
    have hdrop : (((Slots.bytes s sl.toNat).take hi.toNat).drop v.toNat).drop wl.toNat =
        ((Slots.bytes s sl.toNat).take hi.toNat).drop (v.toNat + wl.toNat) := by
      rw [List.drop_drop]
    simp only [isWord, hW, hL, htake, hdrop, foldB_true] at *
    simp only [‹List.map lower _ = _›, beq_self_eq_true, Bool.and_true, Bool.true_and,
      decide_eq_true ‹wl.toNat ≤ hi.toNat - v.toNat›]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hall, UInt64.toNat_inj]
  all_goals (try contradiction)
  case vc4 =>
    subst_vars
    simp only [Bool.not_eq_true, decide_eq_false_iff_not] at *
    have htake : (((Slots.bytes s sl.toNat).take hi.toNat).drop v.toNat).take wl.toNat =
        ((Slots.bytes s sl.toNat).drop v.toNat).take wl.toNat := by
      rw [hval, List.take_take]; congr 1; omega
    simp only [foldB_true] at *
    have hne : (List.map lower (List.take wl.toNat (List.drop v.toNat (Slots.bytes s sl.toNat))) ==
        Slots.bytes w wl.toNat) = false := by
      rw [beq_eq_false_iff_ne]; exact ‹¬ _›
    simp only [isWord, hW, hL, htake, hne, Bool.and_false, Bool.false_and]
  all_goals
    simp only [isWord, hW, hL]
    simp only [show ¬ wl.toNat ≤ hi.toNat - v.toNat from by omega, decide_false, Bool.false_and]

end

/-! ## The header parser against the specification -/


/-- What the parser's `Hd` says, as the specification records it. -/
def Hd.abs (h : Hd) : Hdrs := ⟨h.host, if h.hasCl then some h.cl.toNat else Option.none, h.close, h.keep⟩

/-- The parser's `h'` stands for the specification's answer `x`: the status of a refused line, or
what the lines said. -/
def Hd.Rel (h' : Hd) (x : Except Nat Hdrs) : Prop :=
  match x with
  | .error c => h'.status.toNat = c ∧ c ≠ 0
  | .ok y => h'.status = 0 ∧ h'.abs = y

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

set_option maxRecDepth 8192 in
theorem inCls_colon (c : UInt8) : (inCls 58 c == true) = (c == 58) := by
  revert c; exact forall_byte (by decide)

theorem inCls_fchar (c : UInt8) : (inCls 258 c == false) = !fchar c := by simp [inCls]
theorem inCls_digit (c : UInt8) : (inCls 260 c == false) = !digit c := by simp [inCls]

/-- The search from 0 in the bytes after `lo`, from the search from `lo`. -/
theorem firstFrom_rel {T : List UInt8} {lo r : Nat} {p : UInt8 → Bool}
    (h : firstFrom T lo p = r) : firstFrom (T.drop lo) 0 p = r - lo := by
  have := firstFrom_drop T lo 0 p
  simp only [Nat.add_zero] at this
  omega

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

/-- A token check that stopped early fails. -/
theorem tchar_fail {B : List UInt8} {lo c r : Nat} (h1 : lo ≤ c) (h2 : c ≤ B.length)
    (hr : firstFrom (B.take c) lo (fun x => inCls 256 x == false) = r) (hlt : r < c) :
    (!((B.take c).drop lo).all tchar) = true := by
  have := all_iff_firstFrom (B := B) (lo := lo) (n := c) (q := tchar) h1 h2
  rw [show (fun x => !tchar x) = (fun x => inCls 256 x == false) from (funext inCls_tchar).symm, hr]
    at this
  cases h : ((B.take c).drop lo).all tchar <;> simp_all

theorem tchar_ok {B : List UInt8} {lo c r : Nat} (h1 : lo ≤ c) (h2 : c ≤ B.length)
    (hr : firstFrom (B.take c) lo (fun x => inCls 256 x == false) = r) (hlt : ¬ r < c) (hle : r ≤ c) :
    ¬ (!((B.take c).drop lo).all tchar) = true := by
  have := all_iff_firstFrom (B := B) (lo := lo) (n := c) (q := tchar) h1 h2
  rw [show (fun x => !tchar x) = (fun x => inCls 256 x == false) from (funext inCls_tchar).symm, hr]
    at this
  simp [this.mpr (by omega)]

theorem fchar_fail {B : List UInt8} {lo c r : Nat} (h1 : lo ≤ c) (h2 : c ≤ B.length)
    (hr : firstFrom (B.take c) lo (fun x => inCls 258 x == false) = r) (hlt : r < c) :
    (!((B.take c).drop lo).all fchar) = true := by
  have := all_iff_firstFrom (B := B) (lo := lo) (n := c) (q := fchar) h1 h2
  rw [show (fun x => !fchar x) = (fun x => inCls 258 x == false) from (funext inCls_fchar).symm, hr]
    at this
  cases h : ((B.take c).drop lo).all fchar <;> simp_all

theorem fchar_ok {B : List UInt8} {lo c r : Nat} (h1 : lo ≤ c) (h2 : c ≤ B.length)
    (hr : firstFrom (B.take c) lo (fun x => inCls 258 x == false) = r) (hlt : ¬ r < c) (hle : r ≤ c) :
    ¬ (!((B.take c).drop lo).all fchar) = true := by
  have := all_iff_firstFrom (B := B) (lo := lo) (n := c) (q := fchar) h1 h2
  rw [show (fun x => !fchar x) = (fun x => inCls 258 x == false) from (funext inCls_fchar).symm, hr]
    at this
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
  · simp [h1, h2, hl _ h2, bs]
  by_cases h3 : n.map lower = bs "connection"
  · simp [h1, h2, h3, hl _ h3, bs]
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
theorem name_window (B : List UInt8) (lo c : Nat) (h : lo ≤ c) :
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
    (hdh : d ≤ hi) (hh : hi ≤ B.length)
    (hd : firstFrom (B.take hi) vp (fun x => inCls 260 x == false) = d) :
    clStep h ((B.take hi).drop lo) (vp - lo) =
      if d = vp ∨ !((B.take hi).drop d).all ows ∨ h.cl.isSome then .error 400
      else if 9 < d - vp then .error 413
      else .ok { h with cl := some (decVal ((B.take d).drop vp)) } := by
  have hr := firstFrom_rel' (T := B.take hi) (lo := lo) (k := vp - lo) (p := fun x => inCls 260 x == false)
    (r := d) (by rw [show lo + (vp - lo) = vp by omega]; exact hd)
  rw [show (fun x => inCls 260 x == false) = (fun x => !digit x) from funext inCls_digit] at hr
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
    (hd : firstFrom (B.take hi) lo (fun x => inCls 260 x == false) = d) :
    ((B.take d).drop lo).all digit = true := by
  have hp := firstFrom_prefix hlo hd
  rw [List.take_take, Nat.min_eq_left hdh] at hp
  rw [all_iff_firstFrom hlo (by omega),
    show (fun x => !digit x) = (fun x => inCls 260 x == false) from (funext inCls_digit).symm, hp]

/-- `hdrLine` of the line `[lo, hi)` of `B`, from where its colon is and where its value starts. -/
theorem hdrLine_abs (h : Hdrs) {B : List UInt8} {lo hi c vp : Nat} (hlh : lo ≤ hi) (hhB : hi ≤ B.length)
    (hc : lo < c ∧ c < hi ∧ colonOf ((B.take hi).drop lo) = some (c - lo))
    (hv : c + 1 ≤ vp ∧ firstFrom (B.take hi) (c + 1) (fun x => inCls 259 x == false) = vp) :
    hdrLine h ((B.take hi).drop lo) =
      if nameCode ((B.take c).drop lo) = 1 then .ok { h with host := true }
      else if nameCode ((B.take c).drop lo) = 2 then clStep h ((B.take hi).drop lo) (vp - lo)
      else if nameCode ((B.take c).drop lo) = 3 then .ok (connStep h ((B.take hi).drop vp))
      else .ok h := by
  rw [hdrLine_split, hc.2.2]
  have hr := firstFrom_rel' (T := B.take hi) (lo := lo) (k := c - lo + 1) (p := fun x => inCls 259 x == false)
    (r := vp) (by rw [show lo + (c - lo + 1) = c + 1 by omega]; exact hv.2)
  rw [show (fun x => inCls 259 x == false) = (fun x => !ows x) from funext inCls_ows] at hr
  have ht : ((B.take hi).drop lo).take (c - lo) = (B.take c).drop lo := by
    rw [List.take_drop, show lo + (c - lo) = c by omega, List.take_take, Nat.min_eq_left (by omega)]
  have hd : ((B.take hi).drop lo).drop (vp - lo) = (B.take hi).drop vp := by
    rw [List.drop_drop]; congr 1; omega
  simp only [hr, ht, hd]

set_option maxRecDepth 8192 in
theorem inCls_cr (c : UInt8) : (inCls 13 c == true) = (c == 13) := by
  revert c; exact forall_byte (by decide)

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
  have hr := firstFrom_rel (T := B.take hb) (lo := p) (p := (· == 13)) hi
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

section
variable (N : Nat) (hN : N < 2 ^ 64)
include hN

set_option mp.autoSpec false in
/-- The value of the decimal digits in `[lo, hi)`, at most nine of them, as `decVal` when they are
all digits. -/
mp def decAt (s : &[UInt8; N]) (lo hi : UInt64)
    requires lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat ∧ hi.toNat - lo.toNat ≤ 9
    ensures (((Slots.bytes s s.len.toNat).take hi.toNat).drop lo.toNat).all digit = true →
      result.toNat = decVal (((Slots.bytes s s.len.toNat).take hi.toNat).drop lo.toNat) : UInt64 := do
  let mut n : UInt64 := 0
  for k in 0...9 do
    if lo +% k >= hi then break
    let d := s[lo +% k].toUInt64 -% 48
    n := n *% 10 +% d
  n

mp prove decAt.spec := by
  intro s sl lo hi
  vcgen [decAt] invariants
  · fun done _ n => (lo.toNat + done.length ≤ hi.toNat ∨ done.length = 9) ∧
      ((((Slots.bytes s sl.toNat).take hi.toNat).drop lo.toNat).all digit = true →
        n.toNat = decVal ((((Slots.bytes s sl.toNat).take hi.toNat).drop lo.toNat).take
          (min done.length (hi.toNat - lo.toNat))))
  all_goals obtain ⟨⟨hlh, hhs, h9⟩, hsN, hfull⟩ := ‹(lo.toNat ≤ hi.toNat ∧ _) ∧ _›
  all_goals have hVl : (((Slots.bytes s sl.toNat).take hi.toNat).drop lo.toNat).length =
      hi.toNat - lo.toNat := by simp; omega
  case vc1 => exact ⟨by simp; omega, fun _ => by simp [decVal]⟩
  case vc2 =>
    rename_i _ hr hdig
    rw [hr.2 hdig, List.length_range, show min 9 (hi.toNat - lo.toNat) = hi.toNat - lo.toNat by omega,
      List.take_of_length_le (by omega)]
  case vc4 =>
    rename_i pref cur suff hrs b hb hc
    obtain ⟨rfl, hlt⟩ := range_split hrs
    refine ⟨.inr (by simp), fun hdig => ?_⟩
    have hle := hb.1.resolve_right (by omega)
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)] at hc
    rw [hb.2 hdig, List.length_range, show min 9 (hi.toNat - lo.toNat) = hi.toNat - lo.toNat by omega,
      show min pref.length (hi.toNat - lo.toNat) = hi.toNat - lo.toNat by omega]
  case vc3 =>
    rename_i pref cur suff hrs b hb hc
    obtain ⟨rfl, hlt⟩ := range_split hrs
    have hle := hb.1.resolve_right (by omega)
    have hidx : (lo + UInt64.ofNat pref.length).toNat = lo.toNat + pref.length := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.lt_iff_toNat_lt, hidx] at hc
    rw [hidx]
    simp only [List.length_append, List.length_singleton]
    refine ⟨.inl (by omega), fun hdig => ?_⟩
    have hm : min pref.length (hi.toNat - lo.toNat) = pref.length := by omega
    rw [hm] at hb
    rw [show min (pref.length + 1) (hi.toNat - lo.toNat) = pref.length + 1 by omega,
      List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, decVal_snoc,
      ← hb.2 hdig]
    have hV : (((Slots.bytes s sl.toNat).take hi.toNat).drop lo.toNat)[pref.length]'(by omega) =
        (s.cell (lo.toNat + pref.length)).getD 0 := by simp [Slots.bytes]
    have hd := List.all_eq_true.mp hdig _
      (List.getElem_mem (l := ((Slots.bytes s sl.toNat).take hi.toNat).drop lo.toNat)
        (n := pref.length) (by omega))
    rw [hV] at hd ⊢
    simp only [digit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have hd1 := UInt8.le_iff_toNat_le.mp hd.1
    have hd2 := UInt8.le_iff_toNat_le.mp hd.2
    simp only [UInt8.reduceToNat] at hd1 hd2
    have hb8 : b.toNat < 10 ^ 8 := by
      have := decVal_lt ((((Slots.bytes s sl.toNat).take hi.toNat).drop lo.toNat).take pref.length)
        (fun c hc => List.all_eq_true.mp hdig c (List.mem_of_mem_take hc))
      rw [List.length_take, show min pref.length _ = pref.length by omega, ← hb.2 hdig] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [show (default : UInt8) = 0 from rfl]
    generalize (s.cell (lo.toNat + pref.length)).getD 0 = c at hd1 hd2 ⊢
    have h48 : (48 : UInt64) ≤ c.toUInt64 := UInt64.le_iff_toNat_le.mpr (by simp; omega)
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ h48]
    simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (a := b.toNat * 10) (by omega), Nat.mod_eq_of_lt (by omega)]; omega

set_option mp.autoSpec false in
/-- The colon of the header line in `[lo, hi)`, as `colonOf`, or `hi` when the line is refused. -/
mp def hdrColon (s : &[UInt8; N]) (lo hi : UInt64) requires lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
    ensures (result = hi ∧ colonOf (((Slots.bytes s s.len.toNat).take hi.toNat).drop lo.toNat) = none) ∨
      (lo.toNat < result.toNat ∧ result.toNat < hi.toNat ∧
        colonOf (((Slots.bytes s s.len.toNat).take hi.toNat).drop lo.toNat) =
          some (result.toNat - lo.toNat)) : UInt64 := do
  let c := scan (&s) lo hi 58 true
  if c >= hi || c == lo then return hi
  if scan (&s) lo c 256 false < c then return hi
  if scan (&s) (c +% 1) hi 258 false < hi then return hi
  c

mp prove hdrColon.spec := by
  intro s sl lo hi
  vcgen [hdrColon]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hlh, hhs⟩, hsN, hfull⟩ := ‹(lo.toNat ≤ hi.toNat ∧ _) ∧ _›
  all_goals obtain ⟨hlc, hch, hc⟩ :=
    ‹_ ≤ _ ∧ _ ≤ hi.toNat ∧ firstFrom _ lo.toNat (fun c => inCls 58 c == true) = _›
  all_goals rw [show (fun c => inCls 58 c == true) = (· == (58 : UInt8)) from funext inCls_colon] at hc
  all_goals (try rw [colonOf_abs hlc hch (by simp; omega) hc])
  all_goals simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj,
    decide_eq_true_eq] at *
  case vc1 => exact .inl ⟨trivial, ite_eq_left ‹_›⟩
  case vc2 => exact ⟨⟨hlc, by omega⟩, hsN, hfull⟩
  case vc3 =>
    obtain ⟨-, hrc, ht⟩ := ‹lo.toNat ≤ _ ∧ _ ≤ _ ∧ firstFrom _ lo.toNat (fun c => inCls 256 c == false) = _›
    refine .inl ⟨trivial, ?_⟩
    rw [ite_eq_right ‹_›, ite_eq_left (tchar_fail hlc (by simp; omega) ht ‹_›)]
  case vc4 => rw [toNat_succ_of_lt (j := hi) (by omega)]; exact ⟨⟨by omega, hhs⟩, hsN, hfull⟩
  case vc5 =>
    obtain ⟨-, hrc, ht⟩ := ‹lo.toNat ≤ _ ∧ _ ≤ _ ∧ firstFrom _ lo.toNat (fun c => inCls 256 c == false) = _›
    obtain ⟨-, hrf, hf⟩ := ‹_ ≤ _ ∧ _ ≤ hi.toNat ∧ firstFrom _ _ (fun c => inCls 258 c == false) = _›
    rw [toNat_succ_of_lt (j := hi) (by omega)] at hf
    refine .inl ⟨trivial, ?_⟩
    rw [ite_eq_right ‹_›, ite_eq_right (tchar_ok hlc (by simp; omega) ht (by omega) hrc),
      ite_eq_left (fchar_fail (by omega) (by simp; omega) hf ‹_›)]
  case vc6 =>
    obtain ⟨-, hrc, ht⟩ := ‹lo.toNat ≤ _ ∧ _ ≤ _ ∧ firstFrom _ lo.toNat (fun c => inCls 256 c == false) = _›
    obtain ⟨-, hrf, hf⟩ := ‹_ ≤ _ ∧ _ ≤ hi.toNat ∧ firstFrom _ _ (fun c => inCls 258 c == false) = _›
    rw [toNat_succ_of_lt (j := hi) (by omega)] at hf
    refine .inr ⟨by omega, by omega, ?_⟩
    rw [ite_eq_right ‹_›, ite_eq_right (tchar_ok hlc (by simp; omega) ht (by omega) hrc),
      ite_eq_right (fchar_ok (by omega) (by simp; omega) hf (by omega) hrf)]
set_option mp.autoSpec false in
/-- The header the name in `[lo, c)` stands for, as `nameCode`. -/
mp def hdrName (s : &[UInt8; N]) (lo c : UInt64) requires lo.toNat ≤ c.toNat ∧ c.toNat ≤ s.len.toNat
    ensures result.toNat = nameCode (((Slots.bytes s s.len.toNat).take c.toNat).drop lo.toNat) :
    UInt64 := do
  let n := c -% lo
  let th := tHost
  let tl := tCLen
  let tc := tConn
  if n == 4 && eqAt (&s) lo (&th[0..4]) true then return 1
  if n == 14 && eqAt (&s) lo (&tl[0..14]) true then return 2
  if n == 10 && eqAt (&s) lo (&tc[0..10]) true then return 3
  0

mp prove hdrName.spec := by
  intro s sl lo c
  vcgen [hdrName]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hlc, hcs⟩, hsN, hfull⟩ := ‹(lo.toNat ≤ c.toNat ∧ _) ∧ _›
  all_goals simp only [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlc), ← UInt64.toNat_inj,
    UInt64.reduceToNat, Nat.zero_add, List.drop_zero, foldB_true, vview_isFull] at *
  all_goals (try simp only [Slots.bytes_vview _ (Nat.le_refl _)] at *)
  all_goals (try rw [name_window _ _ _ hlc, nameCode_take _ _ (by simp; omega)])
  all_goals (try (refine ⟨by omega, ⟨hsN, hfull⟩, by decide, fun k hk => by simp [hk]⟩; done))
  all_goals subst_vars
  all_goals (try simp only [‹Vector.toList (_ : Vector UInt8 4) = _›, ‹Vector.toList (_ : Vector UInt8 14) = _›,
    ‹Vector.toList (_ : Vector UInt8 10) = _›, show List.take 4 (bs "host") = bs "host" from rfl,
    show List.take 14 (bs "content-length") = bs "content-length" from rfl,
    show List.take 10 (bs "connection") = bs "connection" from rfl] at *)
  all_goals (try simp only [Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
    true_eq_decide_iff, false_eq_decide_iff] at *)
  all_goals simp_all

set_option mp.autoSpec false in
/-- A `Connection` value in `[v, hi)`, as `connStep`. -/
mp def hdrConn (s : &[UInt8; N]) (vp hi : UInt64) (hd : &mut Hd)
    requires vp.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
    ensures hd'.status = hd.status ∧
      hd'.abs = connStep hd.abs (((Slots.bytes s s.len.toNat).take hi.toNat).drop vp.toNat) : Unit := do
  let tx := tClose
  let tk := tKeep
  if wordAt (&s) vp hi (&tx[0..5]) then hd.close := true
  else if wordAt (&s) vp hi (&tk[0..10]) then hd.keep := true

mp prove hdrConn.spec := by
  intro s sl vp hi hd
  vcgen [hdrConn]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hvh, hhs⟩, hsN, hfull⟩ := ‹(vp.toNat ≤ hi.toNat ∧ _) ∧ _›
  all_goals simp only [UInt64.reduceToNat, vview_isFull, Nat.zero_add, UInt64.sub_zero] at *
  all_goals (try simp only [Slots.bytes_vview _ (Nat.le_refl _)] at *)
  all_goals (try (refine ⟨⟨hvh, hhs⟩, ⟨hsN, hfull⟩, by decide, fun k hk => by simp [hk]⟩; done))
  all_goals subst_vars
  all_goals (try simp only [‹Vector.toList (_ : Vector UInt8 5) = _›, ‹Vector.toList (_ : Vector UInt8 10) = _›,
    show List.take 5 (bs "close") = bs "close" from rfl,
    show List.take 10 (bs "keep-alive") = bs "keep-alive" from rfl] at *)
  all_goals simp only [connStep, Hd.abs]
  all_goals simp_all

set_option mp.autoSpec false in
/-- A `Content-Length` value in `[vp, hi)` of the line `[lo, hi)`, read into `hd`, as `clStep`. -/
mp def hdrCl (s : &[UInt8; N]) (lo vp hi : UInt64) (hd : &mut Hd)
    requires lo.toNat ≤ vp.toNat ∧ vp.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat ∧ hd.status = 0
    ensures Hd.Rel hd' (clStep hd.abs (((Slots.bytes s s.len.toNat).take hi.toNat).drop lo.toNat)
      (vp.toNat - lo.toNat)) : Unit := do
  let d := scan (&s) vp hi 260 false
  let w := scan (&s) d hi 259 false
  if d == vp then hd.status := 400
  else if w < hi then hd.status := 400
  else if hd.hasCl then hd.status := 400
  else if d -% vp > 9 then hd.status := 413
  else
    hd.hasCl := true
    hd.cl := decAt (&s) vp d

mp prove hdrCl.spec := by
  intro s sl lo vp hi hd
  vcgen [hdrCl]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hlv, hvh, hhs, hst⟩, hsN, hfull⟩ := ‹(lo.toNat ≤ vp.toNat ∧ _) ∧ _›
  case vc1 => exact ⟨⟨hvh, hhs⟩, hsN, hfull⟩
  all_goals obtain ⟨hvd, hdh, hd⟩ :=
    ‹vp.toNat ≤ _ ∧ _ ≤ hi.toNat ∧ firstFrom _ vp.toNat (fun c => inCls 260 c == false) = _›
  case vc2 => exact ⟨⟨hdh, hhs⟩, hsN, hfull⟩
  all_goals obtain ⟨hdw, hwh, hw⟩ :=
    ‹_ ≤ _ ∧ _ ≤ hi.toNat ∧ firstFrom _ _ (fun c => inCls 259 c == false) = _›
  all_goals (try rw [clStep_abs _ hlv hvd hdh (by simp; omega) hd])
  all_goals (have hows := all_iff_firstFrom (B := Slots.bytes s sl.toNat) (n := hi.toNat) (q := ows)
                hdh (by simp; omega))
  all_goals rw [show (fun x => !ows x) = (fun x => inCls 259 x == false) from (funext inCls_ows).symm,
    hw] at hows
  all_goals (try simp only [Hd.abs] at *)
  all_goals (try simp only [← UInt64.toNat_inj] at *)
  all_goals (try simp only [UInt64.lt_iff_toNat_lt] at *)
  all_goals (try rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hvd)] at *)
  all_goals (try simp only [UInt64.reduceToNat] at *)
  case vc7 => exact ⟨⟨hvd, by omega, by omega⟩, hsN, hfull⟩
  all_goals (repeat' split)
  all_goals first
    | exact ⟨rfl, by decide⟩
    | (exfalso; grind)
    | skip
  have hdg := digits_before hvd hdh (by simp; omega) hd
  have hdec := ‹(List.drop vp.toNat (List.take _ _)).all digit = true → _› hdg
  refine ⟨UInt64.toNat_inj.mp (by simpa using hst), ?_⟩
  simp [Hd.abs, hdec]

set_option mp.autoSpec false in
/-- The header line in `[lo, hi)` of `s`, read into `hd`, as `hdrLine`. -/
mp def hdrLineAt (s : &[UInt8; N]) (lo hi : UInt64) (hd : &mut Hd)
    requires lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat ∧ hd.status = 0
    ensures Hd.Rel hd' (hdrLine hd.abs (((Slots.bytes s s.len.toNat).take hi.toNat).drop lo.toNat)) :
    Unit := do
  let c := hdrColon (&s) lo hi
  if c >= hi then
    hd.status := 400
  else
    let vp := scan (&s) (c +% 1) hi 259 false
    let k := hdrName (&s) lo c
    if k == 1 then hd.host := true
    else if k == 2 then hdrCl (&s) lo vp hi (&mut hd)
    else if k == 3 then hdrConn (&s) vp hi (&mut hd)

mp prove hdrLineAt.spec := by
  intro s sl lo hi hd
  vcgen [hdrLineAt]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hlh, hhs, hst⟩, hsN, hfull⟩ := ‹(lo.toNat ≤ hi.toNat ∧ _) ∧ _›
  case vc1 => exact ⟨⟨hlh, hhs⟩, hsN, hfull⟩
  all_goals obtain hcol := ‹(_ = hi ∧ colonOf _ = Option.none) ∨ _›
  case vc2 =>
    rcases hcol with ⟨-, hn⟩ | ⟨-, hlt, -⟩
    · rw [hdrLine_split, hn]; exact ⟨rfl, by decide⟩
    · exfalso; simp only [UInt64.le_iff_toNat_le] at *; omega
  all_goals have hc := hcol.resolve_left (fun h => ‹¬ hi ≤ _› (by rw [h.1]; exact UInt64.le_refl _))
  case vc3 => rw [toNat_succ_of_lt hc.2.1]; exact ⟨⟨by omega, hhs⟩, hsN, hfull⟩
  case vc4 => exact ⟨⟨by omega, by omega⟩, hsN, hfull⟩
  all_goals obtain ⟨hcv, hvh, hv⟩ :=
    ‹_ ≤ _ ∧ _ ≤ hi.toNat ∧ firstFrom _ _ (fun c => inCls 259 c == false) = _›
  all_goals rw [toNat_succ_of_lt hc.2.1] at hcv hv
  case vc6 => exact ⟨⟨by omega, by omega, hhs, hst⟩, hsN, hfull⟩
  case vc8 => exact ⟨⟨by omega, hhs⟩, hsN, hfull⟩
  all_goals rw [hdrLine_abs _ hlh (by simp; omega) hc ⟨hcv, hv⟩]
  all_goals obtain hk := ‹UInt64.toNat _ = nameCode _›
  all_goals simp only [← UInt64.toNat_inj, UInt64.reduceToNat] at *
  all_goals rw [← hk]
  all_goals have hst' : hd.status = 0 := UInt64.toNat_inj.mp (by simpa using hst)
  case vc5 =>
    simp only [‹_ = 1›, ↓reduceIte]
    exact ⟨hst', by simp [Hd.abs]⟩
  case vc7 =>
    simp only [‹_ = 2›, ↓reduceIte, show ¬ (2 = 1) from by decide]
    exact ‹Hd.Rel _ _›
  case vc9 =>
    simp only [‹_ = 3›, ↓reduceIte, show ¬ (3 = 1) from by decide, show ¬ (3 = 2) from by decide]
    obtain ⟨h1, h2⟩ := ‹_ ∧ Hd.abs _ = _›
    exact ⟨UInt64.toNat_inj.mp (h1.trans (by simpa using hst)), h2⟩
  case vc10 =>
    simp only [‹¬ _ = 1›, ‹¬ _ = 2›, ‹¬ _ = 3›, ↓reduceIte]
    exact ⟨hst', rfl⟩

set_option mp.autoSpec false in
/-- The header line at `p` in `[p, hb)`, read into `hd`, as one line of `hdrs`. -/
mp def hdrStep (s : &[UInt8; N]) (p hb : UInt64) (hd : &mut Hd) (done : &mut Bool)
    requires p.toNat ≤ hb.toNat ∧ hb.toNat ≤ s.len.toNat ∧ hd.status = 0 ∧ done = false
    ensures p.toNat ≤ result.toNat ∧ result.toNat ≤ hb.toNat ∧ ∀ f,
      (hd'.status ≠ 0 → hd'.status.toNat ≠ 0 ∧
        hdrs (f + 1) hd.abs (((Slots.bytes s s.len.toNat).take hb.toNat).drop p.toNat) =
          .error hd'.status.toNat) ∧
      (hd'.status = 0 → done' = true →
        hdrs (f + 1) hd.abs (((Slots.bytes s s.len.toNat).take hb.toNat).drop p.toNat) = .ok hd'.abs) ∧
      (hd'.status = 0 → done' = false → p.toNat < result.toNat ∧
        hdrs (f + 1) hd.abs (((Slots.bytes s s.len.toNat).take hb.toNat).drop p.toNat) =
          hdrs f hd'.abs (((Slots.bytes s s.len.toNat).take hb.toNat).drop result.toNat)) : UInt64 := do
  let i := scan (&s) p hb 13 true
  if hb -% i <= 1 then
    hd.status := 400
    return p
  if s[i +% 1] != 10 then
    hd.status := 400
    return p
  if i == p then
    done := true
    return p
  hdrLineAt (&s) p i (&mut hd)
  i +% 2

mp prove hdrStep.spec := by
  intro s sl p hb hd done
  vcgen [hdrStep]
  all_goals (try dsimp only at *)
  all_goals obtain ⟨⟨hph, hhs, hst, hdn⟩, hsN, hfull⟩ := ‹(p.toNat ≤ hb.toNat ∧ _) ∧ _›
  case vc1 => exact ⟨⟨hph, hhs⟩, hsN, hfull⟩
  all_goals obtain ⟨hpi, hih, hi⟩ :=
    ‹p.toNat ≤ _ ∧ _ ≤ hb.toNat ∧ firstFrom _ p.toNat (fun c => inCls 13 c == true) = _›
  all_goals rw [show (fun c => inCls 13 c == true) = (· == (13 : UInt8)) from funext inCls_cr] at hi
  all_goals have hH := fun f h => hdrs_abs f h hpi hih (by simp; omega) hi
  all_goals simp only [UInt64.reduceToNat, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
    show (default : UInt8) = 0 from rfl] at *
  all_goals (try simp only [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hih)] at *)
  case vc4 => exact ⟨⟨hpi, by omega, hst⟩, hsN, hfull⟩
  case vc2 =>
    refine ⟨Nat.le_refl _, hph, fun f => ⟨fun _ => ⟨by decide, ?_⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩⟩
    rw [hH f, ite_eq_left (.inl (by omega))]
  all_goals have hi1 := succ_of_gap ‹¬ hb.toNat - _ ≤ 1›
  all_goals have hB1 := bytes_gap (s := s) ‹¬ hb.toNat - _ ≤ 1› hhs
  case vc6 =>
    rename_i hcell hgap
    refine ⟨Nat.le_refl _, hph, fun f => ⟨fun _ => ⟨by decide, ?_⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩⟩
    rw [hH f, ite_eq_left (.inr (by rw [hB1]; simpa using hcell))]
  case vc3 =>
    rename_i hcell hip hgap
    refine ⟨Nat.le_refl _, hph, fun f => ⟨fun h => absurd hst h, fun _ _ => ?_, fun _ h => absurd h (by decide)⟩⟩
    rw [hH f, ite_eq_right (by rw [hB1, hcell]; simp; omega), ite_eq_left hip]
  rename_i hrel _ hcell hnp hgap
  have hi2 := toNat_add_two hgap
  rw [hi2]
  refine ⟨by omega, by omega, fun f => ?_⟩
  rw [hH f, ite_eq_right (by rw [hB1, hcell]; simp; omega), ite_eq_right hnp]
  cases hx : hdrLine hd.abs (List.drop p.toNat (List.take _ (Slots.bytes s sl.toNat))) with
  | error c =>
    simp only [hx, Hd.Rel] at hrel ⊢
    exact ⟨fun _ => ⟨by omega, by rw [hrel.1]⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  | ok y =>
    simp only [hx, Hd.Rel] at hrel ⊢
    exact ⟨fun h => absurd (by rw [hrel.1]; rfl) h, fun _ h => absurd h (by simp [hdn]),
      fun _ _ => ⟨by omega, by rw [hrel.2]⟩⟩

set_option mp.autoSpec false in
/-- The header lines in `[p0, hb)` of `s`, up to the empty line, as `hdrs`. -/
mp def parseHeaders (s : &[UInt8; N]) (p0 hb : UInt64)
    requires p0.toNat ≤ hb.toNat ∧ hb.toNat ≤ s.len.toNat
    ensures Hd.Rel result (hdrs inCap Hdrs.none (((Slots.bytes s s.len.toNat).take hb.toNat).drop p0.toNat))
    : Hd := do
  let mut h := Hd.none
  let mut p := p0
  let mut done := false
  for _ in 0...1024 do
    if done || h.status != 0 || p > hb then break
    p := hdrStep (&s) p hb (&mut h) (&mut done)
  if !done && h.status == 0 then h.status := 400
  h

mp prove parseHeaders.spec := by
  intro s sl p0 hb
  vcgen [parseHeaders, Hd.none] invariants
  · fun d _ (p, h, dn, _) => p0.toNat ≤ p.toNat ∧ p.toNat ≤ hb.toNat ∧
      (h.status ≠ 0 → h.status.toNat ≠ 0 ∧
        hdrs inCap Hdrs.none (((Slots.bytes s sl.toNat).take hb.toNat).drop p0.toNat) = .error h.status.toNat) ∧
      (h.status = 0 → dn = true →
        hdrs inCap Hdrs.none (((Slots.bytes s sl.toNat).take hb.toNat).drop p0.toNat) = .ok h.abs) ∧
      (h.status = 0 → dn = false →
        hdrs inCap Hdrs.none (((Slots.bytes s sl.toNat).take hb.toNat).drop p0.toNat) =
          hdrs (1024 - d.length) h.abs (((Slots.bytes s sl.toNat).take hb.toNat).drop p.toNat))
  all_goals (try dsimp only at *)
  case vc1 =>
    rename_i hpre
    refine ⟨Nat.le_refl _, hpre.1.1, fun h => absurd rfl h, fun _ h => absurd h (by decide), fun _ _ => rfl⟩
  case vc2 =>
    rename_i hpre p h dn _ inv h1 h2
    simp only [decide_eq_true_eq] at h2
    have := inv.2.2.2.2 h2 h1
    simp only [List.length_range, Nat.sub_self] at this
    rw [this]; exact ⟨rfl, by decide⟩
  case vc3 =>
    rename_i hpre p h dn _ inv h1 h2
    simp only [decide_eq_true_eq] at h2
    rw [(inv.2.2.1 h2).2]; exact ⟨rfl, (inv.2.2.1 h2).1⟩
  case vc4 => contradiction
  case vc5 =>
    rename_i hpre p h dn _ inv h1 h2
    have hdn : dn = true := by simpa using h1
    by_cases hs : h.status = 0
    · rw [inv.2.2.2.1 hs hdn]; exact ⟨hs, rfl⟩
    · rw [(inv.2.2.1 hs).2]; exact ⟨rfl, (inv.2.2.1 hs).1⟩
  case vc6 | vc7 => simp at *
  case vc8 =>
    rename_i hpre pref cur suff hr p h dn _ inv h1 h2
    exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, fun _ h => absurd h (by simp [h1])⟩
  case vc9 =>
    rename_i hpre pref cur suff hr p h dn _ inv h1 h2
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not,
      UInt64.not_lt] at h2
    exact ⟨⟨UInt64.le_iff_toNat_le.mp h2.2, hpre.1.2, h2.1, by simpa using h1⟩, hpre.2⟩
  case vc11 =>
    rename_i hpre pref cur suff hr p h dn _ inv h1 h2
    refine ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, fun hs hd => ?_⟩
    exfalso
    simp only [hs, decide_true, Bool.not_true, Bool.false_or, decide_eq_false_iff_not, Bool.not_eq_false,
      decide_eq_true_eq] at h2
    rw [UInt64.lt_iff_toNat_lt] at h2
    have := inv.2.1
    omega
  case vc10 =>
    rename_i hpre pref cur suff hr p h dn _ inv h1 h2 p' dn' h' _ post
    obtain ⟨rfl, hlt⟩ := range_split hr
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not,
      UInt64.not_lt] at h2
    have hdn : dn = false := by simpa using h1
    have hT := inv.2.2.2.2 h2.1 hdn
    obtain ⟨hpp, hph, hpost⟩ := post
    have hf := hpost (1023 - pref.length)
    rw [show 1023 - pref.length + 1 = 1024 - pref.length by omega] at hf
    simp only [List.length_append, List.length_singleton]
    refine ⟨by have := inv.1; omega, hph, fun hs => ⟨(hf.1 hs).1, hT.trans (hf.1 hs).2⟩,
      fun hs hd => hT.trans (hf.2.1 hs hd), fun hs hd => ?_⟩
    rw [hT, (hf.2.2 hs hd).2, show 1024 - (pref.length + 1) = 1023 - pref.length by omega]

end

end Httpd
