import Millipede.Meta.MpDef
import Millipede.Format.Code
import Examples.Httpd.Policy

/-!
# Byte classes and searches over byte slices

HTTP is text whose parts are separated by delimiters, so its parsers spend most of their work
looking for the first byte of some class: the space that ends a method, the colon that ends a
header name, the first byte that is not a token character. This module gives one search for all of
them. A class is named by a word `k`, and `inCls k c` says whether the byte `c` is in it. A word
below 256 is the class of that one byte, and the words from 256 to 260 name the token characters,
the visible characters, the bytes of a header value, the two whitespace bytes and the digits,
as RFC 9110 defines them.

`scan s lo hi k want` returns the first index in `[lo, hi)` whose byte is in class `k` when `want`
is true, or not in it when `want` is false, and `hi` when there is none. Its contract states the
result with `firstFrom`, the same search on the list of the slice's bytes, so every parser built
on it is proved against a specification on byte lists. `eqAt` compares the bytes at a position
with a constant, folding upper-case letters to lower case when asked, and its contract is a list
equation too. All functions are generic over the capacity of the slice.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-! ## The classes, as specifications -/

/-- The bytes of an ASCII string. -/
def bs (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8

/-- A letter or a digit. -/
def alnum (c : UInt8) : Bool := (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

/-- A token character of RFC 9110: a letter, a digit or one of ``!#$%&'*+-.^_`|~``. -/
def tchar (c : UInt8) : Bool := alnum c || (bs "!#$%&'*+-.^_`|~").contains c

/-- A visible character, which is any byte from `!` to `~`. -/
def vchar (c : UInt8) : Bool := 33 ≤ c && c ≤ 126

/-- A byte that may appear in a header value: a tab, a space, a visible character, or a byte of
128 or more. -/
def fchar (c : UInt8) : Bool := c = 9 || (32 ≤ c && c ≤ 126) || 128 ≤ c

/-- Optional whitespace: a space or a tab. -/
def ows (c : UInt8) : Bool := c = 32 || c = 9

/-- A decimal digit. -/
def digit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- The class named by the word `k`: below 256 the byte `k` alone, then the token characters,
the visible characters, the bytes of a header value, whitespace and digits. -/
def inCls (k : UInt64) (c : UInt8) : Bool :=
  if k < 256 then c.toUInt64 = k
  else if k = 256 then tchar c
  else if k = 257 then vchar c
  else if k = 258 then fchar c
  else if k = 259 then ows c
  else if k = 260 then digit c
  else false

/-- The byte with upper-case ASCII letters folded to lower case. -/
def lower (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- The byte folded to lower case when `fold`, and unchanged otherwise. -/
def foldB (fold : Bool) (c : UInt8) : UInt8 := if fold then lower c else c

/-- The first index at or after `lo` whose byte satisfies `p`, or the length of the list when
there is none. -/
def firstFrom (B : List UInt8) (lo : Nat) (p : UInt8 → Bool) : Nat := lo + (B.drop lo).findIdx p

/-! ## The classes, as code -/

/-- Whether `c` is a token character, as `tchar`. -/
mp def isTchar (c : UInt8) : Bool :=
  (48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122) ||
  c == 33 || (35 <= c && c <= 39) || c == 42 || c == 43 || c == 45 || c == 46 ||
  c == 94 || c == 95 || c == 96 || c == 124 || c == 126

/-- A fact about every byte, checked by evaluation on the 256 bytes. -/
theorem forall_byte {P : UInt8 → Prop} (h : ∀ n, n < 256 → P n.toUInt8) (c : UInt8) : P c := by
  simpa using h c.toNat c.toNat_lt

set_option maxRecDepth 8192 in
theorem isTchar_eq (c : UInt8) : (isTchar c).run = tchar c :=
  forall_byte (P := fun c => (isTchar c).run = tchar c) (by decide) c

set_option mp.autoSpec false in
/-- Whether `c` is in the class `k`, as `inCls`. -/
mp def clsHas (k : UInt64) (c : UInt8) ensures result = inCls k c : Bool :=
  if k < 256 then c.toUInt64 == k
  else if k == 256 then isTchar c
  else if k == 257 then 33 <= c && c <= 126
  else if k == 258 then c == 9 || (32 <= c && c <= 126) || 128 <= c
  else if k == 259 then c == 32 || c == 9
  else if k == 260 then 48 <= c && c <= 57
  else false

theorem clsHas_eq (k : UInt64) (c : UInt8) : (clsHas k c).run = inCls k c := by
  unfold clsHas inCls
  by_cases h0 : k < 256
  · simp [h0]
  by_cases h1 : k = 256
  · simp [h1, isTchar_eq]
  by_cases h2 : k = 257
  · simp [h2, vchar]
  by_cases h3 : k = 258
  · simp [h3, fchar]
  by_cases h4 : k = 259
  · simp [h4, ows]
  by_cases h5 : k = 260
  · simp [h5, digit]
  simp [h0, h1, h2, h3, h4, h5]

mp prove clsHas.spec := by
  intro k c; exact Spec.triple_of_run fun _ => clsHas_eq k c

set_option mp.autoSpec false in
/-- The byte with upper-case letters folded to lower case, as `lower`. -/
mp def lowerB (c : UInt8) ensures result = lower c : UInt8 :=
  if 65 <= c && c <= 90 then c + 32 else c

mp prove lowerB.spec := by mp_auto [lower]

set_option mp.autoSpec false in
/-- The byte folded to lower case when `fold`, as `foldB`. -/
mp def foldBy (fold : Bool) (c : UInt8) ensures result = foldB fold c : UInt8 :=
  if fold then lowerB c else c

mp prove foldBy.spec := by
  intro fold c; vcgen [foldBy] <;> simp_all [foldB]

/-! ## The search, and the facts its proof uses -/

/-- `firstFrom` is `d` when every byte in `[lo, d)` fails `p` and the byte at `d`, if there is
one, satisfies it. -/
theorem firstFrom_eq {B : List UInt8} {lo d : Nat} {p : UInt8 → Bool} (h1 : lo ≤ d)
    (h2 : d ≤ B.length) (hb : ∀ k, lo ≤ k → k < d → p (B[k]?.getD 0) = false)
    (hf : d < B.length → p (B[d]?.getD 0) = true) : firstFrom B lo p = d := by
  unfold firstFrom
  by_cases h : d < B.length
  · have : (B.drop lo).findIdx p = d - lo := by
      rw [List.findIdx_eq (by simp; omega)]
      refine ⟨by simpa [show lo + (d - lo) = d by omega, List.getElem?_eq_getElem h] using hf h,
        fun j hj => ?_⟩
      have := hb (lo + j) (by omega) (by omega)
      simpa [List.getElem?_eq_getElem (show lo + j < B.length by omega)] using this
    omega
  · have : (B.drop lo).findIdx p = B.length - lo := by
      rw [List.findIdx_eq_length.mpr]; · simp
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_drop] at hj
      have := hb (lo + j) (by omega) (by omega)
      simpa [List.getElem?_eq_getElem (show lo + j < B.length by omega)] using this
    omega

/-- The search stops at the end of the list. -/
theorem firstFrom_le {B : List UInt8} {lo : Nat} {p : UInt8 → Bool} (h : lo ≤ B.length) :
    firstFrom B lo p ≤ B.length := by
  have := List.findIdx_le_length (xs := B.drop lo) (p := p)
  simp [firstFrom] at this ⊢; omega

/-- The search starts at `lo`. -/
theorem le_firstFrom (B : List UInt8) (lo : Nat) (p : UInt8 → Bool) : lo ≤ firstFrom B lo p := by
  simp [firstFrom]

/-- Below the result of the search, no byte satisfies `p`. -/
theorem firstFrom_before {B : List UInt8} {lo k : Nat} {p : UInt8 → Bool} (h1 : lo ≤ k)
    (h2 : k < firstFrom B lo p) : p (B[k]?.getD 0) = false := by
  unfold firstFrom at h2
  have := List.not_of_lt_findIdx (xs := B.drop lo) (p := p) (i := k - lo) (by omega)
  have hk : k < B.length := by
    have := List.findIdx_le_length (xs := B.drop lo) (p := p); simp at this; omega
  simpa [List.getElem?_eq_getElem hk, show lo + (k - lo) = k by omega] using this

/-- At the result of the search, when it is inside the list, the byte satisfies `p`. -/
theorem firstFrom_at {B : List UInt8} {lo : Nat} {p : UInt8 → Bool} (h : firstFrom B lo p < B.length) :
    p (B[firstFrom B lo p]?.getD 0) = true := by
  unfold firstFrom at h ⊢
  have hl : (B.drop lo).findIdx p < (B.drop lo).length := by simp; omega
  have := List.findIdx_getElem (w := hl)
  simpa [List.getElem?_eq_getElem h] using this

/-- Byte `k` of a slice's bytes, below the length, is its cell. -/
theorem bytes_get {N : Nat} {s : Slots UInt8 N} {len k : Nat} (h : k < len) :
    (Slots.bytes s len)[k]?.getD 0 = (s.cell k).getD 0 := by
  simp [Slots.bytes, h]

/-- A counter of a loop that starts at `lo`, as a number, while it stays at most `hi`. -/
theorem idx_toNat {d : Nat} {lo hi : UInt64} (h : lo.toNat + d ≤ hi.toNat) :
    (UInt64.ofNat d + lo).toNat = lo.toNat + d := by
  have : hi.toNat < 2 ^ 64 := hi.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show d < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem idx_lt {d : Nat} {lo hi x : UInt64} (h : lo.toNat + d ≤ hi.toNat) :
    UInt64.ofNat d + lo < x ↔ lo.toNat + d < x.toNat := by
  rw [UInt64.lt_iff_toNat_lt, idx_toNat (d := d) h]

theorem idx_ge {d : Nat} {lo hi x : UInt64} (h : lo.toNat + d ≤ hi.toNat) :
    x ≤ UInt64.ofNat d + lo ↔ x.toNat ≤ lo.toNat + d := by
  rw [UInt64.le_iff_toNat_le, idx_toNat (d := d) h]

/-- The search on the first `hi` bytes of a slice, from the facts a loop over its cells
establishes: the cells in `[lo, m)` fail `p` and cell `m`, when below `hi`, satisfies it. -/
theorem firstFrom_cells {N : Nat} {s : Slots UInt8 N} {sl hi lo m : Nat} {p : UInt8 → Bool}
    (hlo : lo ≤ m) (hm : m ≤ hi) (hhi : hi ≤ sl)
    (hb : ∀ j, lo ≤ j → j < m → p ((s.cell j).getD 0) = false)
    (hf : m < hi → p ((s.cell m).getD 0) = true) :
    firstFrom ((Slots.bytes s sl).take hi) lo p = m := by
  have hget : ∀ j, j < hi → ((Slots.bytes s sl).take hi)[j]?.getD 0 = (s.cell j).getD 0 := by
    intro j hj; rw [List.getElem?_take_of_lt hj, bytes_get (by omega)]
  refine firstFrom_eq hlo (by simp; omega) (fun j h1 h2 => ?_) (fun h => ?_)
  · rw [hget j (by omega)]; exact hb j h1 h2
  · rw [hget m (by simp at h; omega)]; exact hf (by simp at h; omega)

section
variable (N : Nat) (hN : N < 2 ^ 64)
include hN

set_option mp.autoSpec false in
/-- The first index in `[lo, hi)` whose byte is in the class `k` (when `want`) or not in it (when
not `want`), or `hi` when there is none. -/
mp def scan (s : &[UInt8; N]) (lo hi k : UInt64) (want : Bool)
    requires lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
    ensures lo.toNat ≤ result.toNat ∧ result.toNat ≤ hi.toNat ∧
      firstFrom ((Slots.bytes s s.len.toNat).take hi.toNat) lo.toNat
        (fun c => inCls k c == want) = result.toNat : UInt64 := do
  for i in lo...s.len do
    if i >= hi then return hi
    if clsHas k s[i]! == want then return i
  return hi

mp prove scan.spec := by
  intro s sl lo hi k want
  vcgen [scan] invariants
  · fun done _ st => (st.2.1 = false → (lo.toNat + done.length ≤ hi.toNat ∨ done.length = N) ∧
        ∀ j, j < done.length → lo.toNat + j < hi.toNat →
          (inCls k ((s.cell (lo.toNat + j)).getD 0) == want) = false) ∧
      (st.2.1 = true → st.2.2.1.toNat =
        firstFrom ((Slots.bytes s sl.toNat).take hi.toNat) lo.toNat (fun c => inCls k c == want))
  all_goals (try obtain ⟨rfl, hlt⟩ := range_split ‹List.range _ = _ ++ _ :: _›)
  all_goals simp only [List.length_append, List.length_cons, List.length_nil, List.length_range] at *
  case vc1 => simp; omega
  case vc2 =>
    rename_i hpre _ _ _ _ hfl ih
    have h := ih.2 hfl
    have := le_firstFrom ((Slots.bytes s sl.toNat).take hi.toNat) lo.toNat (fun c => inCls k c == want)
    have := firstFrom_le (B := (Slots.bytes s sl.toNat).take hi.toNat) (lo := lo.toNat)
      (p := fun c => inCls k c == want) (by simp; omega)
    simp only [List.length_take, Slots.bytes_length] at this
    exact ⟨by omega, by omega, h.symm⟩
  case vc3 =>
    rename_i hpre _ _ _ _ hfl ih
    obtain ⟨-, hb⟩ := ih.1 (by simpa using hfl)
    exact ⟨hpre.1.1, Nat.le_refl _, (firstFrom_cells hpre.1.1 (Nat.le_refl _) hpre.1.2 (fun j h1 h2 => by
      have := hb (j - lo.toNat) (by omega) (by omega)
      rwa [show lo.toNat + (j - lo.toNat) = j by omega] at this) (by omega))⟩
  case vc4 =>
    rename_i hpre _ _ _ _ _ _ ih _ hc hge
    have hle := (ih.1 hc.1).1.resolve_right (by omega)
    rw [idx_ge hle] at hge
    refine ⟨by simp, fun _ => (firstFrom_cells hpre.1.1 (Nat.le_refl _) hpre.1.2 (fun j h1 h2 => ?_)
      (by omega)).symm⟩
    have := (ih.1 hc.1).2 (j - lo.toNat) (by omega) (by omega)
    rwa [show lo.toNat + (j - lo.toNat) = j by omega] at this
  case vc5 =>
    rename_i hpre pref _ _ _ _ _ ih hx _ hc hge hcls
    have hle := (ih.1 hc.1).1.resolve_right (by omega)
    rw [idx_ge hle] at hge
    rw [idx_toNat hle] at hcls ⊢
    refine ⟨by simp, fun _ => (firstFrom_cells (m := lo.toNat + pref.length) (p := fun c => inCls k c == want) (by omega) (by omega)
      hpre.1.2 (fun j h1 h2 => ?_) (fun _ => beq_iff_eq.mpr (hcls.symm.trans hx))).symm⟩
    have := (ih.1 hc.1).2 (j - lo.toNat) (by omega) (by omega)
    rwa [show lo.toNat + (j - lo.toNat) = j by omega] at this
  case vc6 =>
    rename_i hpre pref _ _ _ _ _ ih hx _ hc hge hcls
    have hle := (ih.1 hc.1).1.resolve_right (by omega)
    rw [idx_ge hle] at hge
    rw [idx_toNat hle] at hcls
    refine ⟨fun hf => ⟨.inl (by omega), fun j hj hjh => ?_⟩, fun hf => absurd hc.1 (by simp [hf])⟩
    by_cases e : j = pref.length
    · subst e; simp only [beq_eq_false_iff_ne, ne_eq]; exact hcls ▸ hx
    · exact (ih.1 hf).2 j (by omega) hjh
  case vc7 =>
    rename_i hpre _ _ _ _ _ _ ih _ hc
    refine ⟨fun hf => ⟨.inr trivial, fun j hj hjh => ?_⟩, ih.2⟩
    have hle := (ih.1 hf).1.resolve_right (by omega)
    rw [idx_lt (hi := hi) hle] at hc
    have : ¬ lo.toNat + _ < sl.toNat := fun h => hc ⟨hf, h⟩
    exact (ih.1 hf).2 j (by omega) hjh

end

/-- Whether the bytes of `B` at `lo` are `P`, folded to lower case first when `fold`. -/
theorem window_eq_iff {N M : Nat} {s : Slots UInt8 N} {p : Slots UInt8 M} {sl lo n : Nat} {f : UInt8 → UInt8}
    (h : lo + n ≤ sl) :
    ((Slots.bytes s sl).drop lo |>.take n).map f = Slots.bytes p n ↔
      ∀ j < n, f ((s.cell (lo + j)).getD 0) = (p.cell j).getD 0 := by
  constructor
  · intro he j hj
    have := congrArg (·[j]?) he
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop] at this
    simp [Slots.bytes, hj, show lo + j < sl by omega] at this
    exact this
  · intro hall
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_map, List.length_take, List.length_drop, Slots.bytes_length] at h1
    simp [Slots.bytes, hall j (by omega)]

section
variable (N : Nat) (hN : N < 2 ^ 64) (M : Nat) (hM : M < 2 ^ 64)
include hN hM

set_option mp.autoSpec false in
/-- Whether the bytes of `s` at `lo` are those of `p`, folded to lower case first when `fold`. -/
mp def eqAt (s : &[UInt8; N]) (lo : UInt64) (p : &[UInt8; M]) (fold : Bool)
    requires lo.toNat + p.len.toNat ≤ s.len.toNat
    ensures result = decide (((Slots.bytes s s.len.toNat).drop lo.toNat |>.take p.len.toNat).map
      (foldB fold) = Slots.bytes p p.len.toNat) : Bool := do
  for i in 0...p.len do
    let c := foldBy fold s[lo + i]!
    if c != p[i] then return false
  return true

mp prove eqAt.spec := by
  intro s sl lo p pl fold
  vcgen [eqAt] invariants
  · fun done _ st => (st.2.1 = false → ∀ j, j < done.length → j < pl.toNat →
        foldB fold ((s.cell (lo.toNat + j)).getD 0) = (p.cell j).getD 0) ∧
      (st.2.1 = true → st.2.2.1 = false ∧ ¬ ∀ j, j < pl.toNat →
        foldB fold ((s.cell (lo.toNat + j)).getD 0) = (p.cell j).getD 0)
  all_goals (try obtain ⟨rfl, hlt⟩ := range_split ‹List.range _ = _ ++ _ :: _›)
  all_goals simp only [List.length_append, List.length_cons, List.length_nil, List.length_range] at *
  case vc1 => simp
  case vc2 =>
    rename_i hpre _ _ _ _ hfl ih
    obtain ⟨rfl, hne⟩ := ih.2 hfl
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    rwa [window_eq_iff hpre.1]
  case vc3 =>
    rename_i hpre _ _ _ _ hfl ih
    simp only [Bool.true_eq, decide_eq_true_eq]
    rw [window_eq_iff hpre.1]
    exact fun j hj => (ih.1 (by simpa using hfl)) j (by omega) hj
  case vc4 =>
    rename_i hpre pref _ _ _ _ _ ih _ hc hx heq
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    have hi : (lo + UInt64.ofNat pref.length).toNat = lo.toNat + pref.length := by
      rw [UInt64.add_comm]; exact idx_toNat (hi := sl) (by omega)
    rw [hi] at hx
    rw [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)] at heq
    refine ⟨fun hf j hj hjp => ?_, fun hf => absurd hc.1 (by simp [hf])⟩
    by_cases e : j = pref.length
    · subst e; exact hx.symm.trans heq
    · exact (ih.1 hf) j (by omega) hjp
  case vc5 =>
    rename_i hpre pref _ _ _ _ _ ih _ hc hx hne
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    have hi : (lo + UInt64.ofNat pref.length).toNat = lo.toNat + pref.length := by
      rw [UInt64.add_comm]; exact idx_toNat (hi := sl) (by omega)
    rw [hi] at hx
    rw [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)] at hne
    exact ⟨by simp, fun _ => ⟨trivial, fun h => hne (hx.trans (h _ hc.2))⟩⟩
  case vc6 =>
    rename_i hpre pref _ _ _ _ _ ih _ hc
    refine ⟨fun hf j hj hjp => ?_, ih.2⟩
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    have : ¬ pref.length < pl.toNat := fun h => hc ⟨hf, h⟩
    exact (ih.1 hf) j (by omega) hjp

end

end Httpd
