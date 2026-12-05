module

public import Millipede.Meta.MpDef
public import Millipede.Format.Code
public import Examples.Httpd.Policy
public import Millipede.Meta.Cost
public import Examples.Httpd.CostLib
public import Millipede.Target.X64.Select
meta import Millipede.Meta.MpDef
meta import Millipede.Format.Code
meta import Examples.Httpd.Policy
meta import Millipede.Meta.Cost
meta import Examples.Httpd.CostLib

@[expose] public section

/-!
# Byte classes and searches over byte slices

HTTP is text whose parts are separated by delimiters, so its parsers spend most of their work
looking for the first byte of some class: the space that ends a method, the colon that ends a
header name, the first byte that is not a token character. This module gives one search for all of
them. A class `k : Cls` is one byte, or the token characters, the visible characters, the bytes of
a header value, the two whitespace bytes or the digits, as RFC 9110 defines them, and `inCls k c`
says whether the byte `c` is in it.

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

/-- A class of bytes that `scan` searches for. -/
inductive Cls where
  | byte (b : UInt8)
  | tchar
  | vchar
  | fchar
  | ows
  | digit
deriving Data

/-- Whether the byte `c` is in the class `k`. -/
def inCls (k : Cls) (c : UInt8) : Bool :=
  match k with
  | .byte b => c == b
  | .tchar => tchar c
  | .vchar => vchar c
  | .fchar => fchar c
  | .ows => ows c
  | .digit => digit c

/-- The class of one byte, as a search for it uses it. -/
theorem inCls_byte (b c : UInt8) : (inCls (.byte b) c == true) = (c == b) := by simp [inCls]

/-- The byte with upper-case ASCII letters folded to lower case. -/
def lower (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- The byte folded to lower case when `fold`, and unchanged otherwise. -/
def foldB (fold : Bool) (c : UInt8) : UInt8 := if fold then lower c else c

/-- The first index at or after `lo` whose byte satisfies `p`, or the length of the list when
there is none. -/
def firstFrom (B : List UInt8) (lo : Nat) (p : UInt8 → Bool) : Nat := lo + (B.drop lo).findIdx p

/-- The bytes of `B` in the window `[lo, hi)`. -/
abbrev win (B : List UInt8) (lo hi : Nat) : List UInt8 := (B.take hi).drop lo

/-! ## The classes, as code -/

/-- The token characters below 64, as the bits of a word. -/
def tcharLo : UInt64 := 0x03ff6cfa00000000

/-- The token characters from 64 to 127, each `c` as bit `c - 64` of a word. -/
def tcharHi : UInt64 := 0x57ffffffc7fffffe

/-- Whether `c` is a token character, as `tchar`. A byte below 128 is tested as one bit of
`tcharLo` or `tcharHi`, since a shift of a word takes its amount modulo 64, so the test costs a few
operations whatever the byte. -/
mp def inline isTchar (c : UInt8) : Bool :=
  let w := if c < 64 then tcharLo else tcharHi
  c < 128 && (w >>> c.toUInt64) &&& 1 == 1

/-- A fact about every byte, checked by evaluation on the 256 bytes. -/
theorem forall_byte {P : UInt8 → Prop} (h : ∀ n, n < 256 → P n.toUInt8) (c : UInt8) : P c := by
  simpa using h c.toNat c.toNat_lt

set_option maxRecDepth 8192 in
theorem isTchar_eq (c : UInt8) : (isTchar c).run = tchar c :=
  forall_byte (P := fun c => (isTchar c).run = tchar c) (by decide) c

set_option maxRecDepth 8192 in
/-- A field character is a tab or a byte from a space up, except 127. -/
theorem fchar_eq (c : UInt8) : (c == 9 || (32 ≤ c && c != 127)) = fchar c :=
  forall_byte (P := fun c => (c == 9 || (32 ≤ c && c != 127)) = fchar c) (by decide) c

set_option mp.autoSpec false in
/-- Whether `c` is in the class `k`, as `inCls`. -/
mp def inline clsHas (k : Cls) (c : UInt8) ensures result = inCls k c : Bool :=
  match k with
  | .byte b => c == b
  | .tchar => isTchar c
  | .vchar => '!' <= c && c <= '~'
  | .fchar => c == '\t' || (' ' <= c && c != 127)
  | .ows => c == ' ' || c == '\t'
  | .digit => '0' <= c && c <= '9'

mp prove clsHas.spec := by
  intro k c
  exact Spec.triple_of_run fun _ => by
    cases k <;> simp [clsHas, inCls, isTchar_eq, vchar, ← fchar_eq, ows, digit] <;> rfl

set_option mp.autoSpec false in
/-- The byte with upper-case letters folded to lower case, as `lower`. -/
mp def inline lowerB (c : UInt8) ensures result = lower c : UInt8 :=
  if 'A' <= c && c <= 'Z' then c +% 32 else c

mp prove lowerB.spec := by mp_auto [lower]

set_option mp.autoSpec false in
/-- The byte folded to lower case when `fold`, as `foldB`. -/
mp def inline foldBy (fold : Bool) (c : UInt8) ensures result = foldB fold c : UInt8 :=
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
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

set_option mp.autoSpec false in
/-- The first index in `[lo, hi)` whose byte is in the class `k` (when `want`) or not in it (when
not `want`), or `hi` when there is none. -/
mp def scan (s : &[UInt8; N]) (lo hi : UInt64) (k : Cls) (want : Bool)
    requires lo ≤ hi ∧ hi ≤ s.len
    ensures lo ≤ result ∧ result ≤ hi ∧
      firstFrom ((Slots.bytes s s.len).take hi) lo
        (fun c => inCls k c == want) = result : UInt64 := do
  for i in lo...<s.len do
    if i >= hi then return hi
    if clsHas k s[i.toUsize] == want then return i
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
variable (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32)
include hN hM

set_option mp.autoSpec false in
/-- Whether the bytes of `s` at `lo` are those of `p`, folded to lower case first when `fold`. -/
mp def eqAt (s : &[UInt8; N]) (lo : UInt64) (p : &[UInt8; M]) (fold : Bool)
    requires lo + p.len ≤ s.len
    ensures result = decide (((Slots.bytes s s.len).drop lo |>.take p.len).map
      (foldB fold) = Slots.bytes p p.len) : Bool := do
  for i in 0...<p.len do
    let c := foldBy fold s[(lo +% i.toUInt64).toUsize]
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

/-! ## The cost of a search

The static cost of a term charges each loop its full count, and `scan`'s loop runs over the whole
slice it is given, so the static cost of a call of `scan` is that of a search of the whole slice
whatever the bounds `lo` and `hi`. `scan.costWithin` bounds the steps of a run of `scan` by the
static cost of the same term with its loop's count `hi - lo + 2`, for every cost model, and
`scan.costFirst` by the count `r - lo + 2`, where `r` is the index the search returns, which is
`scan`'s cost contract. `scanAt costModel m` is the static cost of a search whose loop runs `m`
times, and `scanOv costModel m` is the cost summary that charges each search `scanAt costModel m`,
so a caller's bound charges its searches without reading `scan`'s term. Under `X64.costModel` a
search whose loop runs `m` times costs 211 steps and 1572 for each run, and a comparison of `M`
bytes costs 165 steps and 1435 for each byte, which the server's cost proofs cite as numbers.
-/

/-- `scan` searches at most the bytes from `lo` to `hi`: a run takes at most the steps that the
static cost charges the same term with its loop's count `hi - lo + 2`, for every cost model. -/
theorem scan.costWithin (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle)
    (want : Bool) (k : Cls) (hi lo : UInt64) (rest : Env [Ty.usize, (⟨UInt8⟩ : Ty).view N]) (w : World)
    (h : lo.toNat ≤ hi.toNat) :
    ((scan.exp N hN).exec oracle .nil costModel .nil .copy (.cons want (.cons k (.cons hi (.cons lo rest)))) w).steps ≤
      ((scan.exp N hN).withCount (hi.toNat - lo.toNat + 2)).cost costModel .nil .copy := by
  delta scan.exp
  simp only [Exp.withCount]
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ _
    (fun i (st : Ty.unit.carrier × (Ty.tup [.bool, .u64]).carrier) => st.2.1 = false → i ≤ hi.toNat - lo.toNat) ?_ ?_ ?_
  · simp [Exp.denote]
  · intro i st w hP hc
    obtain ⟨u, d, r, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      by_cases ht : hi ≤ UInt64.ofNat i + lo
      · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, ht, Place.set]
      · intro _
        rw [UInt64.le_iff_toNat_le, Nat.not_le, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (a := i) (by have := hi.toNat_lt; omega),
          Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)] at ht
        omega
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
  · intro i st w hP hm
    obtain ⟨u, d, r, uu⟩ := st
    cases d
    · simp at hP; omega
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote]

/-- `scan` stops at its result: a run takes at most the steps that the static cost charges the same
term with its loop's count `r - lo + 2`, where `r` is the first index from `lo` whose byte is in
the class, or `hi`. -/
theorem scan.costFirst (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle)
    (want : Bool) (k : Cls) (hi lo sl : UInt64) (s : Slots UInt8 N) (w : World)
    (h : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ sl.toNat) :
    ((scan.exp N hN).exec oracle .nil costModel .nil .copy
        (.cons want (.cons k (.cons hi (.cons lo (.cons sl (.cons s .nil)))))) w).steps ≤
      ((scan.exp N hN).withCount (firstFrom ((Format.Slots.bytes s sl.toNat).take hi.toNat)
        lo.toNat (fun c => inCls k c == want) - lo.toNat + 2)).cost costModel .nil .copy := by
  delta scan.exp
  simp only [Exp.withCount]
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ _
    (fun i (st : Ty.unit.carrier × (Ty.tup [.bool, .u64]).carrier) => st.2.1 = false →
      lo.toNat + i ≤ firstFrom ((Format.Slots.bytes s sl.toNat).take hi.toNat) lo.toNat
        (fun c => inCls k c == want)) ?_ ?_ ?_
  · intro _; exact le_firstFrom _ _ _
  · intro i st w hP hc
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      by_cases ht : hi ≤ UInt64.ofNat i + lo
      · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, ht, Place.set]
      · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, ht, Place.set]
        have hff := firstFrom_le (B := (Format.Slots.bytes s sl.toNat).take hi.toNat)
          (lo := lo.toNat) (p := fun c => inCls k c == want) (by simp; omega)
        simp only [List.length_take, Format.Slots.bytes_length] at hff
        have hlt : lo.toNat + i < hi.toNat := by
          rw [UInt64.le_iff_toNat_le, Nat.not_le, UInt64.toNat_add, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (a := i) (by have := hi.toNat_lt; omega),
            Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)] at ht
          omega
        have hidx : (UInt64.ofNat i + lo).toNat = lo.toNat + i :=
          idx_toNat (d := i) (hi := hi) (by omega)
        simp only [Atom.denote, Env.get, clsHas.exp_denote, Place.get, clsHas.post, hidx]
        cases hm : (inCls k ((s.cell (lo.toNat + i)).getD default) == want)
        · intro _
          refine Nat.lt_of_le_of_ne hP fun he => ?_
          have hlen : firstFrom ((Format.Slots.bytes s sl.toNat).take hi.toNat) lo.toNat
              (fun c => inCls k c == want) < ((Format.Slots.bytes s sl.toNat).take hi.toNat).length := by
            rw [← he]; simp only [List.length_take, Format.Slots.bytes_length, Nat.add_eq]; omega
          have := firstFrom_at hlen
          rw [← he] at this; simp only [Nat.add_eq] at this
          rw [List.getElem?_take_of_lt hlt, bytes_get (by omega)] at this
          rw [show (default : UInt8) = 0 from rfl] at hm
          rw [hm] at this; exact absurd this (by simp)
        · simp
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
  · intro i st w hP hm
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp at hP; omega
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote]

/-- `scan`'s cost contract: a run searches the bytes from `lo` up to its result. -/
mp cost scan ≤ ((scan.exp N hN).withCount (result.1.toNat - lo.toNat + 2)).cost costModel .nil .copy := by
  intro N hN costModel oracle w s sl lo hi k want h
  have hp := scan.post N hN s sl lo hi k want (by simpa [scan.req] using h)
  simp only [scan.exp_denote]
  rw [← hp.2.2]
  exact scan.costFirst N hN costModel oracle want k hi lo sl s w (by simp [scan.req] at h; omega)

/-- The static cost of a search whose loop runs `m` times, which does not depend on the
capacity of the slice. -/
def scanAt (costModel : CostModel) (m : Nat) : Nat := ((scan.exp 0 (by decide)).withCount m).cost costModel .nil .copy

theorem scanAt_eq (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (m : Nat) :
    ((scan.exp N hN).withCount m).cost costModel .nil .copy = scanAt costModel m := (rfl)

theorem scanAt_mono (costModel : CostModel) {a b : Nat} (h : a ≤ b) : scanAt costModel a ≤ scanAt costModel b :=
  Exp.withCount_cost_mono costModel h .copy _

/-- A search charged as one whose loop runs `m` times. -/
abbrev scanOv (costModel : CostModel) (m : Nat) : CostSummary := ovAt "Httpd.scan" (scanAt costModel m)

/-- The steps of a search from `lo` to `hi` are at most those of one whose loop runs
`hi - lo + 2` times. -/
theorem scan_steps_le (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle) (hb : Hb)
    (want : Bool) (k : Cls) (hi lo sl : UInt64) (s : Slots UInt8 N) (w : World) {m : Nat}
    (h : lo.toNat ≤ hi.toNat) (hm : hi.toNat - lo.toNat + 2 ≤ m) (hhb : hb = .copy) :
    ((scan.exp N hN).exec oracle .nil costModel .nil hb
        (.cons want (.cons k (.cons hi (.cons lo (.cons sl (.cons s .nil)))))) w).steps ≤
      scanAt costModel m := by
  subst hhb
  exact Nat.le_trans (scan.costWithin N hN costModel oracle want k hi lo _ w h)
    (by rw [scanAt_eq]; exact scanAt_mono costModel hm)

/-- The cost of a search grows by the same amount with each byte. -/
theorem scanAt_lin' (costModel : CostModel) (m : Nat) : scanAt costModel m + m * scanAt costModel 0 = scanAt costModel 0 + m * scanAt costModel 1 := by
  delta scanAt scan.exp
  simp only [Exp.withCount, Exp.cost, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_add]
  omega
theorem scanAt_lin (costModel : CostModel) (m : Nat) : scanAt costModel m = scanAt costModel 0 + m * (scanAt costModel 1 - scanAt costModel 0) := by
  have := scanAt_lin' costModel m
  have := scanAt_mono costModel (Nat.zero_le 1)
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left m this
  omega

/-- `eqAt` makes no search. -/
theorem eqAt_mentions (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) :
    (eqAt.exp N hN M hM).mentions siteBase "Httpd.scan" = false := (rfl)

/-- `eqAt` costs its static cost whatever a search is charged. -/
@[simp] theorem eqAt_costSum (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) (costModel : CostModel)
    (c : Nat) (hb : Hb) :
    (eqAt.exp N hN M hM).costSum costModel .nil (ovAt "Httpd.scan" c) hb = (eqAt.exp N hN M hM).cost costModel .nil hb :=
  Exp.costSum_at_of_mentions _ _ _ _ _ _ (eqAt_mentions N hN M hM)


/-- The static cost of a search is that of one whose loop runs once for each byte of the slice. -/
theorem scan_cost (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) :
    (scan.exp N hN).cost costModel .nil .copy = scanAt costModel N := (rfl)

/-- Under `X64.costModel` a search whose loop runs `m` times costs 211 steps and 1572 for each run.
-/
theorem scanAt_x64 (m : Nat) : scanAt X64.costModel m = 211 + 1572 * m := by
  have h0 : scanAt X64.costModel 0 = 211 := by decide
  have h1 : scanAt X64.costModel 1 = 1783 := by decide
  rw [scanAt_lin, h0, h1, Nat.mul_comm]

/-- The static cost of a comparison whose loop runs `m` times, which does not depend on the
capacities of the two slices. -/
def eqAtAt (costModel : CostModel) (m : Nat) : Nat :=
  ((eqAt.exp 0 (by decide) 0 (by decide)).withCount m).cost costModel .nil .copy

/-- The static cost of a comparison of `M` bytes is that of one whose loop runs `M` times. -/
theorem eqAtAt_eq (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) (costModel : CostModel) :
    (eqAt.exp N hN M hM).cost costModel .nil .copy = eqAtAt costModel M := (rfl)

/-- The cost of a comparison grows by the same amount with each byte. -/
theorem eqAtAt_lin (costModel : CostModel) (m : Nat) : eqAtAt costModel m + m * eqAtAt costModel 0 = eqAtAt costModel 0 + m * eqAtAt costModel 1 := by
  delta eqAtAt eqAt.exp
  simp only [Exp.withCount, Exp.cost, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_add]
  omega

/-- Under `X64.costModel` a comparison of `M` bytes has the static cost of 165 steps and 1435 for
each byte. -/
theorem eqAt_cost_x64 (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) :
    (eqAt.exp N hN M hM).cost X64.costModel .nil .copy = 165 + 1435 * M := by
  have h0 : eqAtAt X64.costModel 0 = 165 := by decide
  have h1 : eqAtAt X64.costModel 1 = 1600 := by decide
  have := eqAtAt_lin X64.costModel M
  rw [h0, h1] at this
  rw [eqAtAt_eq]
  omega

/-- `lowerB` makes no call. -/
theorem lowerB_mentions (base : String → String) (n : String) : lowerB.exp.mentions base n = false := (rfl)

end Httpd
