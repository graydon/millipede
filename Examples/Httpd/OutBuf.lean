module

public import Millipede.Meta.MpDef
public import Millipede.Format.Code
public import Examples.Httpd.Policy
meta import Millipede.Meta.MpDef
meta import Millipede.Format.Code

@[expose] public section

/-!
# A bounded output buffer that survives short writes

`OutBuf cap` holds the bytes of a response before they are written. Its array has `cap` bytes,
of which the first `len` are the content and the first `pos` of those have been written, so the
bytes still to write are those from `pos` to `len`. The invariant `OutBuf.Inv` is
`pos ≤ len ≤ cap`.

A response is built with `clear`, `push` and `append`, whose contracts say how the content grows,
`OutBuf.content`, or with `put1`, `put` and `putArr`, which do the same when the bytes fit and
nothing otherwise, so that a caller need not prove that they fit. `flush` makes one `write` of
the bytes still to write and moves `pos` by the count the kernel returns, so a short write leaves
the rest for the next call. A count of 0, or one above the bytes offered, is an error, after which
`flush` returns false and changes nothing. The module is generic over the capacity.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-- `write(fd, buf, len)` from a byte slice. -/
mp extern "write" obWrite (fd : UInt64) (buf : &[U8]) : UInt64

/-- An output buffer of `cap` bytes: the content is the first `len`, and the first `pos` of them
have been written. -/
structure OutBuf (cap : Nat) where
  bytes : Arr UInt8 cap
  len : UInt64
  pos : UInt64
deriving Data

/-- The content of an output buffer. -/
def OutBuf.content {cap : Nat} (o : OutBuf cap) : List UInt8 := o.bytes.toList.take o.len.toNat

/-- The bytes still to write. -/
def OutBuf.pending {cap : Nat} (o : OutBuf cap) : List UInt8 := o.content.drop o.pos.toNat

/-- `pos ≤ len ≤ cap`. -/
@[mp_auto] def OutBuf.Inv {cap : Nat} (o : OutBuf cap) : Prop := o.pos.toNat ≤ o.len.toNat ∧ o.len.toNat ≤ cap

/-- Element `j` of an array after `l` was written at `lo`. -/
theorem vget_vwrite {n : Nat} (v : Vector UInt8 n) (lo : Nat) (l : List UInt8) {j : Nat} (hj : j < n) :
    vget (vwrite v lo l) j 0 = if lo ≤ j ∧ j < lo + l.length then l[j - lo]?.getD 0 else vget v j 0 := by
  induction l generalizing v lo with
  | nil => simp [vwrite]; omega
  | cons x xs ih =>
    simp only [vwrite, ih, List.length_cons]
    by_cases h1 : lo + 1 ≤ j ∧ j < lo + 1 + xs.length
    · simp only [h1, and_self, ↓reduceIte, show lo ≤ j ∧ j < lo + (xs.length + 1) from by omega]
      simp [show j - lo = (j - (lo + 1)) + 1 by omega]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j = lo
      · subst h2; simp [vget, vset, hj]
      · rw [vget_vset_ne _ _ _ _ _ (Ne.symm h2)]
        simp only [show ¬(lo ≤ j ∧ j < lo + (xs.length + 1)) from by omega, ↓reduceIte]

/-- The first `lo + l.length` elements after writing `l` at `lo ≤ n - l.length`: the first `lo`
elements, then `l`. -/
theorem take_vwrite {n : Nat} (v : Vector UInt8 n) (lo : Nat) (l : List UInt8) (h : lo + l.length ≤ n) :
    (vwrite v lo l).toList.take (lo + l.length) = v.toList.take lo ++ l := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_take, Vector.length_toList] at h1
  have hg := vget_vwrite v lo l (j := j) (by omega)
  simp only [vget, show j < n by omega, ↓reduceDIte] at hg
  simp only [List.getElem_take, Vector.getElem_toList, hg]
  by_cases hj : j < lo
  · simp only [show ¬(lo ≤ j ∧ j < lo + l.length) from by omega, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega)]; simp
  · simp only [show lo ≤ j ∧ j < lo + l.length from by omega, and_self, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp [show j - lo < l.length by omega, show min lo n = lo by omega]

/-- Writing one more element after a written list. -/
theorem vwrite_snoc {n : Nat} (v : Vector UInt8 n) (lo : Nat) (l : List UInt8) (x : UInt8) :
    vwrite v lo (l ++ [x]) = vset (vwrite v lo l) (lo + l.length) x := by
  induction l generalizing v lo with
  | nil => simp [vwrite]
  | cons y ys ih => simp [vwrite, ih, Nat.add_assoc, Nat.add_comm 1]

/-- The first `d + 1` bytes of a slice, from the first `d`. -/
theorem bytes_take_succ {M : Nat} (src : Slots UInt8 M) (sl d : Nat) (h : d < sl) :
    (Slots.bytes src sl).take (d + 1) = (Slots.bytes src sl).take d ++ [(src.cell d).getD 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
  simp [Slots.bytes]

section
variable (cap : Nat) (hcap : cap < 2 ^ 32)
include hcap

set_option mp.autoSpec false in
/-- An empty buffer. -/
mp def OutBuf.new ensures OutBuf.Inv result ∧ OutBuf.content result = [] : OutBuf cap :=
  { bytes := Vector.replicate cap 0, len := 0, pos := 0 }

mp prove OutBuf.new.spec := by mp_auto [OutBuf.Inv, OutBuf.content]

set_option mp.autoSpec false in
/-- Forget the content. -/
mp def inline OutBuf.clear (o : &mut OutBuf cap)
    ensures OutBuf.Inv o' ∧ OutBuf.content o' = [] ∧ o'.pos = 0 : Unit := do
  o.len := 0
  o.pos := 0

mp prove OutBuf.clear.spec := by mp_auto [OutBuf.Inv, OutBuf.content]

set_option mp.autoSpec false in
/-- Append one byte. -/
mp def OutBuf.push (o : &mut OutBuf cap) (b : UInt8) requires OutBuf.Inv o ∧ o.len < cap
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos ∧ o'.len = o.len + 1 ∧
      OutBuf.content o' = OutBuf.content o ++ [b] : Unit := do
  let n := o.len
  o.bytes[n.toUsize] := b
  o.len := n + 1

mp prove OutBuf.push.spec := by
  intro o b
  vcgen [OutBuf.push]
  rename_i hpre
  obtain ⟨⟨hp, -⟩, hlt⟩ := hpre
  have h1 : (o.len + 1).toNat = o.len.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by simp only [h1]; omega, by simp only [h1]; omega⟩, h1, ?_⟩
  have := take_vwrite o.bytes o.len.toNat [b] (by simp; omega)
  simpa [OutBuf.content, h1, vwrite] using this

/-- Append one byte when it fits, and change nothing when it does not. -/
mp def inline OutBuf.put1 (o : &mut OutBuf cap) (b : UInt8) requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos ∧ (o.len < cap →
      OutBuf.content o' = OutBuf.content o ++ [b]) : Unit := do
  if o.len < cap then OutBuf.push (&mut o) b

/-- Write the bytes still to write, once. A count from 1 to the number offered moves `pos` forward
by it and returns true; any other count is an error, which returns false and changes nothing. -/
mp def OutBuf.flush (o : &mut OutBuf cap) (fd : UInt64) requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.bytes = o.bytes ∧ o'.len = o.len ∧ o.pos ≤ o'.pos ∧
      (result = true → o.pos < o'.pos) ∧ (result = false → o' = o) : Bool := do
  let p := o.pos
  let n := o.len
  let k := obWrite fd (&o.bytes[p.toUsize...<n.toUsize])
  if k == 0 || k > n - p then return false
  o.pos := p + k
  true

end

section
variable (cap : Nat) (hcap : cap < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32)
include hcap hM

set_option mp.autoSpec false in
/-- Append the bytes of a slice. -/
mp def OutBuf.append (o : &mut OutBuf cap) (src : &[UInt8; M])
    requires OutBuf.Inv o ∧ o.len + src.len ≤ cap
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos ∧ o'.len = o.len + src.len ∧
      OutBuf.content o' = OutBuf.content o ++ Slots.bytes src src.len : Unit := do
  let n := o.len
  for i in 0...<src.len do
    o.bytes[(n +% i.toUInt64).toUsize] := src[i]
  o.len := n + src.len.toUInt64

mp prove OutBuf.append.spec := by
  intro o src sl
  vcgen [OutBuf.append] invariants
  · fun done _ st => st.2.1.len = o.len ∧ st.2.1.pos = o.pos ∧
      st.2.1.bytes = vwrite o.bytes o.len.toNat ((Slots.bytes src sl.toNat).take (min done.length sl.toNat))
  case vc1 => simp [vwrite]
  case vc2 =>
    rename_i hpre _ _ _ ih
    obtain ⟨⟨⟨hp, hl⟩, hs⟩, hsm, -⟩ := hpre
    dsimp only at ih
    obtain ⟨_, hp', hb⟩ := ih
    simp only [List.length_range] at hb
    have hlen : (o.len + sl).toNat = o.len.toNat + sl.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨by simp only [hlen, hp']; omega, by simp only [hlen]; omega⟩, hp', hlen, ?_⟩
    simp only [OutBuf.content, hlen, hb, show min M sl.toNat = sl.toNat by omega]
    rw [List.take_of_length_le (l := Slots.bytes src sl.toNat) (by simp)]
    have := take_vwrite o.bytes o.len.toNat (Slots.bytes src sl.toNat) (by simp; omega)
    simpa using this
  case vc3 =>
    rename_i hpre pref cur _ hr _ _ _ ih hc
    obtain ⟨rfl, hlt⟩ := range_split hr
    obtain ⟨⟨⟨hp, hl⟩, hs⟩, hsm, -⟩ := hpre
    dsimp only at ih
    obtain ⟨hl', hp', hb⟩ := ih
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    refine ⟨hl', hp', ?_⟩
    simp only [List.length_append, List.length_singleton]
    rw [hb, show min (pref.length + 1) sl.toNat = pref.length + 1 by omega,
      show min pref.length sl.toNat = pref.length by omega, bytes_take_succ _ _ _ hc, vwrite_snoc]
    congr 1
    · rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      simp; omega
    · rw [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)]; rfl
  case vc4 =>
    rename_i hpre pref cur _ hr _ _ _ ih hc
    obtain ⟨rfl, hlt⟩ := range_split hr
    dsimp only at ih
    obtain ⟨hl', hp', hb⟩ := ih
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    refine ⟨hl', hp', ?_⟩
    rw [hb, List.length_range, show min M sl.toNat = sl.toNat by omega,
      show min pref.length sl.toNat = sl.toNat by omega]


/-- Append the bytes of a slice when they fit, and change nothing when they do not. -/
mp def OutBuf.put (o : &mut OutBuf cap) (src : &[UInt8; M]) requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos ∧ (o.len + src.len ≤ cap →
      OutBuf.content o' = OutBuf.content o ++ Slots.bytes src src.len) : Unit := do
  if src.len.toUInt64 <= cap - o.len then OutBuf.append (&mut o) (&src)


set_option mp.autoSpec false in
/-- Append all the bytes of an array when they fit, and change nothing when they do not. -/
mp def OutBuf.putArr (o : &mut OutBuf cap) (a : &Arr UInt8 M) requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos ∧ (o.len + M ≤ cap →
      OutBuf.content o' = OutBuf.content o ++ a.toList) : Unit :=
  OutBuf.put (&mut o) (&a[0...<M])

mp prove OutBuf.putArr.spec := by
  intro o a
  vcgen [OutBuf.putArr]
  all_goals simp only [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hM (by decide)), Nat.zero_add, vview_isFull, UInt64.sub_zero] at *
  · exact ⟨‹_›, by omega, fun k hk => by simp; omega⟩
  · rename_i r h
    refine ⟨h.1, h.2.1, fun hl => ?_⟩
    rw [h.2.2 hl, Slots.bytes_vview _ (Nat.le_refl _), List.take_of_length_le (by simp)]

end

end Httpd
