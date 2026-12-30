module

public import Millipede.Examples.Ssh.ServerTypes

/-!
# SSH Server SFTP v3 Path Canonicalization, `getdents64` Encoder, and Stream Framing Codecs

This module provides proved SFTP v3 codecs and helpers used by `ServerSftp`:
- jail-relative path normalization (`normalizeJailRelPath`, `resolveJailedSftpPath`,
  `isJailRootRelPath`) preserving `Sftp.JailedPathOk`,
- lexical jail-confined `FXP_REALPATH` canonicalization (`canonicalizeRealpath`,
  `encodeSftpRealpathPath`),
- complete `linux_dirent64` directory-entry walking (`encodeSftpReaddirName`) proved to refine
  `Sftp.parseDirents64` and `Sftp.encodeSftp`,
- incoming SFTP byte-stream reassembly helpers (`sftpRxConsume`, `sftpRxCopyOut`,
  `sftpRxAppendChannelData`, `readBE4Rx`), and
- request decoders for `FXP_RENAME` and streaming `FXP_WRITE`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.Server

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Sys Millipede.Lib.Ssh
open Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Session
open Millipede.Examples.Ssh.SshWire

/-- SFTP v3 `SSH_FXP_SETSTAT` (9). -/
public abbrev fxpSetstat : UInt8 := 9

/-- SFTP v3 `SSH_FXP_FSETSTAT` (10). -/
public abbrev fxpFsetstat : UInt8 := 10

/-- SFTP v3 `SSH_FXP_REMOVE` (13). -/
public abbrev fxpRemove : UInt8 := 13

/-- SFTP v3 `SSH_FXP_MKDIR` (14). -/
public abbrev fxpMkdir : UInt8 := 14

/-- SFTP v3 `SSH_FXP_RMDIR` (15). -/
public abbrev fxpRmdir : UInt8 := 15

/-- SFTP v3 `SSH_FXP_RENAME` (18). -/
public abbrev fxpRename : UInt8 := 18

/-- SFTP v3 `SSH_FXF_APPEND` (0x04). -/
public abbrev sftpFxfAppend : UInt64 := 4

/-- SFTP v3 `SSH_FXF_EXCL` (0x20). -/
public abbrev sftpFxfExcl : UInt64 := 32

/-- SFTP v3 status code `SSH_FX_BAD_MESSAGE` (5). -/
public abbrev sftpFxBadMessage : UInt64 := 5

/-- Default POSIX creation mode for newly created SFTP directories (`0755`). -/
public abbrev sftpDefaultDirMode : UInt64 := 0o755

/-- POSIX `O_EXCL` flag on x86-64 Linux (`0x80`). -/
public abbrev oExcl : UInt64 := 0x80

/-- POSIX `O_APPEND` flag on x86-64 Linux (`0x400`). -/
public abbrev oAppend : UInt64 := 0x400

/-- Wire header length of an SFTP `FXP_WRITE` packet before file data (`4 + 25 = 29` bytes). -/
public abbrev sftpWriteHdrLen : usize := 29

/-- Maximum accepted SFTP packet body length for streaming `FXP_WRITE` / oversized drain. -/
public abbrev sftpMaxStreamPktLen : UInt64 := 131072

/-- ASCII `'/'` byte (`47`). -/
private abbrev slashByte : UInt8 := 47

/-- ASCII `'.'` byte (`46`). -/
private abbrev dotByte : UInt8 := 46

/-! ## Jail-Relative SFTP Path Normalization -/

/-- Pure specification of jail-relative SFTP path normalization: strips leading and trailing
`'/'` bytes and maps empty or slash-only paths to `"."`. -/
@[expose]
public def normalizeJailRelSpec (raw : List UInt8) : List UInt8 :=
  let s1 := raw.dropWhile (· == 47)
  let s2 := (s1.reverse.dropWhile (· == 47)).reverse
  if s2.isEmpty then [46] else s2

/-- Dropping leading `'/'` bytes stops at the first non-`'/'` index `lo`. -/
private theorem dropWhile_slash_eq_drop {l : List UInt8} {lo : Nat}
    (h : lo ≤ l.length ∧ (∀ j, j < lo → l[j]? = some 47) ∧
      (lo < l.length → l[lo]? ≠ some 47)) :
    l.dropWhile (· == 47) = l.drop lo := by
  have hle := h.1
  have hall := h.2.1
  have hstop := h.2.2
  clear h
  induction l generalizing lo with
  | nil =>
    have : lo = 0 := by
      simp at hle
      omega
    subst this
    rfl
  | cons a tl ih =>
    cases lo with
    | zero =>
      have hne : a ≠ 47 := by
        have hs := hstop (by simp)
        simpa using hs
      simp [List.dropWhile, beq_eq_false_iff_ne.mpr hne]
    | succ lo' =>
      have ha : a = 47 := by
        have h0 := hall 0 (by omega)
        simpa using h0
      subst ha
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.drop_succ_cons]
      apply ih (by
        simp at hle
        omega)
      · intro j hj
        have h1 := hall (j + 1) (by omega)
        simpa using h1
      · intro hlt
        have h1 := hstop (by
          simp
          omega)
        simpa using h1

/-- Dropping trailing `'/'` bytes from `l.drop lo` stops at the last non-`'/'` index `hi`. -/
private theorem trimTrailing_slash_eq_take {l : List UInt8} {lo hi : Nat}
    (h : lo ≤ hi ∧ hi ≤ l.length ∧ (∀ j, hi ≤ j → j < l.length → l[j]? = some 47) ∧
      (lo < hi → l[hi - 1]? ≠ some 47)) :
    ((l.drop lo).reverse.dropWhile (· == 47)).reverse = (l.drop lo).take (hi - lo) := by
  have hlo := h.1
  have hhi := h.2.1
  have htail := h.2.2.1
  have hlast := h.2.2.2
  let s := l.drop lo
  have hslen : s.length = l.length - lo := List.length_drop
  have hrev_drop : s.reverse.dropWhile (· == 47) = s.reverse.drop (l.length - hi) := by
    apply dropWhile_slash_eq_drop
    refine ⟨by
      simp only [List.length_reverse, hslen]
      omega, ?_, ?_⟩
    · intro j hj
      have hlt : j < s.reverse.length := by
        simp only [List.length_reverse, hslen]
        omega
      rw [List.getElem?_eq_getElem hlt, List.getElem_reverse]
      have hget : s[s.length - 1 - j] = l[lo + (s.length - 1 - j)]'(by omega) :=
        List.getElem_drop
      rw [hget]
      have ht := htail (lo + (s.length - 1 - j)) (by omega) (by omega)
      rwa [List.getElem?_eq_getElem (by omega)] at ht
    · intro hlt
      have hpos : lo < hi := by
        simp only [List.length_reverse, hslen] at hlt
        omega
      have hlt_s : l.length - hi < s.reverse.length := by
        simp only [List.length_reverse, hslen]
        omega
      rw [List.getElem?_eq_getElem hlt_s, List.getElem_reverse]
      have hget : s[s.length - 1 - (l.length - hi)]'(by omega) =
          l[lo + (s.length - 1 - (l.length - hi))]'(by omega) := List.getElem_drop
      rw [hget]
      have heq : lo + (s.length - 1 - (l.length - hi)) = hi - 1 := by omega
      simp only [heq]
      have hl := hlast hpos
      rwa [List.getElem?_eq_getElem (by omega)] at hl
  rw [hrev_drop, List.reverse_drop, List.reverse_reverse, List.length_reverse, hslen]
  congr 1
  omega

/-- Bundled scanning indices and loop postconditions for `normalizeJailRelPath`. -/
private structure NormPathBounds where
  /-- Input raw SFTP path bytes. -/
  raw : List UInt8
  /-- First non-`'/'` index (or `raw.length` if all `'/'`). -/
  lo : Nat
  /-- One-past-last non-`'/'` index (or `0` if all `'/'`). -/
  hi : Nat
  /-- Whether any non-`'/'` byte was seen. -/
  foundLo : Bool
  /-- First index bound. -/
  hlo_le : lo ≤ raw.length
  /-- Last index bound. -/
  hhi_le : hi ≤ raw.length
  /-- All bytes before `lo` are `'/'`. -/
  hbefore : ∀ j, j < lo → raw[j]? = some 47
  /-- When `foundLo`, `raw[lo]` is not `'/'`. -/
  hatlo : foundLo = true → lo < raw.length ∧ raw[lo]? ≠ some 47
  /-- When not `foundLo`, every byte in `raw` was scanned. -/
  hno : foundLo = false → lo = raw.length
  /-- All bytes from `hi` onward are `'/'`. -/
  hafter : ∀ j, hi ≤ j → j < raw.length → raw[j]? = some 47
  /-- When `0 < hi`, `raw[hi - 1]` is not `'/'`. -/
  hathi : 0 < hi → raw[hi - 1]? ≠ some 47

/-- Pure characterization of `normalizeJailRelSpec` from the scanned `[lo, hi)` bounds. -/
private theorem normalizeJailRelSpec_of_bounds (b : NormPathBounds) :
    normalizeJailRelSpec b.raw =
      if b.lo < b.hi then (b.raw.drop b.lo).take (b.hi - b.lo) else [46] := by
  have hhi_le := b.hhi_le
  have hstop : b.lo < b.raw.length → b.raw[b.lo]? ≠ some 47 := by
    intro hlt
    cases hf : b.foundLo with
    | true => exact (b.hatlo hf).2
    | false =>
      have := b.hno hf
      omega
  have hd : b.raw.dropWhile (· == 47) = b.raw.drop b.lo :=
    dropWhile_slash_eq_drop ⟨b.hlo_le, b.hbefore, hstop⟩
  unfold normalizeJailRelSpec
  dsimp only
  rw [hd]
  by_cases hlt : b.lo < b.hi
  · have ht := trimTrailing_slash_eq_take (lo := b.lo) (hi := b.hi)
      ⟨by omega, b.hhi_le, b.hafter, fun _ => b.hathi (by omega)⟩
    rw [ht, ite_eq_left hlt]
    have hpos_len : 0 < ((b.raw.drop b.lo).take (b.hi - b.lo)).length := by
      simp only [List.length_take, List.length_drop]
      exact Nat.lt_min.mpr ⟨by omega, by omega⟩
    have hne : ((b.raw.drop b.lo).take (b.hi - b.lo)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      exact ⟨((b.raw.drop b.lo).take (b.hi - b.lo))[0]'hpos_len, List.getElem_mem _⟩
    simp [hne]
  · rw [ite_eq_right hlt]
    have hlo_eq : b.lo = b.raw.length := by
      cases hf : b.foundLo with
      | false => exact b.hno hf
      | true =>
        have h1 := b.hatlo hf
        have hle : b.hi ≤ b.lo := by omega
        exact absurd (b.hafter b.lo hle h1.1) h1.2
    simp [hlo_eq]

/- Normalize an SFTP path relative to the jail root by stripping leading and trailing `'/'`
bytes and mapping empty or slash-only paths to `"."`, refining `normalizeJailRelSpec`. -/
set_option mp.autoProve false in
public mp def normalizeJailRelPath (raw : &[UInt8]) (out : &mut Arr UInt8 256)
    requires raw.len ≤ 255
    ensures 1 ≤ result ∧ result ≤ 255 ∧
      out'.toList.take result = normalizeJailRelSpec raw.toList : usize := do
  let mut lo : usize := 0
  let mut foundLo := false
  for i in 0...<255 invariant pref _ =>
      lo' ≤ raw.len ∧
      (∀ j, j < lo' → raw.toList[j]? = some 47) ∧
      (foundLo' = true → lo' < raw.len ∧ raw.toList[lo']? ≠ some 47) ∧
      (foundLo' = false → lo' = min pref.length raw.len) do
    if i < raw.len && !foundLo then
      if raw[i] == slashByte then
        lo := i + 1
      else
        lo := i
        foundLo := true
  let mut hi : usize := 0
  for m in 0...<255 invariant pref _ =>
      hi' ≤ min pref.length raw.len ∧
      (∀ j, hi' ≤ j → j < min pref.length raw.len → raw.toList[j]? = some 47) ∧
      (0 < hi' → raw.toList[hi' - 1]? ≠ some 47) do
    if m < raw.len && raw[m] != slashByte then
      hi := m + 1
  if lo < hi && hi ≤ raw.len then
    let nLen := hi - lo
    for k in 0...<255 invariant pref _ =>
        ∀ j, j < min pref.length nLen →
          out'.toList[j]? = raw.toList[lo + j]? do
      if k < nLen then
        out[k] := raw[lo + k]
    return nLen
  out[0] := dotByte
  return 1

/-- Loop-exit helper for the non-empty branch of `normalizeJailRelPath`. -/
private theorem normPath_copy_eq {raw : List UInt8} {out : Vector UInt8 256} {lo hi : Nat}
    (h : lo < hi ∧ hi ≤ raw.length ∧ hi - lo ≤ 255 ∧
      ∀ j, j < min 255 (hi - lo) → out.toList[j]? = raw[lo + j]?) :
    out.toList.take (hi - lo) = (raw.drop lo).take (hi - lo) := by
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2.1
  have h4 := h.2.2.2
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_drop, Vector.length_toList]
    omega)
  intro j hj1 hj2
  have hjn : j < hi - lo := by
    simp only [List.length_take, Vector.length_toList] at hj1
    omega
  have heq := h4 j (by omega)
  rw [List.getElem?_eq_getElem (by
      simp only [Vector.length_toList]
      omega),
    List.getElem?_eq_getElem (by omega)] at heq
  simpa [List.getElem_take, List.getElem_drop] using Option.some.inj heq

mp prove normalizeJailRelPath by
  mp_vcgen
  all_goals try have := raw.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [normalizeJailRelPath.Pre, normalizeJailRelPath.Post, Slice.len,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax, length_range_usize,
      decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, ne_eq, Decidable.not_not,
      Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, Bool.true_eq_false,
      Nat.sub_zero, Nat.zero_add, slashByte, dotByte] at *
  all_goals try contradiction
  -- Loop 1 (`lo`): entry and step
  mp_case loop_entry.i =>
    refine ⟨by omega, (fun j hj => by omega), (fun hf => by cases hf), (fun _ => by simp)⟩
  mp_case loop_step.i =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | (have hlo_eq : lo' = pref.length := by
         have hm := hinv.2.2.2 ‹foundLo' = false›
         rwa [Nat.min_eq_left (by omega)] at hm
       refine ⟨by omega, ?_, (fun hf => by rw [‹foundLo' = false›] at hf; cases hf), (fun _ => ?_)⟩
       · intro j hj
         by_cases hjp : j < pref.length
         · exact hinv.2.1 j (by omega)
         · have hjeq : j = pref.length := by omega
           subst hjeq
           have hq : raw.toVector.toList[pref.length]? = some 47 := by
             rw [List.getElem?_eq_getElem (by simp [Slice.toList_toVector]; omega),
               Vector.getElem_toList]
             exact congrArg some ‹raw.toVector[pref.length] = 47›
           rwa [Slice.toList_toVector] at hq
       · exact (Nat.min_eq_left (by omega)).symm)
    | (have hlo_eq : lo' = pref.length := by
         have hm := hinv.2.2.2 ‹foundLo' = false›
         rwa [Nat.min_eq_left (by omega)] at hm
       refine ⟨by omega, (fun j hj => hinv.2.1 j (by omega)), (fun _ => ⟨by omega, ?_⟩),
         (fun hf => by cases hf)⟩
       intro heq
       rw [← Slice.toList_toVector,
         List.getElem?_eq_getElem (by simp [Slice.toList_toVector]; omega),
         Vector.getElem_toList] at heq
       exact ‹¬raw.toVector[pref.length] = 47› (Option.some.inj heq))
    | (refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun hf => ?_⟩
       have hmin := hinv.2.2.2 hf
       have hge : raw.toList.length ≤ pref.length := by
         by_cases hlt : pref.length < raw.toList.length
         · exfalso
           first
           | exact ‹¬foundLo' = false› hf
           | exact ‹¬pref.length < raw.toList.length› hlt
         · omega
       rw [Nat.min_eq_right hge] at hmin
       rw [Nat.min_eq_right (by omega)]
       exact hmin)
  -- Loop 2 (`hi`): entry and step
  mp_case loop_entry.m =>
    refine ⟨by omega, (fun j _ hj => by simp at hj), (fun h0 => by omega)⟩
  mp_case loop_step.m =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    have hinvM := ‹hi' ≤ min pref.length raw.toList.length ∧
      (∀ j, hi' ≤ j → j < min pref.length raw.toList.length → raw.toList[j]? = some 47) ∧
      (0 < hi' → ¬raw.toList[hi' - 1]? = some 47)›
    simp only [List.length_append, List.length_singleton]
    first
    | (refine ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, (fun j hj1 hj2 => by
          have := Nat.min_le_left (pref.length + 1) raw.toList.length
          omega), (fun _ => ?_)⟩
       simp only [Nat.add_sub_cancel]
       intro heq
       rw [← Slice.toList_toVector,
         List.getElem?_eq_getElem (by simp [Slice.toList_toVector]; omega),
         Vector.getElem_toList] at heq
       exact ‹¬raw.toVector[pref.length] = 47› (Option.some.inj heq))
    | (refine ⟨by have := hinvM.1; omega, ?_, hinvM.2.2⟩
       intro j hj1 hj2
       by_cases hjp : j < min pref.length raw.toList.length
       · exact hinvM.2.1 j hj1 hjp
       · have hjeq : j = pref.length := by
           have := Nat.lt_min.mp hj2
           by_cases hlt : pref.length < raw.toList.length
           · rw [Nat.min_eq_left (by omega)] at hjp
             omega
           · rw [Nat.min_eq_right (by omega)] at hjp
             omega
         subst hjeq
         have hlt_r : pref.length < raw.toList.length := (Nat.lt_min.mp hj2).2
         have heq : raw.toVector[pref.length] = 47 := by
           first
           | exact ‹raw.toVector[pref.length] = 47›
           | exact absurd hlt_r ‹¬pref.length < raw.toList.length›
         have hq : raw.toVector.toList[pref.length]? = some 47 := by
           rw [List.getElem?_eq_getElem (by simp [Slice.toList_toVector]; omega),
             Vector.getElem_toList]
           exact congrArg some heq
         rwa [Slice.toList_toVector] at hq)
  -- Loop 3 (`k`): step and exit
  mp_case loop_step.k =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    have hinvK := ‹∀ j, j < min pref.length (hi' - lo') →
      out'.toList[j]? = raw.toList[lo' + j]?›
    simp only [List.length_append, List.length_singleton]
    intro j hj
    first
    | exact hinvK j (by omega)
    | (by_cases hjp : j = pref.length
       · subst hjp
         have hq : raw.toVector.toList[lo' + pref.length]? =
             some (raw.toVector[lo' + pref.length]'(by omega)) := by
           rw [List.getElem?_eq_getElem (by simp only [Vector.length_toList]; omega),
             Vector.getElem_toList]
         rw [Slice.toList_toVector] at hq
         rw [List.getElem?_eq_getElem (by simp only [Vector.length_toList]; omega),
           Vector.getElem_toList, Vector.getElem_set_self]
         exact hq.symm
       · rw [List.getElem?_eq_getElem (by simp only [Vector.length_toList]; omega),
           Vector.getElem_toList, Vector.getElem_set, if_neg (by omega)]
         have hp := hinvK j (by omega)
         rwa [List.getElem?_eq_getElem (by simp only [Vector.length_toList]; omega),
           Vector.getElem_toList] at hp)
  mp_case loop_exit.k =>
    have hinv1 := ‹lo' ≤ raw.toList.length ∧
      (∀ j, j < lo' → raw.toList[j]? = some 47) ∧
      (foundLo' = true → lo' < raw.toList.length ∧ ¬raw.toList[lo']? = some 47) ∧
      (foundLo' = false → lo' = min 255 raw.toList.length)›
    have hinv2 := ‹hi' ≤ min 255 raw.toList.length ∧
      (∀ j, hi' ≤ j → j < min 255 raw.toList.length → raw.toList[j]? = some 47) ∧
      (0 < hi' → ¬raw.toList[hi' - 1]? = some 47)›
    have hinv3 := ‹∀ j, j < min 255 (hi' - lo') → out'.toList[j]? = raw.toList[lo' + j]?›
    have hnorm := normalizeJailRelSpec_of_bounds {
      raw := raw.toList
      lo := lo'
      hi := hi'
      foundLo := foundLo'
      hlo_le := hinv1.1
      hhi_le := by have := hinv2.1; omega
      hbefore := hinv1.2.1
      hatlo := hinv1.2.2.1
      hno := fun hf => by
        have := hinv1.2.2.2 hf
        omega
      hafter := fun j hj1 hj2 => hinv2.2.1 j hj1 (by omega)
      hathi := hinv2.2.2
    }
    rw [hnorm, ite_eq_left (by omega)]
    refine ⟨by omega, by omega, normPath_copy_eq ⟨by omega, by have := hinv2.1; omega, by omega, hinv3⟩⟩
  mp_case loop_exit.m =>
    have hinv1 := ‹lo' ≤ raw.toList.length ∧
      (∀ j, j < lo' → raw.toList[j]? = some 47) ∧
      (foundLo' = true → lo' < raw.toList.length ∧ ¬raw.toList[lo']? = some 47) ∧
      (foundLo' = false → lo' = min 255 raw.toList.length)›
    have hinv2 := ‹hi' ≤ min 255 raw.toList.length ∧
      (∀ j, hi' ≤ j → j < min 255 raw.toList.length → raw.toList[j]? = some 47) ∧
      (0 < hi' → ¬raw.toList[hi' - 1]? = some 47)›
    first
    | (have := hinv2.1; omega)
    | (have hnorm := normalizeJailRelSpec_of_bounds {
         raw := raw.toList
         lo := lo'
         hi := hi'
         foundLo := foundLo'
         hlo_le := hinv1.1
         hhi_le := by have := hinv2.1; omega
         hbefore := hinv1.2.1
         hatlo := hinv1.2.2.1
         hno := fun hf => by
           have := hinv1.2.2.2 hf
           omega
         hafter := fun j hj1 hj2 => hinv2.2.1 j hj1 (by omega)
         hathi := hinv2.2.2
       }
       have hnot : ¬(lo' < hi') := by have := hinv2.1; omega
       rw [hnorm, ite_eq_right hnot]
       refine ⟨by omega, by omega, ?_⟩
       apply List.ext_getElem (by simp)
       intro j hj1 _
       have hj0 : j = 0 := by
         simp only [List.length_take, Vector.length_toList] at hj1
         omega
       subst hj0
       simp [List.getElem_take, Vector.getElem_toList, Vector.getElem_set_self])
  all_goals first | trivial | omega

/- Normalize an SFTP path relative to `root`, validate `JailedPathOk`, and write
`root ++ "/" ++ rel` into `joined`. Rejects embedded NUL and any `..` traversal component. -/
set_option maxRecDepth 2048 in
set_option mp.autoProve false in
public mp def resolveJailedSftpPath (root raw : &[UInt8]) (joined : &mut Arr UInt8 256)
    requires root.len ≤ 255 ∧ raw.len ≤ 255
    ensures ∀ jLen, result = ok jLen →
      JailedPathOk root.toList (normalizeJailRelSpec raw.toList) ∧
      jLen = root.len + 1 + (normalizeJailRelSpec raw.toList).length ∧
      jLen ≤ 255 ∧
      joined'.toList.take jLen =
        resolveJailedPathPure root.toList (normalizeJailRelSpec raw.toList) :
    Result Unit usize := do
  let mut normBuf : Arr UInt8 256 := .replicate _ 0
  let nLen := normalizeJailRelPath raw (&mut normBuf)
  return validateAndJoinJailedPath root (&normBuf[0...<nLen]) (&mut joined)

mp prove resolveJailedSftpPath by
  mp_vcgen
  all_goals try have := root.bounded
  all_goals try have := raw.bounded
  all_goals
    simp only [resolveJailedSftpPath.Pre, resolveJailedSftpPath.Post,
      normalizeJailRelPath.Pre, normalizeJailRelPath.Post,
      validateAndJoinJailedPath.Pre, validateAndJoinJailedPath.Post,
      Slice.len, Slice.toList_toVector, Vector.length_toList,
      Scalar.toNat_usize, Scalar.bound_usize,
      Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try (have hxraw := ‹Slice.toList _ = raw.toList›; have hxlr := congrArg List.length hxraw)
  all_goals try (have hxroot := ‹Slice.toList _ = root.toList›; have hxlrt := congrArg List.length hxroot)
  all_goals try exact ⟨by omega, by omega⟩
  all_goals try omega
  case post =>
    intro jLen hj
    have hslice : Slice.toList ‹Slice UInt8› = normalizeJailRelSpec raw.toList := by
      have hs := ‹if True ∧ _ = 256 then _ else _›
      split at hs
      · next hc => omega
      · simp only [List.drop_zero] at hs
        rw [hs, h_normalizeJailRelPath.2.2, hxraw]
    have hres := h_validateAndJoinJailedPath jLen hj
    rwa [hslice, hxroot] at hres

private theorem norm_eq_dot_iff (v : Vector UInt8 256) (n : Nat) (l : List UInt8)
    (htake : List.take n v.toList = l) :
    (if n = 1 then (v[0] == (46 : UInt8)) else false) = decide (l = [46]) := by
  subst htake
  by_cases hn : n = 1
  · subst hn
    have hlist : List.take 1 v.toList = [v[0]] := by
      apply List.ext_getElem (by simp)
      intro j hj1 _
      have hj0 : j = 0 := by
        simp at hj1
        omega
      subst hj0
      simp [List.getElem_take, Vector.getElem_toList]
    rw [hlist]
    by_cases hdot : v[0] = (46 : UInt8) <;> simp [hdot]
  · have hne : List.take n v.toList ≠ [46] := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take, Vector.length_toList, List.length_singleton] at hlen
      omega
    simp [hn, hne]

/- Check whether a raw SFTP path normalizes to the jail root `"."` (for refusing destructive
operations such as `FXP_REMOVE`/`FXP_RMDIR`/`FXP_MKDIR`/`FXP_RENAME` on the jail root). -/
set_option maxRecDepth 2048 in
set_option mp.autoProve false in
public mp def isJailRootRelPath (raw : &[UInt8])
    requires raw.len ≤ 255
    ensures result = decide (normalizeJailRelSpec raw.toList = [46]) : Bool := do
  let mut normBuf : Arr UInt8 256 := .replicate _ 0
  let nLen := normalizeJailRelPath raw (&mut normBuf)
  return nLen == 1 && normBuf[0] == dotByte

mp prove isJailRootRelPath by
  mp_vcgen
  all_goals try have := raw.bounded
  all_goals
    simp only [isJailRootRelPath.Pre, isJailRootRelPath.Post,
      normalizeJailRelPath.Pre, normalizeJailRelPath.Post,
      Slice.len, Slice.toList_toVector, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax, dotByte, decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne,
      Bool.false_eq_true, Bool.true_eq_false] at *
  all_goals try contradiction
  all_goals try (have hxraw := ‹Slice.toList _ = raw.toList›; have hxlr := congrArg List.length hxraw)
  all_goals try exact ⟨by omega, by omega⟩
  all_goals try omega
  all_goals
    have htake := h_normalizeJailRelPath.2.2
    rw [hxraw] at htake
    have hiff := norm_eq_dot_iff _ _ _ htake
    first
    | (simp only [‹_ = 1›, ↓reduceIte] at hiff
       exact hiff)
    | (simp only [if_neg ‹¬_ = 1›] at hiff
       exact hiff)

/-! ## Lexical Jail-Confined `FXP_REALPATH` Canonicalization -/

/- Pop the last path segment from a canonical `"/..."` path in `out[0..<outLen]`. -/
set_option mp.autoProve false in
private mp def popRealpathSeg (out : &Arr UInt8 256) (outLen : usize)
    requires 2 ≤ outLen ∧ outLen ≤ 255 ∧ out[0] = slashByte
    ensures 1 ≤ result ∧ result < outLen : usize := do
  let mut slashPos : usize := 0
  for i in 0...<255 invariant _ _ => slashPos' < outLen do
    if i < outLen && out[i] == slashByte then
      slashPos := i
  if slashPos == 0 then
    return 1
  return slashPos

mp prove popRealpathSeg by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [popRealpathSeg.Pre, popRealpathSeg.Post, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax, length_range_usize, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      slashByte] at *
  all_goals first | trivial | omega

/- Append a single non-empty segment `raw[segStart..<segEnd]` onto canonical `out[0..<outLen]`,
inserting `'/'` when `outLen > 1` and preserving `out[0] = '/'`. -/
set_option mp.autoProve false in
private mp def appendRealpathSeg (raw : &[UInt8]) (segStart segEnd : usize)
    (out : &mut Arr UInt8 256) (outLen : usize)
    requires segStart < segEnd ∧ segEnd ≤ raw.len ∧ raw.len ≤ 254 ∧
      1 ≤ outLen ∧ outLen ≤ 255 ∧ out[0] = slashByte
    ensures out'[0] = slashByte ∧
      (∀ n, result = ok n → 1 ≤ n ∧ n ≤ 255) : Result Unit usize := do
  let segLen := segEnd - segStart
  let mut pos := outLen
  if pos > 1 then
    if pos + 1 + segLen > 255 then
      return err ()
    out[pos] := slashByte
    pos := pos + 1
  else
    if pos + segLen > 255 then
      return err ()
  for k in 0...<255 invariant _ _ => out'[0] = slashByte do
    if k < segLen && pos + k < 255 then
      out[pos + k] := raw[segStart + k]
  return ok (pos + segLen)

mp prove appendRealpathSeg by
  mp_vcgen
  all_goals try have := raw.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [appendRealpathSeg.Pre, appendRealpathSeg.Post, Slice.len, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, length_range_usize, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq, slashByte] at *
  all_goals try contradiction
  mp_case loop_step =>
    first
    | (rw [Vector.getElem_set, if_neg (by omega)]
       exact hinv)
    | exact hinv
  mp_case loop_entry =>
    first
    | (rw [Vector.getElem_set, if_neg (by omega)]
       exact h_pre.2.2.2.2.2.1)
    | exact h_pre.2.2.2.2.2.1
  mp_case loop_exit =>
    exact ⟨hinv, fun n hn => by
      cases hn
      exact ⟨by omega, by omega⟩⟩
  all_goals try (refine ⟨h_pre.2.2.2.2.2.1, fun n hn => by cases hn⟩)
  all_goals first | trivial | omega

/- Lexically canonicalize an SFTP `FXP_REALPATH` input inside the jail root into `out[0..<n]`.
Resolves `"."`, repeated `'/'`, and internal `".."` segments (e.g. `"/sub/.."` → `"/"`), while
rejecting embedded NUL bytes and any `".."` escape above the jail root. The returned slice is
provably non-empty, starts with `'/'`, contains no NUL bytes, and contains no `".."` segments. -/
set_option mp.autoProve false in
public mp def canonicalizeRealpath (raw : &[UInt8]) (out : &mut Arr UInt8 256)
    requires raw.len ≤ 254
    ensures ∀ n, result = ok n →
      1 ≤ n ∧ n ≤ 255 ∧
      (out'.toList.take n).head? = some 47 ∧
      (0 : UInt8) ∉ out'.toList.take n ∧
      (∀ i < n, Sftp.isDotDotAt (out'.toList.take n) i = false) : Result Unit usize := do
  if !checkNoNul raw then
    return err ()
  out[0] := slashByte
  let mut outLen : usize := 1
  let mut idx : usize := 0
  let mut failed := false
  for _ in 0...<255 invariant _ _ =>
      1 ≤ outLen' ∧ outLen' ≤ 255 ∧ out'[0] = slashByte ∧ idx' ≤ raw.len do
    if !failed && idx < raw.len then
      if raw[idx] == slashByte then
        idx := idx + 1
      else
        let segStart := idx
        let mut segEnd := idx
        let mut doneSeg := false
        for _ in 0...<255 invariant _ _ => segStart ≤ segEnd' ∧ segEnd' ≤ raw.len do
          if !doneSeg && segEnd < raw.len then
            if raw[segEnd] == slashByte then
              doneSeg := true
            else
              segEnd := segEnd + 1
        idx := segEnd
        let segLen := segEnd - segStart
        if segLen == 1 && raw[segStart] == dotByte then
          let _ := 0
        else if segLen == 2 && raw[segStart] == dotByte && raw[segStart + 1] == dotByte then
          if outLen ≤ 1 then
            failed := true
          else
            outLen := popRealpathSeg (&out) outLen
        else if segLen > 0 then
          match appendRealpathSeg raw segStart segEnd (&mut out) outLen with
          | err _ => failed := true
          | ok newLen => outLen := newLen
  if failed then
    return err ()
  if !checkNoNul (&out[0...<outLen]) || !checkNoDotDot (&out[0...<outLen]) then
    return err ()
  return ok outLen

mp prove canonicalizeRealpath by
  mp_vcgen
  all_goals try have := raw.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [canonicalizeRealpath.Pre, canonicalizeRealpath.Post,
      checkNoNul.Pre, checkNoNul.Post, checkNoDotDot.Pre, checkNoDotDot.Post,
      popRealpathSeg.Pre, popRealpathSeg.Post, appendRealpathSeg.Pre, appendRealpathSeg.Post,
      Slice.len, Slice.toList_toVector, Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax, length_range_usize, slashByte, dotByte, decide_eq_true_eq,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true, Bool.true_eq_false,
      beq_iff_eq, Nat.sub_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try contradiction
  all_goals try (have hxlen : _ = raw.toList.length := congrArg List.length ‹Slice.toList _ = raw.toList›)
  all_goals try (intro n hn; cases hn)
  mp_case loop_entry =>
    first
    | refine ⟨by omega, by omega, by simp, by omega⟩
    | refine ⟨by omega, by omega⟩
  mp_case obligation =>
    first
    | trivial
    | omega
    | (rename_i hx
       split at hx <;> {
         have hxl := congrArg List.length hx
         simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
         omega })
  mp_case loop_step =>
    first
    | exact ⟨by omega, by omega⟩
    | exact ⟨by omega, by omega, hinv.2.2.1, by omega⟩
    | (have happ := ‹_ ∧ ∀ n, Result.ok _ = Result.ok n → 1 ≤ n ∧ n ≤ 255›
       have hbn := happ.2 _ rfl
       exact ⟨by omega, by omega, happ.1, by omega⟩)
    | (have happ := ‹_ ∧ ∀ n, Result.err () = Result.ok n → 1 ≤ n ∧ n ≤ 255›
       exact ⟨by omega, by omega, happ.1, by omega⟩)
  mp_case loop_exit =>
    first
    | exact ⟨by omega, by omega⟩
    | exact ⟨by omega, by omega,
        ‹1 ≤ outLen' ∧ outLen' ≤ 255 ∧ out'[0] = 47 ∧ idx' ≤ raw.toList.length›.2.2.1, by omega⟩
    | exact ⟨by omega, by omega, by omega, by omega, by omega,
        ‹1 ≤ outLen' ∧ outLen' ≤ 255 ∧ out'[0] = 47 ∧ idx' ≤ raw.toList.length›.2.2.1,
        by omega, by omega, by omega⟩
    | (have happ := h_appendRealpathSeg.2 _ h_appendRealpathSeg_ok
       exact ⟨by omega, by omega, h_appendRealpathSeg.1, by omega⟩)
    | exact ⟨by omega, by omega, h_appendRealpathSeg.1, by omega⟩
    | (have hhead : (out'.toList.take outLen').head? = some 47 := by
         have h0 : (out'.toList.take outLen')[0]'(by
             simp only [List.length_take, Vector.length_toList]
             omega) = 47 := by
           simpa [List.getElem_take] using
             ‹1 ≤ outLen' ∧ outLen' ≤ 255 ∧ out'[0] = 47 ∧ idx' ≤ raw.toList.length›.2.2.1
         cases htk : out'.toList.take outLen' with
         | nil =>
           have hl := congrArg List.length htk
           simp only [List.length_take, Vector.length_toList, List.length_nil] at hl
           omega
         | cons hd tl =>
           simp only [List.head?_cons, Option.some.injEq]
           simpa [htk] using h0
       have hnonul : (0 : UInt8) ∉ out'.toList.take outLen' := by
         have hcn := h_checkNoNul_2.mp (by cases ‹Bool› <;> simp_all)
         simp only [show ¬(True ∧ outLen' = 256) by omega, ↓reduceIte, List.drop_zero] at *
         simp_all
       have hnodot : ∀ i < outLen', Sftp.isDotDotAt (out'.toList.take outLen') i = false := by
         have hr2 : r = true := by
           cases r
           · exact absurd rfl h_else_4
           · rfl
         have hcd := h_checkNoDotDot.mp hr2
         have hx2 := ‹if True ∧ outLen' = 256 then x.toList = out'.toList else x.toList = List.take outLen' (List.drop 0 out'.toList)›
         split at hx2
         · next hc => omega
         · simp only [List.drop_zero] at hx2
           intro i hi
           have hcd_i := hcd i (by
             rw [hx2, List.length_take, Vector.length_toList]
             omega)
           rwa [hx2] at hcd_i
       exact ⟨by omega, by omega, hhead, hnonul, hnodot⟩)
  all_goals try exact ⟨by omega, by omega, by omega, by omega, by omega,
    ‹1 ≤ outLen' ∧ outLen' ≤ 255 ∧ out'[0] = 47 ∧ idx' ≤ raw.toList.length›.2.2.1,
    by omega, by omega, by omega⟩
  all_goals try exact ⟨by omega, by omega,
    ‹1 ≤ outLen' ∧ outLen' ≤ 255 ∧ out'[0] = 47 ∧ idx' ≤ raw.toList.length›.2.2.1, by omega⟩
  all_goals try (
    rename_i hx
    split at hx <;> {
      have hxl := congrArg List.length hx
      simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
      omega })
  all_goals first | trivial | omega

/- Encode an SFTP `FXP_NAME` reply for `FXP_REALPATH` containing canonical path `path`. -/
set_option mp.autoProve false in
public mp def encodeSftpRealpathPath (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
    (path : &[UInt8])
    requires 1 ≤ path.len ∧ path.len ≤ 255
    ensures result ≤ 1024 ∧
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp (.name (UInt32.ofNat reqId) [⟨path.toList, path.toList, {}⟩]) :
    usize := do
  let bodyLen : UInt64 := (21 + 2 * path.len).toUInt64
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) bodyLen
  Codec.writeU8 (&mut w) fxpName
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 1
  Codec.writeLengthPrefixed (&mut w) path
  Codec.writeLengthPrefixed (&mut w) path
  Codec.writeBE4 (&mut w) 0
  return w.pos

mp prove encodeSftpRealpathPath by
  mp_vcgen
  all_goals try have := path.bounded
  all_goals try simp only [encodeSftpRealpathPath.Pre, encodeSftpRealpathPath.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
    Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize,
    Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeEntries,
      Sftp.encodeSshBytes, Sftp.encodeAttrs, Sftp.FileAttrs.flags, Sftp.flagsOf, Sftp.encOpt,
      Sftp.fxpName, Parser.fmtLengthPrefixed] at *
    have hmod : (21 + 2 * path.toList.length) % 18446744073709551616 =
        21 + 2 * path.toList.length := Nat.mod_eq_of_lt (by omega)
    simp_all [UInt32.toNat_toUInt64, List.append_assoc]
    exact congrArg (Parser.fmtBE 4) (by omega)

/-! ## Complete `linux_dirent64` Directory Walker -/

/-- Map parsed `Dirent64` records to SFTP v3 `NameEntry` items (`filename = longname = d.name`). -/
@[expose]
public def direntsToSftpEntries (ds : List Sftp.Dirent64) : List Sftp.NameEntry :=
  ds.map fun d => ⟨d.name, d.name, {}⟩

/-- Length of `Parser.fmtBE 4 v` is always 4 bytes. -/
private theorem fmtBE4_len (v : Nat) : (Parser.fmtBE 4 v).length = 4 := by
  simp [Parser.fmtBE, encodeBE]

/- Overwrite 4 big-endian bytes of `val` at `buf[off..<off + 4]`. -/
set_option mp.autoProve false in
private mp def patchBE4At1024 (buf : &mut Arr UInt8 1024) (off : usize) (val : UInt64)
    requires off + 4 ≤ 1024 ∧ val < 2 ^ 32
    ensures buf'.toList =
      buf.toList.take off ++ Parser.fmtBE 4 val ++ buf.toList.drop (off + 4) : Unit := do
  buf[off] := ((val >>> 24) &&& 255).toUInt8
  buf[off + 1] := ((val >>> 16) &&& 255).toUInt8
  buf[off + 2] := ((val >>> 8) &&& 255).toUInt8
  buf[off + 3] := (val &&& 255).toUInt8

/-- Helper verifying that four consecutive `Vector.set` calls match `take ++ fmtBE 4 ++ drop`. -/
private theorem patchBE4At1024_list {buf : Vector UInt8 1024} {off val : Nat}
    (h : off + 4 ≤ 1024 ∧ val < 2 ^ 32) :
    ((((buf.set off (UInt8.ofNat (val / 2 ^ 24 % 256)) (by omega)).set
      (off + 1) (UInt8.ofNat (val / 2 ^ 16 % 256)) (by omega)).set
      (off + 2) (UInt8.ofNat (val / 2 ^ 8 % 256)) (by omega)).set
      (off + 3) (UInt8.ofNat (val % 256)) (by omega)).toList =
      buf.toList.take off ++ Parser.fmtBE 4 val ++ buf.toList.drop (off + 4) := by
  have hlen := fmtBE4_len val
  have hlen_off : (buf.toList.take off).length = off := by
    simp only [List.length_take, Vector.length_toList]
    omega
  have hmod : ∀ n : Nat, UInt8.ofNat n = UInt8.ofNat (n % 256) := fun n =>
    UInt8.toNat_inj.mp (by simp)
  have hfmt : Parser.fmtBE 4 val =
      [UInt8.ofNat (val / 2 ^ 24 % 256), UInt8.ofNat (val / 2 ^ 16 % 256),
       UInt8.ofNat (val / 2 ^ 8 % 256), UInt8.ofNat (val % 256)] := by
    simp only [Parser.fmtBE, encodeBE, Nat.div_div_eq_div_mul]
    rw [← hmod, ← hmod, ← hmod, ← hmod]
    rfl
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 1024
  · rw [List.getElem?_eq_getElem (by
      simp only [Vector.length_toList]
      exact hi), Vector.getElem_toList, List.append_assoc]
    by_cases hlt : i < off
    · simp only [Vector.getElem_set, show ¬(off + 3 = i) by omega, show ¬(off + 2 = i) by omega,
        show ¬(off + 1 = i) by omega, show ¬(off = i) by omega, ↓reduceIte,
        List.getElem?_append_left (show i < (buf.toList.take off).length by omega),
        List.getElem?_take_of_lt hlt,
        List.getElem?_eq_getElem (show i < buf.toList.length by
          simp only [Vector.length_toList]
          exact hi), Vector.getElem_toList]
    · rw [List.getElem?_append_right (by omega), hlen_off]
      by_cases h4 : i - off < 4
      · rw [List.getElem?_append_left (by omega), hfmt]
        match hidx : i - off with
        | 0 => simp [show off = i by omega]
        | 1 => simp [show ¬(off + 3 = i) by omega,
            show ¬(off + 2 = i) by omega, show off + 1 = i by omega]
        | 2 => simp [show ¬(off + 3 = i) by omega,
            show off + 2 = i by omega]
        | 3 => simp [show off + 3 = i by omega]
        | _ + 4 => omega
      · simp only [Vector.getElem_set, show ¬(off + 3 = i) by omega, show ¬(off + 2 = i) by omega,
          show ¬(off + 1 = i) by omega, show ¬(off = i) by omega, ↓reduceIte,
          List.getElem?_append_right (show (Parser.fmtBE 4 val).length ≤ i - off by omega), hlen,
          List.getElem?_drop, show off + 4 + (i - off - 4) = i by omega,
          List.getElem?_eq_getElem (show i < buf.toList.length by
            simp only [Vector.length_toList]
            exact hi), Vector.getElem_toList]
  · rw [List.getElem?_eq_none (by
        simp only [Vector.length_toList]
        omega),
      List.getElem?_eq_none (by
        simp only [List.length_append, List.length_take, List.length_drop, Vector.length_toList,
          hlen]
        omega)]

mp prove patchBE4At1024 by
  mp_vcgen
  all_goals
    simp only [patchBE4At1024.Pre, patchBE4At1024.Post, Scalar.toNat_u64, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *
  case post =>
    have hbyte : ∀ (k x : UInt64), k.toNat < 64 →
        ((x >>> k) &&& 255).toUInt8 = UInt8.ofNat (x.toNat / 2 ^ k.toNat % 256) := by
      intro k x hk
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
        UInt64.reduceToNat, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow,
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
    have h0 := hbyte 24 val (by decide)
    have h1 := hbyte 16 val (by decide)
    have h2 := hbyte 8 val (by decide)
    have h3 : (val &&& 255).toUInt8 = UInt8.ofNat (val.toNat % 256) := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.reduceToNat,
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
    simp only [UInt64.reduceToNat] at h0 h1 h2
    rw [h0, h1, h2, h3]
    exact patchBE4At1024_list ⟨by omega, by omega⟩
  all_goals
    have hand : ∀ n : Nat, n &&& 255 < 256 := fun n =>
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    simp only [UInt64.toNat_and, UInt64.reduceToNat] at *
    have := hand (val >>> 24).toNat
    have := hand (val >>> 16).toNat
    have := hand (val >>> 8).toNat
    have := hand val.toNat
    omega

/- Find the NUL-terminated entry name length in `dentBuf[start..<stop]`. Returns `ok nameLen`
when a non-empty NUL-terminated name is found strictly before `stop`, or `err ()` otherwise. -/
set_option mp.autoProve false in
private mp def findDirentNameLen (dentBuf : &Arr UInt8 512) (start stop : usize)
    requires start < stop ∧ stop ≤ 512
    ensures
      (∀ n, result = ok n →
        1 ≤ n ∧ start + n < stop ∧
        (∀ k, k < n → dentBuf.toList[start + k]? ≠ some 0) ∧
        dentBuf.toList[start + n]? = some 0) ∧
      (result = err () →
        ∀ name rest,
          Parser.splitByte 0 ((dentBuf.toList.drop start).take (stop - start)) = some (name, rest) →
          name = []) :
    Result Unit usize := do
  let mut nameLen : usize := 0
  let mut found := false
  for k in 0...<512 invariant pref _ =>
      nameLen' ≤ min pref.length (stop - start) ∧
      (∀ j, j < nameLen' → dentBuf.toList[start + j]? ≠ some 0) ∧
      (found' = true → start + nameLen' < stop ∧ dentBuf.toList[start + nameLen']? = some 0) ∧
      (found' = false → nameLen' = min pref.length (stop - start)) do
    if !found && start + k < stop then
      if dentBuf[start + k] == 0 then
        nameLen := k
        found := true
      else
        nameLen := k + 1
  if !found || nameLen == 0 then
    return err ()
  return ok nameLen

/-- If `splitByte 0 l = some (name, rest)`, then `l[name.length]? = some 0` and every byte
before `name.length` is non-zero. -/
private theorem splitByte_zero_pos :
    ∀ (l name rest : List UInt8),
      Parser.splitByte 0 l = some (name, rest) →
      name.length < l.length ∧
        (∀ j, j < name.length → l[j]? ≠ some 0) ∧
        l[name.length]? = some 0
  | [], _, _, h => by simp [Parser.splitByte] at h
  | b :: bs, name, rest, h => by
    simp only [Parser.splitByte] at h
    split at h
    · next hb =>
      simp only [beq_iff_eq] at hb
      subst hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, fun j hj => by simp at hj, by simp⟩
    · next hb =>
      cases hrec : Parser.splitByte 0 bs with
      | none => simp [hrec] at h
      | some p =>
        rcases p with ⟨n', r'⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih := splitByte_zero_pos bs n' r' hrec
        refine ⟨by
          simp only [List.length_cons]
          omega, ?_, by simpa using ih.2.2⟩
        intro j hj
        cases j with
        | zero =>
          intro heq
          simp only [List.getElem?_cons_zero, Option.some.injEq] at heq
          exact hb (by simp [heq])
        | succ j' =>
          have hj' : j' < n'.length := by
            simp only [List.length_cons] at hj
            omega
          simpa using ih.2.1 j' hj'

/-- Conversely, the first zero index `n` determines `splitByte 0 l` uniquely as `(l.take n, ...)`. -/
private theorem splitByte_zero_unique {l name rest : List UInt8} {n : Nat}
    (h : Parser.splitByte 0 l = some (name, rest) ∧
      n < l.length ∧ (∀ j, j < n → l[j]? ≠ some 0) ∧ l[n]? = some 0) :
    name = l.take n := by
  have hsp := splitByte_zero_pos l name rest h.1
  have hlen : name.length = n := by
    rcases Nat.lt_trichotomy name.length n with hlt | heq | hgt
    · exact absurd hsp.2.2 (h.2.2.1 name.length hlt)
    · exact heq
    · exact absurd h.2.2.2 (hsp.2.1 n hgt)
  have hpref : ∀ (xs ns rs : List UInt8),
      Parser.splitByte 0 xs = some (ns, rs) → ns = xs.take ns.length := by
    intro xs
    induction xs with
    | nil =>
      intro ns rs hs
      simp [Parser.splitByte] at hs
    | cons b bs ih =>
      intro ns rs hs
      simp only [Parser.splitByte] at hs
      split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        rfl
      · cases hr : Parser.splitByte 0 bs with
        | none => simp [hr] at hs
        | some p =>
          rcases p with ⟨n', r'⟩
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          simp only [List.length_cons, List.take_succ_cons, List.cons.injEq, true_and]
          exact ih n' r' hr
  rw [← hlen]
  exact hpref l name rest h.1

mp prove findDirentNameLen by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [findDirentNameLen.Pre, findDirentNameLen.Post, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, length_range_usize, decide_eq_true_eq,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true, Bool.true_eq_false,
      beq_iff_eq, beq_eq_false_iff_ne] at *
  all_goals try contradiction
  mp_case loop_entry =>
    refine ⟨by omega, (fun j hj => by omega), (fun hf => by cases hf), (fun _ => by simp)⟩
  mp_case loop_step =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | (have hnl_eq : nameLen' = pref.length := by
         have hm := hinv.2.2.2 ‹found' = false›
         rwa [Nat.min_eq_left (by omega)] at hm
       refine ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, (fun j hj => hinv.2.1 j (by omega)),
         (fun _ => ⟨by omega, ?_⟩), (fun hf => by cases hf)⟩
       rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList]
       exact congrArg some ‹dentBuf[start + pref.length] = 0›)
    | (have hnl_eq : nameLen' = pref.length := by
         have hm := hinv.2.2.2 ‹found' = false›
         rwa [Nat.min_eq_left (by omega)] at hm
       refine ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, ?_, (fun hf => by simp_all), (fun _ => ?_)⟩
       · intro j hj
         by_cases hjp : j < pref.length
         · exact hinv.2.1 j (by omega)
         · have hjeq : j = pref.length := by omega
           subst hjeq
           rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList]
           intro heq
           exact ‹¬dentBuf[start + pref.length] = 0› (Option.some.inj heq)
       · exact (Nat.min_eq_left (by omega)).symm)
    | (refine ⟨by have := hinv.1; omega,
         hinv.2.1, hinv.2.2.1, fun hf => ?_⟩
       have hmin := hinv.2.2.2 hf
       have hge : stop - start ≤ pref.length := by
         by_cases hlt : start + pref.length < stop
         · exfalso
           first
           | exact ‹¬found' = false› hf
           | exact ‹¬start + pref.length < stop› hlt
         · omega
       rw [Nat.min_eq_right hge] at hmin
       rw [Nat.min_eq_right (by omega)]
       exact hmin)
  mp_case loop_exit =>
    refine ⟨?_, ?_⟩
    · intro n hn
      cases hn <;> {
        have hfound : found' = true := by
          cases found' <;> simp_all
        have hf := hinv.2.2.1 hfound
        exact ⟨by omega, hf.1, hinv.2.1, hf.2⟩ }
    · intro herr name rest hsp
      cases herr <;> {
        cases hf : found' with
        | true =>
          have hn0 : nameLen' = 0 := by simp_all
          have hzero := (hinv.2.2.1 hf).2
          rw [hn0, Nat.add_zero] at hzero
          have h0 : ((dentBuf.toList.drop start).take (stop - start))[0]? = some 0 := by
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            exact hzero
          have hsp_pos := splitByte_zero_pos _ name rest hsp
          cases hname : name with
          | nil => rfl
          | cons _ _ =>
            exfalso
            have := hsp_pos.2.1 0 (by simp [hname])
            exact this h0
        | false =>
          exfalso
          have hsp_pos := splitByte_zero_pos _ name rest hsp
          have hlt : name.length < stop - start := by
            have hl := hsp_pos.1
            simp only [List.length_take, List.length_drop, Vector.length_toList] at hl
            omega
          have hnl : nameLen' = stop - start := by
            have := hinv.2.2.2 hf
            omega
          have hne := hinv.2.1 name.length (by omega)
          have hzero := hsp_pos.2.2
          rw [List.getElem?_take_of_lt hlt, List.getElem?_drop] at hzero
          exact hne hzero }
  all_goals first | trivial | omega

/-- `Parser.take n bs = some (pref, rest)` implies `n ≤ bs.length` and `rest = bs.drop n`. -/
private theorem parser_take_eq {n : Nat} {bs pref rest : List UInt8}
    (h : Parser.take n bs = some (pref, rest)) :
    n ≤ bs.length ∧ pref = bs.take n ∧ rest = bs.drop n := by
  unfold Parser.take at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by assumption, h.1.symm, h.2.symm⟩
  · cases h

/-- `Parser.mapP decodeLE (Parser.take k) bs = some (v, rest)` implies `k ≤ bs.length`,
`v = decodeLE (bs.take k)`, and `rest = bs.drop k`. -/
private theorem parser_leK_eq {k v : Nat} {bs rest : List UInt8}
    (h : Parser.mapP decodeLE (Parser.take k) bs = some (v, rest)) :
    k ≤ bs.length ∧ v = decodeLE (bs.take k) ∧ rest = bs.drop k := by
  unfold Parser.mapP at h
  cases ht : Parser.take k bs with
  | none => simp [ht] at h
  | some p =>
    rcases p with ⟨pref, r⟩
    simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hte := parser_take_eq ht
    exact ⟨hte.1, by rw [hte.2.1], hte.2.2⟩

/-- `Parser.u8 bs = some (b, rest)` implies `1 ≤ bs.length` and `rest = bs.drop 1`. -/
private theorem parser_u8_eq {bs rest : List UInt8} {b : UInt8}
    (h : Parser.u8 bs = some (b, rest)) :
    1 ≤ bs.length ∧ rest = bs.drop 1 := by
  cases bs with
  | nil => simp [Parser.u8] at h
  | cons a tl =>
    simp only [Parser.u8, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨by simp, rfl⟩

/-- `parseOneDirent64` strictly decreases the remaining byte length. -/
private theorem parseOneDirent64_rest_lt {bs rest : List UInt8} {d : Sftp.Dirent64}
    (hp : Sftp.parseOneDirent64 bs = some (d, rest)) :
    rest.length < bs.length := by
  unfold Sftp.parseOneDirent64 at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  rcases hp with ⟨⟨_, r1⟩, h1, ⟨_, r2⟩, h2, ⟨reclen, r3⟩, h3, ⟨_, r4⟩, h4, hrest⟩
  have e1 := parser_leK_eq h1
  have e2 := parser_leK_eq h2
  have e3 := parser_leK_eq h3
  have e4 := parser_u8_eq h4
  split at hrest
  · next hrc =>
    simp only [Option.bind_eq_some_iff] at hrest
    rcases hrest with ⟨⟨_, r5⟩, h5, ⟨_, _⟩, _, hret⟩
    split at hret
    · cases hret
    · simp only [Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨_, rfl⟩
      have e5 := parser_take_eq h5
      rw [e5.2.2, e4.2, e3.2.2, e2.2.2, e1.2.2]
      simp only [List.length_drop]
      omega
  · cases hrest

/-- Fuel independence of `parseDirents64Aux` once `fuel ≥ bs.length`. -/
private theorem parseDirents64Aux_fuel_irrel :
    ∀ (f1 f2 : Nat) (bs : List UInt8),
      bs.length ≤ f1 → bs.length ≤ f2 →
      Sftp.parseDirents64Aux f1 bs = Sftp.parseDirents64Aux f2 bs
  | f1, f2, [], _, _ => by
    cases f1 <;> cases f2 <;> rfl
  | 0, _, _ :: _, h1, _ => by
    simp at h1
  | _, 0, _ :: _, _, h2 => by
    simp at h2
  | f1 + 1, f2 + 1, b :: bs, h1, h2 => by
    simp only [Sftp.parseDirents64Aux]
    cases hp : Sftp.parseOneDirent64 (b :: bs) with
    | none => rfl
    | some p =>
      rcases p with ⟨d, rest⟩
      have hlt := parseOneDirent64_rest_lt hp
      have ih := parseDirents64Aux_fuel_irrel f1 f2 rest (by omega) (by omega)
      simp only [ih]

/-- Unfolding one step of `parseDirents64` on a non-empty buffer. -/
private theorem parseDirents64_step {bs : List UInt8} (hne : bs ≠ []) :
    Sftp.parseDirents64 bs =
      match Sftp.parseOneDirent64 bs with
      | some (d, rest) => (Sftp.parseDirents64 rest).map (d :: ·)
      | none => none := by
  cases h : bs with
  | nil => exact absurd h hne
  | cons b tl =>
    unfold Sftp.parseDirents64
    simp only [List.length_cons, Sftp.parseDirents64Aux]
    cases hp : Sftp.parseOneDirent64 (b :: tl) with
    | none => rfl
    | some p =>
      rcases p with ⟨d, rest⟩
      have hlt := parseOneDirent64_rest_lt hp
      simp only [List.length_cons] at hlt
      have ih := parseDirents64Aux_fuel_irrel tl.length rest.length rest (by omega) (Nat.le_refl _)
      simp only [ih]

/-- Little-endian 2-byte `d_reclen` value at offset `pos + 16` of `dentBuf`. -/
private abbrev direntReclenAt (dentBuf : Vector UInt8 512) (pos : Nat) : Nat :=
  (dentBuf.toList[pos + 16]?.getD 0).toNat + (dentBuf.toList[pos + 17]?.getD 0).toNat * 256

/-- Proof-only outcome of parsing one `linux_dirent64` record at offset `pos` in `dentBuf`. -/
private structure ParsedDirentAt (dentBuf : Vector UInt8 512) (nb pos : Nat)
    (d : Sftp.Dirent64) (rest : List UInt8) : Prop where
  /-- Offset plus 20 fits within `nb`. -/
  hmin : pos + dirent64MinRecLen ≤ nb
  /-- `d_reclen` at `pos + 16` is at least `dirent64MinRecLen`. -/
  hrc_ge : dirent64MinRecLen ≤ direntReclenAt dentBuf pos
  /-- Record fits within `nb`. -/
  hrc_le : pos + direntReclenAt dentBuf pos ≤ nb
  /-- Remaining slice begins at `pos + d_reclen`. -/
  hrest : rest = (dentBuf.toList.take nb).drop (pos + direntReclenAt dentBuf pos)
  /-- Entry name is NUL-terminated within the name field and non-empty. -/
  hsplit : ∃ pad,
    Parser.splitByte 0 ((dentBuf.toList.drop (pos + 19)).take (direntReclenAt dentBuf pos - 19)) =
      some (d.name, pad) ∧ d.name ≠ []

/-- Little-endian 2-byte `d_reclen` decoded from `((dentBuf.take nb).drop pos).drop 16`
equals `direntReclenAt dentBuf pos`. -/
private theorem parseDirent64_reclen_eq {dentBuf : Vector UInt8 512} {nb pos rc : Nat}
    {r3 : List UInt8}
    (h : nb ≤ 512 ∧ pos + 18 ≤ nb ∧
      Parser.le2 (((dentBuf.toList.take nb).drop pos).drop 16) = some (rc, r3)) :
    rc = direntReclenAt dentBuf pos := by
  have hnb := h.1
  have h18 := h.2.1
  have e3 := parser_leK_eq h.2.2
  have htake2 : (((dentBuf.toList.take nb).drop pos).drop 16).take 2 =
      [dentBuf[pos + 16]'(by omega), dentBuf[pos + 17]'(by omega)] := by
    apply List.ext_getElem (by
      simp only [List.length_take, List.length_drop, Vector.length_toList, List.length_cons,
        List.length_nil]
      omega)
    intro i hi1 _
    match i with
    | 0 => simp [List.getElem_take, List.getElem_drop]
    | 1 => simp [List.getElem_take, List.getElem_drop]
    | _ + 2 =>
      simp only [List.length_take, List.length_drop, Vector.length_toList] at hi1
      omega
  rw [e3.2.1, htake2]
  simp only [direntReclenAt, List.getElem?_eq_getElem (show pos + 16 < dentBuf.toList.length by
      simp only [Vector.length_toList]
      omega),
    List.getElem?_eq_getElem (show pos + 17 < dentBuf.toList.length by
      simp only [Vector.length_toList]
      omega), Option.getD_some, Vector.getElem_toList, decodeLE, decodeBE, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
  omega

/-- Extracting `d_reclen`, `d.name`, and `rest` from `parseOneDirent64 ((dentBuf.take nb).drop pos)`. -/
private theorem parseOneDirent64_at {dentBuf : Vector UInt8 512} {nb pos : Nat}
    {d : Sftp.Dirent64} {rest : List UInt8}
    (h : nb ≤ 512 ∧ pos ≤ nb ∧
      Sftp.parseOneDirent64 ((dentBuf.toList.take nb).drop pos) = some (d, rest)) :
    ParsedDirentAt dentBuf nb pos d rest := by
  have hnb := h.1
  have hpos := h.2.1
  have hp := h.2.2
  let slice := (dentBuf.toList.take nb).drop pos
  have hslen : slice.length = nb - pos := by
    simp only [slice, List.length_drop, List.length_take, Vector.length_toList]
    omega
  unfold Sftp.parseOneDirent64 at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  rcases hp with ⟨⟨_, r1⟩, h1, ⟨_, r2⟩, h2, ⟨rc, r3⟩, h3, ⟨_, r4⟩, h4, hrest⟩
  have e1 := parser_leK_eq h1
  rw [e1.2.2] at h2
  have e2 := parser_leK_eq h2
  rw [e2.2.2, List.drop_drop] at h3
  have e3 := parser_leK_eq h3
  rw [e3.2.2, List.drop_drop] at h4
  have e4 := parser_u8_eq h4
  have hge19 : 19 ≤ slice.length := by
    have h4len := e4.1
    simp only [List.drop_drop, List.length_drop, List.length_take, Vector.length_toList] at h4len
    omega
  have hrc_eq : rc = direntReclenAt dentBuf pos :=
    parseDirent64_reclen_eq ⟨hnb, by omega, h3⟩
  split at hrest
  · next hrc_b =>
    simp only [Option.bind_eq_some_iff] at hrest
    rcases hrest with ⟨⟨nameField, rest'⟩, h5, ⟨name, pad⟩, hsp, hret⟩
    split at hret
    · cases hret
    · next hne =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨rfl, rfl⟩
      rw [e4.2, List.drop_drop] at h5
      have e5 := parser_take_eq h5
      have hrc_min : 20 ≤ rc := by
        simpa [Sftp.dirent64MinRecLen] using hrc_b.1
      have hrc_le_slice : rc ≤ nb - pos := by
        rw [← hslen]
        exact hrc_b.2
      have hnf : (slice.drop 19).take (rc - 19) =
          (dentBuf.toList.drop (pos + 19)).take (rc - 19) := by
        apply List.ext_getElem (by
          simp only [List.length_take, List.length_drop, Vector.length_toList, hslen]
          omega)
        intro i hi1 _
        simp [slice, List.getElem_take, List.getElem_drop, Nat.add_assoc]
      have hhdr : Sftp.dirent64HeaderLen = 19 := rfl
      rw [hhdr] at e5
      rw [e5.2.1, hnf, hrc_eq] at hsp
      exact {
        hmin := by simpa [Sftp.dirent64MinRecLen] using (show pos + 20 ≤ nb by omega)
        hrc_ge := by simpa [Sftp.dirent64MinRecLen] using (show 20 ≤ direntReclenAt dentBuf pos by omega)
        hrc_le := by omega
        hrest := by
          rw [e5.2.2, List.drop_drop, List.drop_drop]
          congr 1
          omega
        hsplit := ⟨pad, hsp, by simpa [List.isEmpty_iff] using hne⟩
      }
  · cases hrest

/-- Bundled state for proving one iteration of `encodeSftpReaddirName` against `parseDirents64`. -/
private structure DirentStepCtx where
  /-- Input `getdents64` buffer. -/
  dentBuf : Vector UInt8 512
  /-- Number of valid bytes returned by `getdents64`. -/
  nb : Nat
  /-- Current byte offset in `dentBuf`. -/
  pos : Nat
  /-- Encoded `d_reclen` read at `pos + 16`. -/
  reclen : Nat
  /-- Entry name length found by `findDirentNameLen`. -/
  nameLen : Nat
  /-- Already-decoded prefix entries. -/
  prefixDs : List Sftp.Dirent64
  /-- Remaining unparsed entries from `pos`. -/
  suffixDs : List Sftp.Dirent64
  /-- `nb` is within the 512-byte buffer. -/
  hnb : nb ≤ 512
  /-- `pos < nb`. -/
  hpos_lt : pos < nb
  /-- `reclen` equals the little-endian uint16 at `pos + 16`. -/
  hrc_def : ∀ (h16 : pos + 16 < 512) (h17 : pos + 17 < 512),
    reclen = (dentBuf[pos + 16]'h16).toNat + (dentBuf[pos + 17]'h17).toNat * 256
  /-- Remaining slice parses to `suffixDs`. -/
  hsuf : Sftp.parseDirents64 ((dentBuf.toList.take nb).drop pos) = some suffixDs
  /-- `findDirentNameLen` succeeded with `nameLen`. -/
  hname_ok : 1 ≤ nameLen ∧ pos + 19 + nameLen < pos + reclen ∧
    (∀ k, k < nameLen → dentBuf.toList[pos + 19 + k]? ≠ some 0) ∧
    dentBuf.toList[pos + 19 + nameLen]? = some 0

/-- Named outcome for `dirent_step_advance`. This is proof-only evidence. -/
private structure DirentStepOutcome (c : DirentStepCtx) (d : Sftp.Dirent64)
    (tail : List Sftp.Dirent64) : Prop where
  /-- `suffixDs` decomposes as `d :: tail`. -/
  hsuf_eq : c.suffixDs = d :: tail
  /-- `d.name` equals the `nameLen` bytes at `pos + 19`. -/
  hdname : d.name = (c.dentBuf.toList.drop (c.pos + 19)).take c.nameLen
  /-- Remaining slice from `pos + reclen` parses to `tail`. -/
  htail : Sftp.parseDirents64 ((c.dentBuf.toList.take c.nb).drop (c.pos + c.reclen)) = some tail

/-- One valid `encodeSftpReaddirName` iteration advances `suffixDs = d :: tail` and appends
`d.name` as `⟨d.name, d.name, {}⟩`. -/
private theorem dirent_step_advance (c : DirentStepCtx) :
    ∃ d tail, DirentStepOutcome c d tail := by
  have hnb := c.hnb
  have hpos_lt := c.hpos_lt
  have hne : (c.dentBuf.toList.take c.nb).drop c.pos ≠ [] := by
    intro heq
    have hl := congrArg List.length heq
    simp only [List.length_drop, List.length_take, Vector.length_toList, List.length_nil] at hl
    omega
  have hstep := parseDirents64_step hne
  rw [c.hsuf] at hstep
  cases hp : Sftp.parseOneDirent64 ((c.dentBuf.toList.take c.nb).drop c.pos) with
  | none =>
    rw [hp] at hstep
    cases hstep
  | some p =>
    rcases p with ⟨d, rest⟩
    rw [hp] at hstep
    dsimp only at hstep
    cases ht : Sftp.parseDirents64 rest with
    | none =>
      rw [ht] at hstep
      cases hstep
    | some tail =>
      rw [ht] at hstep
      simp only [Option.map_some, Option.some.injEq] at hstep
      have hat := parseOneDirent64_at ⟨hnb, by omega, hp⟩
      have hmin := hat.hmin
      have hrc_ge := hat.hrc_ge
      have hrc_le := hat.hrc_le
      simp only [dirent64MinRecLen] at hmin hrc_ge
      have hrc_eq : c.reclen = direntReclenAt c.dentBuf c.pos := by
        rw [c.hrc_def (by omega) (by omega)]
        simp only [direntReclenAt, List.getElem?_eq_getElem (show c.pos + 16 < c.dentBuf.toList.length by
            simp only [Vector.length_toList]
            omega),
          List.getElem?_eq_getElem (show c.pos + 17 < c.dentBuf.toList.length by
            simp only [Vector.length_toList]
            omega), Option.getD_some, Vector.getElem_toList]
      rcases hat.hsplit with ⟨pad, hsp, _⟩
      have hname_lt : c.pos + 19 + c.nameLen < c.pos + c.reclen := c.hname_ok.2.1
      rw [← hrc_eq] at hrc_ge hrc_le
      have hlen_sub :
          c.nameLen < ((c.dentBuf.toList.drop (c.pos + 19)).take (c.reclen - 19)).length := by
        simp only [List.length_take, List.length_drop, Vector.length_toList]
        omega
      have hdn : d.name =
          ((c.dentBuf.toList.drop (c.pos + 19)).take (c.reclen - 19)).take c.nameLen := by
        apply splitByte_zero_unique
        refine ⟨by rwa [hrc_eq], hlen_sub, ?_, ?_⟩
        · intro j hj
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          exact c.hname_ok.2.2.1 j hj
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          exact c.hname_ok.2.2.2
      rw [List.take_take, Nat.min_eq_left (by omega)] at hdn
      refine ⟨d, tail, ⟨hstep, hdn, ?_⟩⟩
      rw [hat.hrest, ← hrc_eq] at ht
      exact ht

/-- Contradiction lemma: when `parseDirents64` succeeds at `pos < nb`, the record bounds and
`findDirentNameLen` cannot fail. -/
private theorem dirent_step_not_stop {dentBuf : Vector UInt8 512} {nb pos : Nat}
    {suffixDs : List Sftp.Dirent64}
    (h : nb ≤ 512 ∧ pos < nb ∧
      Sftp.parseDirents64 ((dentBuf.toList.take nb).drop pos) = some suffixDs) :
    ∃ d rest, ParsedDirentAt dentBuf nb pos d rest := by
  have hnb := h.1
  have hpos := h.2.1
  have hne : (dentBuf.toList.take nb).drop pos ≠ [] := by
    intro heq
    have hl := congrArg List.length heq
    simp only [List.length_drop, List.length_take, Vector.length_toList, List.length_nil] at hl
    omega
  have hstep := parseDirents64_step hne
  rw [h.2.2] at hstep
  cases hp : Sftp.parseOneDirent64 ((dentBuf.toList.take nb).drop pos) with
  | none =>
    rw [hp] at hstep
    cases hstep
  | some p =>
    rcases p with ⟨d, rest⟩
    exact ⟨d, rest, parseOneDirent64_at ⟨hnb, by omega, hp⟩⟩

/-- Helper relating `buf1` (after patching `bodyLen` at offset `0`) to header and payload slices. -/
private theorem readdir_patch_mid {buf0 buf1 : Vector UInt8 1024} {reqId : UInt32}
    {entries : List Sftp.NameEntry} {total : Nat}
    (h : 13 ≤ total ∧ total ≤ 1024 ∧
      buf0.toList.take total =
        Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId.toNat ++
          Parser.fmtBE 4 0 ++ Sftp.encodeEntries entries ∧
      buf1.toList = buf0.toList.take 0 ++ Parser.fmtBE 4 (total - 4) ++ buf0.toList.drop 4) :
    buf1.toList.take 9 =
        Parser.fmtBE 4 (total - 4) ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId.toNat ∧
      (buf1.toList.drop 13).take (total - 13) = Sftp.encodeEntries entries := by
  have h13 := h.1
  have h1024 := h.2.1
  have htake0 := h.2.2.1
  have hb1 := h.2.2.2
  have h4 := fmtBE4_len 0
  have h4t := fmtBE4_len (total - 4)
  have h4r := fmtBE4_len reqId.toNat
  have hdrop13 : (buf0.toList.take total).drop 13 = Sftp.encodeEntries entries := by
    rw [htake0, List.drop_append]
    have hpre : (Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId.toNat ++
        Parser.fmtBE 4 0).length = 13 := by
      simp [h4, h4r]
    rw [List.drop_eq_nil_of_le (by omega), hpre, Nat.sub_self, List.drop_zero, List.nil_append]
  have hmid49 : ((buf0.toList.take total).drop 4).take 5 =
      [Sftp.fxpName] ++ Parser.fmtBE 4 reqId.toNat := by
    rw [htake0]
    simp only [List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), h4, Nat.sub_self, List.drop_zero,
      List.nil_append, ← List.append_assoc,
      List.take_append_of_le_length (by simp [h4r])]
    exact List.take_of_length_le (by simp [h4r])
  refine ⟨?_, ?_⟩
  · rw [hb1]
    simp only [List.take_zero, List.nil_append]
    rw [List.take_append, h4t, List.take_of_length_le (by omega), List.append_assoc]
    congr 1
    have h5 : (buf0.toList.drop 4).take 5 = ((buf0.toList.take total).drop 4).take 5 := by
      apply List.ext_getElem (by
        simp only [List.length_take, List.length_drop, Vector.length_toList]
        omega)
      intro i hi1 _
      simp [List.getElem_take, List.getElem_drop]
    rw [h5, hmid49]
  · rw [hb1]
    simp only [List.take_zero, List.nil_append]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), h4t, List.nil_append, List.drop_drop,
      show 4 + (13 - 4) = 13 by decide, ← hdrop13]
    apply List.ext_getElem (by
      simp only [List.length_take, List.length_drop, Vector.length_toList]
      omega)
    intro i hi1 _
    simp [List.getElem_take, List.getElem_drop]

/-- Patching `bodyLen` at offset `0` and `count` at offset `9` turns the streamed `FXP_NAME`
buffer into `Sftp.encodeSftp (.name reqId entries)`. -/
private theorem readdir_patch_eq {buf0 buf1 buf2 : Vector UInt8 1024} {reqId : UInt32}
    {entries : List Sftp.NameEntry} {total : Nat}
    (h : 13 ≤ total ∧ total ≤ 1024 ∧ entries.length < 2 ^ 32 ∧
      buf0.toList.take total =
        Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId.toNat ++
          Parser.fmtBE 4 0 ++ Sftp.encodeEntries entries ∧
      buf1.toList = buf0.toList.take 0 ++ Parser.fmtBE 4 (total - 4) ++ buf0.toList.drop 4 ∧
      buf2.toList = buf1.toList.take 9 ++ Parser.fmtBE 4 entries.length ++ buf1.toList.drop 13) :
    buf2.toList.take total = Sftp.encodeSftp (.name (UInt32.ofNat reqId.toNat) entries) := by
  have h13 := h.1
  have h1024 := h.2.1
  have htake0 := h.2.2.2.1
  have hb1 := h.2.2.2.2.1
  have hb2 := h.2.2.2.2.2
  have hmid := readdir_patch_mid ⟨h13, h1024, htake0, hb1⟩
  have hlen_enc : (Sftp.encodeEntries entries).length = total - 13 := by
    have hl := congrArg List.length htake0
    simp only [List.length_take, Vector.length_toList, List.length_append, List.length_singleton,
      fmtBE4_len] at hl
    omega
  have h9 : (buf1.toList.take 9).length = 9 := by
    rw [hmid.1]
    simp
  have hfmt_take : (Parser.fmtBE 4 entries.length).take (total - 9) =
      Parser.fmtBE 4 entries.length :=
    List.take_of_length_le (by
      rw [fmtBE4_len]
      omega)
  rw [hb2, List.append_assoc, List.take_append, h9, List.take_take, Nat.min_eq_right (by omega),
    hmid.1, List.take_append, fmtBE4_len, hfmt_take,
    show total - 9 - 4 = total - 13 by omega, hmid.2]
  simp only [Sftp.encodeSftp, Sftp.encodeSftpBody, Parser.fmtLengthPrefixed, List.append_assoc]
  have hbl : ([Sftp.fxpName] ++ (Parser.fmtBE 4 (UInt32.ofNat reqId.toNat).toNat ++
      (Parser.fmtBE 4 entries.length ++ Sftp.encodeEntries entries))).length = total - 4 := by
    simp only [List.length_append, List.length_singleton, fmtBE4_len, hlen_enc]
    omega
  rw [hbl]
  simp only [UInt32.ofNat_toNat]

/-- Appending one `Dirent64` distributes through `Sftp.encodeEntries ∘ direntsToSftpEntries`. -/
private theorem encodeEntries_dirents_append (ps : List Sftp.Dirent64) (d : Sftp.Dirent64) :
    Sftp.encodeEntries (direntsToSftpEntries (ps ++ [d])) =
      Sftp.encodeEntries (direntsToSftpEntries ps) ++ Sftp.encodeEntries [⟨d.name, d.name, {}⟩] := by
  induction ps with
  | nil => simp [direntsToSftpEntries, Sftp.encodeEntries]
  | cons x xs ih =>
    simp only [List.cons_append, direntsToSftpEntries, List.map_cons, Sftp.encodeEntries,
      List.append_assoc] at ih ⊢
    rw [ih]

/- Write the 13-byte `FXP_NAME` header placeholder `(0, fxpName, reqId, 0)` into `w`. -/
set_option mp.autoProve false in
private mp def writeReaddirHdr (w : &mut Writer UInt8) (reqId : UInt32)
    requires w.pos = 0 ∧ 13 ≤ w.end
    ensures w'.bytes =
      Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId ++ Parser.fmtBE 4 0 ∧
      w'.pos = 13 ∧ w'.end = w.end : Unit := do
  Codec.writeBE4 (&mut w) 0
  Codec.writeU8 (&mut w) fxpName
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 0

mp prove writeReaddirHdr by
  mp_vcgen
  all_goals
    simp only [writeReaddirHdr.Pre, writeReaddirHdr.Post,
      Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
      Slice.toList_toVector, Vector.length_toList, Scalar.toNat_u64, Scalar.bound_u64,
      UInt32.toNat_toUInt64, sizeMax, Nat.sub_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try have := reqId.toNat_lt_size
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  case post =>
    rcases h_writeBE4 with ⟨⟨hw1, hlo1, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨hw2, hlo2, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨hw3, hlo3, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨hw4, hlo4, _⟩, _⟩
    simp_all [written, Sftp.fxpName, UInt32.toNat_toUInt64, List.take_zero, List.append_assoc]

/- Append one SFTP `FXP_NAME` entry `(name, name, empty attrs)` to `w`. -/
set_option mp.autoProve false in
private mp def writeReaddirEntry (w : &mut Writer UInt8) (name : &[UInt8])
    requires w.pos + 12 + 2 * name.len ≤ w.end
    ensures w'.bytes =
      w.bytes ++ Sftp.encodeEntries [⟨name.toList, name.toList, {}⟩] ∧
      w'.pos = w.pos + 12 + 2 * name.len ∧ w'.end = w.end : Unit := do
  Codec.writeLengthPrefixed (&mut w) name
  Codec.writeLengthPrefixed (&mut w) name
  Codec.writeBE4 (&mut w) 0

mp prove writeReaddirEntry by
  mp_vcgen
  all_goals try have := name.bounded
  all_goals
    simp only [writeReaddirEntry.Pre, writeReaddirEntry.Post,
      Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
      Codec.writeBE4.Pre, Codec.writeBE4.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
      Slice.toList_toVector, Vector.length_toList, Scalar.toNat_u64, Scalar.bound_u64, sizeMax,
      Nat.sub_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  case post =>
    rcases h_writeLengthPrefixed with ⟨⟨hw1, hlo1, _⟩, _⟩
    rcases h_writeLengthPrefixed_2 with ⟨⟨hw2, hlo2, _⟩, _⟩
    rcases h_writeBE4 with ⟨⟨hw3, hlo3, _⟩, _⟩
    simp_all [written, Sftp.encodeEntries, Sftp.encodeSshBytes, Sftp.encodeAttrs,
      Sftp.FileAttrs.flags, Sftp.flagsOf, Sftp.encOpt, List.append_assoc] <;> omega

/-- Loop-step helper for `encodeSftpReaddirName`: connects `writeReaddirEntry` output to the
accumulated `Sftp.encodeEntries (direntsToSftpEntries (pDs ++ [d]))` prefix. -/
private theorem readdir_step_written {v0 v1 v2 v3 name : List UInt8} {lo0 lo1 lo2 lo3 reqId : Nat}
    {pDs : List Sftp.Dirent64} {d : Sftp.Dirent64}
    (hpre :
      (List.take lo3 v2 = List.take lo2 v3 ++ Sftp.encodeEntries [⟨name, name, {}⟩]) ∧
      (List.take lo0 v0 =
        Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId ++ Parser.fmtBE 4 0 ++
          Sftp.encodeEntries (direntsToSftpEntries pDs)) ∧
      lo2 = lo0 ∧ lo1 = lo3)
    (hpost : v1 = v2 ∧ v3 = v0 ∧ name = d.name) :
    List.take lo1 v1 =
      Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId ++ Parser.fmtBE 4 0 ++
        Sftp.encodeEntries (direntsToSftpEntries (pDs ++ [d])) := by
  rw [hpre.2.2.2, hpost.1, hpre.1, hpre.2.2.1, hpost.2.1, hpre.2.1, hpost.2.2,
    List.append_assoc, ← encodeEntries_dirents_append]

/-- Backward-chaining window-bound step for `encodeSftpReaddirName`. -/
private theorem readdir_advance_goal {lo_w hi_w lo_b hi_b lo_3 hi_3 lo' hi' p : Nat} {P : Prop}
    (hstep : lo_b = lo_3 + 12 + 2 * p ∧ hi_b = hi_3)
    (heq : (lo_w = lo_b ∧ hi_w = hi_b) ∧ (lo_3 = lo' ∧ hi_3 = hi'))
    (hbnd : 13 ≤ lo' + 12 + 2 * p ∧ lo' + 12 + 2 * p ≤ 1024 ∧ hi' = 1024)
    (hrest : (lo_w = lo' + 12 + 2 * p ∧ hi_w = hi' ∧ lo_3 = lo' ∧ lo_w = lo_b) → P) :
    13 ≤ lo_w ∧ lo_w ≤ 1024 ∧ hi_w = 1024 ∧ P := by
  refine ⟨by omega, by omega, by omega, hrest ⟨by omega, by omega, heq.2.1, heq.1.1⟩⟩

/-- Convert a `writeReaddirEntry` advance equation over a slice into the concrete byte count `b`. -/
private theorem readdir_entry_len {lo0 lo1 a b : Nat} {s : Slice UInt8} {v : Vector UInt8 512}
    (hlo : lo1 = lo0 + 12 + 2 * s.toList.length)
    (hs : s.toList = List.take b (List.drop a v.toList))
    (hle : a + b ≤ 512) : lo1 = lo0 + 12 + 2 * b := by
  rw [hlo, hs, List.length_take, List.length_drop, Vector.length_toList]
  omega

/-- Helper reduction `19 = 0 ↔ False` for simplifying `pos' + 19 = 0` slice guards. -/
private theorem eq_19_0 : (19 = 0) = False := by decide

/- Walk ALL `linux_dirent64` records in `dentBuf[0..<nb]` and encode a complete SFTP v3
`FXP_NAME` reply in `sftpOutBuf`, refining `Sftp.parseDirents64` and `Sftp.encodeSftp`. -/
set_option mp.autoProve false in
public mp def encodeSftpReaddirName (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
    (dentBuf : &Arr UInt8 512) (nb : usize)
    requires nb ≤ 512
    ensures result ≤ 1024 ∧
      (∀ ds, Sftp.parseDirents64 (dentBuf.toList.take nb) = some ds →
        sftpOutBuf'.toList.take result =
          Sftp.encodeSftp (.name (UInt32.ofNat reqId) (direntsToSftpEntries ds))) :
    usize := do
  let mut w := sftpOutBuf.writer
  writeReaddirHdr (&mut w) reqId
  let mut pos : usize := 0
  let mut count : UInt64 := 0
  let mut stopped := false
  for _ in 0...<26 invariant pref _ =>
      13 ≤ w'.pos ∧ w'.pos ≤ 1024 ∧ w'.end = 1024 ∧ pos' ≤ nb ∧ count'.toNat ≤ pref.length ∧
      20 * count'.toNat ≤ pos' ∧ w'.pos + 28 * count'.toNat ≤ 13 + 2 * pos' ∧
      (∀ ds, Sftp.parseDirents64 (dentBuf.toList.take nb) = some ds →
        stopped' = false ∧
        (pos' < nb → count'.toNat = pref.length) ∧
        ∃ prefixDs suffixDs,
          ds = prefixDs ++ suffixDs ∧
          prefixDs.length = count'.toNat ∧
          Sftp.parseDirents64 ((dentBuf.toList.take nb).drop pos') = some suffixDs ∧
          sftpOutBuf'.toList.take w'.pos =
            Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId.toNat ++
              Parser.fmtBE 4 0 ++ Sftp.encodeEntries (direntsToSftpEntries prefixDs)) do
    if !stopped && pos < nb then
      if pos + dirent64MinRecLen > nb then
        stopped := true
      else
        let r0 := dentBuf[pos + 16].toUsize
        let r1 := dentBuf[pos + 17].toUsize
        let reclen := r0 + r1 * 256
        if reclen < dirent64MinRecLen || pos + reclen > nb then
          stopped := true
        else
          match findDirentNameLen (&dentBuf) (pos + dirent64HeaderLen) (pos + reclen) with
          | err _ =>
            stopped := true
          | ok nameLen =>
            let nameStart := pos + dirent64HeaderLen
            if w.pos + 12 + 2 * nameLen ≤ 1024 then
              writeReaddirEntry (&mut w) (&dentBuf[nameStart...<nameStart + nameLen])
              pos := pos + reclen
              count := count + 1
            else
              stopped := true
  let total := w.pos
  if total ≥ 13 && total ≤ 1024 && count < 4294967296 then
    patchBE4At1024 (&mut sftpOutBuf) 0 (total - 4).toUInt64
    patchBE4At1024 (&mut sftpOutBuf) 9 count
  return total

mp prove encodeSftpReaddirName by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [encodeSftpReaddirName.Pre, encodeSftpReaddirName.Post,
      writeReaddirHdr.Pre, writeReaddirHdr.Post, writeReaddirEntry.Pre, writeReaddirEntry.Post,
      findDirentNameLen.Pre, findDirentNameLen.Post, patchBE4At1024.Pre, patchBE4At1024.Post,
      Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Slice.toList_toVector,
      Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64,
      Scalar.bound_u64, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
      sizeMax, length_range_usize, dirent64HeaderLen, dirent64MinRecLen,
      decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.false_eq_true, Bool.true_eq_false,
      Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left, Nat.add_eq_zero_iff, eq_19_0,
      and_false, false_and, and_self, ↓reduceIte] at *
  all_goals try contradiction
  -- Entry of the 26-iteration `getdents64` loop
  mp_case loop_entry =>
    rcases h_writeReaddirHdr with ⟨⟨hw1, hlo1, hhi1⟩, _⟩
    simp only [written] at hw1
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro ds hds
    refine ⟨by trivial, fun _ => by simp, [], ds, rfl, by simp,
      (by try simp only [List.drop_zero]; exact hds), ?_⟩
    simp_all [direntsToSftpEntries, Sftp.encodeEntries, List.append_assoc]
  -- Bounds and slice obligations
  mp_case obligation =>
    first
    | trivial
    | omega
    | (have := Window.inside ‹Window 0 1024›
       omega)
    | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  -- Loop step branches (bounds, stop on invalid record, done/stopped, advance, or obligation)
  mp_case loop_step =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    have hwin := Window.inside ‹Window 0 1024›
    try simp only [List.length_append, List.length_singleton]
    first
    | trivial
    | omega
    | exact ⟨by omega, by omega⟩
    | (have hfn := h_findDirentNameLen.1 _ h_findDirentNameLen_ok
       omega)
    | (have hpos_lt : pos' < nb := ‹pos' < nb›
       refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
       intro ds hds
       exfalso
       obtain ⟨hstop, _, _, sDs, _, _, hsuf, _⟩ := hinv.2.2.2.2.2.2.2 ds hds
       rcases dirent_step_not_stop ⟨h_pre.1, hpos_lt, hsuf⟩ with ⟨d, rest, hat⟩
       have hmin : pos' + 20 ≤ nb := hat.hmin
       have hrc_ge : 20 ≤ direntReclenAt dentBuf pos' := hat.hrc_ge
       have hrc_le := hat.hrc_le
       first
       | omega
       | (have hrc_eq : direntReclenAt dentBuf pos' =
              (dentBuf[pos' + 16]'(by omega)).toNat + (dentBuf[pos' + 17]'(by omega)).toNat * 256 := by
            simp only [direntReclenAt, List.getElem?_eq_getElem (show pos' + 16 < dentBuf.toList.length by
                simp only [Vector.length_toList]
                omega),
              List.getElem?_eq_getElem (show pos' + 17 < dentBuf.toList.length by
                simp only [Vector.length_toList]
                omega), Option.getD_some, Vector.getElem_toList]
          rcases hat.hsplit with ⟨pad, hsp, hne⟩
          first
          | omega
          | (rw [hrc_eq, ← Nat.add_sub_add_left pos' _ 19] at hsp
             exact hne (h_findDirentNameLen.2
               (h_findDirentNameLen_err.trans (congrArg err (Subsingleton.elim _ ())))
               d.name pad hsp))))
    | (refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
       intro ds hds
       obtain ⟨hstop, _, pDs, sDs, hds_eq, hplen, hsuf, hwr⟩ := hinv.2.2.2.2.2.2.2 ds hds
       exact ⟨hstop, fun hlt => by simp_all; omega, pDs, sDs, hds_eq, hplen, hsuf, hwr⟩)
    | (rcases h_writeReaddirEntry with ⟨⟨hw1, hlo1, hhi1⟩, _⟩
       have hfn := h_findDirentNameLen.1 _ h_findDirentNameLen_ok
       have hlo1' := readdir_entry_len (a := pos' + 19) (v := dentBuf) hlo1 (by assumption) (by omega)
       have hcnt : (count' + 1).toNat = count'.toNat + 1 := by
         simp only [UInt64.toNat_add, UInt64.reduceToNat]
         omega
       simp only [written] at hw1
       apply readdir_advance_goal (lo' := w'.lo) (hi' := w'.hi) ⟨hlo1', hhi1⟩
       · constructor <;> assumption
       · exact ⟨by omega, by omega, by omega⟩
       · intro hws
         have hwlo := hws.1
         have hwhi := hws.2.1
         have hlo_in := hws.2.2.1
         have hlo_out := hws.2.2.2
         refine ⟨by omega, by omega, by omega, by omega, ?_⟩
         intro ds hds
         obtain ⟨hstop, hceq, pDs, sDs, hds_eq, hplen, hsuf, hwr⟩ := hinv.2.2.2.2.2.2.2 ds hds
         have hceq_now : count'.toNat = pref.length := hceq ‹pos' < nb›
         have hadv := dirent_step_advance {
           dentBuf := dentBuf
           nb := nb
           pos := pos'
           reclen := _
           nameLen := _
           prefixDs := pDs
           suffixDs := sDs
           hnb := h_pre.1
           hpos_lt := by omega
           hrc_def := fun _ _ => rfl
           hsuf := hsuf
           hname_ok := hfn
         }
         rcases hadv with ⟨d, tail, hout⟩
         have hsuf_eq : sDs = d :: tail := hout.hsuf_eq
         refine ⟨hstop, fun _ => by omega, pDs ++ [d], tail,
           by simp [hds_eq, hsuf_eq], by simp [hplen, hcnt], hout.htail, ?_⟩
         apply readdir_step_written ⟨hw1, hwr, hlo_in, hlo_out⟩
         refine ⟨by assumption, by assumption, ?_⟩
         rw [hout.hdname]
         assumption)
    | grind only [Slice.bounded, Window.inside, Vector.length_toList, List.length_take,
        List.length_drop, sizeMax]
  -- Loop exit: `pos' = nb` forces `suffixDs = []` and `patchBE4At1024` finalizes header
  mp_case loop_exit =>
    first
    | trivial
    | omega
    | (refine ⟨by omega, ?_⟩
       intro ds hds
       obtain ⟨hstop, hceq, pDs, sDs, hds_eq, hplen, hsuf, hwr⟩ := hinv.2.2.2.2.2.2.2 ds hds
       have hpos_eq : pos' = nb := by
         by_cases hpe : pos' = nb
         · exact hpe
         · exfalso
           have hc26 : count'.toNat = 26 := hceq (by omega)
           omega
       have hsuf_nil : sDs = [] := by
         rw [hpos_eq] at hsuf
         have hdrop : (dentBuf.toList.take nb).drop nb = [] := by
           simp [List.drop_eq_nil_iff]
         rw [hdrop] at hsuf
         simpa [Sftp.parseDirents64, Sftp.parseDirents64Aux] using hsuf.symm
       subst hsuf_nil
       simp only [List.append_nil] at hds_eq
       subst hds_eq
       have hlen_ent : (direntsToSftpEntries ds).length = count'.toNat := by
         simpa [direntsToSftpEntries] using hplen
       have hmod_tot : (UInt64.ofNat (w'.lo - 4)).toNat = w'.lo - 4 := by
         simp only [UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
         omega
       rw [hmod_tot] at h_patchBE4At1024
       rw [← hlen_ent] at h_patchBE4At1024_2
       exact readdir_patch_eq ⟨by omega, by omega, by omega, hwr, h_patchBE4At1024, h_patchBE4At1024_2⟩)
  all_goals
    first
    | omega
    | (simp only [UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
       omega)
    | grind only [Slice.bounded, Window.inside, Vector.length_toList, List.length_take_le, sizeMax]

/-! ## SFTP Byte-Stream Reassembly and Request Decoders -/

/- Read a big-endian 32-bit unsigned integer at `rxBuf[off..<off + 4]`. -/
set_option mp.autoProve false in
public mp def readBE4Rx (rxBuf : &Arr UInt8 sftpRxBufCap) (off : usize)
    requires off + 4 ≤ sftpRxBufCap
    ensures result < 2 ^ 32 ∧
      result = rxBuf[off]!.toNat * 2 ^ 24 + rxBuf[off + 1]!.toNat * 2 ^ 16 +
        rxBuf[off + 2]!.toNat * 2 ^ 8 + rxBuf[off + 3]!.toNat : UInt64 := do
  rxBuf[off].toUInt64 * 16777216 + rxBuf[off + 1].toUInt64 * 65536 +
    rxBuf[off + 2].toUInt64 * 256 + rxBuf[off + 3].toUInt64

mp prove readBE4Rx by
  mp_vcgen
  all_goals
    simp only [readBE4Rx.Pre, readBE4Rx.Post, sftpRxBufCap, Scalar.toNat_usize,
      Scalar.bound_usize, Scalar.toNat_u64, Scalar.bound_u64, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.reduceToNat, UInt8.toNat_toUInt64, sizeMax] at *
  all_goals try have := (rxBuf[off]'(by omega)).toNat_lt
  all_goals try have := (rxBuf[off + 1]'(by omega)).toNat_lt
  all_goals try have := (rxBuf[off + 2]'(by omega)).toNat_lt
  all_goals try have := (rxBuf[off + 3]'(by omega)).toNat_lt
  case post =>
    rw [getElem!_pos _ off (by omega), getElem!_pos _ (off + 1) (by omega),
      getElem!_pos _ (off + 2) (by omega), getElem!_pos _ (off + 3) (by omega)]
    omega
  all_goals omega

/- Shift out the leading `n` consumed bytes from `rxBuf[0..<rxLen]`. -/
set_option mp.autoProve false in
public mp def sftpRxConsume (rxBuf : &mut Arr UInt8 sftpRxBufCap) (rxLen : &mut usize) (n : usize)
    requires n ≤ rxLen ∧ rxLen ≤ sftpRxBufCap
    ensures rxLen' = rxLen - n ∧ rxLen' ≤ sftpRxBufCap ∧
      rxBuf'.toList.take rxLen' = (rxBuf.toList.take rxLen).drop n : Unit := do
  let rem := rxLen - n
  for i in 0...<sftpRxBufCap invariant pref _ =>
      (∀ j, j < min pref.length rem → rxBuf'.toList[j]? = rxBuf.toList[n + j]?) ∧
      (∀ j, min pref.length rem ≤ j → j < rxLen → rxBuf'.toList[j]? = rxBuf.toList[j]?) do
    if i < rem then
      rxBuf[i] := rxBuf[n + i]
  rxLen := rem

mp prove sftpRxConsume by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [sftpRxConsume.Pre, sftpRxConsume.Post, sftpRxBufCap, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, length_range_usize, decide_eq_true_eq] at *
  mp_case loop_entry =>
    first
    | trivial
    | rfl
    | simp at *
  mp_case loop_step =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | (have hlt_rem : pref.length < rxLen - n := ‹pref.length < rxLen - n›
       refine ⟨?_, ?_⟩
       · intro j hj
         rw [Nat.min_eq_left (by omega)] at hj
         by_cases hjp : j = pref.length
         · subst hjp
           rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList,
             Vector.getElem_set_self]
           have hsrc := hinv.2 (n + pref.length)
             (Nat.le_trans (Nat.min_le_left _ _) (by omega)) (by omega)
           rwa [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList] at hsrc
         · rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList,
             Vector.getElem_set, ite_eq_right (by omega)]
           have hp := hinv.1 j (by
             rw [Nat.min_eq_left (by omega)]
             omega)
           rwa [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList] at hp
       · intro j hj1 hj2
         rw [Nat.min_eq_left (by omega)] at hj1
         rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList,
           Vector.getElem_set, ite_eq_right (by omega)]
         have hp := hinv.2 j (Nat.le_trans (Nat.min_le_left _ _) (by omega)) hj2
         rwa [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList] at hp)
    | exact ⟨fun j hj => hinv.1 j (by
          have hge : rxLen - n ≤ pref.length := by omega
          rw [Nat.min_eq_right hge]
          rw [Nat.min_eq_right (by omega)] at hj
          exact hj),
        fun j hj1 hj2 => hinv.2 j (by
          have hge : rxLen - n ≤ pref.length := by omega
          rw [Nat.min_eq_right hge]
          rw [Nat.min_eq_right (by omega)] at hj1
          exact hj1) hj2⟩
  mp_case loop_exit =>
    refine ⟨trivial, by omega, ?_⟩
    apply List.ext_getElem (by
      simp only [List.length_take, List.length_drop, Vector.length_toList]
      omega)
    intro j hj1 _
    have hjr : j < rxLen - n := by
      simp only [List.length_take, Vector.length_toList] at hj1
      omega
    have heq := hinv.1 j (by omega)
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at heq
    simpa [List.getElem_take, List.getElem_drop] using Option.some.inj heq
  all_goals first | trivial | omega

/- Copy `n` leading bytes from `rxBuf[0..<rxLen]` into `dst[0..<n]`. -/
set_option mp.autoProve false in
public mp def sftpRxCopyOut (rxBuf : &Arr UInt8 sftpRxBufCap) (rxLen n : usize)
    (dst : &mut Arr UInt8 1024)
    requires n ≤ rxLen ∧ rxLen ≤ sftpRxBufCap ∧ n ≤ 1024
    ensures dst'.toList.take n = rxBuf.toList.take n : Unit := do
  for i in 0...<1024 invariant pref _ =>
      ∀ j, j < min pref.length n → dst'.toList[j]? = rxBuf.toList[j]? do
    if i < n then
      dst[i] := rxBuf[i]

mp prove sftpRxCopyOut by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [sftpRxCopyOut.Pre, sftpRxCopyOut.Post, sftpRxBufCap, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, length_range_usize, decide_eq_true_eq] at *
  mp_case loop_entry =>
    try intro j hj
    simp at *
  mp_case loop_step =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    try intro j hj
    first
    | (by_cases hjp : j = pref.length
       · subst hjp
         rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList,
           Vector.getElem_set_self, List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList]
       · rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList,
           Vector.getElem_set, ite_eq_right (by omega)]
         have hp := hinv j (by omega)
         rwa [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList] at hp)
    | exact hinv j (by omega)
  mp_case loop_exit =>
    apply List.ext_getElem (by
      simp only [List.length_take, Vector.length_toList]
      omega)
    intro j hj1 _
    have hjn : j < n := by
      simp only [List.length_take, Vector.length_toList] at hj1
      omega
    have heq := hinv j (by omega)
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at heq
    simpa [List.getElem_take] using Option.some.inj heq
  all_goals first | trivial | omega

/- Validate an `SSH_MSG_CHANNEL_DATA` header in `pkt` and return its data length `dlen`
such that `9 + dlen ≤ pkt.len`, `dlen ≤ sessionPayloadMax`, and `rxLen + dlen ≤ sftpRxBufCap`. -/
set_option mp.autoProve false in
private mp def sftpChannelDataLen (pkt : &[UInt8]) (rxLen : usize)
    requires 1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax ∧ rxLen ≤ 4096
    ensures ∀ dlen, result = ok dlen →
      dlen ≤ sessionPayloadMax ∧ 9 + dlen ≤ pkt.len ∧ rxLen + dlen ≤ sftpRxBufCap :
    Result Unit usize := do
  if pkt.len < 9 then
    return err ()
  if pkt[0] != sshMsgChannelData then
    return err ()
  let hi : usize := pkt[5].toUsize + pkt[6].toUsize
  if hi != 0 then
    return err ()
  let dlen : usize := pkt[7].toUsize * 256 + pkt[8].toUsize
  if 9 + dlen > pkt.len then
    return err ()
  return ok dlen

set_option maxRecDepth 2048 in
mp prove sftpChannelDataLen by
  mp_vcgen
  all_goals try have := pkt.bounded
  all_goals
    simp only [sftpChannelDataLen.Pre, sftpChannelDataLen.Post, Slice.len, sftpRxBufCap,
      sessionPayloadMax, Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
      decide_eq_true_eq, decide_eq_false_iff_not, bne_iff_ne, ne_eq, Nat.zero_add] at *
  all_goals try (intro _ h; cases h)
  all_goals try (intro _ h; cases h; exact ⟨by omega, by omega, by omega⟩)
  all_goals try have := (pkt.toVector[5]'(by omega)).toNat_lt
  all_goals try have := (pkt.toVector[6]'(by omega)).toNat_lt
  all_goals try have := (pkt.toVector[7]'(by omega)).toNat_lt
  all_goals try have := (pkt.toVector[8]'(by omega)).toNat_lt
  all_goals first | trivial | omega

/- Append the data payload of an `SSH_MSG_CHANNEL_DATA` packet `pkt` onto `rxBuf[rxLen..]`,
preserving existing buffered bytes `rxBuf[0..<rxLen]` and returning the appended byte count. -/
set_option mp.autoProve false in
public mp def sftpRxAppendChannelData (pkt : &[UInt8])
    (rxBuf : &mut Arr UInt8 sftpRxBufCap) (rxLen : &mut usize)
    requires 1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax ∧ rxLen ≤ 4096
    ensures rxLen' ≤ sftpRxBufCap ∧
      rxBuf'.toList.take rxLen = rxBuf.toList.take rxLen ∧
      (∀ dlen, result = ok dlen →
        rxLen' = rxLen + dlen ∧ dlen ≤ sessionPayloadMax) : Result Unit usize := do
  match sftpChannelDataLen pkt rxLen with
  | err _ => return err ()
  | ok dlen =>
    for i in 0...<4096 invariant _ _ =>
        rxBuf'.toList.take rxLen = rxBuf.toList.take rxLen do
      if i < dlen then
        rxBuf[rxLen + i] := pkt[9 + i]
    rxLen := rxLen + dlen
    return ok dlen

mp prove sftpRxAppendChannelData by
  mp_vcgen
  all_goals try have := pkt.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [sftpRxAppendChannelData.Pre, sftpRxAppendChannelData.Post,
      sftpChannelDataLen.Pre, sftpChannelDataLen.Post,
      Slice.len, Slice.toList_toVector, sftpRxBufCap, sessionPayloadMax,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax, length_range_usize,
      decide_eq_true_eq, Nat.sub_zero, Nat.zero_add] at *
  all_goals try (have hxlen : _ = pkt.toList.length := congrArg List.length ‹Slice.toList _ = pkt.toList›)
  all_goals try (have hd := h_sftpChannelDataLen _ h_sftpChannelDataLen_ok)
  all_goals try (exact ⟨by omega, trivial, fun _ h => by cases h⟩)
  all_goals try (exact ⟨by omega, rfl, fun _ h => by cases h⟩)
  mp_case loop_step =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    first
    | (rw [← hinv]
       apply List.ext_getElem (by simp)
       intro j hj1 _
       have hjr : j < rxLen := by
         simp only [List.length_take, Vector.length_toList] at hj1
         omega
       simp only [List.getElem_take, Vector.getElem_toList]
       rw [Vector.getElem_set, if_neg (by omega)])
    | exact hinv
  mp_case loop_exit =>
    exact ⟨by omega, hinv, fun dlen hd => by cases hd; exact ⟨rfl, by omega⟩⟩
  all_goals try exact ⟨by omega, by omega, by omega, by omega⟩
  all_goals try exact ⟨by omega, by omega⟩
  all_goals first | trivial | omega

/- Decode SFTP `FXP_RENAME` `(oldPath, newPath)` from the request body after the 9-byte header. -/
public mp def decodeSftpRenameReq (body : &[UInt8])
    (oldBuf newBuf : &mut Arr UInt8 256) (oldLenOut newLenOut : &mut usize)
    requires oldLenOut ≤ 255 ∧ newLenOut ≤ 255
    ensures result = ok () → oldLenOut' ≤ 255 ∧ newLenOut' ≤ 255 : Result Unit Unit := do
  let mut sr := body.reader
  let oLen := try? Codec.readLengthPrefixed (&mut sr) 255 (&mut oldBuf[0...<256])
  if oLen > 255 then
    return err ()
  let nLen := try? Codec.readLengthPrefixed (&mut sr) 255 (&mut newBuf[0...<256])
  if nLen > 255 then
    return err ()
  oldLenOut := oLen
  newLenOut := nLen
  return ok ()

/- Decode the 29-byte header of a streaming SFTP `FXP_WRITE` packet from `rxBuf[0..<29]`,
verifying `handleLen == 4`, `25 + dataLen == bodyLen`, and `dataLen ≤ sftpMaxStreamPktLen`. -/
set_option mp.autoProve false in
public mp def decodeSftpWriteHdr (rxBuf : &Arr UInt8 sftpRxBufCap) (rxLen : usize)
    (reqIdOut : &mut UInt32) (slotOut offsetOut dataLenOut : &mut UInt64)
    requires sftpWriteHdrLen ≤ rxLen ∧ rxLen ≤ sftpRxBufCap
    ensures result = ok () → dataLenOut' ≤ sftpMaxStreamPktLen.toNat : Result Unit Unit := do
  let bodyLen := readBE4Rx (&rxBuf) 0
  let pktType := rxBuf[4]
  let reqId64 := readBE4Rx (&rxBuf) 5
  let hLen := readBE4Rx (&rxBuf) 9
  let slot64 := readBE4Rx (&rxBuf) 13
  let offHi := readBE4Rx (&rxBuf) 17
  let offLo := readBE4Rx (&rxBuf) 21
  let dLen := readBE4Rx (&rxBuf) 25
  if pktType != fxpWrite then
    return err ()
  if hLen != 4 then
    return err ()
  if dLen > sftpMaxStreamPktLen then
    return err ()
  if reqId64 ≥ 4294967296 then
    return err ()
  if 25 + dLen != bodyLen then
    return err ()
  reqIdOut := reqId64.toUInt32
  slotOut := slot64
  offsetOut := (offHi <<< 32) ||| offLo
  dataLenOut := dLen
  return ok ()

mp prove decodeSftpWriteHdr by
  mp_vcgen
  all_goals
    simp only [decodeSftpWriteHdr.Pre, decodeSftpWriteHdr.Post, readBE4Rx.Pre, readBE4Rx.Post,
      sftpWriteHdrLen, sftpRxBufCap, sftpMaxStreamPktLen, Scalar.toNat_usize, Scalar.bound_usize,
      Scalar.toNat_u64, Scalar.bound_u64, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      UInt64.reduceToNat, decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_true,
      Bool.not_eq_true, Bool.or_eq_false_iff, bne_iff_ne, ne_eq, sizeMax] at *
  all_goals try (intro h; cases h)
  all_goals first | trivial | omega

/- Parse the `want_reply` byte of an incoming `SSH_MSG_CHANNEL_REQUEST` packet so unknown
requests arriving during SFTP mode receive `SSH_MSG_CHANNEL_FAILURE` iff `want_reply != 0`. -/
public mp def parseSftpChanReqWantReply (pkt : &[UInt8])
    requires 1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax
    ensures result = true → pkt.len ≥ 10 : Bool := do
  if pkt.len < 10 || pkt[0] != Sftp.sshMsgChannelRequest then
    return false
  let s := &pkt[5...<pkt.len]
  let mut r := s.reader
  match Codec.readBE4 (&mut r) with
  | err _ => return false
  | ok typeLen64 =>
    if typeLen64 > 128 then
      return false
    let wrOff := 9 + typeLen64.toUsize
    if wrOff ≥ pkt.len then
      return false
    return pkt[wrOff] != 0

end Millipede.Examples.Ssh.Server

mp unit
