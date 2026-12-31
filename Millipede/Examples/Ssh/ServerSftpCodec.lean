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
  rcases h with ⟨hlo, hhi, htail_last⟩
  rcases htail_last with ⟨htail, hlast⟩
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

/-- Loop invariant for the leading-slash scan in `normalizeJailRelPath`. -/
private structure NormLoInv (raw : List UInt8) (prefLen lo : Nat) (foundLo : Bool) : Prop where
  /-- Current start index `lo` does not exceed `raw.length`. -/
  hlo_le : lo ≤ raw.length
  /-- Every byte strictly before `lo` is `'/'` (`47`). -/
  hbefore : ∀ j, j < lo → raw[j]? = some 47
  /-- Once a non-`'/'` byte is found, `lo` points directly at it. -/
  hatlo : foundLo = true → lo < raw.length ∧ raw[lo]? ≠ some 47
  /-- While no non-`'/'` byte has been found, `lo = min prefLen raw.length`. -/
  hno : foundLo = false → lo = min prefLen raw.length

/-- Loop invariant for the trailing-slash scan in `normalizeJailRelPath`. -/
private structure NormHiInv (raw : List UInt8) (prefLen hi : Nat) : Prop where
  /-- Current exclusive end index `hi` is at most `min prefLen raw.length`. -/
  hhi_le : hi ≤ min prefLen raw.length
  /-- Every scanned byte from `hi` onward is `'/'` (`47`). -/
  hafter : ∀ j, hi ≤ j → j < min prefLen raw.length → raw[j]? = some 47
  /-- When `hi > 0`, the byte at `hi - 1` is not `'/'`. -/
  hathi : 0 < hi → raw[hi - 1]? ≠ some 47

/- Normalize an SFTP path relative to the jail root by stripping leading and trailing `'/'`
bytes and mapping empty or slash-only paths to `"."`, refining `normalizeJailRelSpec`. -/
set_option mp.autoProve false in
private mp def normalizeJailRelPath (raw : &[UInt8]) (out : &mut Arr UInt8 256)
    requires raw.len ≤ 255
    ensures 1 ≤ result ∧ result ≤ 255 ∧
      out'.toList.take result = normalizeJailRelSpec raw.toList : usize := do
  let mut lo : usize := 0
  let mut foundLo := false
  for i in 0...<255 invariant pref _ => NormLoInv raw.toList pref.length lo' foundLo' do
    if i < raw.len && !foundLo then
      if raw[i] == slashByte then
        lo := i + 1
      else
        lo := i
        foundLo := true
  let mut hi : usize := 0
  for m in 0...<255 invariant pref _ => NormHiInv raw.toList pref.length hi' do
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
  rcases h with ⟨h1, h2, h34⟩
  rcases h34 with ⟨h3, h4⟩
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

/-- Step helper for `NormLoInv` when the scanned byte at `k` is `'/'`. -/
private theorem normLoInv_step_slash {raw : Slice UInt8} {k lo : Nat} {foundLo : Bool}
    (hinv : NormLoInv raw.toList k lo foundLo)
    (h : k < raw.toList.length ∧ foundLo = false ∧ raw.toList[k]? = some 47) :
    NormLoInv raw.toList (k + 1) (k + 1) foundLo := by
  have hlo_eq : lo = k := by
    have hm := hinv.hno h.2.1
    rwa [Nat.min_eq_left (by omega)] at hm
  refine ⟨by omega, ?_,
    (fun hf => by
      rw [h.2.1] at hf
      cases hf),
    (fun _ => (Nat.min_eq_left (by omega)).symm)⟩
  intro j hj
  by_cases hjp : j < k
  · exact hinv.hbefore j (by omega)
  · have hjeq : j = k := by omega
    subst hjeq
    exact h.2.2

/-- Step helper for `NormLoInv` when the scanned byte at `k` is not `'/'`. -/
private theorem normLoInv_step_other {raw : Slice UInt8} {k lo : Nat} {foundLo : Bool}
    (hinv : NormLoInv raw.toList k lo foundLo)
    (h : k < raw.toList.length ∧ foundLo = false ∧ raw.toList[k]? ≠ some 47) :
    NormLoInv raw.toList (k + 1) k true := by
  have hlo_eq : lo = k := by
    have hm := hinv.hno h.2.1
    rwa [Nat.min_eq_left (by omega)] at hm
  refine ⟨by omega, fun j hj => hinv.hbefore j (by omega), fun _ => ⟨h.1, h.2.2⟩,
    fun hf => by cases hf⟩

/-- Step helper for `NormLoInv` when iteration `k` is skipped (`foundLo = true` or `k ≥ len`). -/
private theorem normLoInv_step_skip {raw : List UInt8} {k lo : Nat} {foundLo : Bool}
    (hinv : NormLoInv raw k lo foundLo) (hskip : foundLo = false → raw.length ≤ k) :
    NormLoInv raw (k + 1) lo foundLo := by
  refine ⟨hinv.hlo_le, hinv.hbefore, hinv.hatlo, fun hf => ?_⟩
  have hmin := hinv.hno hf
  have hge := hskip hf
  rw [Nat.min_eq_right hge] at hmin
  rw [Nat.min_eq_right (by omega)]
  exact hmin

/-- Step helper for `NormHiInv` when the scanned byte at `k` is not `'/'`. -/
private theorem normHiInv_step_other {raw : List UInt8} {k : Nat}
    (h : k < raw.length ∧ raw[k]? ≠ some 47) :
    NormHiInv raw (k + 1) (k + 1) := by
  refine ⟨Nat.le_min.mpr ⟨by omega, by omega⟩,
    (fun j hj1 hj2 => by
      have := Nat.min_le_left (k + 1) raw.length
      omega),
    (fun _ => by
      simp only [Nat.add_sub_cancel]
      exact h.2)⟩

/-- Step helper for `NormHiInv` when iteration `k` does not advance `hi`. -/
private theorem normHiInv_step_skip {raw : List UInt8} {k hi : Nat}
    (hinv : NormHiInv raw k hi) (hskip : k < raw.length → raw[k]? = some 47) :
    NormHiInv raw (k + 1) hi := by
  refine ⟨by
      have := hinv.hhi_le
      omega,
    ?_, hinv.hathi⟩
  intro j hj1 hj2
  by_cases hjp : j < min k raw.length
  · exact hinv.hafter j hj1 hjp
  · have hlt_r : k < raw.length := by
      have := Nat.lt_min.mp hj2
      omega
    have hjeq : j = k := by
      have := Nat.lt_min.mp hj2
      rw [Nat.min_eq_left (by omega)] at hjp
      omega
    subst hjeq
    exact hskip hlt_r

/-- Step helper for the byte-copy loop in `normalizeJailRelPath`. -/
private theorem normCopy_step {raw : Slice UInt8} {out : Vector UInt8 256} {lo hi k : Nat}
    (hinv : ∀ j, j < min k (hi - lo) → out.toList[j]? = raw.toList[lo + j]?)
    (h : k < hi - lo ∧ hi ≤ raw.toList.length ∧ k < 256) :
    ∀ j, j < min (k + 1) (hi - lo) →
      (out.set k (raw.toVector[lo + k]'(by
        simp only [Slice.len]
        omega))).toList[j]? = raw.toList[lo + j]? := by
  intro j hj
  by_cases hjp : j = k
  · subst hjp
    have hq : raw.toVector.toList[lo + j]? = some (raw.toVector[lo + j]'(by
        simp only [Slice.len]
        omega)) := by
      rw [List.getElem?_eq_getElem (by
          simp only [Vector.length_toList, Slice.len]
          omega),
        Vector.getElem_toList]
    rw [Slice.toList_toVector] at hq
    rw [List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega),
      Vector.getElem_toList, Vector.getElem_set_self]
    exact hq.symm
  · rw [List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega),
      Vector.getElem_toList, Vector.getElem_set, ite_eq_right (by omega)]
    have hp := hinv j (by omega)
    rwa [List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega),
      Vector.getElem_toList] at hp

/-- Exit helper for the non-empty branch of `normalizeJailRelPath`. -/
private theorem normExit_nonempty {raw : List UInt8} {out : Vector UInt8 256}
    {lo hi : Nat} {foundLo : Bool}
    (h12 : NormLoInv raw 255 lo foundLo ∧ NormHiInv raw 255 hi)
    (h3 : raw.length ≤ 255 ∧ lo < hi ∧
      ∀ j, j < min 255 (hi - lo) → out.toList[j]? = raw[lo + j]?) :
    1 ≤ hi - lo ∧ hi - lo ≤ 255 ∧ out.toList.take (hi - lo) = normalizeJailRelSpec raw := by
  have h1 := h12.1
  have h2 := h12.2
  have hhi_le : hi ≤ raw.length := by
    have := h2.hhi_le
    omega
  have hnorm := normalizeJailRelSpec_of_bounds {
    raw := raw, lo := lo, hi := hi, foundLo := foundLo
    hlo_le := h1.hlo_le, hhi_le := hhi_le, hbefore := h1.hbefore, hatlo := h1.hatlo
    hno := fun hf => by
      have := h1.hno hf
      omega
    hafter := fun j hj1 hj2 => h2.hafter j hj1 (by omega)
    hathi := h2.hathi
  }
  rw [hnorm, ite_eq_left h3.2.1]
  exact ⟨by omega, by omega, normPath_copy_eq ⟨h3.2.1, hhi_le, by omega, h3.2.2⟩⟩

/-- Exit helper for the empty/slash-only branch of `normalizeJailRelPath`. -/
private theorem normExit_empty {raw : List UInt8} {out : Vector UInt8 256}
    {lo hi : Nat} {foundLo : Bool}
    (h12 : NormLoInv raw 255 lo foundLo ∧ NormHiInv raw 255 hi)
    (h3 : raw.length ≤ 255 ∧ ¬(lo < hi)) :
    (out.set 0 46).toList.take 1 = normalizeJailRelSpec raw := by
  have h1 := h12.1
  have h2 := h12.2
  have hhi_le : hi ≤ raw.length := by
    have := h2.hhi_le
    omega
  have hnorm := normalizeJailRelSpec_of_bounds {
    raw := raw, lo := lo, hi := hi, foundLo := foundLo
    hlo_le := h1.hlo_le, hhi_le := hhi_le, hbefore := h1.hbefore, hatlo := h1.hatlo
    hno := fun hf => by
      have := h1.hno hf
      omega
    hafter := fun j hj1 hj2 => h2.hafter j hj1 (by omega)
    hathi := h2.hathi
  }
  rw [hnorm, ite_eq_right h3.2]
  apply List.ext_getElem (by simp)
  intro j hj1 _
  have hj0 : j = 0 := by
    simp only [List.length_take, Vector.length_toList] at hj1
    omega
  subst hj0
  simp [List.getElem_take, Vector.getElem_toList, Vector.getElem_set_self]

/-- Read element `k` of `raw.toList` via `raw.toVector[k]`. -/
private theorem slice_getElem?_eq_toVector {raw : Slice UInt8} {k : Nat}
    (hk : k < raw.toList.length) :
    raw.toList[k]? = some (raw.toVector[k]'(by
      have hl := congrArg List.length raw.toList_toVector
      simp only [Vector.length_toList] at hl
      omega)) := by
  have hl : raw.toVector.toList.length = raw.toList.length :=
    congrArg List.length raw.toList_toVector
  simp only [Vector.length_toList] at hl
  have hq : raw.toVector.toList[k]? = some (raw.toVector[k]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega),
      Vector.getElem_toList]
  rwa [Slice.toList_toVector] at hq

/-- Vector-indexed wrapper for `normLoInv_step_slash`. -/
private theorem normLoInv_step_slash_vec {raw : Slice UInt8} {k lo : Nat} {foundLo : Bool}
    (hinv : NormLoInv raw.toList k lo foundLo) (hk : k < raw.toList.length)
    (h : foundLo = false ∧
      raw.toVector[k]'(by
        have hl := congrArg List.length raw.toList_toVector
        simp only [Vector.length_toList] at hl
        omega) = 47) :
    NormLoInv raw.toList (k + 1) (k + 1) foundLo :=
  normLoInv_step_slash hinv ⟨hk, h.1, by
    rw [slice_getElem?_eq_toVector hk]
    exact congrArg some h.2⟩

/-- Vector-indexed wrapper for `normLoInv_step_other`. -/
private theorem normLoInv_step_other_vec {raw : Slice UInt8} {k lo : Nat} {foundLo : Bool}
    (hinv : NormLoInv raw.toList k lo foundLo) (hk : k < raw.toList.length)
    (h : foundLo = false ∧
      raw.toVector[k]'(by
        have hl := congrArg List.length raw.toList_toVector
        simp only [Vector.length_toList] at hl
        omega) ≠ 47) :
    NormLoInv raw.toList (k + 1) k true :=
  normLoInv_step_other hinv ⟨hk, h.1, by
    rw [slice_getElem?_eq_toVector hk]
    intro heq
    exact h.2 (Option.some.inj heq)⟩

/-- Vector-indexed wrapper for `normHiInv_step_other`. -/
private theorem normHiInv_step_other_vec {raw : Slice UInt8} {k : Nat}
    (hk : k < raw.toList.length)
    (h : raw.toVector[k]'(by
        have hl := congrArg List.length raw.toList_toVector
        simp only [Vector.length_toList] at hl
        omega) ≠ 47) :
    NormHiInv raw.toList (k + 1) (k + 1) :=
  normHiInv_step_other ⟨hk, by
    rw [slice_getElem?_eq_toVector hk]
    intro heq
    exact h (Option.some.inj heq)⟩

/-- Vector-indexed wrapper for `normHiInv_step_skip`. -/
private theorem normHiInv_step_skip_vec {raw : Slice UInt8} {k hi : Nat}
    (hinv : NormHiInv raw.toList k hi)
    (h : ∀ hlt : k < raw.toList.length,
      raw.toVector[k]'(by
        have hl := congrArg List.length raw.toList_toVector
        simp only [Vector.length_toList] at hl
        omega) = 47) :
    NormHiInv raw.toList (k + 1) hi :=
  normHiInv_step_skip hinv fun hlt => by
    rw [slice_getElem?_eq_toVector hlt]
    exact congrArg some (h hlt)

mp prove normalizeJailRelPath by
  mp_vcgen
  all_goals try have := raw.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [normalizeJailRelPath.Pre, normalizeJailRelPath.Post, Slice.len,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax, length_range_usize,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, Decidable.not_not,
      Bool.not_eq_true', Bool.false_eq_true, Nat.zero_add] at *
  all_goals try contradiction
  mp_case loop_entry.i =>
    exact ⟨by omega, (fun _ _ => by omega), (fun hf => by cases hf), (fun _ => by simp)⟩
  mp_case loop_step.i =>
    obtain ⟨rfl, _hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | exact normLoInv_step_slash_vec hinv (by omega) ⟨‹foundLo' = false›, ‹raw.toVector[pref.length] = 47›⟩
    | exact normLoInv_step_other_vec hinv (by omega) ⟨‹foundLo' = false›, ‹¬raw.toVector[pref.length] = 47›⟩
    | exact normLoInv_step_skip hinv fun hf => by
        by_cases hlt : pref.length < raw.toList.length
        · exfalso
          first | exact ‹¬foundLo' = false› hf | exact ‹¬pref.length < raw.toList.length› hlt
        · omega
  mp_case loop_entry.m =>
    exact ⟨by omega, (fun _ _ hj => by simp at hj), (fun _ => by omega)⟩
  mp_case loop_step.m =>
    obtain ⟨rfl, _hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | exact normHiInv_step_other_vec (by omega) ‹¬raw.toVector[pref.length] = 47›
    | exact normHiInv_step_skip_vec ‹NormHiInv raw.toList pref.length hi'› fun hlt => by
        first | exact ‹raw.toVector[pref.length] = 47› | exact absurd hlt ‹¬pref.length < raw.toList.length›
  mp_case loop_step.k =>
    obtain ⟨rfl, _hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | (intro j hj
       exact ‹∀ j, j < min pref.length (hi' - lo') → out'.toList[j]? = raw.toList[lo' + j]?›
         j (by omega))
    | exact normCopy_step
        ‹∀ j, j < min pref.length (hi' - lo') → out'.toList[j]? = raw.toList[lo' + j]?›
        ⟨by omega, by omega, by omega⟩
  mp_case loop_exit.k =>
    exact normExit_nonempty ⟨‹NormLoInv raw.toList 255 lo' foundLo'›,
      ‹NormHiInv raw.toList 255 hi'›⟩ ⟨by omega, by omega, ‹∀ j, j < min 255 (hi' - lo') → _›⟩
  mp_case loop_exit.m =>
    have hhi_le := ‹NormHiInv raw.toList 255 hi'›.hhi_le
    first
    | omega
    | exact ⟨by omega, by omega, normExit_empty ⟨‹NormLoInv raw.toList 255 lo' foundLo'›,
        ‹NormHiInv raw.toList 255 hi'›⟩ ⟨by omega, by omega⟩⟩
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
  all_goals try (
    have hxraw := ‹Slice.toList _ = raw.toList›
    have hxlr := congrArg List.length hxraw)
  all_goals try (
    have hxroot := ‹Slice.toList _ = root.toList›
    have hxlrt := congrArg List.length hxroot)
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

/-- A normalized length-`n` prefix equals `[46]` (`"."`) iff `n = 1` and its first byte is `46`. -/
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
  all_goals try (
    have hxraw := ‹Slice.toList _ = raw.toList›
    have hxlr := congrArg List.length hxraw)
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

/-- Bounds on a raw path segment `raw[segStart..<segEnd]` and canonical output buffer length. -/
private abbrev RealpathSegBounds (raw : Slice UInt8) (segStart segEnd outLen : Nat) : Prop :=
  segStart < segEnd ∧ segEnd ≤ raw.len ∧ raw.len ≤ 254 ∧ 1 ≤ outLen ∧ outLen ≤ 255

/- Append a single non-empty segment `raw[segStart..<segEnd]` onto canonical `out[0..<outLen]`,
inserting `'/'` when `outLen > 1` and preserving `out[0] = '/'`. -/
set_option mp.autoProve false in
private mp def appendRealpathSeg (raw : &[UInt8]) (segStart segEnd : usize)
    (out : &mut Arr UInt8 256) (outLen : usize)
    requires RealpathSegBounds raw segStart segEnd outLen ∧ out[0] = slashByte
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
    simp only [appendRealpathSeg.Pre, appendRealpathSeg.Post, RealpathSegBounds, Slice.len,
      Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, length_range_usize, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq, slashByte] at *
  all_goals try contradiction
  all_goals mp_split_hyps
  all_goals try (have hout0 : out[0] = 47 := by assumption)
  mp_case loop_step =>
    first
    | (rw [Vector.getElem_set, if_neg (by omega)]
       exact hinv)
    | exact hinv
  mp_case loop_entry =>
    first
    | (rw [Vector.getElem_set, if_neg (by omega)]
       exact hout0)
    | exact hout0
  mp_case loop_exit =>
    exact ⟨hinv, fun n hn => by
      cases hn
      exact ⟨by omega, by omega⟩⟩
  all_goals try (refine ⟨hout0, fun n hn => by cases hn⟩)
  all_goals first | trivial | omega

/-- Outer loop invariant for `canonicalizeRealpath`. -/
private structure RealpathInv (rawLen outLen idx : Nat) (out : Vector UInt8 256) : Prop where
  /-- Current output length is at least 1 (preserving leading `'/'`). -/
  hlen_ge : 1 ≤ outLen
  /-- Current output length fits within 255 bytes. -/
  hlen_le : outLen ≤ 255
  /-- First output byte stays `'/'` (`47`). -/
  hhead : out[0] = slashByte
  /-- Scan index stays within `rawLen`. -/
  hidx_le : idx ≤ rawLen

/-- Assemble the `canonicalizeRealpath` postcondition from `RealpathInv` and the final
`checkNoNul`/`checkNoDotDot` guards. -/
private theorem realpath_post_of_checks {out : Vector UInt8 256} {outLen rawLen : Nat}
    {sNul sDot : Slice UInt8}
    (hinv : RealpathInv rawLen outLen rawLen out ∨ ∃ idx, RealpathInv rawLen outLen idx out)
    (hchk :
      (sNul.toList = out.toList.take outLen ∧ (0 : UInt8) ∉ sNul.toList) ∧
      (sDot.toList = out.toList.take outLen ∧
        ∀ i < sDot.toList.length, Sftp.isDotDotAt sDot.toList i = false)) :
    1 ≤ outLen ∧ outLen ≤ 255 ∧ (out.toList.take outLen).head? = some 47 ∧
      (0 : UInt8) ∉ out.toList.take outLen ∧
      (∀ i < outLen, Sftp.isDotDotAt (out.toList.take outLen) i = false) := by
  have hi : 1 ≤ outLen ∧ outLen ≤ 255 ∧ out[0] = 47 := by
    rcases hinv with h | ⟨_, h⟩
    · exact ⟨h.hlen_ge, h.hlen_le, h.hhead⟩
    · exact ⟨h.hlen_ge, h.hlen_le, h.hhead⟩
  have hhead : (out.toList.take outLen).head? = some 47 := by
    have h0 : (out.toList.take outLen)[0]'(by
        simp only [List.length_take, Vector.length_toList]
        omega) = 47 := by
      simpa [List.getElem_take] using hi.2.2
    cases htk : out.toList.take outLen with
    | nil =>
      have hl := congrArg List.length htk
      simp only [List.length_take, Vector.length_toList, List.length_nil] at hl
      omega
    | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq]
      simpa [htk] using h0
  refine ⟨hi.1, hi.2.1, hhead, by
      rw [← hchk.1.1]
      exact hchk.1.2,
    fun i hi_lt => ?_⟩
  have hcd := hchk.2.2 i (by
    rw [hchk.2.1, List.length_take, Vector.length_toList]
    omega)
  rwa [hchk.2.1] at hcd

/-- Postcondition for a lexically canonicalized jail-confined SFTP `FXP_REALPATH` result that is
non-empty, within 255 bytes, starts with `'/'`, and contains no NUL bytes or `".."` segments. -/
public abbrev CanonicalRealpathOk (out : Vector UInt8 256) (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ 255 ∧ (out.toList.take n).head? = some 47 ∧
    (0 : UInt8) ∉ out.toList.take n ∧
    (∀ i < n, Sftp.isDotDotAt (out.toList.take n) i = false)

/- Lexically canonicalize an SFTP `FXP_REALPATH` input inside the jail root into `out[0..<n]`.
Resolves `"."`, repeated `'/'`, and internal `".."` segments (e.g. `"/sub/.."` → `"/"`), while
rejecting embedded NUL bytes and any `".."` escape above the jail root. The returned slice is
provably non-empty, starts with `'/'`, contains no NUL bytes, and contains no `".."` segments. -/
set_option mp.autoProve false in
public mp def canonicalizeRealpath (raw : &[UInt8]) (out : &mut Arr UInt8 256)
    requires raw.len ≤ 254
    ensures ∀ n, result = ok n → CanonicalRealpathOk out' n : Result Unit usize := do
  if !checkNoNul raw then
    return err ()
  out[0] := slashByte
  let mut outLen : usize := 1
  let mut idx : usize := 0
  let mut failed := false
  for _ in 0...<255 invariant _ _ => RealpathInv raw.len outLen' idx' out' do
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

/-- Bound the length of a slice extracted from `out[0..<outLen]` when `outLen ≤ 255`. -/
private theorem realpath_slice_len_le {out : Vector UInt8 256} {s : Slice UInt8} {outLen : Nat}
    (hlen : outLen ≤ 255)
    (hs : if True ∧ outLen = 256 then s.toList = out.toList
      else s.toList = (out.toList.drop 0).take outLen) :
    s.toList.length ≤ 255 := by
  split at hs <;> {
    have hxl := congrArg List.length hs
    simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
    omega }

/-- Conclude `canonicalizeRealpath` after both `checkNoNul` and `checkNoDotDot` succeed. -/
private theorem realpath_exit_checks {rawLen outLen idx : Nat} {out : Vector UInt8 256}
    {s1 s2 : Slice UInt8} {b1 b2 : Bool}
    (hri : RealpathInv rawLen outLen idx out)
    (h : ((if True ∧ outLen = 256 then s1.toList = out.toList
        else s1.toList = (out.toList.drop 0).take outLen) ∧
      (if True ∧ outLen = 256 then s2.toList = out.toList
        else s2.toList = (out.toList.drop 0).take outLen)) ∧
      (b1 = true ↔ (0 : UInt8) ∉ s1.toList) ∧
      (b2 = true ↔ ∀ i < s2.toList.length, Sftp.isDotDotAt s2.toList i = false) ∧
      b1 = true ∧ b2 = true) :
    1 ≤ outLen ∧ outLen ≤ 255 ∧ (out.toList.take outLen).head? = some 47 ∧
      (0 : UInt8) ∉ out.toList.take outLen ∧
      ∀ i < outLen, Sftp.isDotDotAt (out.toList.take outLen) i = false := by
  rcases h with ⟨hs, hnul, hrest⟩
  rcases hrest with ⟨hdot, hb1, hb2⟩
  have hle := hri.hlen_le
  have h1 : s1.toList = out.toList.take outLen := by
    simpa [show ¬(True ∧ outLen = 256) by omega] using hs.1
  have h2 : s2.toList = out.toList.take outLen := by
    simpa [show ¬(True ∧ outLen = 256) by omega] using hs.2
  exact realpath_post_of_checks (Or.inr ⟨idx, hri⟩) ⟨⟨h1, hnul.mp hb1⟩, ⟨h2, hdot.mp hb2⟩⟩

mp prove canonicalizeRealpath by
  mp_vcgen
  all_goals try have := raw.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [canonicalizeRealpath.Pre, canonicalizeRealpath.Post, CanonicalRealpathOk,
      checkNoNul.Pre, checkNoNul.Post, checkNoDotDot.Pre, checkNoDotDot.Post,
      popRealpathSeg.Pre, popRealpathSeg.Post, appendRealpathSeg.Pre, appendRealpathSeg.Post,
      RealpathSegBounds,
      Slice.len, Slice.toList_toVector, Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax, length_range_usize, slashByte, dotByte, decide_eq_true_eq,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true, Bool.true_eq_false,
      beq_iff_eq, Nat.sub_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try contradiction
  all_goals try (have hxlen : _ = raw.toList.length := congrArg List.length ‹Slice.toList _ = raw.toList›)
  all_goals try (
    intro n hn
    cases hn)
  all_goals try (
    have hri := ‹RealpathInv raw.toList.length outLen' idx' out'›
    have := hri.hlen_ge
    have := hri.hlen_le
    have := hri.hhead
    have := hri.hidx_le)
  mp_case loop_entry =>
    first | exact ⟨by omega, by omega, by simp, by omega⟩ | exact ⟨by omega, by omega⟩
  mp_case obligation =>
    first | trivial | omega | exact realpath_slice_len_le (by omega) ‹_›
  mp_case loop_step =>
    first
    | exact ⟨by omega, by omega⟩
    | exact ⟨by omega, by omega, ‹out'[0] = 47›, by omega⟩
    | (have happ := ‹_ ∧ ∀ n, Result.ok _ = Result.ok n → 1 ≤ n ∧ n ≤ 255›
       have hbn := happ.2 _ rfl
       exact ⟨by omega, by omega, happ.1, by omega⟩)
    | (have happ := ‹_ ∧ ∀ n, Result.err () = Result.ok n → 1 ≤ n ∧ n ≤ 255›
       exact ⟨by omega, by omega, happ.1, by omega⟩)
  mp_case loop_exit =>
    first
    | exact ⟨by omega, by omega⟩
    | exact ⟨by omega, by omega, ‹out'[0] = 47›, by omega⟩
    | exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ‹out'[0] = 47›,
        by omega, by omega, by omega⟩
    | exact ⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ‹out'[0] = 47›⟩,
        by omega, by omega, by omega⟩
    | (have happ := h_appendRealpathSeg.2 _ h_appendRealpathSeg_ok
       exact ⟨by omega, by omega, h_appendRealpathSeg.1, by omega⟩)
    | exact ⟨by omega, by omega, h_appendRealpathSeg.1, by omega⟩
    | exact realpath_exit_checks hri ⟨⟨by assumption, by assumption⟩,
        h_checkNoNul_2, h_checkNoDotDot,
        (by cases ‹Bool› <;> simp_all),
        (by cases r <;> first | rfl | exact absurd rfl h_else_4)⟩
  all_goals try exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ‹out'[0] = 47›,
    by omega, by omega, by omega⟩
  all_goals try exact ⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ‹out'[0] = 47›⟩,
    by omega, by omega, by omega⟩
  all_goals try exact ⟨by omega, by omega, ‹out'[0] = 47›, by omega⟩
  all_goals try exact realpath_slice_len_le (by omega) ‹_›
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

/-- Loop invariant for the NUL-terminator scan in `findDirentNameLen`. -/
private structure DirentNameInv (dent : List UInt8) (start stop prefLen nameLen : Nat)
    (found : Bool) : Prop where
  /-- Current scanned length `nameLen` is at most `min prefLen (stop - start)`. -/
  hlen_le : nameLen ≤ min prefLen (stop - start)
  /-- Every byte strictly before `start + nameLen` is non-zero. -/
  hnonul : ∀ j, j < nameLen → dent[start + j]? ≠ some 0
  /-- Once found, `start + nameLen < stop` and that byte is `0`. -/
  hfound : found = true → start + nameLen < stop ∧ dent[start + nameLen]? = some 0
  /-- While not found, `nameLen = min prefLen (stop - start)`. -/
  hnot : found = false → nameLen = min prefLen (stop - start)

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
      DirentNameInv dentBuf.toList start stop pref.length nameLen' found' do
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
  rcases h with ⟨hsp0, hlt, hrest⟩
  rcases hrest with ⟨hnonul, hzero⟩
  have hsp := splitByte_zero_pos l name rest hsp0
  have hlen : name.length = n := by
    rcases Nat.lt_trichotomy name.length n with hlt | heq | hgt
    · exact absurd hsp.2.2 (hnonul name.length hlt)
    · exact heq
    · exact absurd hzero (hsp.2.1 n hgt)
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
  exact hpref l name rest hsp0

/-- Step helper for `DirentNameInv` when `dent[start + k]? = some 0`. -/
private theorem direntNameInv_step_zero {dent : List UInt8} {start stop k nameLen : Nat}
    {found : Bool} (hinv : DirentNameInv dent start stop k nameLen found)
    (h : start + k < stop ∧ found = false ∧ dent[start + k]? = some 0) :
    DirentNameInv dent start stop (k + 1) k true := by
  have hnl_eq : nameLen = k := by
    have hm := hinv.hnot h.2.1
    rwa [Nat.min_eq_left (by omega)] at hm
  exact ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, fun j hj => hinv.hnonul j (by omega),
    fun _ => ⟨h.1, h.2.2⟩, fun hf => by cases hf⟩

/-- Step helper for `DirentNameInv` when `dent[start + k]? ≠ some 0`. -/
private theorem direntNameInv_step_nz {dent : List UInt8} {start stop k nameLen : Nat}
    {found : Bool} (hinv : DirentNameInv dent start stop k nameLen found)
    (h : start + k < stop ∧ found = false ∧ dent[start + k]? ≠ some 0) :
    DirentNameInv dent start stop (k + 1) (k + 1) found := by
  have hnl_eq : nameLen = k := by
    have hm := hinv.hnot h.2.1
    rwa [Nat.min_eq_left (by omega)] at hm
  refine ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, ?_,
    (fun hf => by
      rw [h.2.1] at hf
      cases hf),
    (fun _ => (Nat.min_eq_left (by omega)).symm)⟩
  intro j hj
  by_cases hjp : j < k
  · exact hinv.hnonul j (by omega)
  · have hjeq : j = k := by omega
    subst hjeq
    exact h.2.2

/-- Step helper for `DirentNameInv` when iteration `k` is skipped. -/
private theorem direntNameInv_step_skip {dent : List UInt8} {start stop k nameLen : Nat}
    {found : Bool} (hinv : DirentNameInv dent start stop k nameLen found)
    (hskip : found = false → stop - start ≤ k) :
    DirentNameInv dent start stop (k + 1) nameLen found := by
  refine ⟨by
      have := hinv.hlen_le
      omega,
    hinv.hnonul, hinv.hfound, fun hf => ?_⟩
  have hmin := hinv.hnot hf
  have hge := hskip hf
  rw [Nat.min_eq_right hge] at hmin
  rw [Nat.min_eq_right (by omega)]
  exact hmin

/-- Exit helper for `findDirentNameLen` when no non-empty NUL-terminated name was found. -/
private theorem direntNameInv_exit_err {dent : Vector UInt8 512} {start stop nameLen : Nat}
    {found : Bool} (hinv : DirentNameInv dent.toList start stop 512 nameLen found)
    (h : stop ≤ 512 ∧ (found = false ∨ nameLen = 0)) :
    ∀ name rest,
      Parser.splitByte 0 ((dent.toList.drop start).take (stop - start)) = some (name, rest) →
      name = [] := by
  intro name rest hsp
  have hsp_pos := splitByte_zero_pos _ name rest hsp
  cases hf : found with
  | true =>
    have hn0 : nameLen = 0 := by
      rcases h.2 with hfa | hn0
      · rw [hf] at hfa
        cases hfa
      · exact hn0
    have hzero := (hinv.hfound hf).2
    rw [hn0, Nat.add_zero] at hzero
    have h0 : ((dent.toList.drop start).take (stop - start))[0]? = some 0 := by
      have hst : start < stop := by
        have := (hinv.hfound hf).1
        omega
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
      exact hzero
    cases hname : name with
    | nil => rfl
    | cons _ _ =>
      exfalso
      exact hsp_pos.2.1 0 (by simp [hname]) h0
  | false =>
    exfalso
    have hlt : name.length < stop - start := by
      have hl := hsp_pos.1
      simp only [List.length_take, List.length_drop, Vector.length_toList] at hl
      omega
    have hnl : nameLen = stop - start := by
      have := hinv.hnot hf
      omega
    have hne := hinv.hnonul name.length (by omega)
    have hzero := hsp_pos.2.2
    rw [List.getElem?_take_of_lt hlt, List.getElem?_drop] at hzero
    exact hne hzero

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
    exact ⟨by omega, (fun j hj => by omega), (fun hf => by cases hf), (fun _ => by simp)⟩
  mp_case loop_step =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | exact direntNameInv_step_zero hinv ⟨by omega, ‹found' = false›, by
        rw [List.getElem?_eq_getElem (by
            simp only [Vector.length_toList]
            omega),
          Vector.getElem_toList]
        exact congrArg some ‹dentBuf[start + pref.length] = 0›⟩
    | exact direntNameInv_step_nz hinv ⟨by omega, ‹found' = false›, by
        rw [List.getElem?_eq_getElem (by
            simp only [Vector.length_toList]
            omega),
          Vector.getElem_toList]
        intro heq
        exact ‹¬dentBuf[start + pref.length] = 0› (Option.some.inj heq)⟩
    | exact direntNameInv_step_skip hinv fun hf => by
        by_cases hlt : start + pref.length < stop
        · exfalso
          first
          | exact ‹¬found' = false› hf
          | exact ‹¬start + pref.length < stop› hlt
        · omega
  mp_case loop_exit =>
    refine ⟨fun n hn => ?_, fun herr => ?_⟩
    · cases hn <;> {
        have hfound : found' = true := by
          cases found' <;> simp_all
        have hf := hinv.hfound hfound
        exact ⟨by omega, hf.1, hinv.hnonul, hf.2⟩ }
    · cases herr <;> exact direntNameInv_exit_err hinv ⟨by omega, by
        cases found' <;> simp_all⟩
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
      rcases c.hname_ok with ⟨_, hname_lt, hname_nz_z⟩
      rcases hname_nz_z with ⟨hname_nz, hname_z⟩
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
          exact hname_nz j hj
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          exact hname_z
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
  rcases h with ⟨h13, h1024, hrest⟩
  rcases hrest with ⟨htake0, hb1⟩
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
  rcases h with ⟨h13, h1024, hrest1⟩
  rcases hrest1 with ⟨_, htake0, hrest2⟩
  rcases hrest2 with ⟨hb1, hb2⟩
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
  rcases hpre with ⟨hstep, hwr, hlo20, hlo13⟩
  rcases hpost with ⟨hv12, hv30, hname⟩
  rw [hlo13, hv12, hstep, hlo20, hv30, hwr, hname, List.append_assoc,
    ← encodeEntries_dirents_append]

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

/-- Split witness relating `ds = prefixDs ++ suffixDs` to `Sftp.parseDirents64` and the
accumulated `FXP_NAME` byte prefix in `outBuf[0..<wPos]`. -/
private structure ReaddirSplit (dentBuf : Vector UInt8 512) (nb reqId wPos pos count : Nat)
    (outBuf : Vector UInt8 1024) (ds prefixDs suffixDs : List Sftp.Dirent64) : Prop where
  /-- `ds` splits as `prefixDs ++ suffixDs`. -/
  hds_eq : ds = prefixDs ++ suffixDs
  /-- `prefixDs.length` equals `count`. -/
  hplen : prefixDs.length = count
  /-- Remaining input bytes parse to `suffixDs`. -/
  hsuf : Sftp.parseDirents64 ((dentBuf.toList.take nb).drop pos) = some suffixDs
  /-- Output bytes `[0..<wPos]` hold the placeholder header plus encoded `prefixDs`. -/
  hwr : outBuf.toList.take wPos =
    Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId ++ Parser.fmtBE 4 0 ++
      Sftp.encodeEntries (direntsToSftpEntries prefixDs)

/-- Semantic synchronization predicate linking the `encodeSftpReaddirName` loop state to
`Sftp.parseDirents64` and the accumulated `FXP_NAME` byte prefix. -/
private structure ReaddirSync (dentBuf : Vector UInt8 512) (nb reqId prefLen wPos pos count : Nat)
    (stopped : Bool) (outBuf : Vector UInt8 1024) (ds : List Sftp.Dirent64) : Prop where
  /-- Valid `parseDirents64` inputs never trigger an early error stop. -/
  hstop : stopped = false
  /-- Before reaching `nb`, every iteration consumes one record. -/
  hceq : pos < nb → count = prefLen
  /-- Existential split of `ds` into already-encoded prefix and remaining suffix. -/
  hsplit : ∃ prefixDs suffixDs,
    ReaddirSplit dentBuf nb reqId wPos pos count outBuf ds prefixDs suffixDs

/-- Combined loop invariant for `encodeSftpReaddirName`. -/
private structure ReaddirLoopInv (dentBuf : Vector UInt8 512) (nb reqId prefLen wPos wEnd pos
    count : Nat) (stopped : Bool) (outBuf : Vector UInt8 1024) : Prop where
  /-- Writer position is at least the 13-byte header. -/
  hw_ge : 13 ≤ wPos
  /-- Writer position fits inside the 1024-byte buffer. -/
  hw_le : wPos ≤ 1024
  /-- Writer end remains 1024. -/
  hw_end : wEnd = 1024
  /-- Byte cursor stays within `nb`. -/
  hpos_le : pos ≤ nb
  /-- Encoded record count does not exceed iteration count. -/
  hcnt_le : count ≤ prefLen
  /-- Each record consumes at least 20 input bytes. -/
  hpos_cnt : 20 * count ≤ pos
  /-- Output growth is bounded by `13 + 2 * pos - 28 * count`. -/
  hw_bound : wPos + 28 * count ≤ 13 + 2 * pos
  /-- Synchronization with `Sftp.parseDirents64` whenever parsing succeeds. -/
  hsync : ∀ ds, Sftp.parseDirents64 (dentBuf.toList.take nb) = some ds →
    ReaddirSync dentBuf nb reqId prefLen wPos pos count stopped outBuf ds

/-- When `ReaddirLoopInv` holds and `pos < nb`, a valid `parseDirents64` input cannot fail
record-length or NUL-name checks. -/
private theorem readdir_invalid_stop_false {dentBuf : Vector UInt8 512}
    {nb reqId prefLen wPos wEnd pos count : Nat} {stopped : Bool} {outBuf : Vector UInt8 1024}
    (hinv : ReaddirLoopInv dentBuf nb reqId prefLen wPos wEnd pos count stopped outBuf)
    (h : nb ≤ 512 ∧ pos < nb ∧
      (∀ ds, Sftp.parseDirents64 (dentBuf.toList.take nb) = some ds →
        ∀ d rest, ParsedDirentAt dentBuf nb pos d rest → False)) :
    ReaddirLoopInv dentBuf nb reqId (prefLen + 1) wPos wEnd pos count true outBuf := by
  have hcnt_le : count ≤ prefLen + 1 := Nat.le_succ_of_le hinv.hcnt_le
  refine ⟨hinv.hw_ge, hinv.hw_le, hinv.hw_end, hinv.hpos_le, hcnt_le, hinv.hpos_cnt,
    hinv.hw_bound, fun ds hds => ?_⟩
  exfalso
  have hs := hinv.hsync ds hds
  rcases hs.hsplit with ⟨_, _, hsp⟩
  rcases dirent_step_not_stop ⟨h.1, h.2.1, hsp.hsuf⟩ with ⟨d, rest, hat⟩
  exact h.2.2 ds hds d rest hat

/-- Preserve `ReaddirLoopInv` across a no-op iteration when `pos = nb` or `stopped = true`. -/
private theorem readdir_step_preserve {dentBuf : Vector UInt8 512}
    {nb reqId prefLen wPos wEnd pos count : Nat} {stopped : Bool} {outBuf : Vector UInt8 1024}
    (hinv : ReaddirLoopInv dentBuf nb reqId prefLen wPos wEnd pos count stopped outBuf)
    (hskip : stopped = false → ¬pos < nb) :
    ReaddirLoopInv dentBuf nb reqId (prefLen + 1) wPos wEnd pos count stopped outBuf := by
  have hcnt_le : count ≤ prefLen + 1 := Nat.le_succ_of_le hinv.hcnt_le
  refine ⟨hinv.hw_ge, hinv.hw_le, hinv.hw_end, hinv.hpos_le, hcnt_le, hinv.hpos_cnt,
    hinv.hw_bound, fun ds hds => ?_⟩
  have hs := hinv.hsync ds hds
  exact ⟨hs.hstop, fun hlt => absurd hlt (hskip hs.hstop), hs.hsplit⟩

/-- Finalize `encodeSftpReaddirName` at loop exit after the two `patchBE4At1024` calls. -/
private theorem readdir_exit_finalize {dentBuf : Vector UInt8 512}
    {nb wPos wEnd pos count : Nat} {reqId : UInt32} {out0 out1 out2 : Vector UInt8 1024}
    (hinv : ∃ stopped, ReaddirLoopInv dentBuf nb reqId.toNat 26 wPos wEnd pos count stopped out0)
    (hpatch : nb ≤ 512 ∧
      out1.toList = out0.toList.take 0 ++ Parser.fmtBE 4 (wPos - 4) ++ out0.toList.drop 4 ∧
      out2.toList = out1.toList.take 9 ++ Parser.fmtBE 4 count ++ out1.toList.drop 13) :
    ∀ ds, Sftp.parseDirents64 (dentBuf.toList.take nb) = some ds →
      out2.toList.take wPos =
        Sftp.encodeSftp (.name (UInt32.ofNat reqId.toNat) (direntsToSftpEntries ds)) := by
  rcases hinv with ⟨_, hinv⟩
  intro ds hds
  have hs := hinv.hsync ds hds
  rcases hs.hsplit with ⟨pDs, sDs, hsp⟩
  have hpos_eq : pos = nb := by
    by_cases hpe : pos = nb
    · exact hpe
    · exfalso
      have hpl := hinv.hpos_le
      have hc26 : count = 26 := hs.hceq (by omega)
      have hpc := hinv.hpos_cnt
      have hnb := hpatch.1
      omega
  have hsuf_nil : sDs = [] := by
    have hsuf := hsp.hsuf
    rw [hpos_eq] at hsuf
    have hdrop : (dentBuf.toList.take nb).drop nb = [] := by
      simp
    rw [hdrop] at hsuf
    simpa [Sftp.parseDirents64, Sftp.parseDirents64Aux] using hsuf.symm
  have hds_eq : ds = pDs := by
    have := hsp.hds_eq
    rwa [hsuf_nil, List.append_nil] at this
  have hlen_ent : (direntsToSftpEntries ds).length = count := by
    rw [hds_eq]
    simpa [direntsToSftpEntries] using hsp.hplen
  have hwr_ds : out0.toList.take wPos =
      Parser.fmtBE 4 0 ++ [Sftp.fxpName] ++ Parser.fmtBE 4 reqId.toNat ++ Parser.fmtBE 4 0 ++
        Sftp.encodeEntries (direntsToSftpEntries ds) := by
    rw [hds_eq]
    exact hsp.hwr
  have hb2 : out2.toList = out1.toList.take 9 ++
      Parser.fmtBE 4 (direntsToSftpEntries ds).length ++ out1.toList.drop 13 := by
    rw [hlen_ent]
    exact hpatch.2.2
  have hcnt_lt : (direntsToSftpEntries ds).length < 2 ^ 32 := by
    have := hinv.hcnt_le
    omega
  exact readdir_patch_eq ⟨hinv.hw_ge, hinv.hw_le, hcnt_lt, hwr_ds, hpatch.2.1, hb2⟩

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
      ReaddirLoopInv dentBuf nb reqId.toNat pref.length w'.pos w'.end pos' count'.toNat
        stopped' sftpOutBuf' do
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

/-- Derive `direntReclenAt` equality from byte indexing at `pos + 16` and `pos + 17`. -/
private theorem direntReclenAt_eq_bytes {dentBuf : Vector UInt8 512} {pos : Nat}
    (h : pos + 20 ≤ 512) :
    direntReclenAt dentBuf pos =
      (dentBuf[pos + 16]'(by omega)).toNat + (dentBuf[pos + 17]'(by omega)).toNat * 256 := by
  simp only [direntReclenAt,
    List.getElem?_eq_getElem (show pos + 16 < dentBuf.toList.length by
      simp only [Vector.length_toList]
      omega),
    List.getElem?_eq_getElem (show pos + 17 < dentBuf.toList.length by
      simp only [Vector.length_toList]
      omega),
    Option.getD_some, Vector.getElem_toList]

/-- Contradict `ParsedDirentAt` when `findDirentNameLen` returned `err ()`. -/
private theorem dirent_name_err_false {dentBuf : Vector UInt8 512} {nb pos : Nat}
    {d : Sftp.Dirent64} {rest : List UInt8}
    (hat : ParsedDirentAt dentBuf nb pos d rest)
    (herr : ∀ name pad,
      Parser.splitByte 0 ((dentBuf.toList.drop (pos + 19)).take
        (pos + direntReclenAt dentBuf pos - (pos + 19))) = some (name, pad) → name = []) :
    False := by
  rcases hat.hsplit with ⟨pad, hsp, hne⟩
  rw [← Nat.add_sub_add_left pos _ 19] at hsp
  exact hne (herr d.name pad hsp)

/-- Advance `ReaddirSync` by one decoded `linux_dirent64` entry. -/
private theorem readdir_sync_advance {dentBuf : Vector UInt8 512}
    {nb reqId prefLen wPos pos reclen nameLen count : Nat}
    {out0 out1 : Vector UInt8 1024} {ds : List Sftp.Dirent64}
    (hs : ReaddirSync dentBuf nb reqId prefLen wPos pos count false out0 ds)
    (hstep : nb ≤ 512 ∧ pos + 20 ≤ nb ∧
      reclen = direntReclenAt dentBuf pos ∧
      (1 ≤ nameLen ∧ pos + 19 + nameLen < pos + reclen ∧
        (∀ k, k < nameLen → dentBuf.toList[pos + 19 + k]? ≠ some 0) ∧
        dentBuf.toList[pos + 19 + nameLen]? = some 0) ∧
      out1.toList.take (wPos + 12 + 2 * nameLen) =
        out0.toList.take wPos ++
          Sftp.encodeEntries [⟨(dentBuf.toList.drop (pos + 19)).take nameLen,
            (dentBuf.toList.drop (pos + 19)).take nameLen, {}⟩]) :
    ReaddirSync dentBuf nb reqId (prefLen + 1) (wPos + 12 + 2 * nameLen)
      (pos + reclen) (count + 1) false out1 ds := by
  rcases hstep with ⟨hnb, hpos20, hrc, hfn, hwr_step⟩
  rcases hs.hsplit with ⟨pDs, sDs, hsp⟩
  have hceq_now : count = prefLen := hs.hceq (by omega)
  have hadv := dirent_step_advance {
    dentBuf := dentBuf, nb := nb, pos := pos, reclen := reclen, nameLen := nameLen
    prefixDs := pDs, suffixDs := sDs
    hnb := hnb, hpos_lt := by omega
    hrc_def := fun _ _ => by rw [hrc, direntReclenAt_eq_bytes (by omega)]
    hsuf := hsp.hsuf, hname_ok := hfn
  }
  rcases hadv with ⟨d, tail, hout⟩
  have hsuf_eq : sDs = d :: tail := hout.hsuf_eq
  refine ⟨rfl, fun _ => by omega, pDs ++ [d], tail,
    ⟨by simp [hsp.hds_eq, hsuf_eq], by simp [hsp.hplen], hout.htail, ?_⟩⟩
  rw [← hout.hdname] at hwr_step
  exact readdir_step_written ⟨hwr_step, hsp.hwr, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- Output-buffer and window wiring facts from one `writeReaddirEntry` call. -/
private structure ReaddirWriteStep (dentBuf : Vector UInt8 512)
    (wLo wHi w3Lo w3Hi b1Lo b1Hi w1Lo w1Hi pos nameLen : Nat)
    (out0 out1 : Vector UInt8 1024) (a5List x3List nameList : List UInt8) :
    Prop where
  /-- Postcondition prefix written by `writeReaddirEntry`. -/
  hw1 : a5List.take b1Lo =
    x3List.take w3Lo ++ Sftp.encodeEntries [⟨nameList, nameList, {}⟩]
  /-- Writer cursor advanced by `12 + 2 * nameLen`. -/
  hb1lo : b1Lo = w3Lo + 12 + 2 * nameLen
  /-- Writer upper bound preserved by `writeReaddirEntry`. -/
  hb1hi : b1Hi = w3Hi
  /-- Output buffer list matches `a5List`. -/
  ha5 : out1.toList = a5List
  /-- Input buffer list matches `x3List`. -/
  hx3 : x3List = out0.toList
  /-- Sub-window lower bound matches `wLo`. -/
  hw3lo : w3Lo = wLo
  /-- Sub-window upper bound matches `wHi`. -/
  hw3hi : w3Hi = wHi
  /-- Updated window lower bound matches `b1Lo`. -/
  hw1lo : w1Lo = b1Lo
  /-- Updated window upper bound matches `b1Hi`. -/
  hw1hi : w1Hi = b1Hi
  /-- Name slice equals the `nameLen` bytes starting at `pos + 19`. -/
  hslice : nameList = (dentBuf.toList.drop (pos + 19)).take nameLen

/-- Arithmetic and NUL-termination bounds for one decoded `linux_dirent64` record. -/
private structure ReaddirStepBounds (dentBuf : Vector UInt8 512)
    (nb wLo pos reclen nameLen : Nat) : Prop where
  /-- Buffer length fits in 512 bytes. -/
  hnb : nb ≤ 512
  /-- At least one minimum-size record remains. -/
  hpos20 : pos + 20 ≤ nb
  /-- Encoded entry fits in the 1024-byte reply buffer. -/
  hwfit : wLo + 12 + 2 * nameLen ≤ 1024
  /-- Decoded `reclen` equals `direntReclenAt dentBuf pos`. -/
  hrc : reclen = direntReclenAt dentBuf pos
  /-- Record ends within `nb`. -/
  hrcnb : pos + reclen ≤ nb
  /-- Entry name is non-empty. -/
  hnl1 : 1 ≤ nameLen
  /-- Entry name plus NUL terminator lies inside the record. -/
  hnl2 : pos + 19 + nameLen < pos + reclen
  /-- Bytes before `nameLen` are non-zero. -/
  hnz : ∀ k, k < nameLen → dentBuf.toList[pos + 19 + k]? ≠ some 0
  /-- Byte at `nameLen` is NUL. -/
  hnul : dentBuf.toList[pos + 19 + nameLen]? = some 0

/-- Advance `ReaddirLoopInv` across a successful `writeReaddirEntry` call. -/
private theorem readdir_loop_step_ok {dentBuf : Vector UInt8 512}
    {nb reqId prefLen wLo wHi w3Lo w3Hi b1Lo b1Hi w1Lo w1Hi pos reclen nameLen count : Nat}
    {out0 out1 : Vector UInt8 1024} {a5List x3List nameList : List UInt8}
    (hinv : ReaddirLoopInv dentBuf nb reqId prefLen wLo wHi pos count false out0)
    (hstep : ReaddirWriteStep dentBuf wLo wHi w3Lo w3Hi b1Lo b1Hi w1Lo w1Hi pos nameLen
      out0 out1 a5List x3List nameList ∧ ReaddirStepBounds dentBuf nb wLo pos reclen nameLen) :
    ReaddirLoopInv dentBuf nb reqId (prefLen + 1) w1Lo w1Hi (pos + reclen) (count + 1)
      false out1 := by
  rcases hstep with ⟨hwr, hbounds⟩
  have hw_ge := hinv.hw_ge
  have hw_end := hinv.hw_end
  have hcnt_le := hinv.hcnt_le
  have hpos_cnt := hinv.hpos_cnt
  have hw_bound := hinv.hw_bound
  have hb1lo := hwr.hb1lo
  have hb1hi := hwr.hb1hi
  have hw3lo := hwr.hw3lo
  have hw3hi := hwr.hw3hi
  have hw1lo := hwr.hw1lo
  have hw1hi := hwr.hw1hi
  have hnb := hbounds.hnb
  have hpos20 := hbounds.hpos20
  have hwfit := hbounds.hwfit
  have hrcnb := hbounds.hrcnb
  have hnl1 := hbounds.hnl1
  have hnl2 := hbounds.hnl2
  have hwr_step : out1.toList.take (wLo + 12 + 2 * nameLen) =
      out0.toList.take wLo ++
        Sftp.encodeEntries [⟨(dentBuf.toList.drop (pos + 19)).take nameLen,
          (dentBuf.toList.drop (pos + 19)).take nameLen, {}⟩] := by
    rw [hwr.ha5, ← hwr.hslice, ← hwr.hx3, ← hw3lo, ← hb1lo]
    exact hwr.hw1
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun ds hds => ?_⟩
  rw [show w1Lo = wLo + 12 + 2 * nameLen by omega]
  exact readdir_sync_advance (hinv.hsync ds hds)
    ⟨hnb, hpos20, hbounds.hrc, ⟨hnl1, hnl2, hbounds.hnz, hbounds.hnul⟩, hwr_step⟩

/-- Establish `ReaddirLoopInv` at loop entry immediately after `writeReaddirHdr`. -/
private theorem readdir_loop_entry_inv {dentBuf : Vector UInt8 512} {outBuf : Vector UInt8 1024}
    {nb reqId wLo wHi : Nat} {a2List : List UInt8}
    (h : (wLo = 13 ∧ wHi = 1024) ∧ outBuf.toList = a2List ∧
      a2List.take 13 =
        Parser.fmtBE 4 0 ++ [104] ++ Parser.fmtBE 4 reqId ++ Parser.fmtBE 4 0) :
    ReaddirLoopInv dentBuf nb reqId 0 wLo wHi 0 0 false outBuf := by
  rcases h with ⟨hwh, hout, htake⟩
  refine ⟨by omega, by omega, hwh.2, by omega, by omega, by omega, by omega, fun ds hds => ?_⟩
  refine ⟨rfl, fun _ => rfl, [], ds, ⟨rfl, rfl, (by simpa using hds), ?_⟩⟩
  rw [hout, hwh.1]
  simpa [direntsToSftpEntries, Sftp.encodeEntries, List.append_assoc] using htake

/-- Close `ReaddirLoopInv` when a record-length or NUL-name check fails at `pos < nb`. -/
private theorem readdir_invalid_stop_cases {dentBuf : Vector UInt8 512}
    {nb reqId prefLen wLo wHi pos count : Nat} {stopped : Bool} {outBuf : Vector UInt8 1024}
    (hinv : ReaddirLoopInv dentBuf nb reqId prefLen wLo wHi pos count stopped outBuf)
    (h : nb ≤ 512 ∧ pos < nb ∧
      (nb < pos + 20 ∨
        (pos + 20 ≤ nb ∧ ∀ h20 : pos + 20 ≤ 512,
          let rc := (dentBuf[pos + 16]'(by omega)).toNat +
            (dentBuf[pos + 17]'(by omega)).toNat * 256
          rc < 20 ∨ nb < pos + rc ∨
            ∀ name pad,
              Parser.splitByte 0 ((dentBuf.toList.drop (pos + 19)).take
                (pos + rc - (pos + 19))) = some (name, pad) → name = []))) :
    ReaddirLoopInv dentBuf nb reqId (prefLen + 1) wLo wHi pos count true outBuf := by
  apply readdir_invalid_stop_false hinv ⟨h.1, h.2.1, fun _ _ d rest hat => ?_⟩
  have hmin := hat.hmin
  have hrc_ge := hat.hrc_ge
  have hrc_le := hat.hrc_le
  simp only [dirent64MinRecLen] at hmin hrc_ge
  rcases h.2.2 with h20 | ⟨h20, hbad⟩
  · omega
  · have hrc_eq := direntReclenAt_eq_bytes (dentBuf := dentBuf) (pos := pos) (by omega)
    rcases hbad (by omega) with hlt | hgt | herr
    · omega
    · omega
    · exact dirent_name_err_false hat (by
        rw [hrc_eq]
        exact herr)

/-- Project the arithmetic bounds out of `ReaddirLoopInv` for linear-arithmetic goals. -/
private theorem readdir_loop_bounds {dentBuf : Vector UInt8 512}
    {nb reqId prefLen wLo wHi pos count : Nat} {stopped : Bool} {outBuf : Vector UInt8 1024}
    (hinv : ReaddirLoopInv dentBuf nb reqId prefLen wLo wHi pos count stopped outBuf) :
    (13 ≤ wLo ∧ wLo ≤ 1024 ∧ wHi = 1024) ∧
      (pos ≤ nb ∧ count ≤ prefLen ∧ 20 * count ≤ pos ∧ wLo + 28 * count ≤ 13 + 2 * pos) :=
  ⟨⟨hinv.hw_ge, hinv.hw_le, hinv.hw_end⟩,
    ⟨hinv.hpos_le, hinv.hcnt_le, hinv.hpos_cnt, hinv.hw_bound⟩⟩

/-- Wrap `readdir_loop_step_ok` with `UInt64` counter increment and `direntReclenAt` decoding. -/
private theorem readdir_write_entry_step {dentBuf : Vector UInt8 512}
    {nb reqId prefLen wLo wHi w3Lo w3Hi b1Lo b1Hi w1Lo w1Hi pos nameLen : Nat}
    {count : UInt64} {out0 out1 : Vector UInt8 1024}
    (hinv : ReaddirLoopInv dentBuf nb reqId prefLen wLo wHi pos count.toNat false out0)
    (hstep : (nb ≤ 512 ∧ pos + 20 ≤ nb ∧ wLo + 12 + 2 * nameLen ≤ 1024 ∧ count.toNat < 26) ∧
      (∃ a5List x3List nameList,
        ReaddirWriteStep dentBuf wLo wHi w3Lo w3Hi b1Lo b1Hi w1Lo w1Hi pos nameLen
          out0 out1 a5List x3List nameList) ∧
      (∀ h20 : pos + 20 ≤ 512,
        let rc := (dentBuf[pos + 16]'(by omega)).toNat +
          (dentBuf[pos + 17]'(by omega)).toNat * 256
        pos + rc ≤ nb ∧ 1 ≤ nameLen ∧ pos + 19 + nameLen < pos + rc ∧
        (∀ k, k < nameLen → dentBuf.toList[pos + 19 + k]? ≠ some 0) ∧
        dentBuf.toList[pos + 19 + nameLen]? = some 0)) :
    ReaddirLoopInv dentBuf nb reqId (prefLen + 1) w1Lo w1Hi
      (pos + ((dentBuf[pos + 16]'(by
          have := hstep.1
          omega)).toNat +
        (dentBuf[pos + 17]'(by
          have := hstep.1
          omega)).toNat * 256))
      (count + 1).toNat false out1 := by
  rcases hstep with ⟨hb, hex, hfnAll⟩
  rcases hb with ⟨hnb, hpos20, hwfit, hcnt26⟩
  rcases hex with ⟨_, _, _, hwr⟩
  rcases hfnAll (by omega) with ⟨hrcnb, hnl1, hfn⟩
  have hcnt : (count + 1).toNat = count.toNat + 1 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]
    omega
  have hrc_eq := direntReclenAt_eq_bytes (dentBuf := dentBuf) (pos := pos) (by omega)
  rw [hcnt]
  exact readdir_loop_step_ok hinv
    ⟨hwr, ⟨hnb, hpos20, hwfit, hrc_eq.symm, hrcnb, hnl1, hfn.1, hfn.2.1, hfn.2.2⟩⟩

/-- Finalize `encodeSftpReaddirName` at loop exit, normalizing `UInt64.ofNat (wLo - 4)`. -/
private theorem readdir_exit_patch {dentBuf : Vector UInt8 512}
    {nb wLo wHi pos count : Nat} {reqId : UInt32}
    {out0 out1 out2 : Vector UInt8 1024}
    (hinv : ∃ stopped, ReaddirLoopInv dentBuf nb reqId.toNat 26 wLo wHi pos count stopped out0)
    (hpatch : (nb ≤ 512 ∧ wLo ≤ 1024) ∧
      out1.toList = out0.toList.take 0 ++ Parser.fmtBE 4 (UInt64.ofNat (wLo - 4)).toNat ++
        out0.toList.drop 4 ∧
      out2.toList = out1.toList.take 9 ++ Parser.fmtBE 4 count ++ out1.toList.drop 13) :
    wLo ≤ 1024 ∧
      ∀ ds, Sftp.parseDirents64 (dentBuf.toList.take nb) = some ds →
        out2.toList.take wLo =
          Sftp.encodeSftp (.name (UInt32.ofNat reqId.toNat) (direntsToSftpEntries ds)) := by
  rcases hpatch with ⟨hbn, hp1, hp2⟩
  have hmod : (UInt64.ofNat (wLo - 4)).toNat = wLo - 4 := by
    simp only [UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    omega
  refine ⟨hbn.2, readdir_exit_finalize hinv ⟨hbn.1, ?_, hp2⟩⟩
  simpa [hmod] using hp1

mp prove encodeSftpReaddirName by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [encodeSftpReaddirName.Pre, encodeSftpReaddirName.Post, writeReaddirHdr.Pre,
      writeReaddirHdr.Post, writeReaddirEntry.Pre, writeReaddirEntry.Post, findDirentNameLen.Pre,
      findDirentNameLen.Post, patchBE4At1024.Pre, patchBE4At1024.Post, Window.pos, Window.end,
      Slice.len, Slice.toList_ofVector, Slice.toList_toVector, Vector.length_toList,
      Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64, Scalar.bound_u64,
      UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, sizeMax, length_range_usize, dirent64HeaderLen,
      dirent64MinRecLen, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.false_eq_true, Bool.true_eq_false, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left,
      Nat.add_eq_zero_iff, eq_19_0, and_false, false_and, and_self, ↓reduceIte] at *
  all_goals try contradiction
  all_goals try have := readdir_loop_bounds hinv
  mp_case loop_entry =>
    rcases h_writeReaddirHdr with ⟨⟨hw1, hlo1, _⟩, _⟩
    simp only [written, hlo1] at hw1
    exact readdir_loop_entry_inv ⟨⟨by omega, by omega⟩, by assumption, hw1⟩
  mp_case obligation =>
    try have := Window.inside ‹Window 0 1024›
    first | trivial | omega | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  mp_case loop_step =>
    obtain ⟨rfl, _hplt⟩ := Range.split_usize hsplit
    have hwin := Window.inside ‹Window 0 1024›
    try simp only [List.length_append, List.length_singleton]
    first
    | trivial | omega | exact ⟨by omega, by omega⟩
    | (have hfn := h_findDirentNameLen.1 _ h_findDirentNameLen_ok
       omega)
    | exact readdir_invalid_stop_cases hinv ⟨by omega, ‹pos' < nb›, by
        first
        | exact Or.inl (by omega)
        | exact Or.inr ⟨by omega, fun _ => Or.inl (by omega)⟩
        | exact Or.inr ⟨by omega, fun _ => Or.inr (Or.inl (by omega))⟩
        | exact Or.inr ⟨by omega, fun _ => Or.inr (Or.inr (h_findDirentNameLen.2
            (h_findDirentNameLen_err.trans (congrArg err (Subsingleton.elim _ ())))))⟩⟩
    | exact readdir_step_preserve hinv fun hst => by
        first | assumption | exact absurd hst ‹¬stopped' = false›
    | (rcases h_writeReaddirEntry with ⟨⟨hw1, hlo1, hhi1⟩, _⟩
       simp only [written] at hw1
       have hlo1' := readdir_entry_len (a := pos' + 19) (v := dentBuf) hlo1 (by assumption) (by omega)
       have hstop : stopped' = false := by assumption
       rw [hstop] at hinv ⊢
       exact readdir_write_entry_step hinv ⟨⟨by omega, by omega, by omega, by omega⟩,
         ⟨_, _, _, hw1, hlo1', hhi1, by assumption, by assumption, by omega, by omega, by omega,
           by omega, by assumption⟩,
         fun _ => ⟨by omega, h_findDirentNameLen.1 _ h_findDirentNameLen_ok⟩⟩)
    | grind only [Slice.bounded, Window.inside, Vector.length_toList, List.length_take,
        List.length_drop, sizeMax]
  mp_case loop_exit =>
    first
    | trivial | omega
    | exact readdir_exit_patch ⟨stopped', hinv⟩
        ⟨⟨by omega, by omega⟩, h_patchBE4At1024, h_patchBE4At1024_2⟩
  all_goals
    try simp only [UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    first
    | omega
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

/-- Loop invariant for shifting `rxBuf` left by `n` bytes in `sftpRxConsume`. -/
private structure RxConsumeInv (rxBuf cur : Vector UInt8 sftpRxBufCap)
    (rxLen n prefLen : Nat) : Prop where
  /-- Shifted prefix `j < min prefLen (rxLen - n)` equals original byte `n + j`. -/
  hshifted : ∀ j, j < min prefLen (rxLen - n) → cur.toList[j]? = rxBuf.toList[n + j]?
  /-- Unwritten tail `min prefLen (rxLen - n) ≤ j < rxLen` still holds original byte `j`. -/
  htail : ∀ j, min prefLen (rxLen - n) ≤ j → j < rxLen → cur.toList[j]? = rxBuf.toList[j]?

/-- Advance `RxConsumeInv` across one copy iteration `k < rxLen - n`. -/
private theorem rxConsume_step_copy {rxBuf cur : Vector UInt8 sftpRxBufCap}
    {rxLen n k : Nat} (hinv : RxConsumeInv rxBuf cur rxLen n k)
    (hb : n ≤ rxLen ∧ rxLen ≤ sftpRxBufCap ∧ k < rxLen - n) :
    RxConsumeInv rxBuf (cur.set k (cur[n + k]'(by omega)) (by omega)) rxLen n (k + 1) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [Nat.min_eq_left (by omega)] at hj
    by_cases hjk : j = k
    · subst hjk
      rw [List.getElem?_eq_getElem (by
          simp only [Vector.length_toList]
          omega),
        Vector.getElem_toList, Vector.getElem_set_self]
      have hsrc := hinv.htail (n + j) (Nat.le_trans (Nat.min_le_left _ _) (by omega)) (by omega)
      rwa [List.getElem?_eq_getElem (by
          simp only [Vector.length_toList]
          omega),
        Vector.getElem_toList] at hsrc
    · rw [List.getElem?_eq_getElem (by
          simp only [Vector.length_toList]
          omega),
        Vector.getElem_toList, Vector.getElem_set, ite_eq_right (by omega)]
      have hp := hinv.hshifted j (by
        rw [Nat.min_eq_left (by omega)]
        omega)
      rwa [List.getElem?_eq_getElem (by
          simp only [Vector.length_toList]
          omega),
        Vector.getElem_toList] at hp
  · intro j hj1 hj2
    rw [Nat.min_eq_left (by omega)] at hj1
    rw [List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega),
      Vector.getElem_toList, Vector.getElem_set, ite_eq_right (by omega)]
    have hp := hinv.htail j (Nat.le_trans (Nat.min_le_left _ _) (by omega)) hj2
    rwa [List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega),
      Vector.getElem_toList] at hp

/-- Preserve `RxConsumeInv` across a no-op iteration when `rxLen - n ≤ k`. -/
private theorem rxConsume_step_skip {rxBuf cur : Vector UInt8 sftpRxBufCap}
    {rxLen n k : Nat} (hinv : RxConsumeInv rxBuf cur rxLen n k) (hge : rxLen - n ≤ k) :
    RxConsumeInv rxBuf cur rxLen n (k + 1) :=
  ⟨fun j hj => hinv.hshifted j (by
      rw [Nat.min_eq_right hge]
      rw [Nat.min_eq_right (by omega)] at hj
      exact hj),
    fun j hj1 hj2 => hinv.htail j (by
      rw [Nat.min_eq_right hge]
      rw [Nat.min_eq_right (by omega)] at hj1
      exact hj1) hj2⟩

/-- Finalize `sftpRxConsume` at loop exit from `RxConsumeInv`. -/
private theorem rxConsume_exit {rxBuf cur : Vector UInt8 sftpRxBufCap}
    {rxLen n : Nat} (hinv : RxConsumeInv rxBuf cur rxLen n sftpRxBufCap)
    (hb : n ≤ rxLen ∧ rxLen ≤ sftpRxBufCap) :
    cur.toList.take (rxLen - n) = (rxBuf.toList.take rxLen).drop n := by
  rcases hb with ⟨h1, h2⟩
  have hcap : sftpRxBufCap = 8192 := rfl
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_drop, Vector.length_toList]
    omega)
  intro j hj1 _
  have hjr : j < rxLen - n := by
    simp only [List.length_take, Vector.length_toList] at hj1
    omega
  have heq := hinv.hshifted j (by omega)
  rw [List.getElem?_eq_getElem (by
      simp only [Vector.length_toList]
      omega),
    List.getElem?_eq_getElem (by
      simp only [Vector.length_toList]
      omega)] at heq
  simpa [List.getElem_take, List.getElem_drop] using Option.some.inj heq

/- Shift out the leading `n` consumed bytes from `rxBuf[0..<rxLen]`. -/
set_option mp.autoProve false in
public mp def sftpRxConsume (rxBuf : &mut Arr UInt8 sftpRxBufCap) (rxLen : &mut usize) (n : usize)
    requires n ≤ rxLen ∧ rxLen ≤ sftpRxBufCap
    ensures rxLen' = rxLen - n ∧ rxLen' ≤ sftpRxBufCap ∧
      rxBuf'.toList.take rxLen' = (rxBuf.toList.take rxLen).drop n : Unit := do
  let rem := rxLen - n
  for i in 0...<sftpRxBufCap invariant pref _ => RxConsumeInv rxBuf rxBuf' rxLen n pref.length do
    if i < rem then
      rxBuf[i] := rxBuf[n + i]
  rxLen := rem

mp prove sftpRxConsume by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [sftpRxConsume.Pre, sftpRxConsume.Post, sftpRxBufCap, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, length_range_usize, decide_eq_true_eq] at *
  all_goals have hcap : sftpRxBufCap = 8192 := rfl
  mp_case loop_entry =>
    exact ⟨(fun _ hj => by simp at hj), (fun _ _ _ => rfl)⟩
  mp_case loop_step =>
    obtain ⟨rfl, _hplt⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | exact rxConsume_step_copy hinv ⟨by omega, by omega, by omega⟩
    | exact rxConsume_step_skip hinv (by omega)
  mp_case loop_exit =>
    exact ⟨trivial, by omega, rxConsume_exit hinv ⟨by omega, by omega⟩⟩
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
         rw [List.getElem?_eq_getElem (by
             simp only [Vector.length_toList]
             omega),
           Vector.getElem_toList, Vector.getElem_set_self,
           List.getElem?_eq_getElem (by
             simp only [Vector.length_toList]
             omega),
           Vector.getElem_toList]
       · rw [List.getElem?_eq_getElem (by
             simp only [Vector.length_toList]
             omega),
           Vector.getElem_toList, Vector.getElem_set, ite_eq_right (by omega)]
         have hp := hinv j (by omega)
         rwa [List.getElem?_eq_getElem (by
             simp only [Vector.length_toList]
             omega),
           Vector.getElem_toList] at hp)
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
    rw [List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega),
      List.getElem?_eq_getElem (by
        simp only [Vector.length_toList]
        omega)] at heq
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
  all_goals try (
    intro _ h
    cases h)
  all_goals try (
    intro _ h
    cases h
    exact ⟨by omega, by omega, by omega⟩)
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
    exact ⟨by omega, hinv, fun dlen hd => by
      cases hd
      exact ⟨rfl, by omega⟩⟩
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
  all_goals try (
    intro h
    cases h)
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
