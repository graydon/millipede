module

public import Millipede.Meta
public import Millipede.Lib.Bytes
public import Millipede.Lib.Writer

/-!
# Verified SSH channel and SFTP v3 protocol layer

This module specifies and implements the SSH Connection Protocol framing of RFC 4254 and the
SFTP v3 packet layer of `draft-ietf-secsh-filexfer-02`. It pairs pure Lean wire models (`encode`
and `decode` over byte lists) with Millipede codecs (`mp def` over writers and cursors), a
bounded SFTP handle table, and an SSH channel window state machine.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Examples.Ssh.Sftp

open Millipede Millipede.Lib

/-! ## Protocol constants and bounds -/

/-- RFC 4254 SSH Connection Protocol message numbers (90–100) and limits. -/
public abbrev sshMsgChannelOpen : UInt8 := 90
public abbrev sshMsgChannelOpenConfirm : UInt8 := 91
public abbrev sshMsgChannelOpenFailure : UInt8 := 92
public abbrev sshMsgChannelWindowAdjust : UInt8 := 93
public abbrev sshMsgChannelData : UInt8 := 94
public abbrev sshMsgChannelExtData : UInt8 := 95
public abbrev sshMsgChannelEof : UInt8 := 96
public abbrev sshMsgChannelClose : UInt8 := 97
public abbrev sshMsgChannelRequest : UInt8 := 98
public abbrev sshMsgChannelSuccess : UInt8 := 99
public abbrev sshMsgChannelFailure : UInt8 := 100
public abbrev sshMaxWindow : Nat := 4294967295
public abbrev sshMaxPacket : Nat := 32768

/-- SFTP v3 packet types (`SSH_FXP_*`) and attribute flags. -/
public abbrev sftpVersion : Nat := 3
public abbrev fxpInit : UInt8 := 1
public abbrev fxpVersion : UInt8 := 2
public abbrev fxpOpen : UInt8 := 3
public abbrev fxpClose : UInt8 := 4
public abbrev fxpRead : UInt8 := 5
public abbrev fxpWrite : UInt8 := 6
public abbrev fxpFstat : UInt8 := 8
public abbrev fxpOpendir : UInt8 := 11
public abbrev fxpReaddir : UInt8 := 12
public abbrev fxpRealpath : UInt8 := 16
public abbrev fxpStatus : UInt8 := 101
public abbrev fxpHandle : UInt8 := 102
public abbrev fxpData : UInt8 := 103
public abbrev fxpName : UInt8 := 104
public abbrev fxpAttrs : UInt8 := 105
public abbrev attrFlagSize : UInt32 := 0x00000001
public abbrev attrFlagUidGid : UInt32 := 0x00000002
public abbrev attrFlagPerms : UInt32 := 0x00000004
public abbrev attrFlagAcmodtime : UInt32 := 0x00000008
public abbrev attrFlagExt : UInt32 := 0x80000000

/-- Handle table capacity (`0..maxHandles - 1`) and protocol bounds. -/
public abbrev maxHandles : Nat := 16
public abbrev maxHandleLen : Nat := 64
public abbrev maxPathLen : Nat := 4096
public abbrev maxIoLen : Nat := 32768
public abbrev maxSftpPacketLen : Nat := 65536
public abbrev maxChanTextLen : Nat := 1024
public abbrev maxNameCount : Nat := 128
public abbrev maxExtCount : Nat := 8
public abbrev maxAttrStrLen : Nat := 256
public abbrev maxU64 : UInt64 := 18446744073709551615

/-- A valid SFTP path is non-empty, within `maxPathLen`, and contains no NUL byte. -/
@[expose] public def ValidPath (b : List UInt8) : Prop := 1 ≤ b.length ∧ b.length ≤ maxPathLen ∧ (0 : UInt8) ∉ b
@[expose] public def validPathB (b : List UInt8) : Bool := 1 ≤ b.length && b.length ≤ maxPathLen && !(b.contains 0)
@[simp] public theorem validPathB_eq (b : List UInt8) : validPathB b = true ↔ ValidPath b := by simp [validPathB, ValidPath, Bool.and_eq_true, List.contains_eq_mem, and_assoc]
/-- A valid SFTP handle token is non-empty and within `maxHandleLen`. -/
@[expose] public def ValidHandle (b : List UInt8) : Prop := 1 ≤ b.length ∧ b.length ≤ maxHandleLen
@[expose] public def nonEmptyB (b : List UInt8) : Bool := !b.isEmpty
@[expose] public def noNulB (b : List UInt8) : Bool := !(b.contains 0)
@[simp] theorem nonEmptyB_eq (b : List UInt8) : nonEmptyB b = true ↔ 1 ≤ b.length := by simp [nonEmptyB, Nat.succ_le_iff, List.length_pos_iff.symm]
@[simp] theorem noNulB_eq (b : List UInt8) : noNulB b = true ↔ (0 : UInt8) ∉ b := by simp [noNulB, List.contains_eq_mem]
@[expose] public def subsystemTagBytes : List UInt8 := [115, 117, 98, 115, 121, 115, 116, 101, 109]
@[expose] public def sftpNameBytes : List UInt8 := [115, 102, 116, 112]

/-! ## Pure Lean wire combinators -/

@[expose] public def encodeU32 (v : UInt32) : List UInt8 := encodeBE 4 v.toNat
@[expose] public def encodeU64 (v : UInt64) : List UInt8 := encodeBE 8 v.toNat
@[expose] public def encodeSshBytes (b : List UInt8) : List UInt8 := encodeBE 4 b.length ++ b
@[expose] public def encodeBool (f : Bool) : List UInt8 := [if f then 1 else 0]
@[expose] public def parseThen {α β : Type} (o : Option (α × List UInt8)) (k : α → List UInt8 → Option β) : Option β := match o with | some (a, r) => k a r | none => none
@[expose] public def guardOpt {α : Type} (c : Prop) [Decidable c] (x : Option α) : Option α := if c then x else none
@[expose] public def exactEnd {α : Type} : Option (α × List UInt8) → Option α | some (v, []) => some v | _ => none
@[expose] public def takeBool : List UInt8 → Option (Bool × List UInt8) | [] => none | b :: r => some (b != 0, r)
@[expose] public def takeU32 (b : List UInt8) : Option (UInt32 × List UInt8) := if b.length < 4 then none else some (UInt32.ofNat (decodeBE (b.take 4)), b.drop 4)
@[expose] public def takeU64 (b : List UInt8) : Option (UInt64 × List UInt8) := if b.length < 8 then none else some (UInt64.ofNat (decodeBE (b.take 8)), b.drop 8)
@[expose] public def takeSshBytes (maxLen : Nat) (b : List UInt8) : Option (List UInt8 × List UInt8) :=
  parseThen (takeU32 b) fun len r => guardOpt (len.toNat ≤ maxLen ∧ len.toNat ≤ r.length) (some (r.take len.toNat, r.drop len.toNat))
@[expose] public def takeChecked (maxLen : Nat) (pred : List UInt8 → Bool) (b : List UInt8) : Option (List UInt8 × List UInt8) :=
  parseThen (takeSshBytes maxLen b) fun x r => guardOpt (pred x) (some (x, r))
@[expose] public def takeIdBytes (maxLen : Nat) (pred : List UInt8 → Bool) (r : List UInt8) : Option (UInt32 × List UInt8) :=
  exactEnd <| parseThen (takeU32 r) fun id r1 => parseThen (takeChecked maxLen pred r1) fun x r2 => some ((id, x), r2)

@[simp] theorem parseThen_some {α β : Type} (a : α) (r : List UInt8) (k : α → List UInt8 → Option β) : parseThen (some (a, r)) k = k a r := rfl
@[simp] theorem exactEnd_some_nil {α : Type} (x : α) : exactEnd (some (x, [])) = some x := rfl
@[simp] theorem guardOpt_pos {α : Type} {c : Prop} [Decidable c] {x : Option α} (h : c) : guardOpt c x = x := by simp [guardOpt, h]
theorem parseThen_eq_some {α β : Type} {o : Option (α × List UInt8)} {k : α → List UInt8 → Option β} {b : β} :
    parseThen o k = some b ↔ ∃ a r, o = some (a, r) ∧ k a r = some b := by cases o with | none => simp [parseThen] | some p => exact ⟨fun h => ⟨p.1, p.2, rfl, h⟩, fun ⟨_, _, heq, h⟩ => by cases heq; exact h⟩
theorem guardOpt_eq_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {b : α} : guardOpt c x = some b ↔ c ∧ x = some b := by by_cases h : c <;> simp [guardOpt, h]
theorem exactEnd_eq_some {α : Type} {o : Option (α × List UInt8)} {v : α} : exactEnd o = some v ↔ o = some (v, []) := by cases o with | none => simp [exactEnd] | some p => cases p with | mk _ r => cases r <;> simp [exactEnd]
@[simp] public theorem length_encodeBE (w v : Nat) : (encodeBE w v).length = w := by induction w generalizing v <;> simp_all [encodeBE]
@[simp] theorem length_encodeU32 (v : UInt32) : (encodeU32 v).length = 4 := length_encodeBE 4 v.toNat
theorem u32_ofNat_toNat {n : Nat} (h : n ≤ maxSftpPacketLen) : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h (by decide))
theorem le_pkt {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ maxSftpPacketLen) : a ≤ maxSftpPacketLen := Nat.le_trans h1 h2
@[simp] public theorem takeU32_encode (v : UInt32) (r : List UInt8) : takeU32 (encodeU32 v ++ r) = some (v, r) := by unfold takeU32 encodeU32; simp [length_encodeBE, List.take_left', List.drop_left', Nat.mod_eq_of_lt v.toNat_lt]
@[simp] public theorem takeU32_encode_nil (v : UInt32) : takeU32 (encodeU32 v) = some (v, []) := by simpa using takeU32_encode v []
@[simp] public theorem takeU64_encode (v : UInt64) (r : List UInt8) : takeU64 (encodeU64 v ++ r) = some (v, r) := by unfold takeU64 encodeU64; simp [length_encodeBE, List.take_left', List.drop_left', Nat.mod_eq_of_lt v.toNat_lt]
@[simp] public theorem takeBool_encode (f : Bool) (r : List UInt8) : takeBool (encodeBool f ++ r) = some (f, r) := by cases f <;> rfl
public theorem takeSshBytes_encode (maxLen : Nat) (x r : List UInt8) (hf : x.length ≤ maxLen) (h32 : x.length ≤ maxSftpPacketLen) : takeSshBytes maxLen (encodeSshBytes x ++ r) = some (x, r) := by
  unfold takeSshBytes encodeSshBytes; have h1 : encodeBE 4 x.length = encodeU32 (UInt32.ofNat x.length) := by simp [encodeU32, u32_ofNat_toNat h32]
  rw [List.append_assoc, h1, takeU32_encode]; simp [u32_ofNat_toNat h32, hf]
@[simp] theorem takeSshBytes_encode_nil {maxLen : Nat} {x : List UInt8} (hf : x.length ≤ maxLen) (h32 : x.length ≤ maxSftpPacketLen) : takeSshBytes maxLen (encodeSshBytes x) = some (x, []) := by simpa using takeSshBytes_encode maxLen x [] hf h32
theorem takeChecked_encode {maxLen : Nat} {pred : List UInt8 → Bool} (x r : List UInt8) (hp : pred x = true) (hf : x.length ≤ maxLen) (h32 : x.length ≤ maxSftpPacketLen) :
    takeChecked maxLen pred (encodeSshBytes x ++ r) = some (x, r) := by unfold takeChecked; rw [takeSshBytes_encode maxLen x r hf h32, parseThen_some, guardOpt_pos hp]
@[simp] theorem takeChecked_encode_nil {maxLen : Nat} {pred : List UInt8 → Bool} {x : List UInt8} (hp : pred x = true) (hf : x.length ≤ maxLen) (h32 : x.length ≤ maxSftpPacketLen) :
    takeChecked maxLen pred (encodeSshBytes x) = some (x, []) := by simpa using takeChecked_encode x [] hp hf h32
theorem takeIdBytes_encode {maxLen : Nat} {pred : List UInt8 → Bool} (id : UInt32) (x : List UInt8) (hp : pred x = true) (hf : x.length ≤ maxLen) (h32 : x.length ≤ maxSftpPacketLen) :
    takeIdBytes maxLen pred (encodeU32 id ++ encodeSshBytes x) = some (id, x) := by simp [takeIdBytes, takeChecked_encode_nil hp hf h32]
theorem takeU32_length {b r : List UInt8} {v : UInt32} (h : takeU32 b = some (v, r)) : b.length = 4 + r.length := by unfold takeU32 at h; split at h <;> (first | contradiction | (cases h; simp; omega))
theorem takeSshBytes_bound {maxLen : Nat} {b x r : List UInt8} (h : takeSshBytes maxLen b = some (x, r)) : x.length ≤ maxLen := by
  simp only [takeSshBytes, parseThen_eq_some, guardOpt_eq_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, _, _, rfl, rfl⟩; exact Nat.le_trans (List.length_take_le _ _) (by omega)
theorem takeChecked_bound {maxLen : Nat} {pred : List UInt8 → Bool} {b x r : List UInt8} (h : takeChecked maxLen pred b = some (x, r)) : x.length ≤ maxLen ∧ pred x = true := by
  simp only [takeChecked, parseThen_eq_some, guardOpt_eq_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, hs, hp, rfl, rfl⟩; exact ⟨takeSshBytes_bound hs, hp⟩
theorem takeIdBytes_wf {maxLen : Nat} {pred : List UInt8 → Bool} {r : List UInt8} {id : UInt32} {x : List UInt8} (h : takeIdBytes maxLen pred r = some (id, x)) : x.length ≤ maxLen ∧ pred x = true := by
  simp only [takeIdBytes, exactEnd_eq_some, parseThen_eq_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, _, _, _, hc, ⟨rfl, rfl⟩, rfl⟩; exact takeChecked_bound hc

/-! ## SFTP v3 extension pairs, attributes, and name entries -/

@[expose] public def encodePair (p : List UInt8 × List UInt8) : List UInt8 := encodeSshBytes p.1 ++ encodeSshBytes p.2
@[expose] public def encodePairs : List (List UInt8 × List UInt8) → List UInt8 | [] => [] | p :: ps => encodePair p ++ encodePairs ps
@[expose] public def takePair (maxStr : Nat) (b : List UInt8) : Option ((List UInt8 × List UInt8) × List UInt8) := parseThen (takeSshBytes maxStr b) fun k r1 => parseThen (takeSshBytes maxStr r1) fun v r2 => some ((k, v), r2)
@[expose] public def takePairsCount (maxStr : Nat) : Nat → List UInt8 → Option (List (List UInt8 × List UInt8) × List UInt8)
  | 0, b => some ([], b) | cnt + 1, b => parseThen (takePair maxStr b) fun p r1 => parseThen (takePairsCount maxStr cnt r1) fun more r2 => some (p :: more, r2)
@[expose] public def takePairsAll (maxStr : Nat) : Nat → List UInt8 → Option (List (List UInt8 × List UInt8))
  | _, [] => some [] | 0, _ :: _ => none | fuel + 1, b => parseThen (takePair maxStr b) fun p r1 => (takePairsAll maxStr fuel r1).map (p :: ·)

theorem takePair_encode {maxStr : Nat} (p : List UInt8 × List UInt8) (r : List UInt8) (hk : p.1.length ≤ maxStr) (hv : p.2.length ≤ maxStr) (h32 : maxStr ≤ maxSftpPacketLen) : takePair maxStr (encodePair p ++ r) = some (p, r) := by
  unfold takePair encodePair; rw [List.append_assoc, takeSshBytes_encode maxStr p.1 _ hk (le_pkt hk h32), parseThen_some, takeSshBytes_encode maxStr p.2 r hv (le_pkt hv h32)]; rfl
theorem takePair_wf {maxStr : Nat} {b r : List UInt8} {p : List UInt8 × List UInt8} (h : takePair maxStr b = some (p, r)) : p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr := by
  simp only [takePair, parseThen_eq_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, hk, _, _, hv, rfl, rfl⟩; exact ⟨takeSshBytes_bound hk, takeSshBytes_bound hv⟩
theorem takePairsCount_encode (maxStr : Nat) (ps : List (List UInt8 × List UInt8)) (r : List UInt8) (hf : ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr) (h32 : maxStr ≤ maxSftpPacketLen) :
    takePairsCount maxStr ps.length (encodePairs ps ++ r) = some (ps, r) := by
  induction ps with | nil => rfl | cons p ps ih => have hp := hf p (by simp); simp only [List.length_cons, takePairsCount, encodePairs, List.append_assoc]; rw [takePair_encode p _ hp.1 hp.2 h32, parseThen_some, ih (fun q hq => hf q (by simp [hq]))]; rfl
theorem takePairsAll_encode (maxStr : Nat) (ps : List (List UInt8 × List UInt8)) (fuel : Nat) (hfu : ps.length ≤ fuel) (hf : ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr) (h32 : maxStr ≤ maxSftpPacketLen) :
    takePairsAll maxStr fuel (encodePairs ps) = some ps := by
  induction ps generalizing fuel with | nil => cases fuel <;> rfl | cons p ps ih => cases fuel with | zero => simp at hfu | succ fuel =>
    have hp := hf p (by simp); have hne : encodePair p ++ encodePairs ps ≠ [] := by simp [encodePair, encodeSshBytes, encodeBE]
    cases hb : encodePair p ++ encodePairs ps with | nil => exact absurd hb hne | cons _ _ =>
      simp only [encodePairs]; unfold takePairsAll; simp only [hb]; rw [← hb, takePair_encode p _ hp.1 hp.2 h32, parseThen_some, ih fuel (by simp at hfu; omega) (fun q hq => hf q (by simp [hq]))]; rfl
theorem takePairsCount_wf {maxStr cnt : Nat} {b r : List UInt8} {ps : List (List UInt8 × List UInt8)} (h : takePairsCount maxStr cnt b = some (ps, r)) : ps.length = cnt ∧ ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr := by
  induction cnt generalizing b ps with | zero => simp [takePairsCount] at h; rcases h with ⟨rfl, rfl⟩; simp | succ cnt ih =>
    simp only [takePairsCount, parseThen_eq_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨p, _, hp, _, _, hm, rfl, rfl⟩; obtain ⟨hl, hm'⟩ := ih hm
    exact ⟨by simp [hl], fun q hq => by rcases List.mem_cons.mp hq with rfl | hq <;> (first | exact takePair_wf hp | exact hm' q hq)⟩
theorem takePairsAll_wf {maxStr fuel : Nat} {b : List UInt8} {ps : List (List UInt8 × List UInt8)} (h : takePairsAll maxStr fuel b = some ps) : ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr := by
  induction fuel generalizing b ps with | zero => cases b <;> simp [takePairsAll] at h; subst h; simp | succ fuel ih => cases b with | nil => simp [takePairsAll] at h; subst h; simp | cons _ _ =>
    simp only [takePairsAll, parseThen_eq_some, Option.map_eq_some_iff] at h; rcases h with ⟨p, _, hp, _, hm, rfl⟩; intro q hq; rcases List.mem_cons.mp hq with rfl | hq <;> (first | exact takePair_wf hp | exact ih hm q hq)

/-- SFTP v3 file attributes (`ATTRS`). This is proof-and-model data. -/
public structure FileAttrs where
  size : Option UInt64 := none
  uidGid : Option (UInt32 × UInt32) := none
  permissions : Option UInt32 := none
  acmodtime : Option (UInt32 × UInt32) := none
  extended : List (List UInt8 × List UInt8) := []
  deriving DecidableEq, Repr, Inhabited

@[expose] public def FileAttrs.WellFormed (a : FileAttrs) : Prop := a.extended.length ≤ maxExtCount ∧ ∀ p ∈ a.extended, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen
@[expose] public def flagsOf (b0 b1 b2 b3 b4 : Bool) : UInt32 := (if b0 then attrFlagSize else 0) ||| (if b1 then attrFlagUidGid else 0) ||| (if b2 then attrFlagPerms else 0) ||| (if b3 then attrFlagAcmodtime else 0) ||| (if b4 then attrFlagExt else 0)
@[expose] public def FileAttrs.flags (a : FileAttrs) : UInt32 := flagsOf a.size.isSome a.uidGid.isSome a.permissions.isSome a.acmodtime.isSome (!a.extended.isEmpty)
@[expose] public def encodeU32Pair (p : UInt32 × UInt32) : List UInt8 := encodeU32 p.1 ++ encodeU32 p.2
@[expose] public def encOpt {α : Type} (enc : α → List UInt8) : Option α → List UInt8 | some v => enc v | none => []
@[expose] public def encodeAttrs (a : FileAttrs) : List UInt8 :=
  encodeU32 a.flags ++ encOpt encodeU64 a.size ++ encOpt encodeU32Pair a.uidGid ++ encOpt encodeU32 a.permissions ++ encOpt encodeU32Pair a.acmodtime ++ (if a.extended.isEmpty then [] else encodeU32 (UInt32.ofNat a.extended.length) ++ encodePairs a.extended)
@[expose] public def takeU32Pair (b : List UInt8) : Option ((UInt32 × UInt32) × List UInt8) := parseThen (takeU32 b) fun x r1 => parseThen (takeU32 r1) fun y r2 => some ((x, y), r2)
@[expose] public def takeOpt {α : Type} (on : Bool) (p : List UInt8 → Option (α × List UInt8)) (b : List UInt8) : Option (Option α × List UInt8) := if on then (p b).map fun (v, r) => (some v, r) else some (none, b)
@[expose] public def takeExtPairs (on : Bool) (b : List UInt8) : Option (List (List UInt8 × List UInt8) × List UInt8) := if on then parseThen (takeU32 b) fun cnt r => guardOpt (1 ≤ cnt.toNat ∧ cnt.toNat ≤ maxExtCount) (takePairsCount maxAttrStrLen cnt.toNat r) else some ([], b)
@[expose] public def takeAttrs (b : List UInt8) : Option (FileAttrs × List UInt8) :=
  parseThen (takeU32 b) fun fl r0 => guardOpt ((fl &&& (0x7FFFFFF0 : UInt32)) == 0) <|
    parseThen (takeOpt ((fl &&& attrFlagSize) != 0) takeU64 r0) fun sz r1 => parseThen (takeOpt ((fl &&& attrFlagUidGid) != 0) takeU32Pair r1) fun ug r2 =>
      parseThen (takeOpt ((fl &&& attrFlagPerms) != 0) takeU32 r2) fun pm r3 => parseThen (takeOpt ((fl &&& attrFlagAcmodtime) != 0) takeU32Pair r3) fun tm r4 =>
        parseThen (takeExtPairs ((fl &&& attrFlagExt) != 0) r4) fun ext r5 => some (⟨sz, ug, pm, tm, ext⟩, r5)

theorem flags_spec (b0 b1 b2 b3 b4 : Bool) : let fl := flagsOf b0 b1 b2 b3 b4
    ((fl &&& (0x7FFFFFF0 : UInt32)) == 0) = true ∧ ((fl &&& attrFlagSize) != 0) = b0 ∧ ((fl &&& attrFlagUidGid) != 0) = b1 ∧ ((fl &&& attrFlagPerms) != 0) = b2 ∧ ((fl &&& attrFlagAcmodtime) != 0) = b3 ∧ ((fl &&& attrFlagExt) != 0) = b4 := by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
theorem takeU32Pair_encode (p : UInt32 × UInt32) (r : List UInt8) : takeU32Pair (encodeU32Pair p ++ r) = some (p, r) := by simp [takeU32Pair, encodeU32Pair, List.append_assoc]
theorem takeOpt_encode {α : Type} (enc : α → List UInt8) {p : List UInt8 → Option (α × List UInt8)} (hp : ∀ v r, p (enc v ++ r) = some (v, r)) (x : Option α) (r : List UInt8) : takeOpt x.isSome p (encOpt enc x ++ r) = some (x, r) := by cases x <;> simp [takeOpt, encOpt, hp]
theorem takeExtPairs_encode (ext : List (List UInt8 × List UInt8)) (r : List UInt8) (hlen : ext.length ≤ maxExtCount) (hstr : ∀ p ∈ ext, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen) :
    takeExtPairs (!ext.isEmpty) ((if ext.isEmpty then [] else encodeU32 (UInt32.ofNat ext.length) ++ encodePairs ext) ++ r) = some (ext, r) := by
  cases ext with | nil => rfl | cons p ps =>
    have htake := takePairsCount_encode maxAttrStrLen (p :: ps) r hstr (by decide); have h32 := u32_ofNat_toNat (le_pkt hlen (by decide))
    simp only [List.isEmpty_cons, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hlen htake h32 ⊢; unfold takeExtPairs; simp only [↓reduceIte]; rw [takeU32_encode, parseThen_some, h32, guardOpt_eq_some]; exact ⟨⟨Nat.succ_pos _, hlen⟩, htake⟩
/-- Decoding `encodeAttrs a ++ r` returns `a` and `r` for any well-formed `a`. -/
public theorem takeAttrs_encode (a : FileAttrs) (r : List UInt8) (hw : a.WellFormed) : takeAttrs (encodeAttrs a ++ r) = some (a, r) := by
  rcases a with ⟨sz, ug, pm, tm, ext⟩; rcases hw with ⟨hl, hs⟩; obtain ⟨h0, h1, h2, h3, h4, h5⟩ := flags_spec sz.isSome ug.isSome pm.isSome tm.isSome (!ext.isEmpty)
  unfold takeAttrs encodeAttrs FileAttrs.flags; simp only [List.append_assoc]
  rw [takeU32_encode, parseThen_some, h0, guardOpt_pos rfl, h1, takeOpt_encode encodeU64 takeU64_encode sz _, parseThen_some, h2, takeOpt_encode encodeU32Pair takeU32Pair_encode ug _, parseThen_some,
    h3, takeOpt_encode encodeU32 takeU32_encode pm _, parseThen_some, h4, takeOpt_encode encodeU32Pair takeU32Pair_encode tm _, parseThen_some, h5, takeExtPairs_encode ext r hl hs]; rfl
theorem takeAttrs_encode_nil (a : FileAttrs) (hw : a.WellFormed) : takeAttrs (encodeAttrs a) = some (a, []) := by simpa using takeAttrs_encode a [] hw
theorem takeExtPairs_wf {on : Bool} {b r : List UInt8} {ext : List (List UInt8 × List UInt8)} (h : takeExtPairs on b = some (ext, r)) : ext.length ≤ maxExtCount ∧ ∀ p ∈ ext, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen := by
  unfold takeExtPairs at h; split at h
  · simp only [parseThen_eq_some, guardOpt_eq_some] at h; rcases h with ⟨_, _, _, hc, hp⟩; obtain ⟨hl, hs⟩ := takePairsCount_wf hp; exact ⟨by rw [hl]; exact hc.2, hs⟩
  · simp at h; rcases h with ⟨rfl, rfl⟩; simp
theorem takeAttrs_wf {b r : List UInt8} {a : FileAttrs} (h : takeAttrs b = some (a, r)) : a.WellFormed := by
  simp only [takeAttrs, parseThen_eq_some, guardOpt_eq_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs5, rfl, rfl⟩; exact takeExtPairs_wf hs5

/-- One entry of an `SSH_FXP_NAME` directory listing. This is proof-and-model data. -/
public structure NameEntry where
  filename : List UInt8
  longname : List UInt8
  attrs : FileAttrs
  deriving DecidableEq, Repr, Inhabited

@[expose] public def NameEntry.WellFormed (e : NameEntry) : Prop := ValidPath e.filename ∧ e.longname.length ≤ maxPathLen ∧ (0 : UInt8) ∉ e.longname ∧ e.attrs.WellFormed
@[expose] public def encodeEntries : List NameEntry → List UInt8 | [] => [] | e :: r => encodeSshBytes e.filename ++ encodeSshBytes e.longname ++ encodeAttrs e.attrs ++ encodeEntries r
@[expose] public def takeEntries : Nat → List UInt8 → Option (List NameEntry × List UInt8)
  | 0, b => some ([], b) | cnt + 1, b => parseThen (takeChecked maxPathLen validPathB b) fun fn r1 => parseThen (takeChecked maxPathLen noNulB r1) fun ln r2 => parseThen (takeAttrs r2) fun a r3 => parseThen (takeEntries cnt r3) fun more r4 => some (⟨fn, ln, a⟩ :: more, r4)
theorem takeEntries_encode (es : List NameEntry) (r : List UInt8) (hw : ∀ e ∈ es, e.WellFormed) : takeEntries es.length (encodeEntries es ++ r) = some (es, r) := by
  induction es with | nil => rfl | cons e es ih =>
    rcases hw e (by simp) with ⟨hvp, hln, hno0, ha⟩; simp only [List.length_cons, takeEntries, encodeEntries, List.append_assoc]
    rw [takeChecked_encode e.filename _ ((validPathB_eq _).mpr hvp) hvp.2.1 (le_pkt hvp.2.1 (by decide)), parseThen_some, takeChecked_encode e.longname _ ((noNulB_eq _).mpr hno0) hln (le_pkt hln (by decide)), parseThen_some, takeAttrs_encode e.attrs _ ha, parseThen_some, ih (fun x hx => hw x (by simp [hx]))]; rfl
theorem takeEntries_encode_nil (es : List NameEntry) (hw : ∀ e ∈ es, e.WellFormed) : takeEntries es.length (encodeEntries es) = some (es, []) := by simpa using takeEntries_encode es [] hw
theorem takeEntries_wf {cnt : Nat} {b r : List UInt8} {es : List NameEntry} (h : takeEntries cnt b = some (es, r)) : es.length = cnt ∧ ∀ e ∈ es, e.WellFormed := by
  induction cnt generalizing b es with | zero => simp [takeEntries] at h; rcases h with ⟨rfl, rfl⟩; simp | succ cnt ih =>
    simp only [takeEntries, parseThen_eq_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨fn, _, hf, ln, _, hl, _, _, ha, _, _, hm, rfl, rfl⟩
    obtain ⟨_, hvp⟩ := takeChecked_bound hf; obtain ⟨hln, hno0⟩ := takeChecked_bound hl; obtain ⟨hlen, hmore⟩ := ih hm
    refine ⟨by simp [hlen], fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | he <;> (first | exact ⟨(validPathB_eq fn).mp hvp, hln, (noNulB_eq ln).mp hno0, takeAttrs_wf ha⟩ | exact hmore e he)

/-! ## SFTP v3 packet model, round-trip, and bounds safety -/

/-- SFTP v3 packet payloads (`SSH_FXP_*`). This is proof-and-model data. -/
public inductive SftpPacket where
  | init (version : UInt32) (extensions : List (List UInt8 × List UInt8))
  | version (version : UInt32) (extensions : List (List UInt8 × List UInt8))
  | openFile (reqId : UInt32) (filename : List UInt8) (pflags : UInt32) (attrs : FileAttrs)
  | close (reqId : UInt32) (handle : List UInt8)
  | read (reqId : UInt32) (handle : List UInt8) (offset : UInt64) (len : UInt32)
  | write (reqId : UInt32) (handle : List UInt8) (offset : UInt64) (data : List UInt8)
  | fstat (reqId : UInt32) (handle : List UInt8)
  | opendir (reqId : UInt32) (path : List UInt8)
  | readdir (reqId : UInt32) (handle : List UInt8)
  | realpath (reqId : UInt32) (path : List UInt8)
  | status (reqId : UInt32) (code : UInt32) (message : List UInt8) (language : List UInt8)
  | handle (reqId : UInt32) (handle : List UInt8)
  | data (reqId : UInt32) (payload : List UInt8)
  | name (reqId : UInt32) (entries : List NameEntry)
  | attrs (reqId : UInt32) (attrs : FileAttrs)
  deriving DecidableEq, Repr

@[expose] public def encodeSftpBody : SftpPacket → List UInt8
  | .init ver exts => [fxpInit] ++ encodeU32 ver ++ encodePairs exts
  | .version ver exts => [fxpVersion] ++ encodeU32 ver ++ encodePairs exts
  | .openFile id fn fl a => [fxpOpen] ++ encodeU32 id ++ encodeSshBytes fn ++ encodeU32 fl ++ encodeAttrs a
  | .close id h => [fxpClose] ++ encodeU32 id ++ encodeSshBytes h
  | .read id h off len => [fxpRead] ++ encodeU32 id ++ encodeSshBytes h ++ encodeU64 off ++ encodeU32 len
  | .write id h off data => [fxpWrite] ++ encodeU32 id ++ encodeSshBytes h ++ encodeU64 off ++ encodeSshBytes data
  | .fstat id h => [fxpFstat] ++ encodeU32 id ++ encodeSshBytes h
  | .opendir id path => [fxpOpendir] ++ encodeU32 id ++ encodeSshBytes path
  | .readdir id h => [fxpReaddir] ++ encodeU32 id ++ encodeSshBytes h
  | .realpath id path => [fxpRealpath] ++ encodeU32 id ++ encodeSshBytes path
  | .status id code msg lang => [fxpStatus] ++ encodeU32 id ++ encodeU32 code ++ encodeSshBytes msg ++ encodeSshBytes lang
  | .handle id h => [fxpHandle] ++ encodeU32 id ++ encodeSshBytes h
  | .data id pay => [fxpData] ++ encodeU32 id ++ encodeSshBytes pay
  | .name id es => [fxpName] ++ encodeU32 id ++ encodeU32 (UInt32.ofNat es.length) ++ encodeEntries es
  | .attrs id a => [fxpAttrs] ++ encodeU32 id ++ encodeAttrs a

@[expose] public def encodeSftp (pkt : SftpPacket) : List UInt8 := let body := encodeSftpBody pkt; encodeU32 (UInt32.ofNat body.length) ++ body

@[expose] public def SftpPacket.WellFormed : SftpPacket → Prop
  | .init ver exts | .version ver exts => 0 < ver.toNat ∧ exts.length ≤ maxExtCount ∧ ∀ p ∈ exts, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen
  | .openFile _ fn _ a => ValidPath fn ∧ a.WellFormed
  | .close _ h | .fstat _ h | .readdir _ h | .handle _ h => ValidHandle h
  | .read _ h _ len => ValidHandle h ∧ len.toNat ≤ maxIoLen
  | .write _ h _ pay => ValidHandle h ∧ pay.length ≤ maxIoLen
  | .opendir _ path | .realpath _ path => ValidPath path
  | .status _ _ msg lang => msg.length ≤ maxChanTextLen ∧ lang.length ≤ maxChanTextLen
  | .data _ pay => pay.length ≤ maxIoLen
  | .name _ es => es.length ≤ maxNameCount ∧ ∀ e ∈ es, e.WellFormed
  | .attrs _ a => a.WellFormed

@[expose] public def takeInitOrVer (rest : List UInt8) : Option (UInt32 × List (List UInt8 × List UInt8)) :=
  parseThen (takeU32 rest) fun ver r1 => guardOpt (0 < ver.toNat) <| match takePairsAll maxAttrStrLen r1.length r1 with | some exts => guardOpt (exts.length ≤ maxExtCount) (some (ver, exts)) | none => none

/-- Decode an unframed SFTP v3 packet body (`byte type` + payload). -/
@[expose] public def decodeSftpBody : List UInt8 → Option SftpPacket
  | [] => none | pktType :: rest => match pktType.toNat with
    | 1 => (takeInitOrVer rest).map fun p => .init p.1 p.2
    | 2 => (takeInitOrVer rest).map fun p => .version p.1 p.2
    | 3 => exactEnd <| parseThen (takeU32 rest) fun id r1 => parseThen (takeChecked maxPathLen validPathB r1) fun fn r2 => parseThen (takeU32 r2) fun fl r3 => parseThen (takeAttrs r3) fun a r4 => some (.openFile id fn fl a, r4)
    | 4 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .close p.1 p.2
    | 5 => exactEnd <| parseThen (takeU32 rest) fun id r1 => parseThen (takeChecked maxHandleLen nonEmptyB r1) fun h r2 => parseThen (takeU64 r2) fun off r3 => parseThen (takeU32 r3) fun len r4 => guardOpt (len.toNat ≤ maxIoLen) (some (.read id h off len, r4))
    | 6 => exactEnd <| parseThen (takeU32 rest) fun id r1 => parseThen (takeChecked maxHandleLen nonEmptyB r1) fun h r2 => parseThen (takeU64 r2) fun off r3 => parseThen (takeSshBytes maxIoLen r3) fun d r4 => some (.write id h off d, r4)
    | 8 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .fstat p.1 p.2
    | 11 => (takeIdBytes maxPathLen validPathB rest).map fun p => .opendir p.1 p.2
    | 12 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .readdir p.1 p.2
    | 16 => (takeIdBytes maxPathLen validPathB rest).map fun p => .realpath p.1 p.2
    | 101 => exactEnd <| parseThen (takeU32 rest) fun id r1 => parseThen (takeU32 r1) fun code r2 => parseThen (takeSshBytes maxChanTextLen r2) fun msg r3 => parseThen (takeSshBytes maxChanTextLen r3) fun lang r4 => some (.status id code msg lang, r4)
    | 102 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .handle p.1 p.2
    | 103 => (takeIdBytes maxIoLen (fun _ => true) rest).map fun p => .data p.1 p.2
    | 104 => exactEnd <| parseThen (takeU32 rest) fun id r1 => parseThen (takeU32 r1) fun cnt r2 => guardOpt (cnt.toNat ≤ maxNameCount) <| parseThen (takeEntries cnt.toNat r2) fun es r3 => some (.name id es, r3)
    | 105 => exactEnd <| parseThen (takeU32 rest) fun id r1 => parseThen (takeAttrs r1) fun a r2 => some (.attrs id a, r2)
    | _ => none

/-- Decode a framed SFTP v3 packet (`uint32 length`, `byte type`, payload), enforcing `5 ≤ length ≤ maxSftpPacketLen`. -/
@[expose] public def decodeSftp (b : List UInt8) : Option SftpPacket := parseThen (takeU32 b) fun len rest => guardOpt (5 ≤ len.toNat ∧ len.toNat ≤ maxSftpPacketLen ∧ rest.length = len.toNat) (decodeSftpBody rest)

theorem length_encodeSftpBody_ge_5 (pkt : SftpPacket) : 5 ≤ (encodeSftpBody pkt).length := by cases pkt <;> simp [encodeSftpBody, length_encodeU32] <;> omega
theorem length_encodePairs_ge (ps : List (List UInt8 × List UInt8)) : ps.length ≤ (encodePairs ps).length := by induction ps with | nil => simp [encodePairs] | cons p ps ih => simp [encodePairs, encodePair, encodeSshBytes, length_encodeBE]; omega
theorem takeInitOrVer_encode (ver : UInt32) (exts : List (List UInt8 × List UInt8)) (hv : 0 < ver.toNat) (hl : exts.length ≤ maxExtCount) (hs : ∀ p ∈ exts, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen) :
    takeInitOrVer (encodeU32 ver ++ encodePairs exts) = some (ver, exts) := by unfold takeInitOrVer; rw [takeU32_encode, parseThen_some, guardOpt_pos hv, takePairsAll_encode maxAttrStrLen exts (encodePairs exts).length (length_encodePairs_ge exts) hs (by decide)]; simp [hl]

/-- Round-trip of SFTP v3 packet bodies for well-formed packets. -/
public theorem decodeSftpBody_encode (pkt : SftpPacket) (hw : pkt.WellFormed) : decodeSftpBody (encodeSftpBody pkt) = some pkt := by
  cases pkt with
  | init ver exts | version ver exts => simp [encodeSftpBody, decodeSftpBody, fxpInit, fxpVersion, takeInitOrVer_encode ver exts hw.1 hw.2.1 hw.2.2]
  | openFile id fn fl a => simp [encodeSftpBody, decodeSftpBody, fxpOpen, List.append_assoc, takeChecked_encode fn _ ((validPathB_eq _).mpr hw.1) hw.1.2.1 (le_pkt hw.1.2.1 (by decide)), takeAttrs_encode_nil a hw.2]
  | close id h | fstat id h | readdir id h | handle id h => simp [encodeSftpBody, decodeSftpBody, fxpClose, fxpFstat, fxpReaddir, fxpHandle, takeIdBytes_encode id h ((nonEmptyB_eq _).mpr hw.1) hw.2 (le_pkt hw.2 (by decide))]
  | read id h off len => simp [encodeSftpBody, decodeSftpBody, fxpRead, List.append_assoc, takeChecked_encode h _ ((nonEmptyB_eq _).mpr hw.1.1) hw.1.2 (le_pkt hw.1.2 (by decide)), hw.2]
  | write id h off pay => simp [encodeSftpBody, decodeSftpBody, fxpWrite, List.append_assoc, takeChecked_encode h _ ((nonEmptyB_eq _).mpr hw.1.1) hw.1.2 (le_pkt hw.1.2 (by decide)), hw.2, le_pkt hw.2 (by decide)]
  | opendir id p | realpath id p => simp [encodeSftpBody, decodeSftpBody, fxpOpendir, fxpRealpath, takeIdBytes_encode id p ((validPathB_eq _).mpr hw) hw.2.1 (le_pkt hw.2.1 (by decide))]
  | status id code msg lang => simp [encodeSftpBody, decodeSftpBody, fxpStatus, List.append_assoc, takeSshBytes_encode maxChanTextLen msg _ hw.1 (le_pkt hw.1 (by decide)), hw.2, le_pkt hw.2 (by decide)]
  | data id pay => simp [encodeSftpBody, decodeSftpBody, fxpData, takeIdBytes_encode (pred := fun _ => true) id pay rfl hw (le_pkt hw (by decide))]
  | name id es => simp [encodeSftpBody, decodeSftpBody, fxpName, List.append_assoc, u32_ofNat_toNat (le_pkt hw.1 (by decide)), hw.1, takeEntries_encode_nil es hw.2]
  | attrs id a => simp [encodeSftpBody, decodeSftpBody, fxpAttrs, takeAttrs_encode_nil a hw]

/-- **Headline round-trip theorem for SFTP v3 packets:** decoding `encodeSftp pkt` recovers `pkt`. -/
public theorem decodeSftp_encodeSftp (pkt : SftpPacket) (hw : pkt.WellFormed) (hmax : (encodeSftpBody pkt).length ≤ maxSftpPacketLen) : decodeSftp (encodeSftp pkt) = some pkt := by
  have h5 := length_encodeSftpBody_ge_5 pkt; have h32 := u32_ofNat_toNat hmax; unfold decodeSftp encodeSftp; rw [takeU32_encode, parseThen_some, h32, guardOpt_pos ⟨h5, hmax, rfl⟩]; exact decodeSftpBody_encode pkt hw

theorem takeInitOrVer_wf {r : List UInt8} {ver : UInt32} {exts : List (List UInt8 × List UInt8)} (h : takeInitOrVer r = some (ver, exts)) :
    0 < ver.toNat ∧ exts.length ≤ maxExtCount ∧ ∀ p ∈ exts, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen := by
  simp only [takeInitOrVer, parseThen_eq_some, guardOpt_eq_some] at h; rcases h with ⟨_, r1, _, hv0, hm⟩
  cases hp : takePairsAll maxAttrStrLen r1.length r1 with | none => rw [hp] at hm; cases hm | some _ => rw [hp] at hm; simp only [guardOpt_eq_some, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨hc, rfl, rfl⟩; exact ⟨hv0, hc, takePairsAll_wf hp⟩

/-- **Bounds safety of SFTP decoding:** every packet accepted by `decodeSftp` satisfies `SftpPacket.WellFormed`. -/
public theorem decodeSftp_wf {b : List UInt8} {pkt : SftpPacket} (h : decodeSftp b = some pkt) : pkt.WellFormed := by
  simp only [decodeSftp, parseThen_eq_some, guardOpt_eq_some] at h; rcases h with ⟨_, body, _, _, hdec⟩; cases body with | nil => simp [decodeSftpBody] at hdec | cons _ _ =>
    simp only [decodeSftpBody] at hdec; split at hdec
    all_goals try (rw [Option.map_eq_some_iff] at hdec; rcases hdec with ⟨⟨_, _⟩, ht, rfl⟩; first | exact takeInitOrVer_wf ht | (obtain ⟨hlen, hp⟩ := takeIdBytes_wf ht; first | exact ⟨(nonEmptyB_eq _).mp hp, hlen⟩ | exact (validPathB_eq _).mp hp | exact hlen))
    all_goals try simp only [exactEnd_eq_some, parseThen_eq_some, guardOpt_eq_some, Option.some.injEq, Prod.mk.injEq] at hdec
    · rcases hdec with ⟨_, _, _, _, _, hp, _, _, _, _, _, ha, rfl, rfl⟩; exact ⟨(validPathB_eq _).mp (takeChecked_bound hp).2, takeAttrs_wf ha⟩
    · rcases hdec with ⟨_, _, _, _, _, hs, _, _, _, _, _, _, hio, rfl, rfl⟩; have q := takeChecked_bound hs; exact ⟨⟨(nonEmptyB_eq _).mp q.2, q.1⟩, hio⟩
    · rcases hdec with ⟨_, _, _, _, _, hs, _, _, _, _, _, hp, rfl, rfl⟩; have q := takeChecked_bound hs; exact ⟨⟨(nonEmptyB_eq _).mp q.2, q.1⟩, takeSshBytes_bound hp⟩
    · rcases hdec with ⟨_, _, _, _, _, _, _, _, hm, _, _, hlg, rfl, rfl⟩; exact ⟨takeSshBytes_bound hm, takeSshBytes_bound hlg⟩
    · rcases hdec with ⟨_, _, _, _, _, _, hcnt, _, _, he, rfl, rfl⟩; have ew := takeEntries_wf he; exact ⟨by rw [ew.1]; exact hcnt, ew.2⟩
    · rcases hdec with ⟨_, _, _, _, _, ha, rfl, rfl⟩; exact takeAttrs_wf ha
    · contradiction

public theorem decodeSftp_bound {b : List UInt8} {pkt : SftpPacket} (h : decodeSftp b = some pkt) : 9 ≤ b.length ∧ b.length ≤ 4 + maxSftpPacketLen := by
  simp only [decodeSftp, parseThen_eq_some, guardOpt_eq_some] at h; rcases h with ⟨_, _, hu, ⟨h5, hmax, _⟩, _⟩; have := takeU32_length hu; omega

/-! ## RFC 4254 SSH Connection Protocol channel messages -/

/-- RFC 4254 SSH Connection Protocol channel messages (90–100). This is proof-and-model data. -/
public inductive ChanMsg where
  | openChan (chanType : List UInt8) (senderChan initWin maxPkt : UInt32)
  | openConfirm (recipChan senderChan initWin maxPkt : UInt32)
  | openFailure (recipChan reason : UInt32) (desc lang : List UInt8)
  | windowAdjust (recipChan bytesToAdd : UInt32)
  | data (recipChan : UInt32) (payload : List UInt8)
  | extData (recipChan dataType : UInt32) (payload : List UInt8)
  | eof (recipChan : UInt32)
  | close (recipChan : UInt32)
  | request (recipChan : UInt32) (reqType : List UInt8) (wantReply : Bool) (specific : List UInt8)
  | success (recipChan : UInt32)
  | failure (recipChan : UInt32)
  deriving DecidableEq, Repr

@[expose] public def encodeChanMsg : ChanMsg → List UInt8
  | .openChan ct sc iw maxPkt => [sshMsgChannelOpen] ++ encodeSshBytes ct ++ encodeU32 sc ++ encodeU32 iw ++ encodeU32 maxPkt
  | .openConfirm rc sc iw maxPkt => [sshMsgChannelOpenConfirm] ++ encodeU32 rc ++ encodeU32 sc ++ encodeU32 iw ++ encodeU32 maxPkt
  | .openFailure rc rs d l => [sshMsgChannelOpenFailure] ++ encodeU32 rc ++ encodeU32 rs ++ encodeSshBytes d ++ encodeSshBytes l
  | .windowAdjust rc add => [sshMsgChannelWindowAdjust] ++ encodeU32 rc ++ encodeU32 add
  | .data rc pay => [sshMsgChannelData] ++ encodeU32 rc ++ encodeSshBytes pay
  | .extData rc dt pay => [sshMsgChannelExtData] ++ encodeU32 rc ++ encodeU32 dt ++ encodeSshBytes pay
  | .eof rc => [sshMsgChannelEof] ++ encodeU32 rc
  | .close rc => [sshMsgChannelClose] ++ encodeU32 rc
  | .request rc rt wr sp => [sshMsgChannelRequest] ++ encodeU32 rc ++ encodeSshBytes rt ++ encodeBool wr ++ sp
  | .success rc => [sshMsgChannelSuccess] ++ encodeU32 rc
  | .failure rc => [sshMsgChannelFailure] ++ encodeU32 rc

@[expose] public def ChanMsg.WellFormed : ChanMsg → Prop
  | .openChan ct _ _ maxPkt => 1 ≤ ct.length ∧ ct.length ≤ maxChanTextLen ∧ 0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket
  | .openConfirm _ _ _ maxPkt => 0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket
  | .openFailure _ _ d l => d.length ≤ maxChanTextLen ∧ l.length ≤ maxChanTextLen
  | .windowAdjust _ _ | .eof _ | .close _ | .success _ | .failure _ => True
  | .data _ pay | .extData _ _ pay => pay.length ≤ sshMaxPacket
  | .request _ rt _ sp => 1 ≤ rt.length ∧ rt.length ≤ maxChanTextLen ∧ sp.length ≤ maxChanTextLen

@[expose] public def takeIdOnly (r : List UInt8) : Option UInt32 := exactEnd (takeU32 r)

@[expose] public def decodeChanMsg : List UInt8 → Option ChanMsg
  | [] => none | mt :: rest => match mt.toNat with
    | 90 => exactEnd <| parseThen (takeChecked maxChanTextLen nonEmptyB rest) fun ct r1 => parseThen (takeU32 r1) fun sc r2 => parseThen (takeU32 r2) fun iw r3 => parseThen (takeU32 r3) fun maxPkt r4 => guardOpt (0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket) (some (.openChan ct sc iw maxPkt, r4))
    | 91 => exactEnd <| parseThen (takeU32 rest) fun rc r1 => parseThen (takeU32 r1) fun sc r2 => parseThen (takeU32 r2) fun iw r3 => parseThen (takeU32 r3) fun maxPkt r4 => guardOpt (0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket) (some (.openConfirm rc sc iw maxPkt, r4))
    | 92 => exactEnd <| parseThen (takeU32 rest) fun rc r1 => parseThen (takeU32 r1) fun rs r2 => parseThen (takeSshBytes maxChanTextLen r2) fun d r3 => parseThen (takeSshBytes maxChanTextLen r3) fun l r4 => some (.openFailure rc rs d l, r4)
    | 93 => exactEnd <| parseThen (takeU32 rest) fun rc r1 => parseThen (takeU32 r1) fun add r2 => some (.windowAdjust rc add, r2)
    | 94 => exactEnd <| parseThen (takeU32 rest) fun rc r1 => parseThen (takeSshBytes sshMaxPacket r1) fun pay r2 => some (.data rc pay, r2)
    | 95 => exactEnd <| parseThen (takeU32 rest) fun rc r1 => parseThen (takeU32 r1) fun dt r2 => parseThen (takeSshBytes sshMaxPacket r2) fun pay r3 => some (.extData rc dt pay, r3)
    | 96 => (takeIdOnly rest).map .eof
    | 97 => (takeIdOnly rest).map .close
    | 98 => parseThen (takeU32 rest) fun rc r1 => parseThen (takeChecked maxChanTextLen nonEmptyB r1) fun rt r2 => parseThen (takeBool r2) fun wr sp => guardOpt (sp.length ≤ maxChanTextLen) (some (.request rc rt wr sp))
    | 99 => (takeIdOnly rest).map .success
    | 100 => (takeIdOnly rest).map .failure
    | _ => none

/-- Round-trip for RFC 4254 channel messages. -/
public theorem decodeChanMsg_encodeChanMsg (msg : ChanMsg) (hw : msg.WellFormed) : decodeChanMsg (encodeChanMsg msg) = some msg := by
  cases msg with
  | openChan ct sc iw maxPkt => simp [encodeChanMsg, decodeChanMsg, sshMsgChannelOpen, List.append_assoc, takeChecked_encode ct _ ((nonEmptyB_eq _).mpr hw.1) hw.2.1 (le_pkt hw.2.1 (by decide)), hw.2.2]
  | openConfirm rc sc iw maxPkt => simp [encodeChanMsg, decodeChanMsg, sshMsgChannelOpenConfirm, List.append_assoc, show 0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket from hw]
  | openFailure rc rs d l => simp [encodeChanMsg, decodeChanMsg, sshMsgChannelOpenFailure, List.append_assoc, takeSshBytes_encode maxChanTextLen d _ hw.1 (le_pkt hw.1 (by decide)), hw.2, le_pkt hw.2 (by decide)]
  | windowAdjust rc add => simp [encodeChanMsg, decodeChanMsg, sshMsgChannelWindowAdjust]
  | data rc pay => have h := show pay.length ≤ sshMaxPacket from hw; simp [encodeChanMsg, decodeChanMsg, sshMsgChannelData, h, le_pkt h (by decide)]
  | extData rc dt pay => have h := show pay.length ≤ sshMaxPacket from hw; simp [encodeChanMsg, decodeChanMsg, sshMsgChannelExtData, List.append_assoc, h, le_pkt h (by decide)]
  | eof rc | close rc | success rc | failure rc => simp [encodeChanMsg, decodeChanMsg, takeIdOnly, sshMsgChannelEof, sshMsgChannelClose, sshMsgChannelSuccess, sshMsgChannelFailure]
  | request rc rt wr sp => simp [encodeChanMsg, decodeChanMsg, sshMsgChannelRequest, List.append_assoc, takeChecked_encode rt _ ((nonEmptyB_eq _).mpr hw.1) hw.2.1 (le_pkt hw.2.1 (by decide)), hw.2.2]

/-- Bounds safety of RFC 4254 channel message decoding. -/
public theorem decodeChanMsg_wf {b : List UInt8} {msg : ChanMsg} (h : decodeChanMsg b = some msg) : msg.WellFormed := by
  cases b with | nil => simp [decodeChanMsg] at h | cons _ _ =>
    simp only [decodeChanMsg] at h; split at h
    all_goals try (rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; trivial)
    all_goals try simp only [exactEnd_eq_some, parseThen_eq_some, guardOpt_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    · rcases h with ⟨_, _, hct, _, _, _, _, _, _, _, _, _, hmaxPkt, rfl, rfl⟩; obtain ⟨h2, h1⟩ := takeChecked_bound hct; exact ⟨(nonEmptyB_eq _).mp h1, h2, hmaxPkt⟩
    · rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmaxPkt, rfl, rfl⟩; exact hmaxPkt
    · rcases h with ⟨_, _, _, _, _, _, _, _, hd, _, _, hl, rfl, rfl⟩; exact ⟨takeSshBytes_bound hd, takeSshBytes_bound hl⟩
    · rcases h with ⟨_, _, _, _, _, _, rfl, rfl⟩; trivial
    · rcases h with ⟨_, _, _, _, _, hp, rfl, rfl⟩; exact takeSshBytes_bound hp
    · rcases h with ⟨_, _, _, _, _, _, _, _, hp, rfl, rfl⟩; exact takeSshBytes_bound hp
    · rcases h with ⟨_, _, _, _, _, hrt, _, _, _, hsp, rfl⟩; obtain ⟨h2, h1⟩ := takeChecked_bound hrt; exact ⟨(nonEmptyB_eq _).mp h1, h2, hsp⟩
    · contradiction

@[expose] public def sftpSubsystemRequest (recipChan : UInt32) (wantReply : Bool) : ChanMsg := .request recipChan subsystemTagBytes wantReply (encodeSshBytes sftpNameBytes)
@[expose] public def decodeSubsystemName : ChanMsg → Option (UInt32 × Bool × List UInt8)
  | .request rc rt wr sp => if rt == subsystemTagBytes then (exactEnd (takeSshBytes maxChanTextLen sp)).map fun n => (rc, wr, n) else none | _ => none
public theorem decodeSubsystemName_sftp (recipChan : UInt32) (wantReply : Bool) : decodeSubsystemName (sftpSubsystemRequest recipChan wantReply) = some (recipChan, wantReply, sftpNameBytes) := by
  simp [sftpSubsystemRequest, decodeSubsystemName, takeSshBytes_encode_nil (maxLen := maxChanTextLen) (x := sftpNameBytes) (by decide) (by decide)]

/-! ## Millipede wire codecs, bounded handle table, and channel window state machine -/

theorem slice_toList_getElem (s : Slice UInt8) (i : Nat) (h1 : i < s.toList.length) (h2 : i < s.len) : s.toList[i]'h1 = s.toVector[i]'h2 := rfl
theorem slice_vec4_eq (s : Slice UInt8) (k : Nat) (h0 : k < s.len) (h1 : k + 1 < s.len) (h2 : k + 2 < s.len) (h3 : k + 3 < s.len) :
    [s.toVector[k]'h0, s.toVector[k + 1]'h1, s.toVector[k + 2]'h2, s.toVector[k + 3]'h3] = [s.toList[k]'(by simpa using h0), s.toList[k + 1]'(by simpa using h1), s.toList[k + 2]'(by simpa using h2), s.toList[k + 3]'(by simpa using h3)] := rfl
theorem slice_vec4_add4_eq (s : Slice UInt8) (k : Nat) (h0 : k + 4 < s.len) (h1 : k + 5 < s.len) (h2 : k + 6 < s.len) (h3 : k + 7 < s.len) :
    [s.toVector[k + 4]'h0, s.toVector[k + 5]'h1, s.toVector[k + 6]'h2, s.toVector[k + 7]'h3] = [s.toList[k + 4]'(by simpa using h0), s.toList[k + 5]'(by simpa using h1), s.toList[k + 6]'(by simpa using h2), s.toList[k + 7]'(by simpa using h3)] := rfl
theorem nat_le_of_decide_lt_false {a b : Nat} (h : decide (b < a) = false) : a ≤ b := by by_cases hm : b < a <;> (first | omega | simp [hm] at h)
theorem decodeBE_eight_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : decodeBE [b0, b1, b2, b3, b4, b5, b6, b7] = decodeBE [b0, b1, b2, b3] * 4294967296 + decodeBE [b4, b5, b6, b7] := by simp [decodeBE]; omega
theorem encodeU32_eq_div (v : UInt32) : (encodeBE 4 v.toNat).map UInt8.toNat = [v.toNat / 16777216 % 256, v.toNat / 65536 % 256, v.toNat / 256 % 256, v.toNat % 256] := by
  have hlt : v.toNat / 16777216 < 256 := by have := v.toNat_lt; omega
  simp [encodeBE, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul]
theorem encodeU64_eq_pair (v : UInt64) : encodeBE 8 v.toNat = encodeBE 4 (v.toNat / 4294967296) ++ encodeBE 4 (v.toNat % 4294967296) := by
  have mod4 (d : Nat) (hd : d * 256 ∣ 4294967296) : v.toNat % 4294967296 / d % 256 = v.toNat / d % 256 := by rcases hd with ⟨k, hk⟩; rw [hk, Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ ⟨k, rfl⟩]
  have u8eq {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h))
  have h4 : encodeBE 4 (v.toNat % 4294967296) = encodeBE 4 v.toNat := by
    simp only [encodeBE, Nat.div_div_eq_div_mul, show (256 : Nat) * 256 * 256 = 16777216 by decide, show (256 : Nat) * 256 = 65536 by decide, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    exact ⟨u8eq (mod4 16777216 ⟨1, by decide⟩), u8eq (mod4 65536 ⟨256, by decide⟩), u8eq (mod4 256 ⟨65536, by decide⟩), u8eq (Nat.mod_mod_of_dvd v.toNat ⟨16777216, by decide⟩)⟩
  rw [h4]; simp [encodeBE, Nat.div_div_eq_div_mul]
theorem list_take_take_4 {α : Type} (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length) (h4 : 4 ≤ hi - lo) :
    List.take 4 (List.take (hi - lo) (List.drop lo xs)) = [xs[lo]'(by omega), xs[lo + 1]'(by omega), xs[lo + 2]'(by omega), xs[lo + 3]'(by omega)] := by
  rw [List.take_take, Nat.min_eq_left h4]; apply List.ext_getElem (by simp [List.length_take, List.length_drop]; omega)
  intro i h1 _; rcases i with _ | _ | _ | _ | i <;> (first | (simp only [List.length_take, List.length_drop] at h1; omega) | simp [List.getElem_take, List.getElem_drop])
theorem list_take_take_8 {α : Type} (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length) (h8 : 8 ≤ hi - lo) :
    List.take 8 (List.take (hi - lo) (List.drop lo xs)) = [xs[lo]'(by omega), xs[lo + 1]'(by omega), xs[lo + 2]'(by omega), xs[lo + 3]'(by omega), xs[lo + 4]'(by omega), xs[lo + 5]'(by omega), xs[lo + 6]'(by omega), xs[lo + 7]'(by omega)] := by
  rw [List.take_take, Nat.min_eq_left h8]; apply List.ext_getElem (by simp [List.length_take, List.length_drop]; omega)
  intro i h1 _; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (first | (simp only [List.length_take, List.length_drop] at h1; omega) | simp [List.getElem_take, List.getElem_drop])
theorem list_take_min_succ {α : Type} (xs : List α) (lo hi i : Nat) (hhi : hi ≤ xs.length) (hiLt : i < hi - lo) :
    List.take (i + 1) (List.take (hi - lo) (List.drop lo xs)) = List.take i (List.take (hi - lo) (List.drop lo xs)) ++ [xs[i + lo]'(by omega)] := by
  have hlen : (List.take (hi - lo) (List.drop lo xs)).length = hi - lo := by simp [List.length_take, List.length_drop]; omega
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.getElem_take, List.getElem_drop]; congr 2; have hadd : lo + i = i + lo := Nat.add_comm _ _; simp only [hadd]
theorem list_take_drop_forall_ne {α : Type} (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length) (x : α) (h : ∀ j : Nat, j < hi - lo → xs[lo + j]? ≠ some x) : ∀ b ∈ List.take (hi - lo) (List.drop lo xs), b ≠ x := by
  intro b hb; rw [List.mem_iff_getElem] at hb; rcases hb with ⟨j, hj, rfl⟩; have hj' : j < hi - lo := Nat.lt_of_lt_of_le hj (List.length_take_le _ _)
  have hne := h j hj'; rw [List.getElem?_eq_getElem (by omega)] at hne; simp only [List.getElem_take, List.getElem_drop, ne_eq, Option.some.injEq] at hne ⊢; exact hne

public mp def putU32 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt32)
    ensures (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeBE 4 v).map UInt8.toNat) : Unit := do
  let u := v.toUInt64
  Writer.stickyPut (&mut w) (&mut ok) (u / 16777216 % 256).toUInt8; Writer.stickyPut (&mut w) (&mut ok) (u / 65536 % 256).toUInt8
  Writer.stickyPut (&mut w) (&mut ok) (u / 256 % 256).toUInt8; Writer.stickyPut (&mut w) (&mut ok) (u % 256).toUInt8
mp prove putU32 by
  mp_vcgen; all_goals try (have := UInt32.toNat_lt v; omega)
  all_goals simp_all [putU32.Pre, putU32.Post, Writer.stickyPut.Pre, Writer.stickyPut.Post, encodeU32_eq_div, Nat.mod_lt _ (by decide : 0 < 256), Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))]
  all_goals try (intro _hok; simp_all [List.cons_append, List.append_assoc])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

public mp def putU64 (w : &mut Writer UInt8) (ok : &mut Bool) (v : UInt64)
    ensures (ok' = true → ok = true ∧ w'.written = w.written ++ (encodeBE 8 v).map UInt8.toNat) : Unit := do
  putU32 (&mut w) (&mut ok) (v / 4294967296).toUInt32; putU32 (&mut w) (&mut ok) (v % 4294967296).toUInt32
mp prove putU64 by
  mp_vcgen; all_goals have hvn := UInt64.toNat_lt v; all_goals try omega
  all_goals simp_all [putU64.Pre, putU64.Post, putU32.Pre, putU32.Post, encodeU64_eq_pair, Nat.mod_eq_of_lt (by omega : v.toNat / 4294967296 < 4294967296), Nat.mod_eq_of_lt (by omega : v.toNat % 4294967296 < 4294967296), List.map_append, List.append_assoc]
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

public mp def putSliceBounded (w : &mut Writer UInt8) (ok : &mut Bool) (src : &mut Cursor UInt8)
    ensures (ok' = true → ok = true ∧ src.len ≤ maxSftpPacketLen ∧ w'.written = w.written ++ (Window.rest src_data src).map UInt8.toNat) : Unit := do
  if src.len > maxSftpPacketLen then ok := false; return
  for i in 0...<min src.len 65536 invariant pref _ => w'.hi = w.hi ∧ (ok' = true → ok = true ∧ w'.written = w.written ++ ((Window.rest src_data src).take (min pref.length src.len)).map UInt8.toNat) do
    Writer.stickyPut (&mut w) (&mut ok) src[i]
mp prove putSliceBounded by
  mp_vcgen; all_goals try have := Range.split_usize hsplit
  all_goals simp_all [putSliceBounded.Pre, putSliceBounded.Post, Writer.stickyPut.Pre, Writer.stickyPut.Post, Range.toList, Window.len, Slice.len, Vector.length_toList]
  all_goals try (intro _hok; rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), list_take_min_succ (src_data.toList.map UInt8.toNat) src.lo src.hi pref.length (by simp; omega) (by omega)]; simp only [List.getElem_map]; have hcl : (src_data.len : Nat) = src_data.toList.length := rfl; rw [slice_toList_getElem src_data (pref.length + src.lo) (by omega) (by omega)])
  all_goals try (intro _hok; have hlen := nat_le_of_decide_lt_false h_else; refine ⟨by omega, ?_⟩; rw [Nat.min_eq_right hlen, List.take_take, Nat.min_self])
  all_goals try (intro _hok; omega)
  all_goals grind only [Window.inside, Slice.bounded]

public mp def putSshBytes (w : &mut Writer UInt8) (ok : &mut Bool) (src : &mut Cursor UInt8)
    ensures (ok' = true → ok = true ∧ src.len ≤ maxSftpPacketLen ∧ w'.written = w.written ++ ((encodeBE 4 src.len) ++ (Window.rest src_data src)).map UInt8.toNat) : Unit := do
  let n : usize := src.len; if n > maxSftpPacketLen then ok := false; return
  putU32 (&mut w) (&mut ok) n.toUInt32; putSliceBounded (&mut w) (&mut ok) (&mut src)
mp prove putSshBytes by
  mp_vcgen <;> simp_all [putSshBytes.Pre, putSshBytes.Post, putU32.Pre, putU32.Post, putSliceBounded.Pre, putSliceBounded.Post, Window.len, List.map_append]
  all_goals try (intro _hok; have _hlt : src.hi - src.lo < 4294967296 := by omega; rw [Nat.mod_eq_of_lt _hlt] at h_putU32; simp_all [List.append_assoc])
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

/-- Parsed header of a framed SFTP v3 packet (`uint32 length`, `byte type`, `uint32 reqId`). -/
public structure SftpHdr where
  length : UInt32
  pktType : UInt8
  reqId : UInt32
  deriving Data

public mp def putSftpHdr (w : &mut Writer UInt8) (ok : &mut Bool) (pktType : UInt8) (reqId bodyPayLen : UInt32)
    ensures (ok' = true → ok = true ∧ bodyPayLen ≤ 65531 ∧ w'.written = w.written ++ (encodeBE 4 (5 + bodyPayLen)).map UInt8.toNat ++ [pktType] ++ (encodeBE 4 reqId).map UInt8.toNat) : Unit := do
  if bodyPayLen > 65531 then ok := false; return
  putU32 (&mut w) (&mut ok) (5 + bodyPayLen); Writer.stickyPut (&mut w) (&mut ok) pktType; putU32 (&mut w) (&mut ok) reqId
mp prove putSftpHdr by
  mp_vcgen; all_goals simp_all [putSftpHdr.Pre, putSftpHdr.Post, putU32.Pre, putU32.Post, Writer.stickyPut.Pre, Writer.stickyPut.Post]
  all_goals try (intro _hok; have _ := UInt32.toNat_lt bodyPayLen; have _ : bodyPayLen.toNat ≤ 65531 := h_else; simp_all [Nat.mod_eq_of_lt (by omega : 5 + bodyPayLen.toNat < 4294967296), List.append_assoc]; omega)
  all_goals try (have _ := UInt32.toNat_lt bodyPayLen; have _ : bodyPayLen.toNat ≤ 65531 := h_else; omega)
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

public mp def takeU32BE (c : &mut Cursor UInt8) (ok : &mut Bool)
    ensures (ok' = true → ok = true ∧ 4 ≤ c.len ∧ result = decodeBE ((Window.rest c_data c).take 4) ∧ c'.lo = c.lo + 4 ∧ c'.hi = c.hi) : UInt32 := do
  if c.len < 4 then ok := false; return 0
  let u := BE4.get (Bytes4.mk #v[c[0], c[1], c[2], c[3]]); c.advance 4; return u.toUInt32
mp prove takeU32BE by
  mp_vcgen; all_goals simp_all [takeU32BE.Pre, takeU32BE.Post, BE4.get.Pre, BE4.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals try (have _ := c.inside; have _ := Slice.bounded c_data; have _ : (c_data.len : Nat) = c_data.toList.length := rfl; have _ := nat_le_of_decide_lt_false h_else; omega)
  · intro _hok; have _ := c.inside; have _ := Slice.bounded c_data; have _ : (c_data.len : Nat) = c_data.toList.length := rfl; have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec4_eq c_data c.lo (by omega) (by omega) (by omega) (by omega)] at h_get ⊢; rw [list_take_take_4 c_data.toList c.lo c.hi (by omega) (by omega), Nat.mod_eq_of_lt (by assumption)]; exact ⟨by omega, rfl⟩

public mp def takeU64BE (c : &mut Cursor UInt8) (ok : &mut Bool)
    ensures (ok' = true → ok = true ∧ 8 ≤ c.len ∧ result = decodeBE ((Window.rest c_data c).take 8) ∧ c'.lo = c.lo + 8 ∧ c'.hi = c.hi) : UInt64 := do
  if c.len < 8 then ok := false; return 0
  let hi := BE4.get (Bytes4.mk #v[c[0], c[1], c[2], c[3]]); let lo := BE4.get (Bytes4.mk #v[c[4], c[5], c[6], c[7]])
  c.advance 8; return hi * 4294967296 + lo
mp prove takeU64BE by
  mp_vcgen; all_goals simp_all [takeU64BE.Pre, takeU64BE.Post, BE4.get.Pre, BE4.get.Post, Window.len]
  all_goals try (have := c.inside; omega)
  all_goals try (have _ := c.inside; have _ := Slice.bounded c_data; have _ : (c_data.len : Nat) = c_data.toList.length := rfl; have _ := nat_le_of_decide_lt_false h_else; omega)
  · intro _hok; have _ := c.inside; have _ := Slice.bounded c_data; have _ : (c_data.len : Nat) = c_data.toList.length := rfl; have _ := nat_le_of_decide_lt_false h_else
    rw [slice_vec4_eq c_data c.lo (by omega) (by omega) (by omega) (by omega)] at h_get ⊢; rw [slice_vec4_add4_eq c_data c.lo (by omega) (by omega) (by omega) (by omega)] at h_get_2 ⊢
    rw [list_take_take_8 c_data.toList c.lo c.hi (by omega) (by omega), decodeBE_eight_bytes, Nat.mod_eq_of_lt]
    · exact ⟨by omega, rfl⟩
    · rw [← h_get.1, ← h_get_2.1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h_get.2)) h_get_2.2) (by decide)

public mp def parseSftpHdr (c : &mut Cursor UInt8) (ok : &mut Bool)
    ensures (ok' = true → ok = true ∧ 5 ≤ result.length.toNat ∧ result.length.toNat ≤ maxSftpPacketLen) : SftpHdr := do
  if !ok || c.len < 9 then ok := false; return SftpHdr.mk 0 0 0
  let len := (BE4.get (Bytes4.mk #v[c[0], c[1], c[2], c[3]])).toUInt32
  if len < 5 || len > maxSftpPacketLen.toUInt32 then ok := false; return SftpHdr.mk 0 0 0
  if c.len < 4 + len.toUsize then ok := false; return SftpHdr.mk 0 0 0
  let pt := c[4]; let rid := (BE4.get (Bytes4.mk #v[c[5], c[6], c[7], c[8]])).toUInt32; c.advance 9; return SftpHdr.mk len pt rid
mp prove parseSftpHdr by
  mp_vcgen; all_goals simp_all [parseSftpHdr.Pre, parseSftpHdr.Post, BE4.get.Pre, BE4.get.Post, UInt32.lt_iff_toNat_lt]
  all_goals try (have := c.inside; omega)
  all_goals (
    have _ := c.inside; have _ := Slice.bounded c_data; have _ : (c_data.len : Nat) = c_data.toList.length := rfl; have _ := sizeMax_eq
    try have _ := nat_le_of_decide_lt_false h_else
    try have _ := nat_le_of_decide_lt_false h_else.2
    try have _ := nat_le_of_decide_lt_false h_else_2
    try have _ := nat_le_of_decide_lt_false h_else_3
    try have _ := nat_le_of_decide_lt_false h_else_4
    try have _ := nat_le_of_decide_lt_false h_else_5
    try rw [Nat.mod_eq_of_lt (by omega : len.toNat < sizeMax)] at *
    try rw [Nat.mod_eq_of_lt (by omega : 4 + len.toNat < sizeMax)] at *)
  all_goals omega

public mp def checkPath (c : &mut Cursor UInt8)
    ensures c'.lo = c.lo ∧ c'.hi = c.hi ∧ (result = true → 1 ≤ c.len ∧ c.len ≤ maxPathLen ∧ ∀ b ∈ Window.rest c_data c, b ≠ 0) : Bool := do
  if c.len < 1 || c.len > maxPathLen then return false
  let mut res := true
  for i in 0...<min c.len 4096 invariant pref _ => (res' = true → ∀ j : Nat, j < min pref.length c.len → c_data.toList[c.lo + j]? ≠ some 0) do
    if c[i] == 0 then res := false
  return res
mp prove checkPath by
  mp_vcgen; all_goals (try have := Range.split_usize hsplit)
  all_goals simp_all [checkPath.Pre, checkPath.Post, Range.toList, Window.len]
  all_goals try (have _ := Slice.bounded c_data; have hci := c.inside; have hcl : (c_data.len : Nat) = c_data.toList.length := rfl; omega)
  all_goals try (intro hres j hj; exact hinv hres j (by omega))
  all_goals try (
    intro hres j hj; by_cases hlt : j < pref.length <;> (first
    | exact hinv hres j (by omega)
    | (have _ := Slice.bounded c_data; have _ := c.inside; have hcl : (c_data.len : Nat) = c_data.toList.length := rfl; have hjeq : j = pref.length := (by omega); subst hjeq; rw [List.getElem?_eq_getElem (by omega)]; have hev : c_data.toList[c.lo + pref.length]'(by omega) = c_data.toVector[c.lo + pref.length]'(by omega) := rfl; simp_all)))
  all_goals try (intro hres; have hci := c.inside; have hlen := nat_le_of_decide_lt_false h_else_2; refine ⟨by omega, by omega, list_take_drop_forall_ne c_data.toList c.lo c.hi (by omega) 0 (fun j hj => hinv hres j (by rw [Nat.min_eq_right hlen]; exact hj))⟩)

/-- Bounded SFTP handle table (`0..maxHandles - 1`) tracking open file/dir slots and `uint64` offsets. -/
public structure HandleTable where
  active : Arr Bool 16
  isDir : Arr Bool 16
  offsets : Arr UInt64 16
  deriving Data

public mp def HandleTable.reset (t : &mut HandleTable)
    ensures (∀ i < maxHandles, t'.active[i]! = false ∧ t'.isDir[i]! = false ∧ t'.offsets[i]! = 0) : Unit := do
  for i in 0...<16 invariant pref _ => (∀ j : Nat, j < pref.length → t'.active[j]! = false ∧ t'.isDir[j]! = false ∧ t'.offsets[j]! = 0) do
    t.active[i] := false; t.isDir[i] := false; t.offsets[i] := 0
mp prove HandleTable.reset by
  mp_vcgen; all_goals (try have := Range.split_usize hsplit)
  all_goals simp_all [HandleTable.reset.Pre, HandleTable.reset.Post, Range.toList]; all_goals try omega
  all_goals try (intro j hj; rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]; by_cases heq : pref.length = j <;> (first
    | (simp [heq]; done) | (have hpre := hinv j (by omega); rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at hpre; simpa [heq] using hpre)))

public mp def HandleTable.alloc (t : &mut HandleTable) (dir : Bool) (ok : &mut Bool)
    ensures (ok' = true → result < maxHandles ∧ t.active[result]! = false ∧ t'.active[result]! = true ∧ t'.isDir[result]! = dir ∧ t'.offsets[result]! = 0) : UInt32 := do
  let mut found := false; let mut slot : UInt32 := 0
  for i in 0...<16 invariant _ _ => (found' = false → t' = t) ∧ (found' = true → slot'.toNat < 16 ∧ t.active[slot'.toNat]! = false ∧ t'.active[slot'.toNat]! = true ∧ t'.isDir[slot'.toNat]! = dir ∧ t'.offsets[slot'.toNat]! = 0) do
    if !found && !t.active[i] then found := true; slot := i.toUInt32; t.active[i] := true; t.isDir[i] := dir; t.offsets[i] := 0
  ok := found; return slot
mp prove HandleTable.alloc by
  mp_vcgen; all_goals (try have := Range.split_usize hsplit)
  all_goals simp_all [HandleTable.alloc.Pre, HandleTable.alloc.Post, Range.toList]; all_goals try omega
  all_goals try (have hlt : pref.length < 4294967296 := (by omega); simp only [Nat.mod_eq_of_lt hlt]; rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]; simp_all; omega)
  all_goals try (intro hok; have hh := hinv.2 hok; have _ := hh.1; rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at hh; simp_all)
  all_goals try (have _ := hinv.1; rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at hinv; simp_all)

public mp def HandleTable.close (t : &mut HandleTable) (slot : UInt32) (ok : &mut Bool)
    ensures (ok' = true → slot < maxHandles ∧ t.active[slot]! = true ∧ t'.active[slot]! = false ∧ t'.offsets[slot]! = 0) ∧ (slot ≥ maxHandles ∨ t.active[slot]! = false → ok' = false ∧ t' = t) : Unit := do
  if slot ≥ maxHandles then ok := false; return
  let idx := slot.toUsize; if !t.active[idx] then ok := false; return
  t.active[idx] := false; t.offsets[idx] := 0; ok := true
mp prove HandleTable.close by
  mp_vcgen; all_goals simp_all [HandleTable.close.Pre, HandleTable.close.Post]; all_goals try (have _ := UInt32.toNat_lt slot; try have _ := (‹slot < 16› : slot.toNat < 16); omega)
  all_goals try (have _ := UInt32.toNat_lt slot; have hlt : slot < 16 := ‹_›; have _hltNat : slot.toNat < 16 := hlt; refine ⟨fun _ => ?_, fun hbad => ?_⟩ <;> (first
    | (rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]; simp_all [Vector.getElem_set])
    | (rw [getElem!_pos _ _ (by omega)] at hbad; simp_all; omega)))
  all_goals (have _ := UInt32.toNat_lt slot; simp_all; grind only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le])

public mp def HandleTable.checkIo (t : &mut HandleTable) (slot : UInt32) (offset : UInt64) (len : UInt32) (advanceOffset : Bool) (ok : &mut Bool)
    ensures (ok' = true → slot < maxHandles ∧ t.active[slot]! = true ∧ t.isDir[slot]! = false ∧ len ≤ maxIoLen ∧ offset + len ≤ maxU64.toNat) : Unit := do
  if slot ≥ maxHandles || len > maxIoLen then ok := false; return
  let idx := slot.toUsize; if !t.active[idx] || t.isDir[idx] then ok := false; return
  let room : UInt64 := maxU64 - len.toUInt64; if offset > room then ok := false; return
  if advanceOffset then t.offsets[idx] := offset + len.toUInt64
  ok := true
mp prove HandleTable.checkIo by
  mp_vcgen; all_goals simp_all [HandleTable.checkIo.Pre, HandleTable.checkIo.Post, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  all_goals try (have _ := UInt32.toNat_lt slot; have _ := UInt32.toNat_lt len; have _ := UInt64.toNat_lt offset; omega)
  all_goals (intro _hok; have _ := UInt32.toNat_lt slot; have _ := UInt32.toNat_lt len; have _ := UInt64.toNat_lt offset; rw [UInt64.toNat_sub_of_le _ _ (by omega)] at *; rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]; simp_all; omega)

/-- RFC 4254 SSH channel state machine with checked flow-control window accounting. -/
public structure Channel where
  phase : UInt8
  localId : UInt32
  remoteId : UInt32
  localWin : UInt32
  remoteWin : UInt32
  maxPacket : UInt32
  eofLocal : Bool
  eofRemote : Bool
  deriving Data

@[expose] public def Channel.Wf (ch : Channel) : Prop := ch.phase.toNat ≤ 3 ∧ 0 < ch.maxPacket.toNat ∧ ch.maxPacket.toNat ≤ sshMaxPacket

public mp def Channel.openInit (localId initWin maxPkt : UInt32) (ok : &mut Bool)
    ensures (ok' = true → Channel.Wf result ∧ result.phase.toNat = 0 ∧ result.localWin.toNat = initWin ∧ result.remoteWin.toNat = 0) : Channel := do
  if maxPkt < 1 || maxPkt > sshMaxPacket then ok := false; return Channel.mk 3 localId 0 0 0 1 true true
  ok := true; return Channel.mk 0 localId 0 initWin 0 maxPkt false false
mp prove Channel.openInit by
  mp_vcgen; all_goals simp_all [Channel.openInit.Pre, Channel.openInit.Post, Channel.Wf, ← UInt32.toNat_inj, UInt32.le_iff_toNat_le]; all_goals try omega

public mp def Channel.confirmOpen (ch : &mut Channel) (remoteId remoteWin maxPkt : UInt32) (ok : &mut Bool)
    requires Channel.Wf ch
    ensures Channel.Wf ch' ∧ (ok' = true → ch.phase.toNat = 0 ∧ ch'.phase.toNat = 1 ∧ ch'.remoteWin.toNat = remoteWin) : Unit := do
  if ch.phase > 0 || maxPkt < 1 || maxPkt > sshMaxPacket then ok := false; return
  ch.phase := 1; ch.remoteId := remoteId; ch.remoteWin := remoteWin; if maxPkt < ch.maxPacket then ch.maxPacket := maxPkt; ok := true
mp prove Channel.confirmOpen by
  mp_vcgen; all_goals simp_all [Channel.confirmOpen.Pre, Channel.confirmOpen.Post, Channel.Wf, ← UInt8.toNat_inj, UInt32.lt_iff_toNat_lt]; all_goals try omega

public mp def Channel.acceptSftp (ch : &mut Channel) (ok : &mut Bool)
    requires Channel.Wf ch
    ensures Channel.Wf ch' ∧ (ok' = true → ch.phase.toNat = 1 ∧ ch'.phase.toNat = 2) : Unit := do
  if ch.phase < 1 || ch.phase > 1 then ok := false; return
  ch.phase := 2; ok := true
mp prove Channel.acceptSftp by
  mp_vcgen; all_goals simp_all [Channel.acceptSftp.Pre, Channel.acceptSftp.Post, Channel.Wf, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le]; all_goals try omega

public mp def Channel.consume (ch : &mut Channel) (isLocal : Bool) (bytes : UInt32) (ok : &mut Bool)
    requires Channel.Wf ch
    ensures Channel.Wf ch' ∧ (ok' = true → 1 ≤ ch.phase.toNat ∧ ch.phase.toNat ≤ 2 ∧ bytes ≤ ch.maxPacket.toNat ∧
      (isLocal = true → !ch.eofRemote ∧ bytes ≤ ch.localWin.toNat ∧ ch'.localWin.toNat = ch.localWin.toNat - bytes ∧ ch'.remoteWin = ch.remoteWin) ∧
      (isLocal = false → !ch.eofLocal ∧ bytes ≤ ch.remoteWin.toNat ∧ ch'.remoteWin.toNat = ch.remoteWin.toNat - bytes ∧ ch'.localWin = ch.localWin)) : Unit := do
  let eof := if isLocal then ch.eofRemote else ch.eofLocal; let win := if isLocal then ch.localWin else ch.remoteWin
  if ch.phase < 1 || ch.phase > 2 || eof || bytes > ch.maxPacket || bytes > win then ok := false; return
  if isLocal then ch.localWin := ch.localWin - bytes else ch.remoteWin := ch.remoteWin - bytes; ok := true
mp prove Channel.consume by
  mp_vcgen; all_goals simp_all [Channel.consume.Pre, Channel.consume.Post, Channel.Wf, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt32.le_iff_toNat_le]
  all_goals (have _ := UInt32.toNat_lt bytes; have _ := UInt32.toNat_lt ch.localWin; have _ := UInt32.toNat_lt ch.remoteWin; try rw [UInt32.toNat_sub_of_le _ _ (by omega)])
  all_goals omega

public mp def Channel.adjust (ch : &mut Channel) (isLocal : Bool) (add : UInt32) (ok : &mut Bool)
    requires Channel.Wf ch
    ensures Channel.Wf ch' ∧ (ok' = true → 1 ≤ ch.phase.toNat ∧ ch.phase.toNat ≤ 2 ∧
      (isLocal = true → ch.localWin.toNat + add ≤ sshMaxWindow ∧ ch'.localWin.toNat = ch.localWin.toNat + add ∧ ch'.remoteWin = ch.remoteWin) ∧
      (isLocal = false → ch.remoteWin.toNat + add ≤ sshMaxWindow ∧ ch'.remoteWin.toNat = ch.remoteWin.toNat + add ∧ ch'.localWin = ch.localWin)) : Unit := do
  let win := if isLocal then ch.localWin else ch.remoteWin
  if ch.phase < 1 || ch.phase > 2 || add > (4294967295 : UInt32) - win then ok := false; return
  if isLocal then ch.localWin := ch.localWin + add else ch.remoteWin := ch.remoteWin + add; ok := true
mp prove Channel.adjust by
  mp_vcgen; all_goals simp_all [Channel.adjust.Pre, Channel.adjust.Post, Channel.Wf, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt32.le_iff_toNat_le]
  all_goals (have _ := UInt32.toNat_lt ch.localWin; have _ := UInt32.toNat_lt ch.remoteWin; have _ := UInt32.toNat_lt add; try rw [UInt32.toNat_sub_of_le _ _ (by omega)] at *)
  all_goals (try rw [Nat.mod_eq_of_lt (by omega : ch.localWin.toNat + add.toNat < 4294967296)]; try rw [Nat.mod_eq_of_lt (by omega : ch.remoteWin.toNat + add.toNat < 4294967296)])
  all_goals omega

public mp def Channel.closeChan (ch : &mut Channel)
    requires Channel.Wf ch
    ensures Channel.Wf ch' ∧ ch'.phase.toNat = 3 ∧ ch'.eofLocal = true ∧ ch'.eofRemote = true : Unit := do
  ch.phase := 3; ch.eofLocal := true; ch.eofRemote := true
mp prove Channel.closeChan by
  mp_vcgen; all_goals simp_all [Channel.closeChan.Pre, Channel.closeChan.Post, Channel.Wf]; all_goals try omega

end Millipede.Examples.Ssh.Sftp
