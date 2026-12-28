module

public import Millipede.Lib.Codec
public import Millipede.Meta

/-!
# Verified SSH channel and SFTP v3 protocol layer

This module specifies and implements the SSH Connection Protocol framing of RFC 4254 and the
SFTP v3 packet layer of `draft-ietf-secsh-filexfer-02`. It pairs pure Lean wire models over
`Millipede.Lib.Parser` with Millipede codecs built on `Millipede.Lib.Codec` (`StickyWriter UInt8`
and `Reader UInt8` combinators), a bounded SFTP handle table, and an SSH channel window state
machine.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Examples.Ssh.Sftp

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Lib.Codec

/-! ## Protocol constants and bounds -/

/-- RFC 4254 SSH Connection Protocol message numbers (90–100) and limits. -/
public abbrev sshMsgChannelOpen : UInt8 :=
  90

public abbrev sshMsgChannelOpenConfirm : UInt8 :=
  91

public abbrev sshMsgChannelOpenFailure : UInt8 :=
  92

public abbrev sshMsgChannelWindowAdjust : UInt8 :=
  93

public abbrev sshMsgChannelData : UInt8 :=
  94

public abbrev sshMsgChannelExtData : UInt8 :=
  95

public abbrev sshMsgChannelEof : UInt8 :=
  96

public abbrev sshMsgChannelClose : UInt8 :=
  97

public abbrev sshMsgChannelRequest : UInt8 :=
  98

public abbrev sshMsgChannelSuccess : UInt8 :=
  99

public abbrev sshMsgChannelFailure : UInt8 :=
  100

public abbrev sshMaxWindow : Nat :=
  4294967295

public abbrev sshMaxPacket : Nat :=
  32768

/-- SFTP v3 packet types (`SSH_FXP_*`) and attribute flags. -/
public abbrev sftpVersion : Nat :=
  3

public abbrev sftpHdrLen : Nat :=
  9

public abbrev sftpStatusLen : Nat :=
  13

public abbrev sftpHandleFrameLen : Nat :=
  17

public abbrev sftpOpenPktLen : Nat :=
  22

public abbrev sftpStatusCodeOk : UInt64 :=
  0

public abbrev fxpInit : UInt8 :=
  1

public abbrev fxpVersion : UInt8 :=
  2

public abbrev fxpOpen : UInt8 :=
  3

public abbrev fxpClose : UInt8 :=
  4

public abbrev fxpRead : UInt8 :=
  5

public abbrev fxpWrite : UInt8 :=
  6

public abbrev fxpFstat : UInt8 :=
  8

public abbrev fxpOpendir : UInt8 :=
  11

public abbrev fxpReaddir : UInt8 :=
  12

public abbrev fxpRealpath : UInt8 :=
  16

public abbrev fxpStatus : UInt8 :=
  101

public abbrev fxpHandle : UInt8 :=
  102

public abbrev fxpData : UInt8 :=
  103

public abbrev fxpName : UInt8 :=
  104

public abbrev fxpAttrs : UInt8 :=
  105

public abbrev attrFlagSize : UInt32 :=
  0x00000001

public abbrev attrFlagUidGid : UInt32 :=
  0x00000002

public abbrev attrFlagPerms : UInt32 :=
  0x00000004

public abbrev attrFlagAcmodtime : UInt32 :=
  0x00000008

public abbrev attrFlagExt : UInt32 :=
  0x80000000

/-- Handle table capacity (`0..maxHandles - 1`) and protocol bounds. -/
public abbrev maxHandles : Nat :=
  16

public abbrev maxHandleLen : Nat :=
  64

public abbrev maxPathLen : Nat :=
  4096

public abbrev maxIoLen : Nat :=
  32768

public abbrev maxSftpPacketLen : Nat :=
  65536

public abbrev maxChanTextLen : Nat :=
  1024

public abbrev maxNameCount : Nat :=
  128

public abbrev maxExtCount : Nat :=
  8

public abbrev maxAttrStrLen : Nat :=
  256

public abbrev maxU64 : UInt64 :=
  18446744073709551615

/-- A valid SFTP path is non-empty, within `maxPathLen`, and contains no NUL byte. -/
@[expose]
public def ValidPath (b : List UInt8) : Prop :=
  1 ≤ b.length ∧ b.length ≤ maxPathLen ∧ (0 : UInt8) ∉ b

@[expose]
public def validPathB (b : List UInt8) : Bool :=
  1 ≤ b.length && b.length ≤ maxPathLen && !(b.contains 0)

@[simp]
public theorem validPathB_eq (b : List UInt8) : validPathB b = true ↔ ValidPath b := by
  simp [validPathB, ValidPath, Bool.and_eq_true, List.contains_eq_mem, and_assoc]

/-- A valid SFTP handle token is non-empty and within `maxHandleLen`. -/
@[expose]
public def ValidHandle (b : List UInt8) : Prop :=
  1 ≤ b.length ∧ b.length ≤ maxHandleLen

@[expose]
public def nonEmptyB (b : List UInt8) : Bool :=
  !b.isEmpty

@[expose]
public def noNulB (b : List UInt8) : Bool :=
  !(b.contains 0)

@[simp]
theorem nonEmptyB_eq (b : List UInt8) : nonEmptyB b = true ↔ 1 ≤ b.length := by
  simp [nonEmptyB, Nat.succ_le_iff, List.length_pos_iff.symm]

@[simp]
theorem noNulB_eq (b : List UInt8) : noNulB b = true ↔ (0 : UInt8) ∉ b := by
  simp [noNulB, List.contains_eq_mem]

@[expose]
public def subsystemTagBytes : List UInt8 :=
  [115, 117, 98, 115, 121, 115, 116, 101, 109]

@[expose]
public def sftpNameBytes : List UInt8 :=
  [115, 102, 116, 112]

/-! ## Pure Lean wire combinators -/

public abbrev encodeSshBytes : Format (List UInt8) :=
  fmtLengthPrefixed

@[expose]
public def encodeBool (f : Bool) : List UInt8 :=
  [if f then 1 else 0]

public abbrev takeBool : Parser Bool :=
  mapP (· != 0) u8

@[expose]
public def takeChecked (maxLen : Nat) (pred : List UInt8 → Bool) : Parser (List UInt8) := do
  let x ← lengthPrefixed maxLen
  guardP (pred x)
  pure x

@[expose]
public def takeIdBytes (maxLen : Nat) (pred : List UInt8 → Bool) (r : List UInt8) :
    Option (UInt32 × List UInt8) :=
  within r do
    let id ← u32BE
    let x ← takeChecked maxLen pred
    pure (id, x)

private theorem bindP_eq_some {α β : Type} {p : Parser α} {k : α → Parser β} {b r : List UInt8}
    {v : β} : bindP p k b = some (v, r) ↔ ∃ a r1, p b = some (a, r1) ∧ k a r1 = some (v, r) := by
  simp only [bindP]
  cases p b with
  | none => simp
  | some q =>
    exact
      ⟨fun h => ⟨q.1, q.2, rfl, h⟩, fun ⟨_, _, e, h⟩ => by
        cases e
        exact h⟩

private theorem seqRightP_eq_some {α β : Type} {p : Parser α} {q : Parser β} {b r : List UInt8}
    {v : β} : seqRightP p q b = some (v, r) ↔ ∃ a r1, p b = some (a, r1) ∧ q r1 = some (v, r) := by
  simp only [seqRightP]
  cases p b with
  | none => simp
  | some s =>
    exact
      ⟨fun h => ⟨s.1, s.2, rfl, h⟩, fun ⟨_, _, e, h⟩ => by
        cases e
        exact h⟩

private theorem mapP_eq_some {α β : Type} {f : α → β} {p : Parser α} {b r : List UInt8} {v : β} :
    mapP f p b = some (v, r) ↔ ∃ a, p b = some (a, r) ∧ f a = v := by
  simp only [mapP]
  cases p b with
  | none => simp
  | some s =>
    rcases s with ⟨x, y⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hf, hr⟩
      exact ⟨x, ⟨rfl, hr⟩, hf⟩
    · rintro ⟨a, ⟨ha, hr⟩, hf⟩
      cases ha
      exact ⟨hf, hr⟩

private theorem guardP_eq_some {c : Bool} {b r : List UInt8} {u : Unit} :
    guardP c b = some (u, r) ↔ c = true ∧ u = () ∧ r = b := by
  by_cases h : c = true <;> simp [guardP, h, eq_comm]

private theorem pureP_eq_some {α : Type} {a v : α} {b r : List UInt8} :
    pureP a b = some (v, r) ↔ a = v ∧ b = r := by simp [pureP]

private theorem bindP_some {α β : Type} {p : Parser α} {k : α → Parser β} {b r1 : List UInt8}
    {a : α} (h : p b = some (a, r1)) : bindP p k b = k a r1 := by simp [bindP, h]

private theorem bindP_guard_true {α : Type} {c : Bool} {k : Unit → Parser α} {b : List UInt8}
    (hc : c = true) : bindP (guardP c) k b = k () b := by simp [bindP, guardP, hc]

private theorem le_pkt {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ maxSftpPacketLen) :
    a ≤ maxSftpPacketLen :=
  Nat.le_trans h1 h2

private theorem lt_u32_of_le_pkt {n : Nat} (h : n ≤ maxSftpPacketLen) : n < 2 ^ 32 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem lengthPrefixed_encode {maxLen : Nat} (x r : List UInt8) (hf : x.length ≤ maxLen)
    (h32 : x.length ≤ maxSftpPacketLen) :
    lengthPrefixed maxLen (fmtLengthPrefixed x ++ r) = some (x, r) :=
  lengthPrefixed_fmt maxLen x r hf (lt_u32_of_le_pkt h32)

private theorem lengthPrefixed_encode_nil {maxLen : Nat} {x : List UInt8} (hf : x.length ≤ maxLen)
    (h32 : x.length ≤ maxSftpPacketLen) :
    lengthPrefixed maxLen (fmtLengthPrefixed x) = some (x, []) := by
  simpa using lengthPrefixed_encode x [] hf h32

private theorem lengthPrefixed_le {maxLen : Nat} {b x r : List UInt8}
    (h : lengthPrefixed maxLen b = some (x, r)) : x.length ≤ maxLen := by
  obtain ⟨_, _, _, hmax, _, rfl, _⟩ := (lengthPrefixed_eq_some maxLen b x r).mp h
  exact Nat.le_trans (List.length_take_le _ _) hmax

@[simp]
public theorem takeBool_encode (f : Bool) (r : List UInt8) :
    takeBool (encodeBool f ++ r) = some (f, r) := by cases f <;> rfl

private theorem takeChecked_encode {maxLen : Nat} {pred : List UInt8 → Bool} (x r : List UInt8)
    (hp : pred x = true) (hf : x.length ≤ maxLen) (h32 : x.length ≤ maxSftpPacketLen) :
    takeChecked maxLen pred (encodeSshBytes x ++ r) = some (x, r) := by
  unfold takeChecked encodeSshBytes
  simp only [parser_bind, parser_pure]
  rw [bindP_some (lengthPrefixed_encode x r hf h32), bindP_guard_true hp, pureP_eq]

private theorem takeChecked_encode_nil {maxLen : Nat} {pred : List UInt8 → Bool} {x : List UInt8}
    (hp : pred x = true) (hf : x.length ≤ maxLen) (h32 : x.length ≤ maxSftpPacketLen) :
    takeChecked maxLen pred (encodeSshBytes x) = some (x, []) := by
  simpa using takeChecked_encode x [] hp hf h32

private theorem takeIdBytes_encode {maxLen : Nat} {pred : List UInt8 → Bool} (id : UInt32)
    (x : List UInt8) (hp : pred x = true) (hf : x.length ≤ maxLen)
    (h32 : x.length ≤ maxSftpPacketLen) :
    takeIdBytes maxLen pred (fmtBE 4 id.toNat ++ encodeSshBytes x) = some (id, x) := by
  rw [takeIdBytes, within_some]
  simp only [parser_bind, parser_pure]
  rw [bindP_some (u32BE_encode id _), bindP_some (takeChecked_encode_nil hp hf h32), pureP_eq]

private theorem takeChecked_bound {maxLen : Nat} {pred : List UInt8 → Bool} {b x r : List UInt8}
    (h : takeChecked maxLen pred b = some (x, r)) : x.length ≤ maxLen ∧ pred x = true := by
  simp only [takeChecked, parser_bind, parser_pure, bindP_eq_some, guardP_eq_some,
    pureP_eq_some] at h
  rcases h with ⟨_, _, hs, _, _, ⟨hp, _, rfl⟩, rfl, rfl⟩
  exact ⟨lengthPrefixed_le hs, hp⟩

private theorem takeIdBytes_wf {maxLen : Nat} {pred : List UInt8 → Bool} {r : List UInt8}
    {id : UInt32} {x : List UInt8} (h : takeIdBytes maxLen pred r = some (id, x)) :
    x.length ≤ maxLen ∧ pred x = true := by
  rw [takeIdBytes, within_some] at h
  simp only [parser_bind, parser_pure, bindP_eq_some, pureP_eq_some, Prod.mk.injEq] at h
  rcases h with ⟨_, _, _, _, _, hc, ⟨rfl, rfl⟩, rfl⟩
  exact takeChecked_bound hc

/-! ## SFTP v3 extension pairs, attributes, and name entries -/

@[expose]
public def encodePair (p : List UInt8 × List UInt8) : List UInt8 :=
  encodeSshBytes p.1 ++ encodeSshBytes p.2

@[expose]
public def encodePairs : List (List UInt8 × List UInt8) → List UInt8
  | [] => []
  | p :: ps => encodePair p ++ encodePairs ps

@[expose]
public def takePair (maxStr : Nat) : Parser (List UInt8 × List UInt8) := do
  let k ← lengthPrefixed maxStr
  mapP (k, ·) (lengthPrefixed maxStr)

@[expose]
public def takePairsCount (maxStr : Nat) : Nat → Parser (List (List UInt8 × List UInt8))
  | 0 => pure []
  | cnt + 1 => do
    let p ← takePair maxStr
    mapP (p :: ·) (takePairsCount maxStr cnt)

@[expose]
public def takePairsAll (maxStr : Nat) : Nat → List UInt8 → Option (List (List UInt8 × List UInt8))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b =>
    match takePair maxStr b with
    | some (p, r1) => (takePairsAll maxStr fuel r1).map (p :: ·)
    | none => none

private theorem takePair_encode {maxStr : Nat} (p : List UInt8 × List UInt8) (r : List UInt8)
    (hk : p.1.length ≤ maxStr) (hv : p.2.length ≤ maxStr) (h32 : maxStr ≤ maxSftpPacketLen) :
    takePair maxStr (encodePair p ++ r) = some (p, r) := by
  unfold takePair encodePair encodeSshBytes
  simp only [takePair, parser_bind]
  rw [List.append_assoc, bindP_some (lengthPrefixed_encode p.1 _ hk (le_pkt hk h32))]
  simp [mapP, lengthPrefixed_encode p.2 r hv (le_pkt hv h32)]

private theorem takePair_wf {maxStr : Nat} {b r : List UInt8} {p : List UInt8 × List UInt8}
    (h : takePair maxStr b = some (p, r)) : p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr := by
  simp only [takePair, parser_bind, bindP_eq_some, mapP_eq_some] at h
  rcases h with ⟨_, _, hk, _, hv, rfl⟩
  exact ⟨lengthPrefixed_le hk, lengthPrefixed_le hv⟩

private theorem takePairsCount_encode (maxStr : Nat) (ps : List (List UInt8 × List UInt8))
    (r : List UInt8) (hf : ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr)
    (h32 : maxStr ≤ maxSftpPacketLen) :
    takePairsCount maxStr ps.length (encodePairs ps ++ r) = some (ps, r) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hf p (by simp)
    simp only [List.length_cons, takePairsCount, encodePairs, List.append_assoc]
    simp only [takePairsCount, parser_bind]
    rw [bindP_some (takePair_encode p _ hp.1 hp.2 h32)]
    simp [mapP, ih (fun q hq => hf q (by simp [hq]))]

private theorem takePairsAll_encode (maxStr : Nat) (ps : List (List UInt8 × List UInt8))
    (fuel : Nat) (hfu : ps.length ≤ fuel) (hf : ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr)
    (h32 : maxStr ≤ maxSftpPacketLen) : takePairsAll maxStr fuel (encodePairs ps) = some ps := by
  induction ps generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons p ps ih =>
    cases fuel with
    | zero => simp at hfu
    | succ fuel =>
      have hp := hf p (by simp)
      have hne : encodePair p ++ encodePairs ps ≠ [] := by
        simp [encodePair, encodeSshBytes, fmtLengthPrefixed, fmtBE, encodeBE]
      cases hb : encodePair p ++ encodePairs ps with
      | nil => exact absurd hb hne
      | cons _ _ =>
        simp only [encodePairs]
        unfold takePairsAll
        simp only [hb]
        rw [← hb, takePair_encode p _ hp.1 hp.2 h32]
        simp only [Option.map_eq_some_iff]
        exact
          ⟨ps,
            ih fuel
              (by
                simp at hfu; omega)
              (fun q hq => hf q (by simp [hq])),
            rfl⟩

private theorem takePairsCount_wf {maxStr cnt : Nat} {b r : List UInt8}
    {ps : List (List UInt8 × List UInt8)} (h : takePairsCount maxStr cnt b = some (ps, r)) :
    ps.length = cnt ∧ ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr := by
  induction cnt generalizing b ps with
  | zero =>
    simp [takePairsCount, parser_pure, pureP] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ cnt ih =>
    simp only [takePairsCount, parser_bind, bindP_eq_some, mapP_eq_some] at h
    rcases h with ⟨p, _, hp, _, hm, rfl⟩
    obtain ⟨hl, hm'⟩ := ih hm
    refine ⟨by simp [hl], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact takePair_wf hp
    · exact hm' q hq

private theorem takePairsAll_wf {maxStr fuel : Nat} {b : List UInt8}
    {ps : List (List UInt8 × List UInt8)} (h : takePairsAll maxStr fuel b = some ps) :
    ∀ p ∈ ps, p.1.length ≤ maxStr ∧ p.2.length ≤ maxStr := by
  induction fuel generalizing b ps with
  | zero =>
    cases b <;> simp [takePairsAll] at h
    subst h
    simp
  | succ fuel ih =>
    cases b with
    | nil =>
      simp [takePairsAll] at h
      subst h
      simp
    | cons x xs =>
      simp only [takePairsAll] at h
      cases hp : takePair maxStr (x :: xs) with
      | none => simp [hp] at h
      | some pair =>
        simp only [hp, Option.map_eq_some_iff] at h
        rcases h with ⟨_, hm, rfl⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact takePair_wf hp
        · exact ih hm q hq

/-- SFTP v3 file attributes (`ATTRS`). This is proof-and-model data. -/
public structure FileAttrs where
  size : Option UInt64 := none
  uidGid : Option (UInt32 × UInt32) := none
  permissions : Option UInt32 := none
  acmodtime : Option (UInt32 × UInt32) := none
  extended : List (List UInt8 × List UInt8) := []
  deriving DecidableEq, Repr, Inhabited

@[expose]
public def FileAttrs.WellFormed (a : FileAttrs) : Prop :=
  a.extended.length ≤ maxExtCount ∧
    ∀ p ∈ a.extended, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen

@[expose]
public def flagsOf (b0 b1 b2 b3 b4 : Bool) : UInt32 :=
  (if b0 then attrFlagSize else 0) ||| (if b1 then attrFlagUidGid else 0) |||
    (if b2 then attrFlagPerms else 0) |||
    (if b3 then attrFlagAcmodtime else 0) |||
    (if b4 then attrFlagExt else 0)

@[expose]
public def FileAttrs.flags (a : FileAttrs) : UInt32 :=
  flagsOf a.size.isSome a.uidGid.isSome a.permissions.isSome a.acmodtime.isSome
    (!a.extended.isEmpty)

@[expose]
public def encodeU32Pair (p : UInt32 × UInt32) : List UInt8 :=
  fmtBE 4 p.1.toNat ++ fmtBE 4 p.2.toNat

@[expose]
public def encOpt {α : Type} (enc : Format α) : Option α → List UInt8
  | some v => enc v
  | none => []

@[expose]
public def encodeAttrs (a : FileAttrs) : List UInt8 :=
  fmtBE 4 a.flags.toNat ++ encOpt (fun v : UInt64 => fmtBE 8 v.toNat) a.size ++
    encOpt encodeU32Pair a.uidGid ++
    encOpt (fun v : UInt32 => fmtBE 4 v.toNat) a.permissions ++
    encOpt encodeU32Pair a.acmodtime ++
    (if a.extended.isEmpty then [] else fmtBE 4 a.extended.length ++ encodePairs a.extended)

@[expose]
public def takeU32Pair : Parser (UInt32 × UInt32) := do
  let x ← u32BE
  mapP (x, ·) u32BE

@[expose]
public def takeOpt {α : Type} (on : Bool) (p : Parser α) : Parser (Option α) :=
  if on then mapP some p else pure none

@[expose]
public def takeExtPairs (on : Bool) : Parser (List (List UInt8 × List UInt8)) :=
  if on then do
    let cnt ← be4
    guardP (decide (1 ≤ cnt ∧ cnt ≤ maxExtCount))
    takePairsCount maxAttrStrLen cnt
  else pure []

@[expose]
public def takeAttrs : Parser FileAttrs := do
  let fl ← u32BE
  guardP ((fl &&& (0x7FFFFFF0 : UInt32)) == 0)
  let sz ← takeOpt ((fl &&& attrFlagSize) != 0) u64BE
  let ug ← takeOpt ((fl &&& attrFlagUidGid) != 0) takeU32Pair
  let pm ← takeOpt ((fl &&& attrFlagPerms) != 0) u32BE
  let tm ← takeOpt ((fl &&& attrFlagAcmodtime) != 0) takeU32Pair
  mapP (FileAttrs.mk sz ug pm tm) (takeExtPairs ((fl &&& attrFlagExt) != 0))

private theorem flags_spec (b0 b1 b2 b3 b4 : Bool) :
    let fl := flagsOf b0 b1 b2 b3 b4
    ((fl &&& (0x7FFFFFF0 : UInt32)) == 0) = true ∧
      ((fl &&& attrFlagSize) != 0) = b0 ∧
      ((fl &&& attrFlagUidGid) != 0) = b1 ∧
      ((fl &&& attrFlagPerms) != 0) = b2 ∧
      ((fl &&& attrFlagAcmodtime) != 0) = b3 ∧ ((fl &&& attrFlagExt) != 0) = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem takeU32Pair_encode (p : UInt32 × UInt32) (r : List UInt8) :
    takeU32Pair (encodeU32Pair p ++ r) = some (p, r) := by
  unfold takeU32Pair encodeU32Pair
  simp only [takeU32Pair, parser_bind]
  rw [List.append_assoc, bindP_some (u32BE_encode p.1 _)]
  simp [mapP, u32BE_encode p.2 r]

private theorem takeOpt_encode {α : Type} (enc : Format α) {p : Parser α}
    (hp : ∀ v r, p (enc v ++ r) = some (v, r)) (x : Option α) (r : List UInt8) :
    takeOpt x.isSome p (encOpt enc x ++ r) = some (x, r) := by
  cases x <;> simp [takeOpt, encOpt, mapP, parser_pure, pureP, hp]

private theorem takeExtPairs_encode (ext : List (List UInt8 × List UInt8)) (r : List UInt8)
    (hlen : ext.length ≤ maxExtCount)
    (hstr : ∀ p ∈ ext, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen) :
    takeExtPairs (!ext.isEmpty)
        ((if ext.isEmpty then [] else fmtBE 4 ext.length ++ encodePairs ext) ++ r) =
      some (ext, r) := by
  cases ext with
  | nil => rfl
  | cons p ps =>
    have htake := takePairsCount_encode maxAttrStrLen (p :: ps) r hstr (by decide)
    have hlt := lt_u32_of_le_pkt (le_pkt hlen (by decide))
    simp only [List.isEmpty_cons, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc] at hlen htake ⊢
    unfold takeExtPairs
    simp only [↓reduceIte]
    simp only [takeExtPairs, parser_bind]
    rw [bindP_some (be4_encode (p :: ps).length hlt _),
      bindP_guard_true
        (by
          simp only [decide_eq_true_eq]; exact ⟨Nat.succ_pos _, hlen⟩)]
    exact htake

/-- Decoding `encodeAttrs a ++ r` returns `a` and `r` for any well-formed `a`. -/
public theorem takeAttrs_encode (a : FileAttrs) (r : List UInt8) (hw : a.WellFormed) :
    takeAttrs (encodeAttrs a ++ r) = some (a, r) := by
  rcases a with ⟨sz, ug, pm, tm, ext⟩
  rcases hw with ⟨hl, hs⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    flags_spec sz.isSome ug.isSome pm.isSome tm.isSome (!ext.isEmpty)
  unfold takeAttrs encodeAttrs FileAttrs.flags
  simp only [List.append_assoc]
  simp only [parser_bind]
  rw [bindP_some (u32BE_encode _ _), h0, bindP_guard_true rfl, h1,
    bindP_some (takeOpt_encode (fun v : UInt64 => fmtBE 8 v.toNat) u64BE_encode sz _), h2,
    bindP_some (takeOpt_encode encodeU32Pair takeU32Pair_encode ug _), h3,
    bindP_some (takeOpt_encode (fun v : UInt32 => fmtBE 4 v.toNat) u32BE_encode pm _), h4,
    bindP_some (takeOpt_encode encodeU32Pair takeU32Pair_encode tm _), h5]
  dsimp only [mapP]
  rw [takeExtPairs_encode ext r hl hs]

private theorem takeAttrs_encode_nil (a : FileAttrs) (hw : a.WellFormed) :
    takeAttrs (encodeAttrs a) = some (a, []) := by simpa using takeAttrs_encode a [] hw

private theorem takeExtPairs_wf {on : Bool} {b r : List UInt8}
    {ext : List (List UInt8 × List UInt8)} (h : takeExtPairs on b = some (ext, r)) :
    ext.length ≤ maxExtCount ∧
      ∀ p ∈ ext, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen := by
  unfold takeExtPairs at h
  split at h
  · simp only [parser_bind, bindP_eq_some, guardP_eq_some, decide_eq_true_eq] at h
    rcases h with ⟨cnt, _, _, _, _, ⟨hc, _, rfl⟩, hp⟩
    obtain ⟨hl, hs⟩ := takePairsCount_wf hp
    exact
      ⟨by
        rw [hl]; exact hc.2, hs⟩
  · simp [parser_pure, pureP] at h
    rcases h with ⟨rfl, rfl⟩
    simp

private theorem takeAttrs_wf {b r : List UInt8} {a : FileAttrs} (h : takeAttrs b = some (a, r)) :
    a.WellFormed := by
  unfold takeAttrs at h
  simp only [takeAttrs, parser_bind] at h
  rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
  rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
  rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
  rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
  rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
  rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
  rcases mapP_eq_some.mp h with ⟨_, hs5, heq⟩
  cases heq
  exact takeExtPairs_wf hs5

/-- One entry of an `SSH_FXP_NAME` directory listing. This is proof-and-model data. -/
public structure NameEntry where
  filename : List UInt8
  longname : List UInt8
  attrs : FileAttrs
  deriving DecidableEq, Repr, Inhabited

@[expose]
public def NameEntry.WellFormed (e : NameEntry) : Prop :=
  ValidPath e.filename ∧
    e.longname.length ≤ maxPathLen ∧ (0 : UInt8) ∉ e.longname ∧ e.attrs.WellFormed

@[expose]
public def encodeEntries : List NameEntry → List UInt8
  | [] => []
  | e :: r =>
    encodeSshBytes e.filename ++ encodeSshBytes e.longname ++ encodeAttrs e.attrs ++ encodeEntries r

@[expose]
public def takeEntries : Nat → Parser (List NameEntry)
  | 0 => pure []
  | cnt + 1 => do
    let fn ← takeChecked maxPathLen validPathB
    let ln ← takeChecked maxPathLen noNulB
    let a ← takeAttrs
    mapP (⟨fn, ln, a⟩ :: ·) (takeEntries cnt)

private theorem takeEntries_encode (es : List NameEntry) (r : List UInt8)
    (hw : ∀ e ∈ es, e.WellFormed) :
    takeEntries es.length (encodeEntries es ++ r) = some (es, r) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases hw e (by simp) with ⟨hvp, hln, hno0, ha⟩
    simp only [List.length_cons, takeEntries, encodeEntries, List.append_assoc, parser_bind]
    rw [bindP_some
        (takeChecked_encode e.filename _ ((validPathB_eq _).mpr hvp) hvp.2.1
          (le_pkt hvp.2.1 (by decide))),
      bindP_some
        (takeChecked_encode e.longname _ ((noNulB_eq _).mpr hno0) hln (le_pkt hln (by decide))),
      bindP_some (takeAttrs_encode e.attrs _ ha)]
    simp [mapP, ih (fun x hx => hw x (by simp [hx]))]

private theorem takeEntries_encode_nil (es : List NameEntry) (hw : ∀ e ∈ es, e.WellFormed) :
    takeEntries es.length (encodeEntries es) = some (es, []) := by
  simpa using takeEntries_encode es [] hw

private theorem takeEntries_wf {cnt : Nat} {b r : List UInt8} {es : List NameEntry}
    (h : takeEntries cnt b = some (es, r)) : es.length = cnt ∧ ∀ e ∈ es, e.WellFormed := by
  induction cnt generalizing b es with
  | zero =>
    simp [takeEntries, parser_pure, pureP] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ cnt ih =>
    simp only [takeEntries, parser_bind, bindP_eq_some, mapP_eq_some] at h
    rcases h with ⟨fn, _, hf, ln, _, hl, _, _, ha, _, hm, rfl⟩
    obtain ⟨_, hvp⟩ := takeChecked_bound hf
    obtain ⟨hln, hno0⟩ := takeChecked_bound hl
    obtain ⟨hlen, hmore⟩ := ih hm
    refine ⟨by simp [hlen], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨(validPathB_eq fn).mp hvp, hln, (noNulB_eq ln).mp hno0, takeAttrs_wf ha⟩
    · exact hmore e he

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

@[expose]
public def encodeSftpBody : SftpPacket → List UInt8
  | .init ver exts => [fxpInit] ++ fmtBE 4 ver.toNat ++ encodePairs exts
  | .version ver exts => [fxpVersion] ++ fmtBE 4 ver.toNat ++ encodePairs exts
  | .openFile id fn fl a =>
    [fxpOpen] ++ fmtBE 4 id.toNat ++ encodeSshBytes fn ++ fmtBE 4 fl.toNat ++ encodeAttrs a
  | .close id h => [fxpClose] ++ fmtBE 4 id.toNat ++ encodeSshBytes h
  | .read id h off len =>
    [fxpRead] ++ fmtBE 4 id.toNat ++ encodeSshBytes h ++ fmtBE 8 off.toNat ++ fmtBE 4 len.toNat
  | .write id h off data =>
    [fxpWrite] ++ fmtBE 4 id.toNat ++ encodeSshBytes h ++ fmtBE 8 off.toNat ++ encodeSshBytes data
  | .fstat id h => [fxpFstat] ++ fmtBE 4 id.toNat ++ encodeSshBytes h
  | .opendir id path => [fxpOpendir] ++ fmtBE 4 id.toNat ++ encodeSshBytes path
  | .readdir id h => [fxpReaddir] ++ fmtBE 4 id.toNat ++ encodeSshBytes h
  | .realpath id path => [fxpRealpath] ++ fmtBE 4 id.toNat ++ encodeSshBytes path
  | .status id code msg lang =>
    [fxpStatus] ++ fmtBE 4 id.toNat ++ fmtBE 4 code.toNat ++ encodeSshBytes msg ++
      encodeSshBytes lang
  | .handle id h => [fxpHandle] ++ fmtBE 4 id.toNat ++ encodeSshBytes h
  | .data id pay => [fxpData] ++ fmtBE 4 id.toNat ++ encodeSshBytes pay
  | .name id es => [fxpName] ++ fmtBE 4 id.toNat ++ fmtBE 4 es.length ++ encodeEntries es
  | .attrs id a => [fxpAttrs] ++ fmtBE 4 id.toNat ++ encodeAttrs a

@[expose]
public def encodeSftp (pkt : SftpPacket) : List UInt8 :=
  fmtLengthPrefixed (encodeSftpBody pkt)

@[expose]
public def SftpPacket.WellFormed : SftpPacket → Prop
  | .init ver exts | .version ver exts =>
    0 < ver.toNat ∧
      exts.length ≤ maxExtCount ∧
      ∀ p ∈ exts, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen
  | .openFile _ fn _ a => ValidPath fn ∧ a.WellFormed
  | .close _ h | .fstat _ h | .readdir _ h | .handle _ h => ValidHandle h
  | .read _ h _ len => ValidHandle h ∧ len.toNat ≤ maxIoLen
  | .write _ h _ pay => ValidHandle h ∧ pay.length ≤ maxIoLen
  | .opendir _ path | .realpath _ path => ValidPath path
  | .status _ _ msg lang => msg.length ≤ maxChanTextLen ∧ lang.length ≤ maxChanTextLen
  | .data _ pay => pay.length ≤ maxIoLen
  | .name _ es => es.length ≤ maxNameCount ∧ ∀ e ∈ es, e.WellFormed
  | .attrs _ a => a.WellFormed

@[expose]
public def takeInitOrVer (rest : List UInt8) : Option (UInt32 × List (List UInt8 × List UInt8)) :=
  match u32BE rest with
  | some (ver, r1) =>
    if 0 < ver.toNat then
      match takePairsAll maxAttrStrLen r1.length r1 with
      | some exts => if exts.length ≤ maxExtCount then some (ver, exts) else none
      | none => none
    else none
  | none => none

/-- Decode an unframed SFTP v3 packet body (`byte type` + payload). -/
@[expose]
public def decodeSftpBody : List UInt8 → Option SftpPacket
  | [] => none
  | pktType :: rest =>
    match pktType.toNat with
    | 1 => (takeInitOrVer rest).map fun p => .init p.1 p.2
    | 2 => (takeInitOrVer rest).map fun p => .version p.1 p.2
    | 3 =>
      within rest do
        let id ← u32BE
        let fn ← takeChecked maxPathLen validPathB
        let fl ← u32BE
        mapP (.openFile id fn fl) takeAttrs
    | 4 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .close p.1 p.2
    | 5 =>
      within rest do
        let id ← u32BE
        let h ← takeChecked maxHandleLen nonEmptyB
        let off ← u64BE
        let len ← u32BE
        guardP (decide (len.toNat ≤ maxIoLen))
        pure (.read id h off len)
    | 6 =>
      within rest do
        let id ← u32BE
        let h ← takeChecked maxHandleLen nonEmptyB
        let off ← u64BE
        mapP (.write id h off) (lengthPrefixed maxIoLen)
    | 8 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .fstat p.1 p.2
    | 11 => (takeIdBytes maxPathLen validPathB rest).map fun p => .opendir p.1 p.2
    | 12 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .readdir p.1 p.2
    | 16 => (takeIdBytes maxPathLen validPathB rest).map fun p => .realpath p.1 p.2
    | 101 =>
      within rest do
        let id ← u32BE
        let code ← u32BE
        let msg ← lengthPrefixed maxChanTextLen
        mapP (.status id code msg) (lengthPrefixed maxChanTextLen)
    | 102 => (takeIdBytes maxHandleLen nonEmptyB rest).map fun p => .handle p.1 p.2
    | 103 => (takeIdBytes maxIoLen (fun _ => true) rest).map fun p => .data p.1 p.2
    | 104 =>
      within rest do
        let id ← u32BE
        let cnt ← be4
        guardP (decide (cnt ≤ maxNameCount))
        mapP (.name id) (takeEntries cnt)
    | 105 =>
      within rest do
        let id ← u32BE
        mapP (.attrs id) takeAttrs
    | _ => none

/-- Decode a framed SFTP v3 packet (`uint32 length`, `byte type`, payload),
enforcing `5 ≤ length ≤ maxSftpPacketLen`. -/
@[expose]
public def decodeSftp (b : List UInt8) : Option SftpPacket :=
  match within b (lengthPrefixed maxSftpPacketLen) with
  | some body => if 5 ≤ body.length then decodeSftpBody body else none
  | none => none

private theorem length_encodeSftpBody_ge_5 (pkt : SftpPacket) :
    5 ≤ (encodeSftpBody pkt).length := by cases pkt <;> simp [encodeSftpBody] <;> omega

private theorem length_encodePairs_ge (ps : List (List UInt8 × List UInt8)) :
    ps.length ≤ (encodePairs ps).length := by
  induction ps with
  | nil => simp [encodePairs]
  | cons p ps ih =>
    simp [encodePairs, encodePair, encodeSshBytes]
    omega

private theorem takeInitOrVer_encode (ver : UInt32) (exts : List (List UInt8 × List UInt8))
    (hv : 0 < ver.toNat) (hl : exts.length ≤ maxExtCount)
    (hs : ∀ p ∈ exts, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen) :
    takeInitOrVer (fmtBE 4 ver.toNat ++ encodePairs exts) = some (ver, exts) := by
  unfold takeInitOrVer
  rw [u32BE_encode]
  dsimp only
  rw [ite_eq_left hv,
    takePairsAll_encode maxAttrStrLen exts (encodePairs exts).length (length_encodePairs_ge exts) hs
      (by decide)]
  dsimp only
  rw [ite_eq_left hl]

/-- Round-trip of SFTP v3 packet bodies for well-formed packets. -/
public theorem decodeSftpBody_encode (pkt : SftpPacket) (hw : pkt.WellFormed) :
    decodeSftpBody (encodeSftpBody pkt) = some pkt := by
  cases pkt with
  | init ver exts
  | version ver exts =>
    simp [encodeSftpBody, decodeSftpBody, fxpInit, fxpVersion,
      takeInitOrVer_encode ver exts hw.1 hw.2.1 hw.2.2]
  | openFile id fn fl
    a =>
    simp only [encodeSftpBody, decodeSftpBody, fxpOpen, List.cons_append, List.nil_append,
      List.append_assoc, show (3 : UInt8).toNat = 3 from rfl, within_some, parser_bind]
    rw [bindP_some (u32BE_encode id _),
      bindP_some
        (takeChecked_encode fn _ ((validPathB_eq _).mpr hw.1) hw.1.2.1
          (le_pkt hw.1.2.1 (by decide))),
      bindP_some (u32BE_encode fl _)]
    simp [mapP, takeAttrs_encode_nil a hw.2]
  | close id h
  | fstat id h
  | readdir id h
  | handle id h =>
    simp [encodeSftpBody, decodeSftpBody, fxpClose, fxpFstat, fxpReaddir, fxpHandle,
      takeIdBytes_encode id h ((nonEmptyB_eq _).mpr hw.1) hw.2 (le_pkt hw.2 (by decide))]
  | read id h off
    len =>
    simp only [encodeSftpBody, decodeSftpBody, fxpRead, List.cons_append, List.nil_append,
      List.append_assoc, show (5 : UInt8).toNat = 5 from rfl, within_some, parser_bind, parser_pure]
    rw [bindP_some (u32BE_encode id _),
      bindP_some
        (takeChecked_encode h _ ((nonEmptyB_eq _).mpr hw.1.1) hw.1.2 (le_pkt hw.1.2 (by decide))),
      bindP_some (u64BE_encode off _), bindP_some (by simpa using u32BE_encode len []),
      bindP_guard_true (by simp [hw.2])]
    rfl
  | write id h off
    pay =>
    simp only [encodeSftpBody, decodeSftpBody, fxpWrite, List.cons_append, List.nil_append,
      List.append_assoc, show (6 : UInt8).toNat = 6 from rfl, within_some, parser_bind]
    rw [bindP_some (u32BE_encode id _),
      bindP_some
        (takeChecked_encode h _ ((nonEmptyB_eq _).mpr hw.1.1) hw.1.2 (le_pkt hw.1.2 (by decide))),
      bindP_some (u64BE_encode off _)]
    simp [mapP, encodeSshBytes, lengthPrefixed_encode_nil hw.2 (le_pkt hw.2 (by decide))]
  | opendir id p
  | realpath id p =>
    simp [encodeSftpBody, decodeSftpBody, fxpOpendir, fxpRealpath,
      takeIdBytes_encode id p ((validPathB_eq _).mpr hw) hw.2.1 (le_pkt hw.2.1 (by decide))]
  | status id code msg
    lang =>
    simp only [encodeSftpBody, decodeSftpBody, fxpStatus, List.cons_append, List.nil_append,
      List.append_assoc, show (101 : UInt8).toNat = 101 from rfl, within_some, parser_bind]
    rw [bindP_some (u32BE_encode id _), bindP_some (u32BE_encode code _),
      bindP_some (lengthPrefixed_encode msg _ hw.1 (le_pkt hw.1 (by decide)))]
    simp [mapP, encodeSshBytes, lengthPrefixed_encode_nil hw.2 (le_pkt hw.2 (by decide))]
  | data id pay =>
    simp [encodeSftpBody, decodeSftpBody, fxpData,
      takeIdBytes_encode (pred := fun _ => true) id pay rfl hw (le_pkt hw (by decide))]
  | name id
    es =>
    simp only [encodeSftpBody, decodeSftpBody, fxpName, List.cons_append, List.nil_append,
      List.append_assoc, show (104 : UInt8).toNat = 104 from rfl, within_some, parser_bind]
    rw [bindP_some (u32BE_encode id _),
      bindP_some (be4_encode es.length (lt_u32_of_le_pkt (le_pkt hw.1 (by decide))) _),
      bindP_guard_true (by simp [hw.1])]
    simp [mapP, takeEntries_encode_nil es hw.2]
  | attrs id
    a =>
    simp only [encodeSftpBody, decodeSftpBody, fxpAttrs, List.cons_append, List.nil_append,
      show (105 : UInt8).toNat = 105 from rfl, within_some, parser_bind]
    rw [bindP_some (u32BE_encode id _)]
    simp [mapP, takeAttrs_encode_nil a hw]

/-- **Headline round-trip theorem for SFTP v3 packets:**
decoding `encodeSftp pkt` recovers `pkt`. -/
public theorem decodeSftp_encodeSftp (pkt : SftpPacket) (hw : pkt.WellFormed)
    (hmax : (encodeSftpBody pkt).length ≤ maxSftpPacketLen) :
    decodeSftp (encodeSftp pkt) = some pkt := by
  have h5 := length_encodeSftpBody_ge_5 pkt
  have hlp :
    within (fmtLengthPrefixed (encodeSftpBody pkt)) (lengthPrefixed maxSftpPacketLen) =
      some (encodeSftpBody pkt) := by
    rw [within_some]
    simpa using lengthPrefixed_encode (encodeSftpBody pkt) [] hmax hmax
  simp [decodeSftp, encodeSftp, hlp, h5, decodeSftpBody_encode pkt hw]

private theorem takeInitOrVer_wf {r : List UInt8} {ver : UInt32}
    {exts : List (List UInt8 × List UInt8)} (h : takeInitOrVer r = some (ver, exts)) :
    0 < ver.toNat ∧
      exts.length ≤ maxExtCount ∧
      ∀ p ∈ exts, p.1.length ≤ maxAttrStrLen ∧ p.2.length ≤ maxAttrStrLen := by
  unfold takeInitOrVer at h
  cases hu : u32BE r with
  | none => simp [hu] at h
  | some pair =>
    simp only [hu] at h
    split at h
    · rename_i hv0
      cases hp : takePairsAll maxAttrStrLen pair.2.length pair.2 with
      | none => simp [hp] at h
      | some _ =>
        simp only [hp] at h
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨hv0, hc, takePairsAll_wf hp⟩
        · simp at h
    · simp at h

/-- **Bounds safety of SFTP decoding:**
every packet accepted by `decodeSftp` satisfies `SftpPacket.WellFormed`. -/
public theorem decodeSftp_wf {b : List UInt8} {pkt : SftpPacket} (h : decodeSftp b = some pkt) :
    pkt.WellFormed := by
  unfold decodeSftp at h
  cases hw : within b (lengthPrefixed maxSftpPacketLen) with
  | none => simp [hw] at h
  | some body =>
    simp only [hw] at h
    split at h
    · cases body with
      | nil => simp [decodeSftpBody] at h
      | cons _ _ =>
        simp only [decodeSftpBody] at h
        split at h
        all_goals
          try (
              rw [Option.map_eq_some_iff] at h
              rcases h with ⟨⟨_, _⟩, ht, rfl⟩
              first
              | exact takeInitOrVer_wf ht
              | ( obtain ⟨hlen, hp⟩ := takeIdBytes_wf ht
                  first
                  | exact ⟨(nonEmptyB_eq _).mp hp, hlen⟩
                  | exact (validPathB_eq _).mp hp
                  | exact hlen))
        all_goals try simp only [within_some, parser_bind, parser_seqRight, parser_pure] at h
        · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, hp, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases mapP_eq_some.mp h with ⟨_, ha, heq⟩
          cases heq
          exact ⟨(validPathB_eq _).mp (takeChecked_bound hp).2, takeAttrs_wf ha⟩
        · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, hs, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, hg, h⟩
          obtain ⟨hio, _, _⟩ := guardP_eq_some.mp hg
          obtain ⟨heq, _⟩ := pureP_eq_some.mp h
          cases heq
          have q := takeChecked_bound hs
          exact ⟨⟨(nonEmptyB_eq _).mp q.2, q.1⟩, by simpa [decide_eq_true_eq] using hio⟩
        · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, hs, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases mapP_eq_some.mp h with ⟨_, hp, heq⟩
          cases heq
          have q := takeChecked_bound hs
          exact ⟨⟨(nonEmptyB_eq _).mp q.2, q.1⟩, lengthPrefixed_le hp⟩
        · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases bindP_eq_some.mp h with ⟨_, _, hm, h⟩
          rcases mapP_eq_some.mp h with ⟨_, hlg, heq⟩
          cases heq
          exact ⟨lengthPrefixed_le hm, lengthPrefixed_le hlg⟩
        · rcases bindP_eq_some.mp h with ⟨_, _, _, h1⟩
          rcases bindP_eq_some.mp h1 with ⟨_, _, _, h2⟩
          rcases seqRightP_eq_some.mp h2 with ⟨_, _, hg, h3⟩
          obtain ⟨hcnt, _, rfl⟩ := guardP_eq_some.mp hg
          rcases mapP_eq_some.mp h3 with ⟨_, he, heq⟩
          cases heq
          have ew := takeEntries_wf he
          exact
            ⟨by
              rw [ew.1]; simpa [decide_eq_true_eq] using hcnt, ew.2⟩
        · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
          rcases mapP_eq_some.mp h with ⟨_, ha, heq⟩
          cases heq
          exact takeAttrs_wf ha
        · contradiction
    · simp at h

public theorem decodeSftp_bound {b : List UInt8} {pkt : SftpPacket} (h : decodeSftp b = some pkt) :
    9 ≤ b.length ∧ b.length ≤ 4 + maxSftpPacketLen := by
  unfold decodeSftp at h
  cases hw : within b (lengthPrefixed maxSftpPacketLen) with
  | none => simp [hw] at h
  | some body =>
    simp only [hw] at h
    split at h
    · rename_i h5
      rw [within_some, lengthPrefixed_eq_some] at hw
      rcases hw with ⟨n, afterLen, hbe, hmax, hle, rfl, hdrop⟩
      obtain ⟨h4, _, rfl⟩ := (be4_eq_some b afterLen n).mp hbe
      have hlen : n = (b.drop 4).length := by
        have := List.drop_eq_nil_iff.mp hdrop.symm
        omega
      have hbody : ((b.drop 4).take n).length = n := by rw [List.length_take, Nat.min_eq_left hle]
      simp only [List.length_drop] at hlen
      omega
    · simp at h

/-! ### Canonical non-malleability for `decodeSftp` (`A3.4`) -/

private theorem canonical_takeChecked {maxLen : Nat} {pred : List UInt8 → Bool} :
    Parser.Canonical (takeChecked maxLen pred) encodeSshBytes := by
  intro bs x tail h
  simp only [takeChecked, parser_bind, parser_pure] at h
  rcases bindP_eq_some.mp h with ⟨x', r, hl, h1⟩
  rcases bindP_eq_some.mp h1 with ⟨_, r', hg, h2⟩
  rcases guardP_eq_some.mp hg with ⟨_, _, hr'⟩
  subst hr'
  rcases pureP_eq_some.mp h2 with ⟨rfl, rfl⟩
  exact canonical_lengthPrefixed maxLen bs x' r' hl

private theorem canonical_takePair (maxStr : Nat) :
    Parser.Canonical (takePair maxStr) encodePair := by
  intro bs p tail h
  simp only [takePair, parser_bind] at h
  rcases bindP_eq_some.mp h with ⟨k, r1, h1, h⟩
  rcases mapP_eq_some.mp h with ⟨v, h2, rfl⟩
  rw [canonical_lengthPrefixed maxStr bs k r1 h1,
      canonical_lengthPrefixed maxStr r1 v tail h2]
  simp [encodePair, encodeSshBytes, List.append_assoc]

private theorem canonical_takePairsCount (maxStr cnt : Nat) :
    Parser.Canonical (takePairsCount maxStr cnt) encodePairs := by
  induction cnt with
  | zero =>
    intro bs ps tail h
    simp only [takePairsCount, parser_pure] at h
    rcases pureP_eq_some.mp h with ⟨rfl, rfl⟩
    rfl
  | succ cnt ih =>
    intro bs ps tail h
    simp only [takePairsCount, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨p, r1, hp, h⟩
    rcases mapP_eq_some.mp h with ⟨ps', hrest, rfl⟩
    rw [canonical_takePair maxStr bs p r1 hp, ih r1 ps' tail hrest]
    simp [encodePairs, List.append_assoc]

private theorem takePairsAll_canonical {maxStr fuel : Nat} {b : List UInt8}
    {ps : List (List UInt8 × List UInt8)} (h : takePairsAll maxStr fuel b = some ps) :
    b = encodePairs ps := by
  induction fuel generalizing b ps with
  | zero =>
    cases b with
    | nil => simp [takePairsAll] at h; subst h; rfl
    | cons _ _ => simp [takePairsAll] at h
  | succ fuel ih =>
    cases b with
    | nil => simp [takePairsAll] at h; subst h; rfl
    | cons x xs =>
      simp only [takePairsAll] at h
      cases hp : takePair maxStr (x :: xs) with
      | none => simp [hp] at h
      | some pair =>
        rcases pair with ⟨p, r1⟩
        simp only [hp, Option.map_eq_some_iff] at h
        rcases h with ⟨ps', hm, rfl⟩
        rw [canonical_takePair maxStr (x :: xs) p r1 hp, ih hm]
        rfl

private theorem canonical_takeU32Pair : Parser.Canonical takeU32Pair encodeU32Pair := by
  intro bs p tail h
  simp only [takeU32Pair, parser_bind] at h
  rcases bindP_eq_some.mp h with ⟨x, r1, h1, h⟩
  rcases mapP_eq_some.mp h with ⟨y, h2, rfl⟩
  rw [canonical_u32BE bs x r1 h1, canonical_u32BE r1 y tail h2]
  simp [encodeU32Pair, List.append_assoc]

private theorem canonical_takeOpt {α : Type} (on : Bool) {p : Parser α} {fmt : Format α}
    (hp : Parser.Canonical p fmt) : Parser.Canonical (takeOpt on p) (encOpt fmt) := by
  intro bs x tail h
  cases on
  · simp only [takeOpt, Bool.false_eq_true, ↓reduceIte, parser_pure] at h
    rcases pureP_eq_some.mp h with ⟨rfl, rfl⟩
    rfl
  · simp only [takeOpt, ↓reduceIte] at h
    rcases mapP_eq_some.mp h with ⟨v, h1, rfl⟩
    exact hp bs v tail h1

private theorem canonical_takeExtPairs (on : Bool) :
    Parser.Canonical (takeExtPairs on)
      (fun ext => if ext.isEmpty then [] else fmtBE 4 ext.length ++ encodePairs ext) := by
  intro bs ext tail h
  cases on
  · simp only [takeExtPairs, Bool.false_eq_true, ↓reduceIte, parser_pure] at h
    rcases pureP_eq_some.mp h with ⟨rfl, rfl⟩
    rfl
  · simp only [takeExtPairs, ↓reduceIte, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨cnt, r1, hcnt, h1⟩
    rcases bindP_eq_some.mp h1 with ⟨_, r1', hg, h2⟩
    rcases guardP_eq_some.mp hg with ⟨hbounds, _, hr1'⟩
    subst hr1'
    have hlen : ext.length = cnt := (takePairsCount_wf h2).1
    have hne : ext.isEmpty = false := by
      have hcpos : 1 ≤ cnt := (decide_eq_true_eq.mp hbounds).1
      cases ext with
      | nil => simp at hlen; omega
      | cons _ _ => rfl
    rw [canonical_be4 bs cnt r1' hcnt, ← hlen,
        canonical_takePairsCount maxAttrStrLen cnt r1' ext tail h2]
    simp [hne, List.append_assoc]

private theorem bit_check_eq (fl mask : UInt32) (k : Nat) (hk : k < 32)
    (hmask1 : mask.toBitVec.getLsbD k = true)
    (hmask2 : ∀ j, j < 32 → j ≠ k → mask.toBitVec.getLsbD j = false) :
    ((fl &&& mask) != 0) = fl.toBitVec.getLsbD k := by
  cases hb : ((fl &&& mask) != 0)
  · have heq : fl.toBitVec &&& mask.toBitVec = 0 := by
      have hz : fl &&& mask = 0 := by simpa [bne_iff_ne] using hb
      simpa using congrArg UInt32.toBitVec hz
    have hkb := congrArg (fun x : BitVec 32 => x.getLsbD k) heq
    simp only [BitVec.getLsbD_and, hmask1, Bool.and_true] at hkb
    simpa using hkb.symm
  · have hne : (fl.toBitVec &&& mask.toBitVec) ≠ 0 := by
      intro heq
      exact (bne_iff_ne.mp hb) (UInt32.toBitVec_inj.mp (by simpa using heq))
    symm
    cases hf : fl.toBitVec.getLsbD k
    · exfalso
      apply hne; apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hjk : j = k
      · subst hjk; simp [hf]
      · simp [hmask2 j hj hjk]
    · rfl

private theorem flagsOf_bits (b0 b1 b2 b3 b4 : Bool) :
    (flagsOf b0 b1 b2 b3 b4).toBitVec.getLsbD 0 = b0 ∧
      (flagsOf b0 b1 b2 b3 b4).toBitVec.getLsbD 1 = b1 ∧
      (flagsOf b0 b1 b2 b3 b4).toBitVec.getLsbD 2 = b2 ∧
      (flagsOf b0 b1 b2 b3 b4).toBitVec.getLsbD 3 = b3 ∧
      (flagsOf b0 b1 b2 b3 b4).toBitVec.getLsbD 31 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem flagsOf_eq_of_masked (fl : UInt32) (h : (fl &&& (0x7FFFFFF0 : UInt32)) == 0) :
    fl = flagsOf ((fl &&& attrFlagSize) != 0) ((fl &&& attrFlagUidGid) != 0)
      ((fl &&& attrFlagPerms) != 0) ((fl &&& attrFlagAcmodtime) != 0)
      ((fl &&& attrFlagExt) != 0) := by
  have hm : fl &&& (0x7FFFFFF0 : UInt32) = 0 := beq_iff_eq.mp h
  have hsingle : ∀ (mask : UInt32) (k : Nat), k < 32 →
      ((List.range 32).all (fun j => if j == k then mask.toBitVec.getLsbD j else !mask.toBitVec.getLsbD j) = true) →
      ((fl &&& mask) != 0) = fl.toBitVec.getLsbD k := by
    intro mask k hk hall
    rw [List.all_eq_true] at hall
    apply bit_check_eq fl mask k hk
    · simpa using hall k (List.mem_range.mpr hk)
    · intro j hj hne
      have := hall j (List.mem_range.mpr hj)
      simpa [beq_iff_eq, hne] using this
  rw [hsingle attrFlagSize 0 (by omega) (by decide),
      hsingle attrFlagUidGid 1 (by omega) (by decide),
      hsingle attrFlagPerms 2 (by omega) (by decide),
      hsingle attrFlagAcmodtime 3 (by omega) (by decide),
      hsingle attrFlagExt 31 (by omega) (by decide)]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit : (fl.toBitVec &&& (0x7FFFFFF0 : BitVec 32)).getLsbD i = false := by
    have := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) hm
    simpa using this
  simp only [BitVec.getLsbD_and] at hbit
  have hmid : (List.range' 4 27).all (fun j => (0x7FFFFFF0 : BitVec 32).getLsbD j) = true := by
    decide
  rw [List.all_eq_true] at hmid
  by_cases h0 : i = 0
  · subst h0; exact (flagsOf_bits _ _ _ _ _).1.symm
  · by_cases h1 : i = 1
    · subst h1; exact (flagsOf_bits _ _ _ _ _).2.1.symm
    · by_cases h2 : i = 2
      · subst h2; exact (flagsOf_bits _ _ _ _ _).2.2.1.symm
      · by_cases h3 : i = 3
        · subst h3; exact (flagsOf_bits _ _ _ _ _).2.2.2.1.symm
        · by_cases h31 : i = 31
          · subst h31; exact (flagsOf_bits _ _ _ _ _).2.2.2.2.symm
          · have hrange : i ∈ List.range' 4 27 := List.mem_range'.mpr ⟨i - 4, by omega, by omega⟩
            have htrue : (0x7FFFFFF0 : BitVec 32).getLsbD i = true := hmid i hrange
            rw [htrue, Bool.and_true] at hbit
            rw [hbit]
            symm
            have h5 : ∀ (b0 b1 b2 b3 b4 : Bool),
                (flagsOf b0 b1 b2 b3 b4).toBitVec.getLsbD i = false := by
              intro b0 b1 b2 b3 b4
              have hz : (List.range' 4 27).all (fun j =>
                  !((flagsOf b0 b1 b2 b3 b4).toBitVec.getLsbD j)) = true := by
                cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
              rw [List.all_eq_true] at hz
              simpa using hz i hrange
            exact h5 _ _ _ _ _

private theorem takeOpt_isSome {α : Type} (on : Bool) {p : Parser α} {bs r : List UInt8}
    {x : Option α} (h : takeOpt on p bs = some (x, r)) : x.isSome = on := by
  cases on
  · simp only [takeOpt, Bool.false_eq_true, ↓reduceIte, parser_pure] at h
    rcases pureP_eq_some.mp h with ⟨rfl, _⟩; rfl
  · simp only [takeOpt, ↓reduceIte] at h
    rcases mapP_eq_some.mp h with ⟨_, _, rfl⟩; rfl

private theorem canonical_takeAttrs : Parser.Canonical takeAttrs encodeAttrs := by
  intro bs a tail h
  simp only [takeAttrs, parser_bind] at h
  rcases bindP_eq_some.mp h with ⟨fl, r0, hfl, h1⟩
  rcases bindP_eq_some.mp h1 with ⟨_, r0', hg, h2⟩
  rcases guardP_eq_some.mp hg with ⟨hmask, _, hr0'⟩
  subst hr0'
  rcases bindP_eq_some.mp h2 with ⟨sz, r1, hsz, h3⟩
  rcases bindP_eq_some.mp h3 with ⟨ug, r2, hug, h4⟩
  rcases bindP_eq_some.mp h4 with ⟨pm, r3, hpm, h5⟩
  rcases bindP_eq_some.mp h5 with ⟨tm, r4, htm, h6⟩
  rcases mapP_eq_some.mp h6 with ⟨ext, hext, rfl⟩
  have hextIs : (!ext.isEmpty) = ((fl &&& attrFlagExt) != 0) := by
    cases h4' : ((fl &&& attrFlagExt) != 0) <;> simp only [takeExtPairs, h4'] at hext
    · simp only [Bool.false_eq_true, ↓reduceIte, parser_pure] at hext
      rcases pureP_eq_some.mp hext with ⟨rfl, _⟩; rfl
    · simp only [↓reduceIte, parser_bind] at hext
      rcases bindP_eq_some.mp hext with ⟨cnt, r4', _, hext1⟩
      rcases bindP_eq_some.mp hext1 with ⟨_, r4'', hg4, hext2⟩
      rcases guardP_eq_some.mp hg4 with ⟨hcb, _, hr4''⟩
      subst hr4''
      have hcpos : 1 ≤ cnt := (decide_eq_true_eq.mp hcb).1
      have hlen := (takePairsCount_wf hext2).1
      cases ext with
      | nil => simp at hlen; omega
      | cons _ _ => rfl
  have hflEq : fl = (FileAttrs.mk sz ug pm tm ext).flags := by
    unfold FileAttrs.flags
    rw [takeOpt_isSome _ hsz, takeOpt_isSome _ hug, takeOpt_isSome _ hpm,
        takeOpt_isSome _ htm, hextIs]
    exact flagsOf_eq_of_masked fl hmask
  rw [canonical_u32BE bs fl r0' hfl, hflEq,
      canonical_takeOpt _ canonical_u64BE r0' sz r1 hsz,
      canonical_takeOpt _ canonical_takeU32Pair r1 ug r2 hug,
      canonical_takeOpt _ canonical_u32BE r2 pm r3 hpm,
      canonical_takeOpt _ canonical_takeU32Pair r3 tm r4 htm,
      canonical_takeExtPairs _ r4 ext tail hext]
  simp [encodeAttrs, List.append_assoc]

private theorem canonical_takeEntries (cnt : Nat) :
    Parser.Canonical (takeEntries cnt) encodeEntries := by
  induction cnt with
  | zero =>
    intro bs es tail h
    simp only [takeEntries, parser_pure] at h
    rcases pureP_eq_some.mp h with ⟨rfl, rfl⟩
    rfl
  | succ cnt ih =>
    intro bs es tail h
    simp only [takeEntries, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨fn, r1, hfn, h⟩
    rcases bindP_eq_some.mp h with ⟨ln, r2, hln, h⟩
    rcases bindP_eq_some.mp h with ⟨a, r3, ha, h⟩
    rcases mapP_eq_some.mp h with ⟨es', hrest, rfl⟩
    rw [canonical_takeChecked bs fn r1 hfn,
        canonical_takeChecked r1 ln r2 hln,
        canonical_takeAttrs r2 a r3 ha,
        ih r3 es' tail hrest]
    simp [encodeEntries, List.append_assoc]

private theorem takeInitOrVer_canonical {r : List UInt8} {ver : UInt32}
    {exts : List (List UInt8 × List UInt8)} (h : takeInitOrVer r = some (ver, exts)) :
    r = fmtBE 4 ver.toNat ++ encodePairs exts := by
  unfold takeInitOrVer at h
  cases hu : u32BE r with
  | none => simp [hu] at h
  | some pair =>
    rcases pair with ⟨v, r1⟩
    simp only [hu] at h
    split at h
    · cases hp : takePairsAll maxAttrStrLen r1.length r1 with
      | none => simp [hp] at h
      | some ps =>
        simp only [hp] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [canonical_u32BE r v r1 hu, takePairsAll_canonical hp]
        · simp at h
    · simp at h

private theorem takeIdBytes_canonical {maxLen : Nat} {pred : List UInt8 → Bool}
    {r : List UInt8} {id : UInt32} {x : List UInt8}
    (h : takeIdBytes maxLen pred r = some (id, x)) :
    r = fmtBE 4 id.toNat ++ encodeSshBytes x := by
  unfold takeIdBytes at h
  rw [within_some] at h
  simp only [parser_bind, parser_pure] at h
  rcases bindP_eq_some.mp h with ⟨idVal, r1, h1, hb1⟩
  rcases bindP_eq_some.mp hb1 with ⟨xVal, r2, h2, hb2⟩
  rcases pureP_eq_some.mp hb2 with ⟨hp, hr2⟩
  rcases hp with ⟨rfl, rfl⟩
  subst hr2
  rw [canonical_u32BE r id r1 h1, canonical_takeChecked r1 x [] h2, List.append_nil]

private theorem decodeSftpBody_initOrVer_canonical {tag : UInt8}
    {ctor : UInt32 → List (List UInt8 × List UInt8) → SftpPacket}
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = tag.toNat)
    (henc : ∀ ver exts,
      encodeSftpBody (ctor ver exts) = [tag] ++ fmtBE 4 ver.toNat ++ encodePairs exts)
    (h : (takeInitOrVer rest).map (fun p => ctor p.1 p.2) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨ver, exts⟩, ht, rfl⟩
  have htp : pktType = tag := UInt8.toNat_inj.mp htag
  rw [htp, takeInitOrVer_canonical ht, henc]
  simp

private theorem decodeSftpBody_idBytes_canonical {tag : UInt8} {maxLen : Nat}
    {pred : List UInt8 → Bool} {ctor : UInt32 → List UInt8 → SftpPacket}
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = tag.toNat)
    (henc : ∀ id x,
      encodeSftpBody (ctor id x) = [tag] ++ fmtBE 4 id.toNat ++ encodeSshBytes x)
    (h : (takeIdBytes maxLen pred rest).map (fun p => ctor p.1 p.2) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨id, x⟩, ht, rfl⟩
  have htp : pktType = tag := UInt8.toNat_inj.mp htag
  rw [htp, takeIdBytes_canonical ht, henc]
  simp

private theorem decodeSftpBody_openFile_canonical
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = fxpOpen.toNat)
    (h : within rest (do
        let id ← u32BE
        let fn ← takeChecked maxPathLen validPathB
        let fl ← u32BE
        mapP (SftpPacket.openFile id fn fl) takeAttrs) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  have hcan : Parser.Canonical (do
      let id ← u32BE
      let fn ← takeChecked maxPathLen validPathB
      let fl ← u32BE
      mapP (SftpPacket.openFile id fn fl) takeAttrs)
      (fun | .openFile id fn fl a =>
            fmtBE 4 id.toNat ++ encodeSshBytes fn ++ fmtBE 4 fl.toNat ++ encodeAttrs a
           | _ => []) := by
    intro bs v t hb
    simp only [parser_bind] at hb
    rcases bindP_eq_some.mp hb with ⟨id, r1, h1, hb⟩
    rcases bindP_eq_some.mp hb with ⟨fn, r2, h2, hb⟩
    rcases bindP_eq_some.mp hb with ⟨fl, r3, h3, hb⟩
    rcases mapP_eq_some.mp hb with ⟨a, h4, rfl⟩
    rw [canonical_u32BE bs id r1 h1, canonical_takeChecked r1 fn r2 h2,
        canonical_u32BE r2 fl r3 h3, canonical_takeAttrs r3 a t h4]
    simp [List.append_assoc]
  have htp : pktType = fxpOpen := UInt8.toNat_inj.mp htag
  rw [htp, canonical_within hcan h]
  cases pkt with
  | openFile id fn fl a => simp [encodeSftpBody, List.append_assoc]
  | _ =>
    simp only [within_some, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases mapP_eq_some.mp h with ⟨_, _, hc⟩
    cases hc

private theorem decodeSftpBody_read_canonical
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = fxpRead.toNat)
    (h : within rest (do
        let id ← u32BE
        let hd ← takeChecked maxHandleLen nonEmptyB
        let off ← u64BE
        let len ← u32BE
        guardP (decide (len.toNat ≤ maxIoLen))
        pure (SftpPacket.read id hd off len)) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  have hcan : Parser.Canonical (do
      let id ← u32BE
      let hd ← takeChecked maxHandleLen nonEmptyB
      let off ← u64BE
      let len ← u32BE
      guardP (decide (len.toNat ≤ maxIoLen))
      pure (SftpPacket.read id hd off len))
      (fun | .read id hd off len =>
            fmtBE 4 id.toNat ++ encodeSshBytes hd ++ fmtBE 8 off.toNat ++ fmtBE 4 len.toNat
           | _ => []) := by
    intro bs v t hb
    simp only [parser_bind, parser_pure] at hb
    rcases bindP_eq_some.mp hb with ⟨id, r1, h1, hb1⟩
    rcases bindP_eq_some.mp hb1 with ⟨hd, r2, h2, hb2⟩
    rcases bindP_eq_some.mp hb2 with ⟨off, r3, h3, hb3⟩
    rcases bindP_eq_some.mp hb3 with ⟨len, r4, h4, hb4⟩
    rcases bindP_eq_some.mp hb4 with ⟨_, r4', hg, hb5⟩
    rcases guardP_eq_some.mp hg with ⟨_, _, hr4'⟩
    subst hr4'
    rcases pureP_eq_some.mp hb5 with ⟨rfl, rfl⟩
    rw [canonical_u32BE bs id r1 h1, canonical_takeChecked r1 hd r2 h2,
        canonical_u64BE r2 off r3 h3, canonical_u32BE r3 len r4' h4]
    simp [List.append_assoc]
  have htp : pktType = fxpRead := UInt8.toNat_inj.mp htag
  rw [htp, canonical_within hcan h]
  cases pkt with
  | read id hd off len => simp [encodeSftpBody, List.append_assoc]
  | _ =>
    simp only [within_some, parser_bind, parser_pure] at h
    rcases bindP_eq_some.mp h with ⟨_, _, _, s1⟩
    rcases bindP_eq_some.mp s1 with ⟨_, _, _, s2⟩
    rcases bindP_eq_some.mp s2 with ⟨_, _, _, s3⟩
    rcases bindP_eq_some.mp s3 with ⟨_, _, _, s4⟩
    rcases bindP_eq_some.mp s4 with ⟨_, _, _, s5⟩
    rcases pureP_eq_some.mp s5 with ⟨hc, _⟩
    cases hc

private theorem decodeSftpBody_write_canonical
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = fxpWrite.toNat)
    (h : within rest (do
        let id ← u32BE
        let hd ← takeChecked maxHandleLen nonEmptyB
        let off ← u64BE
        mapP (SftpPacket.write id hd off) (lengthPrefixed maxIoLen)) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  have hcan : Parser.Canonical (do
      let id ← u32BE
      let hd ← takeChecked maxHandleLen nonEmptyB
      let off ← u64BE
      mapP (SftpPacket.write id hd off) (lengthPrefixed maxIoLen))
      (fun | .write id hd off data =>
            fmtBE 4 id.toNat ++ encodeSshBytes hd ++ fmtBE 8 off.toNat ++ encodeSshBytes data
           | _ => []) := by
    intro bs v t hb
    simp only [parser_bind] at hb
    rcases bindP_eq_some.mp hb with ⟨id, r1, h1, hb⟩
    rcases bindP_eq_some.mp hb with ⟨hd, r2, h2, hb⟩
    rcases bindP_eq_some.mp hb with ⟨off, r3, h3, hb⟩
    rcases mapP_eq_some.mp hb with ⟨data, h4, rfl⟩
    rw [canonical_u32BE bs id r1 h1, canonical_takeChecked r1 hd r2 h2,
        canonical_u64BE r2 off r3 h3, canonical_lengthPrefixed maxIoLen r3 data t h4]
    simp [encodeSshBytes, List.append_assoc]
  have htp : pktType = fxpWrite := UInt8.toNat_inj.mp htag
  rw [htp, canonical_within hcan h]
  cases pkt with
  | write id hd off data => simp [encodeSftpBody, List.append_assoc]
  | _ =>
    simp only [within_some, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases mapP_eq_some.mp h with ⟨_, _, hc⟩
    cases hc

private theorem decodeSftpBody_status_canonical
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = fxpStatus.toNat)
    (h : within rest (do
        let id ← u32BE
        let code ← u32BE
        let msg ← lengthPrefixed maxChanTextLen
        mapP (SftpPacket.status id code msg) (lengthPrefixed maxChanTextLen)) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  have hcan : Parser.Canonical (do
      let id ← u32BE
      let code ← u32BE
      let msg ← lengthPrefixed maxChanTextLen
      mapP (SftpPacket.status id code msg) (lengthPrefixed maxChanTextLen))
      (fun | .status id code msg lang =>
            fmtBE 4 id.toNat ++ fmtBE 4 code.toNat ++ encodeSshBytes msg ++ encodeSshBytes lang
           | _ => []) := by
    intro bs v t hb
    simp only [parser_bind] at hb
    rcases bindP_eq_some.mp hb with ⟨id, r1, h1, hb⟩
    rcases bindP_eq_some.mp hb with ⟨code, r2, h2, hb⟩
    rcases bindP_eq_some.mp hb with ⟨msg, r3, h3, hb⟩
    rcases mapP_eq_some.mp hb with ⟨lang, h4, rfl⟩
    rw [canonical_u32BE bs id r1 h1, canonical_u32BE r1 code r2 h2,
        canonical_lengthPrefixed maxChanTextLen r2 msg r3 h3,
        canonical_lengthPrefixed maxChanTextLen r3 lang t h4]
    simp [encodeSshBytes, List.append_assoc]
  have htp : pktType = fxpStatus := UInt8.toNat_inj.mp htag
  rw [htp, canonical_within hcan h]
  cases pkt with
  | status id code msg lang => simp [encodeSftpBody, List.append_assoc]
  | _ =>
    simp only [within_some, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases mapP_eq_some.mp h with ⟨_, _, hc⟩
    cases hc

private theorem decodeSftpBody_name_canonical
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = fxpName.toNat)
    (h : within rest (do
        let id ← u32BE
        let cnt ← be4
        guardP (decide (cnt ≤ maxNameCount))
        mapP (SftpPacket.name id) (takeEntries cnt)) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  have hcan : Parser.Canonical (do
      let id ← u32BE
      let cnt ← be4
      guardP (decide (cnt ≤ maxNameCount))
      mapP (SftpPacket.name id) (takeEntries cnt))
      (fun | .name id es =>
            fmtBE 4 id.toNat ++ fmtBE 4 es.length ++ encodeEntries es
           | _ => []) := by
    intro bs v t hb
    simp only [parser_bind] at hb
    rcases bindP_eq_some.mp hb with ⟨id, r1, h1, hb1⟩
    rcases bindP_eq_some.mp hb1 with ⟨cnt, r2, h2, hb2⟩
    rcases bindP_eq_some.mp hb2 with ⟨_, r2', hg, hb3⟩
    rcases guardP_eq_some.mp hg with ⟨_, _, hr2'⟩
    subst hr2'
    rcases mapP_eq_some.mp hb3 with ⟨es, h3, rfl⟩
    have hlen : es.length = cnt := (takeEntries_wf h3).1
    rw [canonical_u32BE bs id r1 h1, canonical_be4 r1 cnt r2' h2, ← hlen,
        canonical_takeEntries cnt r2' es t h3]
    simp [List.append_assoc]
  have htp : pktType = fxpName := UInt8.toNat_inj.mp htag
  rw [htp, canonical_within hcan h]
  cases pkt with
  | name id es => simp [encodeSftpBody, List.append_assoc]
  | _ =>
    simp only [within_some, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases mapP_eq_some.mp h with ⟨_, _, hc⟩
    cases hc

private theorem decodeSftpBody_attrs_canonical
    {pktType : UInt8} {rest : List UInt8} {pkt : SftpPacket}
    (htag : pktType.toNat = fxpAttrs.toNat)
    (h : within rest (do
        let id ← u32BE
        mapP (SftpPacket.attrs id) takeAttrs) = some pkt) :
    pktType :: rest = encodeSftpBody pkt := by
  have hcan : Parser.Canonical (do
      let id ← u32BE
      mapP (SftpPacket.attrs id) takeAttrs)
      (fun | .attrs id a => fmtBE 4 id.toNat ++ encodeAttrs a
           | _ => []) := by
    intro bs v t hb
    simp only [parser_bind] at hb
    rcases bindP_eq_some.mp hb with ⟨id, r1, h1, hb⟩
    rcases mapP_eq_some.mp hb with ⟨a, h2, rfl⟩
    rw [canonical_u32BE bs id r1 h1, canonical_takeAttrs r1 a t h2]
    simp
  have htp : pktType = fxpAttrs := UInt8.toNat_inj.mp htag
  rw [htp, canonical_within hcan h]
  cases pkt with
  | attrs id a => simp [encodeSftpBody]
  | _ =>
    simp only [within_some, parser_bind] at h
    rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
    rcases mapP_eq_some.mp h with ⟨_, _, hc⟩
    cases hc

/-- Every unframed SFTP v3 body accepted by `decodeSftpBody` equals `encodeSftpBody pkt`. -/
public theorem decodeSftpBody_canonical {b : List UInt8} {pkt : SftpPacket}
    (h : decodeSftpBody b = some pkt) : b = encodeSftpBody pkt := by
  cases b with
  | nil => simp [decodeSftpBody] at h
  | cons pktType rest =>
    simp only [decodeSftpBody] at h
    split at h
    · exact decodeSftpBody_initOrVer_canonical (by simpa [fxpInit] using ‹pktType.toNat = 1›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_initOrVer_canonical (by simpa [fxpVersion] using ‹pktType.toNat = 2›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_openFile_canonical (by simpa [fxpOpen] using ‹pktType.toNat = 3›) h
    · exact decodeSftpBody_idBytes_canonical (by simpa [fxpClose] using ‹pktType.toNat = 4›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_read_canonical (by simpa [fxpRead] using ‹pktType.toNat = 5›) h
    · exact decodeSftpBody_write_canonical (by simpa [fxpWrite] using ‹pktType.toNat = 6›) h
    · exact decodeSftpBody_idBytes_canonical (by simpa [fxpFstat] using ‹pktType.toNat = 8›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_idBytes_canonical (by simpa [fxpOpendir] using ‹pktType.toNat = 11›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_idBytes_canonical (by simpa [fxpReaddir] using ‹pktType.toNat = 12›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_idBytes_canonical (by simpa [fxpRealpath] using ‹pktType.toNat = 16›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_status_canonical (by simpa [fxpStatus] using ‹pktType.toNat = 101›) h
    · exact decodeSftpBody_idBytes_canonical (by simpa [fxpHandle] using ‹pktType.toNat = 102›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_idBytes_canonical (by simpa [fxpData] using ‹pktType.toNat = 103›)
        (fun _ _ => rfl) h
    · exact decodeSftpBody_name_canonical (by simpa [fxpName] using ‹pktType.toNat = 104›) h
    · exact decodeSftpBody_attrs_canonical (by simpa [fxpAttrs] using ‹pktType.toNat = 105›) h
    · simp at h

/-- Every framed SFTP v3 packet accepted by `decodeSftp` equals `encodeSftp pkt`. -/
public theorem decodeSftp_canonical {b : List UInt8} {pkt : SftpPacket}
    (h : decodeSftp b = some pkt) : b = encodeSftp pkt := by
  unfold decodeSftp at h
  cases hw : within b (lengthPrefixed maxSftpPacketLen) with
  | none => simp [hw] at h
  | some body =>
    simp only [hw] at h
    split at h
    · rw [canonical_within (canonical_lengthPrefixed maxSftpPacketLen) hw,
          decodeSftpBody_canonical h]
      rfl
    · simp at h

/-- `decodeSftp` lifted to a whole-input `Parser` is `Parser.Canonical` with respect to
`encodeSftp`. -/
public theorem canonical_decodeSftp :
    Parser.Canonical (fun bs => (decodeSftp bs).map (·, [])) encodeSftp := by
  intro bs pkt tail h
  cases hd : decodeSftp bs with
  | none => simp [hd] at h
  | some pkt' =>
    simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa using decodeSftp_canonical hd

/-- Two byte lists that decode to the same `SftpPacket` are identical. -/
public theorem decodeSftp_unique {b₁ b₂ : List UInt8} {pkt : SftpPacket}
    (h₁ : decodeSftp b₁ = some pkt) (h₂ : decodeSftp b₂ = some pkt) : b₁ = b₂ :=
  canonical_unique canonical_decodeSftp (v := pkt) (by simp [h₁]) (by simp [h₂])

/-- `decodeSftp` rejects trailing bytes appended to a valid SFTP packet. -/
public theorem decodeSftp_no_trailing {b extra : List UInt8} {pkt : SftpPacket}
    (h₁ : decodeSftp b = some pkt) (h₂ : decodeSftp (b ++ extra) = some pkt) : extra = [] :=
  canonical_no_trailing canonical_decodeSftp (b := b) (v := pkt) (by simp [h₁]) (by simp [h₂])

/-- Whether an `SftpPacket` is a client-to-server request. -/
@[expose]
public def SftpPacket.isRequest : SftpPacket → Bool
  | .init _ _ | .openFile _ _ _ _ | .close _ _ | .read _ _ _ _ | .write _ _ _ _
  | .fstat _ _ | .opendir _ _ | .readdir _ _ | .realpath _ _ => true
  | _ => false

/-- Whether an `SftpPacket` is a server-to-client response. -/
@[expose]
public def SftpPacket.isResponse : SftpPacket → Bool
  | .version _ _ | .status _ _ _ _ | .handle _ _ | .data _ _ | .name _ _ | .attrs _ _ => true
  | _ => false

/-- Streaming `Parser` for framed SFTP v3 packets leaving any unread `tail` intact. -/
@[expose]
public def sftpPacketP : Parser SftpPacket := fun bs =>
  match lengthPrefixed maxSftpPacketLen bs with
  | none => none
  | some (body, tail) =>
    if 5 ≤ body.length then
      match decodeSftpBody body with
      | some pkt => some (pkt, tail)
      | none => none
    else none

/-- `sftpPacketP` is `Parser.Canonical` with respect to `encodeSftp`. -/
public theorem canonical_sftpPacketP : Parser.Canonical sftpPacketP encodeSftp := by
  intro bs pkt tail h
  unfold sftpPacketP at h
  cases hlp : lengthPrefixed maxSftpPacketLen bs with
  | none => simp [hlp] at h
  | some p =>
    rcases p with ⟨body, tail'⟩
    simp only [hlp] at h
    split at h
    · cases hd : decodeSftpBody body with
      | none => simp [hd] at h
      | some pkt' =>
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [canonical_lengthPrefixed maxSftpPacketLen bs body tail' hlp,
          decodeSftpBody_canonical hd]
        rfl
    · simp at h

/-- `sftpPacketP` inverts `encodeSftp` on every well-formed packet within `maxSftpPacketLen`. -/
public theorem sftpPacketP_encodeSftp {pkt : SftpPacket} (tail : List UInt8)
    (hw : pkt.WellFormed) (hlen : (encodeSftpBody pkt).length ≤ maxSftpPacketLen) :
    sftpPacketP (encodeSftp pkt ++ tail) = some (pkt, tail) := by
  have hge := length_encodeSftpBody_ge_5 pkt
  unfold sftpPacketP encodeSftp
  rw [lengthPrefixed_fmt maxSftpPacketLen (encodeSftpBody pkt) tail hlen (by
    unfold maxSftpPacketLen at hlen; omega)]
  dsimp only
  rw [ite_eq_left hge, decodeSftpBody_encode pkt hw]

/-- Bundled `WireCodec` for all SFTP v3 packets. -/
public def sftpCodec : Codec.WireCodec SftpPacket where
  WellFormed := fun pkt => pkt.WellFormed ∧ (encodeSftpBody pkt).length ≤ maxSftpPacketLen
  encode := encodeSftp
  parse := sftpPacketP
  canonical := canonical_sftpPacketP
  roundTrip := fun pkt tail hw => sftpPacketP_encodeSftp tail hw.1 hw.2

private def sftpSubCodec (pred : SftpPacket → Bool) : Codec.WireCodec SftpPacket where
  WellFormed := fun pkt =>
    pred pkt = true ∧ pkt.WellFormed ∧ (encodeSftpBody pkt).length ≤ maxSftpPacketLen
  encode := encodeSftp
  parse := fun bs =>
    match sftpPacketP bs with
    | some (pkt, tail) => if pred pkt then some (pkt, tail) else none
    | none => none
  canonical := by
    intro bs pkt tail h
    cases hp : sftpPacketP bs with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨pkt', tail'⟩
      simp only [hp] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact canonical_sftpPacketP bs pkt' tail' hp
      · simp at h
  roundTrip := fun pkt tail hw => by
    simp [sftpPacketP_encodeSftp tail hw.2.1 hw.2.2, hw.1]

/-- Bundled `WireCodec` for SFTP v3 client request packets. -/
public def sftpReqCodec : Codec.WireCodec SftpPacket :=
  sftpSubCodec SftpPacket.isRequest

/-- Bundled `WireCodec` for SFTP v3 server response packets. -/
public def sftpRespCodec : Codec.WireCodec SftpPacket :=
  sftpSubCodec SftpPacket.isResponse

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

@[expose]
public def encodeChanMsg : ChanMsg → List UInt8
  | .openChan ct sc iw maxPkt =>
    [sshMsgChannelOpen] ++ encodeSshBytes ct ++ fmtBE 4 sc.toNat ++ fmtBE 4 iw.toNat ++
      fmtBE 4 maxPkt.toNat
  | .openConfirm rc sc iw maxPkt =>
    [sshMsgChannelOpenConfirm] ++ fmtBE 4 rc.toNat ++ fmtBE 4 sc.toNat ++ fmtBE 4 iw.toNat ++
      fmtBE 4 maxPkt.toNat
  | .openFailure rc rs d l =>
    [sshMsgChannelOpenFailure] ++ fmtBE 4 rc.toNat ++ fmtBE 4 rs.toNat ++ encodeSshBytes d ++
      encodeSshBytes l
  | .windowAdjust rc add => [sshMsgChannelWindowAdjust] ++ fmtBE 4 rc.toNat ++ fmtBE 4 add.toNat
  | .data rc pay => [sshMsgChannelData] ++ fmtBE 4 rc.toNat ++ encodeSshBytes pay
  | .extData rc dt pay =>
    [sshMsgChannelExtData] ++ fmtBE 4 rc.toNat ++ fmtBE 4 dt.toNat ++ encodeSshBytes pay
  | .eof rc => [sshMsgChannelEof] ++ fmtBE 4 rc.toNat
  | .close rc => [sshMsgChannelClose] ++ fmtBE 4 rc.toNat
  | .request rc rt wr sp =>
    [sshMsgChannelRequest] ++ fmtBE 4 rc.toNat ++ encodeSshBytes rt ++ encodeBool wr ++ sp
  | .success rc => [sshMsgChannelSuccess] ++ fmtBE 4 rc.toNat
  | .failure rc => [sshMsgChannelFailure] ++ fmtBE 4 rc.toNat

@[expose]
public def ChanMsg.WellFormed : ChanMsg → Prop
  | .openChan ct _ _ maxPkt =>
    1 ≤ ct.length ∧ ct.length ≤ maxChanTextLen ∧ 0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket
  | .openConfirm _ _ _ maxPkt => 0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket
  | .openFailure _ _ d l => d.length ≤ maxChanTextLen ∧ l.length ≤ maxChanTextLen
  | .windowAdjust _ _ | .eof _ | .close _ | .success _ | .failure _ => True
  | .data _ pay | .extData _ _ pay => pay.length ≤ sshMaxPacket
  | .request _ rt _ sp => 1 ≤ rt.length ∧ rt.length ≤ maxChanTextLen ∧ sp.length ≤ maxChanTextLen

@[expose]
public def takeIdOnly (r : List UInt8) : Option UInt32 :=
  within r u32BE

@[expose]
public def decodeChanMsg : List UInt8 → Option ChanMsg
  | [] => none
  | mt :: rest =>
    match mt.toNat with
    | 90 =>
      within rest do
        let ct ← takeChecked maxChanTextLen nonEmptyB
        let sc ← u32BE
        let iw ← u32BE
        let maxPkt ← u32BE
        guardP (decide (0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket))
        pure (.openChan ct sc iw maxPkt)
    | 91 =>
      within rest do
        let rc ← u32BE
        let sc ← u32BE
        let iw ← u32BE
        let maxPkt ← u32BE
        guardP (decide (0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket))
        pure (.openConfirm rc sc iw maxPkt)
    | 92 =>
      within rest do
        let rc ← u32BE
        let rs ← u32BE
        let d ← lengthPrefixed maxChanTextLen
        mapP (.openFailure rc rs d) (lengthPrefixed maxChanTextLen)
    | 93 =>
      within rest do
        let rc ← u32BE
        mapP (.windowAdjust rc) u32BE
    | 94 =>
      within rest do
        let rc ← u32BE
        mapP (.data rc) (lengthPrefixed sshMaxPacket)
    | 95 =>
      within rest do
        let rc ← u32BE
        let dt ← u32BE
        mapP (.extData rc dt) (lengthPrefixed sshMaxPacket)
    | 96 => (takeIdOnly rest).map .eof
    | 97 => (takeIdOnly rest).map .close
    | 98 =>
      ((do
              let rc ← u32BE
              let rt ← takeChecked maxChanTextLen nonEmptyB
              let wr ← takeBool
              let sp ← Parser.rest
              guardP (decide (sp.length ≤ maxChanTextLen))
              pure (.request rc rt wr sp)) :
            Parser ChanMsg)
          rest |>.map
        (·.1)
    | 99 => (takeIdOnly rest).map .success
    | 100 => (takeIdOnly rest).map .failure
    | _ => none

/-- Round-trip for RFC 4254 channel messages. -/
public theorem decodeChanMsg_encodeChanMsg (msg : ChanMsg) (hw : msg.WellFormed) :
    decodeChanMsg (encodeChanMsg msg) = some msg := by
  cases msg with
  | openChan ct sc iw
    maxPkt =>
    simp only [encodeChanMsg, decodeChanMsg, sshMsgChannelOpen, List.cons_append, List.nil_append,
      List.append_assoc, show (90 : UInt8).toNat = 90 from rfl, within_some, parser_bind,
      parser_pure]
    rw [bindP_some
        (takeChecked_encode ct _ ((nonEmptyB_eq _).mpr hw.1) hw.2.1 (le_pkt hw.2.1 (by decide))),
      bindP_some (u32BE_encode sc _), bindP_some (u32BE_encode iw _),
      bindP_some (by simpa using u32BE_encode maxPkt []), bindP_guard_true (by simp [hw.2.2])]
    rfl
  | openConfirm rc sc iw
    maxPkt =>
    simp only [encodeChanMsg, decodeChanMsg, sshMsgChannelOpenConfirm, List.cons_append,
      List.nil_append, List.append_assoc, show (91 : UInt8).toNat = 91 from rfl, within_some,
      parser_bind, parser_pure]
    rw [bindP_some (u32BE_encode rc _), bindP_some (u32BE_encode sc _),
      bindP_some (u32BE_encode iw _), bindP_some (by simpa using u32BE_encode maxPkt []),
      bindP_guard_true
        (decide_eq_true (show 0 < maxPkt.toNat ∧ maxPkt.toNat ≤ sshMaxPacket from hw))]
    rfl
  | openFailure rc rs d
    l =>
    simp only [encodeChanMsg, decodeChanMsg, sshMsgChannelOpenFailure, List.cons_append,
      List.nil_append, List.append_assoc, show (92 : UInt8).toNat = 92 from rfl, within_some,
      parser_bind]
    rw [bindP_some (u32BE_encode rc _), bindP_some (u32BE_encode rs _),
      bindP_some (lengthPrefixed_encode d _ hw.1 (le_pkt hw.1 (by decide)))]
    dsimp only [mapP]
    rw [show encodeSshBytes l = fmtLengthPrefixed l from rfl,
      lengthPrefixed_encode_nil hw.2 (le_pkt hw.2 (by decide))]
  | windowAdjust rc
    add =>
    simp only [encodeChanMsg, decodeChanMsg, sshMsgChannelWindowAdjust, List.cons_append,
      List.nil_append, show (93 : UInt8).toNat = 93 from rfl, within_some, parser_bind]
    rw [bindP_some (u32BE_encode rc _)]
    dsimp only [mapP]
    rw [show fmtBE 4 add.toNat = fmtBE 4 add.toNat ++ [] by simp, u32BE_encode add []]
  | data rc pay =>
    have h : pay.length ≤ sshMaxPacket := hw
    simp only [encodeChanMsg, decodeChanMsg, sshMsgChannelData, List.cons_append, List.nil_append,
      show (94 : UInt8).toNat = 94 from rfl, within_some, parser_bind]
    rw [bindP_some (u32BE_encode rc _)]
    dsimp only [mapP]
    rw [show encodeSshBytes pay = fmtLengthPrefixed pay from rfl,
      lengthPrefixed_encode_nil h (le_pkt h (by decide))]
  | extData rc dt pay =>
    have h : pay.length ≤ sshMaxPacket := hw
    simp only [encodeChanMsg, decodeChanMsg, sshMsgChannelExtData, List.cons_append,
      List.nil_append, List.append_assoc, show (95 : UInt8).toNat = 95 from rfl, within_some,
      parser_bind]
    rw [bindP_some (u32BE_encode rc _), bindP_some (u32BE_encode dt _)]
    dsimp only [mapP]
    rw [show encodeSshBytes pay = fmtLengthPrefixed pay from rfl,
      lengthPrefixed_encode_nil h (le_pkt h (by decide))]
  | eof rc
  | close rc
  | success rc
  | failure
    rc =>
    simp [encodeChanMsg, decodeChanMsg, takeIdOnly, sshMsgChannelEof, sshMsgChannelClose,
      sshMsgChannelSuccess, sshMsgChannelFailure, within_some]
    exact by simpa using u32BE_encode rc []
  | request rc rt wr
    sp =>
    simp only [encodeChanMsg, decodeChanMsg, sshMsgChannelRequest, List.cons_append,
      List.nil_append, List.append_assoc, show (98 : UInt8).toNat = 98 from rfl, parser_bind,
      parser_pure]
    rw [bindP_some (u32BE_encode rc _),
      bindP_some
        (takeChecked_encode rt _ ((nonEmptyB_eq _).mpr hw.1) hw.2.1 (le_pkt hw.2.1 (by decide))),
      bindP_some (takeBool_encode wr _), bindP_some (rfl : Parser.rest sp = some (sp, [])),
      bindP_guard_true (by simp [hw.2.2])]
    rfl

/-- Bounds safety of RFC 4254 channel message decoding. -/
public theorem decodeChanMsg_wf {b : List UInt8} {msg : ChanMsg} (h : decodeChanMsg b = some msg) :
    msg.WellFormed := by
  cases b with
  | nil => simp [decodeChanMsg] at h
  | cons _ _ =>
    simp only [decodeChanMsg] at h
    split at h
    all_goals
      try (
          rw [Option.map_eq_some_iff] at h
          rcases h with ⟨_, _, rfl⟩
          trivial)
    all_goals try simp only [within_some, parser_bind, parser_seqRight, parser_pure] at h
    · rcases bindP_eq_some.mp h with ⟨_, _, hct, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, hg, h⟩
      obtain ⟨hmaxPkt, _, _⟩ := guardP_eq_some.mp hg
      obtain ⟨heq, _⟩ := pureP_eq_some.mp h
      cases heq
      obtain ⟨h2, h1⟩ := takeChecked_bound hct
      exact ⟨(nonEmptyB_eq _).mp h1, h2, by simpa [decide_eq_true_eq] using hmaxPkt⟩
    · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, hg, h⟩
      obtain ⟨hmaxPkt, _, _⟩ := guardP_eq_some.mp hg
      obtain ⟨heq, _⟩ := pureP_eq_some.mp h
      cases heq
      change 0 < _ ∧ _ ≤ _
      simpa [decide_eq_true_eq] using hmaxPkt
    · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, hd, h⟩
      rcases mapP_eq_some.mp h with ⟨_, hl, heq⟩
      cases heq
      exact ⟨lengthPrefixed_le hd, lengthPrefixed_le hl⟩
    · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases mapP_eq_some.mp h with ⟨_, _, heq⟩
      cases heq
      trivial
    · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases mapP_eq_some.mp h with ⟨_, hp, heq⟩
      cases heq
      exact lengthPrefixed_le hp
    · rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases bindP_eq_some.mp h with ⟨_, _, _, h⟩
      rcases mapP_eq_some.mp h with ⟨_, hp, heq⟩
      cases heq
      exact lengthPrefixed_le hp
    · rw [Option.map_eq_some_iff] at h
      rcases h with ⟨pair, hp, heq⟩
      rcases bindP_eq_some.mp hp with ⟨_, _, _, hp⟩
      rcases bindP_eq_some.mp hp with ⟨_, _, hrt, hp⟩
      rcases bindP_eq_some.mp hp with ⟨_, _, _, hp⟩
      rcases bindP_eq_some.mp hp with ⟨_, _, _, hp⟩
      rcases bindP_eq_some.mp hp with ⟨_, _, hg, hp⟩
      obtain ⟨hsp, _, _⟩ := guardP_eq_some.mp hg
      obtain ⟨hpair, _⟩ := pureP_eq_some.mp hp
      rcases pair with ⟨p1, p2⟩
      cases hpair
      cases heq
      obtain ⟨h2, h1⟩ := takeChecked_bound hrt
      exact ⟨(nonEmptyB_eq _).mp h1, h2, by simpa [decide_eq_true_eq] using hsp⟩
    · contradiction

@[expose]
public def sftpSubsystemRequest (recipChan : UInt32) (wantReply : Bool) : ChanMsg :=
  .request recipChan subsystemTagBytes wantReply (encodeSshBytes sftpNameBytes)

@[expose]
public def decodeSubsystemName : ChanMsg → Option (UInt32 × Bool × List UInt8)
  | .request rc rt wr sp =>
    if rt == subsystemTagBytes then
      (within sp (lengthPrefixed maxChanTextLen)).map fun n => (rc, wr, n)
    else none
  | _ => none

public theorem decodeSubsystemName_sftp (recipChan : UInt32) (wantReply : Bool) :
    decodeSubsystemName (sftpSubsystemRequest recipChan wantReply) =
      some (recipChan, wantReply, sftpNameBytes) := by
  simp [sftpSubsystemRequest, decodeSubsystemName, within_some, encodeSshBytes,
    lengthPrefixed_encode_nil (maxLen := maxChanTextLen) (x := sftpNameBytes) (by decide)
        (by decide)]

/-! ## Millipede wire codecs, bounded handle table, and channel window state machine -/

private theorem take_reader5_len {α : Type} {d x : Slice α} {lo : Nat}
    (hl : lo + 5 ≤ d.toList.length)
    (ht :
      if lo = 0 ∧ lo + 5 - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + 5 - lo)) :
    x.toList.length = 5 := by
  split at ht
  · rw [ht]
    omega
  · rw [ht, List.length_take, List.length_drop]
    omega

private theorem take5_b1 {α : Type} {d x : Slice α} {lo : Nat} (hdr : Window 0 d.toList.length)
    (hlo : hdr.lo = 0 ∧ hdr.hi = lo + 5 - lo) (h5 : lo + 5 ≤ d.toList.length)
    (ht :
      if lo = 0 ∧ lo + 5 - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + 5 - lo)) :
    0 ≤ hdr.lo ∧ hdr.lo ≤ hdr.hi ∧ hdr.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hx := take_reader5_len h5 ht
  have hi := hdr.inside
  simp only [sizeMax_eq] at hi
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem take5_b2 {α : Type} {d x : Slice α} {lo : Nat} {w : Window 0 x.toList.length}
    (hdr : Window 0 d.toList.length) (b : Window w.lo w.hi)
    (hlo : hdr.lo = 0 ∧ hdr.hi = lo + 5 - lo) (hw : w.lo = hdr.lo ∧ w.hi = hdr.hi)
    (h5 : lo + 5 ≤ d.toList.length) :
    0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ d.toList.length ∧ d.toList.length ≤ 4294967295 := by
  have hb := b.inside
  have hd := d.bounded
  simp only [sizeMax_eq] at hd
  exact ⟨by omega, by omega, by omega, hd⟩

private theorem take5_b3 {α : Type} {d x1 x2 : Slice α} {lo : Nat} (w : Window 0 d.toList.length)
    {w1 : Window 0 x1.toList.length} {b1 : Window w1.lo w1.hi} (hdr : Window 0 d.toList.length)
    (hlo : hdr.lo = 0 ∧ hdr.hi = lo + 5 - lo) (hw1 : w1.lo = hdr.lo ∧ w1.hi = hdr.hi)
    (hw : w.lo = b1.lo ∧ w.hi = b1.hi) (h5 : lo + 5 ≤ d.toList.length)
    (ht2 :
      if lo = 0 ∧ lo + 5 - lo = d.toList.length then x2.toList = d.toList
      else x2.toList = (d.toList.drop lo).take (lo + 5 - lo)) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x2.toList.length ∧ x2.toList.length ≤ 4294967295 := by
  have hx := take_reader5_len h5 ht2
  have hb := b1.inside
  have hd := x2.bounded
  simp only [sizeMax_eq] at hd
  exact ⟨by omega, by omega, by omega, hd⟩

private theorem take5_b4 {α : Type} {d x1 x2 : Slice α} {lo : Nat} {w2 : Window 0 x2.toList.length}
    (b2 : Window w2.lo w2.hi) {w : Window 0 d.toList.length} {w1 : Window 0 x1.toList.length}
    {b1 : Window w1.lo w1.hi} (hdr : Window 0 d.toList.length)
    (hlo : hdr.lo = 0 ∧ hdr.hi = lo + 5 - lo) (hw1 : w1.lo = hdr.lo ∧ w1.hi = hdr.hi)
    (hw : w.lo = b1.lo ∧ w.hi = b1.hi) (hw2 : w2.lo = w.lo ∧ w2.hi = w.hi)
    (h5 : lo + 5 ≤ d.toList.length) :
    0 ≤ b2.lo ∧ b2.lo ≤ b2.hi ∧ b2.hi ≤ d.toList.length ∧ d.toList.length ≤ 4294967295 := by
  have hb1 := b1.inside
  have hb2 := b2.inside
  have hd := d.bounded
  simp only [sizeMax_eq] at hd
  exact ⟨by omega, by omega, by omega, hd⟩

private theorem of_decide_lt {a b : Nat} {d : Decidable (a < b)} (h : @decide (a < b) d = true) :
    a < b := by
  by_cases hlt : a < b
  · exact hlt
  · simp [hlt] at h

private theorem of_not_decide_lt {a b : Nat} {d : Decidable (a < b)}
    (h : ¬@decide (a < b) d = true) : b ≤ a := by
  by_cases hlt : a < b
  · simp [hlt] at h
  · exact Nat.le_of_not_lt hlt

private theorem take_reader5_slice_eq {α : Type} {d x1 x2 : Slice α} {lo : Nat}
    (h1 :
      if lo = 0 ∧ lo + 5 - lo = d.toList.length then x1.toList = d.toList
      else x1.toList = (d.toList.drop lo).take (lo + 5 - lo))
    (h2 :
      if lo = 0 ∧ lo + 5 - lo = d.toList.length then x2.toList = d.toList
      else x2.toList = (d.toList.drop lo).take (lo + 5 - lo)) :
    x2.toList = x1.toList := by split at h1 <;> split at h2 <;> simp_all

public mp def putU32 (w : &mut StickyWriter UInt8) (v : UInt32) ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ fmtBE 4 v) ∧
    (w.ok → w.pos + 4 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 4) ∧ w'.end = w.end :
  Unit := do
  stickyBE4 (&mut w) v.toUInt64

mp prove putU32 by
  mp_vcgen
  all_goals have := UInt32.toNat_lt v
  all_goals
    simp_all [putU32.Pre, putU32.Post, stickyBE4.Pre, stickyBE4.Post, Window.pos, Window.end]
  all_goals try omega
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

public mp def putU64 (w : &mut StickyWriter UInt8) (v : UInt64) ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ fmtBE 8 v) ∧
    (w.ok → w.pos + 8 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 8) ∧ w'.end = w.end :
  Unit := do
  stickyBE8 (&mut w) v

mp prove putU64 by
  mp_vcgen
  all_goals
    simp_all [putU64.Pre, putU64.Post, stickyBE8.Pre, stickyBE8.Post, Window.pos, Window.end]
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

public mp def putSliceBounded (w : &mut StickyWriter UInt8) (src : &mut Reader UInt8) ensures
  (result = ok () →
      src.len ≤ maxSftpPacketLen ∧
        (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ src.bytes) ∧
        (w.ok → w.pos + src.len ≤ w.end → w'.ok ∧ w'.pos = w.pos + src.len) ∧
        w'.end = w.end ∧ src'.bytes = []) ∧
    (result = err () →
      maxSftpPacketLen < src.len ∧
        w'.ok = w.ok ∧
        w'.bytes = w.bytes ∧ w'.pos = w.pos ∧ w'.end = w.end ∧ src'.bytes = src.bytes) :
  Result Unit Unit := do
  if src.len > maxSftpPacketLen then
    return err ()
  stickyReader (&mut w) (&mut src) maxSftpPacketLen
  return ok ()

mp prove putSliceBounded by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        mp_norm
        simp_all [putSliceBounded.Pre, putSliceBounded.Post, stickyReader.Pre, stickyReader.Post,
          Window.pos, Window.end, Window.len, Window.start_lo, Window.start_hi, Slice.len])
  all_goals try omega
  all_goals grind only [Window.inside, Slice.bounded, Vector.length_toList]

public mp def putSshBytes (w : &mut StickyWriter UInt8) (src : &mut Reader UInt8) ensures
  (result = ok () →
      src.len ≤ maxSftpPacketLen ∧
        (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ fmtLengthPrefixed src.bytes) ∧
        (w.ok → w.pos + 4 + src.len ≤ w.end → w'.ok ∧ w'.pos = w.pos + 4 + src.len) ∧
        w'.end = w.end ∧ src'.bytes = []) ∧
    (result = err () →
      maxSftpPacketLen < src.len ∧
        w'.ok = w.ok ∧
        w'.bytes = w.bytes ∧ w'.pos = w.pos ∧ w'.end = w.end ∧ src'.bytes = src.bytes) :
  Result Unit Unit := do
  if src.len > maxSftpPacketLen then
    return err ()
  let s := src.takeSlice src.len
  stickyLengthPrefixed (&mut w) s
  return ok ()

mp prove putSshBytes by
  mp_vcgen
  all_goals
    simp only [putSshBytes.Pre, putSshBytes.Post, stickyLengthPrefixed.Pre,
      stickyLengthPrefixed.Post, Window.pos, Window.end, Window.len, Window.start_lo,
      Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
      Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
      | exact slice_len_eq_pair (by assumption)
      | exact slice_len_eq_vec _ (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | ( have := src.inside
          simp only [sizeMax_eq] at this
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | ( have := src.inside
          simp only [sizeMax_eq] at this
          exact ⟨by omega, by omega⟩)
      | ( exfalso
          have := src.inside
          simp only [sizeMax_eq] at this
          omega)
  case post.then =>
    have hgt : maxSftpPacketLen < src.hi - src.lo := of_decide_lt h_then
    refine ⟨fun h => (nomatch h), fun _ => ?_⟩
    exact ⟨hgt, trivial, trivial, trivial, trivial, rfl⟩
  case post.else =>
    have hle : src.hi - src.lo ≤ maxSftpPacketLen := of_not_decide_lt h_else
    simp only [Nat.add_sub_cancel_left] at *
    have hsub := slice_sub_eq_rest_simp src_data _ src (by assumption)
    have hlen : (Window.rest src_data src).length = src.hi - src.lo :=
      Window.rest_length_of_slice src_data src
    rw [hsub] at h_stickyLengthPrefixed
    obtain ⟨hbOk, hbRoom, hbEnd⟩ := h_stickyLengthPrefixed
    refine ⟨fun _ => ⟨hle, fun hok => ?_, fun hok hroom => ?_, by omega, ?_⟩, fun h => (nomatch h)⟩
    · obtain ⟨hok0, hw⟩ := hbOk hok
      refine ⟨hok0, ?_⟩
      cases w
      cases src
      simp_all
    · obtain ⟨hok', hp'⟩ :=
        hbRoom hok
          (by
            rw [hlen]
            omega)
      exact
        ⟨hok', by
          rw [hlen] at hp'
          omega⟩
    · exact Window.rest_empty src_data _ (by omega)

/-- Parsed header of a framed SFTP v3 packet (`uint32 length`, `byte type`, `uint32 reqId`). -/
public structure SftpHdr where
  length : UInt32
  pktType : UInt8
  reqId : UInt32
  deriving Data

public mp def putSftpHdr (w : &mut StickyWriter UInt8) (pktType : UInt8)
  (reqId bodyPayLen : UInt32) ensures
  (result = ok () →
      bodyPayLen ≤ 65531 ∧
        (w'.ok →
          w.ok ∧
            w'.bytes =
              w.bytes ++ fmtBE 4 (5 + bodyPayLen) ++ [UInt8.ofNat pktType] ++ fmtBE 4 reqId) ∧
        (w.ok → w.pos + 9 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 9) ∧ w'.end = w.end) ∧
    (result = err () →
      65531 < bodyPayLen ∧ w'.ok = w.ok ∧ w'.bytes = w.bytes ∧ w'.pos = w.pos ∧ w'.end = w.end) :
  Result Unit Unit := do
  if bodyPayLen > 65531 then
    return err ()
  stickyBE4 (&mut w) (5 + bodyPayLen).toUInt64
  w.put pktType
  stickyBE4 (&mut w) reqId.toUInt64
  return ok ()

mp prove putSftpHdr by
  mp_vcgen
  all_goals
    simp only [putSftpHdr.Pre, putSftpHdr.Post, stickyBE4.Pre, stickyBE4.Post, Writer.stickyPut.Pre,
      Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.sub_zero, and_self, ↓reduceIte, Scalar.toNat, Scalar.bound, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_bounds_of_vec_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
      | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | exact window_sub_bounds_of_vec_eq _ _ _ (by assumption)
      | exact slice_len_eq_pair (by assumption)
      | exact slice_len_eq_vec _ (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | ( exfalso
          omega)
      | ( have := UInt32.toNat_lt bodyPayLen
          have := UInt32.toNat_lt reqId
          exact Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (by decide))
  case
    post.then =>
    have hgt : 65531 < bodyPayLen.toNat := by
      simp only [UInt32.lt_iff_toNat_lt, show (65531 : UInt32).toNat = 65531 from rfl] at h_then
      exact of_decide_lt h_then
    exact ⟨fun h => (nomatch h), fun _ => ⟨hgt, trivial⟩⟩
  case
    post.else =>
    have hle : bodyPayLen.toNat ≤ 65531 := by
      simp only [UInt32.lt_iff_toNat_lt, show (65531 : UInt32).toNat = 65531 from rfl] at h_else
      exact of_not_decide_lt h_else
    have h1 := h_stickyBE4
    have h2 := stickyPut_bytes h_stickyPut.1
    have h3 := h_stickyBE4_2
    have h5 : (5 + bodyPayLen).toUInt64.toNat = 5 + bodyPayLen.toNat := by
      simp [Nat.mod_eq_of_lt (by omega : 5 + bodyPayLen.toNat < 4294967296)]
    rw [h5] at h1
    have hreq : reqId.toUInt64.toNat = reqId.toNat := by simp [UInt32.toNat_toUInt64]
    rw [hreq] at h3
    refine ⟨fun _ => ⟨hle, fun hok => ?_, fun hok hroom => ?_, by omega⟩, fun h => (nomatch h)⟩
    · obtain ⟨hb2, hw3⟩ := h3.1 hok
      obtain ⟨hb1, hw2⟩ := h2.1 hb2
      obtain ⟨hok0, hw1⟩ := h1.1 hb1
      refine ⟨hok0, ?_⟩
      simp_all only [UInt8.ofNat_toNat, List.append_assoc]
    · obtain ⟨hok1, hp1⟩ := h1.2.1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := h2.2.1 hok1 (by omega)
      obtain ⟨hok3, hp3⟩ := h3.2.1 hok2 (by omega)
      exact ⟨hok3, by omega⟩
  case obligation.else =>
    exfalso
    simp only [UInt32.lt_iff_toNat_lt, show (65531 : UInt32).toNat = 65531 from rfl] at h_else
    have := of_not_decide_lt h_else
    have : (5 : UInt32).toNat = 5 := rfl
    omega

public mp def atomic takeU32BE (r : &mut Reader UInt8) ensures
  (∀ v, result = ok v → u32BE r.bytes = some (v, r'.bytes)) ∧
    (result = err () → u32BE r.bytes = none) :
  Result Unit UInt32 := do
  let u := try? readBE4 (&mut r)
  return ok u.toUInt32

mp prove takeU32BE by
  mp_vcgen
  all_goals
    simp only [takeU32BE.Pre, takeU32BE.Post, readBE4.Pre, readBE4.Post, u32BE, mapP,
      Window.start_lo, Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte,
      sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
  case post.ok =>
    refine ⟨⟨fun v hv => ?_, fun h => (nomatch h)⟩, fun _ h => (nomatch h)⟩
    injection hv with hv'
    subst hv'
    have hbe := (h_readBE4.1.1 _ h_ok).1
    cases r
    cases w
    cases ‹Window 0 _›
    cases ‹Window _ _›
    simp_all [Window.rest]
  case post.err =>
    refine ⟨⟨fun _ hv => (nomatch hv), fun _ => ?_⟩, fun _ _ => ?_⟩
    · rw [Window.rest_congr (by assumption : _ = r_data.toList) (by simp_all : _ = r.lo)
          (by simp_all : _ = r.hi)] at h_readBE4
      simp [h_readBE4.1.2 h_err]
    · have hs := h_readBE4.2 () h_err
      cases w
      cases r
      simp_all [Window.start]
  case obligation.ok =>
    exfalso
    have := (h_readBE4.1.1 _ h_ok).2
    rw [UInt64.lt_iff_toNat_lt] at this
    have := show (2 ^ 32 : UInt64).toNat = 2 ^ 32 by decide
    omega

public mp def atomic takeU64BE (r : &mut Reader UInt8) ensures
  (∀ v, result = ok v → u64BE r.bytes = some (v, r'.bytes)) ∧
    (result = err () → u64BE r.bytes = none) :
  Result Unit UInt64 := do
  return readBE8 (&mut r)

mp prove takeU64BE by
  mp_vcgen
  all_goals simp_all [takeU64BE.Pre, readBE8.Pre, readBE8.Post, u64BE, mapP]
  all_goals grind only [Window.inside, Slice.bounded]

private theorem parse_hdr_post (r_data : Slice UInt8) (r : Window 0 r_data.len) {x_r : Slice UInt8}
    {w_r : Window 0 x_r.len} {b_r : Window w_r.lo w_r.hi} {hdrData hdrData2 : Slice UInt8}
    {w2 : Window 0 hdrData.len} {b1 : Window w2.lo w2.hi} {w2' : Window 0 hdrData2.len}
    {b2 : Window w2'.lo w2'.hi} {lo' hi' : Nat} (rem : Window lo' hi') {len64 rid64 : UInt64}
    {pt : UInt8}
    (hlen64 : be4 (Window.rest x_r w_r) = some (len64.toNat, Window.rest x_r b_r) ∧ len64 < 2 ^ 32)
    (hxr : x_r.toList = r_data.toList) (hwr : w_r.lo = r.lo ∧ w_r.hi = r.hi) (h5 : 5 ≤ len64.toNat)
    (hmax : len64.toNat ≤ maxSftpPacketLen) (hlen : len64.toNat ≤ b_r.hi - b_r.lo)
    (htake :
      if b_r.lo = 0 ∧ b_r.lo + 5 - b_r.lo = r_data.toList.length then hdrData.toList = r_data.toList
      else hdrData.toList = (r_data.toList.drop b_r.lo).take (b_r.lo + 5 - b_r.lo))
    (hxd : hdrData2.toList = hdrData.toList) (hw2 : w2.lo = 0 ∧ w2.hi = 5)
    (hw2' : w2'.lo = b1.lo ∧ w2'.hi = b1.hi) (hrem : rem.lo = b_r.lo + 5 ∧ rem.hi = b_r.hi)
    (hu8 : u8 (Window.rest hdrData w2) = some (pt, Window.rest hdrData b1))
    (hrid :
      be4 (Window.rest hdrData2 w2') = some (rid64.toNat, Window.rest hdrData2 b2) ∧
        rid64 < 2 ^ 32) :
    5 ≤ len64.toUInt32.toNat ∧
      len64.toUInt32.toNat ≤ maxSftpPacketLen ∧
      be4 (Window.rest r_data r) = some (len64.toUInt32.toNat, (Window.rest r_data r).drop 4) ∧
      4 + len64.toUInt32.toNat ≤ (Window.rest r_data r).length ∧
      u8 ((Window.rest r_data r).drop 4) = some (pt, (Window.rest r_data r).drop 5) ∧
      u32BE ((Window.rest r_data r).drop 5) = some (rid64.toUInt32, (Window.rest r_data r).drop 9) ∧
      Window.rest r_data rem = (Window.rest r_data r).drop 9 := by
  have hlen64' : be4 (Window.rest r_data r) = some (len64.toNat, Window.rest r_data b_r) := by
    rw [← Window.rest_congr hxr hwr.1 hwr.2, ← Window.rest_congr hxr rfl rfl]
    exact hlen64.1
  have hlen32 : len64.toUInt32.toNat = len64.toNat := by
    have hlt := hlen64.2
    rw [UInt64.lt_iff_toNat_lt, show (2 ^ 32 : UInt64).toNat = 2 ^ 32 by decide] at hlt
    have hmod : len64.toUInt32.toNat = len64.toNat % 2 ^ 32 := rfl
    rw [hmod, Nat.mod_eq_of_lt hlt]
  have ⟨_, _, hdrop1⟩ := (be4_eq_some _ _ _).mp hlen64'
  have hb_hi : b_r.hi ≤ r_data.len := by
    have := r.inside
    have := b_r.inside
    have := hwr.2
    omega
  have hb_len : (Window.rest r_data b_r).length = b_r.hi - b_r.lo := by
    simp only [Window.rest, List.length_take, List.length_drop]
    change min (b_r.hi - b_r.lo) (r_data.toList.length - b_r.lo) = b_r.hi - b_r.lo
    have := b_r.inside
    change b_r.hi ≤ r_data.toList.length at hb_hi
    omega
  have hhdr : hdrData.toList = (Window.rest r_data b_r).take 5 := by
    have htake' : hdrData.toList = (r_data.toList.drop b_r.lo).take 5 :=
      slice_sub_eq_take_simp r_data hdrData b_r.lo 5
        (by
          have := b_r.inside
          change b_r.hi ≤ r_data.toList.length at hb_hi
          omega)
        htake
    rw [htake']
    simp only [Window.rest, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  have hrest_w2 : Window.rest hdrData w2 = (Window.rest r_data b_r).take 5 := by
    have hhdr_len : hdrData.toList.length = 5 := by
      rw [hhdr, List.length_take]
      omega
    have hw2_hi : w2.hi = hdrData.len := by
      change w2.hi = hdrData.toList.length
      omega
    rw [Window.rest_whole hdrData w2 hw2.1 hw2_hi, hhdr]
  have hdrop_rem : Window.rest r_data rem = (Window.rest r_data b_r).drop 5 := by
    simp only [Window.rest, hrem.1, hrem.2, List.drop_take, List.drop_drop]
    rw [show b_r.hi - b_r.lo - 5 = b_r.hi - (b_r.lo + 5) by omega]
  rw [hrest_w2] at hu8
  have hcons := (u8_eq_some _ _ _).mp hu8
  have hu8_b :
    u8 (Window.rest r_data b_r) = some (pt, (Window.rest r_data b_r).drop 1) ∧
      Window.rest hdrData b1 = ((Window.rest r_data b_r).drop 1).take 4 := by
    cases hw : Window.rest r_data b_r with
    | nil =>
      simp [hw] at hb_len
      omega
    | cons x xs =>
      rw [hw] at hcons
      simp only [List.take_succ_cons, List.cons.injEq] at hcons
      exact ⟨by simp [u8, hcons.1], hcons.2.symm⟩
  rw [Window.rest_congr hxd hw2'.1 hw2'.2, hu8_b.2] at hrid
  have hbe_b1 :
    be4 ((Window.rest r_data b_r).drop 1) =
      some (rid64.toNat, (Window.rest r_data b_r).drop 5) := by
    rw [be4_eq_some] at hrid ⊢
    rcases hrid.1 with ⟨_, hdec, _⟩
    refine
      ⟨by
        rw [List.length_drop, hb_len]
        omega, ?_, by simp only [List.drop_drop]⟩
    simpa [List.take_take] using hdec
  have hdrop4 : (Window.rest r_data r).drop 4 = Window.rest r_data b_r := hdrop1.symm
  have hdrop5 : (Window.rest r_data r).drop 5 = (Window.rest r_data b_r).drop 1 := by
    rw [← hdrop4, List.drop_drop]
  have hdrop9 : (Window.rest r_data r).drop 9 = (Window.rest r_data b_r).drop 5 := by
    rw [← hdrop4, List.drop_drop]
  have hr_ge : 4 + len64.toNat ≤ (Window.rest r_data r).length := by
    rw [hdrop1, List.length_drop] at hb_len
    omega
  refine ⟨by omega, by omega, ?_, by omega, ?_, ?_, ?_⟩
  · simpa [hlen32, hdrop4] using hlen64'
  · simpa [hdrop4, hdrop5] using hu8_b.1
  · rw [u32BE, mapP, hdrop5, hbe_b1, hdrop9]
    rfl
  · rw [hdrop_rem, hdrop9]

public mp def parseSftpHdr (r : &mut Reader UInt8) ensures
  ∀ hdr,
    result = ok hdr →
      5 ≤ hdr.length.toNat ∧
        hdr.length.toNat ≤ maxSftpPacketLen ∧
        be4 r.bytes = some (hdr.length.toNat, r.bytes.drop 4) ∧
        4 + hdr.length.toNat ≤ r.bytes.length ∧
        u8 (r.bytes.drop 4) = some (hdr.pktType, r.bytes.drop 5) ∧
        u32BE (r.bytes.drop 5) = some (hdr.reqId, r.bytes.drop 9) ∧ r'.bytes = r.bytes.drop 9 :
  Result Unit SftpHdr := do
  let len64 := try? readBE4 (&mut r)
  let len := len64.toUInt32
  if len < 5 then
    return err ()
  if len > maxSftpPacketLen.toUInt32 then
    return err ()
  if r.len < len.toUsize then
    return err ()
  let mut hdr := r.takeReader 5
  let pt := try? readU8 (&mut hdr)
  let rid := try? readBE4 (&mut hdr)
  return ok (SftpHdr.mk len pt rid.toUInt32)

mp prove parseSftpHdr by
  mp_vcgen
  all_goals
    simp only [parseSftpHdr.Pre, parseSftpHdr.Post, readBE4.Pre, readBE4.Post, readU8.Pre,
      readU8.Post, Window.start_lo, Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self,
      ↓reduceIte, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq, UInt32.lt_iff_toNat_lt] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
      | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | (intro _ h; cases h)
      | ( have h5 : (5 : UInt32).toNat = 5 := rfl
          have h65 : (65536 : UInt32).toNat = 65536 := rfl
          try have := of_not_decide_lt h_else
          try have := of_not_decide_lt h_else_2
          try have := of_not_decide_lt h_else_3
          have hlen64 := h_readBE4.1.1 _ h_ok
          have hlt32 := hlen64.2
          rw [UInt64.lt_iff_toNat_lt, show (2 ^ 32 : UInt64).toNat = 2 ^ 32 by decide] at hlt32
          have hmod : ∀ v : UInt64, v.toNat < 2 ^ 32 → v.toUInt32.toNat = v.toNat := fun v hv => by
            have hm : v.toUInt32.toNat = v.toNat % 2 ^ 32 := rfl
            rw [hm, Nat.mod_eq_of_lt hv]
          have _ := hmod _ hlt32
          have hri := r.inside
          simp only [sizeMax_eq] at hri
          have hwi := (by assumption : Window r.lo r.hi).inside
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | ( exfalso
          have h5 : (5 : UInt32).toNat = 5 := rfl
          have h65 : (65536 : UInt32).toNat = 65536 := rfl
          try have := of_not_decide_lt h_else
          try have := of_not_decide_lt h_else_2
          try have := of_not_decide_lt h_else_3
          have hri := r.inside; simp only [sizeMax_eq] at hri
          first
          | ( have hrid := (h_readBE4_2.1.1 _ h_ok_3).2
              rw [UInt64.lt_iff_toNat_lt, show (2 ^ 32 : UInt64).toNat = 2 ^ 32 by decide] at hrid
              omega)
          | ( have hlen64 := h_readBE4.1.1 _ h_ok
              have hlt32 := hlen64.2
              rw [UInt64.lt_iff_toNat_lt, show (2 ^ 32 : UInt64).toNat = 2 ^ 32 by decide] at hlt32
              have hmod : ∀ v : UInt64, v.toNat < 2 ^ 32 → v.toUInt32.toNat = v.toNat := fun v hv =>
                by
                have hm : v.toUInt32.toNat = v.toNat % 2 ^ 32 := rfl
                rw [hm, Nat.mod_eq_of_lt hv]
              have _ := hmod _ hlt32
              have hwi := (by assumption : Window r.lo r.hi).inside
              omega))
  all_goals
    try (
        have hri := r.inside; simp only [sizeMax_eq] at hri
        have _ := (by assumption : Window r.lo r.hi).inside
        exact ⟨by omega, by omega⟩)
  all_goals
    try
      first
      | exact take5_b1 _ (by assumption) (by omega) (by assumption)
      | exact take5_b2 _ _ (by assumption) (by assumption) (by omega)
      |
        exact
          take5_b3 _ _ (by assumption) (by assumption) (by assumption) (by omega) (by assumption)
      |
        exact
          take5_b4 _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
  case post.ok.else.else.else.ok.ok.refl =>
    have h5 : (5 : UInt32).toNat = 5 := rfl
    have h65 : (65536 : UInt32).toNat = 65536 := rfl
    have := of_not_decide_lt h_else
    have := of_not_decide_lt h_else_2
    have := of_not_decide_lt h_else_3
    have hlen64 := h_readBE4.1.1 _ h_ok
    have hlt32 := hlen64.2
    rw [UInt64.lt_iff_toNat_lt, show (2 ^ 32 : UInt64).toNat = 2 ^ 32 by decide] at hlt32
    have hmod : ∀ v : UInt64, v.toNat < 2 ^ 32 → v.toUInt32.toNat = v.toNat := fun v hv => by
      have hm : v.toUInt32.toNat = v.toNat % 2 ^ 32 := rfl
      rw [hm, Nat.mod_eq_of_lt hv]
    have _ := hmod _ hlt32
    have hri := r.inside; simp only [sizeMax_eq] at hri
    have hwi := (by assumption : Window r.lo r.hi).inside
    have hu8 := h_readU8.1.1 _ h_ok_2
    have hrid := h_readBE4_2.1.1 _ h_ok_3
    dsimp only
    refine
      parse_hdr_post r_data r _ hlen64 (by assumption) (by assumption) (by omega)
        (by
          unfold maxSftpPacketLen; omega)
        (by omega) ?_ (take_reader5_slice_eq (by assumption) (by assumption))
        (by exact ⟨by omega, by omega⟩) (by exact ⟨by omega, by omega⟩)
        (by exact ⟨by omega, by omega⟩) hu8 hrid
    simp_all only [Nat.add_sub_cancel_left]

private theorem allInRange_eq_noNulB (bs : List UInt8) :
    bs.all (fun b => decide (UInt8.ofNat 1 ≤ b ∧ b ≤ UInt8.ofNat 255)) = noNulB bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, ih]
    have hb : decide ((1 : UInt8) ≤ b ∧ b ≤ (255 : UInt8)) = !(b == (0 : UInt8)) := by
      by_cases h0 : b = 0
      · subst h0; decide
      · have hne : (b == (0 : UInt8)) = false := beq_false_of_ne h0
        have hne0 : b.toNat ≠ 0 := fun hz => h0 (UInt8.toNat_inj.mp hz)
        have hge : 1 ≤ b.toNat := by omega
        have hle : b.toNat ≤ 255 := Nat.le_of_lt_succ b.toNat_lt
        simp [UInt8.le_iff_toNat_le, hge, hle, hne]
    rw [show UInt8.ofNat 1 = (1 : UInt8) from rfl, show UInt8.ofNat 255 = (255 : UInt8) from rfl,
      hb]
    by_cases h0 : b = 0
    · subst h0; simp [noNulB]
    · have h0' : (0 : UInt8) ≠ b := fun h => h0 h.symm
      simp [noNulB, h0, h0']

public mp def checkPath (r : &mut Reader UInt8) ensures result = validPathB r.bytes ∧ r' = r.start :
  Bool := do
  if r.len < 1 then
    return false
  if r.len > maxPathLen then
    return false
  return allInRange (&mut r) 1 255

mp prove checkPath by
  mp_vcgen
  all_goals
    simp only [checkPath.Pre, checkPath.Post, allInRange.Pre, allInRange.Post, Window.start_lo,
      Window.start_hi, Slice.len, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte,
      Scalar.toNat, id_eq, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
  case obligation =>
    exfalso
    have := r.inside
    omega
  case post.then =>
    have hlt : r.hi - r.lo < 1 := of_decide_lt h_then
    have hlen := Window.rest_length_of_slice r_data r
    refine ⟨?_, trivial⟩
    simp only [validPathB, hlen]
    have h1 : ¬(1 ≤ r.hi - r.lo) := by omega
    simp [h1]
  case post.else.then =>
    have hgt : maxPathLen < r.hi - r.lo := of_decide_lt h_then
    have hlen := Window.rest_length_of_slice r_data r
    refine ⟨?_, trivial⟩
    simp only [validPathB, hlen]
    have hbad : ¬(r.hi - r.lo ≤ maxPathLen) := by omega
    by_cases h1 : 1 ≤ r.hi - r.lo
    · simp [h1, hbad]
    · simp [h1]
  case post.else.else =>
    have hge : 1 ≤ r.hi - r.lo := of_not_decide_lt h_else
    have hle : r.hi - r.lo ≤ maxPathLen := of_not_decide_lt h_else_2
    simp only [show (1 : UInt8).toNat = 1 from rfl, show (255 : UInt8).toNat = 255 from rfl] at *
    have hlen := Window.rest_length_of_slice r_data r
    rw [Window.rest_congr (by assumption : _ = r_data.toList) (by simp_all : _ = r.lo)
        (by simp_all : _ = r.hi)] at h_allInRange
    refine ⟨?_, ?_⟩
    · rw [h_allInRange.1, allInRange_eq_noNulB]
      simp [validPathB, noNulB, hlen, hge, hle]
    · have _ := h_allInRange.2
      cases w
      cases r
      simp_all [Window.start]

/-- Bounded SFTP handle table (`0..maxHandles - 1`) tracking open file/dir slots
and `uint64` offsets. -/
public structure HandleTable where
  active : Arr Bool 16
  isDir : Arr Bool 16
  canRead : Arr Bool 16
  canWrite : Arr Bool 16
  offsets : Arr UInt64 16
  deriving Data

public mp def HandleTable.reset (t : &mut HandleTable) ensures
  (∀ i < maxHandles, t'.active[i]! = false ∧ t'.isDir[i]! = false ∧
    t'.canRead[i]! = false ∧ t'.canWrite[i]! = false ∧ t'.offsets[i]! = 0) : Unit := do
  for i in 0...<16
      invariant pref _ =>
      (∀ j : Nat,
        j < pref.length → t'.active[j]! = false ∧ t'.isDir[j]! = false ∧
          t'.canRead[j]! = false ∧ t'.canWrite[j]! = false ∧ t'.offsets[j]! = 0) do
    t.active[i] := false
    t.isDir[i] := false
    t.canRead[i] := false
    t.canWrite[i] := false
    t.offsets[i] := 0

mp prove HandleTable.reset by
  mp_vcgen
  all_goals (try have := Range.split_usize hsplit)
  all_goals simp_all [HandleTable.reset.Pre, HandleTable.reset.Post, Range.toList]
  all_goals try omega
  all_goals
    try (
        intro j hj
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          Vector.getElem_set, Vector.getElem_set, Vector.getElem_set, Vector.getElem_set,
          Vector.getElem_set]
        by_cases heq : pref.length = j
        · simp [heq]
        · have hpre := hinv j (by omega)
          rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
            getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
            getElem!_pos _ _ (by omega)] at hpre
          simpa [heq] using hpre)

public mp def HandleTable.allocMode (t : &mut HandleTable) (dir : Bool) (rwMode : UInt8)
  (ok : &mut Bool) ensures
  (ok' = true →
    result < maxHandles ∧
      t.active[result]! = false ∧
      t'.active[result]! = true ∧ t'.isDir[result]! = dir ∧
      (rwMode = 1 → t'.canRead[result]! = true ∧ t'.canWrite[result]! = false) ∧
      (rwMode = 2 → t'.canRead[result]! = false ∧ t'.canWrite[result]! = true) ∧
      (rwMode = 3 → t'.canRead[result]! = true ∧ t'.canWrite[result]! = true) ∧
      t'.offsets[result]! = 0) :
  UInt32 := do
  let rd := rwMode != 2
  let wr := rwMode != 1
  let mut found := false
  let mut slot : UInt32 := 0
  for i in 0...<16
      invariant _ _ =>
      (found' = false → t' = t) ∧
        (found' = true →
          slot'.toNat < 16 ∧
            t.active[slot'.toNat]! = false ∧
            t'.active[slot'.toNat]! = true ∧
            t'.isDir[slot'.toNat]! = dir ∧
            t'.canRead[slot'.toNat]! = rd ∧ t'.canWrite[slot'.toNat]! = wr ∧
            t'.offsets[slot'.toNat]! = 0) do
    if !found && !t.active[i] then
      found := true
      slot := i.toUInt32
      t.active[i] := true
      t.isDir[i] := dir
      t.canRead[i] := rd
      t.canWrite[i] := wr
      t.offsets[i] := 0
  ok := found
  return slot

mp prove HandleTable.allocMode by
  mp_vcgen
  all_goals (try have := Range.split_usize hsplit)
  all_goals simp_all [HandleTable.allocMode.Pre, HandleTable.allocMode.Post, Range.toList]
  all_goals try omega
  all_goals
    try (
        have hlt : pref.length < 4294967296 := by omega
        simp only [Nat.mod_eq_of_lt hlt]
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
        simp_all
        omega)
  all_goals
    try (
        intro hok
        have hh := hinv.2 hok
        have _ := hh.1
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at hh
        simp_all
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          (have h' : rwMode = _ := UInt8.ofNat_toNat ▸ congrArg UInt8.ofNat h; rw [h']; decide))
  all_goals
    try (
        have _ := hinv.1
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at hinv
        simp_all)

public mp def HandleTable.alloc (t : &mut HandleTable) (dir : Bool) (ok : &mut Bool) ensures
  (ok' = true →
    result < maxHandles ∧
      t.active[result]! = false ∧
      t'.active[result]! = true ∧ t'.isDir[result]! = dir ∧ t'.offsets[result]! = 0) :
  UInt32 := do
  return HandleTable.allocMode (&mut t) dir 3 (&mut ok)

mp prove HandleTable.alloc by
  mp_vcgen
  all_goals simp_all [HandleTable.alloc.Pre, HandleTable.alloc.Post, HandleTable.allocMode.Pre]
  all_goals try (
    intro hok
    have ha := h_allocMode hok
    simp_all [HandleTable.allocMode.Post])

public mp def HandleTable.close (t : &mut HandleTable) (slot : UInt32) (ok : &mut Bool) ensures
  (ok' = true →
      slot < maxHandles ∧
        t.active[slot]! = true ∧ t'.active[slot]! = false ∧
        t'.canRead[slot]! = false ∧ t'.canWrite[slot]! = false ∧ t'.offsets[slot]! = 0) ∧
    (slot ≥ maxHandles ∨ t.active[slot]! = false → ok' = false ∧ t' = t) :
  Unit := do
  if slot ≥ maxHandles then
    ok := false
    return
  let idx := slot.toUsize
  if !t.active[idx] then
    ok := false
    return
  t.active[idx] := false
  t.canRead[idx] := false
  t.canWrite[idx] := false
  t.offsets[idx] := 0
  ok := true

mp prove HandleTable.close by
  mp_vcgen
  all_goals simp_all [HandleTable.close.Pre, HandleTable.close.Post]
  all_goals
    try (
        have _ := UInt32.toNat_lt slot
        try have _ := (‹slot < 16› : slot.toNat < 16)
        omega)
  all_goals
    try (
        have _ := UInt32.toNat_lt slot
        have hlt : slot < 16 := ‹_›
        have _hltNat : slot.toNat < 16 := hlt
        refine ⟨fun _ => ?_, fun hbad => ?_⟩
        · rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
            getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
          simp_all [Vector.getElem_set]
        · rw [getElem!_pos _ _ (by omega)] at hbad
          simp_all
          omega)
  all_goals
    ( have _ := UInt32.toNat_lt slot
      simp_all
      grind only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le])

public mp def HandleTable.checkIo (t : &mut HandleTable) (slot : UInt32) (offset : UInt64)
  (len : UInt32) (advanceOffset : Bool) (ok : &mut Bool) ensures
  (advanceOffset = false → t' = t) ∧
  (ok' = true →
    slot < maxHandles ∧
      t.active[slot]! = true ∧
      t.isDir[slot]! = false ∧ len ≤ maxIoLen ∧ offset + len ≤ maxU64.toNat) :
  Unit := do
  if slot ≥ maxHandles || len > maxIoLen then
    ok := false
    return
  let idx := slot.toUsize
  if !t.active[idx] || t.isDir[idx] then
    ok := false
    return
  let room : UInt64 := maxU64 - len.toUInt64
  if offset > room then
    ok := false
    return
  if advanceOffset then
    t.offsets[idx] := offset + len.toUInt64
  ok := true

mp prove HandleTable.checkIo by
  mp_vcgen
  all_goals
    simp_all [HandleTable.checkIo.Pre, HandleTable.checkIo.Post, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  all_goals
    try (
        have _ := UInt32.toNat_lt slot
        have _ := UInt32.toNat_lt len
        have _ := UInt64.toNat_lt offset
        omega)
  all_goals
    ( try (refine ⟨fun _ => rfl, fun _hok => ?_⟩)
      try (intro _hok)
      have _ := UInt32.toNat_lt slot
      have _ := UInt32.toNat_lt len
      have _ := UInt64.toNat_lt offset
      rw [UInt64.toNat_sub_of_le _ _ (by omega)] at *
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      simp_all
      omega)

public mp def HandleTable.checkIoMode (t : &mut HandleTable) (slot : UInt32) (offset : UInt64)
  (len : UInt32) (rwMode : UInt8) (advanceOffset : Bool) (ok : &mut Bool) ensures
  (ok' = true →
    slot < maxHandles ∧
      t.active[slot]! = true ∧
      t.isDir[slot]! = false ∧
      (rwMode = 1 → t.canRead[slot]! = true) ∧
      (rwMode = 2 → t.canWrite[slot]! = true) ∧
      (rwMode = 3 → t.canRead[slot]! = true ∧ t.canWrite[slot]! = true) ∧
      len ≤ maxIoLen ∧ offset + len ≤ maxU64.toNat) :
  Unit := do
  HandleTable.checkIo (&mut t) slot offset len false (&mut ok)
  if !ok then
    return
  let idx := slot.toUsize
  let needRead := rwMode != 2
  let needWrite := rwMode != 1
  if needRead && !t.canRead[idx] then
    ok := false
    return
  if needWrite && !t.canWrite[idx] then
    ok := false
    return
  if advanceOffset then
    t.offsets[idx] := offset + len.toUInt64

mp prove HandleTable.checkIoMode by
  mp_vcgen
  all_goals simp_all [HandleTable.checkIoMode.Pre, HandleTable.checkIoMode.Post, HandleTable.checkIo.Pre]
  all_goals try (intro hok; contradiction)
  all_goals try (
    simp only [HandleTable.checkIo.Post, Bool.not_eq_true', Bool.not_false] at *
    have _ := UInt32.toNat_lt slot
    have hci := h_checkIo.2 (by simp_all)
    have hmu : maxU64.toNat = 2 ^ 64 - 1 := by decide
    simp_all [Scalar.toNat_u64, UInt32.toNat_toUInt64, Scalar.bound_u64]
    omega)
  all_goals (
    try intro _hok
    simp only [HandleTable.checkIo.Post] at *
    have _ := UInt32.toNat_lt slot
    have h_eq := h_checkIo.1 trivial
    have hci := h_checkIo.2 (by simp_all)
    have hlt : slot.toNat < 16 := hci.1
    have hmu : maxU64.toNat = 2 ^ 64 - 1 := by decide
    try rw [h_eq] at *
    repeat rw [getElem!_pos _ _ (by omega)] at *
    simp_all
    try omega)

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

@[expose]
public def Channel.Wf (ch : Channel) : Prop :=
  ch.phase.toNat ≤ 3 ∧ 0 < ch.maxPacket.toNat ∧ ch.maxPacket.toNat ≤ sshMaxPacket

public mp def Channel.openInit (localId initWin maxPkt : UInt32) (ok : &mut Bool) ensures
  (ok' = true →
    Channel.Wf result ∧
      result.phase.toNat = 0 ∧ result.localWin.toNat = initWin ∧ result.remoteWin.toNat = 0) :
  Channel := do
  if maxPkt < 1 || maxPkt > sshMaxPacket then
    ok := false
    return Channel.mk 3 localId 0 0 0 1 true true
  ok := true
  return Channel.mk 0 localId 0 initWin 0 maxPkt false false

mp prove Channel.openInit by
  mp_vcgen
  all_goals
    simp_all [Channel.openInit.Pre, Channel.openInit.Post, Channel.Wf, ← UInt32.toNat_inj,
      UInt32.le_iff_toNat_le]
  all_goals try omega

public mp def Channel.confirmOpen (ch : &mut Channel) (remoteId remoteWin maxPkt : UInt32)
  (ok : &mut Bool) requires Channel.Wf ch ensures
  Channel.Wf ch' ∧
    (ok' = true → ch.phase.toNat = 0 ∧ ch'.phase.toNat = 1 ∧ ch'.remoteWin.toNat = remoteWin) :
  Unit := do
  if ch.phase > 0 || maxPkt < 1 || maxPkt > sshMaxPacket then
    ok := false
    return
  ch.phase := 1
  ch.remoteId := remoteId
  ch.remoteWin := remoteWin
  if maxPkt < ch.maxPacket then
    ch.maxPacket := maxPkt
  ok := true

mp prove Channel.confirmOpen by
  mp_vcgen
  all_goals
    simp_all [Channel.confirmOpen.Pre, Channel.confirmOpen.Post, Channel.Wf, ← UInt8.toNat_inj,
      UInt32.lt_iff_toNat_lt]
  all_goals try omega

public mp def Channel.acceptSftp (ch : &mut Channel) (ok : &mut Bool) requires Channel.Wf ch ensures
  Channel.Wf ch' ∧ (ok' = true → ch.phase.toNat = 1 ∧ ch'.phase.toNat = 2) : Unit := do
  if ch.phase < 1 || ch.phase > 1 then
    ok := false
    return
  ch.phase := 2
  ok := true

mp prove Channel.acceptSftp by
  mp_vcgen
  all_goals
    simp_all [Channel.acceptSftp.Pre, Channel.acceptSftp.Post, Channel.Wf, ← UInt8.toNat_inj,
      UInt8.le_iff_toNat_le]
  all_goals try omega

public mp def Channel.consume (ch : &mut Channel) (isLocal : Bool) (bytes : UInt32)
  (ok : &mut Bool) requires Channel.Wf ch ensures
  Channel.Wf ch' ∧
    (ok' = true →
      1 ≤ ch.phase.toNat ∧
        ch.phase.toNat ≤ 2 ∧
        bytes ≤ ch.maxPacket.toNat ∧
        (isLocal = true →
          !ch.eofRemote ∧
            bytes ≤ ch.localWin.toNat ∧
            ch'.localWin.toNat = ch.localWin.toNat - bytes ∧ ch'.remoteWin = ch.remoteWin) ∧
        (isLocal = false →
          !ch.eofLocal ∧
            bytes ≤ ch.remoteWin.toNat ∧
            ch'.remoteWin.toNat = ch.remoteWin.toNat - bytes ∧ ch'.localWin = ch.localWin)) :
  Unit := do
  let eof := if isLocal then ch.eofRemote else ch.eofLocal
  let win := if isLocal then ch.localWin else ch.remoteWin
  if ch.phase < 1 || ch.phase > 2 || eof || bytes > ch.maxPacket || bytes > win then
    ok := false
    return
  if isLocal then
    ch.localWin := ch.localWin - bytes
  else
    ch.remoteWin := ch.remoteWin - bytes
  ok := true

mp prove Channel.consume by
  mp_vcgen
  all_goals
    simp_all [Channel.consume.Pre, Channel.consume.Post, Channel.Wf, ← UInt8.toNat_inj,
      UInt8.le_iff_toNat_le, UInt32.le_iff_toNat_le]
  all_goals
    ( have _ := UInt32.toNat_lt bytes
      have _ := UInt32.toNat_lt ch.localWin
      have _ := UInt32.toNat_lt ch.remoteWin
      try rw [UInt32.toNat_sub_of_le _ _ (by omega)])
  all_goals omega

public mp def Channel.adjust (ch : &mut Channel) (isLocal : Bool) (add : UInt32)
  (ok : &mut Bool) requires Channel.Wf ch ensures
  Channel.Wf ch' ∧
    (ok' = true →
      1 ≤ ch.phase.toNat ∧
        ch.phase.toNat ≤ 2 ∧
        (isLocal = true →
          ch.localWin.toNat + add ≤ sshMaxWindow ∧
            ch'.localWin.toNat = ch.localWin.toNat + add ∧ ch'.remoteWin = ch.remoteWin) ∧
        (isLocal = false →
          ch.remoteWin.toNat + add ≤ sshMaxWindow ∧
            ch'.remoteWin.toNat = ch.remoteWin.toNat + add ∧ ch'.localWin = ch.localWin)) :
  Unit := do
  let win := if isLocal then ch.localWin else ch.remoteWin
  if ch.phase < 1 || ch.phase > 2 || add > (4294967295 : UInt32) - win then
    ok := false
    return
  if isLocal then
    ch.localWin := ch.localWin + add
  else
    ch.remoteWin := ch.remoteWin + add
  ok := true

mp prove Channel.adjust by
  mp_vcgen
  all_goals
    simp_all [Channel.adjust.Pre, Channel.adjust.Post, Channel.Wf, ← UInt8.toNat_inj,
      UInt8.le_iff_toNat_le, UInt32.le_iff_toNat_le]
  all_goals
    ( have _ := UInt32.toNat_lt ch.localWin
      have _ := UInt32.toNat_lt ch.remoteWin
      have _ := UInt32.toNat_lt add
      try rw [UInt32.toNat_sub_of_le _ _ (by omega)] at *)
  all_goals
    ( try rw [Nat.mod_eq_of_lt (by omega : ch.localWin.toNat + add.toNat < 4294967296)]
      try rw [Nat.mod_eq_of_lt (by omega : ch.remoteWin.toNat + add.toNat < 4294967296)])
  all_goals omega

public mp def Channel.closeChan (ch : &mut Channel) requires Channel.Wf ch ensures
  Channel.Wf ch' ∧ ch'.phase.toNat = 3 ∧ ch'.eofLocal = true ∧ ch'.eofRemote = true : Unit := do
  ch.phase := 3
  ch.eofLocal := true
  ch.eofRemote := true

mp prove Channel.closeChan by
  mp_vcgen
  all_goals simp_all [Channel.closeChan.Pre, Channel.closeChan.Post, Channel.Wf]
  all_goals try omega

/-! ## Proved SFTP path jail -/

/-- Split a byte list on `'/'` (47) into path components. -/
@[expose] public def splitSlash : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs =>
    match splitSlash bs with
    | [] => if b == 47 then [[], []] else [[b]]
    | cur :: rest => if b == 47 then [] :: cur :: rest else (b :: cur) :: rest

/-- A relative SFTP path is jailed inside `root` when both are non-empty, NUL-free, `rel` does
not start with `'/'`, `rel` has no `".."` component, and `root ++ "/" ++ rel` fits in 255 bytes. -/
@[expose] public def JailedPathOk (root rel : List UInt8) : Prop :=
  1 ≤ root.length ∧
  1 ≤ rel.length ∧
  (0 : UInt8) ∉ root ∧
  (0 : UInt8) ∉ rel ∧
  rel.head? ≠ some 47 ∧
  [46, 46] ∉ splitSlash rel ∧
  root.length + 1 + rel.length ≤ 255

/-- Pure path join `root ++ "/" ++ rel`. -/
@[expose] public def resolveJailedPathPure (root rel : List UInt8) : List UInt8 :=
  root ++ [47] ++ rel

/-- Every valid jailed path resolves strictly inside `root` with length ≤ 255 and no NUL bytes. -/
public theorem jailedPath_confined {root rel : List UInt8} (h : JailedPathOk root rel) :
    (resolveJailedPathPure root rel).take (root.length + 1) = root ++ [47] ∧
    root.length + 1 < (resolveJailedPathPure root rel).length ∧
    (resolveJailedPathPure root rel).length ≤ 255 ∧
    (0 : UInt8) ∉ resolveJailedPathPure root rel ∧
    [46, 46] ∉ splitSlash rel := by
  rcases h with ⟨_hroot1, hrel1, hnulRoot, hnulRel, _hhead, hnoDotDot, hlen⟩
  refine ⟨?_, ?_, ?_, ?_, hnoDotDot⟩
  · simp only [resolveJailedPathPure]
    rw [show root ++ [47] ++ rel = (root ++ [47]) ++ rel by simp,
      show root.length + 1 = (root ++ [47]).length by simp]
    exact List.take_left
  · simp [resolveJailedPathPure, List.length_append]; omega
  · simp [resolveJailedPathPure, List.length_append]; omega
  · simp only [resolveJailedPathPure, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨hnulRoot, by decide⟩, hnulRel⟩

/-- True iff `rel` has a `".."` path component starting at byte index `i`. -/
@[expose] public def isDotDotAt (rel : List UInt8) (i : Nat) : Bool :=
  (i == 0 || rel[i - 1]! == 47) &&
  (i + 1 < rel.length) &&
  (rel[i]! == 46) &&
  (rel[i + 1]! == 46) &&
  (i + 2 == rel.length || rel[i + 2]! == 47)

private theorem splitSlash_ne_nil (bs : List UInt8) : splitSlash bs ≠ [] := by
  induction bs with
  | nil => simp [splitSlash]
  | cons b bs ih =>
    simp only [splitSlash]
    cases h : splitSlash bs with
    | nil => exact absurd h ih
    | cons c r => by_cases hb : b == 47 <;> simp [hb]

private theorem splitSlash_head_empty (cs : List UInt8) (rest : List (List UInt8))
    (h : splitSlash cs = [] :: rest) : cs = [] ∨ ∃ cs', cs = 47 :: cs' := by
  cases cs with
  | nil => left; rfl
  | cons c cs' =>
    right
    simp only [splitSlash] at h
    cases hsub : splitSlash cs' with
    | nil => exact absurd hsub (splitSlash_ne_nil cs')
    | cons c' r' =>
      rw [hsub] at h
      by_cases hc : c == 47
      · have hc47 : c = 47 := by simpa using hc
        exact ⟨cs', by simp [hc47]⟩
      · simp [hc] at h

private theorem splitSlash_head_dotdot (bs : List UInt8) (rest : List (List UInt8))
    (h : splitSlash bs = [46, 46] :: rest) :
    1 < bs.length ∧ bs[0]! = 46 ∧ bs[1]! = 46 ∧
      (2 = bs.length ∨ bs[2]! = 47) := by
  match bs with
  | [] => simp [splitSlash] at h
  | [a] =>
    simp [splitSlash] at h
    split at h <;> simp at h
  | a :: b :: cs =>
    simp only [splitSlash] at h
    cases hcs : splitSlash cs with
    | nil => exact absurd hcs (splitSlash_ne_nil cs)
    | cons cur rest' =>
      rw [hcs] at h
      by_cases hb : b == 47
      · simp only [hb, ↓reduceIte] at h
        by_cases ha : a == 47 <;> simp_all
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        by_cases ha : a == 47
        · simp_all
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
          rcases h with ⟨hcur, _⟩
          cases cur with
          | nil =>
            simp only [List.cons.injEq, and_true] at hcur
            refine ⟨by simp, by simp [hcur.1], by simp [hcur.2], ?_⟩
            rcases splitSlash_head_empty cs rest' hcs with rfl | ⟨cs', rfl⟩ <;> simp
          | cons c1 cur1 =>
            simp at hcur

private theorem isDotDotAt_cons_succ {b : UInt8} {bs : List UInt8} {i : Nat} (hi : 0 < i) :
    isDotDotAt (b :: bs) (i + 1) = isDotDotAt bs i := by
  cases i with
  | zero => contradiction
  | succ j =>
    simp [isDotDotAt]

private theorem splitSlash_tail_dotdot (bs : List UInt8) (cur : List UInt8)
    (rest : List (List UInt8)) (hbs : splitSlash bs = cur :: rest)
    (hmem : [46, 46] ∈ rest) :
    ∃ i < bs.length, 0 < i ∧ isDotDotAt bs i = true := by
  induction bs generalizing cur rest with
  | nil => simp [splitSlash] at hbs; cases hbs.2 ▸ hmem
  | cons b bs ih =>
    simp only [splitSlash] at hbs
    cases hsub : splitSlash bs with
    | nil => exact absurd hsub (splitSlash_ne_nil bs)
    | cons c r =>
      rw [hsub] at hbs
      by_cases hb : b == 47
      · simp only [hb, ↓reduceIte, List.cons.injEq] at hbs
        rcases hbs with ⟨_, rfl⟩
        simp only [List.mem_cons] at hmem
        have hb47 : b = 47 := by simpa using hb
        subst hb47
        rcases hmem with rfl | hr
        · rcases splitSlash_head_dotdot bs r hsub with ⟨hlen, h0, h1, h2⟩
          refine ⟨1, by simp; omega, by omega, ?_⟩
          simp only [isDotDotAt, Nat.sub_self, List.getElem!_cons_zero, beq_self_eq_true,
            List.length_cons, List.getElem!_cons_succ, h0, h1, Nat.reduceAdd,
            Bool.true_or, Bool.true_and, decide_eq_true_eq]
          rcases h2 with h2 | h2
          · simp [h2, (by omega : 2 < bs.length + 1)]
          · rcases Nat.lt_or_ge 2 bs.length with hlt2 | hge
            · have hne3 : (3 == bs.length + 1) = false := beq_false_of_ne (by omega)
              rw [getElem!_pos bs 2 hlt2] at h2
              simp [hlt2, hne3, h2]
              omega
            · have : bs[2]! = (0 : UInt8) := getElem!_neg _ _ (by omega)
              rw [this] at h2
              exact absurd h2 (by decide)
        · rcases ih c r hsub hr with ⟨i, hi, hpos, hid⟩
          refine ⟨i + 1, by simp; omega, by omega, ?_⟩
          rw [isDotDotAt_cons_succ hpos]
          exact hid
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hbs
        rcases hbs with ⟨_, rfl⟩
        rcases ih c r hsub hmem with ⟨i, hi, hpos, hid⟩
        refine ⟨i + 1, by simp; omega, by omega, ?_⟩
        rw [isDotDotAt_cons_succ hpos]
        exact hid

private theorem splitSlash_mem_dotdot_imp (bs : List UInt8)
    (h : [46, 46] ∈ splitSlash bs) :
    ∃ i < bs.length, isDotDotAt bs i = true := by
  cases hbs : splitSlash bs with
  | nil => rw [hbs] at h; simp at h
  | cons cur rest =>
    rw [hbs] at h
    rcases List.mem_cons.mp h with rfl | hmem
    · rcases splitSlash_head_dotdot bs rest hbs with ⟨hlen, h0, h1, h2⟩
      refine ⟨0, by omega, ?_⟩
      simp only [isDotDotAt, beq_self_eq_true, Bool.true_or, Bool.true_and, hlen,
        decide_eq_true_eq, h0, h1, Nat.zero_add]
      rcases h2 with h2 | h2
      · simp [h2]
      · simp [h2]
    · rcases splitSlash_tail_dotdot bs cur rest hbs hmem with ⟨i, hi, _, hid⟩
      exact ⟨i, hi, hid⟩

/- Check that `s` (`s.len ≤ 255`) contains no NUL byte. -/
public mp def checkNoNul (s : &[UInt8]) requires s.len ≤ 255
    ensures result = true ↔ (0 : UInt8) ∉ s.toList : Bool := do
  let mut okNul := true
  for i in 0...<255
      invariant pref _ => okNul' = true ↔ ∀ j < min pref.length s.len, s[j]! ≠ 0 do
    if i < s.len && s[i] == 0 then
      okNul := false
  return okNul

mp prove checkNoNul by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [checkNoNul.Pre, checkNoNul.Post, Slice.len, Range.toList]
  all_goals try omega
  · exact ⟨pref.length, by omega, by
      rw [getElem!_pos _ _ (by omega)]; exact ‹s.toVector[pref.length] = 0›⟩
  · constructor
    · intro h j hj
      by_cases hjp : j < min pref.length s.toList.length
      · exact h j hjp
      · have : j = pref.length := by omega
        subst this
        rw [getElem!_pos _ _ (by omega)]
        exact ‹¬s.toVector[pref.length] = 0›
    · intro h j hj
      exact h j (by omega)
  all_goals try (
    try simp only [Nat.min_eq_right (by omega : s.toList.length ≤ pref.length + 1)]
    constructor
    · intro h j hj; rw [getElem!_pos _ _ (by omega)]; exact h j (by omega)
    · intro h j hj; have := h j (by omega); rwa [getElem!_pos _ _ (by omega)] at this)
  all_goals try (
    constructor
    · intro h hmem
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨j, hj, h0⟩
      exact h j hj h0
    · intro hnot j hj h0
      exact hnot (h0 ▸ List.getElem_mem hj))

private theorem isDotDotAt_true_elim (rel : Slice UInt8) (i : Nat)
    (h : isDotDotAt rel.toList i = true) :
    (i = 0 ∨ ∃ h1 : i - 1 < rel.toList.length, rel.toVector[i - 1] = 47) ∧
    (i + 1 < rel.toList.length) ∧
    (∃ h2 : i < rel.toList.length, rel.toVector[i] = 46) ∧
    (∃ h3 : i + 1 < rel.toList.length, rel.toVector[i + 1] = 46) ∧
    (i + 2 = rel.toList.length ∨ ∃ h4 : i + 2 < rel.toList.length, rel.toVector[i + 2] = 47) := by
  simp only [isDotDotAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have hlt : i < rel.toList.length := by omega
  have hlt1 : i - 1 < rel.toList.length := by omega
  have hvec : ∀ k (hk : k < rel.toList.length),
      rel.toList[k]! = rel.toVector[k]'(by simpa [Slice.toList_toVector] using hk) := by
    intro k hk
    rw [getElem!_pos rel.toList k hk]
    rfl
  refine ⟨?_, h2, ⟨hlt, ?_⟩, ⟨h2, ?_⟩, ?_⟩
  · rcases h1 with rfl | h1
    · left; rfl
    · right; refine ⟨hlt1, ?_⟩
      rw [← hvec (i - 1) hlt1]; exact h1
  · rw [← hvec i hlt]; exact h3
  · rw [← hvec (i + 1) h2]; exact h4
  · rcases h5 with h5 | h5
    · left; exact h5
    · right
      rcases Nat.lt_or_ge (i + 2) rel.toList.length with hlt2 | hle
      · refine ⟨hlt2, ?_⟩
        rw [← hvec (i + 2) hlt2]; exact h5
      · have hz := getElem!_neg rel.toList (i + 2) (by omega)
        rw [hz] at h5
        exact absurd h5 (by decide)

private theorem isDotDotAt_eq_true_of (rel : Slice UInt8) (i : Nat)
    (h1 : i = 0 ∨ ∃ h : i - 1 < rel.toList.length, rel.toVector[i - 1] = 47)
    (h2 : i + 1 < rel.toList.length)
    (h3 : ∃ h : i < rel.toList.length, rel.toVector[i] = 46)
    (h4 : ∃ h : i + 1 < rel.toList.length, rel.toVector[i + 1] = 46)
    (h5 : i + 2 = rel.toList.length ∨ ∃ h : i + 2 < rel.toList.length, rel.toVector[i + 2] = 47) :
    isDotDotAt rel.toList i = true := by
  have hvec : ∀ k (hk : k < rel.toList.length),
      rel.toList[k]! = rel.toVector[k]'(by simpa [Slice.toList_toVector] using hk) := by
    intro k hk; rw [getElem!_pos rel.toList k hk]; rfl
  simp only [isDotDotAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases h3 with ⟨hi, h3⟩
  rcases h4 with ⟨hi1, h4⟩
  refine ⟨⟨⟨⟨?_, h2⟩, ?_⟩, ?_⟩, ?_⟩
  · rcases h1 with rfl | ⟨hi0, h1⟩
    · left; rfl
    · right; rw [hvec (i - 1) hi0]; exact h1
  · rw [hvec i hi]; exact h3
  · rw [hvec (i + 1) hi1]; exact h4
  · rcases h5 with h5 | ⟨hi2, h5⟩
    · left; exact h5
    · right; rw [hvec (i + 2) hi2]; exact h5

/- Check that `rel` (`rel.len ≤ 255`) contains no `".."` path component. -/
public mp def checkNoDotDot (rel : &[UInt8]) requires rel.len ≤ 255
    ensures result = true ↔ ∀ i < rel.len, isDotDotAt rel.toList i = false : Bool := do
  let mut okDot := true
  for i in 0...<255
      invariant pref _ => okDot' = true ↔ ∀ j < min pref.length rel.len, isDotDotAt rel.toList j = false do
    if i < rel.len then
      let prevSlash := if i == 0 then true else rel[i - 1] == 47
      if prevSlash && i + 1 < rel.len then
        if rel[i] == 46 && rel[i + 1] == 46 then
          let nextSlash := if i + 2 == rel.len then true else rel[i + 2] == 47
          if nextSlash then
            okDot := false
  return okDot

mp prove checkNoDotDot by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp only [checkNoDotDot.Pre, checkNoDotDot.Post, Slice.len, Range.toList,
    Scalar.toNat_usize, Scalar.bound_usize, Nat.sub_zero, Nat.zero_add, List.length_map,
    List.length_range', List.length_append, List.length_cons, List.length_nil,
    decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true, sizeMax_eq] at *
  all_goals try contradiction
  all_goals try (obtain ⟨rfl, _⟩ := ‹i = pref.length ∧ _›)
  all_goals try omega
  all_goals try (rw [Nat.min_eq_right ‹rel.toList.length ≤ 255›] at hinv; exact hinv)
  all_goals
    try (
      rw [Nat.min_eq_right (by omega : rel.toList.length ≤ pref.length + 1)] at *
      rw [hinv]
      constructor <;> intro h j hj <;> exact h j (by omega))
  all_goals try (simp only [Nat.zero_min, Nat.not_lt_zero, false_implies, implies_true, iff_self])
  all_goals
    try (
      constructor
      · intro hf; exact False.elim hf
      · intro h
        have hbad := h pref.length (by omega)
        have hgood := isDotDotAt_eq_true_of rel pref.length
          (by first | left; assumption | right; exact ⟨by omega, by assumption⟩)
          (by omega) ⟨by omega, by assumption⟩ ⟨by omega, by assumption⟩
          (by first | left; assumption | right; exact ⟨by omega, by assumption⟩)
        rw [hbad] at hgood
        exact absurd hgood (by decide))
  all_goals
    try (
      rw [hinv]
      constructor
      · intro h j hj
        by_cases hjp : j < min pref.length rel.toList.length
        · exact h j hjp
        · have hj_eq : j = pref.length := by omega
          subst hj_eq
          cases hval : isDotDotAt rel.toList pref.length
          · rfl
          · exfalso
            rcases isDotDotAt_true_elim rel pref.length hval with ⟨h1, h2, ⟨_, h3⟩, ⟨_, h4⟩, h5⟩
            simp_all
            try omega
      · intro h j hj
        exact h j (by omega))
  all_goals
    try (
      constructor
      · intro hok j hj
        by_cases hjp : j < min pref.length rel.toList.length
        · first
          | exact (‹okDot = true ↔ _›.mp hok) j hjp
          | exact (‹(okDot = true) ↔ _›.mp hok) j hjp
          | exact hok j hjp
        · have hj_eq : j = pref.length := by omega
          subst hj_eq
          simp only [isDotDotAt, Bool.and_eq_false_eq_eq_false_or_eq_false,
            Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, not_lt]
          simp_all [getElem!_pos]
      · intro hforall
        first
        | (intro j hj; exact hforall j (by omega))
        | (have hpref := hforall pref.length (by omega)
           simp only [isDotDotAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
             decide_eq_true_eq] at hpref
           simp_all [getElem!_pos]))

/- Validate `rel` against `root` and write `root ++ "/" ++ rel` into `out`, proving
`JailedPathOk root.toList rel.toList` and that `out` holds `resolveJailedPathPure`. -/
/- Validate `rel` against `root` and write `root ++ "/" ++ rel` into `out`, proving
`JailedPathOk root.toList rel.toList` and that `out` holds `resolveJailedPathPure`. -/
public mp def validateAndJoinJailedPath (root rel : &[UInt8]) (out : &mut Arr UInt8 256)
    ensures
    (∀ n, result = ok n →
      JailedPathOk root.toList rel.toList ∧
      n = root.len + 1 + rel.len ∧
      n ≤ 255 ∧
      out'.toList.take n = resolveJailedPathPure root.toList rel.toList) :
    Result Unit usize := do
  if root.len == 0 || rel.len == 0 || root.len > 255 || rel.len > 255 then
    return err ()
  if root.len + 1 + rel.len > 255 then
    return err ()
  if rel[0] == 47 then
    return err ()
  if !checkNoNul root || !checkNoNul rel || !checkNoDotDot rel then
    return err ()
  let mut w := out.writer
  Codec.writeBytes (&mut w) root
  Codec.writeU8 (&mut w) 47
  Codec.writeBytes (&mut w) rel
  return ok w.pos

mp prove validateAndJoinJailedPath by
  mp_vcgen
  all_goals simp only [validateAndJoinJailedPath.Pre, validateAndJoinJailedPath.Post,
    checkNoNul.Pre, checkNoNul.Post, checkNoDotDot.Pre, checkNoDotDot.Post,
    Codec.writeBytes.Pre, Codec.writeBytes.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Window.pos, Window.end, written,
    Slice.len, Slice.toList_ofVector, Slice.toList_toVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, Nat.sub_zero,
    decide_eq_true_eq, beq_iff_eq, sizeMax_eq, and_self, ↓reduceIte] at *
  all_goals try contradiction
  all_goals try omega
  all_goals try (intro n hn; cases hn)
  all_goals try (change (_ : Nat) ≤ (_ : Nat); simp_all; omega)
  all_goals simp_all
  all_goals try omega
  · have hmem : [46, 46] ∉ splitSlash rel.toList := by
      intro hbad
      rcases splitSlash_mem_dotdot_imp rel.toList hbad with ⟨i, hi, hid⟩
      simp_all
    have hhead : rel.toList.head? ≠ some 47 := by
      cases hrl : rel.toList with
      | nil => simp [hrl] at *
      | cons hd tl =>
        intro hbad
        simp only [List.head?_cons, Option.some.injEq] at hbad
        have h0 : rel.toVector[0] = hd := by
          rw [← Vector.getElem_toList (xs := rel.toVector) (i := 0) (by simp [Slice.toList_toVector, hrl])]
          simp [Slice.toList_toVector, hrl]
        exact ‹¬rel.toVector[0] = 47› (h0.trans hbad)
    have hpos1 : 1 ≤ root.toList.length := by cases h : root.toList <;> simp_all
    have hpos2 : 1 ≤ rel.toList.length := by cases h : rel.toList <;> simp_all
    refine ⟨⟨hpos1, hpos2, by simp_all, by simp_all, hhead, hmem, by omega⟩, ?_⟩
    rcases h_writeBytes with ⟨⟨hwb1, hwb1_lo, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨hwu, hwu_lo, _⟩, _⟩
    rcases h_writeBytes_2 with ⟨⟨hwb2, hwb2_lo, _⟩, _⟩
    simp only [resolveJailedPathPure]
    rw [hwb1_lo] at hwb1
    rw [hwu_lo] at hwu
    rw [hwb2_lo] at hwb2
    rw [hwb2, hwu, hwb1, List.append_assoc]

/-! ## Linux `getdents64` record codec and safety (`B3`) -/

/-- Fixed header length of a `linux_dirent64` record (`d_ino` + `d_off` + `d_reclen` + `d_type`). -/
public abbrev dirent64HeaderLen : Nat :=
  19

/-- Minimum byte length of a `linux_dirent64` record (`dirent64HeaderLen + 1` including NUL). -/
public abbrev dirent64MinRecLen : Nat :=
  20

/-- Pure model of a Linux `linux_dirent64` directory entry (`getdents64`). This is data. -/
public structure Dirent64 where
  /-- inode number (`d_ino`) -/
  ino : UInt64
  /-- filesystem offset to next entry (`d_off`) -/
  off : UInt64
  /-- file type (`d_type`) -/
  dType : UInt8
  /-- entry name bytes without trailing NUL -/
  name : List UInt8
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `Dirent64`: non-empty NUL-free name fitting in a 16-bit `d_reclen`.
This is proof-only evidence. -/
public structure Dirent64.WellFormed (d : Dirent64) : Prop where
  /-- name is non-empty -/
  nameNonEmpty : d.name ≠ []
  /-- name contains no embedded NUL bytes -/
  nameNoNul : (0 : UInt8) ∉ d.name
  /-- total record length fits in `uint16` -/
  recLenFits : dirent64HeaderLen + d.name.length + 1 < 2 ^ 16

/-- Encode a single `Dirent64` record with minimal NUL-terminated `d_reclen`. -/
@[expose]
public def encodeDirent64 (d : Dirent64) : List UInt8 :=
  let reclen := dirent64HeaderLen + d.name.length + 1
  Parser.fmtLE 8 d.ino.toNat ++
    Parser.fmtLE 8 d.off.toNat ++
    Parser.fmtLE 2 reclen ++
    [d.dType] ++
    d.name ++
    [0]

/-- Encode a list of `Dirent64` records. -/
@[expose]
public def encodeDirents64 (ds : List Dirent64) : List UInt8 :=
  ds.flatMap encodeDirent64

/-- Parse one `linux_dirent64` record from `bs`, checking `20 ≤ d_reclen ≤ bs.length`
and NUL termination within the `d_reclen` boundary. -/
@[expose]
public def parseOneDirent64 (bs : List UInt8) : Option (Dirent64 × List UInt8) := do
  let (ino, r1) ← Parser.le8 bs
  let (off, r2) ← Parser.le8 r1
  let (reclen, r3) ← Parser.le2 r2
  let (dType, r4) ← Parser.u8 r3
  if dirent64MinRecLen ≤ reclen ∧ reclen ≤ bs.length then
    let (nameField, rest) ← Parser.take (reclen - dirent64HeaderLen) r4
    let (name, _) ← Parser.splitByte 0 nameField
    if name.isEmpty then none
    else some (⟨UInt64.ofNat ino, UInt64.ofNat off, dType, name⟩, rest)
  else none

/-- Fuel-bounded recursive parser for a `getdents64` buffer. -/
@[expose]
public def parseDirents64Aux : Nat → List UInt8 → Option (List Dirent64)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match parseOneDirent64 bs with
    | some (d, rest) => (parseDirents64Aux fuel rest).map (d :: ·)
    | none => none

/-- Pure specification of `getdents64` buffer parsing (`parseDirents64`). -/
@[expose]
public def parseDirents64 (bs : List UInt8) : Option (List Dirent64) :=
  parseDirents64Aux bs.length bs

private theorem parseOneDirent64_len_lt {bs rest : List UInt8} {d : Dirent64}
    (h : parseOneDirent64 bs = some (d, rest)) : rest.length < bs.length := by
  unfold parseOneDirent64 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨ino, r1⟩, h1, ⟨off, r2⟩, h2, ⟨reclen, r3⟩, h3, ⟨dType, r4⟩, h4, hrest⟩
  split at hrest
  · rename_i hbounds
    simp only [Option.bind_eq_some_iff] at hrest
    rcases hrest with ⟨⟨nameField, rest'⟩, htake, ⟨name, pad⟩, hsplit, hret⟩
    split at hret
    · simp at hret
    · simp only [Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨_, rfl⟩
      have hb1 := canonical_le8 bs ino r1 h1
      have hb2 := canonical_le8 r1 off r2 h2
      have hb3 := canonical_le2 r2 reclen r3 h3
      have hb4 := canonical_u8 r3 dType r4 h4
      have ⟨hle, _, hdrop⟩ := (take_eq_some _ r4 nameField rest').mp htake
      have hlen1 : bs.length = dirent64HeaderLen + r4.length := by
        rw [hb1, hb2, hb3, hb4]
        simp only [fmtLE, fmtU8, encodeLE, List.length_append, List.length_reverse,
          show ∀ w v, (encodeBE w v).length = w from length_fmtBE,
          List.length_cons, List.length_nil]
        unfold dirent64HeaderLen
        omega
      rw [hdrop, List.length_drop]
      unfold dirent64MinRecLen at hbounds
      omega
  · simp at hrest

private theorem splitByte_no_delim (delim : UInt8) :
    ∀ (bs pref rest : List UInt8), splitByte delim bs = some (pref, rest) → delim ∉ pref
  | [], _, _, h => by simp [splitByte] at h
  | b :: bs, pref, rest, h => by
    simp only [splitByte] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro hmem
      cases hmem
    · rename_i hne
      cases hrec : splitByte delim bs with
      | none => simp [hrec] at h
      | some p =>
        rcases p with ⟨p', r'⟩
        simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd (beq_self_eq_true _) hne
        · exact splitByte_no_delim delim bs p' r' hrec hmem'

private theorem parseOneDirent64_wf {bs rest : List UInt8} {d : Dirent64}
    (h : parseOneDirent64 bs = some (d, rest)) :
    d.name ≠ [] ∧ (0 : UInt8) ∉ d.name := by
  unfold parseOneDirent64 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨ino, r1⟩, _, ⟨off, r2⟩, _, ⟨reclen, r3⟩, _, ⟨dType, r4⟩, _, hrest⟩
  split at hrest
  · simp only [Option.bind_eq_some_iff] at hrest
    rcases hrest with ⟨⟨nameField, rest'⟩, _, ⟨name, pad⟩, hsplit, hret⟩
    split at hret
    · simp at hret
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨rfl, rfl⟩
      exact ⟨by simpa [List.isEmpty_iff] using hne,
        splitByte_no_delim 0 nameField name pad hsplit⟩
  · simp at hrest

/-- Every `Dirent64` parsed by `parseDirents64` has a non-empty NUL-free name. -/
public theorem parseDirents64_wf {bs : List UInt8} {ds : List Dirent64}
    (h : parseDirents64 bs = some ds) : ∀ d ∈ ds, d.name ≠ [] ∧ (0 : UInt8) ∉ d.name := by
  unfold parseDirents64 at h
  suffices gen : ∀ fuel bs ds, parseDirents64Aux fuel bs = some ds →
      ∀ d ∈ ds, d.name ≠ [] ∧ (0 : UInt8) ∉ d.name from
    gen bs.length bs ds h
  intro fuel
  induction fuel with
  | zero =>
    intro bs ds haux
    cases bs <;> simp [parseDirents64Aux] at haux
    subst haux; simp
  | succ fuel ih =>
    intro bs ds haux
    cases bs with
    | nil => simp [parseDirents64Aux] at haux; subst haux; simp
    | cons b bs' =>
      simp only [parseDirents64Aux] at haux
      cases h1 : parseOneDirent64 (b :: bs') with
      | none => simp [h1] at haux
      | some p =>
        rcases p with ⟨d, rest⟩
        simp only [h1, Option.map_eq_some_iff] at haux
        rcases haux with ⟨ds', hrest, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact parseOneDirent64_wf h1
        · exact ih rest ds' hrest x hx'

private theorem parseOneDirent64_encode (d : Dirent64) (hw : d.WellFormed) (tail : List UInt8) :
    parseOneDirent64 (encodeDirent64 d ++ tail) = some (d, tail) := by
  have h19 : (encodeDirent64 d ++ tail).length ≥ dirent64HeaderLen + d.name.length + 1 := by
    simp only [encodeDirent64, fmtLE, encodeLE, List.length_append, List.length_reverse,
      show ∀ w v, (encodeBE w v).length = w from length_fmtBE,
      List.length_cons, List.length_nil]
    unfold dirent64HeaderLen
    omega
  unfold parseOneDirent64
  simp only [encodeDirent64, List.append_assoc, Option.bind_eq_bind]
  rw [le8_encode d.ino.toNat d.ino.toNat_lt]
  simp only [Option.bind_some]
  rw [le8_encode d.off.toNat d.off.toNat_lt]
  simp only [Option.bind_some]
  rw [le2_encode (dirent64HeaderLen + d.name.length + 1) hw.recLenFits]
  simp only [Option.bind_some]
  rw [show [d.dType] ++ (d.name ++ ([0] ++ tail)) = d.dType :: (d.name ++ [0] ++ tail) by simp,
      u8_cons]
  simp only [Option.bind_some]
  have hcond : dirent64MinRecLen ≤ dirent64HeaderLen + d.name.length + 1 ∧
      dirent64HeaderLen + d.name.length + 1 ≤ (d.name ++ [0] ++ tail).length + dirent64HeaderLen := by
    simp only [dirent64MinRecLen, dirent64HeaderLen, List.length_append, List.length_cons,
      List.length_nil]
    omega
  simp only [hcond]
  have ht := take_append (d.name ++ [0]).length (d.name ++ [0]) tail rfl
  rw [show dirent64HeaderLen + d.name.length + 1 - dirent64HeaderLen = (d.name ++ [0]).length by
        simp [dirent64HeaderLen]; omega,
      show d.name ++ [0] ++ tail = (d.name ++ [0]) ++ tail by simp, ht]
  simp only [Option.bind_some]
  have hnot : (d.name.all (· != (0 : UInt8))) = true := by
    rw [List.all_eq_true]
    intro b hb
    exact bne_iff_ne.mpr (fun heq => hw.nameNoNul (heq ▸ hb))
  rw [splitByte_append 0 d.name [] hnot]
  have hne : d.name.isEmpty = false := by
    cases hnm : d.name with
    | nil => exact absurd hnm hw.nameNonEmpty
    | cons _ _ => rfl
  simp [UInt64.ofNat_toNat]
  exact ⟨by simp only [dirent64HeaderLen, encodeDirent64, fmtLE, encodeLE, List.length_append,
    List.length_reverse, show ∀ w v, (encodeBE w v).length = w from length_fmtBE,
    List.length_cons, List.length_nil] at *; omega, hw.nameNonEmpty⟩

/-- `parseDirents64` inverts `encodeDirents64` on every list of well-formed `Dirent64` records. -/
public theorem parseDirents64_encodeDirents64 (ds : List Dirent64)
    (hw : ∀ d ∈ ds, d.WellFormed) :
    parseDirents64 (encodeDirents64 ds) = some ds := by
  unfold parseDirents64
  suffices gen : ∀ fuel ds, (encodeDirents64 ds).length ≤ fuel → (∀ d ∈ ds, d.WellFormed) →
      parseDirents64Aux fuel (encodeDirents64 ds) = some ds from
    gen (encodeDirents64 ds).length ds (Nat.le_refl _) hw
  intro fuel
  induction fuel with
  | zero =>
    intro ds hlen _
    cases ds with
    | nil => rfl
    | cons d ds' =>
      simp [encodeDirents64, encodeDirent64, Parser.fmtLE] at hlen
  | succ fuel ih =>
    intro ds hlen hwd
    cases ds with
    | nil => rfl
    | cons d ds' =>
      have h1 := hwd d (by simp)
      have hne : encodeDirent64 d ++ encodeDirents64 ds' ≠ [] := by
        simp [encodeDirent64, fmtLE, encodeLE, encodeBE]
      cases hbytes : encodeDirent64 d ++ encodeDirents64 ds' with
      | nil => exact absurd hbytes hne
      | cons _ _ =>
        have hflat : encodeDirents64 (d :: ds') = encodeDirent64 d ++ encodeDirents64 ds' := rfl
        rw [hflat]
        simp only [parseDirents64Aux]
        rw [hbytes, ← hbytes, parseOneDirent64_encode d h1 (encodeDirents64 ds')]
        have hsub : (encodeDirents64 ds').length ≤ fuel := by
          have hd : 1 ≤ (encodeDirent64 d).length := by
            simp [encodeDirent64, fmtLE, encodeLE,
              show ∀ w v, (encodeBE w v).length = w from length_fmtBE]
            omega
          rw [hflat, List.length_append] at hlen
          omega
        simp [ih ds' hsub (fun x hx => hwd x (by simp [hx]))]

/-! ## SFTP handle modes and FD-tracker model (`B2`) -/

/-- Kind of an open SFTP handle. This is data. -/
public inductive HandleKind where
  | file
  | dir
  deriving DecidableEq, Repr, Data

/-- Open-mode capability of an SFTP handle. This is data. -/
public inductive HandleMode where
  | readOnly
  | writeOnly
  | readWrite
  deriving DecidableEq, Repr, Data

/-- Whether `m` permits reading. -/
@[expose]
public def HandleMode.canRead : HandleMode → Bool
  | .readOnly | .readWrite => true
  | .writeOnly => false

/-- Whether `m` permits writing. -/
@[expose]
public def HandleMode.canWrite : HandleMode → Bool
  | .writeOnly | .readWrite => true
  | .readOnly => false

/-- Derive `HandleMode` from SFTP `SSH_FXF_READ` (1) / `SSH_FXF_WRITE` (2) flags. -/
@[expose]
public def HandleMode.ofPflags (pflags : UInt32) : HandleMode :=
  let r := (pflags &&& 1) != 0
  let w := (pflags &&& 2) != 0
  if r && w then .readWrite else if w then .writeOnly else .readOnly

/-- Proof-only record of an open OS file descriptor tracked by `FdTracker`. -/
public structure OpenFdEntry where
  /-- OS file descriptor number -/
  fd : UInt64
  /-- file or directory handle -/
  kind : HandleKind
  /-- read/write capability -/
  mode : HandleMode
  deriving DecidableEq, Repr

/-- Proof-only tracker of open SFTP file descriptors. -/
public abbrev FdTracker :=
  List OpenFdEntry

/-- Empty `FdTracker`. -/
@[expose]
public def FdTracker.empty : FdTracker :=
  []

/-- Whether `fd` is currently tracked as open. -/
@[expose]
public def FdTracker.hasFd (t : FdTracker) (fd : UInt64) : Bool :=
  t.any (fun e => e.fd == fd)

/-- Open a fresh entry `e` if `e.fd` is not already tracked. -/
@[expose]
public def FdTracker.openFd (t : FdTracker) (e : OpenFdEntry) : Option FdTracker :=
  if t.hasFd e.fd then none else some (e :: t)

/-- Close `fd` by removing all entries with `e.fd = fd`. -/
@[expose]
public def FdTracker.closeFd (t : FdTracker) (fd : UInt64) : FdTracker :=
  t.filter (fun e => e.fd != fd)

/-- Whether `fd` is an open file handle permitting `pread`. -/
@[expose]
public def FdTracker.canRead (t : FdTracker) (fd : UInt64) : Bool :=
  t.any (fun e => e.fd == fd && e.kind == .file && e.mode.canRead)

/-- Whether `fd` is an open file handle permitting `pwrite`. -/
@[expose]
public def FdTracker.canWrite (t : FdTracker) (fd : UInt64) : Bool :=
  t.any (fun e => e.fd == fd && e.kind == .file && e.mode.canWrite)

/-- Whether `fd` is an open directory handle permitting `getdents64`. -/
@[expose]
public def FdTracker.canReaddir (t : FdTracker) (fd : UInt64) : Bool :=
  t.any (fun e => e.fd == fd && e.kind == .dir)

/-- Distinctness invariant: no FD appears twice in `t`. -/
@[expose]
public def FdTracker.Nodup (t : FdTracker) : Prop :=
  (t.map (·.fd)).Nodup

/-- `FdTracker.openFd` preserves `Nodup`. -/
public theorem FdTracker.openFd_nodup {t t' : FdTracker} {e : OpenFdEntry}
    (hnd : t.Nodup) (hop : t.openFd e = some t') : t'.Nodup := by
  unfold FdTracker.openFd at hop
  split at hop
  · simp at hop
  · rename_i hnot
    simp only [Option.some.injEq] at hop
    subst hop
    simp only [FdTracker.Nodup, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => hnot ?_, hnd⟩
    simp only [FdTracker.hasFd, List.any_eq_true, beq_iff_eq]
    rcases List.mem_map.mp hmem with ⟨x, hx, hxfd⟩
    exact ⟨x, hx, hxfd⟩

/-- `FdTracker.closeFd` preserves `Nodup`. -/
public theorem FdTracker.closeFd_nodup {t : FdTracker} (fd : UInt64)
    (hnd : t.Nodup) : (t.closeFd fd).Nodup := by
  unfold FdTracker.closeFd FdTracker.Nodup at *
  induction t with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      rcases List.mem_map.mp hmem with ⟨y, hy, hyfd⟩
      exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyfd⟩
    · exact ih hnd.2

/-- Opening `e` makes `e.fd` tracked. -/
public theorem FdTracker.openFd_hasFd {t t' : FdTracker} {e : OpenFdEntry}
    (hop : t.openFd e = some t') : t'.hasFd e.fd = true := by
  unfold FdTracker.openFd at hop
  split at hop
  · simp at hop
  · simp only [Option.some.injEq] at hop
    subst hop
    simp [FdTracker.hasFd]

/-- Closing `fd` removes `fd` from `hasFd` (no lingering FD). -/
public theorem FdTracker.closeFd_not_hasFd (t : FdTracker) (fd : UInt64) :
    (t.closeFd fd).hasFd fd = false := by
  simp [FdTracker.closeFd, FdTracker.hasFd]

/-- Closing `fd` revokes all read, write, and readdir capabilities (no use-after-close). -/
public theorem FdTracker.closeFd_disallows_all (t : FdTracker) (fd : UInt64) :
    (t.closeFd fd).canRead fd = false ∧
      (t.closeFd fd).canWrite fd = false ∧
      (t.closeFd fd).canReaddir fd = false := by
  simp [FdTracker.closeFd, FdTracker.canRead, FdTracker.canWrite, FdTracker.canReaddir]
  exact ⟨fun x _ hne heq => absurd heq hne, fun x _ hne heq => absurd heq hne,
    fun x _ hne heq => absurd heq hne⟩

/-- Reading, writing, or readdir requires `hasFd`. -/
public theorem FdTracker.cap_implies_hasFd (t : FdTracker) (fd : UInt64) :
    (t.canRead fd = true → t.hasFd fd = true) ∧
      (t.canWrite fd = true → t.hasFd fd = true) ∧
      (t.canReaddir fd = true → t.hasFd fd = true) := by
  simp only [FdTracker.canRead, FdTracker.canWrite, FdTracker.canReaddir, FdTracker.hasFd,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨e, he, ⟨hfd, _⟩, _⟩ => ⟨e, he, hfd⟩,
    fun ⟨e, he, ⟨hfd, _⟩, _⟩ => ⟨e, he, hfd⟩,
    fun ⟨e, he, hfd, _⟩ => ⟨e, he, hfd⟩⟩

/-- A directory FD cannot be used for `canRead` or `canWrite` when `t.Nodup` holds. -/
public theorem FdTracker.dir_cannot_rw {t : FdTracker} (hnd : t.Nodup) {e : OpenFdEntry}
    (he : e ∈ t) (hdir : e.kind = .dir) :
    t.canRead e.fd = false ∧ t.canWrite e.fd = false := by
  have huniq : ∀ x ∈ t, x.fd = e.fd → x = e := by
    induction t with
    | nil => cases he
    | cons y ys ih =>
      simp only [FdTracker.Nodup, List.map_cons, List.nodup_cons] at hnd
      intro x hx hxfd
      rcases List.mem_cons.mp he with rfl | he'
      · rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨x, hx', hxfd⟩)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨e, he', hxfd.symm⟩)
        · exact ih hnd.2 he' x hx' hxfd
  simp only [FdTracker.canRead, FdTracker.canWrite, Bool.eq_false_iff, ne_eq,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
  refine ⟨fun x hx ⟨hfd, hkind⟩ _ => ?_, fun x hx ⟨hfd, hkind⟩ _ => ?_⟩
  · have := huniq x hx hfd; subst this; rw [hdir] at hkind; cases hkind
  · have := huniq x hx hfd; subst this; rw [hdir] at hkind; cases hkind

/-- Coupling invariant between a `HandleTable`, its OS FD array, and `FdTracker` (no aliasing,
active slots match open FDs). -/
@[expose]
public def HandleTableCoupled (ht : HandleTable) (fds : Arr UInt64 16) (tracker : FdTracker) :
    Prop :=
  tracker.Nodup ∧
    (∀ i < maxHandles, ht.active[i]! = true ↔ tracker.hasFd fds[i]! = true) ∧
    (∀ i j, i < maxHandles → j < maxHandles → i ≠ j →
      ht.active[i]! = true → ht.active[j]! = true → fds[i]! ≠ fds[j]!)

end Millipede.Examples.Ssh.Sftp

mp unit
