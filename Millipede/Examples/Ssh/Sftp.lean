module

public import Millipede.Meta
public import Millipede.Lib.Codec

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
  offsets : Arr UInt64 16
  deriving Data

public mp def HandleTable.reset (t : &mut HandleTable) ensures
  (∀ i < maxHandles, t'.active[i]! = false ∧ t'.isDir[i]! = false ∧ t'.offsets[i]! = 0) : Unit := do
  for i in 0...<16
      invariant pref _ =>
      (∀ j : Nat,
        j < pref.length → t'.active[j]! = false ∧ t'.isDir[j]! = false ∧ t'.offsets[j]! = 0) do
    t.active[i] := false
    t.isDir[i] := false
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
          Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]
        by_cases heq : pref.length = j
        · simp [heq]
        · have hpre := hinv j (by omega)
          rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
            getElem!_pos _ _ (by omega)] at hpre
          simpa [heq] using hpre)

public mp def HandleTable.alloc (t : &mut HandleTable) (dir : Bool) (ok : &mut Bool) ensures
  (ok' = true →
    result < maxHandles ∧
      t.active[result]! = false ∧
      t'.active[result]! = true ∧ t'.isDir[result]! = dir ∧ t'.offsets[result]! = 0) :
  UInt32 := do
  let mut found := false
  let mut slot : UInt32 := 0
  for i in 0...<16
      invariant _ _ =>
      (found' = false → t' = t) ∧
        (found' = true →
          slot'.toNat < 16 ∧
            t.active[slot'.toNat]! = false ∧
            t'.active[slot'.toNat]! = true ∧
            t'.isDir[slot'.toNat]! = dir ∧ t'.offsets[slot'.toNat]! = 0) do
    if !found && !t.active[i] then
      found := true
      slot := i.toUInt32
      t.active[i] := true
      t.isDir[i] := dir
      t.offsets[i] := 0
  ok := found
  return slot

mp prove HandleTable.alloc by
  mp_vcgen
  all_goals (try have := Range.split_usize hsplit)
  all_goals simp_all [HandleTable.alloc.Pre, HandleTable.alloc.Post, Range.toList]
  all_goals try omega
  all_goals
    try (
        have hlt : pref.length < 4294967296 := by omega
        simp only [Nat.mod_eq_of_lt hlt]
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega)]
        simp_all
        omega)
  all_goals
    try (
        intro hok
        have hh := hinv.2 hok
        have _ := hh.1
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega)] at hh
        simp_all)
  all_goals
    try (
        have _ := hinv.1
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega)] at hinv
        simp_all)

public mp def HandleTable.close (t : &mut HandleTable) (slot : UInt32) (ok : &mut Bool) ensures
  (ok' = true →
      slot < maxHandles ∧
        t.active[slot]! = true ∧ t'.active[slot]! = false ∧ t'.offsets[slot]! = 0) ∧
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
        · rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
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
    ( intro _hok
      have _ := UInt32.toNat_lt slot
      have _ := UInt32.toNat_lt len
      have _ := UInt64.toNat_lt offset
      rw [UInt64.toNat_sub_of_le _ _ (by omega)] at *
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      simp_all
      omega)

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

end Millipede.Examples.Ssh.Sftp

mp unit
