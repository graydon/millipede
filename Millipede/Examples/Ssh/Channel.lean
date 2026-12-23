module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec

/-!
# RFC 4254 channel requests and terminal modes

Specifies and implements verified codecs for RFC 4254 §6 `SSH_MSG_CHANNEL_REQUEST` messages
(`pty-req`, `window-change`, `shell`, `exec`, `subsystem`, and `env`) and §8 encoded terminal
modes.

The pure specification builds directly on `Millipede.Lib.Parser` combinators (`u8`, `be4`,
`lengthPrefixed`, `fmtU8`, `fmtBE`, `fmtLengthPrefixed`). The headline pure theorems are
`decodeTermModes_encode`, `length_encodeChannelRequest`, and `decodeChannelRequest_encode`. The
executable codecs (`validateTermModes`, `decodeChannelRequestExec`, `encodeChannelRequestExec`)
use `Millipede.Lib.Codec` (`readU8`, `readBE4`, `readLengthPrefixed`, `takeReader`, `readerEq`,
`writeU8`, `writeBE4`, `writeLengthPrefixed`).
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Examples.Ssh.Channel

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Lib.Codec

/-! ## Protocol constants and bounds -/

/-- SSH connection protocol message number for `SSH_MSG_CHANNEL_REQUEST` (RFC 4254 §5.4). -/
public abbrev sshMsgChannelRequest : UInt8 :=
  98

/-- Maximum length in bytes of a `pty-req` `TERM` string. -/
public abbrev maxTermLen : Nat :=
  64

/-- Maximum length in bytes of RFC 4254 §8 encoded terminal modes. -/
public abbrev maxModesLen : Nat :=
  256

/-- Maximum length in bytes of an `exec` command string. -/
public abbrev maxCmdLen : Nat :=
  256

/-- Maximum length in bytes of a `subsystem` name string. -/
public abbrev maxSubsysLen : Nat :=
  64

/-- Maximum length in bytes of an `env` variable name. -/
public abbrev maxEnvNameLen : Nat :=
  64

/-- Maximum length in bytes of an `env` variable value. -/
public abbrev maxEnvValLen : Nat :=
  256

/-- Output buffer size for the primary variable-length string of a channel request. -/
public abbrev maxReqStr1Len : Nat :=
  256

/-- Output buffer size for the secondary variable-length string of a channel request. -/
public abbrev maxReqStr2Len : Nat :=
  256

/-- Maximum length in bytes of a channel request type name. -/
public abbrev maxChanReqTypeLen : Nat :=
  32

/-- Maximum wire size in bytes of a supported `SSH_MSG_CHANNEL_REQUEST` message. -/
public abbrev maxChanReqWireLen : Nat :=
  512

/-- RFC 4254 §8 opcode terminating encoded terminal modes (`TTY_OP_END`). -/
public abbrev ttyOpEnd : UInt8 :=
  0

/-- Largest RFC 4254 §8 terminal mode opcode that carries a `uint32` argument. -/
public abbrev ttyOpMaxArg : UInt8 :=
  159

/-- Numeric request kind tag for `pty-req`. -/
public abbrev reqKindPtyReq : UInt8 :=
  1

/-- Numeric request kind tag for `window-change`. -/
public abbrev reqKindWindowChange : UInt8 :=
  2

/-- Numeric request kind tag for `shell`. -/
public abbrev reqKindShell : UInt8 :=
  3

/-- Numeric request kind tag for `exec`. -/
public abbrev reqKindExec : UInt8 :=
  4

/-- Numeric request kind tag for `subsystem`. -/
public abbrev reqKindSubsystem : UInt8 :=
  5

/-- Numeric request kind tag for `env`. -/
public abbrev reqKindEnv : UInt8 :=
  6

/-! ## Pure RFC 4254 §8 terminal modes specification -/

/-- One RFC 4254 §8 terminal mode `(opcode, argument)` pair. This is data. -/
public structure TermMode where
  /-- opcode in `1..159` -/
  opcode : UInt8
  /-- 32-bit mode parameter -/
  arg : UInt32
  deriving DecidableEq, Repr

/-- Encode a list of `TermMode` pairs terminated by `TTY_OP_END`. -/
@[expose]
public def encodeTermModes : Format (List TermMode)
  | [] => fmtU8 ttyOpEnd
  | m :: rest => fmtU8 m.opcode ++ fmtBE 4 m.arg.toNat ++ encodeTermModes rest

/-- Decode RFC 4254 §8 terminal modes with explicit recursion fuel, rejecting opcodes outside
`1..159` and trailing bytes after `TTY_OP_END`. -/
@[expose]
public def decodeTermModesFrom : Nat → Parser (List TermMode)
  | 0 => failP
  | fuel + 1 =>
    bindP u8 fun op =>
      if op = ttyOpEnd then seqRightP eofP (pureP [])
      else
        if op.toNat ≤ ttyOpMaxArg.toNat then
          bindP be4 fun arg =>
            bindP (decodeTermModesFrom fuel) fun tail => pureP (⟨op, UInt32.ofNat arg⟩ :: tail)
        else failP

/-- Decode RFC 4254 §8 terminal modes bounded by `maxModesLen`. -/
@[expose]
public def decodeTermModes (raw : List UInt8) : Option (List TermMode) :=
  if raw.length ≤ maxModesLen then within raw (decodeTermModesFrom raw.length) else none

/-- Well-formedness of a `TermMode` list: valid opcodes and encoded length at most `maxModesLen`.
-/
@[expose]
public def WellFormedTermModes (ms : List TermMode) : Prop :=
  (∀ m ∈ ms, 1 ≤ m.opcode.toNat ∧ m.opcode.toNat ≤ ttyOpMaxArg.toNat) ∧
    5 * ms.length + 1 ≤ maxModesLen

/-- `encodeTermModes ms` has length `5 * ms.length + 1`. -/
public theorem length_encodeTermModes (ms : List TermMode) :
    (encodeTermModes ms).length = 5 * ms.length + 1 := by
  induction ms with
  | nil => rfl
  | cons _ rest
    ih =>
    simp only [encodeTermModes, fmtU8, List.length_append, List.length_cons, List.length_nil,
      length_fmtBE, ih, Nat.mul_succ]
    omega

private theorem decodeTermModesFrom_fuel_mono {m1 m2 : Nat} {xs : List UInt8}
    {res : List TermMode × List UInt8} (hx : xs.length ≤ m1) (hm : m1 ≤ m2)
    (h : decodeTermModesFrom m1 xs = some res) : decodeTermModesFrom m2 xs = some res := by
  induction m1 generalizing m2 xs res with
  | zero => simp [decodeTermModesFrom] at h
  | succ m1 ih =>
    cases m2 with
    | zero => omega
    | succ m2 =>
      cases xs with
      | nil => simp [decodeTermModesFrom, bindP, u8] at h
      | cons op rest =>
        simp only [List.length_cons] at hx
        simp only [decodeTermModesFrom, bindP, u8_cons] at h ⊢
        by_cases h0 : op = ttyOpEnd
        · simpa [h0] using h
        · by_cases hle : op.toNat ≤ ttyOpMaxArg.toNat
          · simp only [h0, hle, ↓reduceIte, bindP] at h ⊢
            cases hbe : be4 rest with
            | none => simp [hbe] at h
            | some pair =>
              rw [hbe] at h
              dsimp only at h ⊢
              cases htl : decodeTermModesFrom m1 pair.2 with
              | none => simp [htl] at h
              | some q =>
                rw [htl] at h
                have hplen : pair.2.length ≤ m1 := by
                  obtain ⟨_, _, hpr⟩ := (be4_eq_some _ _ _).mp hbe
                  rw [hpr, List.length_drop]
                  omega
                rw [ih hplen (by omega) htl]
                exact h
          · simp [h0, hle] at h

private theorem decodeTermModesFrom_fuel_step {a b : Nat} {ys : List UInt8}
    {res : List TermMode × List UInt8} (hy : ys.length ≤ a) (hab : a ≤ b)
    (hs : decodeTermModesFrom b ys = some res) (hn : decodeTermModesFrom a ys = none) : False := by
  induction a generalizing b ys res with
  | zero =>
    have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases b <;> simp [decodeTermModesFrom, bindP, u8] at hs
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases ys with
      | nil => simp [decodeTermModesFrom, bindP, u8] at hs
      | cons op rs =>
        simp only [List.length_cons] at hy
        simp only [decodeTermModesFrom, bindP, u8_cons] at hs hn
        by_cases h0 : op = ttyOpEnd
        · rw [ite_eq_left h0] at hs hn
          rw [hs] at hn
          cases hn
        · by_cases hle' : op.toNat ≤ ttyOpMaxArg.toNat
          · simp only [h0, hle', ↓reduceIte, bindP] at hs hn
            cases hbe : be4 rs with
            | none => simp [hbe] at hs
            | some pair =>
              rw [hbe] at hs hn
              dsimp only at hs hn
              have hplen : pair.2.length ≤ a := by
                obtain ⟨_, _, hpr⟩ := (be4_eq_some _ _ _).mp hbe
                rw [hpr, List.length_drop]
                omega
              cases hta : decodeTermModesFrom a pair.2 with
              | some
                qa =>
                have htb := decodeTermModesFrom_fuel_mono hplen (Nat.le_of_succ_le_succ hab) hta
                simp [hta] at hn
              | none =>
                cases htb : decodeTermModesFrom b pair.2 with
                | none => simp [htb] at hs
                | some qb => exact ih hplen (by omega) htb hta
          · simp [h0, hle'] at hs

private theorem decodeTermModesFrom_fuel_irrel {m1 m2 : Nat} {xs : List UInt8} (h1 : xs.length ≤
  m1)
    (h2 : xs.length ≤ m2) : decodeTermModesFrom m1 xs = decodeTermModesFrom m2 xs := by
  cases h : decodeTermModesFrom m1 xs with
  | some res =>
    by_cases hle : m1 ≤ m2
    · exact (decodeTermModesFrom_fuel_mono h1 hle h).symm
    · cases h' : decodeTermModesFrom m2 xs with
      | some
        res' =>
        have heq := decodeTermModesFrom_fuel_mono (m2 := m1) h2 (Nat.le_of_not_le hle) h'
        rw [h] at heq
        exact heq
      | none => exact False.elim (decodeTermModesFrom_fuel_step h2 (by omega) h h')
  | none =>
    cases h' : decodeTermModesFrom m2 xs with
    | none => rfl
    | some res' =>
      by_cases hle : m2 ≤ m1
      · have heq := decodeTermModesFrom_fuel_mono h2 hle h'
        rw [h] at heq
        cases heq
      · exact False.elim (decodeTermModesFrom_fuel_step h1 (by omega) h' h)

private theorem decodeTermModesFrom_encode (fuel : Nat) (ms : List TermMode)
    (hfuel : 5 * ms.length + 1 ≤ fuel)
    (hops : ∀ m ∈ ms, 1 ≤ m.opcode.toNat ∧ m.opcode.toNat ≤ ttyOpMaxArg.toNat) :
    decodeTermModesFrom fuel (encodeTermModes ms) = some (ms, []) := by
  induction ms generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ =>
      simp [encodeTermModes, decodeTermModesFrom, fmtU8, bindP, seqRightP, u8, eofP, pureP]
  | cons m rest ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hm := hops m (by simp)
      have hne : m.opcode ≠ ttyOpEnd := fun heq => by
        rw [heq] at hm
        simp [ttyOpEnd] at hm
      have hrest :=
        ih f
          (by
            simp at hfuel; omega)
          (fun x hx => hops x (by simp [hx]))
      simp only [encodeTermModes, fmtU8, List.cons_append, List.nil_append, decodeTermModesFrom,
        bindP, u8_cons, hne, ↓reduceIte, hm.2]
      rw [be4_encode m.arg.toNat m.arg.toNat_lt (encodeTermModes rest)]
      dsimp only
      rw [hrest]
      simp [pureP]

/-- `decodeTermModes` inverts `encodeTermModes` on every well-formed terminal mode list. -/
public theorem decodeTermModes_encode {ms : List TermMode} (hwf : WellFormedTermModes ms) :
    decodeTermModes (encodeTermModes ms) = some ms := by
  have hlen := length_encodeTermModes ms
  have hle : (encodeTermModes ms).length ≤ maxModesLen := by
    have := hwf.2; omega
  rw [decodeTermModes, ite_eq_left hle, within_some]
  exact decodeTermModesFrom_encode (encodeTermModes ms).length ms (by omega) hwf.1

/-! ## Pure RFC 4254 §6 channel request specification -/

/-- Supported RFC 4254 §6 channel requests. This is data. -/
public inductive ChannelReq where
  /-- `"pty-req"`: pseudo-terminal dimensions and terminal modes (RFC 4254 §6.2) -/
  |
  ptyReq (wantReply : Bool) (term : List UInt8) (cols rows xpixel ypixel : UInt32)
    (modes : List UInt8)
  /-- `"window-change"`: terminal resize notification with `want_reply = false` (RFC 4254 §6.7)
  -/
  | windowChange (cols rows xpixel ypixel : UInt32)
  /-- `"shell"`: start an interactive shell (RFC 4254 §6.5) -/
  | shell (wantReply : Bool)
  /-- `"exec"`: execute a non-empty command string (RFC 4254 §6.5) -/
  | exec (wantReply : Bool) (cmd : List UInt8)
  /-- `"subsystem"`: start a named non-empty subsystem such as `"sftp"` (RFC 4254 §6.5) -/
  | subsystem (wantReply : Bool) (name : List UInt8)
  /-- `"env"`: pass a non-empty environment variable name and value (RFC 4254 §6.4) -/
  | env (wantReply : Bool) (name value : List UInt8)
  deriving DecidableEq, Repr

/-- An `SSH_MSG_CHANNEL_REQUEST` packet. This is data. -/
public structure ChannelReqPacket where
  /-- recipient channel identifier -/
  recipientChannel : UInt32
  /-- channel request payload -/
  req : ChannelReq
  deriving DecidableEq, Repr

/-- Well-formedness of a `ChannelReqPacket`. This is proof-only evidence. -/
@[expose]
public def ChannelReqPacket.WellFormed (p : ChannelReqPacket) : Prop :=
  match p.req with
  | .ptyReq _ term _ _ _ _ modes => term.length ≤ maxTermLen ∧ modes.length ≤ maxModesLen
  | .windowChange .. => True
  | .shell _ => True
  | .exec _ cmd => 1 ≤ cmd.length ∧ cmd.length ≤ maxCmdLen
  | .subsystem _ name => 1 ≤ name.length ∧ name.length ≤ maxSubsysLen
  | .env _ name value => 1 ≤ name.length ∧ name.length ≤ maxEnvNameLen ∧
    value.length ≤ maxEnvValLen

/-- Request type name bytes for a `ChannelReq`. -/
@[expose]
public def ChannelReq.typeBytes : ChannelReq → List UInt8
  | .ptyReq .. => (#b"pty-req").toList
  | .windowChange .. => (#b"window-change").toList
  | .shell .. => (#b"shell").toList
  | .exec .. => (#b"exec").toList
  | .subsystem .. => (#b"subsystem").toList
  | .env .. => (#b"env").toList

/-- `want_reply` flag of a `ChannelReq`, always `false` for `window-change`. -/
@[expose]
public def ChannelReq.wantReply : ChannelReq → Bool
  | .ptyReq w .. => w
  | .windowChange .. => false
  | .shell w => w
  | .exec w _ => w
  | .subsystem w _ => w
  | .env w .. => w

/-- Type-specific payload bytes of a `ChannelReq`. -/
@[expose]
public def ChannelReq.bodyBytes : Format ChannelReq
  | .ptyReq _ term cols rows xpixel ypixel modes =>
    fmtLengthPrefixed term ++ fmtBE 4 cols.toNat ++ fmtBE 4 rows.toNat ++ fmtBE 4 xpixel.toNat ++
      fmtBE 4 ypixel.toNat ++
      fmtLengthPrefixed modes
  | .windowChange cols rows xpixel ypixel =>
    fmtBE 4 cols.toNat ++ fmtBE 4 rows.toNat ++ fmtBE 4 xpixel.toNat ++ fmtBE 4 ypixel.toNat
  | .shell _ => []
  | .exec _ cmd => fmtLengthPrefixed cmd
  | .subsystem _ name => fmtLengthPrefixed name
  | .env _ name value => fmtLengthPrefixed name ++ fmtLengthPrefixed value

/-- Format a `ChannelReqPacket` as an `SSH_MSG_CHANNEL_REQUEST` wire payload. -/
@[expose]
public def encodeChannelRequest : Format ChannelReqPacket := fun p =>
  fmtU8 sshMsgChannelRequest ++ fmtBE 4 p.recipientChannel.toNat ++
    fmtLengthPrefixed p.req.typeBytes ++
    fmtU8 (if p.req.wantReply then 1 else 0) ++
    p.req.bodyBytes

/-- Parse a strict SSH boolean byte (`0` or `1`). -/
@[expose]
public def sshBool : Parser Bool :=
  bindP u8 fun b => if b = 0 then pureP false else if b = 1 then pureP true else failP

/-- Parse a `uint32` as `UInt32` from four big-endian bytes. -/
@[expose]
public def sshU32 : Parser UInt32 :=
  u32BE

/-- Parse the type-specific body of a `ChannelReq` given its type bytes and `want_reply`. -/
@[expose]
public def parseChannelReqBody (reqType : List UInt8) (wr : Bool) : Parser ChannelReq :=
  if reqType = (#b"pty-req").toList then
    bindP (lengthPrefixed maxTermLen) fun term =>
      bindP sshU32 fun cols =>
        bindP sshU32 fun rows =>
          bindP sshU32 fun xpix =>
            bindP sshU32 fun ypix =>
              bindP (lengthPrefixed maxModesLen) fun modes =>
                pureP (.ptyReq wr term cols rows xpix ypix modes)
  else
    if reqType = (#b"window-change").toList then
      seqRightP (guardP (!wr)) <|
        bindP sshU32 fun cols =>
          bindP sshU32 fun rows =>
            bindP sshU32 fun xpix =>
              bindP sshU32 fun ypix => pureP (.windowChange cols rows xpix ypix)
    else
      if reqType = (#b"shell").toList then pureP (.shell wr)
      else
        if reqType = (#b"exec").toList then
          bindP (lengthPrefixed maxCmdLen) fun cmd =>
            seqRightP (guardP (decide (1 ≤ cmd.length))) (pureP (.exec wr cmd))
        else
          if reqType = (#b"subsystem").toList then
            bindP (lengthPrefixed maxSubsysLen) fun name =>
              seqRightP (guardP (decide (1 ≤ name.length))) (pureP (.subsystem wr name))
          else
            if reqType = (#b"env").toList then
              bindP (lengthPrefixed maxEnvNameLen) fun name =>
                seqRightP (guardP (decide (1 ≤ name.length))) <|
                  bindP (lengthPrefixed maxEnvValLen) fun value => pureP (.env wr name value)
            else failP

/-- Parser for an `SSH_MSG_CHANNEL_REQUEST` packet consuming the whole frame. -/
@[expose]
public def channelRequestP : Parser ChannelReqPacket :=
  bindP u8 fun msg =>
    seqRightP (guardP (msg == sshMsgChannelRequest)) <|
      bindP sshU32 fun ch =>
        bindP (lengthPrefixed maxChanReqTypeLen) fun reqType =>
          bindP sshBool fun wr => bindP (parseChannelReqBody reqType wr) fun req => pureP ⟨ch,
            req⟩

/-- Decode an `SSH_MSG_CHANNEL_REQUEST` wire payload within `maxChanReqWireLen`. -/
@[expose]
public def decodeChannelRequest (raw : List UInt8) : Option ChannelReqPacket :=
  if raw.length ≤ maxChanReqWireLen then within raw channelRequestP else none

/-- Every well-formed `ChannelReqPacket` encodes within `maxChanReqWireLen`. -/
public theorem length_encodeChannelRequest {p : ChannelReqPacket} (hwf : p.WellFormed) :
    (encodeChannelRequest p).length ≤ maxChanReqWireLen := by
  cases hreq : p.req with
  | ptyReq _ term _ _ _ _
    modes =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have : (#b"pty-req").toList.length = 7 := by decide
    rw [this]; unfold maxChanReqWireLen maxTermLen maxModesLen at *; omega
  | windowChange _ _ _
    _ =>
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have : (#b"window-change").toList.length = 13 := by decide
    rw [this]; unfold maxChanReqWireLen; omega
  | shell
    _ =>
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, List.length_nil,
      length_fmtBE, length_fmtLengthPrefixed]
    have : (#b"shell").toList.length = 5 := by decide
    rw [this]; unfold maxChanReqWireLen; omega
  | exec _ cmd =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have : (#b"exec").toList.length = 4 := by decide
    rw [this]; unfold maxChanReqWireLen maxCmdLen at *; omega
  | subsystem _ name =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have : (#b"subsystem").toList.length = 9 := by decide
    rw [this]; unfold maxChanReqWireLen maxSubsysLen at *; omega
  | env _ name value =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have : (#b"env").toList.length = 3 := by decide
    rw [this]; unfold maxChanReqWireLen maxEnvNameLen maxEnvValLen at *; omega

private theorem sshBool_fmt (b : Bool) (tail : List UInt8) :
    sshBool (fmtU8 (if b then 1 else 0) ++ tail) = some (b, tail) := by
  cases b <;> simp [sshBool, fmtU8, bindP, u8, pureP]

private theorem sshU32_fmt (v : UInt32) (tail : List UInt8) :
    sshU32 (fmtBE 4 v.toNat ++ tail) = some (v, tail) :=
  u32BE_encode v tail

private theorem typeBytes_len_le (r : ChannelReq) :
    r.typeBytes.length ≤ maxChanReqTypeLen ∧ r.typeBytes.length < 2 ^ 32 := by
  cases r <;> (simp only [ChannelReq.typeBytes]; decide)

/-- `decodeChannelRequest` inverts `encodeChannelRequest` on every well-formed packet. -/
public theorem decodeChannelRequest_encode {p : ChannelReqPacket} (hwf : p.WellFormed) :
    decodeChannelRequest (encodeChannelRequest p) = some p := by
  have hle := length_encodeChannelRequest hwf
  rw [decodeChannelRequest, ite_eq_left hle, within_some]
  obtain ⟨ht1, ht2⟩ := typeBytes_len_le p.req
  simp only [encodeChannelRequest, channelRequestP, fmtU8, List.append_assoc, List.cons_append,
    List.nil_append, bindP, seqRightP]
  rw [u8_cons]
  simp only [beq_self_eq_true, guardP_true, pureP_eq]
  rw [sshU32_fmt p.recipientChannel]
  dsimp only
  rw [lengthPrefixed_fmt maxChanReqTypeLen _ _ ht1 ht2]
  dsimp only
  rw [show
      (if p.req.wantReply = true then 1 else 0) :: p.req.bodyBytes =
        fmtU8 (if p.req.wantReply then 1 else 0) ++ p.req.bodyBytes
      from rfl]
  rw [sshBool_fmt p.req.wantReply]
  dsimp only
  cases hreq : p.req with
  | ptyReq wr term cols rows xpix ypix
    modes =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    have htm : term.length < 2 ^ 32 := by
      unfold maxTermLen at hwf; omega
    have hmd : modes.length < 2 ^ 32 := by
      unfold maxModesLen at hwf; omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, ↓reduceIte, bindP, List.append_assoc]
    rw [lengthPrefixed_fmt maxTermLen term _ hwf.1 htm]
    dsimp only
    rw [sshU32_fmt cols]
    dsimp only
    rw [sshU32_fmt rows]
    dsimp only
    rw [sshU32_fmt xpix]
    dsimp only
    rw [sshU32_fmt ypix]
    dsimp only
    rw [show fmtLengthPrefixed modes = fmtLengthPrefixed modes ++ [] by simp,
      lengthPrefixed_fmt maxModesLen modes [] hwf.2 hmd]
    simp [pureP, ← hreq]
  | windowChange cols rows xpix
    ypix =>
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, Bool.not_false, guardP_true, bindP, seqRightP, List.append_assoc,
      show (#b"window-change").toList ≠ (#b"pty-req").toList by decide, ↓reduceIte]
    rw [sshU32_fmt cols]
    dsimp only
    rw [sshU32_fmt rows]
    dsimp only
    rw [sshU32_fmt xpix]
    dsimp only
    rw [show fmtBE 4 ypix.toNat = fmtBE 4 ypix.toNat ++ [] by simp, sshU32_fmt ypix]
    simp [pureP, ← hreq]
  | shell
    wr =>
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"shell").toList ≠ (#b"pty-req").toList by decide,
      show (#b"shell").toList ≠ (#b"window-change").toList by decide, ↓reduceIte, pureP]
    simp [← hreq]
  | exec wr cmd =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    have hcm : cmd.length < 2 ^ 32 := by
      unfold maxCmdLen at hwf; omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"exec").toList ≠ (#b"pty-req").toList by decide,
      show (#b"exec").toList ≠ (#b"window-change").toList by decide,
      show (#b"exec").toList ≠ (#b"shell").toList by decide, ↓reduceIte, bindP, seqRightP]
    rw [show fmtLengthPrefixed cmd = fmtLengthPrefixed cmd ++ [] by simp,
      lengthPrefixed_fmt maxCmdLen cmd [] hwf.2 hcm]
    simp [hwf.1, guardP, pureP, ← hreq]
  | subsystem wr name =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    have hnm : name.length < 2 ^ 32 := by
      unfold maxSubsysLen at hwf; omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"subsystem").toList ≠ (#b"pty-req").toList by decide,
      show (#b"subsystem").toList ≠ (#b"window-change").toList by decide,
      show (#b"subsystem").toList ≠ (#b"shell").toList by decide,
      show (#b"subsystem").toList ≠ (#b"exec").toList by decide, ↓reduceIte, bindP, seqRightP]
    rw [show fmtLengthPrefixed name = fmtLengthPrefixed name ++ [] by simp,
      lengthPrefixed_fmt maxSubsysLen name [] hwf.2 hnm]
    simp [hwf.1, guardP, pureP, ← hreq]
  | env wr name value =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    have hnm : name.length < 2 ^ 32 := by
      unfold maxEnvNameLen at hwf; omega
    have hvl : value.length < 2 ^ 32 := by
      unfold maxEnvValLen at hwf; omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"env").toList ≠ (#b"pty-req").toList by decide,
      show (#b"env").toList ≠ (#b"window-change").toList by decide,
      show (#b"env").toList ≠ (#b"shell").toList by decide,
      show (#b"env").toList ≠ (#b"exec").toList by decide,
      show (#b"env").toList ≠ (#b"subsystem").toList by decide, ↓reduceIte, bindP, seqRightP]
    rw [lengthPrefixed_fmt maxEnvNameLen name _ hwf.2.1 hnm]
    simp only [hwf.1, decide_true, guardP_true, pureP_eq]
    rw [show fmtLengthPrefixed value = fmtLengthPrefixed value ++ [] by simp,
      lengthPrefixed_fmt maxEnvValLen value [] hwf.2.2 hvl]
    simp [← hreq]

/-! ## Executable data records and private proof helpers -/

/-- Decoded channel request metadata. This is data; variable strings are stored in caller slices.
-/
public structure ChannelReqData where
  /-- recipient channel identifier -/
  recipientChannel : UInt32
  /-- numeric kind tag (`reqKindPtyReq` through `reqKindEnv`) -/
  kind : UInt8
  /-- `want_reply` flag -/
  wantReply : Bool
  /-- terminal columns (`pty-req`, `window-change`) -/
  cols : UInt32
  /-- terminal rows (`pty-req`, `window-change`) -/
  rows : UInt32
  /-- terminal width in pixels (`pty-req`, `window-change`) -/
  xpixel : UInt32
  /-- terminal height in pixels (`pty-req`, `window-change`) -/
  ypixel : UInt32
  /-- byte length written to `str1` (`term`, `cmd`, `subsystem` name, or `env` name) -/
  str1Len : usize
  /-- byte length written to `str2` (encoded `modes` or `env` value) -/
  str2Len : usize
  deriving Data, DecidableEq, Repr

/-- Convert `ChannelReqData` and its two string payloads to the pure `ChannelReqPacket` model. -/
@[expose]
public def ChannelReqData.toSpec (d : ChannelReqData) (str1 str2 : List UInt8) : ChannelReqPacket :=
  let req :=
    if d.kind = reqKindPtyReq then .ptyReq d.wantReply str1 d.cols d.rows d.xpixel d.ypixel str2
    else
      if d.kind = reqKindWindowChange then .windowChange d.cols d.rows d.xpixel d.ypixel
      else
        if d.kind = reqKindShell then .shell d.wantReply
        else
          if d.kind = reqKindExec then .exec d.wantReply str1
          else
            if d.kind = reqKindSubsystem then .subsystem d.wantReply str1
            else .env d.wantReply str1 str2
  ⟨d.recipientChannel, req⟩

/-- Precondition ensuring `d` and its slices match a valid RFC 4254 §6 channel request. -/
@[expose]
public def chanReqValid (d : ChannelReqData) (str1 str2 : List UInt8) : Prop :=
  (d.kind = reqKindPtyReq ∧ str1.length ≤ maxTermLen ∧ str2.length ≤ maxModesLen) ∨
    (d.kind = reqKindWindowChange ∧ d.wantReply = false ∧ str1 = [] ∧ str2 = []) ∨
    (d.kind = reqKindShell ∧ str1 = [] ∧ str2 = []) ∨
    (d.kind = reqKindExec ∧ 1 ≤ str1.length ∧ str1.length ≤ maxCmdLen ∧ str2 = []) ∨
    (d.kind = reqKindSubsystem ∧ 1 ≤ str1.length ∧ str1.length ≤ maxSubsysLen ∧
      str2 = []) ∨
    (d.kind = reqKindEnv ∧
      1 ≤ str1.length ∧ str1.length ≤ maxEnvNameLen ∧ str2.length ≤ maxEnvValLen)

/-- Valid `chanReqValid` parts yield a well-formed `ChannelReqPacket`. -/
public theorem chanReqValid_toSpec {d : ChannelReqData} {str1 str2 : List UInt8}
    (hv : chanReqValid d str1 str2) : (d.toSpec str1 str2).WellFormed := by
  rcases hv with ⟨hk, h1, h2⟩ | ⟨hk, _, _, _⟩ | ⟨hk, _, _⟩ | ⟨hk, h1, h2,
    _⟩ | ⟨hk, h1, h2, _⟩ |
    ⟨hk, h1, h2, h3⟩
  all_goals
    simp [ChannelReqData.toSpec, ChannelReqPacket.WellFormed, reqKindPtyReq, reqKindWindowChange,
      reqKindShell, reqKindExec, reqKindSubsystem, reqKindEnv, *]

private theorem slice_le_max {α : Type} (s : Slice α) :
    s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded; simp only [sizeMax_eq] at hb; exact ⟨Nat.le_refl _, hb⟩

private theorem slice_bounds_self {α : Type} (s : Slice α) :
    0 + s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded; simp only [sizeMax_eq] at hb; exact ⟨by omega, hb⟩

private theorem slice_bounds_zero_self {α : Type} (s : Slice α) :
    0 + 0 + (s.toList.length - 0) ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded; simp only [sizeMax_eq] at hb; exact ⟨by omega, hb⟩

private theorem slice_len_eq {α : Type} {a b : Slice α} (h : a.toList = b.toList) :
    b.toList.length ≤ b.toList.length ∧ a.toList.length = b.toList.length :=
  ⟨Nat.le_refl _, congrArg List.length h⟩

private theorem slice_len_vec {α : Type} {s x : Slice α} (v : Vector α s.toList.length)
    (h : x.toList = v.toList) :
    s.toList.length ≤ s.toList.length ∧ x.toList.length = s.toList.length :=
  ⟨Nat.le_refl _, by rw [h, Vector.length_toList]⟩

private theorem slice_ofVector_bounds {α : Type} {a b : Slice α} (v : Vector α a.toList.length)
    (h : a.toList = b.toList) :
    0 + 0 + (b.toList.length - 0) ≤ b.toList.length ∧
      (Slice.ofVector v).toList.length = b.toList.length - 0 := by
  have hl := congrArg List.length h
  simp only [Slice.toList_ofVector, Vector.length_toList]
  exact ⟨by omega, by omega⟩

private theorem window_bounds_eq {α : Type} {a b : Slice α} (w : Window 0 a.toList.length)
    (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 := by
  have hw := w.inside; simp only [sizeMax_eq] at hw
  have hl := congrArg List.length h
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

private theorem window_sub_bounds_eq {α : Type} {a b : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 := by
  have hr := r.inside; have hw := w.inside; simp only [sizeMax_eq] at hr
  have hl := congrArg List.length h
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

private theorem window_sub_bounds {α : Type} {a : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) : r.lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ r.hi ∧
      r.hi ≤ 4294967295 := by
  have hr := r.inside; have hw := w.inside; simp only [sizeMax_eq] at hr
  exact ⟨hw.1, hw.2.1, hw.2.2.1, by omega⟩

private theorem window_sub_bounds_via {α : Type} {a b : Slice α} (r : Window 0 a.toList.length)
    (w : Window 0 b.toList.length) (u : Window w.lo w.hi) (heq : w.lo = r.lo ∧ w.hi = r.hi) :
    r.lo ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside; have hu := u.inside; simp only [sizeMax_eq] at hr
  exact ⟨by omega, hu.2.1, by omega, by omega⟩

private theorem window_sub_bounds_chain {α : Type} {a b : Slice α} (r : Window 0 a.toList.length)
    (w' : Window r.lo r.hi) (w : Window 0 b.toList.length) (u : Window w.lo w.hi)
    (heq : w.lo = w'.lo ∧ w.hi = w'.hi) :
    r.lo ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside; have hw' := w'.inside; have hu := u.inside; simp only [sizeMax_eq] at hr
  exact ⟨by omega, hu.2.1, by omega, by omega⟩

private theorem window_vec_bounds {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hw := w.inside; simp only [sizeMax_eq] at hw
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

private theorem window_sub_vec_bounds {α : Type} {s x : Slice α} (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hr := r.inside; have hw := w.inside; simp only [sizeMax_eq] at hr
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

private theorem take_reader_bounds {α : Type} {s x : Slice α} {lo hi n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (hn : n ≤ w.hi - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hlo : lo = 0) (hhi : hi = w.lo + n - w.lo) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hr := r.inside; have hw := w.inside; simp only [sizeMax_eq] at hr
  by_cases hc : w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length
  · rw [ite_eq_left hc] at ht; rw [ht]; exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [ite_eq_right hc] at ht; rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem window_eq_bounds {α : Type} {a b : Nat} {s x : Slice α} (w : Window a b)
    (hb : b ≤ s.toList.length) (h : x.toList = s.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hw := w.inside
  have hm := slice_le_max s
  have hl : x.toList.length = s.toList.length := congrArg List.length h
  exact ⟨Nat.zero_le _, hw.2.1, by omega, by omega⟩

private theorem take_reader_rest {α : Type} {s x : Slice α} {n : Nat} {r : Window 0
  s.toList.length}
    {w : Window r.lo r.hi} {sa sb ra rb : Nat} {sub : Window sa sb} {rem : Window ra rb}
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hsub : sub.lo = 0 ∧ sub.hi = w.lo + n - w.lo) (hrem : rem.lo = w.lo + n ∧ rem.hi = w.hi)
    (hn : n ≤ w.hi - w.lo) :
    Window.rest x sub = (Window.rest s w).take n ∧
      Window.rest s rem = (Window.rest s w).drop n := by
  have hw := w.inside
  have htake : x.toList = (s.toList.drop w.lo).take n := by
    by_cases hc : w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length
    · rw [ite_eq_left hc] at ht; simp [ht, hc.1, show n = s.toList.length by omega]
    · rw [ite_eq_right hc] at ht; simpa using ht
  constructor
  · change
      (x.toList.drop sub.lo).take (sub.hi - sub.lo) =
        ((s.toList.drop w.lo).take (w.hi - w.lo)).take n
    rw [hsub.1, hsub.2, List.drop_zero, htake, List.take_take, Nat.min_eq_left (by omega),
      List.take_take, Nat.min_eq_left hn]
    simp
  · change
      (s.toList.drop rem.lo).take (rem.hi - rem.lo) =
        ((s.toList.drop w.lo).take (w.hi - w.lo)).drop n
    rw [hrem.1, hrem.2, List.drop_take, List.drop_drop]
    simp [Nat.sub_sub]

private theorem window_rest_eq_of_eq {α : Type} {s1 s2 : Slice α} {lo1 hi1 lo2 hi2 : Nat}
    (w1 : Window lo1 hi1) (w2 : Window lo2 hi2) (hs : s1.toList = s2.toList)
    (hw : w1.lo = w2.lo ∧ w1.hi = w2.hi) : Window.rest s1 w1 = Window.rest s2 w2 := by
  change (s1.toList.drop w1.lo).take (w1.hi - w1.lo) = (s2.toList.drop w2.lo).take (w2.hi - w2.lo)
  rw [hs, hw.1, hw.2]

private theorem lp_err_none {maxLen outLen : Nat} {bs : List UInt8} (hle : maxLen ≤ outLen)
    (h :
      lengthPrefixed maxLen bs = none ∨
        ∃ payload tail, lengthPrefixed maxLen bs = some (payload,
          tail) ∧ outLen < payload.length) :
    lengthPrefixed maxLen bs = none := by
  rcases h with hnone | ⟨payload, tail, hsome, hgt⟩
  · exact hnone
  · obtain ⟨n, _, _, hm, _, rfl, _⟩ := (lengthPrefixed_eq_some _ _ _ _).mp hsome
    rw [List.length_take] at hgt
    omega

private theorem lp_len_le {maxLen : Nat} {bs payload tail : List UInt8}
    (h : lengthPrefixed maxLen bs = some (payload, tail)) : payload.length ≤ maxLen := by
  obtain ⟨n, _, _, hm, _, rfl, _⟩ := (lengthPrefixed_eq_some _ _ _ _).mp h
  rw [List.length_take]; omega

/-! ## Executable RFC 4254 §8 terminal modes validator -/

private def ModesPrefix : Nat → List UInt8 → List UInt8 → Prop
  | 0, xs, rem => rem = xs
  | k + 1, xs, rem =>
    ∃ mid op arg tail,
      ModesPrefix k xs mid ∧
        u8 mid = some (op, tail) ∧
        op ≠ ttyOpEnd ∧ op.toNat ≤ ttyOpMaxArg.toNat ∧ be4 tail = some (arg, rem)

private theorem modesPrefix_len {k : Nat} {xs rem : List UInt8} (h : ModesPrefix k xs rem) :
    xs.length = 5 * k + rem.length := by
  induction k generalizing rem with
  | zero =>
    simp [ModesPrefix] at h; simp [h]
  | succ k ih =>
    obtain ⟨mid, op, arg, tail, hp, hu8, _, _, hbe⟩ := h
    have h1 := ih hp
    have h2 := (u8_eq_some _ _ _).mp hu8
    have h3 := (be4_eq_some _ _ _).mp hbe
    have : tail.length = mid.length - 1 := by simp [h2]
    have : rem.length = tail.length - 4 := by simp [h3.2.2]
    omega

private theorem modesPrefix_step_some {k : Nat} {xs rem : List UInt8} {ms : List TermMode}
    (hp : ModesPrefix k xs rem) (hrem : decodeTermModesFrom rem.length rem = some (ms, [])) :
    ∃ total,
      decodeTermModesFrom xs.length xs = some (total, []) ∧ total.length = k + ms.length := by
  induction k generalizing rem ms with
  | zero =>
    simp [ModesPrefix] at hp
    exact ⟨ms, by simpa [hp] using hrem, by simp⟩
  | succ k ih =>
    obtain ⟨mid, op, arg, tail, hpref, hu8, hne, hle, hbe⟩ := hp
    have hmid_eq := (u8_eq_some _ _ _).mp hu8
    have ⟨h4, _, hrem_eq⟩ := (be4_eq_some _ _ _).mp hbe
    have hmid_len : mid.length = tail.length + 1 := by simp [hmid_eq]
    have hrem_le : rem.length ≤ tail.length := by simp [hrem_eq]
    have hmid_dec :
      decodeTermModesFrom mid.length mid = some (⟨op, UInt32.ofNat arg⟩ :: ms, []) := by
      rw [hmid_len, hmid_eq]
      simp only [decodeTermModesFrom, bindP, u8_cons, hne, ↓reduceIte, hle]
      rw [hbe]
      dsimp only
      rw [← decodeTermModesFrom_fuel_irrel (Nat.le_refl _) hrem_le]
      simp [hrem, pureP]
    obtain ⟨total, htot, hlen⟩ := ih hpref hmid_dec
    exact
      ⟨total, htot, by
        simp at hlen ⊢; omega⟩

private theorem modesPrefix_step_none {k : Nat} {xs rem : List UInt8} (hp : ModesPrefix k xs rem)
    (hrem : decodeTermModesFrom rem.length rem = none) :
    decodeTermModesFrom xs.length xs = none := by
  induction k generalizing rem with
  | zero =>
    simp [ModesPrefix] at hp; simpa [hp] using hrem
  | succ k ih =>
    obtain ⟨mid, op, arg, tail, hpref, hu8, hne, hle, hbe⟩ := hp
    have hmid_eq := (u8_eq_some _ _ _).mp hu8
    have hrem_le : rem.length ≤ tail.length := by
      obtain ⟨_, _, hr⟩ := (be4_eq_some _ _ _).mp hbe; simp [hr]
    have hmid_dec : decodeTermModesFrom mid.length mid = none := by
      have hmid_len : mid.length = tail.length + 1 := by simp [hmid_eq]
      rw [hmid_len, hmid_eq]
      simp only [decodeTermModesFrom, bindP, u8_cons, hne, ↓reduceIte, hle]
      rw [hbe]
      dsimp only
      rw [← decodeTermModesFrom_fuel_irrel (Nat.le_refl _) hrem_le]
      simp [hrem]
    exact ih hpref hmid_dec

-- Validate RFC 4254 §8 encoded terminal modes in `r`, returning the mode count on success and
-- leaving `r` unchanged on error.
public mp def validateTermModes (r : &mut Reader UInt8) ensures
  (∀ n, result = ok n → ∃ ms,
    decodeTermModes r.bytes = some ms ∧ ms.length = n ∧ r'.bytes = []) ∧
    (result = err () → decodeTermModes r.bytes = none) :
  Result Unit usize := do
  if r.len > maxModesLen then
    return err ()
  if r.len == 0 then
    return err ()
  let mut count : usize := 0
  let mut failed : Bool := false
  let mut succeeded : Bool := false
  let maxIter := r.len
  for _ in 0...<min maxIter maxModesLen
      invariant pref _ =>
      count' ≤ maxModesLen ∧
        (if failed' then decodeTermModes r.bytes = none
        else
          if succeeded' then
            ∃ ms, decodeTermModes r.bytes = some ms ∧ ms.length = count' ∧ r'.bytes = []
          else count' = pref.length ∧ ModesPrefix count' r.bytes r'.bytes) do
    if failed then
      break
    if succeeded then
      break
    match readU8 (&mut r) with
    | err _ =>
      failed := true
      break
    | ok op =>
      if op == ttyOpEnd then
        if r.len == 0 then
          succeeded := true
          break
        failed := true
        break
      if op > ttyOpMaxArg then
        failed := true
        break
      match readBE4 (&mut r) with
      | err _ =>
        failed := true
        break
      | ok _ =>
        count := count + 1
  if failed then
    return err ()
  if succeeded then
    return ok count
  return err ()

mp prove validateTermModes by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [validateTermModes.Pre, validateTermModes.Post, readU8.Post, readBE4.Post,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Scalar.toNat, id_eq,
      Nat.zero_add, and_self, ↓reduceIte, sizeMax_eq, decide_eq_true_eq, beq_iff_eq,
      List.length_append, List.length_singleton, reduceCtorEq, false_implies, true_implies] at *
  all_goals try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | (intro n hn; cases hn)
      | (have := r.inside; exfalso; simp only [sizeMax_eq] at this; omega)
      | (have := r.inside; omega)
      | ( have h_in_fn :
            ∀ {P : Unit → Prop} {a b : Nat} {u v : Window a b},
              (∀ e : Unit, P e → u = v) → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
            fun {_ _ _ u _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
          have := h_in_fn h_readU8.2
          have := r.inside
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | ( have h_in_fn :
            ∀ {P : Unit → Prop} {a b : Nat} {u v : Window a b},
              (∀ e : Unit, P e → u = v) → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
            fun {_ _ _ u _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
          have := h_in_fn h_readBE4.2
          have := r.inside
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | ( have h159 : ∀ {op : UInt8},
        ¬decide (159 < op) = true → op.toNat ≤ ttyOpMaxArg.toNat :=
            fun {op} h => by
            simp only [ttyOpMaxArg]
            have hle : ¬159 < op := fun hlt => h (decide_eq_true hlt)
            rw [UInt8.lt_iff_toNat_lt] at hle
            have h159n : (159 : UInt8).toNat = 159 := by decide
            omega
          exact h159 (by assumption))
      | omega
  case post.then =>
    have := r.inside
    have hgt : 256 < r.hi - r.lo := by
      first
      | omega
      | exact of_decide_eq_true h_then
    simp only [decodeTermModes, maxModesLen, sizeMax_eq] at *
    rw [ite_eq_right
        (by
          rw [Window.rest_length_of_slice]; omega)]
    exact ⟨fun _ => trivial, rfl⟩
  case post.else.then =>
    simp [decodeTermModes, within, failP, Window.rest_empty r_data r (by omega),
      decodeTermModesFrom]
  case loop_entry.else.else =>
    refine ⟨by omega, ?_⟩
    exact ⟨rfl, rfl⟩
  case loop_step.else.else.then =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    by_cases hf : failed' = true
    · rw [if_pos hf] at hinv' ⊢
      exact ⟨hcnt, hinv'⟩
    · rw [if_neg hf] at hinv' ⊢
      by_cases hs : succeeded' = true
      · rw [if_pos hs] at hinv' ⊢
        exact ⟨hcnt, hinv'⟩
      · rw [if_neg hs] at hinv' ⊢
        obtain ⟨hce, hpref⟩ := hinv'
        have hlen := modesPrefix_len hpref
        have hrl : (Window.rest r_data r).length = r.hi - r.lo :=
          Window.rest_length_of_slice r_data r
        simp only [Window.rest] at hrl
        rw [hrl] at hlen
        have hge : r.hi - r.lo ≤ cur := of_decide_eq_true h_then
        omega
  case loop_step.else.else.else.then =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    have hf : failed' = true := by simpa using h_then
    rw [if_pos hf] at hinv' ⊢
    exact ⟨hcnt, hinv'⟩
  case loop_step.else.else.else.else.then =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    have hf : ¬failed' = true := by simpa using h_else_4
    have hs : succeeded' = true := by simpa using h_then
    rw [if_neg hf, if_pos hs] at hinv' ⊢
    exact ⟨hcnt, hinv'⟩
  case loop_step.else.else.else.else.else.err =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    have hf : ¬failed' = true := by simpa using h_else_4
    have hs : ¬succeeded' = true := by simpa using h_else_5
    rw [if_neg hf, if_neg hs] at hinv'
    obtain ⟨_, hpref⟩ := hinv'
    have _ := Window.rest_length_of_slice r_data r
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    refine ⟨by omega, ?_⟩
    have hle256 : r.hi - r.lo ≤ 256 := by
      first
      | omega
      | exact Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    rw [decodeTermModes,
      ite_eq_left
        (by
          rw [Window.rest_length_of_slice]; dsimp only [maxModesLen]; omega)]
    have hnone := h_readU8.1.2 h_err
    rw [hrest_eq (by assumption) (by assumption)] at hnone
    have hnil : Window.rest r_data r' = [] := (u8_eq_none _).mp hnone
    have : decodeTermModesFrom (Window.rest r_data r').length (Window.rest r_data r') = none := by
      rw [hnil]
      rfl
    have hmn : decodeTermModesFrom (Window.rest r_data r).length (Window.rest r_data r) = none :=
      modesPrefix_step_none hpref this
    simp only [Window.rest, List.length_take, List.length_drop] at hmn
    rw [within, List.length_take, List.length_drop, hmn]
  case loop_step.else.else.else.else.else.ok.then.then =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    have hf : ¬failed' = true := by simpa using h_else_4
    have hs : ¬succeeded' = true := by simpa using h_else_5
    rw [if_neg hf, if_neg hs] at hinv'
    obtain ⟨_, hpref⟩ := hinv'
    have _ := Window.rest_length_of_slice r_data r
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    have hrest_eq2 :
      ∀ {s : Slice UInt8} {a b c d : Nat} {v : Window a b} {w' : Window c d},
        s.toList = r_data.toList →
          w'.lo = v.lo ∧ w'.hi = v.hi → Window.rest s v = Window.rest r_data w' :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    have hnil_fn : ∀ {u : Window r.lo r.hi}, u.hi - u.lo = 0 → Window.rest r_data u = [] :=
      fun {u} hu =>
      Window.rest_empty r_data u
        (by
          have := u.inside; omega)
    have hnil := hnil_fn (by omega)
    have hu8 := h_readU8.1.1 _ h_ok
    have hcons := (u8_eq_some _ _ _).mp hu8
    have hrem :
      decodeTermModesFrom (Window.rest r_data r').length (Window.rest r_data r') =
        some ([], []) := by
      have e1 : Window.rest _ _ = Window.rest r_data r' := hrest_eq (by assumption) (by assumption)
      have e2 : Window.rest _ _ = Window.rest r_data w := hrest_eq2 (by assumption) (by assumption)
      rw [← e1, hcons, e2, hnil, List.length_singleton, decodeTermModesFrom]
      simp only [bindP, u8_cons, h_then, ↓reduceIte, seqRightP, eofP, pureP]
    obtain ⟨total, htot, hlen⟩ := modesPrefix_step_some hpref hrem
    refine ⟨by omega, ?_⟩
    rw [if_neg hf]
    refine
      ⟨total, ?_, by
        simp at hlen; omega, hnil⟩
    have hle256 : r.hi - r.lo ≤ 256 := by
      first
      | omega
      | exact Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    rw [decodeTermModes,
      ite_eq_left
        (by
          rw [Window.rest_length_of_slice]; dsimp only [maxModesLen]; omega),
      within_some]
    exact htot
  case loop_step.else.else.else.else.else.ok.then.else =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    have hf : ¬failed' = true := by simpa using h_else_4
    have hs : ¬succeeded' = true := by simpa using h_else_5
    rw [if_neg hf, if_neg hs] at hinv'
    obtain ⟨_, hpref⟩ := hinv'
    have _ := Window.rest_length_of_slice r_data r
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    have hu8 := h_readU8.1.1 _ h_ok
    have hcons := (u8_eq_some _ _ _).mp hu8
    have _ : Window.rest r_data w ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      have hlen_sub :
        ∀ {a b : Nat} (v : Window a b),
          v.hi ≤ r_data.toList.length → (Window.rest r_data v).length = v.hi - v.lo :=
        fun v hv => by
        have := v.inside; simp only [Window.rest, List.length_take, List.length_drop]; omega
      have := w.inside
      have := r.inside
      simp only [sizeMax_eq, List.length_nil] at *
      rw [hlen_sub w (by omega)] at hlen
      omega
    have hrem :
      decodeTermModesFrom (Window.rest r_data r').length (Window.rest r_data r') = none := by
      have e1 : Window.rest _ _ = Window.rest r_data r' := hrest_eq (by assumption) (by assumption)
      rw [← e1, hcons]
      have hsub_eq :
        ∀ {s : Slice UInt8} {a b : Nat} {u : Window a b},
          s.toList = r_data.toList →
            w.lo = u.lo ∧ w.hi = u.hi → Window.rest s u = Window.rest r_data w :=
        fun hs ⟨hl, hh⟩ => by simp only [Window.rest, hs, hl, hh]
      rw [hsub_eq (by assumption) (by assumption)]
      have htl_len : 0 < (Window.rest r_data w).length := by
        have := w.inside
        have := r.inside
        have hlen_sub : (Window.rest r_data w).length = w.hi - w.lo := by
          simp only [Window.rest, List.length_take, List.length_drop]
          omega
        omega
      cases htl : Window.rest r_data w with
      | nil => simp [htl] at htl_len
      | cons _ _ =>
        rw [List.length_cons, decodeTermModesFrom]
        simp only [bindP, u8_cons, h_then, ↓reduceIte, seqRightP, eofP]
    refine ⟨by omega, ?_⟩
    have hle256 : r.hi - r.lo ≤ 256 := by
      first
      | omega
      | exact Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    rw [decodeTermModes,
      ite_eq_left
        (by
          rw [Window.rest_length_of_slice]; dsimp only [maxModesLen]; omega)]
    have hmn : decodeTermModesFrom (Window.rest r_data r).length (Window.rest r_data r) = none :=
      modesPrefix_step_none hpref hrem
    simp only [Window.rest, List.length_take, List.length_drop] at hmn
    rw [within, List.length_take, List.length_drop, hmn]
  case loop_step.else.else.else.else.else.ok.else.then =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    have hf : ¬failed' = true := by simpa using h_else_4
    have hs : ¬succeeded' = true := by simpa using h_else_5
    rw [if_neg hf, if_neg hs] at hinv'
    obtain ⟨_, hpref⟩ := hinv'
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    have hcons := (u8_eq_some _ _ _).mp (h_readU8.1.1 _ h_ok)
    have hgt_fn : ∀ {op : UInt8}, 159 < op → ttyOpMaxArg.toNat < op.toNat := fun h => by
      rw [UInt8.lt_iff_toNat_lt] at h
      simpa only [ttyOpMaxArg] using h
    have hne0_fn : ∀ {op : UInt8},
      ¬op = 0 → op ≠ ttyOpEnd := fun h => by simpa [ttyOpEnd] using h
    have hrem :
      decodeTermModesFrom (Window.rest r_data r').length (Window.rest r_data r') = none := by
      rw [← hrest_eq (by assumption) (by assumption), hcons, List.length_cons,
        decodeTermModesFrom]
      simp only [bindP, u8_cons, hne0_fn h_else_6, ↓reduceIte]
      have := hgt_fn h_then
      rw [if_neg (by omega)]
      rfl
    refine ⟨by omega, ?_⟩
    have hle256 : r.hi - r.lo ≤ 256 := Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    rw [decodeTermModes,
      ite_eq_left
        (by
          rw [Window.rest_length_of_slice]; dsimp only [maxModesLen]; omega)]
    have hmn := modesPrefix_step_none hpref hrem
    simp only [List.length_take, List.length_drop] at hmn
    rw [within, List.length_take, List.length_drop, hmn]
  case loop_step.else.else.else.else.else.ok.else.else.err =>
    obtain ⟨hcnt, hinv'⟩ := hinv
    have hf : ¬failed' = true := by simpa using h_else_4
    have hs : ¬succeeded' = true := by simpa using h_else_5
    rw [if_neg hf, if_neg hs] at hinv'
    obtain ⟨_, hpref⟩ := hinv'
    have hrest_eq :
      ∀ {s : Slice UInt8} {lo1 hi1 lo2 hi2 : Nat} {u : Window lo1 hi1} {v : Window lo2 hi2},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    have hrest_r :
      ∀ {s : Slice UInt8} {lo1 hi1 lo2 hi2 : Nat} {u : Window lo1 hi1} {v : Window lo2 hi2},
        s.toList = r_data.toList →
          v.lo = u.lo ∧ v.hi = u.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    have _ := (u8_eq_some _ _ _).mp (h_readU8.1.1 _ h_ok)
    have hne0_fn : ∀ {op : UInt8},
      ¬op = 0 → op ≠ ttyOpEnd := fun h => by simpa [ttyOpEnd] using h
    have hle159 : ∀ {op : UInt8},
      ¬159 < op → op.toNat ≤ ttyOpMaxArg.toNat := fun {op} h => by
      rw [UInt8.lt_iff_toNat_lt] at h
      have h159n : (159 : UInt8).toNat = 159 := by decide
      simp only [ttyOpMaxArg]
      omega
    have hbe_none := h_readBE4.1.2 h_err
    have hrem :
      decodeTermModesFrom (Window.rest r_data r').length (Window.rest r_data r') = none := by
      have hu1 := h_readU8.1.1 _ h_ok
      rw [hrest_eq (by assumption) (by assumption)] at hu1
      have hcons1 := (u8_eq_some _ _ _).mp hu1
      rw [hcons1, List.length_cons, decodeTermModesFrom]
      simp only [bindP, u8_cons, hne0_fn h_else_6, ↓reduceIte, hle159 h_else_7]
      rw [hrest_eq (by assumption) (by assumption)] at hbe_none
      rw [hrest_r (by assumption) (by assumption), hbe_none]
    refine ⟨by omega, ?_⟩
    have hle256 : r.hi - r.lo ≤ 256 := Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    rw [decodeTermModes,
      ite_eq_left
        (by
          rw [Window.rest_length_of_slice]; dsimp only [maxModesLen]; omega)]
    have hmn := modesPrefix_step_none hpref hrem
    simp only [List.length_take, List.length_drop] at hmn
    rw [within, List.length_take, List.length_drop, hmn]
  case loop_step.else.else.else.else.else.ok.else.else.ok =>
    obtain ⟨_, hinv'⟩ := hinv
    have hf : ¬failed' = true := by simpa using h_else_4
    have hs : ¬succeeded' = true := by simpa using h_else_5
    rw [if_neg hf, if_neg hs] at hinv'
    obtain ⟨hce, hpref⟩ := hinv'
    have hrest_eq :
      ∀ {s : Slice UInt8} {lo1 hi1 lo2 hi2 : Nat} {u : Window lo1 hi1} {v : Window lo2 hi2},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    have h_rhs :
      ∀ {α : Type} {f : List UInt8 →
        Option (α × List UInt8)} {a : List UInt8} {s : Slice UInt8}
        {x : α} {l1 h1 l2 h2 : Nat} {u : Window l1 h1} {v : Window l2 h2},
        f a = some (x, Window.rest s u) →
          s.toList = r_data.toList →
          v.lo = u.lo ∧ v.hi = u.hi → f a = some (x, Window.rest r_data v) :=
      fun hf hs ⟨hl, hh⟩ => by simpa only [Window.rest, hs, hl, hh] using hf
    have hu8_r := h_rhs (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [hrest_eq (by assumption) (by assumption)] at hu8_r
    have hbe_r := h_rhs (h_readBE4.1.1 _ h_ok_2).1 (by assumption) (by assumption)
    rw [hrest_eq (by assumption) (by assumption)] at hbe_r
    have hne0_fn : ∀ {op : UInt8},
      ¬op = 0 → op ≠ ttyOpEnd := fun h => by simpa [ttyOpEnd] using h
    have hle159_fn : ∀ {op : UInt8},
      ¬159 < op → op.toNat ≤ ttyOpMaxArg.toNat := fun {op} h => by
      rw [UInt8.lt_iff_toNat_lt] at h
      have h159n : (159 : UInt8).toNat = 159 := by decide
      simp only [ttyOpMaxArg]
      omega
    have _ := modesPrefix_len hpref
    have hrl := Window.rest_length_of_slice r_data r
    have _ : r.hi - r.lo ≤ 256 := Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    simp only [Window.rest] at hrl
    refine ⟨by omega, ?_⟩
    rw [if_neg hf, if_neg hs]
    exact
      ⟨by
        simp; omega, ⟨_, _, _, _, hpref, hu8_r, hne0_fn h_else_6, hle159_fn h_else_7, hbe_r⟩⟩
  case
    loop_step.else.else.else.else.else =>
    have h_in_fn : ∀ {a b : Nat} (u : Window a b),
      a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b := fun u =>
      ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
    have := h_in_fn (by assumption : Window _ _)
    have := r.inside
    have := r'.inside
    try omega
  case obligation.loop_step.else.else.else.else.else.ok.then =>
    exfalso
    have hw_in : ∀ {a b : Nat} (u : Window a b), u.lo ≤ u.hi := fun u => u.inside.2.1
    exact absurd (hw_in (by assumption : Window r.lo r.hi)) (by assumption)
  case
    loop_step.else.else.else.else.else.ok.else.else =>
    have h_bd :
      ∀ {α : Type} {f : List UInt8 →
        Option (α × List UInt8)} {s : Slice UInt8} {a b c d : Nat}
        {u : Window a b} {v : Window c d} {x : α},
        f (Window.rest s u) = some (x, Window.rest s v) →
          a ≤ u.lo ∧ u.hi ≤ b ∧ c ≤ v.lo ∧ v.lo ≤ v.hi ∧ v.hi ≤ d :=
      fun {_ _ _ _ _ _ _ u v _} _ =>
      ⟨u.inside.1, u.inside.2.2.1, v.inside.1, v.inside.2.1, v.inside.2.2.1⟩
    have := h_bd (h_readU8.1.1 _ h_ok)
    have h_be_in :
      ∀ {a b : Nat} {u v : Window a b} {P : Unit → Prop},
        (∀ e, P e → u = v) → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
      fun {_ _ u _ _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
    have := h_be_in h_readBE4.2
    have := r.inside
    have := r'.inside
    simp only [sizeMax_eq] at *
    omega
  case loop_exit.else.else.then =>
    have hf : failed' = true := by simpa using h_then
    have hinv' := hinv.2
    rw [if_pos hf] at hinv'
    exact ⟨fun _ => trivial, hinv'⟩
  case loop_exit.else.else.else.then =>
    have hf : ¬failed' = true := by simpa using h_else_3
    have hs : succeeded' = true := by simpa using h_then
    have hinv' := hinv.2
    rw [if_neg hf, if_pos hs] at hinv'
    exact
      ⟨fun n hn => by
        cases hn; exact hinv', trivial⟩
  case loop_exit.else.else.else.else =>
    have hf : ¬failed' = true := by simpa using h_else_3
    have hs : ¬succeeded' = true := by simpa using h_else_4
    have hinv' := hinv.2
    rw [if_neg hf, if_neg hs] at hinv'
    obtain ⟨hce, hpref⟩ := hinv'
    have hlen := modesPrefix_len hpref
    have hrl : (Window.rest r_data r).length = r.hi - r.lo := Window.rest_length_of_slice r_data r
    simp only [Window.rest] at hrl
    rw [hrl] at hlen
    have h256 : ({ lo := 0, hi := 256 } : Range Nat).toList.length = 256 := length_range_usize 256
    have hlo : r.hi - r.lo ≤ 256 := Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    omega

/-! ## Executable RFC 4254 §6 channel request decoder and encoder -/

private mp def atomic readSshBool (r : &mut Reader UInt8) ensures
  (∀ b, result = ok b → sshBool r.bytes = some (b, r'.bytes)) ∧
    (result = err () → sshBool r.bytes = none) :
  Result Unit Bool := do
  if r.len == 0 then
    return err ()
  let b := r[0]
  if b == 0 then
    r.advance 1
    return ok false
  if b == 1 then
    r.advance 1
    return ok true
  return err ()

mp prove readSshBool by
  mp_vcgen
  all_goals
    simp only [readSshBool.Pre, sshBool, bindP, Window.start_lo, Window.start_hi, Scalar.toNat,
      id_eq, Nat.zero_add, Nat.add_zero, sizeMax_eq, beq_iff_eq, and_true, reduceCtorEq,
      false_implies, true_implies] at *
  all_goals
    try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      |
        (have := r.inside;
         exact
           ⟨by omega, by omega, by omega, by
             simp only [sizeMax_eq] at this; omega⟩)
      | (have := r.inside; exfalso; simp only [sizeMax_eq] at this; omega)
      | (have := r.inside; omega)
      | omega
  case post.then => exact by simp [Window.rest_empty r_data r (by omega), u8]
  all_goals
    have hpos : 0 < (Window.rest r_data r).length := by
      rw [Window.rest_length_of_slice]
      omega
    have h0 : r.lo < r_data.toList.length := by
      have := r.inside
      omega
    have hrest :
      Window.rest r_data r = r_data.toVector[r.lo]'h0 :: (Window.rest r_data r).drop 1 := by
      cases hr : Window.rest r_data r with
      | nil => simp [hr] at hpos
      | cons x
        xs =>
        have he : r_data.toVector[r.lo]'h0 = x := by
          have := r.inside
          have hcons : r_data.toList[r.lo]'h0 = x := by
            have := congrArg List.head? hr
            rw [Window.rest, List.head?_take, List.head?_drop] at this
            simp [List.getElem?_eq_getElem h0] at this
            exact this.2
          simpa [Slice.toVector] using hcons
        simp [he]
  case
    post.else.then =>
    have hdrop :
      ∀ (u : Window r.lo r.hi),
        u.lo = r.lo + 1 → u.hi = r.hi → Window.rest r_data u = (Window.rest r_data r).drop 1 :=
      fun u hl hh => Window.rest_advance r_data r u 1 hl hh
    have hdw := hdrop (by assumption) (by omega) (by omega)
    simp only [Window.rest] at hrest hdw ⊢
    rw [hrest]
    simp [u8, h_then, hdw, pureP]
  case
    post.else.else.then =>
    have hdrop :
      ∀ (u : Window r.lo r.hi),
        u.lo = r.lo + 1 → u.hi = r.hi → Window.rest r_data u = (Window.rest r_data r).drop 1 :=
      fun u hl hh => Window.rest_advance r_data r u 1 hl hh
    have hdw := hdrop (by assumption) (by omega) (by omega)
    simp only [Window.rest] at hrest hdw ⊢
    rw [hrest]
    simp [u8, h_then, hdw, pureP]
  case post.else.else.else =>
    simp only [Window.rest] at hrest ⊢
    rw [hrest]
    simp [u8, h_else_2, h_else_3, failP]

private mp def atomic readSshU32 (r : &mut Reader UInt8) ensures
  (∀ v, result = ok v → sshU32 r.bytes = some (v, r'.bytes)) ∧
    (result = err () → sshU32 r.bytes = none) :
  Result Unit UInt32 := do
  match readBE4 (&mut r) with
  | err _ =>
    return err ()
  | ok v =>
    return ok v.toUInt32

mp prove readSshU32 by
  mp_vcgen
  all_goals
    simp only [readSshU32.Pre, readSshU32.Post, readBE4.Pre, readBE4.Post, sshU32, u32BE, mapP,
      Window.start_lo, Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte,
      sizeMax_eq, and_true, reduceCtorEq, false_implies, true_implies] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | ( have h_in_fn :
            ∀ {P : Unit → Prop} {a b : Nat} {u v : Window a b},
              (∀ e : Unit, P e → u = v) → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
            fun {_ _ _ u _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
          have hb := h_in_fn h_readBE4.2
          have hr := r.inside
          simp only [sizeMax_eq] at hr
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | ( have hlt := UInt64.lt_iff_toNat_lt.mp (h_readBE4.1.1 _ h_ok).2
          exact absurd hlt (by assumption))
      | (intro v hv; cases hv)
  case post.err =>
    have h0 := h_readBE4.1.2 h_err
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length},
        s.toList = r_data.toList →
          u.lo = r.lo ∧ u.hi = r.hi → Window.rest s u = Window.rest r_data r :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    rw [hrest_eq (by assumption) (by assumption)] at h0
    simp only [Window.rest] at h0
    refine ⟨⟨fun _ => trivial, by rw [h0]⟩, fun _ => ?_⟩
    have hb := h_readBE4.2 _ h_err
    have hwin_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window u.lo u.hi},
        u.lo = r.lo ∧ u.hi = r.hi → v = u.start → w.lo = v.lo ∧
          w.hi = v.hi → w = r.start := by
      intro s u v ⟨hlo1, hhi1⟩ hv ⟨hlo2, hhi2⟩
      have h1 : w.lo = r.lo := by rw [hlo2, hv, Window.start_lo, hlo1]
      have h2 : w.hi = r.hi := by rw [hhi2, hv, Window.start_hi, hhi1]
      cases w; cases r; dsimp only at h1 h2; simp only [Window.start, h1, h2]
    exact hwin_eq (by assumption) hb (by assumption)
  case post.ok =>
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    have hbe_rw :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window u.lo u.hi} {n : Nat},
        be4 (Window.rest s u) = some (n, Window.rest s v) →
          s.toList = r_data.toList →
          u.lo = r.lo ∧ u.hi = r.hi →
          w.lo = v.lo ∧ w.hi = v.hi →
          be4 (Window.rest r_data r) = some (n, Window.rest r_data w) := by
      intro s u v n hb hs ⟨hl1, hh1⟩ ⟨hl2, hh2⟩
      simp only [Window.rest, hs, hl1, hh1, hl2, hh2] at hb ⊢
      exact hb
    have hbe' := hbe_rw hbe (by assumption) (by assumption) (by assumption)
    simp only [Window.rest] at hbe'
    rw [hbe']
    have hto : ∀ (u : UInt64), u.toUInt32 = UInt32.ofNat u.toNat := fun u =>
      UInt32.toNat_inj.mp (by simp only [UInt64.toNat_toUInt32, UInt32.toNat_ofNat'])
    rw [hto]
    exact
      ⟨fun _ hv => by
        cases hv; rfl, fun _ => trivial⟩

private mp def classifyReqType (r : &mut Reader UInt8) ensures
  (∀ k,
      result = ok k →
        (k = reqKindPtyReq ∧ r.bytes = (#b"pty-req").toList) ∨
          (k = reqKindWindowChange ∧ r.bytes = (#b"window-change").toList) ∨
          (k = reqKindShell ∧ r.bytes = (#b"shell").toList) ∨
          (k = reqKindExec ∧ r.bytes = (#b"exec").toList) ∨
          (k = reqKindSubsystem ∧ r.bytes = (#b"subsystem").toList) ∨
          (k = reqKindEnv ∧ r.bytes = (#b"env").toList)) ∧
    (result = err () →
      r.bytes ≠ (#b"pty-req").toList ∧
        r.bytes ≠ (#b"window-change").toList ∧
        r.bytes ≠ (#b"shell").toList ∧
        r.bytes ≠ (#b"exec").toList ∧
        r.bytes ≠ (#b"subsystem").toList ∧ r.bytes ≠ (#b"env").toList) :
  Result Unit UInt8 := do
  if readerEq (&mut r) (&"pty-req") then
    return ok reqKindPtyReq
  if readerEq (&mut r) (&"window-change") then
    return ok reqKindWindowChange
  if readerEq (&mut r) (&"shell") then
    return ok reqKindShell
  if readerEq (&mut r) (&"exec") then
    return ok reqKindExec
  if readerEq (&mut r) (&"subsystem") then
    return ok reqKindSubsystem
  if readerEq (&mut r) (&"env") then
    return ok reqKindEnv
  return err ()

mp prove classifyReqType by
  mp_vcgen
  all_goals
    simp only [classifyReqType.Pre, classifyReqType.Post, readerEq.Pre, readerEq.Post,
      Window.start_lo, Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte,
      sizeMax_eq, and_true, reduceCtorEq, false_implies, true_implies] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact slice_le_max _
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      |
        exact
          ⟨r.inside.2.1,
            Nat.le_trans r.inside.2.2.1 (by simpa [sizeMax_eq] using r.inside.2.2.2)⟩
      | omega
  all_goals try simp_all [Window.rest]
  all_goals
    exact ⟨r.inside.2.1,
      Nat.le_trans r.inside.2.2.1 (by simpa [sizeMax_eq] using r.inside.2.2.2)⟩

private mp def decodePtyBody (r : &mut Reader UInt8) (ch : UInt32) (wr : Bool)
  (str1Out str2Out : &mut [UInt8]) requires
  maxReqStr1Len ≤ str1Out.len ∧ maxReqStr2Len ≤ str2Out.len ensures
  (∀ d,
      result = ok d →
        parseChannelReqBody (#b"pty-req").toList wr r.bytes =
            some
              ((d.toSpec (str1Out'.toList.take d.str1Len) (str2Out'.toList.take d.str2Len)).req,
                r'.bytes) ∧
          d.recipientChannel.toNat = ch ∧
          d.kind = reqKindPtyReq ∧ d.str1Len ≤ maxTermLen ∧ d.str2Len ≤ maxModesLen) ∧
    (result = err () → parseChannelReqBody (#b"pty-req").toList wr r.bytes = none) :
  Result Unit ChannelReqData := do
  match readLengthPrefixed (&mut r) maxTermLen (&mut str1Out) with
  | err _ =>
    return err ()
  | ok termLen =>
    match readSshU32 (&mut r) with
    | err _ =>
      return err ()
    | ok cols =>
      match readSshU32 (&mut r) with
      | err _ =>
        return err ()
      | ok rows =>
        match readSshU32 (&mut r) with
        | err _ =>
          return err ()
        | ok xpix =>
          match readSshU32 (&mut r) with
          | err _ =>
            return err ()
          | ok ypix =>
            match readLengthPrefixed (&mut r) maxModesLen (&mut str2Out) with
            | err _ =>
              return err ()
            | ok modesLen =>
              return ok ⟨ch, reqKindPtyReq, wr, cols, rows, xpix, ypix, termLen, modesLen⟩

mp prove decodePtyBody by
  mp_vcgen
  all_goals
    simp only [decodePtyBody.Pre, decodePtyBody.Post, readLengthPrefixed.Pre,
      readLengthPrefixed.Post, readSshU32.Pre, readSshU32.Post, parseChannelReqBody, bindP, pureP,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact slice_len_eq (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | ( have _ := slice_len_eq (by assumption : _ = str1Out.toList)
          have _ := slice_len_eq (by assumption : _ = str2Out.toList)
          exact ⟨by omega, by omega⟩)
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_bounds_via _ _ _ (by assumption)
      | exact window_sub_bounds_chain _ _ _ _ (by assumption)
      | (intro d hd; cases hd)
      | omega
  all_goals
    try
      have _ :
        ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d},
          s.toList = r_data.toList →
            u.lo = v.lo ∧ u.hi = v.hi →
            List.take (u.hi - u.lo) (List.drop u.lo s.toList) =
              List.take (v.hi - v.lo) (List.drop v.lo r_data.toList) :=
        fun hs ⟨hl, hh⟩ => by rw [hs, hl, hh]
  case
    post.err =>
    have hxlen : 64 ≤ x.toList.length := by
      have heq : x.toList = str1Out.toList := by assumption
      rw [heq]; omega
    have hn := lp_err_none hxlen (h_readLengthPrefixed.1.2 h_err)
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    simp_all only [Window.rest]
  case post.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    have h2 := h_readSshU32.1.2 h_err
    simp only [Window.rest] at h1 h2 ⊢
    mp_split_hyps
    simp_all only []
  case post.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    have h2 := h_readSshU32.1.1 _ h_ok_2
    have h3 := h_readSshU32_2.1.2 h_err
    simp only [Window.rest] at h1 h2 h3 ⊢
    mp_split_hyps
    simp_all only []
  case post.ok.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    have h2 := h_readSshU32.1.1 _ h_ok_2
    have h3 := h_readSshU32_2.1.1 _ h_ok_3
    have h4 := h_readSshU32_3.1.2 h_err
    simp only [Window.rest] at h1 h2 h3 h4 ⊢
    mp_split_hyps
    simp_all only []
  case post.ok.ok.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    have h2 := h_readSshU32.1.1 _ h_ok_2
    have h3 := h_readSshU32_2.1.1 _ h_ok_3
    have h4 := h_readSshU32_3.1.1 _ h_ok_4
    have h5 := h_readSshU32_4.1.2 h_err
    simp only [Window.rest] at h1 h2 h3 h4 h5 ⊢
    mp_split_hyps
    simp_all only []
  case
    post.ok.ok.ok.ok.ok.err =>
    have hxlen : 256 ≤ x.toList.length := by
      have heq : x.toList = str2Out.toList := by assumption
      rw [heq]; omega
    have hn := lp_err_none hxlen (h_readLengthPrefixed_2.1.2 h_err)
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    have h2 := h_readSshU32.1.1 _ h_ok_2
    have h3 := h_readSshU32_2.1.1 _ h_ok_3
    have h4 := h_readSshU32_3.1.1 _ h_ok_4
    have h5 := h_readSshU32_4.1.1 _ h_ok_5
    simp only [Window.rest] at h1 h2 h3 h4 h5 hn ⊢
    mp_split_hyps
    simp_all only []
  case post.ok.ok.ok.ok.ok.ok =>
    obtain ⟨hl1, hm1, _⟩ := h_readLengthPrefixed.1.1 _ h_ok
    obtain ⟨hl2, hm2, _⟩ := h_readLengthPrefixed_2.1.1 _ h_ok_6
    refine ⟨fun d hd => ?_, (fun h => nomatch h)⟩
    injection hd with hd'; subst hd'
    refine ⟨?_, rfl, rfl, hm1, hm2⟩
    have h2 := h_readSshU32.1.1 _ h_ok_2
    have h3 := h_readSshU32_2.1.1 _ h_ok_3
    have h4 := h_readSshU32_3.1.1 _ h_ok_4
    have h5 := h_readSshU32_4.1.1 _ h_ok_5
    simp only [Window.rest] at hl1 hl2 h2 h3 h4 h5 ⊢
    mp_split_hyps
    simp_all only [ChannelReqData.toSpec, ↓reduceIte]

private mp def decodeWindowChangeBody (r : &mut Reader UInt8) (ch : UInt32) (wr : Bool) ensures
  (∀ d,
      result = ok d →
        parseChannelReqBody (#b"window-change").toList wr r.bytes =
            some ((d.toSpec [] []).req, r'.bytes) ∧
          d.recipientChannel.toNat = ch ∧
          d.kind = reqKindWindowChange ∧ d.str1Len = 0 ∧ d.str2Len = 0) ∧
    (result = err () → parseChannelReqBody (#b"window-change").toList wr r.bytes = none) :
  Result Unit ChannelReqData := do
  if wr then
    return err ()
  match readSshU32 (&mut r) with
  | err _ =>
    return err ()
  | ok cols =>
    match readSshU32 (&mut r) with
    | err _ =>
      return err ()
    | ok rows =>
      match readSshU32 (&mut r) with
      | err _ =>
        return err ()
      | ok xpix =>
        match readSshU32 (&mut r) with
        | err _ =>
          return err ()
        | ok ypix =>
          return ok ⟨ch, reqKindWindowChange, false, cols, rows, xpix, ypix, 0, 0⟩

mp prove decodeWindowChangeBody by
  mp_vcgen
  all_goals
    simp only [decodeWindowChangeBody.Pre, decodeWindowChangeBody.Post, readSshU32.Pre,
      readSshU32.Post, parseChannelReqBody, bindP, seqRightP, guardP, pureP,
      show (#b"window-change").toList ≠ (#b"pty-req").toList by decide, Window.start_lo,
      Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_bounds_via _ _ _ (by assumption)
      | exact window_sub_bounds_chain _ _ _ _ (by assumption)
      | (intro d hd; cases hd)
  all_goals
    try
      have _ :
        ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d},
          s.toList = r_data.toList →
            u.lo = v.lo ∧ u.hi = v.hi →
            List.take (u.hi - u.lo) (List.drop u.lo s.toList) =
              List.take (v.hi - v.lo) (List.drop v.lo r_data.toList) :=
        fun hs ⟨hl, hh⟩ => by rw [hs, hl, hh]
  case post.then => exact ⟨(fun _ h => nomatch h), fun _ => by simp [h_then]⟩
  case post.else.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readSshU32.1.2 h_err
    simp only [Window.rest] at h1 ⊢
    mp_split_hyps
    simp_all only [Bool.not_false, ↓reduceIte]
  case post.else.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readSshU32.1.1 _ h_ok
    have h2 := h_readSshU32_2.1.2 h_err
    simp only [Window.rest] at h1 h2 ⊢
    mp_split_hyps
    simp_all only [Bool.not_false, ↓reduceIte]
  case post.else.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readSshU32.1.1 _ h_ok
    have h2 := h_readSshU32_2.1.1 _ h_ok_2
    have h3 := h_readSshU32_3.1.2 h_err
    simp only [Window.rest] at h1 h2 h3 ⊢
    mp_split_hyps
    simp_all only [Bool.not_false, ↓reduceIte]
  case post.else.ok.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readSshU32.1.1 _ h_ok
    have h2 := h_readSshU32_2.1.1 _ h_ok_2
    have h3 := h_readSshU32_3.1.1 _ h_ok_3
    have h4 := h_readSshU32_4.1.2 h_err
    simp only [Window.rest] at h1 h2 h3 h4 ⊢
    mp_split_hyps
    simp_all only [Bool.not_false, ↓reduceIte]
  case post.else.ok.ok.ok.ok =>
    refine ⟨fun d hd => ?_, (fun h => nomatch h)⟩
    injection hd with hd'; subst hd'
    have h1 := h_readSshU32.1.1 _ h_ok
    have h2 := h_readSshU32_2.1.1 _ h_ok_2
    have h3 := h_readSshU32_3.1.1 _ h_ok_3
    have h4 := h_readSshU32_4.1.1 _ h_ok_4
    simp only [Window.rest] at h1 h2 h3 h4 ⊢
    mp_split_hyps
    simp_all only [ChannelReqData.toSpec, Bool.not_false, reqKindPtyReq, reqKindWindowChange,
      show (2 : UInt8) ≠ 1 by decide, ↓reduceIte, and_self]

private mp def decodeChannelReqBodyExec (r : &mut Reader UInt8) (ch : UInt32) (kind : UInt8)
  (wr : Bool) (reqTypeBytes : &[UInt8]) (str1Out str2Out : &mut [UInt8]) requires
  maxReqStr1Len ≤ str1Out.len ∧
    maxReqStr2Len ≤ str2Out.len ∧
    ((kind = reqKindPtyReq.toNat ∧ reqTypeBytes.toList = (#b"pty-req").toList) ∨
      (kind = reqKindWindowChange.toNat ∧ reqTypeBytes.toList = (#b"window-change").toList) ∨
      (kind = reqKindShell.toNat ∧ reqTypeBytes.toList = (#b"shell").toList) ∨
      (kind = reqKindExec.toNat ∧ reqTypeBytes.toList = (#b"exec").toList) ∨
      (kind = reqKindSubsystem.toNat ∧ reqTypeBytes.toList = (#b"subsystem").toList) ∨
      (kind = reqKindEnv.toNat ∧ reqTypeBytes.toList = (#b"env").toList)) ensures
  (∀ d,
      result = ok d →
        parseChannelReqBody reqTypeBytes.toList wr r.bytes =
            some
              ((d.toSpec (str1Out'.toList.take d.str1Len) (str2Out'.toList.take d.str2Len)).req,
                r'.bytes) ∧
          d.recipientChannel.toNat = ch ∧ d.str1Len ≤ maxReqStr1Len ∧
            d.str2Len ≤ maxReqStr2Len) ∧
    (result = err () → parseChannelReqBody reqTypeBytes.toList wr r.bytes = none) :
  Result Unit ChannelReqData := do
  if kind == reqKindPtyReq then
    return decodePtyBody (&mut r) ch wr (&mut str1Out) (&mut str2Out)
  if kind == reqKindWindowChange then
    return decodeWindowChangeBody (&mut r) ch wr
  if kind == reqKindShell then
    return ok ⟨ch, reqKindShell, wr, 0, 0, 0, 0, 0, 0⟩
  if kind == reqKindExec then
    match readLengthPrefixed (&mut r) maxCmdLen (&mut str1Out) with
    | err _ =>
      return err ()
    | ok len1 =>
      if len1 == 0 then
        return err ()
      return ok ⟨ch, reqKindExec, wr, 0, 0, 0, 0, len1, 0⟩
  if kind == reqKindSubsystem then
    match readLengthPrefixed (&mut r) maxSubsysLen (&mut str1Out) with
    | err _ =>
      return err ()
    | ok len1 =>
      if len1 == 0 then
        return err ()
      return ok ⟨ch, reqKindSubsystem, wr, 0, 0, 0, 0, len1, 0⟩
  match readLengthPrefixed (&mut r) maxEnvNameLen (&mut str1Out) with
  | err _ =>
    return err ()
  | ok len1 =>
    if len1 == 0 then
      return err ()
    match readLengthPrefixed (&mut r) maxEnvValLen (&mut str2Out) with
    | err _ =>
      return err ()
    | ok len2 =>
      return ok ⟨ch, reqKindEnv, wr, 0, 0, 0, 0, len1, len2⟩

mp prove decodeChannelReqBodyExec by
  mp_vcgen
  all_goals
    simp only [decodeChannelReqBodyExec.Pre, decodeChannelReqBodyExec.Post, decodePtyBody.Pre,
      decodePtyBody.Post, decodeWindowChangeBody.Pre, decodeWindowChangeBody.Post,
      readLengthPrefixed.Pre, readLengthPrefixed.Post, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq, beq_iff_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact slice_len_eq (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | ( have h1 := slice_len_eq (by assumption : _ = str1Out.toList)
          have h2 := slice_len_eq (by assumption : _ = str2Out.toList)
          exact ⟨by omega, by omega⟩)
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_bounds_via _ _ _ (by assumption)
      | exact window_sub_bounds_chain _ _ _ _ (by assumption)
      | (intro d hd; cases hd)
      | omega
  case
    post.then =>
    have hrt : reqTypeBytes.toList = (#b"pty-req").toList := by
      rcases h_pre.2.2 with ⟨_, h⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
        _⟩ | ⟨hk, _⟩
      · exact h
      all_goals simp [h_then, ] at hk
    refine ⟨fun d hd => ?_, fun he => ?_⟩
    · obtain ⟨hp, hc, _, h1, h2⟩ := h_decodePtyBody.1 d hd
      refine ⟨?_, hc, by omega, by omega⟩
      mp_split_hyps
      simp_all only [Window.rest]
    · rw [hrt]
      have he' := h_decodePtyBody.2 he
      mp_split_hyps
      simp_all only [Window.rest]
  case
    post.else.then =>
    have hrt : reqTypeBytes.toList = (#b"window-change").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨_, h⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
        _⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · exact h
      all_goals simp [h_then, ] at hk
    refine ⟨fun d hd => ?_, fun he => ?_⟩
    · obtain ⟨hp, hc, _, h1, h2⟩ := h_decodeWindowChangeBody.1 d hd
      refine ⟨?_, hc, by omega, by omega⟩
      mp_split_hyps
      simp_all only [Window.rest, List.take_zero]
    · rw [hrt]
      have he' := h_decodeWindowChangeBody.2 he
      mp_split_hyps
      simp_all only [Window.rest]
  case
    post.else.else.then =>
    have hrt : reqTypeBytes.toList = (#b"shell").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, h⟩ | ⟨hk, _⟩ | ⟨hk,
        _⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · simp [h_then] at hk
      · exact h
      all_goals simp [h_then, ] at hk
    refine ⟨fun _ h => ?_, fun h => by cases h⟩
    injection h with h'; subst h'
    simp [hrt, parseChannelReqBody, ChannelReqData.toSpec, pureP, reqKindPtyReq,
      reqKindWindowChange, reqKindShell]
  case
    post.else.else.else.then.err =>
    have hrt : reqTypeBytes.toList = (#b"exec").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, h⟩ | ⟨hk,
        _⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · exact h
      all_goals simp [h_then, ] at hk
    have lp_eq :
      ∀ {maxLen outLen : Nat} {x : Slice UInt8} {wlo whi rlo rhi : Nat},
        maxLen ≤ outLen →
          (lengthPrefixed maxLen (List.take (whi - wlo) (List.drop wlo x.toList)) = none ∨
            ∃ payload tail,
              lengthPrefixed maxLen (List.take (whi - wlo) (List.drop wlo x.toList)) =
                  some (payload, tail) ∧
                outLen < payload.length) →
          x.toList = r_data.toList →
          wlo = rlo ∧ whi = rhi →
          lengthPrefixed maxLen (List.take (rhi - rlo) (List.drop rlo r_data.toList)) = none :=
      fun hle h hs ⟨hl, hh⟩ => by
      have hn := lp_err_none hle h
      rw [hs, hl, hh] at hn
      exact hn
    have hn' :=
      lp_eq
        (by
          have := congrArg List.length (by assumption : _ = str1Out.toList); omega : 256 ≤ _)
        (h_readLengthPrefixed.1.2 h_err) (by assumption) (by assumption)
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    simp_all only [Window.rest, parseChannelReqBody, maxCmdLen, bindP, ↓reduceIte,
      show (#b"exec").toList ≠ (#b"pty-req").toList by decide,
      show (#b"exec").toList ≠ (#b"window-change").toList by decide,
      show (#b"exec").toList ≠ (#b"shell").toList by decide]
  case
    post.else.else.else.then.ok.then =>
    have hrt : reqTypeBytes.toList = (#b"exec").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, h⟩ | ⟨hk,
        _⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · exact h
      all_goals simp [h_then, ] at hk
    have hl1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    simp_all only [Window.rest, parseChannelReqBody, maxCmdLen, bindP, ↓reduceIte, seqRightP,
      guardP, List.take_zero, List.length_nil,
      show (#b"exec").toList ≠ (#b"pty-req").toList by decide,
      show (#b"exec").toList ≠ (#b"window-change").toList by decide,
      show (#b"exec").toList ≠ (#b"shell").toList by decide]
    have h0 : (decide (1 ≤ 0) = true) = False := by decide
    simp only [h0, ↓reduceIte]
  case
    post.else.else.else.then.ok.else =>
    have hrt : reqTypeBytes.toList = (#b"exec").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, h⟩ | ⟨hk,
        _⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · exact h
      all_goals simp [h_then, ] at hk
    obtain ⟨hl1, hm1, hle1⟩ := h_readLengthPrefixed.1.1 _ h_ok
    have hlen_eq :
      ∀ {α : Type} {n m : Nat} {v : Vector α m},
        n ≤ m → (v.toList.take n).length = n := fun h => by
      rw [List.length_take, Vector.length_toList, Nat.min_eq_left h]
    have hlp_rd :
      ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d} {m : Nat}
        {res : Option (List UInt8 × List UInt8)},
        lengthPrefixed m (List.take (u.hi - u.lo) (List.drop u.lo s.toList)) = res →
          s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi →
          lengthPrefixed m (List.take (v.hi - v.lo) (List.drop v.lo r_data.toList)) = res := by
      intro s a b c d u v m res h hs ⟨hl, hh⟩
      rw [hs, hl, hh] at h
      exact h
    simp only [Window.rest] at hl1
    have hl1r := hlp_rd hl1 (by assumption) (by assumption)
    refine ⟨fun _ h => ?_, fun h => by cases h⟩
    injection h with h'
    subst h'
    refine
      ⟨?_, rfl, by
        dsimp only; exact hm1, Nat.zero_le _⟩
    simp only [Window.rest]
    simp [hrt, parseChannelReqBody, ChannelReqData.toSpec, maxCmdLen, bindP, seqRightP, guardP,
      pureP, hl1r, hlen_eq hle1, Nat.succ_le_of_lt (Nat.pos_of_ne_zero h_else_4), ↓reduceIte,
      reqKindPtyReq, reqKindWindowChange, reqKindShell, reqKindExec,
      (by assumption : _ = r_data.toList), (by assumption : w.lo = _ ∧ w.hi = _),
      (by assumption : a.toList = _)]
  case
    post.else.else.else.else.then.err =>
    have hrt : reqTypeBytes.toList = (#b"subsystem").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_,
        h⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · exact h
      · simp [h_then] at hk
    have lp_eq :
      ∀ {maxLen outLen : Nat} {x : Slice UInt8} {wlo whi rlo rhi : Nat},
        maxLen ≤ outLen →
          (lengthPrefixed maxLen (List.take (whi - wlo) (List.drop wlo x.toList)) = none ∨
            ∃ payload tail,
              lengthPrefixed maxLen (List.take (whi - wlo) (List.drop wlo x.toList)) =
                  some (payload, tail) ∧
                outLen < payload.length) →
          x.toList = r_data.toList →
          wlo = rlo ∧ whi = rhi →
          lengthPrefixed maxLen (List.take (rhi - rlo) (List.drop rlo r_data.toList)) = none :=
      fun hle h hs ⟨hl, hh⟩ => by
      have hn := lp_err_none hle h
      rw [hs, hl, hh] at hn
      exact hn
    have hn' :=
      lp_eq
        (by
          have := congrArg List.length (by assumption : _ = str1Out.toList); omega : 64 ≤ _)
        (h_readLengthPrefixed.1.2 h_err) (by assumption) (by assumption)
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    simp_all only [Window.rest, parseChannelReqBody, maxSubsysLen, bindP, ↓reduceIte,
      show (#b"subsystem").toList ≠ (#b"pty-req").toList by decide,
      show (#b"subsystem").toList ≠ (#b"window-change").toList by decide,
      show (#b"subsystem").toList ≠ (#b"shell").toList by decide,
      show (#b"subsystem").toList ≠ (#b"exec").toList by decide]
  case
    post.else.else.else.else.then.ok.then =>
    have hrt : reqTypeBytes.toList = (#b"subsystem").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_,
        h⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · exact h
      · simp [h_then] at hk
    have hl1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    simp_all only [Window.rest, parseChannelReqBody, maxSubsysLen, bindP, ↓reduceIte, seqRightP,
      guardP, List.take_zero, List.length_nil,
      show (#b"subsystem").toList ≠ (#b"pty-req").toList by decide,
      show (#b"subsystem").toList ≠ (#b"window-change").toList by decide,
      show (#b"subsystem").toList ≠ (#b"shell").toList by decide,
      show (#b"subsystem").toList ≠ (#b"exec").toList by decide]
    have h0 : (decide (1 ≤ 0) = true) = False := by decide
    simp only [h0, ↓reduceIte]
  case
    post.else.else.else.else.then.ok.else =>
    have hrt : reqTypeBytes.toList = (#b"subsystem").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_,
        h⟩ | ⟨hk, _⟩
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · simp [h_then] at hk
      · exact h
      · simp [h_then] at hk
    obtain ⟨hl1, hm1, hle1⟩ := h_readLengthPrefixed.1.1 _ h_ok
    have hlen_eq :
      ∀ {α : Type} {n m : Nat} {v : Vector α m},
        n ≤ m → (v.toList.take n).length = n := fun h => by
      rw [List.length_take, Vector.length_toList, Nat.min_eq_left h]
    have hlp_rd :
      ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d} {m : Nat}
        {res : Option (List UInt8 × List UInt8)},
        lengthPrefixed m (List.take (u.hi - u.lo) (List.drop u.lo s.toList)) = res →
          s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi →
          lengthPrefixed m (List.take (v.hi - v.lo) (List.drop v.lo r_data.toList)) = res := by
      intro s a b c d u v m res h hs ⟨hl, hh⟩
      rw [hs, hl, hh] at h
      exact h
    simp only [Window.rest] at hl1
    have hl1r := hlp_rd hl1 (by assumption) (by assumption)
    refine ⟨fun _ h => ?_, fun h => by cases h⟩
    injection h with h'
    subst h'
    refine
      ⟨?_, rfl, by
        dsimp only; exact Nat.le_trans hm1 (by decide), Nat.zero_le _⟩
    simp only [Window.rest]
    simp [hrt, parseChannelReqBody, ChannelReqData.toSpec, maxSubsysLen, bindP, seqRightP, guardP,
      pureP, hl1r, hlen_eq hle1, Nat.succ_le_of_lt (Nat.pos_of_ne_zero h_else_5), ↓reduceIte,
      reqKindPtyReq, reqKindWindowChange, reqKindShell, reqKindExec, reqKindSubsystem,
      (by assumption : _ = r_data.toList), (by assumption : w.lo = _ ∧ w.hi = _),
      (by assumption : a.toList = _)]
  case
    post.else.else.else.else.else.err =>
    have hrt : reqTypeBytes.toList = (#b"env").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
        _⟩ | ⟨_, h⟩
      · exact absurd (UInt8.toNat_inj.mp hk) h_else
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_2
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_3
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_4
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_5
      · exact h
    have lp_eq :
      ∀ {maxLen outLen : Nat} {x : Slice UInt8} {wlo whi rlo rhi : Nat},
        maxLen ≤ outLen →
          (lengthPrefixed maxLen (List.take (whi - wlo) (List.drop wlo x.toList)) = none ∨
            ∃ payload tail,
              lengthPrefixed maxLen (List.take (whi - wlo) (List.drop wlo x.toList)) =
                  some (payload, tail) ∧
                outLen < payload.length) →
          x.toList = r_data.toList →
          wlo = rlo ∧ whi = rhi →
          lengthPrefixed maxLen (List.take (rhi - rlo) (List.drop rlo r_data.toList)) = none :=
      fun hle h hs ⟨hl, hh⟩ => by
      have hn := lp_err_none hle h
      rw [hs, hl, hh] at hn
      exact hn
    have hn' :=
      lp_eq
        (by
          have := congrArg List.length (by assumption : _ = str1Out.toList); omega : 64 ≤ _)
        (h_readLengthPrefixed.1.2 h_err) (by assumption) (by assumption)
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    simp_all only [Window.rest, parseChannelReqBody, maxEnvNameLen, bindP, ↓reduceIte,
      show (#b"env").toList ≠ (#b"pty-req").toList by decide,
      show (#b"env").toList ≠ (#b"window-change").toList by decide,
      show (#b"env").toList ≠ (#b"shell").toList by decide,
      show (#b"env").toList ≠ (#b"exec").toList by decide,
      show (#b"env").toList ≠ (#b"subsystem").toList by decide]
  case
    post.else.else.else.else.else.ok.then =>
    have hrt : reqTypeBytes.toList = (#b"env").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
        _⟩ | ⟨_, h⟩
      · exact absurd (UInt8.toNat_inj.mp hk) h_else
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_2
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_3
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_4
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_5
      · exact h
    have hl1 := (h_readLengthPrefixed.1.1 _ h_ok).1
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    simp_all only [Window.rest, parseChannelReqBody, maxEnvNameLen, bindP, ↓reduceIte, seqRightP,
      guardP, List.take_zero, List.length_nil,
      show (#b"env").toList ≠ (#b"pty-req").toList by decide,
      show (#b"env").toList ≠ (#b"window-change").toList by decide,
      show (#b"env").toList ≠ (#b"shell").toList by decide,
      show (#b"env").toList ≠ (#b"exec").toList by decide,
      show (#b"env").toList ≠ (#b"subsystem").toList by decide]
    have h0 : (decide (1 ≤ 0) = true) = False := by decide
    simp only [h0, ↓reduceIte]
  case
    post.else.else.else.else.else.ok.else.err =>
    have hrt : reqTypeBytes.toList = (#b"env").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
        _⟩ | ⟨_, h⟩
      · exact absurd (UInt8.toNat_inj.mp hk) h_else
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_2
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_3
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_4
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_5
      · exact h
    obtain ⟨hl1, _, hle1⟩ := h_readLengthPrefixed.1.1 _ h_ok
    have hn2 :=
      lp_err_none
        (by
          have := congrArg List.length (by assumption : _ = str2Out.toList); omega : 256 ≤ _)
        (h_readLengthPrefixed_2.1.2 h_err)
    have hlen_eq :
      ∀ {α : Type} {n m : Nat} {v : Vector α m},
        n ≤ m → (v.toList.take n).length = n := fun h => by
      rw [List.length_take, Vector.length_toList, Nat.min_eq_left h]
    have hlp_rd :
      ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d} {m : Nat}
        {res : Option (List UInt8 × List UInt8)},
        lengthPrefixed m (List.take (u.hi - u.lo) (List.drop u.lo s.toList)) = res →
          s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi →
          lengthPrefixed m (List.take (v.hi - v.lo) (List.drop v.lo r_data.toList)) = res := by
      intro s a b c d u v m res h hs ⟨hl, hh⟩
      rw [hs, hl, hh] at h
      exact h
    simp only [Window.rest] at hl1 hn2
    have hl1r := hlp_rd hl1 (by assumption) (by assumption)
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    simp only [Window.rest]
    have hnone_rd :
      ∀ {s1 s2 : Slice UInt8} {a b c d e f : Nat} {u : Window a b} {v1 : Window e f}
        {v : Window c d} {m : Nat},
        lengthPrefixed m (List.take (u.hi - u.lo) (List.drop u.lo s1.toList)) = none →
          s1.toList = r_data.toList →
          s2.toList = r_data.toList →
          u.lo = v1.lo ∧ u.hi = v1.hi →
          v1.lo = v.lo ∧ v1.hi = v.hi →
          lengthPrefixed m (List.take (v.hi - v.lo) (List.drop v.lo s2.toList)) = none := by
      intro s1 s2 a b c d e f u v1 v m h hs1 hs2 ⟨hl1, hh1⟩ ⟨hl2, hh2⟩
      rw [hs1, hl1, hh1, hl2, hh2, ← hs2] at h
      exact h
    simp only [hl1r, hrt, parseChannelReqBody, maxEnvNameLen, maxEnvValLen, bindP, seqRightP,
      guardP, show (#b"env").toList ≠ (#b"pty-req").toList by decide,
      show (#b"env").toList ≠ (#b"window-change").toList by decide,
      show (#b"env").toList ≠ (#b"shell").toList by decide,
      show (#b"env").toList ≠ (#b"exec").toList by decide,
      show (#b"env").toList ≠ (#b"subsystem").toList by decide, ↓reduceIte, hlen_eq hle1,
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero h_else_6), decide_true]
    rw [hnone_rd hn2 (by assumption) (by assumption) (by assumption) (by assumption)]
  case
    post.else.else.else.else.else.ok.else.ok =>
    have hrt : reqTypeBytes.toList = (#b"env").toList := by
      rcases h_pre.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
        _⟩ | ⟨_, h⟩
      · exact absurd (UInt8.toNat_inj.mp hk) h_else
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_2
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_3
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_4
      · exact absurd (UInt8.toNat_inj.mp hk) h_else_5
      · exact h
    obtain ⟨hl1, hm1, hle1⟩ := h_readLengthPrefixed.1.1 _ h_ok
    obtain ⟨hl2, hm2, _⟩ := h_readLengthPrefixed_2.1.1 _ h_ok_2
    have hlen_eq :
      ∀ {α : Type} {n m : Nat} {v : Vector α m},
        n ≤ m → (v.toList.take n).length = n := fun h => by
      rw [List.length_take, Vector.length_toList, Nat.min_eq_left h]
    have hlp_rd :
      ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d} {m : Nat}
        {res : Option (List UInt8 × List UInt8)},
        lengthPrefixed m (List.take (u.hi - u.lo) (List.drop u.lo s.toList)) = res →
          s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi →
          lengthPrefixed m (List.take (v.hi - v.lo) (List.drop v.lo r_data.toList)) = res := by
      intro s a b c d u v m res h hs ⟨hl, hh⟩
      rw [hs, hl, hh] at h
      exact h
    simp only [Window.rest] at hl1 hl2
    have hl1r := hlp_rd hl1 (by assumption) (by assumption)
    refine ⟨fun _ h => ?_, fun h => by cases h⟩
    injection h with h'
    subst h'
    refine
      ⟨?_, rfl, by
        dsimp only; exact Nat.le_trans hm1 (by decide), by
        dsimp only; exact hm2⟩
    simp only [Window.rest]
    have hlp_s :
      ∀ {s1 s2 : Slice UInt8} {a b c d e f : Nat} {u : Window a b} {v1 : Window e f}
        {v : Window c d} {m : Nat} {res : Option (List UInt8 × List UInt8)},
        lengthPrefixed m (List.take (u.hi - u.lo) (List.drop u.lo s1.toList)) = res →
          s1.toList = r_data.toList →
          s2.toList = r_data.toList →
          u.lo = v1.lo ∧ u.hi = v1.hi →
          v1.lo = v.lo ∧ v1.hi = v.hi →
          lengthPrefixed m (List.take (v.hi - v.lo) (List.drop v.lo s2.toList)) = res := by
      intro s1 s2 a b c d e f u v1 v m res h hs1 hs2 ⟨hl1, hh1⟩ ⟨hl2, hh2⟩
      rw [hs1, hl1, hh1, hl2, hh2, ← hs2] at h
      exact h
    simp only [hl1r, hrt, parseChannelReqBody, ChannelReqData.toSpec, maxEnvNameLen, maxEnvValLen,
      bindP, seqRightP, guardP, pureP, hlen_eq hle1,
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero h_else_6), decide_true, ↓reduceIte,
      show (#b"env").toList ≠ (#b"pty-req").toList by decide,
      show (#b"env").toList ≠ (#b"window-change").toList by decide,
      show (#b"env").toList ≠ (#b"shell").toList by decide,
      show (#b"env").toList ≠ (#b"exec").toList by decide,
      show (#b"env").toList ≠ (#b"subsystem").toList by decide, reqKindPtyReq,
        reqKindWindowChange,
      reqKindShell, reqKindExec, reqKindSubsystem]
    rw [hlp_s hl2 (by assumption) (by assumption) (by assumption) (by assumption)]
    have h_eq_r :
      ∀ {s1 s2 : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d},
        s1.toList = s2.toList →
          v.lo = u.lo ∧ v.hi = u.hi →
          List.take (u.hi - u.lo) (List.drop u.lo s1.toList) =
            List.take (v.hi - v.lo) (List.drop v.lo s2.toList) := by
      intro s1 s2 a b c d u v hs ⟨hl, hh⟩
      rw [hs, hl, hh]
    rw [h_eq_r (by assumption : _ = r_data.toList) (by assumption : w.lo = _ ∧ w.hi = _)]
    simp only [show ((6 : UInt8) = 1) = False by decide, show ((6 : UInt8) = 2) = False by decide,
      show ((6 : UInt8) = 3) = False by decide, show ((6 : UInt8) = 4) = False by decide,
      show ((6 : UInt8) = 5) = False by decide, ↓reduceIte, Prod.mk.injEq, Option.some.injEq,
      ChannelReq.env.injEq, and_true, true_and]
    have hvec_eq :
      ∀ {m1 m2 : Nat} {v1 : Vector UInt8 m1} {v2 : Vector UInt8 m2},
        v1.toList = v2.toList → ∀ n, v2.toList.take n = v1.toList.take n :=
      fun h _ => by rw [h]
    exact
      ⟨hvec_eq (m1 := str1Out.toList.length) (by assumption) _,
        hvec_eq (m1 := str2Out.toList.length) (by assumption) _⟩

-- Decode an RFC 4254 §6 `SSH_MSG_CHANNEL_REQUEST` from `r` into `d`, copying variable strings
-- into `str1Out` and `str2Out`. Leaves `r` and output slices unchanged on error.
private theorem rest_eq_target {α : Type} {target s : Slice α} {a b c d : Nat} {u : Window a b}
    {v : Window c d} (hs : s.toList = target.toList) (hl : u.lo = v.lo ∧ u.hi = v.hi) :
    Window.rest s u = Window.rest target v := by simp only [Window.rest, hs, hl.1, hl.2]

private theorem rhs_eq_target {α β : Type} {target : Slice β} {f : List β →
  Option (α × List β)}
    {a : List β} {s : Slice β} {x : α} {l1 h1 l2 h2 : Nat} {u : Window l1 h1} {v : Window l2 h2}
    (hf : f a = some (x, Window.rest s u)) (hs : s.toList = target.toList)
    (hl : v.lo = u.lo ∧ v.hi = u.hi) : f a = some (x, Window.rest target v) := by
  simpa only [Window.rest, hs, hl.1, hl.2] using hf

private theorem rest_len_sub {α : Type} {s : Slice α} {r : Window 0 s.toList.length} {a : Nat}
    (u : Window a r.hi) : (Window.rest s u).length = u.hi - u.lo := by
  have := u.inside
  have := r.inside
  simp only [Window.rest, List.length_take, List.length_drop, sizeMax_eq] at *
  omega

private theorem op_eq_chan_req {op : UInt8} (h : ¬op ≠ 98) : op = sshMsgChannelRequest := by
  simpa [sshMsgChannelRequest] using h

private theorem pow32_toNat : UInt64.toNat (2 ^ 32) = 4294967296 := by decide

private theorem slice_eq_take_rest {r_data s : Slice UInt8} {n a b c d : Nat} {w' : Window a b}
    {u : Window c d}
    (ht :
      if w'.lo + u.lo = 0 ∧ u.hi - u.lo = r_data.toList.length then s.toList = r_data.toList
      else s.toList = (r_data.toList.drop (w'.lo + u.lo)).take (u.hi - u.lo))
    (hsub : u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo) (hn : n ≤ w'.hi - w'.lo)
    (hb : b ≤ r_data.toList.length) : s.toList = List.take n (Window.rest r_data w') := by
  have hw := w'.inside
  simp only [Window.rest, List.take_take]
  by_cases hc : w'.lo + u.lo = 0 ∧ u.hi - u.lo = r_data.toList.length
  · rw [ite_eq_left hc] at ht
    simp [ht, show w'.lo = 0 by omega, show w'.hi = r_data.toList.length by omega,
      show n = r_data.toList.length by omega]
  · rw [ite_eq_right hc] at ht
    simp [ht, hsub.1, hsub.2, Nat.add_zero, Nat.sub_zero, show min n (w'.hi - w'.lo) = n by omega,
      show w'.lo + n - w'.lo = n by omega]

private theorem decode_chan_req_prefix {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    (h : ¬decide (512 < r.hi - r.lo) = true) :
    (Window.rest r_data r).length ≤ maxChanReqWireLen := by
  rw [Window.rest_length_of_slice]
  dsimp only [maxChanReqWireLen]
  have := Nat.not_lt.mp (fun hlt => h (decide_eq_true hlt))
  omega

private theorem rest_nil_step {α : Type} {f : List UInt8 →
  Option (α × List UInt8)} {a : List UInt8}
    {s : Slice UInt8} {x : α} {lo hi : Nat} {u : Window lo hi}
    (hf : f a = some (x, Window.rest s u)) (h0 : u.hi - u.lo = 0) : f a = some (x, []) := by
  rw [hf,
    Window.rest_empty s u
      (by
        have := u.inside; omega)]

private theorem rest_ne_step {α : Type} {f : List UInt8 →
  Option (α × List UInt8)} {a : List UInt8}
    {s : Slice UInt8} {x : α} {lo hi : Nat} {u : Window lo hi}
    (hf : f a = some (x, Window.rest s u)) (hpos : 0 < u.hi - u.lo) (hhi : hi ≤ s.toList.length) :
    ∃ r', f a = some (x, r') ∧ r' ≠ [] :=
  ⟨Window.rest s u, hf, fun h => by
    have hlen := congrArg List.length h
    have := u.inside
    simp only [Window.rest, List.length_take, List.length_drop, List.length_nil] at hlen
    omega⟩

public mp def decodeChannelRequestExec (r : &mut Reader UInt8)
  (str1Out str2Out : &mut [UInt8]) requires
  maxReqStr1Len ≤ str1Out.len ∧ maxReqStr2Len ≤ str2Out.len ensures
  (∀ d,
      result = ok d →
        decodeChannelRequest r.bytes =
            some (d.toSpec (str1Out'.toList.take d.str1Len) (str2Out'.toList.take d.str2Len)) ∧
          d.str1Len ≤ maxReqStr1Len ∧ d.str2Len ≤ maxReqStr2Len ∧ r'.bytes = []) ∧
    (result = err () → decodeChannelRequest r.bytes = none) :
  Result Unit ChannelReqData := do
  if r.len > maxChanReqWireLen then
    return err ()
  match readU8 (&mut r) with
  | err _ =>
    return err ()
  | ok msg =>
    if msg != sshMsgChannelRequest then
      return err ()
    match readSshU32 (&mut r) with
    | err _ =>
      return err ()
    | ok ch =>
      match readBE4 (&mut r) with
      | err _ =>
        return err ()
      | ok typeLen64 =>
        let typeLen := typeLen64.toUsize
        if typeLen > maxChanReqTypeLen then
          return err ()
        if r.len < typeLen then
          return err ()
        let mut typeR := r.takeReader typeLen
        let typeSlice := typeR.restSlice
        match classifyReqType (&mut typeR) with
        | err _ =>
          return err ()
        | ok kind =>
          match readSshBool (&mut r) with
          | err _ =>
            return err ()
          | ok wr =>
            match
              decodeChannelReqBodyExec (&mut r) ch kind wr typeSlice (&mut str1Out)
                (&mut str2Out) with
            | err _ =>
              return err ()
            | ok d =>
              if r.len != 0 then
                return err ()
              return ok d

mp prove decodeChannelRequestExec by
  mp_vcgen
  all_goals
    simp only [decodeChannelRequestExec.Pre, decodeChannelRequestExec.Post, readU8.Pre, readU8.Post,
      readSshU32.Pre, readSshU32.Post, readBE4.Pre, readBE4.Post, classifyReqType.Pre,
      classifyReqType.Post, readSshBool.Pre, readSshBool.Post, decodeChannelReqBodyExec.Pre,
      decodeChannelReqBodyExec.Post, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq, decide_eq_true_eq, bne_iff_ne,
      Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact slice_len_eq (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | ( have h1 := slice_len_eq (by assumption : _ = str1Out.toList)
          have _ := slice_len_eq (by assumption : _ = str2Out.toList)
          exact ⟨by omega, by omega⟩)
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_bounds_via _ _ _ (by assumption)
      | exact window_sub_bounds_chain _ _ _ _ (by assumption)
      | (intro d hd; cases hd)
      | omega
  case post.then =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest,
      ite_eq_right
        (by
          rw [Window.rest_length_of_slice]; dsimp only [maxChanReqWireLen]
          have := of_decide_eq_true h_then
          omega)]
  case post.else.err =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    have hnone : u8 (Window.rest r_data r) = none := by
      rw [← rest_eq_target (by assumption) (by assumption)]
      exact h_readU8.1.2 h_err
    simp only [Window.rest] at hnone ⊢
    simp [within, channelRequestP, bindP, hnone]
  case post.else.ok.then =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    have h_u8_r := h_readU8.1.1 _ h_ok
    rw [rest_eq_target (by assumption) (by assumption)] at h_u8_r
    simp only [Window.rest] at h_u8_r ⊢
    simp [within, channelRequestP, bindP, seqRightP, guardP, h_u8_r, h_then]
  case post.else.ok.else.err =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := h_readSshU32.1.2 h_err
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    simp only [Window.rest] at hu1 hu2 ⊢
    simp [within, channelRequestP, bindP, seqRightP, guardP, hu1, op_eq_chan_req h_else_2, hu2,
      sshMsgChannelRequest]
  case post.else.ok.else.ok.err =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    have hnone :=
      (lengthPrefixed_eq_none maxChanReqTypeLen _).mpr
        (Or.inl <| by
          have := (be4_eq_none _).mp (h_readBE4.1.2 h_err)
          rwa [rest_eq_target (by assumption) (by assumption)] at this)
    simp only [Window.rest] at hu1 hu2 hnone ⊢
    simp [within, channelRequestP, bindP, seqRightP, guardP, hu1, op_eq_chan_req h_else_2, hu2,
      hnone, sshMsgChannelRequest]
  case post.else.ok.else.ok.ok.then =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok_3
    rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at hlt
    rw [rest_eq_target (by assumption) (by assumption)] at hbe
    have hnone :=
      (lengthPrefixed_eq_none maxChanReqTypeLen _).mpr (Or.inr ⟨_, _, hbe, Or.inl (by omega)⟩)
    simp only [Window.rest] at hu1 hu2 hnone ⊢
    simp [within, channelRequestP, bindP, seqRightP, guardP, hu1, op_eq_chan_req h_else_2, hu2,
      hnone, sshMsgChannelRequest]
  case post.else.ok.else.ok.ok.else.then =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok_3
    rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at hlt
    have hbe' := rhs_eq_target hbe (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbe'
    have hnone :=
      (lengthPrefixed_eq_none maxChanReqTypeLen _).mpr
        (Or.inr
          ⟨_, _, hbe',
            Or.inr
              (by
                rw [rest_len_sub (r := r) w]; omega)⟩)
    simp only [Window.rest] at hu1 hu2 hnone ⊢
    simp [within, channelRequestP, bindP, seqRightP, guardP, hu1, op_eq_chan_req h_else_2, hu2,
      hnone, sshMsgChannelRequest]
  case obligation.else.ok.else.ok.ok.else.else =>
    exfalso
    have := w.inside
    have := r.inside
    simp only [sizeMax_eq] at *
    omega
  case post.else.ok.else.ok.ok.else.else.err =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok_3
    rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at hlt
    have hbe' := rhs_eq_target hbe (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbe'
    have htr := take_reader_rest (by assumption) (by assumption) (by assumption) (by omega)
    have hlp : lengthPrefixed maxChanReqTypeLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨_, _, hbe', by
          dsimp only [maxChanReqTypeLen]; omega, by
          rw [rest_len_sub (r := r) _]; omega, htr.1, htr.2⟩
    have hbad := h_classifyReqType.2 h_err
    rw [rest_eq_target rfl (by assumption)] at hbad
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    simp only [Window.rest] at hu1 hu2 hlp hbad ⊢
    simp only [Vector.toList_mk] at hbad
    simp [within, channelRequestP, bindP, seqRightP, guardP, hu1, op_eq_chan_req h_else_2, hu2, hlp,
      parseChannelReqBody, hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2.1, hbad.2.2.2.2.1,
      hbad.2.2.2.2.2, failP]
    split
    · next heq =>
        split at heq
        all_goals contradiction
    · rfl
  case post.else.ok.else.ok.ok.else.else.ok.err =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok_3
    rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at hlt
    have hbe' := rhs_eq_target hbe (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbe'
    have htr := take_reader_rest (by assumption) (by assumption) (by assumption) (by omega)
    have hlp : lengthPrefixed maxChanReqTypeLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨_, _, hbe', by
          dsimp only [maxChanReqTypeLen]; omega, by
          rw [rest_len_sub (r := r) _]; omega, htr.1, htr.2⟩
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    have hbool := h_readSshBool.1.2 h_err
    rw [rest_eq_target (by assumption) (by assumption)] at hbool
    simp only [Window.rest] at hu1 hu2 hlp hbool ⊢
    simp [within, channelRequestP, bindP, seqRightP, guardP, hu1, op_eq_chan_req h_else_2, hu2, hlp,
      hbool]
  case
    post.else.ok.else.ok.ok.else.else.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok_3
    rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at hlt
    have hbe' := rhs_eq_target hbe (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbe'
    have htr := take_reader_rest (by assumption) (by assumption) (by assumption) (by omega)
    have hlp : lengthPrefixed maxChanReqTypeLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨_, _, hbe', by
          dsimp only [maxChanReqTypeLen]; omega, by
          rw [rest_len_sub (r := r) _]; omega, htr.1, htr.2⟩
    have hbn := h_decodeChannelReqBodyExec.2 h_err
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    have hbool := rhs_eq_target (h_readSshBool.1.1 _ h_ok_5) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbool
    rw [rest_eq_target (by assumption) (by assumption)] at hbn
    rw [slice_eq_take_rest (by assumption) (by assumption) (by omega) r.inside.2.2.1, ←
      htr.1] at hbn
    simp only [Window.rest] at hu1 hu2 hlp hbool hbn ⊢
    simp [within, channelRequestP, bindP, seqRightP, guardP, hu1, op_eq_chan_req h_else_2, hu2, hlp,
      hbool, hbn]
  case
    post.else.ok.else.ok.ok.else.else.ok.ok.ok.then =>
    refine ⟨(fun _ h => nomatch h), (fun _ => ?_)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok_3
    rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at hlt
    have hbe' := rhs_eq_target hbe (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbe'
    have htr := take_reader_rest (by assumption) (by assumption) (by assumption) (by omega)
    have hlp : lengthPrefixed maxChanReqTypeLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨_, _, hbe', by
          dsimp only [maxChanReqTypeLen]; omega, by
          rw [rest_len_sub (r := r) _]; omega, htr.1, htr.2⟩
    obtain ⟨hbd, _, _, _⟩ := h_decodeChannelReqBodyExec.1 _ h_ok_6
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    have hbool := rhs_eq_target (h_readSshBool.1.1 _ h_ok_5) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbool
    have hbd' := rhs_eq_target hbd (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbd'
    have ⟨r_ne, hbd_ne, hne'⟩ := rest_ne_step hbd' (by omega) r.inside.2.2.1
    rw [slice_eq_take_rest (by assumption) (by assumption) (by omega) r.inside.2.2.1, ←
      htr.1] at hbd_ne
    simp only [Window.rest] at hu1 hu2 hlp hbool hbd_ne hne' ⊢
    rw [within, channelRequestP, bindP, hu1]
    simp only [seqRightP, guardP, op_eq_chan_req h_else_2, beq_self_eq_true, ↓reduceIte, bindP,
      hu2,
      hlp, hbool, hbd_ne, pureP]
    cases r_ne with
    | nil => contradiction
    | cons _ _ => rfl
  case
    post.else.ok.else.ok.ok.else.else.ok.ok.ok.else =>
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok_3
    rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at hlt
    have hbe' := rhs_eq_target hbe (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbe'
    have htr := take_reader_rest (by assumption) (by assumption) (by assumption) (by omega)
    have hlp : lengthPrefixed maxChanReqTypeLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨_, _, hbe', by
          dsimp only [maxChanReqTypeLen]; omega, by
          rw [rest_len_sub (r := r) _]; omega, htr.1, htr.2⟩
    obtain ⟨hbd, hch, h1, h2⟩ := h_decodeChannelReqBodyExec.1 _ h_ok_6
    have hu1 := rhs_eq_target (h_readU8.1.1 _ h_ok) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu1
    have hu2 := rhs_eq_target (h_readSshU32.1.1 _ h_ok_2) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hu2
    have hbool := rhs_eq_target (h_readSshBool.1.1 _ h_ok_5) (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbool
    have hbd' := rhs_eq_target hbd (by assumption) (by assumption)
    rw [rest_eq_target (by assumption) (by assumption)] at hbd'
    have hbd'' := rest_nil_step hbd' (by omega)
    rw [slice_eq_take_rest (by assumption) (by assumption) (by omega) r.inside.2.2.1, ←
      htr.1] at hbd''
    refine ⟨fun d' hd' => ?_, fun h => by cases h⟩
    injection hd' with hd''; subst hd''
    refine
      ⟨?_, h1, h2,
        Window.rest_empty r_data _
          (by
            have := r.inside; omega)⟩
    rw [decodeChannelRequest, ite_eq_left (decode_chan_req_prefix h_else)]
    simp only [Window.rest] at hu1 hu2 hlp hbool hbd'' ⊢
    rw [within, channelRequestP, bindP, hu1]
    simp only [seqRightP, guardP, op_eq_chan_req h_else_2, beq_self_eq_true, ↓reduceIte, bindP,
      hu2,
      hlp, hbool, hbd'', pureP, Option.some.injEq, ChannelReqPacket.mk.injEq, ChannelReqData.toSpec]
    refine ⟨UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by exact hch.symm)), ?_⟩
    clear h_readU8 h_readSshU32 h_readBE4 h_classifyReqType h_readSshBool h_decodeChannelReqBodyExec
      hbe htr hlp hu1 hu2 hbool hbd hbd' hbd''
    simp_all only []
  mp_case obligation =>
    exfalso
    have h_not_le : ∀ {a b : Nat} (u : Window a b), ¬u.lo ≤ u.hi → False := fun u h =>
      h u.inside.2.1
    first
    | exact h_not_le _ (by assumption)
    | ( obtain ⟨_, hlt⟩ := h_readBE4.1.1 _ h_ok_3
        have hpow : UInt64.toNat (2 ^ 32) = 4294967296 := by decide
        rw [UInt64.lt_iff_toNat_lt, hpow] at hlt
        omega)
    | ( have hw_in := (by assumption : Window r.lo r.hi).inside
        have _ := r.inside
        have _ := slice_le_max r_data
        simp only [sizeMax_eq] at *
        omega)
  mp_case pre =>
    have hlen1 := slice_len_eq (by assumption : _ = str1Out.toList)
    have hlen2 := slice_len_eq (by assumption : _ = str2Out.toList)
    have hcls := h_classifyReqType.1 _ h_ok_4
    have htype_eq :
      ∀ {s1 s2 : Slice UInt8} {a b c d e f n : Nat} {w' : Window a b} {u : Window c d}
        {v : Window e f},
        (if w'.lo = 0 ∧ w'.lo + n - w'.lo = r_data.toList.length then s1.toList = r_data.toList
          else s1.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo r_data.toList)) →
          (if w'.lo + u.lo = 0 ∧ u.hi - u.lo = r_data.toList.length then s2.toList = r_data.toList
          else s2.toList = List.take (u.hi - u.lo) (List.drop (w'.lo + u.lo) r_data.toList)) →
          v.lo = u.lo ∧ v.hi = u.hi →
          u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo → Window.rest s1 v = s2.toList :=
      fun {s1 s2 _ _ _ _ _ _ n w' u v} h1 h2 ⟨hv1, hv2⟩ ⟨hu1, hu2⟩ => by
      simp only [Window.rest, hv1, hv2, hu1, hu2]
      by_cases hc : w'.lo = 0 ∧ w'.lo + n - w'.lo = r_data.toList.length
      · rw [ite_eq_left hc] at h1
        have hc2 : w'.lo + u.lo = 0 ∧ u.hi - u.lo = r_data.toList.length := by omega
        rw [ite_eq_left hc2] at h2
        simp [h1, h2, hc.2]
      · rw [ite_eq_right hc] at h1
        have hc2 : ¬(w'.lo + u.lo = 0 ∧ u.hi - u.lo = r_data.toList.length) := by omega
        rw [ite_eq_right hc2] at h2
        simp [h1, h2, hu1, hu2, Nat.add_zero, Nat.sub_zero, List.take_take]
    have hteq := htype_eq (by assumption) (by assumption) (by assumption) (by assumption)
    rw [hteq] at hcls
    refine ⟨by omega, by omega, ?_⟩
    rcases hcls with ⟨hk, hs⟩ | ⟨hk, hs⟩ | ⟨hk, hs⟩ | ⟨hk, hs⟩ | ⟨hk,
      hs⟩ | ⟨hk, hs⟩
    · exact Or.inl ⟨congrArg UInt8.toNat hk, hs⟩
    · exact Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨congrArg UInt8.toNat hk, hs⟩))))
  mp_case post =>
    have h_rm := (slice_le_max r_data).2
    have h_lo_hi : ∀ {a b : Nat} (u : Window a b), u.lo ≤ u.hi := fun u => u.inside.2.1
    have h_hi_b : ∀ {a b : Nat} (u : Window a b), u.hi ≤ b := fun u => u.inside.2.2.1
    repeat' apply And.intro
    all_goals
      first
      | exact h_rm
      | exact (slice_le_max _).2
      | exact Nat.zero_le _
      | exact h_lo_hi _
      | exact h_hi_b _
      | ( have h_r := r.inside
          have h_u := (by assumption : Window r.lo r.hi).inside
          have _ := (by assumption : _ ∧ _ ≤ r_data.toList.length)
          omega)
      | ( have _ := (by assumption : _ = 0 ∧ _ = _ - _)
          have _ := (by assumption : _ ∧ _ ≤ r_data.toList.length)
          omega)
      | ( have h_c :
            ∀ {a b c d e f n : Nat} {w' : Window a b} {u : Window c d} {v : Window e f}
              (z : Window v.lo v.hi),
              v.lo = u.lo ∧ v.hi = u.hi →
                u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo →
                w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ r_data.toList.length →
                z.hi ≤ r_data.toList.length :=
            fun z ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by
            have h1 := z.inside.2.2.1
            omega
          apply h_c
          all_goals assumption)
      | ( have h_tr_hi :
            ∀ {s x : Slice UInt8} {n a b c d : Nat} {w' : Window a b} {u : Window c d},
              (@ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
                  (x.toList = s.toList)
                  (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))) →
                u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo →
                w'.lo ≤ w'.lo + n ∧
                  w'.lo + n ≤ s.toList.length → u.hi ≤ x.toList.length :=
            fun {s x n _ _ _ _ w' u} ht ⟨_, hu⟩ ⟨_, hw⟩ => by
            by_cases hc : w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length
            · have hxs : x.toList = s.toList := by
                rw [show @ite Prop _ instDecidableAnd _ _ = (x.toList = s.toList) from
                    ite_eq_left hc] at ht
                exact ht
              have := congrArg List.length hxs; omega
            · have hxt : x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList) := by
                rw [show
                    @ite Prop _ instDecidableAnd _ _ =
                      (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))
                    from ite_eq_right hc] at ht
                exact ht
              have := congrArg List.length hxt
              simp only [List.length_take, List.length_drop] at this; omega
          apply h_tr_hi
          all_goals assumption)

private mp def writeChanPrefix (w : &mut Writer UInt8) (ch : UInt32) (reqType : &[UInt8])
  (wr : Bool) requires reqType.len ≤ maxChanReqTypeLen ∧
    w.pos + 10 + reqType.len ≤ w.end ensures
  w'.bytes =
      w.bytes ++
        (fmtU8 sshMsgChannelRequest ++ fmtBE 4 ch ++ fmtLengthPrefixed reqType.toList ++
          fmtU8 (if wr then 1 else 0)) ∧
    w'.pos = w.pos + 10 + reqType.len ∧ w'.end = w.end :
  Unit := do
  writeU8 (&mut w) sshMsgChannelRequest
  writeBE4 (&mut w) ch.toUInt64
  writeLengthPrefixed (&mut w) reqType
  writeU8 (&mut w) (if wr then 1 else 0)

mp prove writeChanPrefix by
  mp_vcgen
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp only [writeChanPrefix.Pre, writeChanPrefix.Post, writeU8.Pre, writeU8.Post, writeBE4.Pre,
      writeBE4.Post, writeLengthPrefixed.Pre, writeLengthPrefixed.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
      sizeMax_eq, UInt32.toNat_toUInt64] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact slice_le_max _
      | exact (slice_le_max _).2
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_bounds_via _ _ _ (by assumption)
      | exact window_sub_bounds_chain _ _ _ _ (by assumption)
      | ( have hlen := congrArg List.length (by assumption : _ = w_data.toList)
          try have hrt := congrArg List.length (by assumption : _ = reqType.toList)
          have hw_in : ∀ {a b : Nat} (u : Window a b),
            a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b := fun u =>
            ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
          try have := hw_in (by assumption : Window 0 w_data.toList.length)
          have := w.inside; have := w_data.bounded; omega)
      | (have := UInt32.toNat_lt ch; omega)
      | ( refine ⟨Nat.le_refl _, ?_⟩
          try clear h_writeU8 h_writeBE4 h_writeLengthPrefixed h_pre
          simp_all only [Vector.length_toList])
      | omega
  case post.then =>
    simp_all only [fmtU8, List.append_assoc, and_true, ↓reduceIte]
    refine ⟨?_, by omega⟩
    rw [← h_writeU8_2.1.2.1, h_writeU8_2.1.1, ← h_writeLengthPrefixed.1.2.1,
      h_writeLengthPrefixed.1.1, ← h_writeBE4.1.2.1, h_writeBE4.1.1, ← h_writeU8.1.2.1,
      h_writeU8.1.1]
    simp only [List.append_assoc]
    rfl
  case
    post.else =>
    simp_all only [fmtU8, List.append_assoc, and_true, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, by omega⟩
    rw [← h_writeU8_2.1.2.1, h_writeU8_2.1.1, ← h_writeLengthPrefixed.1.2.1,
      h_writeLengthPrefixed.1.1, ← h_writeBE4.1.2.1, h_writeBE4.1.1, ← h_writeU8.1.2.1,
      h_writeU8.1.1]
    simp only [List.append_assoc]
    rfl

private mp def writeWinDims (w : &mut Writer UInt8) (cols rows xpix ypix : UInt32) requires
  w.pos + 16 ≤ w.end ensures
  w'.bytes = w.bytes ++ (fmtBE 4 cols ++ fmtBE 4 rows ++ fmtBE 4 xpix ++ fmtBE 4 ypix) ∧
    w'.pos = w.pos + 16 ∧ w'.end = w.end :
  Unit := do
  writeBE4 (&mut w) cols.toUInt64
  writeBE4 (&mut w) rows.toUInt64
  writeBE4 (&mut w) xpix.toUInt64
  writeBE4 (&mut w) ypix.toUInt64

mp prove writeWinDims by
  mp_vcgen
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp only [writeWinDims.Pre, writeWinDims.Post, writeBE4.Pre, writeBE4.Post, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, sizeMax_eq, UInt32.toNat_toUInt64] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact slice_le_max _
      | exact (slice_le_max _).2
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_bounds_via _ _ _ (by assumption)
      | exact window_sub_bounds_chain _ _ _ _ (by assumption)
      | ( have hlen := congrArg List.length (by assumption : _ = w_data.toList)
          try have hrt := congrArg List.length (by assumption : _ = reqType.toList)
          have hw_in : ∀ {a b : Nat} (u : Window a b),
            a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b := fun u =>
            ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
          try have := hw_in (by assumption : Window 0 w_data.toList.length)
          have := w.inside; have := w_data.bounded; omega)
      | ( have := UInt32.toNat_lt cols
          have := UInt32.toNat_lt rows
          have := UInt32.toNat_lt xpix
          have := UInt32.toNat_lt ypix
          omega)
      | ( refine ⟨Nat.le_refl _, ?_⟩
          try clear h_writeBE4 h_writeBE4_2 h_writeBE4_3 h_pre
          simp_all only [Vector.length_toList])
      | omega
  case post =>
    simp_all only [List.append_assoc, and_true]
    rw [← h_writeBE4_4.1.2.1, h_writeBE4_4.1.1, ← h_writeBE4_3.1.2.1, h_writeBE4_3.1.1, ←
      h_writeBE4_2.1.2.1, h_writeBE4_2.1.1, ← h_writeBE4.1.2.1, h_writeBE4.1.1]
    simp_all only [List.append_assoc]

-- Encode a valid `ChannelReqData` and its variable strings into `w` using `Codec` writers.
public mp def encodeChannelRequestExec (w : &mut Writer UInt8) (d : &ChannelReqData)
  (str1 str2 : &[UInt8]) requires
  chanReqValid d str1.toList str2.toList ∧ w.pos + maxChanReqWireLen ≤ w.end ensures
  w'.bytes = w.bytes ++ encodeChannelRequest (d.toSpec str1.toList str2.toList) ∧
    w'.pos = w.pos + (encodeChannelRequest (d.toSpec str1.toList str2.toList)).length ∧
    w'.end = w.end :
  Unit := do
  if d.kind == reqKindPtyReq then
    writeChanPrefix (&mut w) d.recipientChannel (&"pty-req") d.wantReply
    writeLengthPrefixed (&mut w) str1
    writeWinDims (&mut w) d.cols d.rows d.xpixel d.ypixel
    writeLengthPrefixed (&mut w) str2
  else if d.kind == reqKindWindowChange then
    writeChanPrefix (&mut w) d.recipientChannel (&"window-change") false
    writeWinDims (&mut w) d.cols d.rows d.xpixel d.ypixel
  else if d.kind == reqKindShell then
    writeChanPrefix (&mut w) d.recipientChannel (&"shell") d.wantReply
  else if d.kind == reqKindExec then
    writeChanPrefix (&mut w) d.recipientChannel (&"exec") d.wantReply
    writeLengthPrefixed (&mut w) str1
  else if d.kind == reqKindSubsystem then
    writeChanPrefix (&mut w) d.recipientChannel (&"subsystem") d.wantReply
    writeLengthPrefixed (&mut w) str1
  else
    writeChanPrefix (&mut w) d.recipientChannel (&"env") d.wantReply
    writeLengthPrefixed (&mut w) str1
    writeLengthPrefixed (&mut w) str2

mp prove encodeChannelRequestExec by
  mp_vcgen
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp only [encodeChannelRequestExec.Pre, encodeChannelRequestExec.Post, writeChanPrefix.Pre,
      writeChanPrefix.Post, writeWinDims.Pre, writeWinDims.Post, writeLengthPrefixed.Pre,
      writeLengthPrefixed.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq, beq_iff_eq] at *
  all_goals
    try (
        show Lean.Order.bot PUnit.unit
        exfalso
        omega)
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact ⟨Nat.le_refl _, by decide⟩
      | decide
      | exact slice_le_max _
      | exact (slice_le_max _).2
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_bounds_via _ _ _ (by assumption)
      | exact window_sub_bounds_chain _ _ _ _ (by assumption)
      | exact window_eq_bounds w (Nat.le_refl _) (by assumption)
      | ( have := h_writeChanPrefix.1.2.1
          try have := h_writeLengthPrefixed.1.2.1
          try have := h_writeWinDims.1.2.1
          try have := h_writeLengthPrefixed_2.1.2.1
          have := h_pre.2
          simp only [Vector.length_toList, maxChanReqWireLen, maxChanReqTypeLen, maxTermLen,
            maxModesLen, maxCmdLen, maxSubsysLen, maxEnvNameLen, maxEnvValLen] at *
          first
          | ( have hl : ∀ {xs ys : List UInt8}, xs = ys → xs.length = ys.length := fun h =>
                congrArg List.length h
              have hrt := hl (by assumption : _ = (Vector.mk _ _).toList)
              simp only [Vector.length_toList, List.length_cons, List.length_nil] at hrt
              refine ⟨by omega, by omega⟩)
          | ( have hl : ∀ {xs ys : List UInt8}, xs = ys → xs.length = ys.length := fun h =>
                congrArg List.length h
              have h1 := hl (by assumption : _ = str1.toList)
              rcases h_pre.1 with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _,
                _⟩ |
                  ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
                omega)
          | ( have hl : ∀ {xs ys : List UInt8}, xs = ys → xs.length = ys.length := fun h =>
                congrArg List.length h
              have h2 := hl (by assumption : _ = str2.toList)
              rcases h_pre.1 with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _,
                _⟩ |
                  ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
                omega)
          | omega)
      | ( refine ⟨Nat.le_refl _, ?_⟩
          have hlen := fun {s1 s2 : List UInt8} (h : s1 = s2) => congrArg List.length h
          first
          | rfl
          | exact hlen (by assumption : _ = w_data.toList)
          | ( try clear h_writeChanPrefix
              try clear h_writeLengthPrefixed
              try clear h_writeWinDims
              try clear h_writeLengthPrefixed_2
              try clear h_pre
              simp_all only [Vector.length_toList]))
  all_goals
    try (
        have := h_pre.2
        simp only [Vector.length_toList, maxChanReqWireLen, maxChanReqTypeLen, maxTermLen,
          maxModesLen, maxCmdLen, maxSubsysLen, maxEnvNameLen, maxEnvValLen] at *
        first
        | omega
        | ( refine ⟨by decide, ?_⟩
            rcases h_pre.1 with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _,
              _⟩ | ⟨_, _, _, _⟩ |
                ⟨_, _, _, _⟩ <;>
              omega))
  mp_case obligation =>
    exfalso
    omega
  mp_case pre =>
    try have _ := h_writeChanPrefix.1.2.1
    try have _ := h_writeLengthPrefixed.1.2.1
    try have _ := h_writeWinDims.1.2.1
    try have hl4 := h_writeLengthPrefixed_2.1.2.1
    have hv := h_pre.1
    have _ := h_pre.2
    rcases hv with ⟨hk, _, _⟩ | ⟨hk, _, _, _⟩ | ⟨hk, _, _⟩ | ⟨hk, _, _, _⟩ | ⟨hk,
      _, _, _⟩ |
      ⟨hk, _, _, _⟩
    all_goals
      try
        simp only [maxTermLen, maxModesLen, maxCmdLen, maxSubsysLen, maxEnvNameLen,
          maxEnvValLen] at *
    all_goals try exact absurd (h_then.symm.trans hk) (by decide)
    all_goals
      try
        exact
          absurd
            (by
              simpa [reqKindPtyReq, reqKindWindowChange, reqKindShell, reqKindExec,
                reqKindSubsystem, reqKindEnv] using hk)
            (by assumption)
    all_goals
      first
      | omega
      | ( have h1 :=
            congrArg List.length
              (by assumption : _ = Vector.toList (Vector.mk { toList := _ :: _ } _))
          simp only [Vector.toList_mk, List.length_cons, List.length_nil] at h1
          first
          | exact ⟨by omega, by omega⟩
          | omega)
      | ( have h1 := congrArg List.length (by assumption : _ = str1.toList)
          try (
              have hx1 :=
                congrArg List.length
                  (by assumption : _ = Vector.toList (Vector.mk { toList := _ :: _ } _))
              simp only [Vector.toList_mk, List.length_cons, List.length_nil] at hx1)
          first
          | exact ⟨by omega, by omega⟩
          | omega)
      | ( have h1 := congrArg List.length (by assumption : _ = str2.toList)
          try (have hs1 := congrArg List.length (by assumption : _ = str1.toList))
          try (
              have hx1 := congrArg List.length (by assumption : _ = (#b"pty-req").toList)
              have hlen7 : (#b"pty-req").toList.length = 7 := by decide
              rw [hlen7] at hx1)
          try (
              have hx1 := congrArg List.length (by assumption : _ = (#b"env").toList)
              have hlen3 : (#b"env").toList.length = 3 := by decide
              rw [hlen3] at hx1)
          first
          | exact ⟨by omega, by omega⟩
          | omega)
  case post.then =>
    refine ⟨?_, ?_⟩
    · rcases h_pre.1 with ⟨hk, h1, h2⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
      _⟩ | ⟨hk, _⟩
      · refine ⟨?_, ?_, ?_⟩
        · have hw1 := h_writeChanPrefix.1.1
          have hw2 := h_writeLengthPrefixed.1.1
          have hw3 := h_writeWinDims.1.1
          have hw4 := h_writeLengthPrefixed_2.1.1
          clear h_writeChanPrefix h_writeLengthPrefixed h_writeWinDims h_writeLengthPrefixed_2
          simp_all only [List.append_assoc, encodeChannelRequest, ChannelReqData.toSpec,
            ChannelReq.typeBytes, ChannelReq.wantReply, ChannelReq.bodyBytes, reqKindPtyReq,
            ↓reduceIte, Vector.toList_mk, sshMsgChannelRequest]
        · have hl1 := h_writeChanPrefix.1.2.1
          have hl2 := h_writeLengthPrefixed.1.2.1
          have hl3 := h_writeWinDims.1.2.1
          have hl4 := h_writeLengthPrefixed_2.1.2.1
          have ha1 := h_writeChanPrefix.1.2.2
          clear h_writeLengthPrefixed_2 h_writeWinDims h_writeLengthPrefixed h_writeChanPrefix
          simp only [encodeChannelRequest, ChannelReqData.toSpec, ChannelReq.typeBytes,
            ChannelReq.wantReply, ChannelReq.bodyBytes, fmtU8, hk, reqKindPtyReq, ↓reduceIte,
            length_fmtBE, length_fmtLengthPrefixed, List.length_append, List.length_cons,
            List.length_nil, Vector.toList_mk, List.append_assoc]
          simp_all only [Vector.toList_mk, List.length_cons, List.length_nil]
          omega
        · omega
      all_goals
        rw [hk] at h_then
        exact absurd h_then (by decide)
    · omega
  case
    post.else.then =>
    rcases h_pre.1 with ⟨hk, _⟩ | ⟨hk, _, _, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
      _⟩ | ⟨hk, _⟩
    · rw [hk] at h_else
      exact absurd h_else (by decide)
    · refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
      · have hw1 := h_writeChanPrefix.1.1
        have hw2 := h_writeWinDims.1.1
        clear h_writeWinDims h_writeChanPrefix
        simp_all only [List.append_assoc, encodeChannelRequest, ChannelReqData.toSpec,
          ChannelReq.typeBytes, ChannelReq.wantReply, ChannelReq.bodyBytes, reqKindWindowChange,
          ↓reduceIte, Vector.toList_mk, sshMsgChannelRequest]
      · have hl1 := h_writeChanPrefix.1.2.1
        have hl2 := h_writeWinDims.1.2.1
        clear h_writeWinDims h_writeChanPrefix
        simp [encodeChannelRequest, ChannelReqData.toSpec, ChannelReq.typeBytes,
          ChannelReq.wantReply, ChannelReq.bodyBytes, fmtU8, hk, reqKindPtyReq, reqKindWindowChange,
          length_fmtBE, length_fmtLengthPrefixed, List.length_append, List.length_cons,
          List.length_nil, Vector.toList_mk]
        simp_all only [Vector.toList_mk, List.length_cons, List.length_nil]
        try omega
      · omega
    all_goals
      rw [hk] at h_then
      exact absurd h_then (by decide)
  case
    post.else.else.then =>
    rcases h_pre.1 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _, _⟩ | ⟨hk, _⟩ | ⟨hk,
      _⟩ | ⟨hk, _⟩
    · rw [hk] at h_else
      exact absurd h_else (by decide)
    · rw [hk] at h_else_2
      exact absurd h_else_2 (by decide)
    · refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
      · have hw1 := h_writeChanPrefix.1.1
        clear h_writeChanPrefix
        simp_all only [List.append_assoc, List.append_nil, encodeChannelRequest,
          ChannelReqData.toSpec, ChannelReq.typeBytes, ChannelReq.wantReply, ChannelReq.bodyBytes,
          reqKindShell, ↓reduceIte, Vector.toList_mk, sshMsgChannelRequest]
      · have hl1 := h_writeChanPrefix.1.2.1
        clear h_writeChanPrefix
        simp [encodeChannelRequest, ChannelReqData.toSpec, ChannelReq.typeBytes,
          ChannelReq.wantReply, ChannelReq.bodyBytes, fmtU8, hk, reqKindPtyReq, reqKindWindowChange,
          reqKindShell, length_fmtBE, length_fmtLengthPrefixed, List.length_append,
          List.length_cons, List.length_nil, Vector.toList_mk]
        simp_all only [Vector.toList_mk, List.length_cons, List.length_nil]
        try omega
      · omega
    all_goals
      rw [hk] at h_then
      exact absurd h_then (by decide)
  case
    post.else.else.else.then =>
    rcases h_pre.1 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, h1, h2, h3⟩ | ⟨hk,
      _⟩ | ⟨hk, _⟩
    · rw [hk] at h_else
      exact absurd h_else (by decide)
    · rw [hk] at h_else_2
      exact absurd h_else_2 (by decide)
    · rw [hk] at h_else_3
      exact absurd h_else_3 (by decide)
    · refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
      · have hw1 := h_writeChanPrefix.1.1
        have hw2 := h_writeLengthPrefixed.1.1
        clear h_writeLengthPrefixed h_writeChanPrefix
        simp_all only [List.append_assoc, encodeChannelRequest, ChannelReqData.toSpec,
          ChannelReq.typeBytes, ChannelReq.wantReply, ChannelReq.bodyBytes, reqKindExec,
            ↓reduceIte,
          Vector.toList_mk, sshMsgChannelRequest]
      · have hl1 := h_writeChanPrefix.1.2.1
        have hl2 := h_writeLengthPrefixed.1.2.1
        clear h_writeLengthPrefixed h_writeChanPrefix
        simp [encodeChannelRequest, ChannelReqData.toSpec, ChannelReq.typeBytes,
          ChannelReq.wantReply, ChannelReq.bodyBytes, fmtU8, hk, reqKindPtyReq, reqKindWindowChange,
          reqKindShell, reqKindExec, length_fmtBE, length_fmtLengthPrefixed, List.length_append,
          List.length_cons, List.length_nil, Vector.toList_mk]
        simp_all only [Vector.toList_mk, List.length_cons, List.length_nil]
        try omega
      · omega
    all_goals
      rw [hk] at h_then
      exact absurd h_then (by decide)
  case
    post.else.else.else.else.then =>
    rcases h_pre.1 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, h1, h2,
      h3⟩ | ⟨hk, _⟩
    · rw [hk] at h_else
      exact absurd h_else (by decide)
    · rw [hk] at h_else_2
      exact absurd h_else_2 (by decide)
    · rw [hk] at h_else_3
      exact absurd h_else_3 (by decide)
    · rw [hk] at h_else_4
      exact absurd h_else_4 (by decide)
    · refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
      · have hw1 := h_writeChanPrefix.1.1
        have hw2 := h_writeLengthPrefixed.1.1
        clear h_writeLengthPrefixed h_writeChanPrefix
        simp_all only [List.append_assoc, encodeChannelRequest, ChannelReqData.toSpec,
          ChannelReq.typeBytes, ChannelReq.wantReply, ChannelReq.bodyBytes, reqKindSubsystem,
          ↓reduceIte, Vector.toList_mk, sshMsgChannelRequest]
      · have hl1 := h_writeChanPrefix.1.2.1
        have hl2 := h_writeLengthPrefixed.1.2.1
        clear h_writeLengthPrefixed h_writeChanPrefix
        simp [encodeChannelRequest, ChannelReqData.toSpec, ChannelReq.typeBytes,
          ChannelReq.wantReply, ChannelReq.bodyBytes, fmtU8, hk, reqKindPtyReq, reqKindWindowChange,
          reqKindShell, reqKindExec, reqKindSubsystem, length_fmtBE, length_fmtLengthPrefixed,
          List.length_append, List.length_cons, List.length_nil, Vector.toList_mk]
        simp_all only [Vector.toList_mk, List.length_cons, List.length_nil]
        try omega
      · omega
    all_goals
      rw [hk] at h_then
      exact absurd h_then (by decide)
  case
    post.else.else.else.else.else =>
    rcases h_pre.1 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk,
      _⟩ | ⟨hk, h1, h2, h3⟩
    · rw [hk] at h_else
      exact absurd h_else (by decide)
    · rw [hk] at h_else_2
      exact absurd h_else_2 (by decide)
    · rw [hk] at h_else_3
      exact absurd h_else_3 (by decide)
    · rw [hk] at h_else_4
      exact absurd h_else_4 (by decide)
    · rw [hk] at h_else_5
      exact absurd h_else_5 (by decide)
    · refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
      · have hw1 := h_writeChanPrefix.1.1
        have hw2 := h_writeLengthPrefixed.1.1
        have hw3 := h_writeLengthPrefixed_2.1.1
        clear h_writeLengthPrefixed_2 h_writeLengthPrefixed h_writeChanPrefix
        simp_all only [List.append_assoc, encodeChannelRequest, ChannelReqData.toSpec,
          ChannelReq.typeBytes, ChannelReq.wantReply, ChannelReq.bodyBytes, reqKindEnv,
            ↓reduceIte,
          Vector.toList_mk, sshMsgChannelRequest]
      · have hl1 := h_writeChanPrefix.1.2.1
        have hl2 := h_writeLengthPrefixed.1.2.1
        have hl3 := h_writeLengthPrefixed_2.1.2.1
        clear h_writeLengthPrefixed_2 h_writeLengthPrefixed h_writeChanPrefix
        simp [encodeChannelRequest, ChannelReqData.toSpec, ChannelReq.typeBytes,
          ChannelReq.wantReply, ChannelReq.bodyBytes, fmtU8, hk, reqKindPtyReq, reqKindWindowChange,
          reqKindShell, reqKindExec, reqKindSubsystem, reqKindEnv, length_fmtBE,
          length_fmtLengthPrefixed, List.length_append, List.length_cons, List.length_nil,
          Vector.toList_mk]
        simp_all only [Vector.toList_mk, List.length_cons, List.length_nil]
        try omega
      · omega

end Millipede.Examples.Ssh.Channel

mp unit
