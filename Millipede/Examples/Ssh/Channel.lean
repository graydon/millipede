module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec
public import Millipede.Lib.WireCodec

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
open Millipede.Lib.WireCodec

/-! ## Protocol constants and bounds -/

/-- SSH connection protocol message number for `SSH_MSG_CHANNEL_REQUEST` (RFC 4254 §5.4). -/
public abbrev sshMsgChannelRequest : UInt8 :=
  98

/-- Maximum length in bytes of a `pty-req` `TERM` string. -/
public abbrev maxTermLen : Nat :=
  64

/-- Maximum length in bytes of RFC 4254 §8 encoded terminal modes. -/
public abbrev maxModesLen : Nat :=
  512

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
  512

/-- Maximum length in bytes of a channel request type name. -/
public abbrev maxChanReqTypeLen : Nat :=
  32

/-- Maximum wire size in bytes of a supported `SSH_MSG_CHANNEL_REQUEST` message. -/
public abbrev maxChanReqWireLen : Nat :=
  1024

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
  | 0 => failure
  | fuel + 1 => do
    let op ← u8
    if op = ttyOpEnd then
      eofP
      pure []
    else
      if op.toNat ≤ ttyOpMaxArg.toNat then
        let arg ← be4
        let tail ← decodeTermModesFrom fuel
        pure (⟨op, UInt32.ofNat arg⟩ :: tail)
      else
        failure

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
        simp only [decodeTermModesFrom, parser_bind, parser_pure, parser_failure, bindP,
          u8_cons] at h ⊢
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
    (hy : ys.length ≤ a) (hab : a ≤ b) (hn : decodeTermModesFrom a ys = none) :
    decodeTermModesFrom b ys = none := by
  induction a generalizing b ys with
  | zero =>
    have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases b <;> simp [decodeTermModesFrom, bindP, u8]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases ys with
      | nil => simp [decodeTermModesFrom, bindP, u8]
      | cons op rs =>
        simp only [List.length_cons] at hy
        simp only [decodeTermModesFrom, parser_bind, parser_pure, parser_failure, bindP,
          u8_cons] at hn ⊢
        by_cases h0 : op = ttyOpEnd
        · rw [ite_eq_left h0] at hn ⊢
          exact hn
        · by_cases hle' : op.toNat ≤ ttyOpMaxArg.toNat
          · simp only [h0, hle', ↓reduceIte, bindP] at hn ⊢
            cases hbe : be4 rs with
            | none => simp
            | some pair =>
              rw [hbe] at hn
              dsimp only at hn ⊢
              have hplen : pair.2.length ≤ a := by
                obtain ⟨_, _, hpr⟩ := (be4_eq_some _ _ _).mp hbe
                rw [hpr, List.length_drop]
                omega
              cases hta : decodeTermModesFrom a pair.2 with
              | some qa => simp [hta] at hn
              | none =>
                rw [ih hplen (by omega) hta]
          · simp [h0, hle']

private theorem decodeTermModesFrom_fuel_irrel {m1 m2 : Nat} {xs : List UInt8} (h1 : xs.length ≤ m1)
    (h2 : xs.length ≤ m2) : decodeTermModesFrom m1 xs = decodeTermModesFrom m2 xs := by
  cases h : decodeTermModesFrom m1 xs with
  | some res =>
    by_cases hle : m1 ≤ m2
    · exact (decodeTermModesFrom_fuel_mono h1 hle h).symm
    · cases h' : decodeTermModesFrom m2 xs with
      | some res' =>
        have heq := decodeTermModesFrom_fuel_mono (m2 := m1) h2 (Nat.le_of_not_le hle) h'
        rw [h] at heq
        exact heq
      | none =>
        have hnone := decodeTermModesFrom_fuel_step (b := m1) h2 (by omega) h'
        rw [h] at hnone
        cases hnone
  | none =>
    cases h' : decodeTermModesFrom m2 xs with
    | none => rfl
    | some res' =>
      by_cases hle : m2 ≤ m1
      · have heq := decodeTermModesFrom_fuel_mono h2 hle h'
        rw [h] at heq
        cases heq
      · have hnone := decodeTermModesFrom_fuel_step (b := m2) h1 (by omega) h
        rw [h'] at hnone
        cases hnone

private theorem decodeTermModesFrom_encode (fuel : Nat) (ms : List TermMode)
    (hfuel : 5 * ms.length + 1 ≤ fuel)
    (hops : ∀ m ∈ ms, 1 ≤ m.opcode.toNat ∧ m.opcode.toNat ≤ ttyOpMaxArg.toNat) :
    decodeTermModesFrom fuel (encodeTermModes ms) = some (ms, []) := by
  induction ms generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ => simp [encodeTermModes, decodeTermModesFrom, fmtU8, bindP, u8, eofP, pureP]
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
            simp at hfuel
            omega)
          (fun x hx => hops x (by simp [hx]))
      simp only [encodeTermModes, fmtU8, List.cons_append, List.nil_append, decodeTermModesFrom,
        parser_bind, parser_pure, parser_failure, bindP, u8_cons, hne, ↓reduceIte, hm.2]
      rw [be4_encode m.arg.toNat m.arg.toNat_lt (encodeTermModes rest)]
      dsimp only
      rw [hrest]
      simp [pureP]

/-- `decodeTermModes` inverts `encodeTermModes` on every well-formed terminal mode list. -/
public theorem decodeTermModes_encode {ms : List TermMode} (hwf : WellFormedTermModes ms) :
    decodeTermModes (encodeTermModes ms) = some ms := by
  have hlen := length_encodeTermModes ms
  have hle : (encodeTermModes ms).length ≤ maxModesLen := by
    have := hwf.2
    omega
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
  | .env _ name value => 1 ≤ name.length ∧ name.length ≤ maxEnvNameLen ∧ value.length ≤ maxEnvValLen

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
public def sshBool : Parser Bool := do
  let b ← u8
  if b = 0 then
    pure false
  else if b = 1 then
    pure true
  else
    failure

/-- Parse a `uint32` as `UInt32` from four big-endian bytes. -/
@[expose]
public def sshU32 : Parser UInt32 :=
  u32BE

/-- Parse the type-specific body of a `ChannelReq` given its type bytes and `want_reply`. -/
@[expose]
public def parseChannelReqBody (reqType : List UInt8) (wr : Bool) : Parser ChannelReq :=
  if reqType = (#b"pty-req").toList then do
    let term ← lengthPrefixed maxTermLen
    let cols ← sshU32
    let rows ← sshU32
    let xpix ← sshU32
    let ypix ← sshU32
    let modes ← lengthPrefixed maxModesLen
    pure (.ptyReq wr term cols rows xpix ypix modes)
  else
    if reqType = (#b"window-change").toList then do
      guardP (!wr)
      let cols ← sshU32
      let rows ← sshU32
      let xpix ← sshU32
      let ypix ← sshU32
      pure (.windowChange cols rows xpix ypix)
    else
      if reqType = (#b"shell").toList then pure (.shell wr)
      else
        if reqType = (#b"exec").toList then do
          let cmd ← lengthPrefixed maxCmdLen
          guardP (decide (1 ≤ cmd.length))
          pure (.exec wr cmd)
        else
          if reqType = (#b"subsystem").toList then do
            let name ← lengthPrefixed maxSubsysLen
            guardP (decide (1 ≤ name.length))
            pure (.subsystem wr name)
          else
            if reqType = (#b"env").toList then do
              let name ← lengthPrefixed maxEnvNameLen
              guardP (decide (1 ≤ name.length))
              let value ← lengthPrefixed maxEnvValLen
              pure (.env wr name value)
            else failure

/-- Parser for an `SSH_MSG_CHANNEL_REQUEST` packet consuming the whole frame. -/
@[expose]
public def channelRequestP : Parser ChannelReqPacket := do
  let msg ← u8
  guardP (msg == sshMsgChannelRequest)
  let ch ← sshU32
  let reqType ← lengthPrefixed maxChanReqTypeLen
  let wr ← sshBool
  let req ← parseChannelReqBody reqType wr
  pure ⟨ch, req⟩

/-- Decode an `SSH_MSG_CHANNEL_REQUEST` wire payload within `maxChanReqWireLen`. -/
@[expose]
public def decodeChannelRequest (raw : List UInt8) : Option ChannelReqPacket :=
  if raw.length ≤ maxChanReqWireLen then within raw channelRequestP else none

/-- Every well-formed `ChannelReqPacket` encodes within `maxChanReqWireLen`.
Case-splits on the request variant and sums fixed header, string, and payload lengths. -/
public theorem length_encodeChannelRequest {p : ChannelReqPacket} (hwf : p.WellFormed) :
    (encodeChannelRequest p).length ≤ maxChanReqWireLen := by
  cases hreq : p.req with
  | ptyReq want term cols rows xp yp modes =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have hlen : (#b"pty-req").toList.length = 7 := by decide
    rw [hlen]
    unfold maxChanReqWireLen maxTermLen maxModesLen at *
    omega
  | windowChange cols rows xp yp =>
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have hlen : (#b"window-change").toList.length = 13 := by decide
    rw [hlen]
    unfold maxChanReqWireLen
    omega
  | shell want =>
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, List.length_nil,
      length_fmtBE, length_fmtLengthPrefixed]
    have hlen : (#b"shell").toList.length = 5 := by decide
    rw [hlen]
    unfold maxChanReqWireLen
    omega
  | exec want cmd =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have hlen : (#b"exec").toList.length = 4 := by decide
    rw [hlen]
    unfold maxChanReqWireLen maxCmdLen at *
    omega
  | subsystem want name =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have hlen : (#b"subsystem").toList.length = 9 := by decide
    rw [hlen]
    unfold maxChanReqWireLen maxSubsysLen at *
    omega
  | env want name value =>
    simp only [ChannelReqPacket.WellFormed, hreq] at hwf
    simp only [encodeChannelRequest, hreq, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, fmtU8, List.length_append, List.length_singleton, length_fmtBE,
      length_fmtLengthPrefixed]
    have hlen : (#b"env").toList.length = 3 := by decide
    rw [hlen]
    unfold maxChanReqWireLen maxEnvNameLen maxEnvValLen at *
    omega

private theorem sshBool_fmt (b : Bool) (tail : List UInt8) :
    sshBool (fmtU8 (if b then 1 else 0) ++ tail) = some (b, tail) := by
  cases b <;> simp [sshBool, fmtU8, parser_bind, parser_pure, parser_failure, bindP, u8, pureP]

private theorem sshU32_fmt (v : UInt32) (tail : List UInt8) :
    sshU32 (fmtBE 4 v.toNat ++ tail) = some (v, tail) :=
  u32BE_encode v tail

private theorem typeBytes_len_le (r : ChannelReq) :
    r.typeBytes.length ≤ maxChanReqTypeLen ∧ r.typeBytes.length < 2 ^ 32 := by
  cases r
  all_goals
    simp only [ChannelReq.typeBytes]
    decide

/-- `parseChannelReqBody` inverts `ChannelReq.bodyBytes` for `pty-req` and `window-change`. -/
private theorem parseChannelReqBody_encode_pty {req : ChannelReq}
    (hwf : (ChannelReqPacket.mk 0 req).WellFormed)
    (hcase : (∃ wr t c r x y m, req = .ptyReq wr t c r x y m) ∨
      (∃ c r x y, req = .windowChange c r x y)) :
    parseChannelReqBody req.typeBytes req.wantReply req.bodyBytes = some (req, []) := by
  rcases hcase with ⟨wr, term, cols, rows, xpix, ypix, modes, rfl⟩ | ⟨cols, rows, xpix, ypix, rfl⟩
  · simp only [ChannelReqPacket.WellFormed] at hwf
    have htm : term.length < 2 ^ 32 := by
      unfold maxTermLen at hwf
      omega
    have hmd : modes.length < 2 ^ 32 := by
      unfold maxModesLen at hwf
      omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, ↓reduceIte, parser_bind, parser_pure, bindP, List.append_assoc]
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
    simp [pureP]
  · simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, Bool.not_false, guardP_true, parser_bind, parser_pure,
      bindP, List.append_assoc,
      show (#b"window-change").toList ≠ (#b"pty-req").toList by decide, ↓reduceIte]
    rw [sshU32_fmt cols]
    dsimp only
    rw [sshU32_fmt rows]
    dsimp only
    rw [sshU32_fmt xpix]
    dsimp only
    rw [show fmtBE 4 ypix.toNat = fmtBE 4 ypix.toNat ++ [] by simp, sshU32_fmt ypix]
    simp [pureP]

/-- `parseChannelReqBody` inverts `ChannelReq.bodyBytes` for every well-formed `ChannelReq`. -/
private theorem parseChannelReqBody_encode {req : ChannelReq}
    (hwf : (ChannelReqPacket.mk 0 req).WellFormed) :
    parseChannelReqBody req.typeBytes req.wantReply req.bodyBytes = some (req, []) := by
  cases req with
  | ptyReq wr term cols rows xpix ypix modes =>
    exact parseChannelReqBody_encode_pty hwf (Or.inl ⟨wr, term, cols, rows, xpix, ypix, modes, rfl⟩)
  | windowChange cols rows xpix ypix =>
    exact parseChannelReqBody_encode_pty hwf (Or.inr ⟨cols, rows, xpix, ypix, rfl⟩)
  | shell wr =>
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"shell").toList ≠ (#b"pty-req").toList by decide,
      show (#b"shell").toList ≠ (#b"window-change").toList by decide, ↓reduceIte, parser_pure,
      pureP]
  | exec wr cmd =>
    simp only [ChannelReqPacket.WellFormed] at hwf
    have hcm : cmd.length < 2 ^ 32 := by
      unfold maxCmdLen at hwf
      omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"exec").toList ≠ (#b"pty-req").toList by decide,
      show (#b"exec").toList ≠ (#b"window-change").toList by decide,
      show (#b"exec").toList ≠ (#b"shell").toList by decide, ↓reduceIte, parser_bind, parser_pure,
      bindP]
    rw [show fmtLengthPrefixed cmd = fmtLengthPrefixed cmd ++ [] by simp,
      lengthPrefixed_fmt maxCmdLen cmd [] hwf.2 hcm]
    simp [hwf.1, guardP, pureP]
  | subsystem wr name =>
    simp only [ChannelReqPacket.WellFormed] at hwf
    have hnm : name.length < 2 ^ 32 := by
      unfold maxSubsysLen at hwf
      omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"subsystem").toList ≠ (#b"pty-req").toList by decide,
      show (#b"subsystem").toList ≠ (#b"window-change").toList by decide,
      show (#b"subsystem").toList ≠ (#b"shell").toList by decide,
      show (#b"subsystem").toList ≠ (#b"exec").toList by decide, ↓reduceIte, parser_bind,
      parser_pure, bindP]
    rw [show fmtLengthPrefixed name = fmtLengthPrefixed name ++ [] by simp,
      lengthPrefixed_fmt maxSubsysLen name [] hwf.2 hnm]
    simp [hwf.1, guardP, pureP]
  | env wr name value =>
    simp only [ChannelReqPacket.WellFormed] at hwf
    have hnm : name.length < 2 ^ 32 := by
      unfold maxEnvNameLen at hwf
      omega
    have hvl : value.length < 2 ^ 32 := by
      unfold maxEnvValLen at hwf
      omega
    simp only [parseChannelReqBody, ChannelReq.typeBytes, ChannelReq.wantReply,
      ChannelReq.bodyBytes, show (#b"env").toList ≠ (#b"pty-req").toList by decide,
      show (#b"env").toList ≠ (#b"window-change").toList by decide,
      show (#b"env").toList ≠ (#b"shell").toList by decide,
      show (#b"env").toList ≠ (#b"exec").toList by decide,
      show (#b"env").toList ≠ (#b"subsystem").toList by decide, ↓reduceIte, parser_bind,
      parser_pure, bindP]
    rw [lengthPrefixed_fmt maxEnvNameLen name _ hwf.2.1 hnm]
    simp only [hwf.1, decide_true, guardP_true, pureP_eq]
    rw [show fmtLengthPrefixed value = fmtLengthPrefixed value ++ [] by simp,
      lengthPrefixed_fmt maxEnvValLen value [] hwf.2.2 hvl]

/-- `decodeChannelRequest` inverts `encodeChannelRequest` on every well-formed packet. -/
public theorem decodeChannelRequest_encode {p : ChannelReqPacket} (hwf : p.WellFormed) :
    decodeChannelRequest (encodeChannelRequest p) = some p := by
  have hle := length_encodeChannelRequest hwf
  rw [decodeChannelRequest, ite_eq_left hle, within_some]
  obtain ⟨ht1, ht2⟩ := typeBytes_len_le p.req
  simp only [encodeChannelRequest, channelRequestP, fmtU8, List.append_assoc, List.cons_append,
    List.nil_append, parser_bind, parser_pure, bindP]
  rw [u8_cons]
  simp only [beq_self_eq_true, guardP_true, pureP_eq]
  rw [sshU32_fmt p.recipientChannel]
  dsimp only
  rw [lengthPrefixed_fmt maxChanReqTypeLen _ _ ht1 ht2]
  dsimp only
  rw [show (if p.req.wantReply = true then 1 else 0) :: p.req.bodyBytes =
      fmtU8 (if p.req.wantReply then 1 else 0) ++ p.req.bodyBytes from rfl,
    sshBool_fmt p.req.wantReply]
  dsimp only
  rw [parseChannelReqBody_encode (req := p.req) (by simpa [ChannelReqPacket.WellFormed] using hwf)]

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
    (d.kind = reqKindSubsystem ∧ 1 ≤ str1.length ∧ str1.length ≤ maxSubsysLen ∧ str2 = []) ∨
    (d.kind = reqKindEnv ∧
      1 ≤ str1.length ∧ str1.length ≤ maxEnvNameLen ∧ str2.length ≤ maxEnvValLen)

/-- Valid `chanReqValid` parts yield a well-formed `ChannelReqPacket`. -/
public theorem chanReqValid_toSpec {d : ChannelReqData} {str1 str2 : List UInt8}
    (hv : chanReqValid d str1 str2) : (d.toSpec str1 str2).WellFormed := by
  rcases hv with ⟨hk, h1, h2⟩ | ⟨hk, _, _, _⟩ | ⟨hk, _, _⟩ | ⟨hk, h1, h2, _⟩ | ⟨hk, h1, h2, _⟩ |
    ⟨hk, h1, h2, h3⟩
  all_goals
    simp [ChannelReqData.toSpec, ChannelReqPacket.WellFormed, reqKindPtyReq, reqKindWindowChange,
      reqKindShell, reqKindExec, reqKindSubsystem, reqKindEnv, *]

/-! ## Executable RFC 4254 §8 terminal modes validator -/

/-- Single valid terminal-mode step splitting `mid` into opcode, 4-byte argument, and `rem`.
This is a mix of data and proof-only evidence. -/
private structure ModesStep (prev : List UInt8 → Prop) (rem : List UInt8) where
  /-- Byte list remaining after the previous `k` terminal-mode entries. -/
  mid : List UInt8
  /-- Terminal-mode opcode byte. -/
  op : UInt8
  /-- Decoded big-endian 32-bit argument value. -/
  arg : Nat
  /-- Byte list immediately after the opcode byte. -/
  tail : List UInt8
  /-- Preceding prefix relation holds at `mid`. -/
  prevOk : prev mid
  /-- Parsing `u8` at `mid` yields `(op, tail)`. -/
  readOp : u8 mid = some (op, tail)
  /-- Opcode is not the terminator `ttyOpEnd`. -/
  opNeEnd : op ≠ ttyOpEnd
  /-- Opcode lies within the valid 1..159 argument range. -/
  opLeMax : op.toNat ≤ ttyOpMaxArg.toNat
  /-- Parsing `be4` at `tail` yields `(arg, rem)`. -/
  readArg : be4 tail = some (arg, rem)

private def ModesPrefix : Nat → List UInt8 → List UInt8 → Prop
  | 0, xs, rem => rem = xs
  | k + 1, xs, rem => Nonempty (ModesStep (ModesPrefix k xs) rem)

private theorem modesPrefix_len {k : Nat} {xs rem : List UInt8} (h : ModesPrefix k xs rem) :
    xs.length = 5 * k + rem.length := by
  induction k generalizing rem with
  | zero =>
    simp [ModesPrefix] at h
    simp [h]
  | succ k ih =>
    obtain ⟨s⟩ := h
    have h1 := ih s.prevOk
    have h2 := (u8_eq_some _ _ _).mp s.readOp
    have h3 := (be4_eq_some _ _ _).mp s.readArg
    have htail : s.tail.length = s.mid.length - 1 := by simp [h2]
    have hrem : rem.length = s.tail.length - 4 := by simp [h3.2.2]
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
    obtain ⟨s⟩ := hp
    have hmid_eq := (u8_eq_some _ _ _).mp s.readOp
    have hbe_eq := (be4_eq_some _ _ _).mp s.readArg
    have hmid_len : s.mid.length = s.tail.length + 1 := by simp [hmid_eq]
    have hrem_le : rem.length ≤ s.tail.length := by simp [hbe_eq.2.2]
    have hmid_dec :
      decodeTermModesFrom s.mid.length s.mid = some (⟨s.op, UInt32.ofNat s.arg⟩ :: ms, []) := by
      rw [hmid_len, hmid_eq]
      simp only [decodeTermModesFrom, parser_bind, parser_pure, parser_failure, bindP, u8_cons,
        s.opNeEnd, ↓reduceIte, s.opLeMax]
      rw [s.readArg]
      dsimp only
      rw [← decodeTermModesFrom_fuel_irrel (Nat.le_refl _) hrem_le]
      simp [hrem, pureP]
    obtain ⟨total, htot, hlen⟩ := ih s.prevOk hmid_dec
    refine ⟨total, htot, ?_⟩
    simp at hlen ⊢
    omega

private theorem modesPrefix_step_none {k : Nat} {xs rem : List UInt8} (hp : ModesPrefix k xs rem)
    (hrem : decodeTermModesFrom rem.length rem = none) :
    decodeTermModesFrom xs.length xs = none := by
  induction k generalizing rem with
  | zero =>
    simp [ModesPrefix] at hp
    simpa [hp] using hrem
  | succ k ih =>
    obtain ⟨s⟩ := hp
    have hmid_eq := (u8_eq_some _ _ _).mp s.readOp
    have hrem_le : rem.length ≤ s.tail.length := by
      have hbe_eq := (be4_eq_some _ _ _).mp s.readArg
      simp [hbe_eq.2.2]
    have hmid_dec : decodeTermModesFrom s.mid.length s.mid = none := by
      have hmid_len : s.mid.length = s.tail.length + 1 := by simp [hmid_eq]
      rw [hmid_len, hmid_eq]
      simp only [decodeTermModesFrom, parser_bind, parser_pure, parser_failure, bindP, u8_cons,
        s.opNeEnd, ↓reduceIte, s.opLeMax]
      rw [s.readArg]
      dsimp only
      rw [← decodeTermModesFrom_fuel_irrel (Nat.le_refl _) hrem_le]
      simp [hrem]
    exact ih s.prevOk hmid_dec

-- Validate RFC 4254 §8 encoded terminal modes in `r`, returning the mode count on success and
-- leaving `r` unchanged on error.
public mp def validateTermModes (r : &mut Reader UInt8) ensures
  (∀ n, result = ok n → ∃ ms, decodeTermModes r.bytes = some ms ∧ ms.length = n ∧ r'.bytes = []) ∧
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

/-- Step `validateTermModes` loop invariant to `failed = true` when remaining suffix fails. -/
private theorem modes_fail_of_rem {rData : Slice UInt8} {r : Window 0 rData.toList.length}
    {r' : Window r.lo r.hi} {k : Nat}
    (h : r.hi - r.lo ≤ 512 ∧ ModesPrefix k (Window.rest rData r) (Window.rest rData r') ∧
      decodeTermModesFrom (Window.rest rData r').length (Window.rest rData r') = none) :
    decodeTermModes (Window.rest rData r) = none := by
  rcases h with ⟨hle, hpref, hrem⟩
  rw [decodeTermModes, ite_eq_left (by
    rw [Window.rest_length_of_slice]
    dsimp only [maxModesLen]
    omega)]
  have hmn := modesPrefix_step_none hpref hrem
  simp only [Window.rest, List.length_take, List.length_drop] at hmn
  rw [within, List.length_take, List.length_drop, hmn]

/-- Suffix failure when `u8` returns `none`, an invalid opcode, trailing bytes after `0`, or
truncated `be4` argument. -/
private theorem modes_rem_none_of_step {xs : List UInt8}
    (h : u8 xs = none ∨
      (∃ tail, u8 xs = some (0, tail) ∧ 0 < tail.length) ∨
      (∃ op tail, u8 xs = some (op, tail) ∧ op ≠ ttyOpEnd ∧
        (ttyOpMaxArg.toNat < op.toNat ∨ (op.toNat ≤ ttyOpMaxArg.toNat ∧ be4 tail = none)))) :
    decodeTermModesFrom xs.length xs = none := by
  rcases h with hnone | ⟨tail, hu, htl⟩ | ⟨op, tail, hu, hne, hbad⟩
  · rw [(u8_eq_none _).mp hnone]
    rfl
  · rw [(u8_eq_some _ _ _).mp hu]
    cases tail with
    | nil => simp at htl
    | cons _ _ =>
      rw [List.length_cons, decodeTermModesFrom]
      simp [parser_bind, parser_pure, bindP, u8_cons, ttyOpEnd, eofP]
  · rw [(u8_eq_some _ _ _).mp hu, List.length_cons, decodeTermModesFrom]
    rcases hbad with hgt | ⟨hle, hbe⟩
    · simp only [parser_bind, parser_pure, parser_failure, bindP, u8_cons, hne, ↓reduceIte]
      rw [ite_eq_right (by omega)]
      rfl
    · simp [parser_bind, parser_pure, parser_failure, bindP, u8_cons, hne, hle, hbe]

/-- Witness that `decodeTermModes` succeeded with `k` modes and reached EOF. -/
private structure ModesOk (bs rem : List UInt8) (k : Nat) : Prop where
  /-- Decoded terminal mode list and length. -/
  ex : ∃ ms, decodeTermModes bs = some ms ∧ ms.length = k
  /-- Remaining slice is empty. -/
  eof : rem = []

/-- Step `validateTermModes` loop invariant to `succeeded = true` on `TTY_OP_END` at EOF. -/
private theorem modes_succeed_of_end {rData : Slice UInt8} {r : Window 0 rData.toList.length}
    {r' w : Window r.lo r.hi} {k : Nat}
    (h : (r.hi - r.lo ≤ 512 ∧ w.hi - w.lo = 0) ∧
      ModesPrefix k (Window.rest rData r) (Window.rest rData r') ∧
      u8 (Window.rest rData r') = some (0, Window.rest rData w)) :
    ModesOk (Window.rest rData r) (Window.rest rData w) k := by
  rcases h with ⟨⟨hle, hw0⟩, hpref, hu⟩
  have hnil : Window.rest rData w = [] := Window.rest_empty rData w (by
    have := w.inside
    omega)
  have hrem : decodeTermModesFrom (Window.rest rData r').length (Window.rest rData r') =
      some ([], []) := by
    rw [(u8_eq_some _ _ _).mp hu, hnil, List.length_singleton, decodeTermModesFrom]
    simp [parser_bind, parser_pure, bindP, u8_cons, ttyOpEnd, eofP, pureP]
  obtain ⟨total, htot, hlen⟩ := modesPrefix_step_some hpref hrem
  refine ⟨⟨total, ?_, by simpa using hlen⟩, hnil⟩
  rw [decodeTermModes, ite_eq_left (by
    rw [Window.rest_length_of_slice]
    dsimp only [maxModesLen]
    omega), within_some]
  exact htot

/-- Contradict an active `ModesPrefix` when the iteration budget `cur ≥ r.hi - r.lo` is exhausted. -/
private theorem modes_budget_contradiction {rData : Slice UInt8} {r : Window 0 rData.toList.length}
    {r' : Window r.lo r.hi} {k cur : Nat}
    (h : cur = k ∧ r.hi - r.lo ≤ cur ∧ ModesPrefix k (Window.rest rData r) (Window.rest rData r') ∧
      0 < r.hi - r.lo) : False := by
  have hlen := modesPrefix_len h.2.2.1
  have hrl := Window.rest_length_of_slice rData r
  omega

/-- Step `validateTermModes` loop invariant for the active branch (`failed' = false`,
`succeeded' = false`). -/
private theorem modes_active_inv {rData : Slice UInt8} {r : Window 0 rData.toList.length}
    {r' : Window r.lo r.hi} {cnt prefLen : Nat} {f s : Bool}
    (h : (cnt ≤ 512 ∧
        if f = true then decodeTermModes (Window.rest rData r) = none
        else if s = true then
          ∃ ms, decodeTermModes (Window.rest rData r) = some ms ∧ ms.length = cnt ∧
            Window.rest rData r' = []
        else cnt = prefLen ∧ ModesPrefix cnt (Window.rest rData r) (Window.rest rData r')) ∧
      ¬f = true ∧ ¬s = true) :
    cnt = prefLen ∧ ModesPrefix cnt (Window.rest rData r) (Window.rest rData r') := by
  have h2 := h.1.2
  rw [ite_eq_right h.2.1, ite_eq_right h.2.2] at h2
  exact h2

/-- Transport a parser success across equal slice lists and source/remainder window endpoints. -/
private theorem modes_parser_step {α : Type} {p : Parser α} {x rData : Slice UInt8}
    {wlo whi blo bhi rlo rhi ulo uhi : Nat} {v : α}
    (h : p ((x.toList.drop wlo).take (whi - wlo)) =
        some (v, (x.toList.drop blo).take (bhi - blo)) ∧
      x.toList = rData.toList ∧ (wlo = rlo ∧ whi = rhi) ∧ (ulo = blo ∧ uhi = bhi)) :
    p ((rData.toList.drop rlo).take (rhi - rlo)) =
      some (v, (rData.toList.drop ulo).take (uhi - ulo)) := by
  rcases h with ⟨hp, hs, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rwa [hs, h1, h2, ← h3, ← h4] at hp

/-- Transport a parser `none` result across equal slice lists and source window endpoints. -/
private theorem modes_parser_none {α : Type} {p : Parser α} {x rData : Slice UInt8}
    {wlo whi rlo rhi : Nat}
    (h : p ((x.toList.drop wlo).take (whi - wlo)) = none ∧
      x.toList = rData.toList ∧ wlo = rlo ∧ whi = rhi) :
    p ((rData.toList.drop rlo).take (rhi - rlo)) = none := by
  rcases h with ⟨hp, hs, h1, h2⟩
  rwa [hs, h1, h2] at hp

/-- Convert `¬decide (a < b) = true` or `¬a < b` to `b ≤ a`. -/
private theorem le_of_not_dec_lt {a b : Nat} (h : ¬decide (a < b) = true) : b ≤ a :=
  Nat.not_lt.mp (fun hlt => h (decide_eq_true hlt))

/-- Convert `¬(159 < op)` into `op.toNat ≤ ttyOpMaxArg.toNat`. -/
private theorem op_le_max_arg {op : UInt8} (h : ¬(159 : UInt8) < op) :
    op.toNat ≤ ttyOpMaxArg.toNat := by
  rw [UInt8.lt_iff_toNat_lt] at h
  have : (159 : UInt8).toNat = 159 := by decide
  simp only [ttyOpMaxArg]
  omega

/-- Transport `readU8` + `readBE4` step onto `Window.rest` endpoints. -/
private theorem modes_step_pair_raw {rData x1 x2 : Slice UInt8}
    {r : Window 0 rData.toList.length} {r' w : Window r.lo r.hi}
    {w1l w1h b1l b1h u1l u1h w2l w2h b2l b2h cnt prefLen arg : Nat} {op : UInt8}
    (h : (u8 ((x1.toList.drop w1l).take (w1h - w1l)) =
          some (op, (x1.toList.drop b1l).take (b1h - b1l)) ∧
        be4 ((x2.toList.drop w2l).take (w2h - w2l)) =
          some (arg, (x2.toList.drop b2l).take (b2h - b2l)) ∧
        op ≠ 0 ∧ op.toNat ≤ ttyOpMaxArg.toNat ∧ r.hi - r.lo ≤ 512) ∧
      ((cnt = prefLen ∧ ModesPrefix cnt (Window.rest rData r) (Window.rest rData r')) ∧
        (x1.toList = rData.toList ∧ x2.toList = rData.toList) ∧
        (w1l = r'.lo ∧ w1h = r'.hi) ∧ (u1l = b1l ∧ u1h = b1h) ∧
        (w2l = u1l ∧ w2h = u1h) ∧ (w.lo = b2l ∧ w.hi = b2h))) :
    cnt + 1 ≤ 512 ∧ cnt + 1 = prefLen + 1 ∧
      ModesPrefix (cnt + 1) (Window.rest rData r) (Window.rest rData w) := by
  rcases h with ⟨h2, h1⟩
  rcases h1 with ⟨⟨hc, hpref⟩, ⟨hx1, hx2⟩, ⟨hw1l, hw1h⟩, ⟨hu1l, hu1h⟩, ⟨hw2l, hw2h⟩, ⟨hwl, hwh⟩⟩
  rcases h2 with ⟨hu, hbe, hne, hle, hrle⟩
  rw [hx1, hw1l, hw1h] at hu
  rw [hx2, hw2l, hw2h, hu1l, hu1h, ← hwl, ← hwh] at hbe
  have hml := modesPrefix_len hpref
  have hrl := Window.rest_length_of_slice rData r
  have hgt : 0 < (Window.rest rData r').length := by
    simp only [Window.rest]
    rw [(u8_eq_some _ _ _).mp hu]
    simp
  exact ⟨by omega, by omega, ⟨⟨_, op, arg, _, hpref, hu, by simpa [ttyOpEnd] using hne, hle, hbe⟩⟩⟩

/-- Close the `validateTermModes` `readBE4` error step directly from raw slice endpoints. -/
private theorem modes_err_be4_raw {rData x1 x2 : Slice UInt8}
    {r : Window 0 rData.toList.length} {r' : Window r.lo r.hi}
    {w1l w1h b1l b1h u1l u1h w2l w2h k : Nat} {op : UInt8}
    (h : (u8 ((x1.toList.drop w1l).take (w1h - w1l)) =
          some (op, (x1.toList.drop b1l).take (b1h - b1l)) ∧
        be4 ((x2.toList.drop w2l).take (w2h - w2l)) = none ∧
        op ≠ 0 ∧ op.toNat ≤ ttyOpMaxArg.toNat ∧ r.hi - r.lo ≤ 512) ∧
      (ModesPrefix k (Window.rest rData r) (Window.rest rData r') ∧
        (x1.toList = rData.toList ∧ x2.toList = rData.toList) ∧
        (w1l = r'.lo ∧ w1h = r'.hi) ∧ (u1l = b1l ∧ u1h = b1h) ∧ (w2l = u1l ∧ w2h = u1h))) :
    decodeTermModes (Window.rest rData r) = none := by
  rcases h with ⟨h2, h1⟩
  rcases h1 with ⟨hpref, ⟨hx1, hx2⟩, ⟨hw1l, hw1h⟩, ⟨hu1l, hu1h⟩, ⟨hw2l, hw2h⟩⟩
  rcases h2 with ⟨hu, hbe, hne, hle, hrle⟩
  rw [hx1, hw1l, hw1h] at hu
  rw [hx2, hw2l, hw2h, hu1l, hu1h] at hbe
  exact modes_fail_of_rem ⟨hrle, hpref,
    modes_rem_none_of_step (Or.inr (Or.inr ⟨op, _, hu, by simpa [ttyOpEnd] using hne,
      Or.inr ⟨hle, hbe⟩⟩))⟩

/-- Context for `validateTermModes` post-`readU8` failure steps. This is proof-only evidence. -/
private structure ModesU8FailCtx {rData : Slice UInt8} {r : Window 0 rData.len}
    (r' w : Window r.lo r.hi) (op : UInt8) : Prop where
  /-- Total input length is at most 512 bytes. -/
  le512 : r.hi - r.lo ≤ 512
  /-- Prefix invariant holds at `r'`. -/
  pref : ∃ k, ModesPrefix k (Window.rest rData r) (Window.rest rData r')
  /-- `u8` stepped from `r'` to `w` returning `op`. -/
  u8Step : u8 (Window.rest rData r') = some (op, Window.rest rData w)

/-- Close the `decodeTermModes` failure arm when `r.hi - r.lo > 512`. -/
private theorem modes_gt512_none {rData : Slice UInt8} {r : Window 0 rData.len}
    (hgt : 512 < r.hi - r.lo) : decodeTermModes (Window.rest rData r) = none := by
  rw [decodeTermModes, ite_eq_right]
  rw [Window.rest_length_of_slice]
  dsimp [maxModesLen]
  omega

/-- Close the `TTY_OP_END` trailing-bytes failure step in `validateTermModes`. -/
private theorem modes_end_trailing_fail {rData : Slice UInt8} {r : Window 0 rData.len}
    {r' w : Window r.lo r.hi} (hctx : ModesU8FailCtx r' w 0) (hne : ¬w.hi - w.lo = 0) :
    decodeTermModes (Window.rest rData r) = none := by
  obtain ⟨k, hpref⟩ := hctx.pref
  have hw_len : (Window.rest rData w).length = w.hi - w.lo := by
    have := r.inside
    have := w.inside
    simp only [Window.rest, List.length_take, List.length_drop, Slice.len] at *
    omega
  refine modes_fail_of_rem ⟨hctx.le512, hpref,
    modes_rem_none_of_step (Or.inr (Or.inl ⟨_, hctx.u8Step, ?_⟩))⟩
  rw [hw_len]
  omega

/-- Close the `validateTermModes` step where `op > ttyOpMaxArg`. -/
private theorem modes_op_gt_fail {rData : Slice UInt8} {r : Window 0 rData.len}
    {r' w : Window r.lo r.hi} {op : UInt8} (hctx : ModesU8FailCtx r' w op) (hgt : 159 < op.toNat) :
    decodeTermModes (Window.rest rData r) = none := by
  obtain ⟨k, hpref⟩ := hctx.pref
  have hne : op ≠ ttyOpEnd := by
    intro h
    subst h
    simp [ttyOpEnd] at hgt
  exact modes_fail_of_rem ⟨hctx.le512, hpref,
    modes_rem_none_of_step (Or.inr (Or.inr ⟨_, _, hctx.u8Step, hne,
      Or.inl (by simpa [ttyOpMaxArg] using hgt)⟩))⟩

/-- Close the `validateTermModes` loop-budget exhaustion branch. -/
private theorem modes_step_budget_done {bs rem cnt prefLen n cur f s P Q R}
    (hinv : cnt ≤ 512 ∧
      if f = true then P else if s = true then Q else cnt = prefLen ∧ ModesPrefix cnt bs rem)
    (hlen : List.length bs = n) (hdec : decide (n ≤ cur) = true)
    (hbound : cur = prefLen ∧ 0 < n) :
    cnt ≤ 512 ∧ if f = true then P else if s = true then Q else R := by
  have hle : n ≤ cur := of_decide_eq_true hdec
  by_cases hfb : f = true
  · exact ⟨hinv.1, by simpa [hfb] using hinv.2⟩
  · by_cases hsb : s = true
    · exact ⟨hinv.1, by simpa [hfb, hsb] using hinv.2⟩
    · have h2 := hinv.2
      rw [ite_eq_right hfb, ite_eq_right hsb] at h2
      have hml := modesPrefix_len h2.2
      omega

/-- Close a conditional branch `if f = true then P else Q` when `¬f = true`. -/
private theorem ite_false_of_not {f : Bool} {P Q : Prop} (hf : ¬f = true) (hq : Q) :
    if f = true then P else Q := by
  rw [ite_eq_right hf]
  exact hq

/-- Close a nested conditional branch `if f = true then P else if s = true then Q else R`. -/
private theorem ite_false2_of_not {f s : Bool} {P Q R : Prop} (hf : ¬f = true) (hs : ¬s = true)
    (hr : R) : if f = true then P else if s = true then Q else R := by
  rw [ite_eq_right hf, ite_eq_right hs]
  exact hr

mp prove validateTermModes by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [validateTermModes.Pre, validateTermModes.Post, readU8.Post, readBE4.Post,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Scalar.toNat, id_eq,
      Nat.zero_add, and_self, ↓reduceIte, sizeMax_eq, decide_eq_true_eq, beq_iff_eq,
      List.length_append, List.length_singleton, reduceCtorEq, false_implies, true_implies] at *
  all_goals try have h512 : r.hi - r.lo ≤ 512 := le_of_not_dec_lt h_else
  all_goals try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
  all_goals try first
    | exact trivial | exact slice_le_max _ | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption) | exact fun _ hn => nomatch hn | omega
    | exact window_sub_bounds r _
  case post.then => exact ⟨fun _ => trivial, modes_gt512_none (of_decide_eq_true h_then)⟩
  case post.else.then =>
    simp [decodeTermModes, within, failP, Window.rest_empty r_data r (by omega), decodeTermModesFrom]
  case loop_entry.else.else => exact ⟨by omega, rfl, rfl⟩
  case loop_step.else.else.then => exact modes_step_budget_done hinv (Window.rest_length_of_slice r_data r) h_then ⟨by omega, by omega⟩
  case loop_step.else.else.else.then => exact ⟨hinv.1, by simpa [h_then] using hinv.2⟩
  case loop_step.else.else.else.else.then => exact ⟨hinv.1, by simpa [h_else_4, h_then] using hinv.2⟩
  all_goals try have hact := modes_active_inv ⟨hinv, h_else_4, h_else_5⟩
  all_goals try have hu : u8 (Window.rest r_data r') = some (_, Window.rest r_data w) :=
    modes_parser_step ⟨h_readU8.1.1 _ h_ok, by assumption, by assumption, by assumption⟩
  case loop_step.else.else.else.else.else.err =>
    have hnone : u8 (Window.rest r_data r') = none :=
      modes_parser_none ⟨h_readU8.1.2 h_err, by assumption, by assumption⟩
    exact ⟨hinv.1, modes_fail_of_rem ⟨h512, hact.2, modes_rem_none_of_step (Or.inl hnone)⟩⟩
  case loop_step.else.else.else.else.else.ok.then.then =>
    have hok := modes_succeed_of_end ⟨⟨h512, by omega⟩, hact.2, by simpa [h_then] using hu⟩
    obtain ⟨ms, hdec, hlen⟩ := hok.ex
    exact ⟨hinv.1, ite_false_of_not h_else_4 ⟨ms, hdec, hlen, hok.eof⟩⟩
  case loop_step.else.else.else.else.else.ok.then.else =>
    exact ⟨hinv.1, modes_end_trailing_fail ⟨h512, ⟨_, hact.2⟩, by simpa [h_then] using hu⟩ h_else_6⟩
  case loop_step.else.else.else.else.else.ok.else.then =>
    exact ⟨hinv.1, modes_op_gt_fail ⟨h512, ⟨_, hact.2⟩, hu⟩ (UInt8.lt_iff_toNat_lt.mp h_then)⟩
  case loop_step.else.else.else.else.else.ok.else.else.err =>
    exact ⟨hinv.1, modes_err_be4_raw
      ⟨⟨h_readU8.1.1 _ h_ok, h_readBE4.1.2 h_err, h_else_6, op_le_max_arg h_else_7, h512⟩,
        ⟨hact.2, ⟨by assumption, by assumption⟩, by assumption, by assumption, by assumption⟩⟩⟩
  case loop_step.else.else.else.else.else.ok.else.else.ok =>
    have hst := modes_step_pair_raw (w := w)
      ⟨⟨h_readU8.1.1 _ h_ok, (h_readBE4.1.1 _ h_ok_2).1, h_else_6, op_le_max_arg h_else_7, h512⟩,
        ⟨hact, ⟨by assumption, by assumption⟩, by assumption, by assumption, by assumption, by assumption⟩⟩
    exact ⟨hst.1, ite_false2_of_not h_else_4 h_else_5 hst.2⟩
  case loop_exit.else.else.then => exact ⟨fun _ => trivial, by simpa [h_then] using hinv.2⟩
  case loop_exit.else.else.else.then =>
    refine ⟨fun _ hn => ?_, trivial⟩
    cases hn
    simpa [h_else_3, h_then] using hinv.2
  case loop_exit.else.else.else.else =>
    have hact := modes_active_inv ⟨hinv, h_else_3, h_else_4⟩
    have := length_range_usize 512
    exact absurd (modes_budget_contradiction (r' := r') (cur := 512) ⟨by omega, by omega, hact.2, by omega⟩) id
  all_goals first
    | exact window_nested_sub_eq_bounds r r' _ (by assumption) _ | exact window_nested_sub_eq_bounds r _ _ (by assumption) _
    | (try have := r'.inside
       try have := w.inside
       try have := (‹Window _ _›).inside
       first | omega | exact ⟨by omega, by omega, by omega, by omega⟩)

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
  all_goals try have := r.inside
  all_goals
    simp only [readSshBool.Pre, sshBool, parser_bind, parser_pure, parser_failure, bindP,
      Window.start_lo, Window.start_hi, Scalar.toNat, id_eq, Nat.zero_add, Nat.add_zero, sizeMax_eq,
      beq_iff_eq, and_true, reduceCtorEq, false_implies, true_implies] at *
  all_goals try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
  all_goals try first
    | exact trivial | omega
    | (exfalso
       omega)
    | (fail_if_success show _ = _
       grind (splits := 0) only [Window.inside, Slice.bounded, sizeMax_eq])
  case post.then => simp [Window.rest_empty r_data r (by omega), u8]
  all_goals
    have h0 : r.lo < r_data.toList.length := by omega
    have hrest : Window.rest r_data r = r_data.toVector[r.lo]'h0 :: (Window.rest r_data r).drop 1 := by
      cases hr : Window.rest r_data r with
      | nil =>
        have := Window.rest_length_of_slice r_data r
        rw [hr] at this
        simp at this
        omega
      | cons x xs =>
        have hcons : r_data.toList[r.lo]'h0 = x := by
          have := congrArg List.head? hr
          rw [Window.rest, List.head?_take, List.head?_drop] at this
          simp [List.getElem?_eq_getElem h0] at this
          exact this.2
        simp [Slice.toVector, hcons]
    simp only [Window.rest] at hrest ⊢
    rw [hrest]
  case post.else.then =>
    have hdw := Window.rest_advance r_data r x 1 (by omega) (by omega)
    simp only [Window.rest] at hdw
    simp [u8, h_then, hdw, pureP]
  case post.else.else.then =>
    have hdw := Window.rest_advance r_data r x 1 (by omega) (by omega)
    simp only [Window.rest] at hdw
    simp [u8, h_then, hdw, pureP]
  case post.else.else.else =>
    simp [u8, h_else_2, h_else_3, failP]

private mp def atomic readSshU32 (r : &mut Reader UInt8) ensures
  (∀ v, result = ok v → sshU32 r.bytes = some (v, r'.bytes)) ∧
    (result = err () → sshU32 r.bytes = none) :
  Result Unit UInt32 := do
  let v := try? readBE4 (&mut r)
  return ok v.toUInt32

mp prove readSshU32 by
  mp_vcgen
  all_goals try have := r.inside
  all_goals
    simp only [readSshU32.Pre, readSshU32.Post, readBE4.Pre, readBE4.Post, sshU32, u32BE, mapP,
      Window.start_lo, Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte,
      sizeMax_eq, and_true, reduceCtorEq, false_implies, true_implies] at *
  all_goals try first
    | exact trivial | exact slice_le_max _
    | (have hlt := UInt64.lt_iff_toNat_lt.mp (h_readBE4.1.1 _ h_ok).2
       exact absurd hlt (by assumption))
    | (intro _ hv
       cases hv)
    | (fail_if_success show (∀ _, _) ∧ _
       fail_if_success show ((∀ _, _) ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, sizeMax_eq])
  case post.err =>
    have h0 := h_readBE4.1.2 h_err
    have hb := h_readBE4.2 _ h_err
    refine ⟨⟨fun _ => trivial, ?_⟩, fun _ => ?_⟩
    · simp_all [Window.rest]
    · cases w
      cases r
      simp_all [Window.start]
  case post.ok =>
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    have hbe' : be4 (Window.rest r_data r) = some (UInt64.toNat ‹UInt64›, Window.rest r_data w) := by
      simp_all [Window.rest]
    simp only [Window.rest] at hbe'
    rw [hbe']
    refine ⟨fun _ hv => ?_, fun _ => trivial⟩
    cases hv
    exact congrArg (fun x => some (x, _))
      (UInt32.toNat_inj.mp (by simp [UInt64.toNat_toUInt32, UInt32.toNat_ofNat']))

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
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
      | (obtain ⟨_, h1, h2⟩ := r.inside
         exact ⟨h1, Nat.le_trans h2.1 (by simpa [sizeMax_eq] using h2.2)⟩)
      | omega
  all_goals try simp_all [Window.rest]
  all_goals
    obtain ⟨_, h1, h2⟩ := r.inside
    exact ⟨h1, Nat.le_trans h2.1 (by simpa [sizeMax_eq] using h2.2)⟩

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
  let termLen := try? readLengthPrefixed (&mut r) maxTermLen (&mut str1Out)
  let cols := try? readSshU32 (&mut r)
  let rows := try? readSshU32 (&mut r)
  let xpix := try? readSshU32 (&mut r)
  let ypix := try? readSshU32 (&mut r)
  let modesLen := try? readLengthPrefixed (&mut r) maxModesLen (&mut str2Out)
  return ok ⟨ch, reqKindPtyReq, wr, cols, rows, xpix, ypix, termLen, modesLen⟩

/-- Collapse a `readLengthPrefixed` error postcondition across an equal output slice. -/
private theorem lp_err_of_slice_eq {maxLen : Nat} {bs : List UInt8} {x out : Slice UInt8}
    (h : lengthPrefixed maxLen bs = none ∨
      ∃ payload tail, lengthPrefixed maxLen bs = some (payload, tail) ∧
        x.toList.length < payload.length)
    (heq : x.toList = out.toList) (hle : maxLen ≤ out.toList.length) :
    lengthPrefixed maxLen bs = none := by
  apply lp_err_none _ h
  rw [heq]
  exact hle

mp prove decodePtyBody by
  mp_vcgen
  all_goals
    simp only [decodePtyBody.Pre, decodePtyBody.Post, readLengthPrefixed.Pre,
      readLengthPrefixed.Post, readSshU32.Pre, readSshU32.Post, parseChannelReqBody, parser_bind,
      parser_pure, bindP, pureP, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte,
      sizeMax_eq] at *
  all_goals try first
    | exact trivial | exact slice_le_max _ | exact slice_bounds_self _
    | exact slice_bounds_zero_self _ | exact slice_len_eq_pair (by assumption)
    | exact slice_ofVector_bounds _ (by assumption) | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption) | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
    | (have := slice_len_eq_pair (by assumption : _ = str1Out.toList)
       have := slice_len_eq_pair (by assumption : _ = str2Out.toList)
       exact ⟨by omega, by omega⟩)
    | (intro _ hd
       cases hd)
    | omega
  case post.ok.ok.ok.ok.ok.ok =>
    obtain ⟨hl1, hm1, _⟩ := h_readLengthPrefixed.1.1 _ h_ok
    obtain ⟨hl2, hm2, _⟩ := h_readLengthPrefixed_2.1.1 _ h_ok_6
    refine ⟨fun _ hd => ?_, fun h => nomatch h⟩
    cases hd
    refine ⟨?_, rfl, rfl, hm1, hm2⟩
    have := h_readSshU32.1.1 _ h_ok_2
    have := h_readSshU32_2.1.1 _ h_ok_3
    have := h_readSshU32_3.1.1 _ h_ok_4
    have := h_readSshU32_4.1.1 _ h_ok_5
    simp only [Window.rest] at *
    mp_split_hyps
    simp_all only [ChannelReqData.toSpec, ↓reduceIte]
  all_goals
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    try have := (h_readLengthPrefixed.1.1 _ h_ok).1
    try have := h_readSshU32.1.1 _ h_ok_2
    try have := h_readSshU32_2.1.1 _ h_ok_3
    try have := h_readSshU32_3.1.1 _ h_ok_4
    try have := h_readSshU32_4.1.1 _ h_ok_5
    try have := h_readSshU32.1.2 h_err
    try have := h_readSshU32_2.1.2 h_err
    try have := h_readSshU32_3.1.2 h_err
    try have := h_readSshU32_4.1.2 h_err
    try have := lp_err_of_slice_eq (out := str1Out) (h_readLengthPrefixed.1.2 h_err) (by assumption) (by omega)
    try have := lp_err_of_slice_eq (out := str2Out) (h_readLengthPrefixed_2.1.2 h_err) (by assumption) (by omega)
    simp only [Window.rest] at *
    mp_split_hyps
    simp_all only []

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
  let cols := try? readSshU32 (&mut r)
  let rows := try? readSshU32 (&mut r)
  let xpix := try? readSshU32 (&mut r)
  let ypix := try? readSshU32 (&mut r)
  return ok ⟨ch, reqKindWindowChange, false, cols, rows, xpix, ypix, 0, 0⟩

mp prove decodeWindowChangeBody by
  mp_vcgen
  all_goals
    simp only [decodeWindowChangeBody.Pre, decodeWindowChangeBody.Post, readSshU32.Pre,
      readSshU32.Post, parseChannelReqBody, parser_bind, parser_pure, parser_seqRight, bindP,
      seqRightP, guardP, pureP, show (#b"window-change").toList ≠ (#b"pty-req").toList by decide,
      Window.start_lo, Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte,
      sizeMax_eq] at *
  all_goals try first
    | exact trivial | exact slice_le_max _
    | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
    | (intro _ hd
       cases hd)
  case post.then => exact ⟨(fun _ h => nomatch h), fun _ => by simp [h_then]⟩
  case post.else.ok.ok.ok.ok =>
    refine ⟨fun _ hd => ?_, fun h => nomatch h⟩
    cases hd
    have := h_readSshU32.1.1 _ h_ok
    have := h_readSshU32_2.1.1 _ h_ok_2
    have := h_readSshU32_3.1.1 _ h_ok_3
    have := h_readSshU32_4.1.1 _ h_ok_4
    simp only [Window.rest] at *
    mp_split_hyps
    simp_all only [ChannelReqData.toSpec, Bool.not_false, reqKindPtyReq, reqKindWindowChange,
      show (2 : UInt8) ≠ 1 by decide, ↓reduceIte, and_self]
  all_goals
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    try have := h_readSshU32.1.1 _ h_ok
    try have := h_readSshU32_2.1.1 _ h_ok_2
    try have := h_readSshU32_3.1.1 _ h_ok_3
    try have := h_readSshU32.1.2 h_err
    try have := h_readSshU32_2.1.2 h_err
    try have := h_readSshU32_3.1.2 h_err
    try have := h_readSshU32_4.1.2 h_err
    simp only [Window.rest] at *
    mp_split_hyps
    simp_all only [Bool.not_false, ↓reduceIte]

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
          d.recipientChannel.toNat = ch ∧ d.str1Len ≤ maxReqStr1Len ∧ d.str2Len ≤ maxReqStr2Len) ∧
    (result = err () → parseChannelReqBody reqTypeBytes.toList wr r.bytes = none) :
  Result Unit ChannelReqData := do
  if kind == reqKindPtyReq then
    return decodePtyBody (&mut r) ch wr (&mut str1Out) (&mut str2Out)
  if kind == reqKindWindowChange then
    return decodeWindowChangeBody (&mut r) ch wr
  if kind == reqKindShell then
    return ok ⟨ch, reqKindShell, wr, 0, 0, 0, 0, 0, 0⟩
  if kind == reqKindExec then
    let len1 := try? readLengthPrefixed (&mut r) maxCmdLen (&mut str1Out)
    if len1 == 0 then
      return err ()
    return ok ⟨ch, reqKindExec, wr, 0, 0, 0, 0, len1, 0⟩
  if kind == reqKindSubsystem then
    let len1 := try? readLengthPrefixed (&mut r) maxSubsysLen (&mut str1Out)
    if len1 == 0 then
      return err ()
    return ok ⟨ch, reqKindSubsystem, wr, 0, 0, 0, 0, len1, 0⟩
  let len1 := try? readLengthPrefixed (&mut r) maxEnvNameLen (&mut str1Out)
  if len1 == 0 then
    return err ()
  let len2 := try? readLengthPrefixed (&mut r) maxEnvValLen (&mut str2Out)
  return ok ⟨ch, reqKindEnv, wr, 0, 0, 0, 0, len1, len2⟩

/-- Extract the canonical wire `reqTypeBytes` for each numeric `kind` in `decodeChannelReqBodyExec`. -/
private structure ReqKindMap (kind : UInt8) (bs : List UInt8) : Prop where
  /-- `pty-req` tag bytes. -/
  hPty : kind = reqKindPtyReq → bs = (#b"pty-req").toList
  /-- `window-change` tag bytes. -/
  hWin : kind = reqKindWindowChange → bs = (#b"window-change").toList
  /-- `shell` tag bytes. -/
  hShell : kind = reqKindShell → bs = (#b"shell").toList
  /-- `exec` tag bytes. -/
  hExec : kind = reqKindExec → bs = (#b"exec").toList
  /-- `subsystem` tag bytes. -/
  hSubsys : kind = reqKindSubsystem → bs = (#b"subsystem").toList
  /-- `env` tag bytes when none of the earlier kinds match. -/
  hEnv : kind ≠ reqKindPtyReq → kind ≠ reqKindWindowChange → kind ≠ reqKindShell →
    kind ≠ reqKindExec → kind ≠ reqKindSubsystem → bs = (#b"env").toList

/-- Build `ReqKindMap` from the `decodeChannelReqBodyExec` disjunction precondition. -/
private theorem reqTypeBytes_of_kind {kind : UInt8} {bs : List UInt8}
    (hpre : (kind.toNat = reqKindPtyReq.toNat ∧ bs = (#b"pty-req").toList) ∨
      (kind.toNat = reqKindWindowChange.toNat ∧ bs = (#b"window-change").toList) ∨
      (kind.toNat = reqKindShell.toNat ∧ bs = (#b"shell").toList) ∨
      (kind.toNat = reqKindExec.toNat ∧ bs = (#b"exec").toList) ∨
      (kind.toNat = reqKindSubsystem.toNat ∧ bs = (#b"subsystem").toList) ∨
      (kind.toNat = reqKindEnv.toNat ∧ bs = (#b"env").toList)) :
    ReqKindMap kind bs := by
  rcases hpre with ⟨hk, hb⟩ | ⟨hk, hb⟩ | ⟨hk, hb⟩ | ⟨hk, hb⟩ | ⟨hk, hb⟩ | ⟨hk, hb⟩
  all_goals
    have hk' : kind = _ := UInt8.toNat_inj.mp hk
    subst hk'
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h1 h2 h3 h4 h5 => ?_⟩
    all_goals
      first
      | exact hb
      | cases h
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact absurd rfl h4
      | exact absurd rfl h5

/-- Length of a `take n` prefix of a length-`m` vector when `n ≤ m`. -/
private theorem vec_take_len {α : Type} {n m : Nat} {v : Vector α m} (h : n ≤ m) :
    (v.toList.take n).length = n := by
  rw [List.length_take, Vector.length_toList, Nat.min_eq_left h]

/-- Unfold `parseChannelReqBody` on `exec`, `subsystem`, or `env` requests when the first
length-prefixed field fails. -/
private theorem parseBody_lp1_none {rt bs : List UInt8} {wr : Bool} {maxLen : Nat}
    (h : ((rt = (#b"exec").toList ∧ maxLen = maxCmdLen) ∨
        (rt = (#b"subsystem").toList ∧ maxLen = maxSubsysLen) ∨
        (rt = (#b"env").toList ∧ maxLen = maxEnvNameLen)) ∧
      lengthPrefixed maxLen bs = none) :
    parseChannelReqBody rt wr bs = none := by
  rcases h with ⟨hcase, hnone⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp [parseChannelReqBody, parser_bind, bindP, hnone]

/-- Unfold `parseChannelReqBody` on `exec`, `subsystem`, or `env` when the first field is empty. -/
private theorem parseBody_lp1_empty {rt bs tail : List UInt8} {wr : Bool} {maxLen : Nat}
    (h : ((rt = (#b"exec").toList ∧ maxLen = maxCmdLen) ∨
        (rt = (#b"subsystem").toList ∧ maxLen = maxSubsysLen) ∨
        (rt = (#b"env").toList ∧ maxLen = maxEnvNameLen)) ∧
      lengthPrefixed maxLen bs = some ([], tail)) :
    parseChannelReqBody rt wr bs = none := by
  rcases h with ⟨hcase, hsome⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp [parseChannelReqBody, parser_bind, parser_pure, bindP, guardP, hsome]

/-- Close the `env` request failure arm when the second length-prefixed string fails. -/
private theorem parseBody_env_lp2_none {wr : Bool} {bs mid name : List UInt8}
    (hl1 : lengthPrefixed maxEnvNameLen bs = some (name, mid)) (hne : 1 ≤ name.length)
    (hn2 : lengthPrefixed maxEnvValLen mid = none) :
    parseChannelReqBody (#b"env").toList wr bs = none := by
  simp only [parseChannelReqBody, maxEnvNameLen, maxEnvValLen, parser_bind, parser_pure, bindP,
    guardP, hl1, hne, decide_true, ↓reduceIte, hn2,
    show (#b"env").toList ≠ (#b"pty-req").toList by decide,
    show (#b"env").toList ≠ (#b"window-change").toList by decide,
    show (#b"env").toList ≠ (#b"shell").toList by decide,
    show (#b"env").toList ≠ (#b"exec").toList by decide,
    show (#b"env").toList ≠ (#b"subsystem").toList by decide]

/-- Close the `exec` / `subsystem` success arm of `decodeChannelReqBodyExec`. -/
private theorem parseBody_lp1_ok {ch wr rt bs rest s1 kind lim}
    (hcase : (rt = (#b"exec").toList ∧ kind = reqKindExec ∧ lim = maxCmdLen) ∨
      (rt = (#b"subsystem").toList ∧ kind = reqKindSubsystem ∧ lim = maxSubsysLen))
    (hl1 : lengthPrefixed lim bs = some (s1, rest)) (hne : 1 ≤ s1.length) :
    parseChannelReqBody rt wr bs =
      some ((ChannelReqData.mk ch kind wr 0 0 0 0 s1.length 0 |>.toSpec s1 []).req, rest) := by
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [parseChannelReqBody, ChannelReqData.toSpec, maxCmdLen, maxSubsysLen, parser_bind,
      parser_pure, bindP, guardP, pureP, hl1, hne, decide_true,
      ↓reduceIte, reqKindPtyReq, reqKindWindowChange, reqKindShell, reqKindExec, reqKindSubsystem,
      show (#b"exec").toList ≠ (#b"pty-req").toList by decide,
      show (#b"exec").toList ≠ (#b"window-change").toList by decide,
      show (#b"exec").toList ≠ (#b"shell").toList by decide,
      show (#b"subsystem").toList ≠ (#b"pty-req").toList by decide,
      show (#b"subsystem").toList ≠ (#b"window-change").toList by decide,
      show (#b"subsystem").toList ≠ (#b"shell").toList by decide,
      show (#b"subsystem").toList ≠ (#b"exec").toList by decide]
    try simp only [show (4 : UInt8) ≠ 1 by decide, show (4 : UInt8) ≠ 2 by decide,
      show (4 : UInt8) ≠ 3 by decide, show (5 : UInt8) ≠ 1 by decide,
      show (5 : UInt8) ≠ 2 by decide, show (5 : UInt8) ≠ 3 by decide,
      show (5 : UInt8) ≠ 4 by decide, ↓reduceIte]

/-- Close the `env` success arm of `decodeChannelReqBodyExec`. -/
private theorem parseBody_env_ok {ch : UInt32} {wr : Bool} {bs mid rest s1 s2 : List UInt8}
    (hl1 : lengthPrefixed maxEnvNameLen bs = some (s1, mid)) (hne : 1 ≤ s1.length)
    (hl2 : lengthPrefixed maxEnvValLen mid = some (s2, rest)) :
    parseChannelReqBody (#b"env").toList wr bs =
      some ((ChannelReqData.mk ch reqKindEnv wr 0 0 0 0 s1.length s2.length |>.toSpec s1 s2).req,
        rest) := by
  simp only [parseChannelReqBody, ChannelReqData.toSpec, maxEnvNameLen, maxEnvValLen, parser_bind,
    parser_pure, bindP, guardP, pureP, hl1, hl2, hne, decide_true,
    ↓reduceIte, reqKindPtyReq, reqKindWindowChange, reqKindShell, reqKindExec, reqKindSubsystem,
    reqKindEnv,
    show (#b"env").toList ≠ (#b"pty-req").toList by decide,
    show (#b"env").toList ≠ (#b"window-change").toList by decide,
    show (#b"env").toList ≠ (#b"shell").toList by decide,
    show (#b"env").toList ≠ (#b"exec").toList by decide,
    show (#b"env").toList ≠ (#b"subsystem").toList by decide,
    show (6 : UInt8) ≠ 1 by decide, show (6 : UInt8) ≠ 2 by decide,
    show (6 : UInt8) ≠ 3 by decide, show (6 : UInt8) ≠ 4 by decide,
    show (6 : UInt8) ≠ 5 by decide]

/-- Close the `shell` arm of `decodeChannelReqBodyExec`. -/
private theorem parseBody_shell_ok {ch : UInt32} {wr : Bool} {rt bs s1 s2 : List UInt8}
    (hrt : rt = (#b"shell").toList) :
    (∀ d, (ok ⟨ch, reqKindShell, wr, 0, 0, 0, 0, 0, 0⟩ : Result Unit ChannelReqData) = ok d →
      parseChannelReqBody rt wr bs =
        some ((d.toSpec (List.take d.str1Len s1) (List.take d.str2Len s2)).req, bs) ∧
        d.recipientChannel.toNat = ch.toNat ∧ d.str1Len ≤ maxReqStr1Len ∧
        d.str2Len ≤ maxReqStr2Len) ∧
      ((ok ⟨ch, reqKindShell, wr, 0, 0, 0, 0, 0, 0⟩ : Result Unit ChannelReqData) = err () →
        parseChannelReqBody rt wr bs = none) := by
  refine ⟨fun _ h => ?_, fun h => nomatch h⟩
  cases h
  simp [hrt, parseChannelReqBody, ChannelReqData.toSpec, parser_pure, pureP, reqKindPtyReq,
    reqKindWindowChange, reqKindShell]

/-- Close `parseBody_lp1_ok` when the payload is `List.take n s1`. -/
private theorem parseBody_lp1_ok_len {ch wr rt bs rest s1 kind lim n}
    (hcase : (rt = (#b"exec").toList ∧ kind = reqKindExec ∧ lim = maxCmdLen) ∨
      (rt = (#b"subsystem").toList ∧ kind = reqKindSubsystem ∧ lim = maxSubsysLen))
    (hl1 : lengthPrefixed lim bs = some (List.take n s1, rest))
    (hn : 1 ≤ n ∧ n ≤ List.length s1) :
    parseChannelReqBody rt wr bs =
      some ((ChannelReqData.mk ch kind wr 0 0 0 0 n 0 |>.toSpec (List.take n s1) []).req, rest) := by
  have hlen : (List.take n s1).length = n := by
    rw [List.length_take, Nat.min_eq_left hn.2]
  have h := parseBody_lp1_ok (ch := ch) (wr := wr) hcase hl1 (by omega)
  rwa [hlen] at h

/-- Close `parseBody_env_ok` when the payloads are `List.take n1 s1` and `List.take n2 s2`. -/
private theorem parseBody_env_ok_len {ch wr rt bs mid rest s1 s2 n1 n2}
    (hrt : rt = (#b"env").toList)
    (hparse : lengthPrefixed maxEnvNameLen bs = some (List.take n1 s1, mid) ∧
      lengthPrefixed maxEnvValLen mid = some (List.take n2 s2, rest))
    (hn1 : 1 ≤ n1 ∧ n1 ≤ List.length s1) (hn2 : n2 ≤ List.length s2) :
    parseChannelReqBody rt wr bs =
      some ((ChannelReqData.mk ch reqKindEnv wr 0 0 0 0 n1 n2 |>.toSpec
        (List.take n1 s1) (List.take n2 s2)).req, rest) := by
  subst hrt
  have h1 : (List.take n1 s1).length = n1 := by
    rw [List.length_take, Nat.min_eq_left hn1.2]
  have h2 : (List.take n2 s2).length = n2 := by
    rw [List.length_take, Nat.min_eq_left hn2]
  have h := parseBody_env_ok (ch := ch) (wr := wr) hparse.1 (by omega) hparse.2
  rwa [h1, h2] at h

/-- Close `parseBody_env_lp2_none` across a slice-equality rewrite on `rt`. -/
private theorem parseBody_env_lp2_none_rt {wr rt bs mid n m} {v : Vector UInt8 m}
    (hrt : rt = (#b"env").toList)
    (hl1 : lengthPrefixed maxEnvNameLen bs = some (v.toList.take n, mid))
    (hne : 1 ≤ n ∧ n ≤ m) (hn2 : lengthPrefixed maxEnvValLen mid = none) :
    parseChannelReqBody rt wr bs = none := by
  subst hrt
  have hlen : 1 ≤ (v.toList.take n).length := by
    rw [vec_take_len hne.2]
    exact hne.1
  exact parseBody_env_lp2_none hl1 hlen hn2

/-- Close `lp_err_transport` when `maxLen ≤ out.toList.length` via equal slice `x.toList = out.toList`. -/
private theorem lp_err_transport_slice {maxLen wlo whi rlo rhi : Nat} {x out x' rData : Slice UInt8}
    (h : lengthPrefixed maxLen ((x'.toList.drop wlo).take (whi - wlo)) = none ∨
      ∃ payload tail,
        lengthPrefixed maxLen ((x'.toList.drop wlo).take (whi - wlo)) = some (payload, tail) ∧
          x.toList.length < payload.length)
    (hout : x.toList = out.toList ∧ maxLen ≤ out.toList.length)
    (heq : SliceWindowEq x' rData wlo whi rlo rhi) :
    lengthPrefixed maxLen ((rData.toList.drop rlo).take (rhi - rlo)) = none := by
  apply lp_err_transport _ h heq
  rw [hout.1]
  exact hout.2

/-- Transport `decodePtyBody.Post` into `decodeChannelReqBodyExec.Post`. -/
private theorem parseBody_pty_close {ch wr rt bs bs' tail tail' s1 s1' s2 s2' res}
    (hrt : rt = (#b"pty-req").toList) (hbs : bs' = bs ∧ tail' = tail)
    (hstr : s1' = s1 ∧ s2' = s2)
    (h : (∀ d : ChannelReqData, res = ok d →
        parseChannelReqBody (#b"pty-req").toList wr bs' =
            some ((d.toSpec (List.take d.str1Len s1') (List.take d.str2Len s2')).req, tail') ∧
          d.recipientChannel.toNat = ch ∧ d.kind = reqKindPtyReq ∧
          d.str1Len ≤ maxTermLen ∧ d.str2Len ≤ maxModesLen) ∧
      (res = err () → parseChannelReqBody (#b"pty-req").toList wr bs' = none)) :
    (∀ d : ChannelReqData, res = ok d →
      parseChannelReqBody rt wr bs =
          some ((d.toSpec (List.take d.str1Len s1) (List.take d.str2Len s2)).req, tail) ∧
        d.recipientChannel.toNat = ch ∧ d.str1Len ≤ maxReqStr1Len ∧ d.str2Len ≤ maxReqStr2Len) ∧
      (res = err () → parseChannelReqBody rt wr bs = none) := by
  obtain ⟨rfl, rfl⟩ := hbs
  obtain ⟨rfl, rfl⟩ := hstr
  subst hrt
  refine ⟨fun d hd => ?_, h.2⟩
  obtain ⟨hp, hc, hrest⟩ := h.1 d hd
  obtain ⟨_, h1, h2⟩ := hrest
  exact ⟨hp, hc, Nat.le_trans h1 (by decide), Nat.le_trans h2 (by decide)⟩

/-- Transport `decodeWindowChangeBody.Post` into `decodeChannelReqBodyExec.Post`. -/
private theorem parseBody_win_close {ch wr rt bs bs' tail tail' s1 s2 res}
    (hrt : rt = (#b"window-change").toList) (hbs : bs' = bs ∧ tail' = tail)
    (h : (∀ d : ChannelReqData, res = ok d →
        parseChannelReqBody (#b"window-change").toList wr bs' =
            some ((d.toSpec [] []).req, tail') ∧
          d.recipientChannel.toNat = ch ∧ d.kind = reqKindWindowChange ∧
          d.str1Len = 0 ∧ d.str2Len = 0) ∧
      (res = err () → parseChannelReqBody (#b"window-change").toList wr bs' = none)) :
    (∀ d : ChannelReqData, res = ok d →
      parseChannelReqBody rt wr bs =
          some ((d.toSpec (List.take d.str1Len s1) (List.take d.str2Len s2)).req, tail) ∧
        d.recipientChannel.toNat = ch ∧ d.str1Len ≤ maxReqStr1Len ∧ d.str2Len ≤ maxReqStr2Len) ∧
      (res = err () → parseChannelReqBody rt wr bs = none) := by
  obtain ⟨rfl, rfl⟩ := hbs
  subst hrt
  refine ⟨fun d hd => ?_, h.2⟩
  obtain ⟨hp, hc, hrest⟩ := h.1 d hd
  obtain ⟨_, h1, h2⟩ := hrest
  rw [h1, h2, List.take_zero, List.take_zero]
  exact ⟨hp, hc, Nat.zero_le _, Nat.zero_le _⟩

/-- Close an `ok d` arm of `decodeChannelReqBodyExec.Post`. -/
private theorem parseBody_ok_close {ch kind wr n1 n2 rt bs tail s1 s2}
    (hparse : parseChannelReqBody rt wr bs =
      some (((ChannelReqData.mk ch kind wr 0 0 0 0 n1 n2).toSpec
        (List.take n1 s1) (List.take n2 s2)).req, tail))
    (hlens : n1 ≤ 256 ∧ n2 ≤ 512) :
    (∀ d' : ChannelReqData,
      (ok (ChannelReqData.mk ch kind wr 0 0 0 0 n1 n2) : Result Unit ChannelReqData) = ok d' →
      parseChannelReqBody rt wr bs =
          some ((d'.toSpec (List.take d'.str1Len s1) (List.take d'.str2Len s2)).req, tail) ∧
        d'.recipientChannel.toNat = ch.toNat ∧
        d'.str1Len ≤ maxReqStr1Len ∧ d'.str2Len ≤ maxReqStr2Len) ∧
      ((ok (ChannelReqData.mk ch kind wr 0 0 0 0 n1 n2) : Result Unit ChannelReqData) = err () →
        parseChannelReqBody rt wr bs = none) := by
  refine ⟨fun d' hd => ?_, fun h => nomatch h⟩
  cases hd
  exact ⟨hparse, rfl, hlens.1, hlens.2⟩

/-- Close an `err e` arm of `decodeChannelReqBodyExec.Post` from `parseChannelReqBody = none`. -/
private theorem parseBody_err_close {ch wr rt bs tail s1 s2 e P}
    (h : parseChannelReqBody rt wr bs = none) :
    (∀ d : ChannelReqData, (err e : Result Unit ChannelReqData) = ok d →
      parseChannelReqBody rt wr bs =
          some ((d.toSpec (List.take d.str1Len s1) (List.take d.str2Len s2)).req, tail) ∧
        d.recipientChannel.toNat = ch ∧ d.str1Len ≤ maxReqStr1Len ∧ d.str2Len ≤ maxReqStr2Len) ∧
      (P → parseChannelReqBody rt wr bs = none) :=
  ⟨(fun _ hd => nomatch hd), fun _ => h⟩

mp prove decodeChannelReqBodyExec by
  mp_vcgen
  all_goals
    simp only [decodeChannelReqBodyExec.Pre, decodeChannelReqBodyExec.Post, decodePtyBody.Pre,
      decodePtyBody.Post, decodeWindowChangeBody.Pre, decodeWindowChangeBody.Post,
      readLengthPrefixed.Pre, readLengthPrefixed.Post, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq, beq_iff_eq] at *
  all_goals try first
    | exact trivial | exact slice_le_max _ | exact slice_bounds_self _
    | exact slice_bounds_zero_self _ | exact slice_len_eq_pair (by assumption)
    | exact slice_ofVector_bounds _ (by assumption) | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption) | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _ | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
    | exact fun _ hd => nomatch hd | omega
    | (have := slice_len_eq_pair (by assumption : _ = str1Out.toList)
       have := slice_len_eq_pair (by assumption : _ = str2Out.toList)
       exact ⟨by omega, by omega⟩)
  all_goals have hkind := reqTypeBytes_of_kind h_pre.2.2
  case post.then =>
    refine parseBody_pty_close (hkind.hPty h_then) ?_ ?_ h_decodePtyBody
    all_goals simp only [Window.rest] at *
    all_goals mp_split_hyps
    all_goals exact ⟨by simp only [*], by simp only [*]⟩
  case post.else.then =>
    refine parseBody_win_close (hkind.hWin h_then) ?_ h_decodeWindowChangeBody
    simp only [Window.rest] at *
    mp_split_hyps
    exact ⟨by simp only [*], by simp only [*]⟩
  case post.else.else.then => exact parseBody_shell_ok (ch := ch) (wr := wr) (bs := Window.rest r_data r) (hkind.hShell h_then)
  all_goals
    try have hrt := hkind.hExec h_then
    try have hrt := hkind.hSubsys h_then
    try have hrt := hkind.hEnv h_else h_else_2 h_else_3 h_else_4 h_else_5
    first
    | (have hn := lp_err_transport_slice (out := str1Out) (h_readLengthPrefixed.1.2 h_err)
         ⟨by assumption, by omega⟩ ⟨by assumption, And.left (by assumption), And.right (by assumption)⟩
       refine parseBody_err_close (parseBody_lp1_none ⟨?_, hn⟩)
       first | exact Or.inl ⟨hrt, rfl⟩ | exact Or.inr (Or.inl ⟨hrt, rfl⟩) | exact Or.inr (Or.inr ⟨hrt, rfl⟩))
    | (have hl1 := (h_readLengthPrefixed.1.1 _ h_ok).1
       simp only [Window.rest, ‹_ = 0›, List.take_zero] at hl1
       have hl1r := (parser_rest_transport (p := lengthPrefixed _)
         ⟨by assumption, And.left (by assumption), And.right (by assumption)⟩).symm.trans hl1
       refine parseBody_err_close (parseBody_lp1_empty ⟨?_, hl1r⟩)
       first | exact Or.inl ⟨hrt, rfl⟩ | exact Or.inr (Or.inl ⟨hrt, rfl⟩) | exact Or.inr (Or.inr ⟨hrt, rfl⟩))
    | (obtain ⟨hl1, _, hle1⟩ := h_readLengthPrefixed.1.1 _ h_ok
       have hn2 := lp_err_of_slice_eq (out := str2Out) (h_readLengthPrefixed_2.1.2 h_err) (by assumption) (by omega)
       simp only [Window.rest] at *
       mp_split_hyps
       exact parseBody_err_close (parseBody_env_lp2_none_rt hrt (by simpa only [*] using hl1) ⟨by omega, hle1⟩ (by simpa only [*] using hn2)))
    | (obtain ⟨hl1, hm1, hle1⟩ := h_readLengthPrefixed.1.1 _ h_ok
       try obtain ⟨hl2, hm2, hle2⟩ := h_readLengthPrefixed_2.1.1 _ h_ok_2
       apply parseBody_ok_close
       · simp only [Window.rest, List.take_zero] at *
         mp_split_hyps
         first
         | exact parseBody_lp1_ok_len (Or.inl ⟨hrt, rfl, rfl⟩) (by simpa only [*] using hl1) ⟨by omega, by simpa only [Vector.length_toList, *] using hle1⟩
         | exact parseBody_lp1_ok_len (Or.inr ⟨hrt, rfl, rfl⟩) (by simpa only [*] using hl1) ⟨by omega, by simpa only [Vector.length_toList, *] using hle1⟩
         | exact parseBody_env_ok_len hrt ⟨by simpa only [*] using hl1, by simpa only [*] using hl2⟩ ⟨by omega, by simpa only [Vector.length_toList, *] using hle1⟩ (by simpa only [Vector.length_toList, *] using hle2)
       · exact ⟨by omega, by omega⟩)

-- Decode an RFC 4254 §6 `SSH_MSG_CHANNEL_REQUEST` from `r` into `d`, copying variable strings
-- into `str1Out` and `str2Out`. Leaves `r` and output slices unchanged on error.
/-- Transport `Window.rest` across equal byte slices and matching endpoints.
Unfolds `Window.rest` and rewrites by the slice and endpoint equalities. -/
private theorem rest_eq_target {target s : Slice UInt8} {a b c d : Nat} {u : Window a b}
    {v : Window c d} (hs : s.toList = target.toList) (hl : u.lo = v.lo ∧ u.hi = v.hi) :
    Window.rest s u = Window.rest target v := by
  simp only [Window.rest, hs, hl.1, hl.2]

/-- Transport `Window.rest` across equal byte slices and reversed endpoint equalities.
Unfolds `Window.rest` and rewrites by the slice and endpoint equalities. -/
private theorem rest_eq_target_symm {target s : Slice UInt8} {a b c d : Nat} {u : Window a b}
    {v : Window c d} (hs : s.toList = target.toList) (hl : v.lo = u.lo ∧ v.hi = u.hi) :
    Window.rest s u = Window.rest target v := by
  simp only [Window.rest, hs, hl.1, hl.2]

/-- Transport the remainder list on the right-hand side of a parser equation.
Rewrites `xs` to `ys` in `res = some (x, xs)`. -/
private theorem rhs_eq_target {α : Type} {res : Option (α × List UInt8)} {x : α}
    {xs ys : List UInt8} (hf : res = some (x, xs)) (heq : xs = ys) : res = some (x, ys) := by
  rw [← heq]
  exact hf

private theorem rest_len_sub {α : Type} {s : Slice α} {r : Window 0 s.toList.length} {a : Nat}
    (u : Window a r.hi) : (Window.rest s u).length = u.hi - u.lo := by
  have := u.inside
  have := r.inside
  simp only [Window.rest, List.length_take, List.length_drop, sizeMax_eq] at *
  omega

private theorem op_eq_chan_req {op : UInt8} (h : ¬op ≠ 98) : op = sshMsgChannelRequest := by
  simpa [sshMsgChannelRequest] using h

private theorem pow32_toNat : UInt64.toNat (2 ^ 32) = 4294967296 := by decide

/-- Target offset and length equality for a `Window`. This is proof-only evidence. -/
private structure WinSpanEq {a b : Nat} (w : Window a b) (lo hi : Nat) : Prop where
  /-- Lower endpoint matches `lo`. -/
  loEq : w.lo = lo
  /-- Upper endpoint matches `hi`. -/
  hiEq : w.hi = hi

private theorem WinSpanEq.of_and {a b lo hi : Nat} {w : Window a b}
    (h : w.lo = lo ∧ w.hi = hi) : WinSpanEq w lo hi :=
  ⟨h.1, h.2⟩

/-- Window-offset assumptions for `slice_eq_take_rest`. This is proof-only evidence. -/
private structure SliceTakeCond (r_data : Slice UInt8) (n a b c d : Nat)
    (w' : Window a b) (u : Window c d) : Prop where
  /-- Sub-window bounds match `[0, w'.lo + n - w'.lo)`. -/
  subBounds : WinSpanEq u 0 (w'.lo + n - w'.lo)
  /-- Requested prefix length fits inside `w'`. -/
  nLe : n ≤ w'.hi - w'.lo
  /-- Upper bound `b` fits within `r_data`. -/
  hiLe : b ≤ r_data.toList.length

/-- Relate a sub-slice produced by `takeReader` to `List.take n (Window.rest r_data w')`.
Case-splits on whether the slice spans the entire backing array. -/
private theorem slice_eq_take_rest {r_data s : Slice UInt8} {n a b c d : Nat} {w' : Window a b}
    {u : Window c d}
    (ht :
      if w'.lo + u.lo = 0 ∧ u.hi - u.lo = r_data.toList.length then s.toList = r_data.toList
      else s.toList = (r_data.toList.drop (w'.lo + u.lo)).take (u.hi - u.lo))
    (hc : SliceTakeCond r_data n a b c d w' u) :
    s.toList = List.take n (Window.rest r_data w') := by
  have hw := w'.inside
  have hsub1 := hc.subBounds.loEq
  have hsub2 := hc.subBounds.hiEq
  have hn := hc.nLe
  have hb := hc.hiLe
  simp only [Window.rest, List.take_take]
  by_cases hfull : w'.lo + u.lo = 0 ∧ u.hi - u.lo = r_data.toList.length
  · rw [ite_eq_left hfull] at ht
    simp [ht, show w'.lo = 0 by omega, show w'.hi = r_data.toList.length by omega,
      show n = r_data.toList.length by omega]
  · rw [ite_eq_right hfull] at ht
    simp [ht, hsub1, hsub2, Nat.add_zero, Nat.sub_zero, show min n (w'.hi - w'.lo) = n by omega,
      show w'.lo + n - w'.lo = n by omega]

private theorem decode_chan_req_prefix {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    (h : ¬decide (1024 < r.hi - r.lo) = true) :
    (Window.rest r_data r).length ≤ maxChanReqWireLen := by
  rw [Window.rest_length_of_slice]
  dsimp only [maxChanReqWireLen]
  have := Nat.not_lt.mp (fun hlt => h (decide_eq_true hlt))
  omega

/-- A zero-length window has an empty `Window.rest`.
Applies `Window.rest_empty` after deriving `u.lo = u.hi` from `u.inside`. -/
private theorem window_rest_nil {s : Slice UInt8} {lo hi : Nat} {u : Window lo hi}
    (h0 : u.hi - u.lo = 0) : Window.rest s u = [] := by
  have := u.inside
  exact Window.rest_empty s u (by omega)

/-- A positive-length window within `s` has a non-empty `Window.rest`.
Contradicts `List.length` of `[]` using `u.inside` and `hhi`. -/
private theorem window_rest_ne_nil {s : Slice UInt8} {lo hi : Nat} {u : Window lo hi}
    (hpos : 0 < u.hi - u.lo) (hhi : hi ≤ s.toList.length) : Window.rest s u ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have := u.inside
  simp only [Window.rest, List.length_take, List.length_drop, List.length_nil] at hlen
  omega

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
  let msg := try? readU8 (&mut r)
  if msg != sshMsgChannelRequest then
    return err ()
  let ch := try? readSshU32 (&mut r)
  let typeLen64 := try? readBE4 (&mut r)
  let typeLen := typeLen64.toUsize
  if typeLen > maxChanReqTypeLen then
    return err ()
  if r.len < typeLen then
    return err ()
  let mut typeR := r.takeReader typeLen
  let typeSlice := typeR.restSlice
  let kind := try? classifyReqType (&mut typeR)
  let wr := try? readSshBool (&mut r)
  let d := try? decodeChannelReqBodyExec (&mut r) ch kind wr typeSlice (&mut str1Out) (&mut str2Out)
  if r.len != 0 then
    return err ()
  return ok d

/-- Identify the `takeReader` sub-reader bytes with the `restSlice` slice bytes. -/
private theorem chan_req_type_slice_eq {rData s1 s2 : Slice UInt8}
    {n wlo ulo uhi vlo vhi : Nat}
    (h : (if wlo = 0 ∧ wlo + n - wlo = rData.toList.length then s1.toList = rData.toList
        else s1.toList = (rData.toList.drop wlo).take (wlo + n - wlo)) ∧
      (if wlo + ulo = 0 ∧ uhi - ulo = rData.toList.length then s2.toList = rData.toList
        else s2.toList = (rData.toList.drop (wlo + ulo)).take (uhi - ulo)) ∧
      (vlo = ulo ∧ vhi = uhi) ∧ (ulo = 0 ∧ uhi = wlo + n - wlo)) :
    (s1.toList.drop vlo).take (vhi - vlo) = s2.toList := by
  rcases h with ⟨h1, h2, hrest⟩
  rcases hrest with ⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩⟩
  rw [hv1, hv2, hu1, hu2]
  rw [hu1, hu2] at h2
  by_cases hc : wlo = 0 ∧ wlo + n - wlo = rData.toList.length
  · rw [ite_eq_left hc] at h1
    have hc2 : wlo + 0 = 0 ∧ wlo + n - wlo - 0 = rData.toList.length := by omega
    rw [ite_eq_left hc2] at h2
    simp [h1, h2, hc.2]
  · rw [ite_eq_right hc] at h1
    have hc2 : ¬(wlo + 0 = 0 ∧ wlo + n - wlo - 0 = rData.toList.length) := by omega
    rw [ite_eq_right hc2] at h2
    simp [h1, h2, List.take_take]

/-- Lift `classifyReqType` output disjunction onto the `UInt8.toNat` precondition of
`decodeChannelReqBodyExec`. -/
private theorem classify_to_body_pre {k : UInt8} {bs : List UInt8}
    (h : (k = reqKindPtyReq ∧ bs = (#b"pty-req").toList) ∨
      (k = reqKindWindowChange ∧ bs = (#b"window-change").toList) ∨
      (k = reqKindShell ∧ bs = (#b"shell").toList) ∨
      (k = reqKindExec ∧ bs = (#b"exec").toList) ∨
      (k = reqKindSubsystem ∧ bs = (#b"subsystem").toList) ∨
      (k = reqKindEnv ∧ bs = (#b"env").toList)) :
    (k.toNat = reqKindPtyReq.toNat ∧ bs = (#b"pty-req").toList) ∨
      (k.toNat = reqKindWindowChange.toNat ∧ bs = (#b"window-change").toList) ∨
      (k.toNat = reqKindShell.toNat ∧ bs = (#b"shell").toList) ∨
      (k.toNat = reqKindExec.toNat ∧ bs = (#b"exec").toList) ∨
      (k.toNat = reqKindSubsystem.toNat ∧ bs = (#b"subsystem").toList) ∨
      (k.toNat = reqKindEnv.toNat ∧ bs = (#b"env").toList) := by
  rcases h with ⟨hk, hs⟩ | ⟨hk, hs⟩ | ⟨hk, hs⟩ | ⟨hk, hs⟩ | ⟨hk, hs⟩ | ⟨hk, hs⟩
  · exact Or.inl ⟨congrArg UInt8.toNat hk, hs⟩
  · exact Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg UInt8.toNat hk, hs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨congrArg UInt8.toNat hk, hs⟩))))

/-- Close failure branches of `decodeChannelRequestExec` once `u8`, `sshU32`, and optional
`lengthPrefixed` / `sshBool` results are known. -/
private theorem chanReq_within_fail {bs : List UInt8}
    (hlen : bs.length ≤ maxChanReqWireLen) (hp : within bs channelRequestP = none) :
    decodeChannelRequest bs = none := by
  rw [decodeChannelRequest, ite_eq_left hlen, hp]

/-- Window-indexed wrapper for `take_reader_rest_raw` fixing `w`, `sub`, and `rem` endpoints. -/
private theorem take_reader_rest_win {s x : Slice UInt8} {n alo ahi blo bhi : Nat}
    {w rem : Window alo ahi} {sub : Window blo bhi}
    (ht : if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hoff : TakeReaderOffsets n w.lo w.hi sub.lo sub.hi rem.lo rem.hi) :
    (x.toList.drop sub.lo).take (sub.hi - sub.lo) =
      ((s.toList.drop w.lo).take (w.hi - w.lo)).take n ∧
    (s.toList.drop rem.lo).take (rem.hi - rem.lo) =
      ((s.toList.drop w.lo).take (w.hi - w.lo)).drop n :=
  take_reader_rest_raw ht hoff

private theorem window_hi_le_len {s : Slice UInt8} (w : Window 0 s.toList.length) :
    w.hi ≤ s.toList.length := by
  obtain ⟨_, h1⟩ := w.inside
  obtain ⟨_, hhi, _⟩ := h1
  exact hhi

private theorem chan_req_lp_ok {bs mid typ rem : List UInt8} {n : Nat}
    (hbe : be4 bs = some (n, mid)) (hmax : ¬32 < n) (hlen : ¬mid.length < n)
    (htr : typ = mid.take n ∧ rem = mid.drop n) :
    lengthPrefixed maxChanReqTypeLen bs = some (typ, rem) := by
  rw [lengthPrefixed_eq_some]
  refine ⟨n, mid, hbe, ?_, by omega, htr.1, htr.2⟩
  dsimp only [maxChanReqTypeLen]
  omega

/-- Parsed component witnesses for closing the success branch of `decodeChannelRequestExec`. This
is proof-only evidence. -/
private structure ChanReqOkParts (bs m1 m2 typ m3 m4 : List UInt8) (ch ch' : UInt32)
    (wr : Bool) (body : ChannelReq) : Prop where
  /-- Outer wire length fits within `maxChanReqWireLen`. -/
  hlen : bs.length ≤ maxChanReqWireLen
  /-- First byte parsed as `sshMsgChannelRequest`. -/
  hu1 : u8 bs = some (sshMsgChannelRequest, m1)
  /-- Recipient channel parsed as `ch`. -/
  hu2 : sshU32 m1 = some (ch, m2)
  /-- Request-type string parsed as `typ`. -/
  hlp : lengthPrefixed maxChanReqTypeLen m2 = some (typ, m3)
  /-- Want-reply flag parsed as `wr`. -/
  hbool : sshBool m3 = some (wr, m4)
  /-- Request body parsed to `body` consuming all remaining bytes. -/
  hbd : parseChannelReqBody typ wr m4 = some (body, [])
  /-- Returned channel ID matches `ch`. -/
  hch : ch'.toNat = ch.toNat

private theorem chan_req_ok_close {bs m1 m2 typ m3 m4 : List UInt8} {ch ch' : UInt32}
    {wr : Bool} {body : ChannelReq}
    (h : ChanReqOkParts bs m1 m2 typ m3 m4 ch ch' wr body) :
    decodeChannelRequest bs = some ⟨ch', body⟩ := by
  rw [decodeChannelRequest, ite_eq_left h.hlen, within, channelRequestP, parser_bind, bindP, h.hu1]
  simp only [parser_bind, parser_pure, guardP,
    beq_self_eq_true, ↓reduceIte, bindP, h.hu2, h.hlp, h.hbool, h.hbd, pureP, Option.some.injEq,
    ChannelReqPacket.mk.injEq]
  exact ⟨UInt32.toNat_inj.mp h.hch.symm, trivial⟩

private theorem chan_req_err_u8 {bs : List UInt8} (h : u8 bs = none) :
    within bs channelRequestP = none := by
  rw [within, channelRequestP, parser_bind, bindP, h]

private theorem chan_req_err_op {bs m1 : List UInt8} {op : UInt8}
    (hu1 : u8 bs = some (op, m1)) (hne : op ≠ 98) :
    within bs channelRequestP = none := by
  rw [within, channelRequestP, parser_bind, bindP, hu1]
  simp only [parser_bind, guardP, bindP, sshMsgChannelRequest,
    beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

private theorem chan_req_err_u32 {bs m1 : List UInt8} {op : UInt8}
    (hu1 : u8 bs = some (op, m1)) (hop : op = sshMsgChannelRequest) (hu2e : sshU32 m1 = none) :
    within bs channelRequestP = none := by
  rw [within, channelRequestP, parser_bind, bindP, hu1]
  simp only [parser_bind, parser_pure, guardP, bindP, hop, sshMsgChannelRequest,
    beq_self_eq_true, ↓reduceIte, hu2e]

private theorem chan_req_err_lp {bs m1 m2 : List UInt8} {ch : UInt32}
    (hu1 : u8 bs = some (sshMsgChannelRequest, m1))
    (hu2 : sshU32 m1 = some (ch, m2)) (hlpN : lengthPrefixed maxChanReqTypeLen m2 = none) :
    within bs channelRequestP = none := by
  rw [within, channelRequestP, parser_bind, bindP, hu1]
  simp only [parser_bind, parser_pure, guardP, bindP, beq_self_eq_true,
    ↓reduceIte, hu2, hlpN]

/-- Prefix witnesses shared by post-request-type error branches of `decodeChannelRequestExec`.
This is proof-only evidence. -/
private structure ChanReqPrefix (bs m1 m2 typ m3 : List UInt8) (op : UInt8) (ch : UInt32) :
    Prop where
  /-- First byte parsed as `op`. -/
  hu1 : u8 bs = some (op, m1)
  /-- Opcode equals `sshMsgChannelRequest`. -/
  hop : op = sshMsgChannelRequest
  /-- Recipient channel parsed as `ch`. -/
  hu2 : sshU32 m1 = some (ch, m2)
  /-- Request type parsed as `typ`. -/
  hlp : lengthPrefixed maxChanReqTypeLen m2 = some (typ, m3)

/-- Request-type string does not match any supported SSH channel request type. -/
private abbrev UnknownChanReqType (typ : List UInt8) : Prop :=
  typ ≠ (#b"pty-req").toList ∧ typ ≠ (#b"window-change").toList ∧
    typ ≠ (#b"shell").toList ∧ typ ≠ (#b"exec").toList ∧
    typ ≠ (#b"subsystem").toList ∧ typ ≠ (#b"env").toList

private theorem chan_req_err_after_lp {bs m1 m2 typ m3 : List UInt8} {op : UInt8} {ch : UInt32}
    (hp : ChanReqPrefix bs m1 m2 typ m3 op ch)
    (hfail :
      sshBool m3 = none ∨
        UnknownChanReqType typ ∨
        (∃ wr m4, sshBool m3 = some (wr, m4) ∧ parseChannelReqBody typ wr m4 = none) ∨
        (∃ wr m4 body rem,
          sshBool m3 = some (wr, m4) ∧ parseChannelReqBody typ wr m4 = some (body, rem) ∧
            rem ≠ [])) :
    within bs channelRequestP = none := by
  rw [within, channelRequestP, parser_bind, bindP, hp.hu1]
  simp only [parser_bind, parser_pure, guardP, bindP, hp.hop, sshMsgChannelRequest,
    beq_self_eq_true, ↓reduceIte, hp.hu2, hp.hlp]
  rcases hfail with hboole | hbad | hbodyNone | htrail
  · simp only [hboole]
  · obtain ⟨h1, h2, hrest⟩ := hbad
    obtain ⟨h3, h4, hrest2⟩ := hrest
    obtain ⟨h5, h6⟩ := hrest2
    cases hsb : sshBool m3 with
    | none => rfl
    | some p =>
      rcases p with ⟨wr, rem⟩
      simp only [parseChannelReqBody, h1, h2, h3, h4, h5, h6, ↓reduceIte, parser_failure, failP]
  · obtain ⟨wr, m4, hpair⟩ := hbodyNone
    obtain ⟨hbool, hbn⟩ := hpair
    simp only [hbool, hbn]
  · obtain ⟨wr, m4, hrest⟩ := htrail
    obtain ⟨body, rem, hrest2⟩ := hrest
    obtain ⟨hbool, hbd, hne⟩ := hrest2
    simp only [hbool, hbd, pureP]
    cases rem with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl

private theorem chan_req_be4_none {bs : List UInt8} (h : be4 bs = none) :
    lengthPrefixed maxChanReqTypeLen bs = none :=
  (lengthPrefixed_eq_none maxChanReqTypeLen bs).mpr (Or.inl ((be4_eq_none bs).mp h))

private theorem chan_req_be4_overflow {bs mid : List UInt8} {n : Nat}
    (hbe : be4 bs = some (n, mid)) (hbad : 32 < n ∨ mid.length < n) :
    lengthPrefixed maxChanReqTypeLen bs = none :=
  (lengthPrefixed_eq_none maxChanReqTypeLen bs).mpr (Or.inr ⟨n, mid, hbe, hbad⟩)

private theorem chan_req_rewr_none {α : Type} {p : List UInt8 → Option α} {xs ys : List UInt8}
    (heq : xs = ys) (h : p xs = none) : p ys = none := by
  rwa [heq] at h

private theorem chan_req_rewr_some {α : Type} {p : List UInt8 → Option (α × List UInt8)}
    {xs ys rem1 rem2 : List UInt8} {v : α}
    (h : p xs = some (v, rem1)) (heq : xs = ys ∧ rem1 = rem2) :
    p ys = some (v, rem2) := by
  rw [← heq.1, ← heq.2]
  exact h

private theorem chan_req_hlt_of_ok {u : UInt64} (h : u < (2 ^ 32 : UInt64)) :
    u.toNat < 4294967296 := by
  rw [UInt64.lt_iff_toNat_lt, pow32_toNat] at h
  exact h

/-- Body-failure witness after parsing `sshBool` in `decodeChannelRequestExec`. This is
proof-only evidence. -/
private structure ChanReqBodyNone (typ m3 m4 s : List UInt8) (wr : Bool) : Prop where
  /-- `sshBool` parsed `wr` and `m4`. -/
  hbool : sshBool m3 = some (wr, m4)
  /-- Body parser returned `none`. -/
  hbn : parseChannelReqBody s wr m4 = none
  /-- Slice bytes match `typ`. -/
  htyp : s = typ

private theorem chan_req_err_body_none {bs m1 m2 typ m3 m4 s : List UInt8} {op : UInt8}
    {ch : UInt32} {wr : Bool}
    (hp : ChanReqPrefix bs m1 m2 typ m3 op ch) (hf : ChanReqBodyNone typ m3 m4 s wr) :
    within bs channelRequestP = none := by
  have hbn := hf.hbn
  rw [hf.htyp] at hbn
  exact chan_req_err_after_lp hp (Or.inr (Or.inr (Or.inl ⟨wr, m4, hf.hbool, hbn⟩)))

/-- Trailing-bytes failure witness after parsing a channel request body. This is proof-only
evidence. -/
private structure ChanReqBodyTrail (typ m3 m4 s rem : List UInt8) (wr : Bool) (body : ChannelReq) :
    Prop where
  /-- `sshBool` parsed `wr` and `m4`. -/
  hbool : sshBool m3 = some (wr, m4)
  /-- Body parser produced `(body, rem)`. -/
  hbd : parseChannelReqBody s wr m4 = some (body, rem)
  /-- Slice bytes match `typ`. -/
  htyp : s = typ
  /-- Trailing bytes are non-empty. -/
  hne : rem ≠ []

private theorem chan_req_err_body_trail {bs m1 m2 typ m3 m4 s rem : List UInt8} {op : UInt8}
    {ch : UInt32} {wr : Bool} {body : ChannelReq}
    (h : ChanReqPrefix bs m1 m2 typ m3 op ch ∧ ChanReqBodyTrail typ m3 m4 s rem wr body) :
    within bs channelRequestP = none := by
  have hbd := h.2.hbd
  rw [h.2.htyp] at hbd
  exact chan_req_err_after_lp h.1 (Or.inr (Or.inr (Or.inr ⟨wr, m4, body, rem, h.2.hbool, hbd, h.2.hne⟩)))

private theorem chan_req_unknown_rw {s : Slice UInt8} {a1 b1 a2 b2 : Nat}
    {w1 : Window a1 b1} {w2 : Window a2 b2}
    (h : UnknownChanReqType (Window.rest s w1)) (hw : w1.lo = w2.lo ∧ w1.hi = w2.hi) :
    UnknownChanReqType (List.take (w2.hi - w2.lo) (List.drop w2.lo s.toList)) := by
  have heq := rest_eq_target (rfl : s.toList = s.toList) hw
  simp only [Window.rest] at heq
  rwa [← heq]

private theorem chan_req_be4_len_lt {s : Slice UInt8} {r : Window 0 s.toList.length} {a n : Nat}
    {u : Window a r.hi} (hlt : u.hi - u.lo < n) : (Window.rest s u).length < n := by
  rw [rest_len_sub (r := r) u]
  exact hlt

private theorem chan_req_be4_len_le {s : Slice UInt8} {r : Window 0 s.toList.length} {a n : Nat}
    {u : Window a r.hi} (hle : ¬u.hi - u.lo < n) : ¬(Window.rest s u).length < n := by
  rw [rest_len_sub (r := r) u]
  exact hle

private theorem decode_chan_req_gt_none {s : Slice UInt8} {r : Window 0 s.toList.length}
    (hgt : decide (1024 < r.hi - r.lo) = true) : decodeChannelRequest (Window.rest s r) = none := by
  rw [decodeChannelRequest, ite_eq_right]
  rw [Window.rest_length_of_slice]
  dsimp only [maxChanReqWireLen]
  have := of_decide_eq_true hgt
  omega

private theorem chan_req_ok_intro {d : ChannelReqData} {P : ChannelReqData → Prop} {Q : Prop}
    (h : P d) :
    (∀ d', (ok d : Result Unit ChannelReqData) = ok d' → P d') ∧
      ((ok d : Result Unit ChannelReqData) = err () → Q) := by
  refine ⟨fun _ hc => ?_, fun hc => nomatch hc⟩
  cases hc
  exact h

mp prove decodeChannelRequestExec by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have := r_data.bounded
  all_goals
    simp only [decodeChannelRequestExec.Pre, decodeChannelRequestExec.Post, readU8.Pre, readU8.Post,
      readSshU32.Pre, readSshU32.Post, readBE4.Pre, readBE4.Post, classifyReqType.Pre,
      classifyReqType.Post, readSshBool.Pre, readSshBool.Post, decodeChannelReqBodyExec.Pre,
      decodeChannelReqBodyExec.Post, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq, decide_eq_true_eq, bne_iff_ne,
      Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals try first
    | exact trivial | exact slice_le_max _ | exact slice_bounds_self _ | exact slice_bounds_zero_self _
    | exact slice_len_eq_pair (by assumption) | exact slice_ofVector_bounds _ (by assumption) | exact window_sub_bounds _ _
    | exact fun _ hd => nomatch hd | omega
    | exact window_bounds_of_slice_eq _ (by assumption) | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_eq_bounds _ _ (by assumption) _ | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
  mp_case obligation =>
    exfalso
    try have _ := chan_req_hlt_of_ok (h_readBE4.1.1 _ h_ok_3).2
    grind (splits := 0) only [Window.inside, Slice.bounded, sizeMax_eq]
  mp_case pre =>
    have := slice_len_eq_pair (by assumption : _ = str1Out.toList)
    have := slice_len_eq_pair (by assumption : _ = str2Out.toList)
    have hcls := h_classifyReqType.1 _ h_ok_4
    rw [Window.rest, chan_req_type_slice_eq ⟨by assumption, by assumption, by assumption, by assumption⟩] at hcls
    exact ⟨by omega, by omega, classify_to_body_pre hcls⟩
  case post.then => exact ⟨(fun _ h => nomatch h), fun _ => decode_chan_req_gt_none h_then⟩
  all_goals try (
    fail_if_success show (∀ _, _) ∧ _
    try have _ := chan_req_hlt_of_ok (h_readBE4.1.1 _ (by assumption)).2
    try have := take_len_eq (by assumption) (by grind only [Window.inside, Slice.bounded, sizeMax_eq])
    grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq, = List.length_take, = List.length_drop])
  all_goals
    try have hu1 := chan_req_rewr_some (h_readU8.1.1 _ h_ok) ⟨rest_eq_target (by assumption) (by assumption), rest_eq_target_symm (by assumption) (by assumption)⟩
    try have hu2 := chan_req_rewr_some (h_readSshU32.1.1 _ h_ok_2) ⟨rest_eq_target (by assumption) (by assumption), rest_eq_target_symm (by assumption) (by assumption)⟩
    try have hlt := chan_req_hlt_of_ok (h_readBE4.1.1 _ h_ok_3).2
    try have hbe := chan_req_rewr_some (h_readBE4.1.1 _ h_ok_3).1 ⟨rest_eq_target (by assumption) (by assumption), rest_eq_target_symm (by assumption) (by assumption)⟩
    try have htr := take_reader_rest_win (by assumption) ⟨And.left (by assumption), And.right (by assumption), And.left (by assumption), And.right (by assumption), by omega⟩
    try have hlp := chan_req_lp_ok hbe h_else_3 (chan_req_be4_len_le (r := r) (by omega)) htr
    try have hbool := chan_req_rewr_some (h_readSshBool.1.1 _ h_ok_5) ⟨rest_eq_target (by assumption) (by assumption), rest_eq_target_symm (by assumption) (by assumption)⟩
  case post.else.ok.else.ok.ok.else.else.ok.ok.ok.else =>
    obtain ⟨hbd, hch, hLens⟩ := h_decodeChannelReqBodyExec.1 _ h_ok_6
    have hbd' := chan_req_rewr_some hbd ⟨rest_eq_target (by assumption) (by assumption), (rest_eq_target_symm (by assumption) (by assumption)).trans (window_rest_nil (s := r_data) (u := w) (by omega))⟩
    rw [slice_eq_take_rest (by assumption) ⟨WinSpanEq.of_and (by assumption), by omega, window_hi_le_len r⟩, ← htr.1] at hbd'
    apply chan_req_ok_intro
    exact ⟨by simpa [ChannelReqData.toSpec, *] using chan_req_ok_close ⟨decode_chan_req_prefix h_else, by rwa [op_eq_chan_req h_else_2] at hu1, hu2, hlp, hbool, hbd', hch⟩, hLens.1, hLens.2, Window.rest_empty r_data _ (by omega)⟩
  all_goals
    refine ⟨(fun _ h => nomatch h), fun _ => chanReq_within_fail (decode_chan_req_prefix h_else) ?_⟩
    first
    | exact chan_req_err_u8 (chan_req_rewr_none (rest_eq_target (by assumption) (by assumption)) (h_readU8.1.2 h_err))
    | exact chan_req_err_op hu1 h_then
    | exact chan_req_err_u32 hu1 (op_eq_chan_req h_else_2) (chan_req_rewr_none (rest_eq_target (by assumption) (by assumption)) (h_readSshU32.1.2 h_err))
    | exact chan_req_err_lp (by rwa [op_eq_chan_req h_else_2] at hu1) hu2 (chan_req_be4_none (chan_req_rewr_none (rest_eq_target (by assumption) (by assumption)) (h_readBE4.1.2 h_err)))
    | exact chan_req_err_lp (by rwa [op_eq_chan_req h_else_2] at hu1) hu2 (chan_req_be4_overflow hbe (Or.inl (by omega)))
    | exact chan_req_err_lp (by rwa [op_eq_chan_req h_else_2] at hu1) hu2 (chan_req_be4_overflow hbe (Or.inr (chan_req_be4_len_lt (r := r) (u := w) (by omega))))
    | exact chan_req_err_after_lp ⟨hu1, op_eq_chan_req h_else_2, hu2, hlp⟩ (Or.inl (chan_req_rewr_none (rest_eq_target (by assumption) (by assumption)) (h_readSshBool.1.2 h_err)))
    | exact chan_req_err_after_lp ⟨hu1, op_eq_chan_req h_else_2, hu2, hlp⟩ (Or.inr (Or.inl (chan_req_unknown_rw (h_classifyReqType.2 h_err) (by assumption))))
    | exact chan_req_err_body_none ⟨hu1, op_eq_chan_req h_else_2, hu2, hlp⟩ ⟨hbool, chan_req_rewr_none (rest_eq_target (by assumption) (by assumption)) (h_decodeChannelReqBodyExec.2 h_err), (slice_eq_take_rest (by assumption) ⟨WinSpanEq.of_and (by assumption), by omega, window_hi_le_len r⟩).trans htr.1.symm⟩
    | exact chan_req_err_body_trail ⟨⟨hu1, op_eq_chan_req h_else_2, hu2, hlp⟩, ⟨hbool, chan_req_rewr_some (h_decodeChannelReqBodyExec.1 _ h_ok_6).1 ⟨rest_eq_target (by assumption) (by assumption), rest_eq_target_symm (by assumption) (by assumption)⟩, (slice_eq_take_rest (by assumption) ⟨WinSpanEq.of_and (by assumption), by omega, window_hi_le_len r⟩).trans htr.1.symm, window_rest_ne_nil (s := r_data) (u := w) (by omega) (window_hi_le_len r)⟩⟩

private mp def writeChanPrefix (w : &mut Writer UInt8) (ch : UInt32) (reqType : &[UInt8])
  (wr : Bool) requires reqType.len ≤ maxChanReqTypeLen ∧ w.pos + 10 + reqType.len ≤ w.end ensures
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
  all_goals try have := w.inside
  all_goals try have := w_data.bounded
  all_goals
    simp only [writeChanPrefix.Pre, writeChanPrefix.Post, writeU8.Pre, writeU8.Post, writeBE4.Pre,
      writeBE4.Post, writeLengthPrefixed.Pre, writeLengthPrefixed.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
      sizeMax_eq, UInt32.toNat_toUInt64] at *
  all_goals try first
    | exact trivial | exact Nat.le_refl _ | omega
    | (have := UInt32.toNat_lt ch
       omega)
    | (fail_if_success show (_ ∧ _ ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  all_goals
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
  all_goals try have := w.inside
  all_goals try have := w_data.bounded
  all_goals
    simp only [writeWinDims.Pre, writeWinDims.Post, writeBE4.Pre, writeBE4.Post, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, sizeMax_eq, UInt32.toNat_toUInt64] at *
  all_goals try first
    | exact trivial | exact Nat.le_refl _ | omega
    | (have := UInt32.toNat_lt cols
       have := UInt32.toNat_lt rows
       have := UInt32.toNat_lt xpix
       have := UInt32.toNat_lt ypix
       omega)
    | (fail_if_success show (_ ∧ _ ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  case post =>
    simp_all only [List.append_assoc, and_true]
    rw [← h_writeBE4_4.1.2.1, h_writeBE4_4.1.1, ← h_writeBE4_3.1.2.1, h_writeBE4_3.1.1, ←
      h_writeBE4_2.1.2.1, h_writeBE4_2.1.1, ← h_writeBE4.1.2.1, h_writeBE4.1.1]
    simp_all only [List.append_assoc]

-- Encode a valid `ChannelReqData` and its variable strings into `w` using `Codec` writers.
public mp def encodeChannelRequestExec (w : &mut Writer UInt8) (d : &ChannelReqData)
  (str1 str2 : &[UInt8]) requires
  chanReqValid d str1.toList str2.toList ∧ w.pos + maxChanReqWireLen ≤ w.end ∧
    d.str1Len ≤ sizeMax ∧ d.str2Len ≤ sizeMax ensures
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

/-- Every valid channel request satisfies `str1.length ≤ 256 ∧ str2.length ≤ 512`. -/
private theorem chanReqValid_len_le {d : ChannelReqData} {s1 s2 : List UInt8}
    (h : chanReqValid d s1 s2) : s1.length ≤ 256 ∧ s2.length ≤ 512 := by
  rcases h with ⟨_, h1, h2⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, h2, rfl⟩ |
    ⟨_, _, h2, rfl⟩ | ⟨_, _, h2, h3⟩
  all_goals simp only [maxTermLen, maxModesLen, maxCmdLen, maxSubsysLen, maxEnvNameLen,
    maxEnvValLen, List.length_nil] at *
  all_goals omega

mp prove encodeChannelRequestExec by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := w_data.bounded
  all_goals try have := chanReqValid_len_le h_pre.1
  all_goals
    simp only [encodeChannelRequestExec.Pre, encodeChannelRequestExec.Post, writeChanPrefix.Pre,
      writeChanPrefix.Post, writeWinDims.Pre, writeWinDims.Post, writeLengthPrefixed.Pre,
      writeLengthPrefixed.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq, beq_iff_eq] at *
  all_goals try first
    | exact trivial | exact Nat.le_refl _ | decide | omega
    | (show Lean.Order.bot PUnit.unit
       exfalso
       omega)
    | (fail_if_success show (_ ∧ _ ∧ _) ∧ _
       try have := congrArg List.length (by assumption : _ = Vector.toList (Vector.mk { toList := _ :: _ } _))
       simp only [Vector.toList_mk, List.length_cons, List.length_nil] at *
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  all_goals
    rcases h_pre.1 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    all_goals try (
      have hc := h_then.symm.trans hk
      simp only [reqKindPtyReq, reqKindWindowChange, reqKindShell, reqKindExec, reqKindSubsystem,
        reqKindEnv] at hc
      cases hc)
    all_goals try exact absurd (by simpa [reqKindPtyReq, reqKindWindowChange, reqKindShell,
      reqKindExec, reqKindSubsystem, reqKindEnv] using hk) (by assumption)
    all_goals
      try have hw1 := h_writeChanPrefix.1.1
      try have hw2 := h_writeLengthPrefixed.1.1
      try have hw3 := h_writeWinDims.1.1
      try have hw4 := h_writeLengthPrefixed_2.1.1
      try have hl1 := h_writeChanPrefix.1.2.1
      try have hl2 := h_writeLengthPrefixed.1.2.1
      try have hl3 := h_writeWinDims.1.2.1
      try have hl4 := h_writeLengthPrefixed_2.1.2.1
      try have he1 := h_writeChanPrefix.1.2.2
      try have he2 := h_writeLengthPrefixed.1.2.2
      try have he3 := h_writeWinDims.1.2.2
      try have he4 := h_writeLengthPrefixed_2.1.2.2
      try clear h_writeLengthPrefixed_2 h_writeWinDims h_writeLengthPrefixed h_writeChanPrefix
      refine ⟨⟨?_, ?_, by omega⟩, by omega⟩
      · simp_all only [List.append_assoc, List.append_nil, encodeChannelRequest,
          ChannelReqData.toSpec, ChannelReq.typeBytes, ChannelReq.wantReply, ChannelReq.bodyBytes,
          reqKindPtyReq, reqKindWindowChange, reqKindShell, reqKindExec, reqKindSubsystem,
          reqKindEnv, ↓reduceIte, Vector.toList_mk, sshMsgChannelRequest]
      · simp [encodeChannelRequest, ChannelReqData.toSpec, ChannelReq.typeBytes,
          ChannelReq.wantReply, ChannelReq.bodyBytes, fmtU8, hk, reqKindPtyReq,
          reqKindWindowChange, reqKindShell, reqKindExec, reqKindSubsystem, reqKindEnv,
          length_fmtBE, length_fmtLengthPrefixed, List.length_append, List.length_cons,
          List.length_nil, Vector.toList_mk]
        simp_all only [Vector.toList_mk, List.length_cons, List.length_nil]
        try omega

end Millipede.Examples.Ssh.Channel

mp unit
