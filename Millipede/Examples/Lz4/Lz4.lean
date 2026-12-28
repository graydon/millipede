module

public import Millipede.Examples.Lz4.Lz4Frame
public import Millipede.Examples.Lz4.Lz4RoundTrip
public import Millipede.Lib.Io
public import Millipede.Link.Traces

/-!
# An LZ4 compressor and decompressor

`lz4c` compresses standard input into a frame of `Millipede.Examples.Lz4.Lz4Frame` on standard
output, and `lz4d` decompresses such a frame. Both keep one block at a time in their root,
`Lz4Root`, and each step of `lz4c` reads up to `blockMax` bytes and writes their block, while each
step of `lz4d` reads one block and writes what it decompresses to. Every function here is
effectful and moves bytes between the root's arrays and the world, and the work is done by the
pure functions of the frame, which the steps call with the root's arrays one by one.

`lz4c` exits with status `exitOk`, 0, when it has written the trailer, and with `exitNoRoom`, 3,
when a block does not fit the buffer it is compressed into, which the bound of the format rules
out. `lz4d` exits with `exitOk` when the trailer's CRC matches the bytes it wrote, with
`exitMalformed`, 1, when the frame is malformed or ends early, and with `exitBadCrc`, 2, when the
CRC does not match. It has written the blocks before the fault by
then, as a streaming decompressor does.

The programs read and write through `scripts/examples/bufio.c`, whose functions buffer 64 KiB in
each direction, and `mp_flush` writes out the output before each exit.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede Millipede.Lib
open Millipede.Lib.Io hiding flush putByte getByte

/-- The descriptor the programs read. -/
public abbrev stdin : UInt64 := 0

/-- The descriptor the programs write. -/
public abbrev stdout : UInt64 := 1

/-- What `getByte` returns at the end of the input or on an error; every byte is below it. -/
public abbrev endOfInput : UInt64 := 256

/-- The exit status of a program that has done its work. -/
public abbrev exitOk : UInt64 := 0

/-- The exit status of `lz4d` on a frame that is malformed or ends early. -/
public abbrev exitMalformed : UInt64 := 1

/-- The exit status of `lz4d` when the trailer's CRC does not match the bytes written. -/
public abbrev exitBadCrc : UInt64 := 2

/-- The exit status of `lz4c` when a block does not fit its buffer. -/
public abbrev exitNoRoom : UInt64 := 3

/-- The root of the compressor and of the decompressor. This is data. -/
public structure Lz4Root where
  /-- the bytes of one block before compression or after decompression -/
  raw : Arr UInt8 blockMax
  /-- a block's length field and its LZ4 data, or the header or the trailer -/
  packed : Arr UInt8 packedMax
  /-- the compressor's last position for each hash of four bytes -/
  hashes : Arr UInt64 hashCount
  /-- the CRC of the decompressed bytes so far, before its final complement -/
  crc : UInt64
  /-- a field of four or eight bytes as the decompressor reads it -/
  field : Arr UInt8 headerSize
  /-- whether end of input or an error has already reached `finish` -/
  done : Bool
  deriving Data

/-- Abstract model of `Lz4Root`, projecting only the running CRC-32 accumulator and completion
flag, and hiding the 64 KiB scratch buffers (`raw`, `packed`, `hashes`, `field`). -/
public structure Lz4Model where
  /-- The running CRC-32 accumulator before its final complement. -/
  crc : UInt64
  /-- Whether `finish` has been reached. -/
  done : Bool
  deriving DecidableEq, Repr

/-- Project `Lz4Root` onto its abstract model `Lz4Model`. -/
@[expose]
public def Lz4Root.model (r : Lz4Root) : Lz4Model :=
  ⟨r.crc, r.done⟩

mp extern c "mp_getbyte" getByte (fd : UInt64) stack 64 cost 64 : UInt64
mp extern c "mp_putbyte" putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64
mp extern c "mp_flush" flush (fd : UInt64) stack 64 cost 1024 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

/-! ## I/O helpers -/

set_option mp.autoProve false in
private mp def finish (status : UInt64) requires status < 256
    ensures ExitEventsStatus (UInt64.ofNat status) events [] [] : Unit := do
  let _ := flush 1
  let _ := exit status

mp prove finish by
  intro ctx _ w status
  have hf := flush.triple ctx
  have he := Io.exit_triple_status (sig := exit.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  vcgen [finish, finish.Pre, finish.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hf, he, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  · exact ‹finish.Pre status›
  · obtain ⟨e₁, hw₁, hname₁, -⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_flush" ∧ _›
    obtain ⟨e₂, hw₂, hname₂, hargs⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.syscall 60 ∧ _›
    dsimp only at hw₁ hw₂
    refine ⟨[e₁, e₂], by simp [hw₂, hw₁], ?_⟩
    simp only [finish.Post, UInt64.ofNat_toNat]
    exact exitEventsStatus_finish hname₁ hname₂ hargs
  · exact absurd ‹finish.Pre status› ‹¬ finish.Pre status›

set_option mp.autoProve false in
private mp def emitPacked (packed : &(Arr UInt8 packedMax)) (k : usize) requires k ≤ packedMax
    ensures PureEvents events (packed.toList.take k) [] : Unit := do
  for i in 0...<min k packedMax
      invariant pref _ => PureEvents events (packed.toList.take (min pref.length k)) [] do
    let _ := putByte 1 packed[i].toUInt64

mp prove emitPacked by
  intro ctx _ w packed k
  have hp := Io.putByte_triple (sig := putByte.sig) ctx rfl rfl
  have hp_post : ∀ (fd b : UInt64) (w : World) (v : UInt64 × World),
      Effect.call ctx (.externC "mp_putbyte") putByte.sig [Data.toVal fd, Data.toVal b] w
        (fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))) = some v →
      fd = 1 ∧ b.toNat < 256 → ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [] :=
    fun fd b w v hx hpre => Triple.post_of_eq_some v (hp fd b w) (fun _ => hpre) hx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitPacked, emitPacked.Pre, emitPacked.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hp, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
    · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    simp only [Scalar.toNat_usize]
    omega
  case loop_entry.i =>
    exact ⟨trivial, [], by simp, by simpa using pureEvents_nil⟩
  case loop_step.i.else =>
    simp only [UInt8.toNat_toUInt64]
    exact UInt8.toNat_lt _
  case obligation.loop_step.i.else =>
    have hsp := Range.split_usize hsplit
    exfalso
    omega
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : k ≤ i
    · rw [if_pos (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨x_idx, hidx, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨r_call, hcall, hstep⟩
      have hpm : packedMax = 66064 := rfl
      simp only [Op.idx, dif_pos (by omega : i < 66064), pure, Option.some.injEq] at hidx
      rcases hidx with rfl
      simp only [pure, Option.some.injEq, Loop.Step.next.injEq, Prod.mk.injEq] at hstep
      obtain ⟨e, hew, hpe⟩ := hp_post 1 _ _ _ hcall ⟨rfl, UInt8.toNat_lt _⟩
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      have hlt' : pref.length < packed.toList.length := by
        simp [Vector.length_toList]
        omega
      have htake : packed.toList.take (min (pref.length + 1) k) =
          packed.toList.take (min pref.length k) ++ [packed[pref.length]] := by
        rw [show min (pref.length + 1) k = pref.length + 1 by omega,
          show min pref.length k = pref.length by omega,
          List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
          Vector.getElem_toList]
      refine ⟨by simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds],
        ev ++ [e], by simp [← hstep.1, hew, hw], ?_⟩
      · have hbu8 : (packed[i].toUInt64).toUInt8 = packed[i] :=
          UInt8.toNat_inj.mp (by simp)
        have hpi : packed[i] = packed[pref.length] := by simp [hsp.1]
        rw [hbu8, hpi] at hpe
        rw [List.length_append, List.length_singleton, htake]
        exact pureEvents_append hinv hpe
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : k ≤ i
    · rw [if_pos (by simp [hc])] at hite
      simp only [Millipede.Branch.arm, pure, Option.some.injEq, Loop.Step.brk.injEq,
        Prod.mk.injEq] at hite
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      refine ⟨by simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds],
        ev, hite.1 ▸ hw, ?_⟩
      rw [Millipede.length_range_usize, Nat.min_comm, Nat.min_eq_left h_pre.1]
      simpa [show min pref.length k = k by omega] using hinv
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨_, -, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨_, -, hstep⟩
      simp only [pure, Option.some.injEq] at hstep
      cases hstep
  case loop_step.i =>
    exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, -, ev, hw, hinv⟩ := hinv
    refine ⟨ev, hw, ?_⟩
    rw [Millipede.length_range_usize, Nat.min_comm, Nat.min_eq_left h_pre.1] at hinv
    exact hinv

set_option mp.autoProve false in
private mp def emitRaw (raw : &(Arr UInt8 blockMax)) (k : usize) requires k ≤ blockMax
    ensures PureEvents events (raw.toList.take k) [] : Unit := do
  for i in 0...<min k blockMax
      invariant pref _ => PureEvents events (raw.toList.take (min pref.length k)) [] do
    let _ := putByte 1 raw[i].toUInt64

mp prove emitRaw by
  intro ctx _ w raw k
  have hp := Io.putByte_triple (sig := putByte.sig) ctx rfl rfl
  have hp_post : ∀ (fd b : UInt64) (w : World) (v : UInt64 × World),
      Effect.call ctx (.externC "mp_putbyte") putByte.sig [Data.toVal fd, Data.toVal b] w
        (fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))) = some v →
      fd = 1 ∧ b.toNat < 256 → ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [] :=
    fun fd b w v hx hpre => Triple.post_of_eq_some v (hp fd b w) (fun _ => hpre) hx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitRaw, emitRaw.Pre, emitRaw.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hp, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
    · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    simp only [Scalar.toNat_usize]
    omega
  case loop_entry.i =>
    exact ⟨trivial, [], by simp, by simpa using pureEvents_nil⟩
  case loop_step.i.else =>
    simp only [UInt8.toNat_toUInt64]
    exact UInt8.toNat_lt _
  case obligation.loop_step.i.else =>
    have hsp := Range.split_usize hsplit
    exfalso
    omega
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : k ≤ i
    · rw [if_pos (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨x_idx, hidx, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨r_call, hcall, hstep⟩
      have hbm : blockMax = 65536 := rfl
      simp only [Op.idx, dif_pos (by omega : i < 65536), pure, Option.some.injEq] at hidx
      rcases hidx with rfl
      simp only [pure, Option.some.injEq, Loop.Step.next.injEq, Prod.mk.injEq] at hstep
      obtain ⟨e, hew, hpe⟩ := hp_post 1 _ _ _ hcall ⟨rfl, UInt8.toNat_lt _⟩
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      have hlt' : pref.length < raw.toList.length := by
        simp [Vector.length_toList]
        omega
      have htake : raw.toList.take (min (pref.length + 1) k) =
          raw.toList.take (min pref.length k) ++ [raw[pref.length]] := by
        rw [show min (pref.length + 1) k = pref.length + 1 by omega,
          show min pref.length k = pref.length by omega,
          List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
          Vector.getElem_toList]
      refine ⟨by simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds],
        ev ++ [e], by simp [← hstep.1, hew, hw], ?_⟩
      · have hbu8 : (raw[i].toUInt64).toUInt8 = raw[i] :=
          UInt8.toNat_inj.mp (by simp)
        have hpi : raw[i] = raw[pref.length] := by simp [hsp.1]
        rw [hbu8, hpi] at hpe
        rw [List.length_append, List.length_singleton, htake]
        exact pureEvents_append hinv hpe
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : k ≤ i
    · rw [if_pos (by simp [hc])] at hite
      simp only [Millipede.Branch.arm, pure, Option.some.injEq, Loop.Step.brk.injEq,
        Prod.mk.injEq] at hite
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      refine ⟨by simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds],
        ev, hite.1 ▸ hw, ?_⟩
      rw [Millipede.length_range_usize, Nat.min_comm, Nat.min_eq_left h_pre.1]
      simpa [show min pref.length k = k by omega] using hinv
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨_, -, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨_, -, hstep⟩
      simp only [pure, Option.some.injEq] at hstep
      cases hstep
  case loop_step.i =>
    exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, -, ev, hw, hinv⟩ := hinv
    refine ⟨ev, hw, ?_⟩
    rw [Millipede.length_range_usize, Nat.min_comm, Nat.min_eq_left h_pre.1] at hinv
    exact hinv

open Std.WP in
private theorem finish_core_triple (ctx : Core.Ctx) (status : UInt64) (w : World)
    (hspec : finish.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish")
        finish.sig [Data.toVal status] w fun b : PUnit => (Data.toVal b, []))
      (finish.Pre status)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ finish.Post status v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : UInt64 => [Data.toVal x])
      hspec (fun _ _ _ => Subsingleton.elim _ _) status w)
    (fun hs => ⟨hs, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, finish.sig, Core.Sig.admitsArgs, Core.admitsArgList,
         Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

open Std.WP in
private theorem emitPacked_core_triple (ctx : Core.Ctx) (packed : Arr UInt8 packedMax) (k : usize)
    (w : World)
    (hspec : emitPacked.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitPacked")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitPacked")
        emitPacked.sig [Data.toVal packed, Data.toVal k] w fun b : PUnit => (Data.toVal b, []))
      (k ≤ packedMax ∧ k < 2 ^ 32)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ emitPacked.Post packed k v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 packedMax × usize =>
      [Data.toVal x.1, Data.toVal x.2])
      hspec (fun _ _ _ => Subsingleton.elim _ _) (packed, k) w)
    (fun ⟨hk1, hk2⟩ => ⟨by simpa [emitPacked.Pre] using ⟨hk1, hk2⟩, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, emitPacked.sig, Core.Sig.admitsArgs, Core.admitsArgList,
         Core.Ty.admitsPassed, Bool.and_true, Bool.true_and, Core.Ty.admits_scalar_iff,
         Core.Scalar.size, Millipede.Data.toVal_usize]
      exact ⟨k, rfl, Millipede.Effect.lt_pow_bits _ hk2⟩⟩)
    (fun _ h => h)

open Std.WP in
private theorem emitRaw_core_triple (ctx : Core.Ctx) (raw : Arr UInt8 blockMax) (k : usize)
    (w : World)
    (hspec : emitRaw.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitRaw")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitRaw")
        emitRaw.sig [Data.toVal raw, Data.toVal k] w fun b : PUnit => (Data.toVal b, []))
      (k ≤ blockMax ∧ k < 2 ^ 32)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ emitRaw.Post raw k v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 blockMax × usize =>
      [Data.toVal x.1, Data.toVal x.2])
      hspec (fun _ _ _ => Subsingleton.elim _ _) (raw, k) w)
    (fun ⟨hk1, hk2⟩ => ⟨by simpa [emitRaw.Pre] using ⟨hk1, hk2⟩, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, emitRaw.sig, Core.Sig.admitsArgs, Core.admitsArgList,
         Core.Ty.admitsPassed, Bool.and_true, Bool.true_and, Core.Ty.admits_scalar_iff,
         Core.Scalar.size, Millipede.Data.toVal_usize]
      exact ⟨k, rfl, Millipede.Effect.lt_pow_bits _ hk2⟩⟩)
    (fun _ h => h)

/-! ## The compressor -/

/-- The running invariant of `lz4c` before `exit`: no exit has occurred, `outputBytes` is the
frame header followed by valid length-prefixed compressed blocks whose raw blocks concatenate to
`inputBytes`, and `crc` equals `crcFold crcMask (inputBytes trace)`. -/
@[expose]
public def Lz4cRunning (crc : UInt64) (trace : List Event) : Prop :=
  NoExit trace ∧
  ∃ pairs : List (List UInt8 × List UInt8),
    pairs.flatMap Prod.fst = Io.StdioEvent.inputBytes trace ∧
    (∀ p ∈ pairs, Spec.ValidBlockPair p.1 p.2) ∧
    Io.StdioEvent.outputBytes trace =
      Spec.headerBytes ++ (pairs.map Prod.snd).flatMap Spec.frameBlock ∧
    crc = crcFold crcMask (Io.StdioEvent.inputBytes trace)

/-- **The prefix-closed property of `lz4c`'s traces.** No event follows `exit`; once `exit` has
occurred, `outputBytes` is a valid LZ4 frame encoding `inputBytes` and decoding back to
`inputBytes`; and every prefix extends to such a frame. -/
@[expose]
public def Lz4cTraceOk (trace : List Event) : Prop :=
  (∀ before e after, trace = before ++ e :: after → e.call.name = .syscall 60 → after = []) ∧
  (Trace.Eventually (Trace.Calls (.syscall 60)) trace →
    Spec.EncodesFrame (Io.StdioEvent.inputBytes trace) (Io.StdioEvent.outputBytes trace) ∧
      Spec.decodeFrame (Io.StdioEvent.outputBytes trace) =
        some (Io.StdioEvent.inputBytes trace)) ∧
  (∃ moreIn moreOut,
    Spec.EncodesFrame (Io.StdioEvent.inputBytes trace ++ moreIn)
      (Io.StdioEvent.outputBytes trace ++ moreOut) ∧
    Spec.decodeFrame (Io.StdioEvent.outputBytes trace ++ moreOut) =
      some (Io.StdioEvent.inputBytes trace ++ moreIn))

private theorem lz4cTraceOk_nil : Lz4cTraceOk [] := by
  refine ⟨fun before e after h _ => (by cases before <;> cases h),
    fun h => (by rcases h with ⟨_, he, -⟩; cases he), ?_⟩
  refine ⟨[], Spec.frameBytes [] [], ?_⟩
  have henc : Spec.EncodesFrame [] (Spec.frameBytes [] []) :=
    ⟨[], rfl, (fun _ h => by cases h), rfl⟩
  exact ⟨by simpa using henc, by simpa using Spec.decodeFrame_of_encodesFrame henc⟩

private theorem lz4cTraceOk_prefixClosed : Trace.PrefixClosed Lz4cTraceOk := by
  rintro trace trace' ⟨suf, rfl⟩ ⟨hnoAfter, hdone, hext⟩
  refine ⟨fun before e after heq hex => ?_, fun hev => ?_, ?_⟩
  · have := hnoAfter before e (after ++ suf) (by simp [heq]) hex
    simp_all
  · obtain ⟨e, hemem, hex⟩ := hev
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hemem
    have ha := hnoAfter before e (after ++ suf) (by simp) hex
    simp only [List.append_eq_nil_iff] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simpa using hdone ⟨e, by simp, hex⟩
  · obtain ⟨moreIn, moreOut, henc, hdec⟩ := hext
    exact ⟨Io.StdioEvent.inputBytes suf ++ moreIn, Io.StdioEvent.outputBytes suf ++ moreOut,
      by simpa [List.append_assoc] using henc, by simpa [List.append_assoc] using hdec⟩

private theorem lz4cTraceOk_of_running {crc : UInt64} {trace : List Event}
    (hr : Lz4cRunning crc trace) : Lz4cTraceOk trace := by
  obtain ⟨hno, pairs, hfst, hpairs, hout, _⟩ := hr
  refine ⟨fun before e after heq hex =>
      absurd hex (hno e (by rw [heq]; simp)),
    fun ⟨e, he, hex⟩ => absurd hex (hno e he), ?_⟩
  refine ⟨[], Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace)), ?_⟩
  have hstream : Io.StdioEvent.outputBytes trace ++
      Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace)) =
      Spec.frameBytes (pairs.map Prod.snd) (Io.StdioEvent.inputBytes trace) := by
    rw [hout, Spec.frameBytes, List.append_assoc]
  have henc : Spec.EncodesFrame (Io.StdioEvent.inputBytes trace)
      (Io.StdioEvent.outputBytes trace ++
        Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace))) :=
    ⟨pairs, hfst, hpairs, hstream⟩
  exact ⟨by simpa using henc, by simpa using Spec.decodeFrame_of_encodesFrame henc⟩

/-- The trace invariant of `lz4c` over `Lz4Root.model`. -/
@[expose]
public def Lz4cStateOk (m : Lz4Model) (trace : List Event) : Prop :=
  if m.done then Lz4cTraceOk trace else Lz4cRunning m.crc trace

private theorem lz4cTraceOk_of_running_trailer {crc : UInt64}
    {trace evTrailer evFin : List Event}
    (hr : Lz4cRunning crc trace)
    (htr : PureEvents evTrailer (Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace))) [])
    (hfin : ExitEventsStatus exitOk evFin [] []) :
    Lz4cTraceOk (trace ++ evTrailer ++ evFin) := by
  obtain ⟨hno, pairs, hfst, hpairs, hout, _⟩ := hr
  have hnoTr : NoExit evTrailer := htr.1
  have hnoPre : NoExit (trace ++ evTrailer) := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact hno e he
    · exact hnoTr e he
  obtain ⟨hfin_ex, -, hfin_out, hfin_in⟩ := hfin
  have hin : Io.StdioEvent.inputBytes (trace ++ evTrailer ++ evFin) =
      Io.StdioEvent.inputBytes trace := by
    simp [Io.StdioEvent.inputBytes_append, htr.2.2, hfin_in]
  have hout' : Io.StdioEvent.outputBytes (trace ++ evTrailer ++ evFin) =
      Io.StdioEvent.outputBytes trace ++
        Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace)) := by
    simp [Io.StdioEvent.outputBytes_append, htr.2.1, hfin_out]
  have henc : Spec.EncodesFrame (Io.StdioEvent.inputBytes (trace ++ evTrailer ++ evFin))
      (Io.StdioEvent.outputBytes (trace ++ evTrailer ++ evFin)) := by
    rw [hin, hout', hout, List.append_assoc]
    exact ⟨pairs, hfst, hpairs, by simp [Spec.frameBytes]⟩
  have hdec := Spec.decodeFrame_of_encodesFrame henc
  refine ⟨fun before e after heq hex => ?_, fun _ => ⟨henc, hdec⟩,
    [], [], by simpa using henc, by simpa using hdec⟩
  rcases List.append_eq_append_iff.mp heq with ⟨evBefore, rfl, hfin_eq⟩ | ⟨evAfter, hpre_eq, hfin_eq⟩
  · exact hfin_ex evBefore e after hfin_eq hex
  · rcases evAfter with _ | ⟨x, xs⟩
    · exact hfin_ex [] e after (by simpa using hfin_eq.symm) hex
    · simp only [List.cons_append, List.cons.injEq] at hfin_eq
      rcases hfin_eq with ⟨rfl, _⟩
      exact absurd hex (hnoPre e (by rw [hpre_eq]; simp))

set_option mp.autoProve false in
public mp def compressInit (r : &mut Lz4Root)
    ensures Lz4cStateOk r'.model events : Unit := do
  r.crc := crcMask
  r.done := false
  let k := putHeader (&mut r.packed)
  emitPacked (&r.packed) k

mp prove compressInit by
  intro ctx hm w
  have hep := emitPacked_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitPacked"
      emitPacked.coreSpec (by simp [compressInit.specs]))
  mp_vcgen [hep]
  · exact trivial
  · obtain ⟨hk, htake⟩ := ‹putHeader.Post _ _ _›
    rename_i k_val _
    have hk_le : k_val ≤ packedMax := by rw [hk]; decide
    have hk_u32 : k_val < 2 ^ 32 := by rw [hk]; decide
    exact ⟨hk_le, hk_u32⟩
  · obtain ⟨hk, htake⟩ := ‹putHeader.Post _ _ _›
    obtain ⟨ev, hev, hpe⟩ := ‹∃ ev, _ ∧ emitPacked.Post _ _ _ _ _ _›
    refine ⟨ev, hev, ?_⟩
    unfold emitPacked.Post at hpe
    rw [hk, htake] at hpe
    unfold compressInit.Post
    simp only [Lz4cStateOk, Lz4Root.model, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hpe.1, [], hpe.2.2.symm, (fun _ h => by cases h), by simpa using hpe.2.1,
      by simp [hpe.2.2, crcMask, crcFold]⟩

set_option mp.autoProve false in
private mp def readRawBlock (raw : &mut (Arr UInt8 blockMax)) (ended : &mut Bool)
    requires ended = false
    ensures result ≤ blockMax ∧ (ended' = true ∨ result = blockMax) ∧
      PureEvents events [] (raw'.toList.take result) : usize := do
  let mut len : usize := 0
  for i in 0...<blockMax invariant pref suff =>
      (ended' = false → len' = pref.length) ∧ (suff ≠ [] → ended' = false) ∧
      len' ≤ blockMax ∧ PureEvents events [] (raw'.toList.take len') do
    let c := getByte 0
    if c >= endOfInput then
      ended := true
      break
    raw[i] := c.toUInt8
    len := i + 1
  return len

mp prove readRawBlock by
  intro ctx _ w raw ended
  have hget := Io.getByte_triple (sig := getByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [readRawBlock, readRawBlock.Pre, readRawBlock.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hget, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
    · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    simp only [Scalar.toNat_usize]
    omega
  case loop_entry.i =>
    refine ⟨?_, ⟨fun _ => rfl, fun _ => h_pre, by omega⟩, [], by simp,
      by simpa using pureEvents_nil⟩
    simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
  case loop_step.i =>
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h_then
    obtain ⟨htracks, ⟨-, -, hle⟩, ev, hw, hpe⟩ := hinv
    obtain ⟨e, hew, hres⟩ :=
      ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨hlt, _⟩ | ⟨_, hpe'⟩
    · exfalso
      have : (‹UInt64›).toNat < 256 := hlt
      omega
    · refine ⟨by simpa [Guard.Tracks.holds, Guard.Admits.holds] using htracks,
        ⟨fun h => Bool.noConfusion h, fun hne => False.elim (hne rfl), hle⟩,
        ev ++ [e], by simp [hew, hw], ?_⟩
      · simpa using pureEvents_append hpe hpe'
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h_else
    obtain ⟨-, ⟨hlen, hsuff, -⟩, ev, hw, hpe⟩ := hinv
    have hend : _ := hsuff (by simp)
    have hlenEq : _ := hlen hend
    obtain ⟨e, hew, hres⟩ :=
      ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨hlt, hpe'⟩ | ⟨hge, _⟩
    · refine ⟨?_, ⟨fun _ => by simp [hsp.1], fun _ => hend, by omega⟩,
        ev ++ [e], by simp [hew, hw], ?_⟩
      · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
      · have hpi : i < blockMax := by omega
        have htake (v : Arr UInt8 blockMax) :
            (v.set i (‹UInt64›).toUInt8).toList.take (i + 1) =
              v.toList.take i ++ [(‹UInt64›).toUInt8] := by
          have hlen1 : ((v.set i (‹UInt64›).toUInt8).toList.take (i + 1)).length = i + 1 := by
            simp; omega
          have hlen2 : (v.toList.take i ++ [(‹UInt64›).toUInt8]).length = i + 1 := by
            simp; omega
          apply List.ext_getElem (hlen1.trans hlen2.symm)
          intro j hj1 hj2
          rw [List.getElem_take]
          simp only [Vector.toList_set]
          by_cases hji : j = i
          · subst hji
            rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
            simp
          · have hj_lt : j < i := by
              have : j < i + 1 := by simpa [hlen1] using hj1
              omega
            have hj_len : j < v.toList.length := by simp; omega
            rw [List.getElem_set_ne (Ne.symm hji), List.getElem_append_left (by simp; omega),
              List.getElem_take]
        rw [htake]
        simpa [hlenEq, hsp.1] using pureEvents_append hpe hpe'
    · exact absurd (UInt64.le_iff_toNat_le.mp hge) h_else
  case loop_exit.i =>
    obtain ⟨-, ⟨hlen, -, hle⟩, ev, hw, hpe⟩ := hinv
    refine ⟨ev, hw, hle, ?_, hpe⟩
    by_cases he : (‹Bool›) = true
    · exact Or.inl he
    · have hf : (‹Bool›) = false := Bool.eq_false_iff.mpr he
      exact Or.inr (by simpa [Millipede.length_range_usize] using hlen hf)
  all_goals first
    | (obtain ⟨_, _⟩ := Range.split_usize hsplit
       try simp only [Scalar.toNat_usize, Scalar.bound, sizeMax_eq, decide_eq_true_eq,
         UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
       exfalso
       omega)
    | (try simp only [Guard.Tracks.holds, Guard.Admits.holds, Scalar.bound, sizeMax_eq,
         decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *
       omega)

open Std.WP in
private theorem readRawBlock_core_triple (ctx : Core.Ctx) (raw : Arr UInt8 blockMax)
    (ended : Bool) (w : World)
    (hspec : readRawBlock.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readRawBlock")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readRawBlock")
        readRawBlock.sig [Data.toVal raw, Data.toVal ended] w
        fun b : usize × Arr UInt8 blockMax × Bool =>
          (Data.toVal b.1, [Data.toVal b.2.1, Data.toVal b.2.2]))
      (ended = false)
      (fun v => ∃ ev, v.2 = w ++ ev ∧
        readRawBlock.Post raw ended v.1.1 v.1.2.1 v.1.2.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 blockMax × Bool =>
      [Data.toVal x.1, Data.toVal x.2])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
      (raw, ended) w)
    (fun h => ⟨by simpa [readRawBlock.Pre] using h, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, readRawBlock.sig, Core.Sig.admitsArgs,
         Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

open Std.WP in
private theorem tryPackBlock_triple (raw : Arr UInt8 blockMax)
    (len : usize) (hashes : Arr UInt64 hashCount) (packed : Arr UInt8 packedMax)
    (crc : UInt64) :
    Std.WP.Triple (tryPackBlock raw len hashes packed crc)
      (len ≤ blockMax ∧ len < 2 ^ 32)
      (fun v => tryPackBlock.Post raw len hashes packed crc v.1 v.2.1 v.2.2.1 v.2.2.2)
      Lean.Order.bot := by
  exact Millipede.Effect.triple_weaken
    (tryPackBlock.spec raw len hashes packed crc)
    (fun ⟨h1, h2⟩ => by simpa [tryPackBlock.Pre] using ⟨h1, h2⟩)
    (fun _ h => h)

private theorem lz4cRunning_step_block {r : Lz4Root} {trace : List Event}
    {len : Nat} {raw' : Arr UInt8 blockMax} {ended : Bool}
    {w : World} {evRead b evBlock : List Event} {rMid : Lz4Root} {ctxWidth : Core.Width}
    (hr : Lz4cRunning r.crc trace)
    (hdone : r.done = false)
    (hread : readRawBlock.Post r.raw false len raw' ended w evRead ctxWidth)
    (hblock :
      (len = 0 ∧ evBlock = [] ∧ rMid = ⟨raw', r.packed, r.hashes, r.crc, r.field, r.done⟩) ∨
      (0 < len ∧ ∃ k hashes' packed' crc',
        tryPackBlock.Post raw' len r.hashes r.packed r.crc k hashes' packed' crc' ∧
        emitPacked.Post packed' k PUnit.unit b evBlock ctxWidth ∧
        rMid = ⟨raw', packed', hashes', crc', r.field, r.done⟩)) :
    Lz4cRunning rMid.crc (trace ++ evRead ++ evBlock) ∧ rMid.done = false := by
  obtain ⟨hno, pairs, hfst, hpairs, hout, hcrc⟩ := hr
  obtain ⟨hlen_le, _, hpe_read⟩ := hread
  rcases hblock with ⟨rfl, rfl, rfl⟩ | ⟨hlen_pos, k, hashes', packed', crc', hpack, hemit, rfl⟩
  · have hno' : NoExit (trace ++ evRead ++ []) := fun e he => by
      simp only [List.append_nil, List.mem_append] at he
      rcases he with he | he
      · exact hno e he
      · exact hpe_read.1 e he
    refine ⟨⟨hno', pairs, ?_, hpairs, ?_, ?_⟩, hdone⟩
    · simp [Io.StdioEvent.inputBytes_append, hpe_read.2.2, hfst]
    · simp [Io.StdioEvent.outputBytes_append, hpe_read.2.1, hout]
    · simp [Io.StdioEvent.inputBytes_append, hpe_read.2.2, hcrc]
  · obtain ⟨hcrc', _, hk_le, hframe, henc⟩ := hpack
    obtain ⟨hno_emit, hout_emit, hin_emit⟩ := hemit
    have hno' : NoExit (trace ++ evRead ++ evBlock) := fun e he => by
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact hno e he
      · exact hpe_read.1 e he
      · exact hno_emit e he
    let rawSlice := raw'.toList.take len
    let packedSlice := (packed'.toList.drop fieldSize).take (k - fieldSize)
    have hvalid : Spec.ValidBlockPair rawSlice packedSlice :=
      ⟨by simp only [rawSlice, List.length_take, Vector.length_toList, blockMax]; omega,
       by simp only [rawSlice, List.length_take, Vector.length_toList, blockMax]; omega,
       by simp only [packedSlice, List.length_take, List.length_drop, Vector.length_toList,
            fieldSize]; omega,
       by simp only [packedSlice, List.length_take, List.length_drop, Vector.length_toList,
            fieldSize, packedMax]; omega,
       henc⟩
    refine ⟨⟨hno', pairs ++ [(rawSlice, packedSlice)], ?_, ?_, ?_, ?_⟩, hdone⟩
    · simp [Io.StdioEvent.inputBytes_append, hpe_read.2.2, hin_emit, hfst, rawSlice]
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hpairs p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        exact hvalid
    · simp only [Io.StdioEvent.outputBytes_append, hpe_read.2.1, hout_emit, hout, hframe,
        List.nil_append, List.append_nil, List.map_append, List.map_cons, List.map_nil,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
        packedSlice, fieldSize]
    · rw [Io.StdioEvent.inputBytes_append, Io.StdioEvent.inputBytes_append, hpe_read.2.2,
        hin_emit, List.append_nil, Spec.crcFold_append, ← hcrc]
      exact UInt64.toNat_inj.mp (by simpa [rawSlice] using hcrc')

set_option mp.autoProve false in
private mp def compressBlock (r : &mut Lz4Root)
    requires r.done = false
    ensures r'.done = r.done ∧
      (Lz4cRunning r.crc trace → Lz4cRunning r'.crc (trace ++ events)) : Bool := do
  let mut ended := false
  let len := readRawBlock (&mut r.raw) (&mut ended)
  if len > 0 then
    let k := tryPackBlock (&r.raw) len (&mut r.hashes) (&mut r.packed) (&mut r.crc)
    emitPacked (&r.packed) k
  return ended

mp prove compressBlock by
  intro ctx hm w
  have hread := readRawBlock_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readRawBlock"
      readRawBlock.coreSpec (by simp [compressBlock.specs]))
  have hemit := emitPacked_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitPacked"
      emitPacked.coreSpec (by simp [compressBlock.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hpack := fun (raw : Arr UInt8 blockMax) (len : usize) (hashes : Arr UInt64 hashCount)
      (packed : Arr UInt8 packedMax) (crc : UInt64) =>
    Millipede.Effect.triple_weaken (tryPackBlock.spec raw len hashes packed crc)
      (fun (h : len ≤ blockMax ∧ len < 2 ^ 32) => by simpa [tryPackBlock.Pre] using h)
      (fun _ h => h)
  mp_vcgen [hread, hemit, Spec.bind_ite, hjoin, hpack]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
      List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try exact ⟨_, rfl⟩
  all_goals try exact ⟨_, ‹_ = _ ++ _›⟩
  all_goals try (
    simp only [readRawBlock.Post, tryPackBlock.Pre, tryPackBlock.Post] at *
    omega)
  all_goals try decide
  · subst_vars
    have hread_p := ‹readRawBlock.Post r.raw false _ _ _ w _ ctx.width›
    have hif := ‹(if decide (0 < _) = true then _ else _) = some _›
    split at hif
    · rename_i hpos
      dsimp only [Millipede.Branch.arm] at hif
      rcases Option.bind_eq_some_iff.mp hif with ⟨r1, hr1, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨r2, hr2, hpure⟩
      try simp only [pure, Option.some.injEq, Prod.mk.injEq] at hpure
      have hpack_post := Triple.post_of_eq_some r1 (hpack _ _ r.hashes r.packed r.crc)
        (fun _ => ⟨hread_p.1, Nat.lt_of_le_of_lt hread_p.1 (by decide)⟩) hr1
      have hlen_le : r1.1 ≤ 66064 := hpack_post.2.2.1
      have hemit_post := Triple.post_of_eq_some r2 (hemit r1.2.2.1 r1.1 _)
        (fun _ => ⟨hlen_le, by omega⟩) hr2
      obtain ⟨ev_e, hev_e, hpe_e⟩ := hemit_post
      have hev_eq := List.append_cancel_left (hev_e.symm.trans hpure.1)
      rw [← hev_eq] at hpure ⊢
      have hdone_eq : _ = r.done := congrArg (fun p => p.2.done) hpure.2.symm
      refine ⟨_, by (try simp only [List.append_assoc]); rfl, hdone_eq, fun hpre => ?_⟩
      have hmid := (lz4cRunning_step_block hpre h_pre hread_p
        (Or.inr ⟨of_decide_eq_true hpos, r1.1, r1.2.1, r1.2.2.1, r1.2.2.2,
          hpack_post, hpe_e, congrArg Prod.snd hpure.2.symm⟩)).1
      try simp only [List.append_assoc] at hmid
      exact hmid
    · rename_i hneg
      try simp only [Millipede.Branch.arm, pure, Option.some.injEq, Prod.mk.injEq] at hif
      have hx3_nil := List.append_right_eq_self.mp hif.1.symm
      have hdone_eq : _ = r.done := congrArg (fun p => p.2.done) hif.2.symm
      refine ⟨_, by rw [hx3_nil]; try simp only [List.append_assoc]; rfl, hdone_eq, fun hpre => ?_⟩
      have hmid := (lz4cRunning_step_block (b := []) hpre h_pre hread_p
        (Or.inl ⟨by (try simp only [decide_eq_true_eq] at hneg); omega,
          hx3_nil, congrArg Prod.snd hif.2.symm⟩)).1
      rw [hx3_nil] at hmid
      try simp only [List.append_assoc] at hmid ⊢
      exact hmid

private theorem lz4cTraceOk_of_trailer_step {r : Lz4Root} {packed' : Arr UInt8 packedMax}
    {t : Nat} {trace ev1 ev2 : List Event} {ctxWidth : Core.Width}
    (hpre : Lz4cRunning r.crc trace)
    (htr : putTrailer.Post r.packed r.crc t packed')
    (hemit : emitPacked.Post packed' t PUnit.unit trace ev1 ctxWidth)
    (hfin : finish.Post 0 PUnit.unit (trace ++ ev1) ev2 ctxWidth) :
    Lz4cTraceOk (trace ++ (ev1 ++ ev2)) := by
  obtain ⟨ht_len, ht_bytes⟩ := htr
  have hcrc : r.crc = crcFold crcMask (Io.StdioEvent.inputBytes trace) := by
    obtain ⟨-, _, -, -, -, hcrc⟩ := hpre
    exact hcrc
  rw [← ht_len, hcrc, ← Spec.crc32] at ht_bytes
  simp only [emitPacked.Post] at hemit
  simp only [finish.Post] at hfin
  rw [ht_bytes] at hemit
  have hres := lz4cTraceOk_of_running_trailer hpre hemit hfin
  try simp only [List.append_assoc] at hres
  exact hres

set_option mp.autoProve false in
private mp def compressFinish (r : &mut Lz4Root)
    ensures r'.done = true ∧
      (Lz4cRunning r.crc trace → Lz4cTraceOk (trace ++ events)) : Unit := do
  let t := putTrailer (&mut r.packed) r.crc
  emitPacked (&r.packed) t
  r.done := true
  finish 0

mp prove compressFinish by
  intro ctx hm w
  have hemit := emitPacked_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitPacked"
      emitPacked.coreSpec (by simp [compressFinish.specs]))
  have hfin := finish_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish"
      finish.coreSpec (by simp [compressFinish.specs]))
  mp_vcgen [hemit, hfin]
  · exact trivial
  · obtain ⟨ht_len, _⟩ := ‹putTrailer.Post r.packed r.crc _ _›
    rw [ht_len]
    decide
  · simp [finish.Pre]
  · obtain ⟨ev1, rfl, hemit_tr⟩ := ‹∃ ev, _ ∧ emitPacked.Post _ _ _ _ _ _›
    obtain ⟨ev2, rfl, hfin_p⟩ := ‹∃ ev, _ ∧ finish.Post _ _ _ _ _›
    exact ⟨ev1 ++ ev2, by simp only [List.append_assoc], rfl, fun hpre =>
      lz4cTraceOk_of_trailer_step hpre ‹putTrailer.Post r.packed r.crc _ _› hemit_tr hfin_p⟩

open Std.WP in
private theorem compressBlock_core_triple (ctx : Core.Ctx) (r : Lz4Root) (w : World)
    (hspec : compressBlock.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressBlock")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressBlock")
        compressBlock.sig [Data.toVal r] w fun b : Bool × Lz4Root => (Data.toVal b.1, [Data.toVal b.2]))
      (r.done = false)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ compressBlock.Post r v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Lz4Root => [Data.toVal x])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 h.2)
      r w)
    (fun hd => ⟨by simpa [compressBlock.Pre] using hd, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, compressBlock.sig, Core.Sig.admitsArgs,
         Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

open Std.WP in
private theorem compressFinish_core_triple (ctx : Core.Ctx) (r : Lz4Root) (w : World)
    (hspec : compressFinish.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressFinish")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressFinish")
        compressFinish.sig [Data.toVal r] w fun b : PUnit × Lz4Root => (Data.toVal b.1, [Data.toVal b.2]))
      True
      (fun v => ∃ ev, v.2 = w ++ ev ∧ compressFinish.Post r v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Lz4Root => [Data.toVal x])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) h.2)
      r w)
    (fun _ => ⟨trivial, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, compressFinish.sig, Core.Sig.admitsArgs,
         Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

set_option mp.autoProve false in
public mp def compressStep (r : &mut Lz4Root)
    ensures Lz4cStateOk r.model trace → Lz4cStateOk r'.model (trace ++ events) : Unit := do
  if r.done then return
  let ended := compressBlock (&mut r)
  if ended then
    compressFinish (&mut r)

mp prove compressStep by
  intro ctx hm w
  have hblk := compressBlock_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressBlock"
      compressBlock.coreSpec (by simp [compressStep.specs]))
  have hfin := compressFinish_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressFinish"
      compressFinish.coreSpec (by simp [compressStep.specs]))
  mp_vcgen [hblk, hfin]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  · exact ⟨[], by simp, fun h => by simpa using h⟩
  · exact Bool.eq_false_iff.mpr ‹¬r.done = true›
  · -- ended = true
    subst_vars
    refine ⟨_, by (try simp only [List.append_assoc]); rfl, fun hpre => ?_⟩
    have hnot : ¬r.done = true := ‹¬r.done = true›
    dsimp only [Lz4cStateOk, Lz4Root.model] at hpre ⊢
    rw [if_neg hnot] at hpre
    have hblk_p := ‹compressBlock.Post r true _ w _ ctx.width›
    have hfin_p := ‹compressFinish.Post _ PUnit.unit _ _ _ ctx.width›
    rw [if_pos hfin_p.1]
    have hres := hfin_p.2 (hblk_p.2 hpre)
    try simp only [List.append_assoc] at hres
    exact hres
  · -- ended = false
    subst_vars
    refine ⟨_, rfl, fun hpre => ?_⟩
    have hnot : ¬r.done = true := ‹¬r.done = true›
    dsimp only [Lz4cStateOk, Lz4Root.model] at hpre ⊢
    rw [if_neg hnot] at hpre
    have hblk_p := ‹compressBlock.Post r false _ w _ ctx.width›
    rw [if_neg (by rw [hblk_p.1]; exact hnot)]
    exact hblk_p.2 hpre

mp program lz4c units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Crc32,
  Millipede.Examples.Lz4.Lz4Decode, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Lz4.Lz4Frame]
  (root : Lz4Root) init compressInit step compressStep
  trace (fun r t => Lz4cStateOk r.model t)
  invariant fun _ => True

/-- The `lz4c` trace invariant obligations. -/
public theorem lz4c_traceObligations : lz4c.TraceObligations where
  establishes _ _ _ _ _ _ post := post
  preserves _ _ _ _ _ inv _ _ post := post inv
  enables _ _ _ := trivial

open Link Sim in
/-- Where the headline theorem holds of `lz4c`, every prefix of the compiled program's trace
satisfies `Lz4cTraceOk`. -/
public theorem lz4c_encodes {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) lz4c)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning lz4c specs)
    (contracts : specs.contracts lz4c.init = compressInit.coreSpec.contract ∧
      specs.contracts lz4c.step = compressStep.coreSpec.contract)
    (meets : OracleMeets oracle lz4c.Assumed)
    (starts : Reactor.start toolchain.width lz4c = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → Lz4cTraceOk trace :=
  Io.Reactor.prefixInvariant
    (init := ⟨compressInit.Pre, compressInit.Post⟩)
    (step := ⟨compressStep.Pre, compressStep.Post⟩)
    holds obligations contracts meets starts
    lz4c_traceObligations
    ⟨lz4cTraceOk_prefixClosed, lz4cTraceOk_nil, fun r t h => by
      dsimp only [lz4c.TraceInvariant] at h
      unfold Lz4cStateOk at h
      split at h
      · exact h
      · exact lz4cTraceOk_of_running h⟩

/-! ## Decompressor (`lz4d`) -/

private theorem decodeBlocks_append_block {compBlocks comp out acc : List UInt8}
    (hdb : ∀ t, Spec.decodeBlocks (compBlocks ++ t) [] = Spec.decodeBlocks t acc)
    (hpos : 0 < comp.length) (hle : comp.length ≤ packedMax)
    (hdec : Spec.decompress comp blockMax = some out) :
    ∀ t, Spec.decodeBlocks ((compBlocks ++ (Spec.le32 comp.length ++ comp)) ++ t) [] =
      Spec.decodeBlocks t (acc ++ out) := by
  intro t
  rw [List.append_assoc, List.append_assoc, hdb]
  conv => lhs; unfold Spec.decodeBlocks
  have hlt_range : comp.length < fieldRange := by
    have : packedMax < fieldRange := by decide
    omega
  have hlen4 : (Spec.le32 comp.length).length = fieldSize := Spec.le32_length _
  have hne4 : ¬ (Spec.le32 comp.length ++ (comp ++ t)).length < fieldSize := by
    simp [List.length_append, hlen4]
  have htake : (Spec.le32 comp.length ++ (comp ++ t)).take fieldSize = Spec.le32 comp.length :=
    List.take_left' hlen4
  have hdrop : (Spec.le32 comp.length ++ (comp ++ t)).drop fieldSize = comp ++ t :=
    List.drop_left' hlen4
  have hne0 : (decodeLE (Spec.le32 comp.length) == 0) = false := by
    rw [Spec.decodeLE_le32 hlt_range]
    simp [show comp.length ≠ 0 by omega]
  have htake_c : (comp ++ t).take comp.length = comp := List.take_left' rfl
  have hdrop_c : (comp ++ t).drop comp.length = t := List.drop_left' rfl
  have hne_nil : comp ≠ [] := by
    intro h
    simp [h] at hpos
  rw [dif_neg hne4]
  simp [List.length_append, htake, hdrop, Spec.decodeLE_le32 hlt_range, hle,
    htake_c, hdrop_c, hdec, hne_nil]

private theorem decodeBlocks_trailer {compBlocks tr acc : List UInt8}
    (hdb : ∀ t, Spec.decodeBlocks (compBlocks ++ t) [] = Spec.decodeBlocks t acc)
    (htr : tr = Spec.le32 (Spec.crc32 acc)) :
    Spec.decodeBlocks (compBlocks ++ (Spec.le32 0 ++ tr)) [] = some acc := by
  rw [hdb]
  unfold Spec.decodeBlocks
  have hlen0 : (Spec.le32 0).length = fieldSize := Spec.le32_length 0
  have hlen_tr : tr.length = fieldSize := by rw [htr]; exact Spec.le32_length _
  have hlt_crc : Spec.crc32 acc < fieldRange := by
    unfold Spec.crc32
    exact Nat.mod_lt _ (by decide)
  have hne4 : ¬ (Spec.le32 0 ++ tr).length < fieldSize := by simp [List.length_append, hlen0]
  have htake : (Spec.le32 0 ++ tr).take fieldSize = Spec.le32 0 := List.take_left' hlen0
  have hdrop : (Spec.le32 0 ++ tr).drop fieldSize = tr := List.drop_left' hlen0
  rw [dif_neg hne4, htake, hdrop]
  simp [Spec.decodeLE_le32 (by decide : 0 < fieldRange), htr, Spec.decodeLE_le32 hlt_crc,
    Spec.le32_length]

/-- Running invariant of `lz4d` between steps: no exit has occurred, the input read so far
consists of the LZ4 frame header followed by complete decoded blocks `compBlocks`, and `crc`
matches `crcFold crcMask` of the output written so far. -/
public def Lz4dRunning (crc : UInt64) (trace : List Event) : Prop :=
  NoExit trace ∧
  ∃ compBlocks : List UInt8,
    Io.StdioEvent.inputBytes trace = Spec.headerBytes ++ compBlocks ∧
    (∀ tail : List UInt8,
      Spec.decodeBlocks (compBlocks ++ tail) [] =
        Spec.decodeBlocks tail (Io.StdioEvent.outputBytes trace)) ∧
    crc = crcFold crcMask (Io.StdioEvent.outputBytes trace)

/-- Headline trace property of `lz4d`: at most one exit syscall at the end; if it exits with
`exitOk`, `Spec.decodeFrame` on the input bytes yields `some` of the output bytes; and any exit
status is one of `exitOk`, `exitMalformed`, or `exitBadCrc`. -/
public def Lz4dTraceOk (trace : List Event) : Prop :=
  (∀ before e after, trace = before ++ e :: after → e.call.name = .syscall 60 → after = []) ∧
  (∀ w r, ExitEventsStatus exitOk trace w r → Spec.decodeFrame r = some w) ∧
  (∀ status w r, ExitEventsStatus status trace w r →
    status = exitOk ∨ status = exitMalformed ∨ status = exitBadCrc)

/-- The trace invariant of `lz4d` over `Lz4Root.model`. -/
@[expose]
public def Lz4dStateOk (m : Lz4Model) (trace : List Event) : Prop :=
  if m.done then Lz4dTraceOk trace else Lz4dRunning m.crc trace

private theorem lz4dTraceOk_of_running {crc : UInt64} {trace : List Event}
    (hr : Lz4dRunning crc trace) : Lz4dTraceOk trace := by
  refine ⟨fun before e after heq hex => absurd hex (hr.1 e (by rw [heq]; simp)), ?_, ?_⟩
  · intro w r hex
    obtain ⟨_, ⟨e, hmem, hname, hev⟩, _⟩ := hex
    exact absurd hname (hr.1 e hmem)
  · intro status w r hex
    obtain ⟨_, ⟨e, hmem, hname, hev⟩, _⟩ := hex
    exact absurd hname (hr.1 e hmem)

private theorem lz4dTraceOk_nil : Lz4dTraceOk [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro before _ _ heq _
    cases before <;> cases heq
  · intro _ _ hex
    obtain ⟨_, ⟨e, hmem, _⟩, _⟩ := hex
    cases hmem
  · intro _ _ _ hex
    obtain ⟨_, ⟨e, hmem, _⟩, _⟩ := hex
    cases hmem

private theorem lz4dTraceOk_prefixClosed : Trace.PrefixClosed Lz4dTraceOk := by
  rintro _ _ ⟨t2, rfl⟩ h
  refine ⟨?_, ?_, ?_⟩
  · intro before e after heq hex
    have hfull : (before ++ e :: after) ++ t2 = before ++ e :: (after ++ t2) := by
      simp only [List.append_assoc, List.cons_append]
    rw [← heq] at hfull
    have hemp := h.1 before e (after ++ t2) hfull hex
    exact (List.append_eq_nil_iff.mp hemp).1
  · intro w r hex
    have h1 := hex
    obtain ⟨_, ⟨e, hmem, hname, _⟩, _⟩ := h1
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hmem
    have hfull : (before ++ e :: after) ++ t2 = before ++ e :: (after ++ t2) := by
      simp only [List.append_assoc, List.cons_append]
    have hemp := h.1 before e (after ++ t2) hfull hname
    have ht2 : t2 = [] := (List.append_eq_nil_iff.mp hemp).2
    subst ht2
    exact h.2.1 w r (by simpa using hex)
  · intro status w r hex
    have h1 := hex
    obtain ⟨_, ⟨e, hmem, hname, _⟩, _⟩ := h1
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hmem
    have hfull : (before ++ e :: after) ++ t2 = before ++ e :: (after ++ t2) := by
      simp only [List.append_assoc, List.cons_append]
    have hemp := h.1 before e (after ++ t2) hfull hname
    have ht2 : t2 = [] := (List.append_eq_nil_iff.mp hemp).2
    subst ht2
    exact h.2.2 status w r (by simpa using hex)

private theorem lz4dTraceOk_of_exit {pre evFin : List Event} {status : UInt64}
    (hno : NoExit pre)
    (hfin : ExitEventsStatus status evFin [] [])
    (hstat : status = exitOk ∨ status = exitMalformed ∨ status = exitBadCrc)
    (hdec : status = exitOk →
      Spec.decodeFrame (Io.StdioEvent.inputBytes (pre ++ evFin)) =
        some (Io.StdioEvent.outputBytes (pre ++ evFin))) :
    Lz4dTraceOk (pre ++ evFin) := by
  obtain ⟨hfin_ex, ⟨e0, he0_mem, he0_name, he0_ev⟩, hfin_out, hfin_in⟩ := hfin
  have huniq : ∀ before e after, pre ++ evFin = before ++ e :: after →
      e.call.name = .syscall 60 → after = [] := by
    intro before e after heq hex
    rcases List.append_eq_append_iff.mp heq with ⟨evBefore, rfl, hfin_eq⟩ | ⟨evAfter, hpre_eq, hfin_eq⟩
    · exact hfin_ex evBefore e after hfin_eq hex
    · rcases evAfter with _ | ⟨x, xs⟩
      · exact hfin_ex [] e after (by simpa using hfin_eq.symm) hex
      · simp only [List.cons_append, List.cons.injEq] at hfin_eq
        rcases hfin_eq with ⟨rfl, _⟩
        exact absurd hex (hno e (by rw [hpre_eq]; simp))
  have hsame : ∀ s w r, ExitEventsStatus s (pre ++ evFin) w r →
      s = status ∧ w = Io.StdioEvent.outputBytes (pre ++ evFin) ∧
        r = Io.StdioEvent.inputBytes (pre ++ evFin) := by
    intro s w r hex
    obtain ⟨_, ⟨e1, he1_mem, he1_name, he1_ev⟩, he1_out, he1_in⟩ := hex
    have he1_evfin : e1 ∈ evFin := by
      rcases List.mem_append.mp he1_mem with h1 | h1
      · exact absurd he1_name (hno e1 h1)
      · exact h1
    obtain ⟨b0, a0, rfl⟩ := List.mem_iff_append.mp he0_mem
    obtain ⟨b1, a1, he1_eq⟩ := List.mem_iff_append.mp he1_evfin
    have ha0 : a0 = [] := hfin_ex b0 e0 a0 rfl he0_name
    have ha1 : a1 = [] := hfin_ex b1 e1 a1 he1_eq he1_name
    subst ha0 ha1
    have hlast : e0 = e1 := by
      have := congrArg List.getLast? he1_eq
      simpa using this
    subst hlast
    rw [he0_ev, Option.some.injEq] at he1_ev
    have hs : s = status := by
      cases he1_ev
      rfl
    exact ⟨hs, he1_out.symm, he1_in.symm⟩
  refine ⟨huniq, fun w r hex => ?_, fun s w r hex => ?_⟩
  · obtain ⟨hs, hw, hr⟩ := hsame exitOk w r hex
    subst hw hr
    exact hdec hs.symm
  · obtain ⟨hs, -, -⟩ := hsame s w r hex
    subst hs
    exact hstat

private theorem readArr_take_set {cap : Nat} (v : Arr UInt8 cap) {i : Nat} (hi : i < cap)
    (b : UInt8) :
    (v.set i b hi).toList.take (i + 1) = v.toList.take i ++ [b] := by
  have hlen1 : ((v.set i b hi).toList.take (i + 1)).length = i + 1 := by simp; omega
  have hlen2 : (v.toList.take i ++ [b]).length = i + 1 := by simp; omega
  apply List.ext_getElem (hlen1.trans hlen2.symm)
  intro j hj1 hj2
  rw [List.getElem_take]
  simp only [Vector.toList_set]
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
    simp
  · have hj_lt : j < i := by
      have : j < i + 1 := by simpa [hlen1] using hj1
      omega
    rw [List.getElem_set_ne (Ne.symm hji), List.getElem_append_left (by simp; omega),
      List.getElem_take]

open Std.WP in
private theorem readArr_step_next {cap : Nat} {ρ : Type} {ctx : Core.Ctx} {w : World}
    {n : usize} {i : Nat} {pref suff : List Nat}
    {w0 : World} {arr0 : Arr UInt8 cap} {a0 : usize} {b0 : Bool}
    {step : World} {arr_v : Arr UInt8 cap} {a : usize} {b : Bool}
    {ev : List Event}
    (hcap_lt : cap < 2 ^ 32) (hn_le : n ≤ cap)
    (hpref : pref.length = i) (hc_lt : ¬ n ≤ i)
    (hw : w0 = w ++ ev)
    (hlen : b0 = false → a0 = min pref.length n)
    (hsuff0 : i :: suff ≠ [] → b0 = false)
    (hpe : PureEvents ev [] (arr0.toList.take a0))
    (hget : ∀ (fd : UInt64) (w' : World), Std.WP.Triple
      (Effect.call ctx (.externC "mp_getbyte") getByte.sig [Data.toVal fd] w'
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (fd = 0)
      (fun v => ∃ e, v.2 = w' ++ [e] ∧
        ((v.1 < 256 ∧ PureEvents [e] [] [v.1.toUInt8]) ∨
         (v.1 ≥ 256 ∧ PureEvents [e] [] [])))
      Lean.Order.bot)
    (hite : (do
        let r_get ← Effect.call ctx (.externC "mp_getbyte") getByte.sig [Data.toVal (0 : UInt64)] w0
          fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))
        if decide (endOfInput ≤ r_get.1) = true then
          pure (@Loop.Step.brk ρ (World × Arr UInt8 cap × usize × Bool) (r_get.2, arr0, a0, true))
        else do
          let u8 ← Op.wordToU8 r_get.1
          let arr2 ← Op.set arr0 i u8
          let a2 ← Op.add (i : usize) 1
          pure (@Loop.Step.next ρ (World × Arr UInt8 cap × usize × Bool) (r_get.2, arr2, a2, b0))) =
      some (@Loop.Step.next ρ (World × Arr UInt8 cap × usize × Bool) (step, arr_v, a, b))) :
    Guard.Tracks.holds ctx.width (step, arr_v, a, b) ∧
    ((b = false → a = min (pref ++ [i]).length n) ∧ (suff ≠ [] → b = false) ∧
      a ≤ n) ∧
    ∃ ev', step = w ++ ev' ∧ PureEvents ev' [] (arr_v.toList.take a) := by
  rcases Option.bind_eq_some_iff.mp hite with ⟨r_get, hget_call, hrest⟩
  obtain ⟨e, hew, hres⟩ :=
    Triple.post_of_eq_some r_get (hget 0 _) (fun _ => rfl) hget_call
  by_cases h256 : 256 ≤ r_get.1.toNat
  · rw [if_pos (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, endOfInput, UInt64.reduceToNat] using h256)] at hrest
    cases hrest
  · rw [if_neg (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, endOfInput, UInt64.reduceToNat] using h256)] at hrest
    rcases Option.bind_eq_some_iff.mp hrest with ⟨u8_val, hu8, hrest2⟩
    rcases Option.bind_eq_some_iff.mp hrest2 with ⟨arr_val, harr, hrest3⟩
    rcases Option.bind_eq_some_iff.mp hrest3 with ⟨add_val, hadd, hstep_next⟩
    have h256_lt : r_get.1.toNat < 256 := by omega
    simp only [Op.wordToU8, if_pos h256_lt, pure, Option.some.injEq] at hu8
    subst hu8
    simp only [Op.set, dif_pos (by omega : i < cap), pure, Option.some.injEq] at harr
    subst harr
    simp only [Op.add, Scalar.toNat_usize, Scalar.bound, sizeMax_eq] at hadd
    rw [if_pos (by omega : i + 1 < 2 ^ 32)] at hadd
    simp only [pure, Option.some.injEq] at hadd
    subst hadd
    simp only [pure, Option.some.injEq, Loop.Step.next.injEq, Prod.mk.injEq] at hstep_next
    have hend : b0 = false := hsuff0 (by simp)
    have hlenEq : a0 = min pref.length n := hlen hend
    rcases hres with ⟨_, hpe'⟩ | ⟨hge, _⟩
    · have htr : Millipede.Guard.Tracks.holds ctx.width (step, arr_v, a, b) := by
        simp [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds]
      have h1 : b = false → a = min (pref ++ [i]).length n := fun _ => by
        simp [hpref, ← hstep_next.2.2.1]; omega
      have h2 : suff ≠ [] → b = false := fun _ => hstep_next.2.2.2 ▸ hend
      have h3 : a ≤ n := by simp [← hstep_next.2.2.1]; omega
      have h4 : step = w ++ (ev ++ [e]) := by simp [← hstep_next.1, hew, hw]
      have h5 : PureEvents (ev ++ [e]) [] (arr_v.toList.take a) := by
        rw [← hstep_next.2.1, ← hstep_next.2.2.1]
        have hlt_cap : i < cap := by omega
        simpa [readArr_take_set arr0 hlt_cap r_get.1.toUInt8] using
          pureEvents_append (by
            have hmin : min pref.length n = i := by
              rw [hpref]; exact Nat.min_eq_left (by omega)
            simpa [hlenEq, hmin] using hpe) hpe'
      exact ⟨htr, ⟨h1, h2, h3⟩, ev ++ [e], h4, h5⟩
    · exact absurd (UInt64.le_iff_toNat_le.mp hge) h256

open Std.WP in
private theorem readArr_step_brk {cap : Nat} {ρ : Type} {ctx : Core.Ctx} {w : World}
    {n : usize} {i : Nat} {pref : List Nat}
    {w0 : World} {arr0 : Arr UInt8 cap} {a0 : usize} {b0 : Bool}
    {step : World} {arr_v : Arr UInt8 cap} {a : usize} {b : Bool}
    {ev : List Event}
    (hn_le : n ≤ cap) (hpref : pref.length = i)
    (htracks : Guard.Tracks.holds ctx.width (w0, arr0, a0, b0))
    (hw : w0 = w ++ ev)
    (hlen : b0 = false → a0 = min pref.length n)
    (hle : a0 ≤ n)
    (hpe : PureEvents ev [] (arr0.toList.take a0))
    (hget : ∀ (fd : UInt64) (w' : World), Std.WP.Triple
      (Effect.call ctx (.externC "mp_getbyte") getByte.sig [Data.toVal fd] w'
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (fd = 0)
      (fun v => ∃ e, v.2 = w' ++ [e] ∧
        ((v.1 < 256 ∧ PureEvents [e] [] [v.1.toUInt8]) ∨
         (v.1 ≥ 256 ∧ PureEvents [e] [] [])))
      Lean.Order.bot)
    (hite : (if decide (n ≤ i) = true then
        pure (@Loop.Step.brk ρ (World × Arr UInt8 cap × usize × Bool) (w0, arr0, a0, b0))
      else do
        let r_get ← Effect.call ctx (.externC "mp_getbyte") getByte.sig [Data.toVal (0 : UInt64)] w0
          fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))
        if decide (endOfInput ≤ r_get.1) = true then
          pure (@Loop.Step.brk ρ (World × Arr UInt8 cap × usize × Bool) (r_get.2, arr0, a0, true))
        else do
          let u8 ← Op.wordToU8 r_get.1
          let arr2 ← Op.set arr0 i u8
          let a2 ← Op.add (i : usize) 1
          pure (@Loop.Step.next ρ (World × Arr UInt8 cap × usize × Bool) (r_get.2, arr2, a2, b0))) =
      some (@Loop.Step.brk ρ (World × Arr UInt8 cap × usize × Bool) (step, arr_v, a, b))) :
    Guard.Tracks.holds ctx.width (step, arr_v, a, b) ∧
    ((b = false → a = n) ∧
      (([] : List Nat) ≠ [] → b = false) ∧ a ≤ n) ∧
    ∃ ev', step = w ++ ev' ∧ PureEvents ev' [] (arr_v.toList.take a) := by
  by_cases hc : n ≤ i
  · rw [if_pos (by simp [hc])] at hite
    simp only [pure, Option.some.injEq, Loop.Step.brk.injEq, Prod.mk.injEq] at hite
    have htr : Guard.Tracks.holds ctx.width (step, arr_v, a, b) := by
      simpa [Guard.Tracks.holds, Guard.Admits.holds] using htracks
    have h1 : b = false → a = n := fun hd => by
      rw [← hite.2.2.2] at hd
      have h1' := hlen hd
      rw [hpref, Nat.min_eq_right hc] at h1'
      rw [← hite.2.2.1]
      exact h1'
    have h2 : ¬([] : List Nat) = [] → b = false := fun hne => False.elim (hne rfl)
    have h3 : a ≤ n := by rw [← hite.2.2.1]; exact hle
    have h4 : step = w ++ ev := hite.1 ▸ hw
    have h5 : PureEvents ev [] (arr_v.toList.take a) := by
      rw [← hite.2.2.1, ← hite.2.1]
      exact hpe
    refine ⟨htr, ⟨h1, h2, h3⟩, ev, h4, h5⟩
  · rw [if_neg (by simp [hc])] at hite
    rcases Option.bind_eq_some_iff.mp hite with ⟨r_get, hget_call, hrest⟩
    obtain ⟨e, hew, hres⟩ :=
      Triple.post_of_eq_some r_get (hget 0 _) (fun _ => rfl) hget_call
    by_cases h256 : 256 ≤ r_get.1.toNat
    · rw [if_pos (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, endOfInput, UInt64.reduceToNat] using h256)] at hrest
      simp only [pure, Option.some.injEq, Loop.Step.brk.injEq, Prod.mk.injEq] at hrest
      rcases hres with ⟨hlt, _⟩ | ⟨_, hpe'⟩
      · exact False.elim (by
          have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
          simp [UInt64.reduceToNat] at hlt'
          omega)
      · refine ⟨by simpa [Guard.Tracks.holds, Guard.Admits.holds] using htracks,
          ⟨fun h => Bool.noConfusion (hrest.2.2.2.symm ▸ h), fun hne => False.elim (hne rfl),
            by rw [← hrest.2.2.1]; exact hle⟩,
          ev ++ [e], by simp [← hrest.1, hew, hw], ?_⟩
        rw [← hrest.2.2.1, ← hrest.2.1]
        simpa using pureEvents_append hpe hpe'
    · rw [if_neg (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, endOfInput, UInt64.reduceToNat] using h256)] at hrest
      rcases Option.bind_eq_some_iff.mp hrest with ⟨_, -, hrest2⟩
      rcases Option.bind_eq_some_iff.mp hrest2 with ⟨_, -, hrest3⟩
      rcases Option.bind_eq_some_iff.mp hrest3 with ⟨_, -, hstep_next⟩
      simp only [pure, Option.some.injEq] at hstep_next
      cases hstep_next

set_option mp.autoProve false in
private mp def readField (field : &mut (Arr UInt8 headerSize)) (n : usize)
    requires n ≤ headerSize
    ensures result ≤ n ∧ PureEvents events [] (field'.toList.take result) : usize := do
  let mut got : usize := 0
  let mut ended : Bool := false
  for i in 0...<min n headerSize
      invariant pref suff =>
        (ended' = false → got' = min pref.length n) ∧ (suff ≠ [] → ended' = false) ∧
        got' ≤ n ∧ PureEvents events [] (field'.toList.take got') do
    let c := getByte 0
    if c >= endOfInput then
      ended := true
      break
    field[i] := c.toUInt8
    got := i + 1
  return got

mp prove readField by
  intro ctx _ w field n
  have hget := Io.getByte_triple (sig := getByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [readField, readField.Pre, readField.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hget, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
    · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    simp only [Scalar.toNat_usize, readField.Pre, headerSize] at *
    omega
  case loop_entry.i =>
    exact ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds],
      ⟨fun _ => by simp, fun _ => rfl, by omega⟩, [], by simp, by simpa using pureEvents_nil⟩
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a b hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    by_cases hc : n ≤ i
    · rw [if_pos (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      obtain ⟨-, ⟨hlen, hsuff, -⟩, ev, hw, hpe⟩ := hinv
      have hn_le : n ≤ headerSize := by simpa [readField.Pre] using ‹readField.Pre field n›.1
      have hres := readArr_step_next (by decide : headerSize < 2 ^ 32) hn_le
        hsp.1.symm hc hw hlen hsuff hpe hget hite
      exact ⟨hres.1, hres.2.1, hres.2.2⟩
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a b hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    dsimp only [Millipede.Branch.arm] at hite
    obtain ⟨htracks, ⟨hlen, hsuff, hle⟩, ev, hw, hpe⟩ := hinv
    have hn_le : n ≤ headerSize := by simpa [readField.Pre] using ‹readField.Pre field n›.1
    have hres := readArr_step_brk hn_le hsp.1.symm htracks hw hlen hle hpe hget hite
    exact ⟨hres.1, ⟨fun hd => by
      simpa [Millipede.length_range_usize, Nat.min_eq_right hn_le] using hres.2.1.1 hd,
      hres.2.1.2.1, hres.2.1.2.2⟩, hres.2.2⟩
  case loop_step.i =>
    exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, ⟨hlen, -, hle⟩, ev, hw, hpe⟩ := hinv
    exact ⟨ev, hw, hle, hpe⟩
  all_goals first
    | (obtain ⟨_, _⟩ := Range.split_usize hsplit
       have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
       try simp only [readField.Pre, headerSize, Scalar.toNat_usize, h1_one, Scalar.bound,
         sizeMax_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
         UInt64.reduceToNat] at *
       exfalso
       omega)
    | (have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
       try simp only [readField.Pre, headerSize, Guard.Tracks.holds, Guard.Admits.holds,
         Scalar.toNat_usize, h1_one, Scalar.bound, sizeMax_eq, decide_eq_true_eq,
         UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *
       omega)

set_option mp.autoProve false in
private mp def readPacked (packed : &mut (Arr UInt8 packedMax)) (n : usize)
    requires n ≤ packedMax
    ensures result ≤ n ∧ PureEvents events [] (packed'.toList.take result) : usize := do
  let mut got : usize := 0
  let mut ended : Bool := false
  for i in 0...<min n packedMax
      invariant pref suff =>
        (ended' = false → got' = min pref.length n) ∧ (suff ≠ [] → ended' = false) ∧
        got' ≤ n ∧ PureEvents events [] (packed'.toList.take got') do
    let c := getByte 0
    if c >= endOfInput then
      ended := true
      break
    packed[i] := c.toUInt8
    got := i + 1
  return got

mp prove readPacked by
  intro ctx _ w packed n
  have hget := Io.getByte_triple (sig := getByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [readPacked, readPacked.Pre, readPacked.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hget, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
    · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    simp only [Scalar.toNat_usize, readPacked.Pre, packedMax] at *
    omega
  case loop_entry.i =>
    exact ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds],
      ⟨fun _ => by simp, fun _ => rfl, by omega⟩, [], by simp, by simpa using pureEvents_nil⟩
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a b hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    by_cases hc : n ≤ i
    · rw [if_pos (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      obtain ⟨-, ⟨hlen, hsuff, -⟩, ev, hw, hpe⟩ := hinv
      have hn_le : n ≤ packedMax := by simpa [readPacked.Pre] using ‹readPacked.Pre packed n›.1
      have hres := readArr_step_next (by unfold packedMax; omega : packedMax < 2 ^ 32) hn_le
        hsp.1.symm hc hw hlen hsuff hpe hget hite
      exact ⟨hres.1, hres.2.1, hres.2.2⟩
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a b hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    dsimp only [Millipede.Branch.arm] at hite
    obtain ⟨htracks, ⟨hlen, hsuff, hle⟩, ev, hw, hpe⟩ := hinv
    have hn_le : n ≤ packedMax := by simpa [readPacked.Pre] using ‹readPacked.Pre packed n›.1
    have hres := readArr_step_brk hn_le hsp.1.symm htracks hw hlen hle hpe hget hite
    exact ⟨hres.1, ⟨fun hd => by
      simpa [Millipede.length_range_usize, Nat.min_eq_right hn_le] using hres.2.1.1 hd,
      hres.2.1.2.1, hres.2.1.2.2⟩, hres.2.2⟩
  case loop_step.i =>
    exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, ⟨hlen, -, hle⟩, ev, hw, hpe⟩ := hinv
    exact ⟨ev, hw, hle, hpe⟩
  all_goals first
    | (obtain ⟨_, _⟩ := Range.split_usize hsplit
       have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
       try simp only [readPacked.Pre, packedMax, Scalar.toNat_usize, h1_one, Scalar.bound,
         sizeMax_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
         UInt64.reduceToNat] at *
       exfalso
       omega)
    | (have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
       try simp only [readPacked.Pre, packedMax, Guard.Tracks.holds, Guard.Admits.holds,
         Scalar.toNat_usize, h1_one, Scalar.bound, sizeMax_eq, decide_eq_true_eq,
         UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *
       omega)

open Std.WP in
private theorem readArr_core_triple {cap : Nat} (ctx : Core.Ctx) (fnName : String) (sig : Core.Sig)
    (pre : Arr UInt8 cap → usize → Prop)
    (post : Arr UInt8 cap → usize → usize → Arr UInt8 cap → World → List Event → Core.Width → Prop)
    (arr : Arr UInt8 cap) (n : usize) (w : World)
    (hspec : (Millipede.Effect.spec sig
      (fun x : Arr UInt8 cap × usize => [Data.toVal x.1, Data.toVal x.2])
      (fun x : Arr UInt8 cap × usize => pre x.1 x.2)
      (fun b : usize × Arr UInt8 cap => (Data.toVal b.1, [Data.toVal b.2]))
      (fun width (x : Arr UInt8 cap × usize) (res : usize × Arr UInt8 cap) w ev =>
        post x.1 x.2 res.1 res.2 w ev width)).Holds ctx.width (ctx.env fnName))
    (hpre_eq : ∀ a m, pre a m ↔ m ≤ cap ∧ m < 2 ^ 32)
    (hadmits : ∀ w (a : Arr UInt8 cap) (m : usize), m < 2 ^ 32 →
      sig.admitsArgs w [Data.toVal a, Data.toVal m] = true) :
    Std.WP.Triple
      (Effect.call ctx (.fn fnName) sig [Data.toVal arr, Data.toVal n] w
        fun b : usize × Arr UInt8 cap => (Data.toVal b.1, [Data.toVal b.2]))
      (n ≤ cap ∧ n < 2 ^ 32)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ post arr n v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 cap × usize =>
      [Data.toVal x.1, Data.toVal x.2])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 h.2)
      (arr, n) w)
    (fun ⟨hn1, hn2⟩ => ⟨(hpre_eq arr n).mpr ⟨hn1, hn2⟩, hadmits ctx.width arr n hn2⟩)
    (fun _ h => h)

open Std.WP in
private theorem readField_core_triple (ctx : Core.Ctx) (field : Arr UInt8 headerSize)
    (n : usize) (w : World)
    (hspec : readField.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField")
        readField.sig [Data.toVal field, Data.toVal n] w
        fun b : usize × Arr UInt8 headerSize => (Data.toVal b.1, [Data.toVal b.2]))
      (n ≤ headerSize ∧ n < 2 ^ 32)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ readField.Post field n v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  readArr_core_triple ctx "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField"
    readField.sig readField.Pre readField.Post field n w hspec
    (fun _ _ => by simp [readField.Pre])
    (fun width a m hm => by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, readField.sig, Core.Sig.admitsArgs,
         Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true, Bool.true_and,
         Core.Ty.admits_scalar_iff, Core.Scalar.size, Millipede.Data.toVal_usize]
      exact ⟨m, rfl, Millipede.Effect.lt_pow_bits _ hm⟩)

open Std.WP in
private theorem readPacked_core_triple (ctx : Core.Ctx) (packed : Arr UInt8 packedMax)
    (n : usize) (w : World)
    (hspec : readPacked.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked")
        readPacked.sig [Data.toVal packed, Data.toVal n] w
        fun b : usize × Arr UInt8 packedMax => (Data.toVal b.1, [Data.toVal b.2]))
      (n ≤ packedMax ∧ n < 2 ^ 32)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ readPacked.Post packed n v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  readArr_core_triple ctx "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked"
    readPacked.sig readPacked.Pre readPacked.Post packed n w hspec
    (fun _ _ => by simp [readPacked.Pre])
    (fun width a m hm => by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, readPacked.sig, Core.Sig.admitsArgs,
         Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true, Bool.true_and,
         Core.Ty.admits_scalar_iff, Core.Scalar.size, Millipede.Data.toVal_usize]
      exact ⟨m, rfl, Millipede.Effect.lt_pow_bits _ hm⟩)


set_option mp.autoProve false in
public mp def decompressInit (r : &mut Lz4Root)
    ensures Lz4dStateOk r'.model events : Unit := do
  r.crc := crcMask
  r.done := false
  let got := readField (&mut r.field) headerSize
  if got < headerSize then
    r.done := true
    finish exitMalformed
  else
    let okHdr := checkHeader (&r.field)
    if !okHdr then
      r.done := true
      finish exitMalformed

mp prove decompressInit by
  intro ctx hm w
  have hread := readField_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField"
      readField.coreSpec (by simp [decompressInit.specs]))
  have hfin := finish_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish"
      finish.coreSpec (by simp [decompressInit.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  mp_vcgen [hread, hfin, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
      List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try (simp only [fieldSize, headerSize]; constructor <;> decide)
  all_goals try simp [finish.Pre]
  · -- got < headerSize
    subst_vars
    refine ⟨_, by (try simp only [List.append_assoc]); rfl, ?_⟩
    have hread_p := ‹readField.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    unfold decompressInit.Post
    dsimp only [Lz4dStateOk, Lz4Root.model]
    rw [if_pos rfl]
    unfold finish.Post at hfin_p
    exact lz4dTraceOk_of_exit hread_p.2.1 hfin_p
      (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
  · -- got >= headerSize, !okHdr
    subst_vars
    refine ⟨_, by (try simp only [List.append_assoc]); rfl, ?_⟩
    have hread_p := ‹readField.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    unfold decompressInit.Post
    dsimp only [Lz4dStateOk, Lz4Root.model]
    rw [if_pos rfl]
    unfold finish.Post at hfin_p
    exact lz4dTraceOk_of_exit hread_p.2.1 hfin_p
      (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
  · -- got >= headerSize, okHdr
    subst_vars
    refine ⟨_, rfl, ?_⟩
    have hread_p := ‹readField.Post _ _ _ _ _ _ _›
    unfold decompressInit.Post
    dsimp only [Lz4dStateOk, Lz4Root.model]
    rw [if_neg Bool.false_ne_true]
    obtain ⟨hle, hpe⟩ := hread_p
    have hgot : ‹usize› = headerSize := by
      have : ¬ ‹usize› < 8 := by simpa using ‹¬ decide (‹usize› < 8) = true›
      have : ‹usize› ≤ 8 := by simpa [headerSize] using hle
      simp only [headerSize]
      omega
    have hchk : ‹Arr UInt8 headerSize›.toList = Spec.headerBytes := by
      have hpost := ‹checkHeader.Post _ _›
      have hr_true : ‹Bool› = true := by
        have hnb := ‹¬(!‹Bool›) = true›
        cases ‹Bool› <;> simp_all
      rw [hr_true] at hpost
      simp [checkHeader.Post] at hpost
      exact hpost
    have htake_all : ‹Arr UInt8 headerSize›.toList.take ‹usize› =
        ‹Arr UInt8 headerSize›.toList :=
      List.take_of_length_le (by simp [hgot, headerSize])
    rw [htake_all, hchk] at hpe
    refine ⟨hpe.1, [], by simpa using hpe.2.2, fun tail => by simp [hpe.2.1],
      by simp [hpe.2.1]; decide⟩

set_option mp.autoProve false in
private mp def decompressTrailer (r : &mut Lz4Root)
    requires ¬r.done = true
    ensures r'.done = true ∧
      (∀ pre ev0, Lz4dRunning r.crc pre → PureEvents ev0 [] (Spec.le32 0) →
        Lz4dTraceOk ((pre ++ ev0) ++ events)) : Unit := do
  let got := readPacked (&mut r.packed) fieldSize
  if got < fieldSize then
    r.done := true
    finish exitMalformed
  else
    let okTr := checkTrailer (&r.packed) r.crc
    if !okTr then
      r.done := true
      finish exitBadCrc
    else
      r.done := true
      finish exitOk

mp prove decompressTrailer by
  intro ctx hm w
  have hread := readPacked_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked"
      readPacked.coreSpec (by simp [decompressTrailer.specs]))
  have hfin := finish_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish"
      finish.coreSpec (by simp [decompressTrailer.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  mp_vcgen [hread, hfin, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
      List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try (simp only [fieldSize, headerSize]; constructor <;> decide)
  all_goals try simp [finish.Pre]
  · -- got < fieldSize
    subst_vars
    refine ⟨_, by (try simp only [List.append_assoc]); rfl, rfl, fun pre ev0 hrun hpe0 => ?_⟩
    have hread_p := ‹readPacked.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    have hno : NoExit ((pre ++ ev0) ++ _) := fun e he => by
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact hrun.1 e he
      · exact hpe0.1 e he
      · exact hread_p.2.1 e he
    have hres := lz4dTraceOk_of_exit hno
      (by simpa [List.append_assoc, finish.Post, exitMalformed] using hfin_p)
      (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
    simpa [List.append_assoc] using hres
  · -- got >= fieldSize, !okTr
    subst_vars
    refine ⟨_, by (try simp only [List.append_assoc]); rfl, rfl, fun pre ev0 hrun hpe0 => ?_⟩
    have hread_p := ‹readPacked.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    have hno : NoExit ((pre ++ ev0) ++ _) := fun e he => by
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact hrun.1 e he
      · exact hpe0.1 e he
      · exact hread_p.2.1 e he
    have hres := lz4dTraceOk_of_exit hno
      (by simpa [List.append_assoc, finish.Post, exitBadCrc] using hfin_p)
      (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
    simpa [List.append_assoc] using hres
  · -- got >= fieldSize, okTr
    subst_vars
    refine ⟨_, by (try simp only [List.append_assoc]); rfl, rfl, fun pre ev0 hrun hpe0 => ?_⟩
    have hread_p := ‹readPacked.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    obtain ⟨hno_pre, compBlocks, hin_pre, hdb_pre, hcrc_pre⟩ := hrun
    obtain ⟨hle_r, hpe_r⟩ := hread_p
    have hgot : ‹usize› = fieldSize := by
      have : ¬ ‹usize› < 4 := by simpa using ‹¬ decide (‹usize› < 4) = true›
      have : ‹usize› ≤ 4 := by simpa [fieldSize] using hle_r
      simp only [fieldSize]
      omega
    have hchk : ‹Arr UInt8 packedMax›.toList.take fieldSize =
        Spec.le32 (Spec.crc32 (Io.StdioEvent.outputBytes pre)) := by
      have hpost := ‹checkTrailer.Post _ _ _›
      have hr_true : ‹Bool› = true := by
        have hnb := ‹¬(!‹Bool›) = true›
        cases ‹Bool› <;> simp_all
      rw [hr_true] at hpost
      simp only [checkTrailer.Post, true_iff] at hpost
      rw [hcrc_pre] at hpost
      have hmask : crcMask.toNat = 4294967295 := by decide
      simpa [Spec.crc32, fieldSize, fieldRange, hmask] using hpost
    rw [hgot] at hpe_r
    have hno_mid : NoExit ((pre ++ ev0) ++ _) := fun e he => by
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact hno_pre e he
      · exact hpe0.1 e he
      · exact hpe_r.1 e he
    have hres := lz4dTraceOk_of_exit (status := exitOk) hno_mid
      (by simpa [List.append_assoc, finish.Post, exitOk] using hfin_p) (Or.inl rfl) ?_
    · simpa [List.append_assoc] using hres
    · intro _
      have hdec_blocks := decodeBlocks_trailer hdb_pre hchk
      have hhb : Spec.headerBytes.length = headerSize := by decide
      simp [Io.StdioEvent.inputBytes_append, Io.StdioEvent.outputBytes_append,
        hin_pre, hpe0.2.2, hpe_r.2.2, hfin_p.2.2, hpe0.2.1, hpe_r.2.1, hfin_p.2.1,
        List.append_assoc, Spec.decodeFrame, List.take_left' hhb, List.drop_left' hhb,
        hhb, hdec_blocks]

open Std.WP in
private theorem decompressTrailer_core_triple (ctx : Core.Ctx) (r : Lz4Root) (w : World)
    (hspec : decompressTrailer.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressTrailer")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressTrailer")
        decompressTrailer.sig [Data.toVal r] w fun b : PUnit × Lz4Root => (Data.toVal b.1, [Data.toVal b.2]))
      (¬r.done = true)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ decompressTrailer.Post r v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Lz4Root => [Data.toVal x])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) h.2)
      r w)
    (fun hd => ⟨by simpa [decompressTrailer.Pre] using hd, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, decompressTrailer.sig, Core.Sig.admitsArgs,
         Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

private theorem lz4dTraceOk_malformed {pre ev evFin : List Event}
    (hno_pre : NoExit pre) (hno_ev : NoExit ev)
    (hfin : ExitEventsStatus exitMalformed evFin [] []) :
    Lz4dTraceOk ((pre ++ ev) ++ evFin) := by
  have hno : NoExit (pre ++ ev) := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact hno_pre e he
    · exact hno_ev e he
  exact lz4dTraceOk_of_exit hno hfin (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))

private theorem lz4dRunning_block_step {crc : UInt64} {pre evF evP evE : List Event}
    {packed : Arr UInt8 packedMax} {raw : Arr UInt8 blockMax} {size : UInt64} {outLen : usize}
    {crc' : UInt64}
    (hrun : Lz4dRunning crc pre)
    (hpeF : PureEvents evF [] (Spec.le32 size.toNat))
    (hpeP : PureEvents evP [] (packed.toList.take size.toNat))
    (hpeE : PureEvents evE (raw.toList.take outLen) [])
    (hsz_pos : 0 < size.toNat) (hsz_le : size.toNat ≤ packedMax)
    (hdec : Spec.decompress (packed.toList.take size.toNat) blockMax = some (raw.toList.take outLen))
    (hcrc' : crc'.toNat = (crcFold crc (raw.toList.take outLen)).toNat) :
    Lz4dRunning crc' (pre ++ evF ++ evP ++ evE) := by
  obtain ⟨hno_pre, compBlocks, hin_pre, hdb_pre, hcrc_pre⟩ := hrun
  have hdb' := decodeBlocks_append_block hdb_pre
    (by simp [packedMax]; omega) (by simp [packedMax]; omega) hdec
  rw [List.length_take, Vector.length_toList,
    Nat.min_eq_left (by simpa [packedMax] using hsz_le)] at hdb'
  exact ⟨fun e he => by
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hno_pre e he
    · exact hpeF.1 e he
    · exact hpeP.1 e he
    · exact hpeE.1 e he,
    _,
    by simp only [Io.StdioEvent.inputBytes_append, hin_pre, hpeF.2.2, hpeP.2.2,
         hpeE.2.2, List.append_nil, List.append_assoc]; rfl,
    fun tail => by
      simpa [Io.StdioEvent.outputBytes_append, hpeF.2.1, hpeP.2.1, hpeE.2.1,
        List.append_assoc] using hdb' tail,
    by
      simp only [Io.StdioEvent.outputBytes_append, hpeF.2.1, hpeP.2.1, hpeE.2.1, List.append_nil]
      rw [Spec.crcFold_append, ← hcrc_pre]
      exact UInt64.toNat_inj.mp (by
        simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)] using hcrc')⟩

set_option mp.autoProve false in
private mp def decompressBlock (r : &mut Lz4Root)
    requires ¬r.done = true
    ensures ∀ pre, Lz4dRunning r.crc pre → Lz4dStateOk r'.model (pre ++ events) : Unit := do
  let gotHdr := readField (&mut r.field) fieldSize
  if gotHdr < fieldSize then
    r.done := true
    finish exitMalformed
  else
    let size := tryBlockLength (&r.field)
    if size == 0 then
      decompressTrailer (&mut r)
    else if size > packedMax.toUInt64 then
      r.done := true
      finish exitMalformed
    else
      let gotBlk := readPacked (&mut r.packed) size.toUsize
      if gotBlk < size.toUsize then
        r.done := true
        finish exitMalformed
      else
        let outLen := tryUnpackBlock (&r.packed) size (&mut r.raw) (&mut r.crc)
        if outLen > blockMax then
          r.done := true
          finish exitMalformed
        else
          emitRaw (&r.raw) outLen

mp prove decompressBlock by
  intro ctx hm w
  have hreadF := readField_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField"
      readField.coreSpec (by simp [decompressBlock.specs]))
  have hreadP := readPacked_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked"
      readPacked.coreSpec (by simp [decompressBlock.specs]))
  have htr := decompressTrailer_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressTrailer"
      decompressTrailer.coreSpec (by simp [decompressBlock.specs]))
  have hemit := emitRaw_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitRaw"
      emitRaw.coreSpec (by simp [decompressBlock.specs]))
  have hfin := finish_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish"
      finish.coreSpec (by simp [decompressBlock.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hlen := fun (field : Arr UInt8 headerSize) =>
    Millipede.Effect.triple_weaken (tryBlockLength.spec field)
      (fun (_ : True) => trivial)
      (fun _ h => h)
  have hunp := fun (packed : Arr UInt8 packedMax) (size : UInt64)
      (raw : Arr UInt8 blockMax) (crc : UInt64) =>
    Millipede.Effect.triple_weaken (tryUnpackBlock.spec packed size raw crc)
      (fun (_ : True) => trivial)
      (fun _ h => h)
  mp_vcgen [hreadF, hreadP, htr, hemit, hfin, Spec.bind_ite, hjoin, hlen, hunp]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
      List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try (simp only [fieldSize, headerSize]; constructor <;> decide)
  all_goals try simp [finish.Pre]
  all_goals try exact Bool.eq_false_iff.mpr h_pre
  -- readPacked / emitRaw preconditions and trivial arithmetic goals
  all_goals try (
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
      sizeMax_eq] at *
    first | (constructor <;> omega) | omega)
  -- exitMalformed branches (4 cases: gotHdr < 4, size > packedMax, gotBlk < size, outLen > blockMax)
  all_goals try (
    subst_vars
    refine ⟨_, by (try simp only [List.append_assoc]); rfl, fun pre hrun => ?_⟩
    have hfin_p := ‹finish.Post 1 _ _ _ _›
    simp only [Lz4dStateOk, Lz4Root.model, ↓reduceIte]
    first
    | (have hread_p := ‹readField.Post _ _ _ _ _ _ _›
       have hreadp_p := ‹readPacked.Post _ _ _ _ _ _ _›
       simpa [List.append_assoc] using lz4dTraceOk_malformed hrun.1
         (fun e he => (List.mem_append.mp he).elim (hread_p.2.1 e) (hreadp_p.2.1 e))
         (by simpa [List.append_assoc, finish.Post, exitMalformed] using hfin_p))
    | (have hread_p := ‹readField.Post _ _ _ _ _ _ _›
       simpa [List.append_assoc] using lz4dTraceOk_malformed hrun.1 hread_p.2.1
         (by simpa [List.append_assoc, finish.Post, exitMalformed] using hfin_p)))
  -- Remaining 2 cases: (1) size == 0 -> decompressTrailer, (2) outLen ≤ blockMax -> running step
  case post.else.then =>
        subst_vars
        refine ⟨_, by (try simp only [List.append_assoc]); rfl, fun pre hrun => ?_⟩
        have hread_p := ‹readField.Post _ _ _ _ _ _ _›
        have htr_p := ‹decompressTrailer.Post _ _ _ _ _ _›
        obtain ⟨hdone_t, hok_t⟩ := htr_p
        simp only [Lz4dStateOk, Lz4Root.model, hdone_t, ↓reduceIte]
        have hgot := Nat.le_antisymm hread_p.1
          (Nat.not_lt.mp (by simpa [fieldSize] using ‹¬ decide (_ < 4) = true›))
        have hlen_p := ‹tryBlockLength.Post _ _›
        have hr0 := beq_iff_eq.mp ‹(_ == (0 : UInt64)) = true›
        have hpe := hread_p.2
        rw [hgot] at hpe
        have hdec := hlen_p.1.symm
        rw [congrArg UInt64.toNat hr0] at hdec
        simp only [UInt64.toNat_zero] at hdec
        have hsz := (Spec.eq_le32_of_decodeLE (by simp [fieldSize]) (by decide)).mp hdec
        rw [hsz] at hpe
        simpa [List.append_assoc] using hok_t pre _ hrun hpe
  case post.else.else.else.else.else =>
        subst_vars
        refine ⟨_, by (try simp only [List.append_assoc]); rfl, fun pre hrun => ?_⟩
        have hread_p := ‹readField.Post _ _ _ _ _ _ _›
        have hreadp_p := ‹readPacked.Post _ _ _ _ _ _ _›
        have hemit_p := ‹emitRaw.Post _ _ _ _ _ _›
        have hdone_f : ‹Lz4Root›.done = false := Bool.eq_false_iff.mpr h_pre
        simp only [Lz4dStateOk, Lz4Root.model, hdone_f, Bool.false_eq_true, ↓reduceIte]
        have hgotF := Nat.le_antisymm hread_p.1
          (Nat.not_lt.mp (by simpa [fieldSize] using ‹¬ decide (_ < 4) = true›))
        have hnot_sz := ‹¬ decide ((66064 : UInt64) < _) = true›
        simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hnot_sz
        have hle_sz := Nat.not_lt.mp hnot_sz
        have hne0_sz := ‹¬ (_ == (0 : UInt64)) = true›
        simp only [beq_iff_eq] at hne0_sz
        have hpos_sz := Nat.pos_of_ne_zero (fun h => hne0_sz (UInt64.toNat_inj.mp h))
        have hgotB := Nat.le_antisymm hreadp_p.1
          (Nat.not_lt.mp (by simpa using ‹¬ decide (_ < UInt64.toNat _) = true›))
        have hnot_out := ‹¬ decide (65536 < _) = true›
        simp only [decide_eq_true_eq] at hnot_out
        obtain ⟨_, hdec, hcrc'⟩ := (‹tryUnpackBlock.Post _ _ _ _ _ _ _›).1 (Nat.not_lt.mp hnot_out)
        have hhdr_eq := (Spec.eq_le32_of_decodeLE (by simp [fieldSize])
          (Nat.lt_of_le_of_lt hle_sz (by decide))).mp (‹tryBlockLength.Post _ _›).1.symm
        have hpeF := hread_p.2; rw [hgotF, hhdr_eq] at hpeF
        have hpeP := hreadp_p.2; rw [hgotB] at hpeP
        have hpeE := hemit_p
        simp only [emitRaw.Post] at hpeE
        simpa [List.append_assoc] using lz4dRunning_block_step hrun hpeF hpeP hpeE
          hpos_sz hle_sz hdec (by simpa [UInt64.ofNat_toNat] using hcrc')

open Std.WP in
private theorem decompressBlock_core_triple (ctx : Core.Ctx) (r : Lz4Root) (w : World)
    (hspec : decompressBlock.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressBlock")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressBlock")
        decompressBlock.sig [Data.toVal r] w fun b : PUnit × Lz4Root => (Data.toVal b.1, [Data.toVal b.2]))
      (¬r.done = true)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ decompressBlock.Post r v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Lz4Root => [Data.toVal x])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) h.2)
      r w)
    (fun hd => ⟨by simpa [decompressBlock.Pre] using hd, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, decompressBlock.sig, Core.Sig.admitsArgs,
         Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

set_option mp.autoProve false in
public mp def decompressStep (r : &mut Lz4Root)
    ensures Lz4dStateOk r.model trace → Lz4dStateOk r'.model (trace ++ events) : Unit := do
  if !r.done then
    decompressBlock (&mut r)

mp prove decompressStep by
  intro ctx hm w
  have hblk := decompressBlock_core_triple ctx
    (hspec := hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressBlock"
      decompressBlock.coreSpec (by simp [decompressStep.specs]))
  mp_vcgen [hblk]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  · exact Bool.eq_false_iff.mp (by simpa using ‹(!r.done) = true›)
  · subst_vars
    refine ⟨_, rfl, fun hpre => ?_⟩
    have hnot : ¬r.done = true := Bool.eq_false_iff.mp (by simpa using ‹(!r.done) = true›)
    dsimp only [Lz4dStateOk, Lz4Root.model] at hpre
    rw [if_neg hnot] at hpre
    exact ‹decompressBlock.Post r PUnit.unit _ w _ ctx.width› w hpre
  · exact ⟨[], by simp, fun h => by simpa using h⟩

mp program lz4d units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Crc32,
  Millipede.Examples.Lz4.Lz4Decode, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Lz4.Lz4Frame]
  (root : Lz4Root) init decompressInit step decompressStep
  trace (fun r t => Lz4dStateOk r.model t)
  invariant fun _ => True

/-- The `lz4d` trace invariant obligations. -/
public theorem lz4d_traceObligations : lz4d.TraceObligations where
  establishes _ _ _ _ _ _ post := post
  preserves _ _ _ _ _ inv _ _ post := post inv
  enables _ _ _ := trivial

open Link Sim in
/-- Where the headline theorem holds of `lz4d`, every prefix of the compiled program's trace
satisfies `Lz4dTraceOk`. -/
public theorem lz4d_decodes {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) lz4d)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning lz4d specs)
    (contracts : specs.contracts lz4d.init = decompressInit.coreSpec.contract ∧
      specs.contracts lz4d.step = decompressStep.coreSpec.contract)
    (meets : OracleMeets oracle lz4d.Assumed)
    (starts : Reactor.start toolchain.width lz4d = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → Lz4dTraceOk trace :=
  Io.Reactor.prefixInvariant
    (init := ⟨decompressInit.Pre, decompressInit.Post⟩)
    (step := ⟨decompressStep.Pre, decompressStep.Post⟩)
    holds obligations contracts meets starts
    lz4d_traceObligations
    ⟨lz4dTraceOk_prefixClosed, lz4dTraceOk_nil, fun r t h => by
      dsimp only [lz4d.TraceInvariant] at h
      unfold Lz4dStateOk at h
      split at h
      · exact h
      · exact lz4dTraceOk_of_running h⟩

end Millipede.Examples.Lz4

mp unit
