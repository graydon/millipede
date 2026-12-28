module

public import Millipede.Examples.Gzip.Gzip
public import Millipede.Examples.Gzip.Deflate
public import Millipede.Examples.Gzip.GzipSpec
public import Millipede.Examples.Gzip.GzipEncodeProof
public import Millipede.Link.Traces
public import Millipede.Lib.Io

/-!
# gunzip and gzip

`gunzip` decompresses a gzip file from standard input to standard output. Its root holds a buffer
of input, the window of output and the reader `Gunzip` of `Millipede.Examples.Gzip.Gzip`. Each step
moves the unread input to the front of its buffer, fills the rest from standard input, lets
`readMember` decode what it can, writes out the bytes decoded with their CRC, and keeps the last
32768 of them for the copies of the next step. After a member's trailer it compares the CRC and
the length, and starts the next member when more input follows.

`gunzip` exits with status 0 when every member's trailer matches the bytes it wrote, with 1 when
the input is not a gzip file or ends early, and with 2 when a trailer does not match. It has
written the bytes before the fault by then, as a streaming decompressor does.

`gzip` compresses standard input into a gzip file of one member. It writes a header without a
name or a time, then for each 65535 bytes of input the block `packBlock` makes, and at the end of
the input an empty last block and the trailer. It keeps the bits of the last byte that a block
leaves unfinished in its root, so the next block continues that byte.

The programs read and write through `scripts/examples/bufio.c`, whose functions buffer 64 KiB in
each direction, and `mp_flush` writes out the output before each exit.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-- The root of `gunzip`. This is data. -/
public structure GunzipRoot where
  /-- the input not yet decoded -/
  inbuf : Arr UInt8 65536
  /-- the output, the last 32768 bytes of the previous steps first -/
  win : Arr UInt8 98304
  /-- the bytes a step writes out -/
  outbuf : Arr UInt8 65536
  /-- the reader -/
  g : Gunzip
  /-- the CRC of the current member's bytes written so far, before its final complement -/
  crc : UInt64
  /-- the number of the current member's bytes written so far -/
  size : UInt64
  deriving Data

/-- Pure semantic model of `GunzipRoot`, hiding the 64–96 KiB scratch buffers (`inbuf`,
`win`, `outbuf`). -/
public structure GunzipModel where
  /-- the reader -/
  g : Gunzip
  /-- the CRC of the current member's bytes written so far, before its final complement -/
  crc : UInt64
  /-- the number of the current member's bytes written so far -/
  size : UInt64

/-- Project `GunzipRoot` onto its pure semantic model `GunzipModel`, hiding the 64–96 KiB
scratch arrays (`inbuf`, `win`, `outbuf`). -/
@[expose] public def GunzipRoot.model (r : GunzipRoot) : GunzipModel :=
  ⟨r.g, r.crc, r.size⟩

/-- Model-level trace invariant for `gunzip`, parameterized by the buffer contents. -/
@[expose] public abbrev GunzipModel.StateOk (m : GunzipModel) (inbuf : Arr UInt8 65536)
    (win : Arr UInt8 98304) (trace : List Event) : Prop :=
  if m.g.phase.toNat ≤ 2 then GunzipRunning m.g.snap inbuf win m.crc m.size trace
  else GunzipTraceOk trace

mp extern c "mp_getbyte" getByte (fd : UInt64) stack 64 cost 64 : UInt64
mp extern c "mp_putbyte" putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64
mp extern c "mp_flush" flush (fd : UInt64) stack 64 cost 1024 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

private theorem natBytes_8_small {n : Nat} (hn : n < 256) :
    Memory.natBytes n 8 = [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0] := by
  have h0 : Memory.natBytes 0 7 = [0, 0, 0, 0, 0, 0, 0] := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt hn, h0]

private theorem pureEvents_flush {e : Event} (hname : e.call.name = .cfn "mp_flush") :
    PureEvents [e] [] [] :=
  ⟨by simp [NoExit, hname], by simp [writes, wroteOf, hname], by simp [reads, readOf, hname]⟩

private theorem windowSlice_add_one {win : Arr UInt8 98304} {lo i : Nat}
    (hlt : lo + i < 98304) :
    WindowSlice win lo (lo + (i + 1)) =
      WindowSlice win lo (lo + i) ++ [win[lo + i]] := by
  have hlen : win.toList.length = 98304 := by simp
  simp only [WindowSlice, Nat.add_sub_cancel_left]
  rw [List.take_add_one, List.getElem?_eq_getElem (by
    rw [List.length_drop, hlen]
    omega), List.getElem_drop, Vector.getElem_toList]
  rfl

private theorem u64_ofNat_toNat_nat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' hn

open Std.WP in
private theorem exit_triple_status (ctx : Core.Ctx) (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall 60) exit.sig [Data.toVal status] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (status.toNat < 256)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = .syscall 60 ∧
        (e.call.args = [status.toNat] ∨ e.call.args = [status.toNat, 0]))
      Lean.Order.bot := by
  apply Triple.intro
  intro hb
  have hbase := @Effect.extern_triple UInt64 ctx (.syscall 60) exit.sig
    [Data.toVal status] w (fun x : UInt64 => (Data.toVal x, []))
    (.syscall 60) (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.syscall 60) exit.sig [Data.toVal status] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        exit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, natBytes_8_small hb, Core.Layout.bytesToNat,
        Nat.mod_eq_of_lt hb, Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        exit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, rfl, ?_⟩
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [exit.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, natBytes_8_small hb, Core.Layout.bytesToNat,
      Nat.mod_eq_of_lt hb, Millipede.toNat_lt_u64] at hparams
    subst hparams
    exact Or.inr rfl
  · simp (disch := first | omega | decide) [exit.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
      Millipede.toNat_lt_u64] at hparams
    subst hparams
    exact Or.inl rfl

set_option mp.autoProve false in
mp def finish (status : UInt64) requires status < 256
    ensures ExitEventsStatus (UInt64.ofNat status) events [] [] : Unit := do
  let _ := flush 1
  let _ := exit status

mp prove finish by
  intro ctx _ w status
  have hf := flush.triple ctx
  have he := exit_triple_status ctx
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
-- Appends a byte of input to the buffer, which has room for it.
mp def pushByte (src : &mut (Arr UInt8 65536)) (p : &mut Positions) (x : UInt64)
    ensures (p.inPos.toNat ≤ p.inLen.toNat ∧ p.inLen.toNat < 65536) →
      inBufSlice src' p'.inPos.toNat p'.inLen.toNat =
        inBufSlice src p.inPos.toNat p.inLen.toNat ++ [(x % 256).toUInt8] ∧
      p'.inLen.toNat = p.inLen.toNat + 1 ∧
      p'.inPos = p.inPos ∧ p'.eof = p.eof ∧ p'.outPos = p.outPos ∧ p'.limit = p.limit :
    Unit := do
  if p.inLen < 65536 then
    src[p.inLen.toUsize] := (x % 256).toUInt8
    p.inLen := p.inLen + 1

mp prove pushByte by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    simp only [pushByte.Post, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
      Scalar.toNat_u64, Scalar.bound_u64, UInt64.toNat_mod, sizeMax_eq] at *
  all_goals try omega
  · intro ⟨hpos, hlen⟩
    have hadd : (p.inLen + 1).toNat = p.inLen.toNat + 1 := by
      simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : p.inLen.toNat + 1 < 2 ^ 64)]
    have hbx : ((x % 256 : UInt64).toUInt8) = (x.toNat % 256).toUInt8 :=
      UInt8.toNat_inj.mp (by
        simp [UInt64.toNat_toUInt8, UInt64.toNat_mod, UInt64.reduceToNat])
    refine ⟨?_, hadd, ?_, ?_, ?_, ?_⟩
    · rw [hadd]
      simpa [← hbx] using inBufSlice_pushByte hpos hlen ((x % 256 : UInt64).toUInt8)
    all_goals exact trivial

set_option mp.autoProve false in
-- Copies the `n` bytes of the window from `lo` to the front of `out`, and gives how many.
mp def stage (win : &(Arr UInt8 98304)) (lo : UInt64) (n : UInt64)
    (out : &mut (Arr UInt8 65536))
    ensures (lo ≤ 98304 ∧ n ≤ 98304 - lo ∧ n ≤ 65536) →
      result = n ∧
      out'.toList.take result = WindowSlice win lo (lo + n) : usize := do
  if lo > 98304 then return 0
  if n > 65536 then return 0
  if lo + n > 98304 then return 0
  let base := lo.toUsize
  let count := n.toUsize
  for i in 0...<min count 65536
      invariant pref suff =>
        (lo.toNat ≤ 98304 ∧ n.toNat ≤ 98304 - lo.toNat ∧ n.toNat ≤ 65536) →
        (suff ≠ [] → pref.length ≤ n.toNat) ∧
        (suff = [] → n.toNat ≤ pref.length) ∧
        out'.toList.take (min pref.length n.toNat) =
          WindowSlice win lo.toNat (lo.toNat + min pref.length n.toNat) do
    out[i] := win[base + i]
  return count

mp prove stage by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    simp only [stage.Post, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
      UInt64.reduceToNat, Scalar.toNat_u64, Scalar.bound_u64, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax_eq] at *
  all_goals try (
    intro ⟨hlo, hn, h65⟩
    omega)
  all_goals try (
    exfalso
    omega)
  all_goals try (
    rcases Range.split_usize ‹_› with ⟨_, _⟩
    exfalso
    omega)
  · refine ⟨fun _ => by simp, fun he => ?_, by simp [WindowSlice]⟩
    have hlen := congrArg List.length he
    simp [Millipede.length_range_usize 65536] at hlen
  · rcases Range.split_usize ‹_› with ⟨hsp1, hsp2⟩
    have hinv :=
      ‹lo.toNat ≤ 98304 ∧ n.toNat ≤ 98304 - lo.toNat ∧ n.toNat ≤ 65536 → _›
    intro hb
    obtain ⟨hle, _, htake⟩ := hinv hb
    have hle' : pref.length ≤ n.toNat := hle (by simp)
    have hlen : ({ lo := 0, hi := 65536 } : Range usize).toList.length = 65536 :=
      Millipede.length_range_usize 65536
    have hmin1 : min 65536 n.toNat = n.toNat := by omega
    have hmin2 : min pref.length n.toNat = n.toNat := by omega
    refine ⟨fun hs => by simp at hs, fun _ => by omega, ?_⟩
    simpa [hlen, hmin1, hmin2] using htake
  · rcases Range.split_usize ‹_› with ⟨hsp1, hsp2⟩
    have hinv :=
      ‹lo.toNat ≤ 98304 ∧ n.toNat ≤ 98304 - lo.toNat ∧ n.toNat ≤ 65536 → _›
    intro hb
    obtain ⟨hle, _, htake⟩ := hinv hb
    have hle' : pref.length ≤ n.toNat := hle (by simp)
    have hmin1 : min (pref.length + 1) n.toNat = pref.length + 1 := by omega
    have hmin2 : min pref.length n.toNat = pref.length := by omega
    refine ⟨fun _ => by
      simp
      omega, fun hs => ?_, ?_⟩
    · subst hs
      simp only [List.length_nil, Nat.add_zero] at hsp2
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [List.length_append, List.length_singleton, hmin1]
      rw [hmin2] at htake
      rw [← hsp1] at htake ⊢
      rw [take_set_succ_vec _ (by omega : i < 65536), htake,
        ← windowSlice_add_one (by omega : lo.toNat + i < 98304)]
  · have hinv :=
      ‹lo.toNat ≤ 98304 ∧ n.toNat ≤ 98304 - lo.toNat ∧ n.toNat ≤ 65536 → _›
    intro hb
    obtain ⟨-, _, htake⟩ := hinv hb
    have hlen : ({ lo := 0, hi := 65536 } : Range usize).toList.length = 65536 :=
      Millipede.length_range_usize 65536
    have hmin : min 65536 n.toNat = n.toNat := by omega
    refine ⟨trivial, ?_⟩
    simpa [hlen, hmin] using htake

-- Whether the input has been read to its end.
mp def drained (g : &Gunzip)
    ensures result = (g.pos.eof && (g.pos.inPos == g.pos.inLen) &&
      decide (g.z.bits.count.toNat < 8)) : Bool :=
  g.pos.eof && g.pos.inPos == g.pos.inLen && g.z.bits.count < 8

open Std.WP in
private theorem putByte_triple (ctx : Core.Ctx) (fd b : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.externC "mp_putbyte") putByte.sig
        [Data.toVal fd, Data.toVal b] w fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (fd = 1 ∧ b.toNat < 256)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [])
      Lean.Order.bot := by
  apply Triple.intro
  rintro ⟨rfl, hb⟩
  have h1 : Memory.natBytes 1 8 = [1, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hbase := @Effect.extern_triple UInt64 ctx (.externC "mp_putbyte") putByte.sig
    [Data.toVal (1 : UInt64), Data.toVal b] w (fun x : UInt64 => (Data.toVal x, []))
    (.cfn "mp_putbyte") (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.cfn "mp_putbyte") putByte.sig
      [Data.toVal (1 : UInt64), Data.toVal b] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        putByte.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, UInt64.toNat_one, h1, natBytes_8_small hb,
        Core.Layout.bytesToNat, Nat.mod_eq_of_lt hb,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        putByte.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, pureEvents_putByte rfl ?_⟩
  have hbu : b.toUInt8.toNat = b.toNat := by
    simp [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hb]
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [putByte.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, UInt64.toNat_one, h1, natBytes_8_small hb,
      Core.Layout.bytesToNat, Nat.mod_eq_of_lt hb,
      Millipede.toNat_lt_u64] at hparams
    subst hparams
    simp [hbu]
  · simp (disch := first | omega | decide) [putByte.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
      Millipede.toNat_lt_u64] at hparams
    subst hparams
    simp [hbu]

set_option mp.autoProve false in
-- Writes `k` bytes (at most 65536) from `buf` to standard output.
private mp def emitOut (buf : &(Arr UInt8 65536)) (k : usize)
    ensures PureEvents events (buf.toList.take (min k 65536)) [] : Unit := do
  for i in 0...<min k 65536 invariant pref _ =>
      PureEvents events (buf.toList.take (min pref.length k)) [] do
    let _ := putByte 1 buf[i].toUInt64

mp prove emitOut by
  intro ctx _ w buf k
  have hp := putByte_triple ctx
  have hp_post : ∀ (fd b : UInt64) (w : World) (v : UInt64 × World),
      Effect.call ctx (.externC "mp_putbyte") putByte.sig [Data.toVal fd, Data.toVal b] w
        (fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))) = some v →
      fd = 1 ∧ b.toNat < 256 → ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [] :=
    fun fd b w v hx hpre => Triple.post_of_eq_some v (hp fd b w) (fun _ => hpre) hx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitOut, emitOut.Pre, emitOut.Post, Millipede.Branch.arm_spec,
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
    have := Range.split_usize hsplit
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
      simp only [Op.idx, dif_pos (by omega : i < 65536), pure, Option.some.injEq] at hidx
      subst hidx
      simp only [pure, Option.some.injEq, Loop.Step.next.injEq, Prod.mk.injEq] at hstep
      obtain ⟨e, hew, hpe⟩ := hp_post 1 _ _ _ hcall ⟨rfl, UInt8.toNat_lt _⟩
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      have hlt' : pref.length < buf.toList.length := by
        simp [Vector.length_toList]
        omega
      have htake : buf.toList.take (min (pref.length + 1) k) =
          buf.toList.take (min pref.length k) ++ [buf[pref.length]] := by
        rw [show min (pref.length + 1) k = pref.length + 1 by omega,
          show min pref.length k = pref.length by omega,
          List.take_add_one, List.getElem?_eq_getElem hlt']
        rfl
      refine ⟨trivial, ev ++ [e], by simp [← hstep.1, hew, hw], ?_⟩
      have hbu8 : ∀ b : UInt8, b.toUInt64.toUInt8 = b :=
        fun b => UInt8.toNat_inj.mp (by simp)
      rw [List.length_append, List.length_singleton, htake]
      simpa [hsp.1, hbu8] using pureEvents_append hinv hpe
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : k ≤ i
    · rw [if_pos (by simp [hc])] at hite
      simp only [Millipede.Branch.arm, pure, Option.some.injEq, Loop.Step.brk.injEq,
        Prod.mk.injEq] at hite
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      refine ⟨trivial, ev, hite.1 ▸ hw, ?_⟩
      simpa [Millipede.length_range_usize, show min 65536 k = k by omega,
        show min pref.length k = k by omega] using hinv
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨_, -, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨_, -, hstep⟩
      simp only [pure, Option.some.injEq] at hstep
      cases hstep
  case loop_step.i =>
    exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, -, ev, hew, hpe⟩ := hinv
    refine ⟨ev, hew, ?_⟩
    simpa [emitOut.Post, Millipede.length_range_usize, Nat.min_comm] using hpe

set_option mp.autoProve false in
-- Moves unread input to the front of `inbuf` and fills the rest from standard input.
private mp def fillInput (inbuf : &mut (Arr UInt8 65536)) (p : &mut Positions)
    ensures (p.inPos.toNat ≤ p.inLen.toNat ∧ p.inLen.toNat ≤ 65536) →
      ∃ newlyRead : List UInt8,
        PureEvents events [] newlyRead ∧
        p'.inLen.toNat ≤ 65536 ∧ p'.inPos.toNat ≤ p'.inLen.toNat ∧
        p'.inPos = 0 ∧ p'.outPos = p.outPos ∧ p'.limit = p.limit ∧
        inBufSlice inbuf' p'.inPos.toNat p'.inLen.toNat =
          inBufSlice inbuf p.inPos.toNat p.inLen.toNat ++ newlyRead : Unit := do
  compact (&mut inbuf) (&mut p)
  for _ in 0...<65536 invariant _ _ =>
      (p.inPos.toNat ≤ p.inLen.toNat ∧ p.inLen.toNat ≤ 65536) →
      ∃ newlyRead : List UInt8,
        PureEvents events [] newlyRead ∧
        p'.inLen.toNat ≤ 65536 ∧ p'.inPos.toNat ≤ p'.inLen.toNat ∧
        p'.inPos = p.inPos ∧ p'.outPos = p.outPos ∧ p'.limit = p.limit ∧
        inBufSlice inbuf' p'.inPos.toNat p'.inLen.toNat =
          inBufSlice inbuf p.inPos.toNat p.inLen.toNat ++ newlyRead do
    if p.eof || p.inLen >= 65536 then break
    let x := getByte 0
    if x > 255 then
      p.eof := true
      break
    pushByte (&mut inbuf) (&mut p) x

mp prove fillInput by
  intro ctx _ w inbuf p
  have hget := getByte.triple ctx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [fillInput, fillInput.Pre, fillInput.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hget, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
    · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  all_goals try exact trivial
  all_goals
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      UInt64.reduceToNat, Scalar.toNat_usize] at *
  all_goals try omega
  · refine ⟨?_, [], by simp, fun ⟨hinp, hlen⟩ => ?_⟩
    · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
    · exact ⟨[], by simpa using pureEvents_nil, hlen, hinp, trivial, trivial, trivial, by simp⟩
  · obtain ⟨htr, -, ev, hw, hst⟩ :=
      ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    exact ⟨htr, ev, hw, hst⟩
  · obtain ⟨-, -, ev, hw, hst⟩ :=
      ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    obtain ⟨e, hew, hname, hres⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_getbyte" ∧ _›
    have hgt : ¬ e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    refine ⟨?_, ev ++ [e], by simp [hew, hw], fun hb => ?_⟩
    · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
    · obtain ⟨nr, hpe, hlen, hinp, hp0, hout, hlim, hsl⟩ := hst hb
      exact ⟨nr, by simpa using pureEvents_append hpe (pureEvents_getByte_eof hname hgt),
        hlen, hinp, hp0, hout, hlim, hsl⟩
  · obtain ⟨-, -, ev, hw, hst⟩ :=
      ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    obtain ⟨e, hew, hname, hres⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_getbyte" ∧ _›
    have hcond := ‹(if _ = true then Branch.arm _ _ else Branch.arm _ _) = some _›
    split at hcond
    · simp [Millipede.Branch.arm, pure] at hcond
      subst hcond
      contradiction
    · simp [Millipede.Branch.arm, pure] at hcond
      subst hcond
      simp only [decide_eq_true_eq, Nat.not_le] at *
      have hlt : e.answer.result % 2 ^ 64 < 256 := by
        have : (255 : UInt64).toNat = 255 := rfl
        omega
      refine ⟨?_, ev ++ [e], by simp [hew, hw], fun hb => ?_⟩
      · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
      · obtain ⟨nr, hpe, _, hinp, hp0, hout, hlim, hsl⟩ := hst hb
        obtain ⟨hpush_sl, hpush_len, hpush_pos, _, hpush_out, hpush_lim⟩ :=
          ‹pushByte.Post _ _ _ _ _ _› ⟨hinp, by omega⟩
        have hbyte : ∀ y : UInt64, y.toNat = e.answer.result % 2 ^ 64 →
            (y.toNat % 256).toUInt8 = (e.answer.result % 2 ^ 64).toUInt8 := fun y hy =>
          UInt8.toNat_inj.mp (by simp [Nat.mod_eq_of_lt hlt, hy])
        refine ⟨nr ++ [(e.answer.result % 2 ^ 64).toUInt8],
          by simpa using pureEvents_append hpe (pureEvents_getByte_byte hname hlt),
          by omega, ?_, hpush_pos.trans hp0, hpush_out.trans hout, hpush_lim.trans hlim, ?_⟩
        · rw [hpush_pos]
          omega
        · rw [hpush_sl, hsl, List.append_assoc, hbyte _ hres]
  · obtain ⟨-, -, ev, hw, hst⟩ :=
      ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    refine ⟨ev, hw, fun hb => ?_⟩
    obtain ⟨hsl_c, hlen_c, hinp_c, _, hout_c, hlim_c⟩ := ‹compact.Post _ _ _ _ _› hb
    obtain ⟨nr, hpe, hlen, hinp, hp0, hout, hlim, hsl⟩ :=
      hst ⟨by simp [hinp_c], by omega⟩
    refine ⟨nr, hpe, hlen, hinp, hp0.trans hinp_c, hout.trans hout_c, hlim.trans hlim_c, ?_⟩
    simpa [hsl_c, hinp_c] using hsl

set_option mp.autoProve false in
-- Peeks one more byte when `inPos = inLen` and `eof = false` after a valid member trailer.
private mp def peekMore (inbuf : &mut (Arr UInt8 65536)) (p : &mut Positions)
    ensures (p.inPos.toNat = p.inLen.toNat ∧ p.inLen.toNat ≤ 65536) →
      p'.outPos = p.outPos ∧ p'.limit = p.limit ∧
      ((p'.eof = true ∧ p'.inPos = p'.inLen ∧ PureEvents events [] []) ∨
       (∃ b : UInt8, PureEvents events [] [b] ∧ p'.inLen.toNat ≤ 65536 ∧
         p'.inPos.toNat ≤ p'.inLen.toNat ∧ p'.inPos = 0 ∧
         inBufSlice inbuf' p'.inPos.toNat p'.inLen.toNat = [b])) : Unit := do
  let x := getByte 0
  if x > 255 then
    p.eof := true
  else
    compact (&mut inbuf) (&mut p)
    pushByte (&mut inbuf) (&mut p) x

mp prove peekMore by
  intro ctx _ w inbuf p
  have hget := getByte.triple ctx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  vcgen [peekMore, peekMore.Pre, peekMore.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hget, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  all_goals
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
  · obtain ⟨e, hw, hname, hres⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_getbyte" ∧ _›
    have hgt : ¬ e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    refine ⟨[e], hw, fun ⟨heq, _⟩ =>
      ⟨rfl, rfl, Or.inl ⟨rfl, ?_, pureEvents_getByte_eof hname hgt⟩⟩⟩
    exact UInt64.toNat_inj.mp heq
  · obtain ⟨e, hw, hname, hres⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_getbyte" ∧ _›
    have hlt : e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    refine ⟨[e], hw, fun ⟨heq, h65⟩ => ?_⟩
    obtain ⟨hc_sl, hc_len, hc_pos, _, hc_out, hc_lim⟩ :=
      ‹compact.Post _ _ _ _ _› ⟨by omega, h65⟩
    obtain ⟨hp_sl, hp_len, hp_pos, _, hp_out, hp_lim⟩ :=
      ‹pushByte.Post _ _ _ _ _ _› ⟨by simp [hc_pos], by omega⟩
    have hnil : inBufSlice inbuf p.inPos.toNat p.inLen.toNat = [] := by
      simp [inBufSlice, heq]
    refine ⟨hp_out.trans hc_out, hp_lim.trans hc_lim,
      Or.inr ⟨(e.answer.result % 2 ^ 64).toUInt8, pureEvents_getByte_byte hname hlt,
        by omega, by simp [hp_pos, hc_pos], hp_pos.trans hc_pos, ?_⟩⟩
    rw [hp_sl, hc_pos, UInt64.toNat_zero, hc_sl, hnil, List.nil_append]
    congr 1
    exact UInt8.toNat_inj.mp (by simp [Nat.mod_eq_of_lt hlt, hres])

-- The trace invariant of `gunzip`: `GunzipRunning` while reading (`phase ≤ 2`), `GunzipTraceOk`
-- once finished (`phase > 2`).
@[expose] public def GunzipStateOk (r : GunzipRoot) (trace : List Event) : Prop :=
  if r.g.phase.toNat ≤ 2 then GunzipRunning r.g.snap r.inbuf r.win r.crc r.size trace
  else GunzipTraceOk trace

/-- `GunzipStateOk` factors through `GunzipRoot.model` (`GunzipModel.StateOk`). -/
public theorem gunzipStateOk_eq_model (r : GunzipRoot) (trace : List Event) :
    GunzipStateOk r trace = r.model.StateOk r.inbuf r.win trace :=
  rfl

open Std.WP in
private theorem emitOut_core_triple (ctx : Core.Ctx)
    (hspec : emitOut.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitOut"))
    (buf : Arr UInt8 65536) (k : usize) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitOut")
        emitOut.sig [Data.toVal buf, Data.toVal k] w fun b : PUnit => (Data.toVal b, []))
      (k < 2 ^ 32)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ emitOut.Post buf k v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple
      (vals := fun x : Arr UInt8 65536 × usize => [Data.toVal x.1, Data.toVal x.2])
      hspec (fun _ _ _ => Subsingleton.elim _ _) (buf, k) w)
    (fun hk => ⟨by
        unfold emitOut.Pre
        exact hk,
      by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, emitOut.sig, Core.Sig.admitsArgs, Core.admitsArgList,
         Core.Ty.admitsPassed, Bool.and_true, Bool.true_and, Core.Ty.admits_scalar_iff,
         Core.Scalar.size, Millipede.Data.toVal_usize]
      exact ⟨k, rfl, Millipede.Effect.lt_pow_bits _ hk⟩⟩)
    (fun _ h => h)

set_option mp.autoProve false in
-- Emits newly decoded bytes, updates CRC and size, and slides the window.
private mp def stepOut (r : &mut GunzipRoot) (lo : UInt64)
    ensures (lo ≤ r.g.pos.outPos.toNat ∧ r.g.pos.outPos.toNat ≤ 98304 ∧
        r.g.pos.outPos.toNat - lo ≤ 65536) →
      r'.g.phase = r.g.phase ∧ r'.g.head = r.g.head ∧ r'.g.z = r.g.z ∧
      r'.g.want = r.g.want ∧ r'.inbuf = r.inbuf ∧
      (∀ hist : List UInt8, WindowMatches hist r.g.pos.outPos.toNat r.win →
        WindowMatches hist r'.g.pos.outPos.toNat r'.win ∧
        r'.g.pos.outPos.toNat ≤ 32768 ∧
        r'.g.pos.limit.toNat = r'.g.pos.outPos.toNat + 65536 ∧
        r'.g.pos.inPos = r.g.pos.inPos ∧ r'.g.pos.inLen = r.g.pos.inLen ∧
        r'.g.pos.eof = r.g.pos.eof) ∧
      (let added := WindowSlice r.win lo r.g.pos.outPos.toNat
       PureEvents events added [] ∧
       r'.crc.toNat = (crcFold r.crc added).toNat ∧
       r'.size.toNat = (r.size.toNat + added.length) % 2 ^ 64) : Unit := do
  let hi := r.g.pos.outPos
  if lo > hi then return
  if hi > 98304 then return
  if hi - lo > 65536 then return
  let n := hi - lo
  r.crc := crcRange (&r.win) lo hi r.crc
  r.size := r.size +% n
  let k := stage (&r.win) lo n (&mut r.outbuf)
  emitOut (&r.outbuf) k
  slide (&mut r.win) (&mut r.g.pos)

mp prove stepOut by
  intro ctx hm w
  have he := emitOut_core_triple ctx
    (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitOut"
      emitOut.coreSpec (by simp [stepOut.specs]))
  mp_vcgen [he]
  all_goals try exact trivial
  all_goals
    simp only [stepOut.Post, emitOut.Post, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      UInt64.reduceToNat, Scalar.toNat_u64] at *
  all_goals
    try (
      exfalso
      omega)
  all_goals
    try (
      refine ⟨[], by simp, fun ⟨hlo, hhi, hdiff⟩ => ?_⟩
      try rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlo)] at *
      exfalso
      omega)
  · have hlo : lo.toNat ≤ _ := Nat.le_of_not_lt ‹¬ _ < lo.toNat›
    have hhi : _ ≤ 98304 := Nat.le_of_not_lt ‹¬ 98304 < _›
    have hn := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlo)
    rw [hn] at h_else_3
    obtain ⟨hk, -⟩ := h_stage ⟨by omega, by
        rw [hn]
        omega,
      by
        rw [hn]
        omega⟩
    omega
  · obtain ⟨ev, hev, hpe⟩ := ‹∃ ev, _ ∧ PureEvents ev _ []›
    refine ⟨ev, hev, fun ⟨hlo, hhi, hdiff⟩ => ?_⟩
    have hn : (_ - lo).toNat = _ - lo.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlo)
    have hcrc := h_crcRange ⟨hlo, hhi, hdiff⟩
    obtain ⟨hk, hst_take⟩ := h_stage ⟨by omega, by
        rw [hn]
        omega,
      by
        rw [hn]
        omega⟩
    have hslide := h_slide hhi
    refine ⟨trivial, trivial, trivial, trivial, trivial, hslide, ?_, ?_, ?_⟩
    · rw [← Nat.add_sub_of_le hlo, ← hn, ← hst_take]
      rw [Nat.min_eq_left (by omega)] at hpe
      exact hpe
    · simpa [u64_ofNat_toNat_nat_lt (UInt64.toNat_lt _)] using hcrc
    · rw [UInt64.toNat_add, hn]
      refine congrArg (· % 2 ^ 64) (congrArg (_ + ·) ?_)
      simp only [WindowSlice, List.length_take, List.length_drop, Vector.length_toList]
      omega

set_option mp.autoProve false in
public mp def gunzipInit (r : &mut GunzipRoot)
    ensures GunzipStateOk r' events : Unit := do
  startMember (&mut r.g)
  r.g.z.bits := ⟨0, 0, true⟩
  r.g.pos := ⟨0, 0, false, 0, 65536⟩
  r.crc := 4294967295
  r.size := 0
  let _ := flush 1

mp prove gunzipInit by
  intro ctx _ w r
  have hf := flush.triple ctx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  vcgen [gunzipInit, gunzipInit.Pre, gunzipInit.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hf, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  · obtain ⟨e, hew, hname, -⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_flush" ∧ _›
    refine ⟨[e], hew, ?_⟩
    obtain ⟨hp, hhs, _, _, _, _, _, hblk, hk, _⟩ := ‹startMember.Post _ _ _›
    unfold gunzipInit.Post GunzipStateOk
    dsimp only
    dsimp only at hp hhs hblk
    dsimp only [Gunzip.snap]
    rw [if_pos (by simp [hp, phaseHeader])]
    refine gunzipRunning_init ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl (pureEvents_flush hname)
    · simp [hp, phaseHeader]
    · simp [hhs]
    · simp [hhs]
    · simp [hhs]
    · simp [hblk, modeHeader]
    · exact hk
    all_goals rfl

private theorem phase_le_two_of_ne {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (hm : MemberStateInv st win p) (hne3 : st.phase ≠ gPhaseError)
    (hne4 : st.phase ≠ gPhaseCheck) : st.phase.toNat ≤ 2 := by
  rcases hm with ⟨-, h⟩
  by_cases h0 : st.phase = gPhaseHeader
  · simp [h0, gPhaseHeader]
  by_cases h1 : st.phase = gPhaseData
  · simp [h1, gPhaseData]
  by_cases h2 : st.phase = gPhaseTrailer
  · simp [h2, gPhaseTrailer]
  simp [h0, h1, h2, hne4] at h
  exact absurd h.1 hne3

private theorem gunzipStep_eof_stopped_absurd {st_in st1 : GzSnap}
    {inbuf1 : Arr UInt8 65536} {win1 : Arr UInt8 98304} {p0 p1 : Phase}
    (hrm : ReadMemberPostOf st_in st1 inbuf1 win1 p0 p1)
    (hlim : st_in.limit.toNat = st_in.outPos.toNat + 65536)
    (heof : st1.eof = true) (hhi : st1.outPos = st_in.outPos)
    (hle : st1.phase.toNat ≤ 2) : False := by
  obtain ⟨heof1, _, hlim1, _, _, _, _, _, _, hstop, -⟩ := hrm
  rcases hstop with hgt | ⟨hb, _⟩ | hlt
  · omega
  · rw [← heof1, heof] at hb
    simp at hb
  · rw [hlim1, hhi, hlim] at hlt
    omega

private theorem unseenBits_ne_nil_of_slice_or_bits {inbuf : Arr UInt8 65536} {st : GzSnap}
    (hle : st.inLen.toNat ≤ 65536)
    (h : st.inPos.toNat < st.inLen.toNat ∨ 8 ≤ st.z.bits.count.toNat) :
    unseenBits inbuf st ≠ [] := by
  apply length_stream_pos_of
  rcases h with hlt | h8
  · left
    intro heq
    have hlen := congrArg List.length heq
    have hbuf : inbuf.toList.length = 65536 := by simp
    simp [inBufSlice, List.length_take, List.length_drop, hbuf] at hlen
    omega
  · exact Or.inr h8

private theorem u64_beq_true {a b : UInt64} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem u64_beq_false {a b : UInt64} (h : ¬(a == b) = true) : a ≠ b :=
  fun heq => h (beq_iff_eq.mpr heq)

private theorem u64_val_beq_true {x : UInt64} {n : Nat}
    (h : (↑x.toBitVec.toFin == n) = true) (hn : n < 2 ^ 64) : x = UInt64.ofNat n :=
  UInt64.toNat_inj.mp ((beq_iff_eq.mp h).trans (by simp [Nat.mod_eq_of_lt hn]))

private theorem u64_val_beq_false {x : UInt64} {n : Nat}
    (h : ¬(↑x.toBitVec.toFin == n) = true) (hn : n < 2 ^ 64) : x ≠ UInt64.ofNat n :=
  fun heq => h (beq_iff_eq.mpr (by
    rw [heq]
    simp [Nat.mod_eq_of_lt hn]))

private theorem cond_and_arm {a b : Bool} {p : Bool × PUnit}
    (h : (if a = true then Branch.arm "then" (pure (b, PUnit.unit))
          else Branch.arm "else" (pure (false, PUnit.unit))) = some p) :
    p = (a && b, PUnit.unit) := by
  cases a <;> simp [Millipede.Branch.arm, pure] at h <;> exact h.symm

set_option mp.autoProve false in
public mp def gunzipStep (r : &mut GunzipRoot)
    ensures GunzipStateOk r trace → GunzipStateOk r' (trace ++ events) : Unit := do
  if r.g.phase > phaseTrailer then return
  fillInput (&mut r.inbuf) (&mut r.g.pos)
  let lo := r.g.pos.outPos
  let before := r.g.pos.inPos
  readMember (&mut r.g) (&r.inbuf) (&mut r.win)
  let hi := r.g.pos.outPos
  stepOut (&mut r) lo
  let mut status : UInt64 := 256
  if r.g.phase == phaseError then
    status := 1
  else if r.g.phase == phaseCheck then
    status := verdict (&r.g.want) r.crc r.size
    if status == 0 then
      if !r.g.pos.eof && r.g.pos.inPos == r.g.pos.inLen && r.g.z.bits.count < 8 then
        peekMore (&mut r.inbuf) (&mut r.g.pos)
      if !drained (&r.g) then
        status := 256
        startMember (&mut r.g)
        r.crc := 4294967295
        r.size := 0
  else if r.g.pos.eof && hi == lo && r.g.pos.inPos == before then
    -- nothing more can be decoded, so the input ended inside a member
    r.g.phase := phaseError
    status := 1
  if status < 256 then finish status

open Std.WP in
private theorem fillInput_core_triple (ctx : Core.Ctx)
    (hspec : fillInput.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.fillInput"))
    (inbuf : Arr UInt8 65536) (p : Positions) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.fillInput")
        fillInput.sig [Data.toVal inbuf, Data.toVal p] w
        fun b : PUnit × Arr UInt8 65536 × Positions =>
          (Data.toVal b.1, [Data.toVal b.2.1, Data.toVal b.2.2]))
      True
      (fun v =>
        ∃ ev, v.2 = w ++ ev ∧ fillInput.Post inbuf p v.1.1 v.1.2.1 v.1.2.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple
      (vals := fun x : Arr UInt8 65536 × Positions => [Data.toVal x.1, Data.toVal x.2])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h.2.1 h.2.2))
      (inbuf, p) w)
    (fun _ => ⟨trivial, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, fillInput.sig, Core.Sig.admitsArgs, Core.admitsArgList,
         Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

open Std.WP in
private theorem stepOut_core_triple (ctx : Core.Ctx)
    (hspec : stepOut.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.stepOut"))
    (r : GunzipRoot) (lo : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.stepOut")
        stepOut.sig [Data.toVal r, Data.toVal lo] w
        fun b : PUnit × GunzipRoot => (Data.toVal b.1, [Data.toVal b.2]))
      True
      (fun v => ∃ ev, v.2 = w ++ ev ∧ stepOut.Post r lo v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple
      (vals := fun x : GunzipRoot × UInt64 => [Data.toVal x.1, Data.toVal x.2])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) h.2)
      (r, lo) w)
    (fun _ => ⟨trivial, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, stepOut.sig, Core.Sig.admitsArgs, Core.admitsArgList,
         Core.Ty.admitsPassed, Bool.and_true, Bool.true_and, Core.Ty.admits_scalar_iff,
         Core.Scalar.size, Millipede.Data.toVal_u64]
      exact ⟨lo.toNat, rfl, lo.toNat_lt⟩⟩)
    (fun _ h => h)

open Std.WP in
private theorem peekMore_core_triple (ctx : Core.Ctx)
    (hspec : peekMore.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.peekMore"))
    (inbuf : Arr UInt8 65536) (p : Positions) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.peekMore")
        peekMore.sig [Data.toVal inbuf, Data.toVal p] w
        fun b : PUnit × Arr UInt8 65536 × Positions =>
          (Data.toVal b.1, [Data.toVal b.2.1, Data.toVal b.2.2]))
      True
      (fun v =>
        ∃ ev, v.2 = w ++ ev ∧ peekMore.Post inbuf p v.1.1 v.1.2.1 v.1.2.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple
      (vals := fun x : Arr UInt8 65536 × Positions => [Data.toVal x.1, Data.toVal x.2])
      hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h.2.1 h.2.2))
      (inbuf, p) w)
    (fun _ => ⟨trivial, by
      simp (disch := mp_admits_disch) only
        [↓ Millipede.Data.admits_of_fits, peekMore.sig, Core.Sig.admitsArgs, Core.admitsArgList,
         Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

open Std.WP in
private theorem finish_core_triple (ctx : Core.Ctx)
    (hspec : finish.coreSpec.Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finish"))
    (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finish")
        finish.sig [Data.toVal status] w fun b : PUnit => (Data.toVal b, []))
      (finish.Pre status)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ finish.Post status v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun s => [Data.toVal s])
      hspec (fun _ _ _ => Subsingleton.elim _ _) status w)
    (fun hpre => ⟨hpre, by
      simp [finish.sig, Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed,
        Core.Ty.admits_scalar_iff, Core.Scalar.size, Millipede.Data.toVal_u64,
        Millipede.toNat_lt_u64]⟩)
    (fun _ h => h)

private theorem gunzip_step_exit {st0 st_in st1 : GzSnap}
    {inbuf0 inbuf1 : Arr UInt8 65536} {win0 win1 : Arr UInt8 98304}
    {crc0 crc1 size0 size1 status : UInt64}
    {trace events1 events2 events3 events4 : List Event}
    {newlyRead1 w2 : List UInt8} {p0 p1 : Phase}
    {pastMember : Bool} {prefixOut curOut : List UInt8}
    (hr : GunzipRunning st0 inbuf0 win0 crc0 size0 trace)
    (hpast : GunzipRunningAt st0 inbuf0 win0 crc0 size0 trace pastMember prefixOut curOut p0)
    (hpe1 : PureEvents events1 [] newlyRead1)
    (hrm : ReadMemberPostOf st_in st1 inbuf1 win1 p0 p1)
    (hsame : SameNonInput st0 st_in)
    (hus1 : unseenBits inbuf1 st_in = unseenBits inbuf0 st0 ++ Spec.bitsOf newlyRead1)
    (hpe2 : PureEvents events2 w2 [])
    (hcrc1 : st1.phase ≠ gPhaseError →
      crc1.toNat = (crcFold crc0 (WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat)).toNat ∧
      size1.toNat =
        (size0.toNat +
          (WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat).length) % 2 ^ 64)
    (hpe3 : PureEvents events3 [] [])
    (hex4 : ExitEventsStatus status events4 [] [])
    (hexit_branch :
      (st1.phase = gPhaseError ∧ status = 1) ∨
      (st1.phase = gPhaseCheck ∧
        ¬ (st1.wantCrc.toNat = (crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
           st1.wantSize.toNat = size1.toNat % 2 ^ 32) ∧
        status = 2) ∨
      (st1.phase = gPhaseCheck ∧
        st1.wantCrc.toNat = (crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
        st1.wantSize.toNat = size1.toNat % 2 ^ 32 ∧
        status = 0 ∧ st1.inPos = st1.inLen ∧ st1.z.bits.count.toNat < 8 ∧
        w2 = WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat)) :
    GunzipTraceOk (trace ++ events1 ++ events2 ++ events3 ++ events4) :=
  gunzipRunning_step_exit hr hpast hsame hus1 hpe1 hrm hpe2 hcrc1 hpe3 hex4 hexit_branch

private theorem gunzip_step_continue {st0 st_in st1 st2 : GzSnap}
    {inbuf0 inbuf1 inbuf2 : Arr UInt8 65536} {win0 win1 win2 : Arr UInt8 98304}
    {crc0 crc1 size0 size1 : UInt64} {trace events1 events2 events3 : List Event}
    {newlyRead1 newlyRead2 added : List UInt8} {p0 p1 : Phase}
    {pastMember : Bool} {prefixOut curOut : List UInt8}
    (hr : GunzipRunning st0 inbuf0 win0 crc0 size0 trace)
    (hpast : GunzipRunningAt st0 inbuf0 win0 crc0 size0 trace pastMember prefixOut curOut p0)
    (hpe1 : PureEvents events1 [] newlyRead1)
    (hrm : ReadMemberPostOf st_in st1 inbuf1 win1 p0 p1)
    (hsame : SameNonInput st0 st_in)
    (h1len : st_in.inLen.toNat ≤ 65536) (h1pos : st_in.inPos.toNat ≤ st_in.inLen.toNat)
    (hus1 : unseenBits inbuf1 st_in = unseenBits inbuf0 st0 ++ Spec.bitsOf newlyRead1)
    (hne_err : st1.phase ≠ gPhaseError)
    (hadded : added = WindowSlice win1 st_in.outPos.toNat st1.outPos.toNat)
    (hpe2 : PureEvents events2 added [])
    (hcrc1 : crc1.toNat = (crcFold crc0 added).toNat)
    (hsize1 : size1.toNat = (size0.toNat + added.length) % 2 ^ 64)
    (hpe3 : PureEvents events3 [] newlyRead2)
    (hcont_branch :
      (st1.phase = gPhaseCheck ∧
        st1.wantCrc.toNat = (crc1.toNat ^^^ 4294967295) % 2 ^ 32 ∧
        st1.wantSize.toNat = size1.toNat % 2 ^ 32 ∧
        unseenBits inbuf2 st2 ≠ [] ∧
        st2.inLen.toNat ≤ 65536 ∧ st2.inPos.toNat ≤ st2.inLen.toNat ∧
        st2.phase = gPhaseHeader ∧ st2.headState = 0 ∧ st2.headFlg = 0 ∧ st2.headSkip = 0 ∧
        st2.z.block = ⟨modeHeader, false, 0⟩ ∧ CodesInv st2.z.codes ∧
        st2.z.bits = st1.z.bits ∧
        st2.outPos = 0 ∧ st2.limit = 65536 ∧
        ∀ tail : List UInt8,
          unseenBits inbuf2 st2 ++ Spec.bitsOf tail =
            unseenBits inbuf1 st1 ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail) ∨
      (st1.phase.toNat ≤ 2 ∧
        st2.phase = st1.phase ∧ st2.headState = st1.headState ∧ st2.headFlg = st1.headFlg ∧
        st2.headSkip = st1.headSkip ∧ st2.z = st1.z ∧
        st2.inPos = st1.inPos ∧ st2.inLen = st1.inLen ∧ st2.eof = st1.eof ∧
        st2.wantCrc = st1.wantCrc ∧ st2.wantSize = st1.wantSize ∧
        st2.outPos.toNat ≤ 32768 ∧ st2.limit.toNat = st2.outPos.toNat + 65536 ∧
        inbuf2 = inbuf1 ∧ newlyRead2 = [] ∧ events3 = [] ∧
        WindowMatches p1.hist st2.outPos.toNat win2)) :
    GunzipRunning st2 inbuf2 win2
      (if st1.phase = gPhaseCheck then 4294967295 else crc1)
      (if st1.phase = gPhaseCheck then 0 else size1)
      (trace ++ events1 ++ events2 ++ events3) :=
  gunzipRunning_step_continue hr hpast hsame h1len h1pos hus1 hpe1 hrm hne_err hadded hpe2 hcrc1
    hsize1 hpe3 hcont_branch

mp prove gunzipStep by
  intro ctx hm _
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hfill := fillInput_core_triple ctx
    (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.fillInput"
      fillInput.coreSpec (by simp [gunzipStep.specs]))
  have hstep := stepOut_core_triple ctx
    (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.stepOut"
      stepOut.coreSpec (by simp [gunzipStep.specs]))
  have hpeek := peekMore_core_triple ctx
    (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.peekMore"
      peekMore.coreSpec (by simp [gunzipStep.specs]))
  have hfin := finish_core_triple ctx
    (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finish"
      finish.coreSpec (by simp [gunzipStep.specs]))
  mp_vcgen [hfill, hstep, hpeek, hfin, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
      List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try exact ⟨_, rfl⟩
  all_goals try exact ⟨_, ‹_ = _ ++ _›⟩
  · refine ⟨[], rfl, fun hok => ?_⟩
    unfold GunzipStateOk at hok ⊢
    have hgt : ¬r.g.phase.toNat ≤ 2 := by
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_then
      omega
    simpa [hgt] using hok
  · simpa [finish.Pre, Scalar.toNat_u64, UInt64.lt_iff_toNat_lt] using
      ‹decide (_ < 256) = true›
  all_goals subst_vars
  refine ⟨_, by
      simp only [List.append_assoc]
      rfl,
    fun hok => ?_⟩
  rotate_left
  refine ⟨_, by
      simp only [List.append_assoc]
      rfl,
    fun hok => ?_⟩
  all_goals
    simp only [← List.append_assoc]
    have hle0 : r.g.phase.toNat ≤ 2 := by
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_else
      omega
    unfold GunzipStateOk at hok
    rw [if_pos hle0] at hok
    rcases hok with
      ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut, curOut, p0, hpast⟩
    try dsimp only [Gunzip.snap] at hinLen0 hinPos0 houtPos0 hlim0 hph0
    obtain ⟨newlyRead1, hpe1, h1len, h1pos, -, hp1_out, hp1_lim, h1sl⟩ :=
      ‹fillInput.Post _ _ _ _ _ _ _ _› ⟨hinPos0, hinLen0⟩
    have hus1_raw := congrArg (BitBuf.stream · r.g.z.bits) h1sl
    rw [stream_append_bitsOf] at hus1_raw
    have hrm_top := ‹readMember.Post _ _ _ _ _ _›
    obtain ⟨p1, hrm⟩ := hrm_top h1len h1pos
      (by
        try dsimp only [Gunzip.snap]
        rw [hp1_lim]
        omega)
      (by
        try dsimp only [Gunzip.snap]
        rw [hp1_out, hp1_lim]
        omega)
      hle0 p0
      (memberStateInv_sameNonInput (st0 := r.g.snap)
        (by simp [SameNonInput, Gunzip.snap, hp1_out, hp1_lim])
        hpast.2.2.2.2.1)
    have hrm_fields := hrm
    obtain ⟨heof1, hinL1, hlim1, hinpos1, h0in1, hout01, houtlim1, hminv1, -, hstop1, -⟩ :=
      hrm_fields
    try dsimp only [Gunzip.snap] at heof1 hinL1 hlim1 hinpos1 h0in1 hout01 houtlim1
    obtain ⟨hph1_eq, hhd1_eq, hz1_eq, hw1_eq, hib1_eq, hslide1, hpe2, hcrc1, hsize1⟩ :=
      ‹stepOut.Post _ _ _ _ _ _ _› ⟨hout01,
        by
          try dsimp only
          rw [hlim1, hp1_lim] at houtlim1
          omega,
        by
          try dsimp only
          rw [hp1_out]
          rw [hlim1, hp1_lim] at houtlim1
          omega⟩
    have hcond :=
      ‹(if (_ == 4) = true then Branch.arm "then" _ else Branch.arm "else" _) = some _›
    split at hcond
    · rename_i hph4_eq
      simp only [Millipede.Branch.arm, pure, Option.some.injEq, Prod.mk.injEq] at hcond
      obtain ⟨hw_nil, heq_out⟩ := hcond
      have hr2_eq := congrArg (fun p : PUnit × GunzipRoot × UInt64 => p.2.1) heq_out
      have hst_eq := congrArg (fun p : PUnit × GunzipRoot × UInt64 => p.2.2) heq_out
      try dsimp only at hr2_eq hst_eq
      have hev3_nil := List.self_eq_append_right.mp hw_nil
      try (
        exfalso
        apply ‹¬decide (_ < 256) = true›
        rw [← hst_eq]
        simp [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat])
      all_goals
        have hex := ‹ExitEventsStatus _ _ _ _›
        rw [← hst_eq, UInt64.ofNat_toNat] at hex
        rw [← hr2_eq]
        have hph4 := u64_val_beq_true hph4_eq (by decide)
        unfold GunzipStateOk
        rw [if_neg (by
          try dsimp only [Gunzip.snap]
          rw [hph4]
          decide)]
        rw [hev3_nil]
        exact gunzip_step_exit (crc1 := 0) (size1 := 0)
          ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut, curOut,
            p0, hpast⟩
          hpast hpe1 hrm ⟨rfl, rfl, rfl, rfl, rfl, hp1_out, hp1_lim, rfl, rfl⟩
          (by simpa [unseenBits, Gunzip.snap] using hus1_raw)
          hpe2 (fun hne => absurd (by
            try dsimp only [Gunzip.snap]
            rw [← hph1_eq, hph4]
            all_goals rfl) hne)
          pureEvents_nil hex (Or.inl ⟨by
            try dsimp only [Gunzip.snap]
            rw [← hph1_eq, hph4]
            all_goals rfl, rfl⟩)
    · rename_i hph4_ne
      try dsimp only [Millipede.Branch.arm, Effect.bindJoin] at hcond
      rcases Option.bind_eq_some_iff.mp hcond with ⟨⟨w_a, pa_u, r_a, st_a⟩, hcond1, hrest1⟩
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hrest1
      obtain ⟨hwa_eq, hpa_eq⟩ := hrest1
      have hpa2 := congrArg (fun p : PUnit × GunzipRoot × UInt64 => p.2.1) hpa_eq
      have hpa3 := congrArg (fun p : PUnit × GunzipRoot × UInt64 => p.2.2) hpa_eq
      try dsimp only at hpa2 hpa3
      have hph4_ne' := u64_val_beq_false hph4_ne (by decide)
      have hwm1 := memberStateInv_window hminv1 (fun heq => by
        try dsimp only [Gunzip.snap] at heq
        exact hph4_ne' (by
          rw [hph1_eq, heq]
          decide))
      obtain ⟨hwm_slide, hout_le32, hlim_eq, hinp_eq, hinL_eq, heof_eq⟩ := hslide1 _ hwm1
      split at hcond1
      · rename_i hph3_eq
        have hph3_eq' := u64_beq_true hph3_eq
        try dsimp only [Millipede.Branch.arm] at hcond1
        rcases Option.bind_eq_some_iff.mp hcond1 with ⟨v_res, hv, hcond2⟩
        have hv_post :=
          Millipede.Triple.post_of_eq_some v_res (verdict.spec _ _ _) (fun _ => trivial) hv
        try dsimp only [verdict.Post] at hv_post
        try dsimp only [Effect.bindJoin] at hcond2
        rcases Option.bind_eq_some_iff.mp hcond2 with
          ⟨⟨w_b, pb_u, r_b, st_b⟩, hcond3, hrest2⟩
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hrest2
        obtain ⟨hwb_eq, -, hpb2, hpb3⟩ := hrest2
        split at hcond3
        · rename_i hv0_eq
          have hv0 := u64_beq_true hv0_eq
          rw [hv0] at hv_post
          split at hv_post
          rotate_left
          · simp at hv_post
          rename_i hmatch_cond
          rcases Eq.mp (Bool.and_eq_true _ _) hmatch_cond with ⟨hc1, hc2⟩
          have hc1' := beq_iff_eq.mp hc1
          have hc2' := beq_iff_eq.mp hc2
          try dsimp only [Millipede.Branch.arm] at hcond3
          rcases Option.bind_eq_some_iff.mp hcond3 with ⟨p1_b, hp1_b, hcond4⟩
          rcases Option.bind_eq_some_iff.mp hcond4 with ⟨p2_b, hp2_b, hcond5⟩
          have hp1_eq := cond_and_arm hp1_b
          have hp2_eq := cond_and_arm hp2_b
          rw [hp1_eq] at hp2_eq
          try dsimp only at hp2_eq
          try dsimp only [Effect.bindJoin] at hcond5
          rcases Option.bind_eq_some_iff.mp hcond5 with
            ⟨⟨w_c, pc_u, r_c⟩, hpeek_arm, hrest_d⟩
          rcases Option.bind_eq_some_iff.mp hrest_d with ⟨d_res, hd, hfin_arm⟩
          have hd_post :=
            Millipede.Triple.post_of_eq_some d_res (drained.spec _) (fun _ => trivial) hd
          try dsimp only [drained.Post] at hd_post
          try dsimp only [Effect.bindJoin] at *
          cases hpb_peek : p2_b.1
          · rw [hpb_peek] at hpeek_arm
            simp only [Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
              Prod.mk.injEq] at hpeek_arm
            obtain ⟨hwc_eq, -, hrc_eq⟩ := hpeek_arm
            split at hfin_arm
            · rename_i hdr_false
              rcases Option.bind_eq_some_iff.mp hfin_arm with
                ⟨⟨_, r_f, st_f⟩, hsm_do, hfin_pure⟩
              rcases Option.bind_eq_some_iff.mp hsm_do with ⟨⟨_, g_next⟩, hsm, hsm_pure⟩
              have hsm_post :=
                Millipede.Triple.post_of_eq_some (PUnit.unit, g_next) (startMember.spec _)
                  (fun _ => trivial) hsm
              try dsimp only [startMember.Post] at hsm_post
              simp only [pure, Option.some.injEq, Prod.mk.injEq] at hsm_pure hfin_pure
              obtain ⟨-, hrb0, hstb0⟩ := hsm_pure
              obtain ⟨hwc_fin, -, hrb1, hstb1⟩ := hfin_pure
              have hrb_fin := hrb0.trans hrb1
              have hstb_fin := hstb0.trans hstb1
              have hev3_nil := List.self_eq_append_right.mp
                (hwc_eq.trans (hwc_fin.trans (hwb_eq.trans hwa_eq)))
              have hst256 := hstb_fin.trans (hpb3.trans hpa3)
              try (
                exfalso
                have ht := ‹decide (_ < 256) = true›
                rw [← hst256] at ht
                revert ht
                decide)
              all_goals
                have hnot_dr : (!d_res) = true := hdr_false
                rw [hd_post, Bool.not_eq_true'] at hnot_dr
                have hp2_false := (congrArg Prod.fst hp2_eq).symm.trans hpb_peek
                have hr2_eq := hpa2.symm.trans (hpb2.symm.trans hrb_fin.symm)
                rw [hr2_eq, hev3_nil]
                obtain ⟨hsm_ph, hsm_hd, hsm_out, hsm_lim, hsm_inp, hsm_inl, _, hsm_blk, hsm_cod,
                  hsm_bit⟩ := hsm_post
                unfold GunzipStateOk
                rw [if_pos (by
                  try dsimp only [Gunzip.snap]
                  rw [hsm_ph, phaseHeader]
                  decide)]
                have hr_cont := gunzip_step_continue (st2 := g_next.snap)
                  (inbuf2 := r_c.inbuf) (win2 := r_c.win)
                  ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut, curOut,
                    p0, hpast⟩
                  hpast hpe1 hrm ⟨rfl, rfl, rfl, rfl, rfl, hp1_out, hp1_lim, rfl, rfl⟩
                  h1len h1pos (by simpa [unseenBits, Gunzip.snap] using hus1_raw)
                  (fun heq => by
                    try dsimp only [Gunzip.snap] at heq
                    exact hph4_ne' (by
                      rw [hph1_eq, heq]
                      decide))
                  rfl hpe2 hcrc1 hsize1 pureEvents_nil
                  (Or.inl ⟨by
                    try dsimp only [Gunzip.snap]
                    rw [← hph1_eq, hph3_eq']
                    all_goals rfl,
                    by
                      simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                        hc1',
                    by
                      simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                        hc2',
                    by
                      apply unseenBits_ne_nil_of_slice_or_bits (by
                        try dsimp only [Gunzip.snap]
                        rw [hsm_inl, ← hrc_eq, hinL_eq, hinL1]
                        exact h1len)
                      try dsimp only [Gunzip.snap]
                      rw [hsm_inp, hsm_inl, hsm_bit, ← hrc_eq, hinp_eq, hinL_eq, hz1_eq]
                      by_cases hin_eq : r_c.g.pos.inPos = r_c.g.pos.inLen
                      · right
                        rw [← hz1_eq, hrc_eq]
                        cases heof : r_c.g.pos.eof
                        · rw [← hrc_eq] at heof hin_eq ⊢
                          simp only [heof, hin_eq, Bool.not_false, Bool.true_and, beq_self_eq_true,
                            decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
                            Nat.not_lt] at hp2_false
                          exact hp2_false
                        · simp only [heof, hin_eq, Bool.true_and, beq_self_eq_true,
                            decide_eq_false_iff_not, Nat.not_lt] at hnot_dr
                          exact hnot_dr
                      · left
                        rw [← hinp_eq, ← hinL_eq, hrc_eq]
                        exact Nat.lt_of_le_of_ne
                          (by
                            rw [← hrc_eq, hinp_eq, hinL_eq]
                            exact hinpos1)
                          (fun h => hin_eq (UInt64.toNat_inj.mp h)),
                    by
                      try dsimp only [Gunzip.snap]
                      rw [hsm_inl, ← hrc_eq, hinL_eq, hinL1]
                      exact h1len,
                    by
                      try dsimp only [Gunzip.snap]
                      rw [hsm_inp, hsm_inl, ← hrc_eq, hinp_eq, hinL_eq]
                      exact hinpos1,
                    by
                      try dsimp only [Gunzip.snap]
                      exact hsm_ph,
                    by
                      try dsimp only [Gunzip.snap]
                      rw [hsm_hd]
                      all_goals rfl,
                    by
                      try dsimp only [Gunzip.snap]
                      rw [hsm_hd]
                      all_goals rfl,
                    by
                      try dsimp only [Gunzip.snap]
                      rw [hsm_hd]
                      all_goals rfl,
                    by
                      try dsimp only [Gunzip.snap]
                      exact hsm_blk,
                    by
                      try dsimp only [Gunzip.snap]
                      exact hsm_cod,
                    by
                      try dsimp only [Gunzip.snap]
                      rw [hsm_bit, ← hrc_eq, hz1_eq],
                    by
                      try dsimp only [Gunzip.snap]
                      exact hsm_out,
                    by
                      try dsimp only [Gunzip.snap]
                      exact hsm_lim,
                    fun tail => by
                      simp only [unseenBits, Gunzip.snap, hsm_inp, hsm_inl, hsm_bit, ← hrc_eq,
                        hib1_eq, hinp_eq, hinL_eq, hz1_eq, Spec.bitsOf, List.flatMap_nil,
                        List.append_nil]⟩)
                rw [if_pos (by
                  try dsimp only [Gunzip.snap]
                  rw [← hph1_eq, hph3_eq']
                  all_goals rfl)] at hr_cont
                rw [if_pos (by
                  try dsimp only [Gunzip.snap]
                  rw [← hph1_eq, hph3_eq']
                  all_goals rfl)] at hr_cont
                exact hr_cont
            · rename_i hdr_true
              rcases Option.bind_eq_some_iff.mp hfin_arm with
                ⟨⟨_, r_f, st_f⟩, hp_f, hfin_pure⟩
              simp only [pure, Option.some.injEq, Prod.mk.injEq] at hp_f hfin_pure
              obtain ⟨-, hrf_eq, hstf_eq⟩ := hp_f
              obtain ⟨hwc_fin, -, hrb1, hstb1⟩ := hfin_pure
              have hrb_fin := hrf_eq.trans hrb1
              have hstb_fin := hstf_eq.trans hstb1
              have hev3_nil := List.self_eq_append_right.mp
                (hwc_eq.trans (hwc_fin.trans (hwb_eq.trans hwa_eq)))
              have hst0 := hpa3.symm.trans (hpb3.symm.trans (hstb_fin.symm.trans hv0))
              try (
                exfalso
                apply ‹¬decide (_ < 256) = true›
                rw [hst0]
                decide)
              all_goals
                have hex := ‹ExitEventsStatus _ _ _ _›
                rw [hst0] at hex
                have hdr_eq : d_res = true := by
                  cases d_res <;> simp at hdr_true ⊢
                rw [hd_post, ← hrc_eq] at hdr_eq
                rcases Eq.mp (Bool.and_eq_true _ _) hdr_eq with ⟨hdr_p1, hdr_p2⟩
                rcases Eq.mp (Bool.and_eq_true _ _) hdr_p1 with ⟨-, hdr_in⟩
                have hr2_eq :=
                  hpa2.symm.trans (hpb2.symm.trans (hrb_fin.symm.trans hrc_eq.symm))
                rw [hr2_eq, hev3_nil]
                unfold GunzipStateOk
                rw [if_neg (by
                  try dsimp only [Gunzip.snap]
                  rw [hph3_eq']
                  decide)]
                exact gunzip_step_exit
                  ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut, curOut,
                    p0, hpast⟩
                  hpast hpe1 hrm ⟨rfl, rfl, rfl, rfl, rfl, hp1_out, hp1_lim, rfl, rfl⟩
                  (by simpa [unseenBits, Gunzip.snap] using hus1_raw) hpe2
                  (fun _ => ⟨hcrc1, hsize1⟩) pureEvents_nil hex
                  (Or.inr (Or.inr ⟨by
                    try dsimp only [Gunzip.snap]
                    rw [← hph1_eq, hph3_eq']
                    all_goals rfl,
                    by
                      simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                        hc1',
                    by
                      simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                        hc2',
                    rfl,
                    by
                      try dsimp only [Gunzip.snap]
                      rw [← hinp_eq, ← hinL_eq]
                      exact u64_beq_true hdr_in,
                    by
                      try dsimp only [Gunzip.snap]
                      rw [← hz1_eq]
                      simpa [UInt64.lt_iff_toNat_lt] using hdr_p2, rfl⟩))
          · rw [hpb_peek] at hpeek_arm
            try dsimp only [Millipede.Branch.arm] at hpeek_arm
            rcases Option.bind_eq_some_iff.mp hpeek_arm with
              ⟨⟨p_pk, w_pk⟩, hpk_call, hpk_pure⟩
            have hpk_tr :=
              Millipede.Triple.post_of_eq_some (p_pk, w_pk) (hpeek _ _ _)
                (fun _ => trivial) hpk_call
            obtain ⟨ev_pk, hw_pk, hpk_post⟩ := hpk_tr
            have hp2_true := (congrArg Prod.fst hp2_eq).symm.trans hpb_peek
            rcases Eq.mp (Bool.and_eq_true _ _) hp2_true with ⟨hp2_a, hp2_b⟩
            rcases Eq.mp (Bool.and_eq_true _ _) hp2_a with ⟨-, hp2_in⟩
            have hp2_in' := u64_beq_true hp2_in
            obtain ⟨-, -, hpk_cases⟩ := hpk_post
              ⟨congrArg UInt64.toNat hp2_in', by
                rw [hinL_eq, hinL1]
                exact h1len⟩
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at hpk_pure
            obtain ⟨hwc_eq, -, hrc_eq⟩ := hpk_pure
            rcases hpk_cases with ⟨heof_pk, hin_pk, hpe_pk⟩ |
                ⟨b_pk, hpe_pk, hlen_pk, hinpos_pk, hin0_pk, hsl_pk⟩
            · split at hfin_arm
              · exfalso
                rename_i hdr_false
                have hdr_v : d_res = false := by cases d_res <;> simp at hdr_false ⊢
                rw [hd_post, ← hrc_eq] at hdr_v
                try dsimp only at hdr_v
                try dsimp only at heof_pk hin_pk
                rw [heof_pk, hin_pk] at hdr_v
                simp only [Bool.true_and, beq_self_eq_true, decide_eq_false_iff_not,
                  Nat.not_lt] at hdr_v
                simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
                  decide_eq_true_eq] at hp2_b
                omega
              · rename_i hdr_true
                rcases Option.bind_eq_some_iff.mp hfin_arm with
                  ⟨⟨_, r_f, st_f⟩, hp_f, hfin_pure⟩
                simp only [pure, Option.some.injEq, Prod.mk.injEq] at hp_f hfin_pure
                obtain ⟨-, hrf_eq, hstf_eq⟩ := hp_f
                obtain ⟨hwc_fin, -, hrb1, hstb1⟩ := hfin_pure
                have hrb_fin := hrf_eq.trans hrb1
                have hstb_fin := hstf_eq.trans hstb1
                have hev3_pk := List.append_cancel_left
                  (hw_pk.symm.trans (hwc_eq.trans (hwc_fin.trans (hwb_eq.trans hwa_eq))))
                have hst0 := hpa3.symm.trans (hpb3.symm.trans (hstb_fin.symm.trans hv0))
                try (
                  exfalso
                  apply ‹¬decide (_ < 256) = true›
                  rw [hst0]
                  decide)
                all_goals
                  have hex := ‹ExitEventsStatus _ _ _ _›
                  rw [hst0] at hex
                  have hr2_eq := hpa2.symm.trans (hpb2.symm.trans hrb_fin.symm)
                  rw [hr2_eq, ← hrc_eq, ← hev3_pk]
                  unfold GunzipStateOk
                  rw [if_neg (by
                    try dsimp only [Gunzip.snap]
                    rw [hph3_eq']
                    decide)]
                  exact gunzip_step_exit
                    ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut,
                      curOut, p0, hpast⟩
                    hpast hpe1 hrm ⟨rfl, rfl, rfl, rfl, rfl, hp1_out, hp1_lim, rfl, rfl⟩
                    (by simpa [unseenBits, Gunzip.snap] using hus1_raw) hpe2
                    (fun _ => ⟨hcrc1, hsize1⟩) hpe_pk hex
                    (Or.inr (Or.inr ⟨by
                      try dsimp only [Gunzip.snap]
                      rw [← hph1_eq, hph3_eq']
                      all_goals rfl,
                      by
                        simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                          hc1',
                      by
                        simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                          hc2',
                      rfl,
                      by
                        try dsimp only [Gunzip.snap]
                        rw [← hinp_eq, ← hinL_eq]
                        exact hp2_in',
                      by
                        try dsimp only [Gunzip.snap]
                        rw [← hz1_eq]
                        simpa [UInt64.lt_iff_toNat_lt] using hp2_b, rfl⟩))
            · try dsimp only at hlen_pk hinpos_pk hin0_pk hsl_pk
              split at hfin_arm
              · rename_i hdr_false
                rcases Option.bind_eq_some_iff.mp hfin_arm with
                  ⟨⟨_, r_f, st_f⟩, hsm_do, hfin_pure⟩
                rcases Option.bind_eq_some_iff.mp hsm_do with ⟨⟨_, g_next⟩, hsm, hsm_pure⟩
                have hsm_post :=
                  Millipede.Triple.post_of_eq_some (PUnit.unit, g_next) (startMember.spec _)
                    (fun _ => trivial) hsm
                try dsimp only [startMember.Post] at hsm_post
                simp only [pure, Option.some.injEq, Prod.mk.injEq] at hsm_pure hfin_pure
                obtain ⟨-, hrb0, hstb0⟩ := hsm_pure
                obtain ⟨hwc_fin, -, hrb1, hstb1⟩ := hfin_pure
                have hrb_fin := hrb0.trans hrb1
                have hstb_fin := hstb0.trans hstb1
                have hev3_pk := List.append_cancel_left
                  (hw_pk.symm.trans (hwc_eq.trans (hwc_fin.trans (hwb_eq.trans hwa_eq))))
                have hst256 := hstb_fin.trans (hpb3.trans hpa3)
                try (
                  exfalso
                  have ht := ‹decide (_ < 256) = true›
                  rw [← hst256] at ht
                  revert ht
                  decide)
                all_goals
                  obtain ⟨hsm_ph, hsm_hd, hsm_out, hsm_lim, hsm_inp, hsm_inl, _, hsm_blk, hsm_cod,
                    hsm_bit⟩ := hsm_post
                  have hlen1 := congrArg List.length hsl_pk
                  have hbuf : p_pk.2.1.toList.length = 65536 := by simp [Vector.length_toList]
                  simp [inBufSlice, hin0_pk, hbuf, List.length_take] at hlen1
                  have hr2_eq := hpa2.symm.trans (hpb2.symm.trans hrb_fin.symm)
                  rw [hr2_eq, ← hev3_pk]
                  unfold GunzipStateOk
                  rw [if_pos (by
                    try dsimp only [Gunzip.snap]
                    rw [hsm_ph, phaseHeader]
                    decide)]
                  have hr_cont := gunzip_step_continue (st2 := g_next.snap)
                    (inbuf2 := r_c.inbuf) (win2 := r_c.win)
                    ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut,
                      curOut, p0, hpast⟩
                    hpast hpe1 hrm ⟨rfl, rfl, rfl, rfl, rfl, hp1_out, hp1_lim, rfl, rfl⟩
                    h1len h1pos (by simpa [unseenBits, Gunzip.snap] using hus1_raw)
                    (fun heq => by
                      try dsimp only [Gunzip.snap] at heq
                      exact hph4_ne' (by
                        rw [hph1_eq, heq]
                        decide))
                    rfl hpe2 hcrc1 hsize1 hpe_pk
                    (Or.inl ⟨by
                      try dsimp only [Gunzip.snap]
                      rw [← hph1_eq, hph3_eq']
                      all_goals rfl,
                      by
                        simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                          hc1',
                      by
                        simpa [Gunzip.snap, hw1_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl] using
                          hc2',
                      by
                        apply unseenBits_ne_nil_of_slice_or_bits (by
                          try dsimp only [Gunzip.snap]
                          rw [hsm_inl, ← hrc_eq]
                          exact hlen_pk)
                        left
                        try dsimp only [Gunzip.snap]
                        rw [hsm_inp, hsm_inl, ← hrc_eq]
                        try dsimp only
                        rw [hin0_pk, UInt64.toNat_zero]
                        omega,
                      by
                        try dsimp only [Gunzip.snap]
                        rw [hsm_inl, ← hrc_eq]
                        exact hlen_pk,
                      by
                        try dsimp only [Gunzip.snap]
                        rw [hsm_inp, hsm_inl, ← hrc_eq]
                        exact hinpos_pk,
                      by
                        try dsimp only [Gunzip.snap]
                        exact hsm_ph,
                      by
                        try dsimp only [Gunzip.snap]
                        rw [hsm_hd]
                        all_goals rfl,
                      by
                        try dsimp only [Gunzip.snap]
                        rw [hsm_hd]
                        all_goals rfl,
                      by
                        try dsimp only [Gunzip.snap]
                        rw [hsm_hd]
                        all_goals rfl,
                      by
                        try dsimp only [Gunzip.snap]
                        exact hsm_blk,
                      by
                        try dsimp only [Gunzip.snap]
                        exact hsm_cod,
                      by
                        try dsimp only [Gunzip.snap]
                        rw [hsm_bit, ← hrc_eq, hz1_eq],
                      by
                        try dsimp only [Gunzip.snap]
                        exact hsm_out,
                      by
                        try dsimp only [Gunzip.snap]
                        exact hsm_lim,
                      fun tail => by
                        have hin1_eq := hp2_in'
                        rw [hinp_eq, hinL_eq] at hin1_eq
                        rw [unseenBits]
                        try dsimp only [Gunzip.snap]
                        rw [hsm_inp, hsm_inl, hsm_bit, ← hrc_eq, ← hz1_eq]
                        try dsimp only
                        rw [hsl_pk, ← List.nil_append [b_pk], stream_append_bitsOf]
                        simp [unseenBits, inBufSlice, hin1_eq, List.append_assoc]⟩)
                  rw [if_pos (by
                    try dsimp only [Gunzip.snap]
                    rw [← hph1_eq, hph3_eq']
                    all_goals rfl)] at hr_cont
                  rw [if_pos (by
                    try dsimp only [Gunzip.snap]
                    rw [← hph1_eq, hph3_eq']
                    all_goals rfl)] at hr_cont
                  exact hr_cont
              · exfalso
                rename_i hdr_true
                have hdr_v : d_res = true := by cases d_res <;> simp at hdr_true ⊢
                rw [hd_post, ← hrc_eq] at hdr_v
                try dsimp only at hdr_v
                have hlen1 := congrArg List.length hsl_pk
                have hbuf : p_pk.2.1.toList.length = 65536 := by simp [Vector.length_toList]
                simp [inBufSlice, hin0_pk, hbuf, List.length_take] at hlen1
                rcases Eq.mp (Bool.and_eq_true _ _) hdr_v with ⟨hdr_p1, -⟩
                rcases Eq.mp (Bool.and_eq_true _ _) hdr_p1 with ⟨-, hdr_in⟩
                have hin_eq := u64_beq_true hdr_in
                have h01 := congrArg UInt64.toNat hin_eq
                rw [hin0_pk, UInt64.toNat_zero] at h01
                omega
        · rename_i hv0_ne
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at hcond3
          obtain ⟨hw_nil, -, hrb_eq, hstb_eq⟩ := hcond3
          have hv2 : v_res = 2 := by
            split at hv_post
            · rw [show v_res = 0 from UInt64.toNat_inj.mp (by simpa using hv_post)] at hv0_ne
              simp at hv0_ne
            · exact UInt64.toNat_inj.mp (by simpa using hv_post)
          have hev3_nil := List.self_eq_append_right.mp (hw_nil.trans (hwb_eq.trans hwa_eq))
          have hst2 := hpa3.symm.trans (hpb3.symm.trans (hstb_eq.symm.trans hv2))
          try (
            exfalso
            apply ‹¬decide (_ < 256) = true›
            rw [hst2]
            decide)
          all_goals
            have hex := ‹ExitEventsStatus _ _ _ _›
            rw [hst2] at hex
            have hr2_eq := hpa2.symm.trans (hpb2.symm.trans hrb_eq.symm)
            rw [hr2_eq, hev3_nil]
            unfold GunzipStateOk
            rw [if_neg (by
              try dsimp only [Gunzip.snap]
              rw [hph3_eq']
              decide)]
            exact gunzip_step_exit
              ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut, curOut,
                p0, hpast⟩
              hpast hpe1 hrm ⟨rfl, rfl, rfl, rfl, rfl, hp1_out, hp1_lim, rfl, rfl⟩
              (by simpa [unseenBits, Gunzip.snap] using hus1_raw) hpe2
              (fun _ => ⟨hcrc1, hsize1⟩) pureEvents_nil hex
              (Or.inr (Or.inl ⟨by
                try dsimp only [Gunzip.snap]
                rw [← hph1_eq, hph3_eq']
                all_goals rfl,
                fun ⟨h1, h2⟩ => by
                  try dsimp only [Gunzip.snap] at h1 h2
                  simp [hw1_eq, h1, h2, show (2 ^ 32 : Nat) = 4294967296 from rfl] at hv_post
                  rw [show v_res = 0 from UInt64.toNat_inj.mp (by simpa using hv_post)] at hv0_ne
                  simp at hv0_ne,
                rfl⟩))
      · rename_i hph3_ne
        have hph3_ne' := u64_beq_false hph3_ne
        have hph1_le2 := phase_le_two_of_ne hminv1
          (fun heq => by
            try dsimp only [Gunzip.snap] at heq
            exact hph4_ne' (by
              rw [hph1_eq, heq]
              decide))
          (fun heq => by
            try dsimp only [Gunzip.snap] at heq
            exact hph3_ne' (by
              rw [hph1_eq, heq]
              all_goals rfl))
        try dsimp only [Millipede.Branch.arm] at hcond1
        rcases Option.bind_eq_some_iff.mp hcond1 with ⟨p1_e, hp1_e, hcond2_e⟩
        rcases Option.bind_eq_some_iff.mp hcond2_e with ⟨p2_e, hp2_e, hcond3_e⟩
        have hp1_eq := cond_and_arm hp1_e
        have hp2_eq := cond_and_arm hp2_e
        rw [hp1_eq] at hp2_eq
        try dsimp only at hp2_eq
        split at hcond3_e
        · exfalso
          rename_i hstop_eq
          have hstop_all := (congrArg Prod.fst hp2_eq).symm.trans hstop_eq
          rcases Eq.mp (Bool.and_eq_true _ _) hstop_all with ⟨hp_s1, -⟩
          rcases Eq.mp (Bool.and_eq_true _ _) hp_s1 with ⟨hp_e, hp_o⟩
          exact gunzipStep_eof_stopped_absurd hrm
            (by
              try dsimp only [Gunzip.snap]
              rw [hp1_lim, hp1_out]
              omega)
            (by
              try dsimp only [Gunzip.snap]
              exact heof_eq ▸ hp_e)
            (by
              try dsimp only [Gunzip.snap]
              exact u64_beq_true hp_o)
            hph1_le2
        · rename_i hstop_ne
          rcases Option.bind_eq_some_iff.mp hcond3_e with ⟨⟨pu_s, r_s, st_s⟩, hp_s, hfin_e⟩
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at hp_s hfin_e
          obtain ⟨-, hrb0, hstb0⟩ := hp_s
          obtain ⟨hwa2_eq, -, hrb1, hstb1⟩ := hfin_e
          have hrb_eq := hrb0.trans hrb1
          have hev3_nil := List.self_eq_append_right.mp (hwa2_eq.trans hwa_eq)
          have hst256 := hstb0.trans (hstb1.trans hpa3)
          try (
            exfalso
            have ht := ‹decide (_ < 256) = true›
            rw [← hst256] at ht
            revert ht
            decide)
          all_goals
            have hr2_eq := hpa2.symm
            rw [hrb_eq] at hph1_eq hhd1_eq hz1_eq hw1_eq hib1_eq hout_le32 hlim_eq
            rw [hrb_eq] at hinp_eq hinL_eq heof_eq hwm_slide hcrc1 hsize1 hph3_ne' hph4_ne'
            rw [hr2_eq, hev3_nil]
            unfold GunzipStateOk
            rw [if_pos (by
              try dsimp only [Gunzip.snap]
              rw [hph1_eq]
              exact hph1_le2)]
            have hr_cont := gunzip_step_continue (st2 := r_a.g.snap)
              (inbuf2 := r_a.inbuf) (win2 := r_a.win)
              ⟨hno, hinLen0, hinPos0, houtPos0, hlim0, hph0, pastMember, prefixOut, curOut,
                p0, hpast⟩
              hpast hpe1 hrm ⟨rfl, rfl, rfl, rfl, rfl, hp1_out, hp1_lim, rfl, rfl⟩
              h1len h1pos (by simpa [unseenBits, Gunzip.snap] using hus1_raw)
              (fun heq => by
                try dsimp only [Gunzip.snap] at heq
                exact hph4_ne' (by
                  rw [hph1_eq, heq]
                  decide))
              rfl hpe2 hcrc1 hsize1 pureEvents_nil
              (Or.inr ⟨hph1_le2,
                by
                  try dsimp only [Gunzip.snap]
                  exact hph1_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact congrArg GzHeader.state hhd1_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact congrArg GzHeader.flg hhd1_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact congrArg GzHeader.skip hhd1_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact hz1_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact hinp_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact hinL_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact heof_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact congrArg Trailer.crc hw1_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact congrArg Trailer.size hw1_eq,
                by
                  try dsimp only [Gunzip.snap]
                  exact hout_le32,
                by
                  try dsimp only [Gunzip.snap]
                  exact hlim_eq,
                hib1_eq, rfl, rfl, hwm_slide⟩)
            rw [if_neg (fun heq => hph3_ne' (by
              try dsimp only [Gunzip.snap] at heq
              rw [hph1_eq, heq]
              all_goals rfl))] at hr_cont
            rw [if_neg (fun heq => hph3_ne' (by
              try dsimp only [Gunzip.snap] at heq
              rw [hph1_eq, heq]
              all_goals rfl))] at hr_cont
            exact hr_cont

mp program gunzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.BitReader, Millipede.Lib.Crc32,
  Millipede.Examples.Lz4.Lz4Encode, Millipede.Examples.Gzip.Huffman,
  Millipede.Examples.Gzip.Inflate, Millipede.Examples.Gzip.Gzip,
  Millipede.Examples.Gzip.Deflate]
  (root : GunzipRoot) init gunzipInit step gunzipStep
  trace (fun r t => GunzipStateOk r t)
  invariant fun _ => True

/-- The trace invariant of `gunzip` holds: `gunzipInit` writes no payload yet into the running
state, and `gunzipStep` moves either to the next running state or to `GunzipTraceOk` on exit. -/
public theorem gunzip_traceObligations : gunzip.TraceObligations where
  establishes _ _ _ _ _ _ post := post
  preserves _ _ _ _ _ inv _ _ post := post inv
  enables _ _ _ := trivial

open Link Sim in
/-- Where the headline theorem holds of `gunzip`, its sources meet their obligations, the
contracts of its reactor are those of `gunzipInit` and `gunzipStep`, and the oracle meets
`gunzip.Assumed`, every prefix of the compiled program's trace meets `GunzipTraceOk`: no event
follows `exit`, status `0` guarantees non-empty input decoding via `Spec.gunzip` to the emitted
bytes, and any non-zero `exit` guarantees empty input or `Spec.gunzip` returning `none`. -/
public theorem gunzip_decodes {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) gunzip)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning gunzip specs)
    (contracts : specs.contracts gunzip.init = gunzipInit.coreSpec.contract ∧
      specs.contracts gunzip.step = gunzipStep.coreSpec.contract)
    (meets : OracleMeets oracle gunzip.Assumed)
    (starts : Reactor.start toolchain.width gunzip = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → GunzipTraceOk trace :=
  Io.Reactor.prefixInvariant
    (init := ⟨gunzipInit.Pre, gunzipInit.Post⟩)
    (step := ⟨gunzipStep.Pre, gunzipStep.Post⟩)
    holds obligations contracts meets starts
    gunzip_traceObligations
    ⟨gunzipTraceOk_prefixClosed, gunzipTraceOk_nil, fun r t h => by
      dsimp only [gunzip.TraceInvariant] at h
      unfold GunzipStateOk at h
      split at h
      · exact gunzipTraceOk_of_running h
      · exact h⟩

/-! ## The compressor -/

/-- The root of `gzip`. This is data. -/
public structure GzipRoot where
  /-- the bytes of one block before compression -/
  raw : Arr UInt8 65535
  /-- the block as it is written -/
  packed : Arr UInt8 81920
  /-- the compressor's last position for each hash of four bytes -/
  hashes : Arr UInt64 16384
  /-- the compressor's tables -/
  tabs : Tables
  /-- the bits of the last byte the blocks so far leave unfinished -/
  bits : BitOut
  /-- the CRC of the bytes read so far, before its final complement -/
  crc : UInt64
  /-- the number of bytes read so far -/
  size : UInt64
  /-- whether end of input has already reached `finish` -/
  done : Bool
  deriving Data

/-- Pure semantic model of `GzipRoot`, hiding the 64–80 KiB scratch arrays (`raw`, `packed`,
`hashes`). -/
public structure GzipModel where
  /-- the compressor's tables -/
  tabs : Tables
  /-- the bits of the last byte the blocks so far leave unfinished -/
  bits : BitOut
  /-- the CRC of the bytes read so far, before its final complement -/
  crc : UInt64
  /-- the number of bytes read so far -/
  size : UInt64
  /-- whether end of input has already reached `finish` -/
  done : Bool

/-- Project `GzipRoot` onto its pure semantic model `GzipModel`, hiding the 64–80 KiB scratch
arrays (`raw`, `packed`, `hashes`). -/
@[expose] public def GzipRoot.model (r : GzipRoot) : GzipModel :=
  ⟨r.tabs, r.bits, r.crc, r.size, r.done⟩

/-- Model-level trace invariant for `gzip`. -/
@[expose] public abbrev GzipModel.StateOk (m : GzipModel) (trace : List Event) : Prop :=
  GzipStateOk m.done (TablesOk m.tabs) m.bits m.crc m.size trace

set_option mp.autoProve false in
-- The CRC `crc` after the first `len` bytes of `raw`.
mp def crcBlock (raw : &(Arr UInt8 65535)) (len : usize) (crc : UInt64)
    ensures len ≤ 65535 → result = (crcFold crc.toUInt64 (raw.toList.take len)).toNat :
    UInt64 := do
  if len > 65535 then return crc
  let tab := crcTab.make ()
  crc32 (&tab) (&raw[0...<len]) crc

mp prove crcBlock by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    intro hle
    simp only [decide_eq_true_eq] at h_then
    exact False.elim (by omega)
  case obligation.else =>
    simp only [decide_eq_true_eq] at h_else
    exfalso
    omega
  case post.else =>
    simp only [decide_eq_true_eq, Nat.zero_add, Nat.sub_zero, sizeMax_eq] at *
    omega
  case pre.Millipede.Lib.crc32.else =>
    simp only [crc32.Pre, crcTab.make.Post, Slice.len, Nat.sub_zero, List.drop_zero] at *
    refine ⟨h_make, ?_⟩
    by_cases h65 : len = 65535 <;> simp_all [List.length_take, Vector.length_toList] <;> omega
  case post.else =>
    simp only [crcBlock.Post, crc32.Post, Nat.sub_zero, List.drop_zero] at *
    have hx : x.toList = raw.toList.take len := by
      by_cases h65 : len = 65535 <;>
        simp_all [List.take_of_length_le, Vector.length_toList]
    intro _
    simpa [hx, UInt64.ofNat_toNat] using h_crc32

set_option mp.autoProve false in
-- Writes the ten-byte gzip header without a name or a time, made on Unix.
private mp def emitHeader (fd : UInt64) requires fd = 1
    ensures PureEvents events gzipHeaderBytes [] : Unit := do
  let _ := putByte fd 31
  let _ := putByte fd 139
  let _ := putByte fd 8
  for _ in 0...<6 invariant pref _ => PureEvents events (List.replicate pref.length 0) [] do
    let _ := putByte fd 0
  let _ := putByte fd 3

mp prove emitHeader by
  intro ctx _ w fd
  have hp := putByte_triple ctx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitHeader, emitHeader.Pre, emitHeader.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hp, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
    · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit =>
    simp only [Scalar.toNat_usize]
    omega
  case loop_entry =>
    exact ⟨trivial, [], by simp, by simpa using pureEvents_nil⟩
  case loop_exit =>
    exact ⟨UInt64.toNat_inj.mp (by simpa [emitHeader.Pre] using h_pre),
      by simp [UInt64.reduceToNat]⟩
  case loop_exit =>
    obtain ⟨e₁, hw₁, hp₁⟩ := ‹∃ e, _ ∧ PureEvents [e] [(31 : UInt64).toUInt8] []›
    obtain ⟨e₂, hw₂, hp₂⟩ := ‹∃ e, _ ∧ PureEvents [e] [(139 : UInt64).toUInt8] []›
    obtain ⟨e₃, hw₃, hp₃⟩ := ‹∃ e, _ ∧ PureEvents [e] [(8 : UInt64).toUInt8] []›
    obtain ⟨-, -, ev, hw, hinv⟩ := hinv
    obtain ⟨e₄, hw₄, hp₄⟩ := ‹∃ e, _ ∧ PureEvents [e] [(3 : UInt64).toUInt8] []›
    refine ⟨[e₁, e₂, e₃] ++ ev ++ [e₄], by simp [hw₄, hw, hw₃, hw₂, hw₁], ?_⟩
    have hp := pureEvents_append (pureEvents_append (pureEvents_append
      (pureEvents_append hp₁ hp₂) hp₃) hinv) hp₄
    simpa [emitHeader.Post, gzipHeaderBytes, Millipede.length_range_usize] using hp
  all_goals first
    | exact ⟨UInt64.toNat_inj.mp (by simpa [emitHeader.Pre] using h_pre),
        by simp [UInt64.reduceToNat]⟩
    | (obtain ⟨-, -, ev, hw, hinv⟩ := hinv
       obtain ⟨e, hew, hpe⟩ := ‹∃ e, _›
       refine ⟨trivial, ev ++ [e], by simp [hew, hw], ?_⟩
       simpa [List.replicate_succ'] using pureEvents_append hinv hpe)

set_option mp.autoProve false in
-- Writes the first `len` bytes of `buf` (at most 81920) to standard output.
private mp def emitBytes (buf : &(Arr UInt8 81920)) (len : usize)
    ensures PureEvents events (buf.toList.take (min len 81920)) [] : Unit := do
  for i in 0...<min len 81920 invariant pref _ =>
      PureEvents events (buf.toList.take (min pref.length len)) [] do
    let _ := putByte 1 buf[i].toUInt64

mp prove emitBytes by
  intro ctx _ w buf len
  have hp := putByte_triple ctx
  have hp_post : ∀ (fd b : UInt64) (w : World) (v : UInt64 × World),
      Effect.call ctx (.externC "mp_putbyte") putByte.sig [Data.toVal fd, Data.toVal b] w
        (fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))) = some v →
      fd = 1 ∧ b.toNat < 256 → ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [] :=
    fun fd b w v hx hpre => Triple.post_of_eq_some v (hp fd b w) (fun _ => hpre) hx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitBytes, emitBytes.Pre, emitBytes.Post, Millipede.Branch.arm_spec,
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
    have := Range.split_usize hsplit
    exfalso
    omega
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : len ≤ i
    · rw [if_pos (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨x_idx, hidx, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨r_call, hcall, hstep⟩
      simp only [Op.idx, dif_pos (by omega : i < 81920), pure, Option.some.injEq] at hidx
      subst hidx
      simp only [pure, Option.some.injEq, Loop.Step.next.injEq, Prod.mk.injEq] at hstep
      obtain ⟨e, hew, hpe⟩ := hp_post 1 _ _ _ hcall ⟨rfl, UInt8.toNat_lt _⟩
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      have hlt' : pref.length < buf.toList.length := by
        simp [Vector.length_toList]
        omega
      have htake : buf.toList.take (min (pref.length + 1) len) =
          buf.toList.take (min pref.length len) ++ [buf[pref.length]] := by
        rw [show min (pref.length + 1) len = pref.length + 1 by omega,
          show min pref.length len = pref.length by omega,
          List.take_add_one, List.getElem?_eq_getElem hlt']
        rfl
      refine ⟨trivial, ev ++ [e], by simp [← hstep.1, hew, hw], ?_⟩
      have hbu8 : ∀ b : UInt8, b.toUInt64.toUInt8 = b :=
        fun b => UInt8.toNat_inj.mp (by simp)
      rw [List.length_append, List.length_singleton, htake]
      simpa [hsp.1, hbu8] using pureEvents_append hinv hpe
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : len ≤ i
    · rw [if_pos (by simp [hc])] at hite
      simp only [Millipede.Branch.arm, pure, Option.some.injEq, Loop.Step.brk.injEq,
        Prod.mk.injEq] at hite
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      refine ⟨trivial, ev, hite.1 ▸ hw, ?_⟩
      simpa [Millipede.length_range_usize, show min 81920 len = len by omega,
        show min pref.length len = len by omega] using hinv
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨_, -, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨_, -, hstep⟩
      simp only [pure, Option.some.injEq] at hstep
      cases hstep
  case loop_step.i =>
    exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, -, ev, hew, hpe⟩ := hinv
    refine ⟨ev, hew, ?_⟩
    simpa [emitBytes.Post, Millipede.length_range_usize, Nat.min_comm] using hpe

set_option mp.autoProve false in
-- Reads up to 65535 bytes into `raw`, setting `ended` when input reaches EOF.
private mp def readChunk (raw : &mut (Arr UInt8 65535)) (ended : &mut Bool)
    requires ended = false
    ensures result ≤ 65535 ∧ PureEvents events [] (raw'.toList.take result) : usize := do
  let mut len : usize := 0
  for i in 0...<65535 invariant pref suff =>
      (ended' = false → len' = pref.length) ∧ (suff ≠ [] → ended' = false) ∧
      len' ≤ 65535 ∧ PureEvents events [] (raw'.toList.take len') do
    let x := getByte 0
    if x > 255 then
      ended := true
      break
    raw[i] := x.toUInt8
    len := i + 1
  return len

mp prove readChunk by
  intro ctx _ w raw ended
  have hget := getByte.triple ctx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [readChunk, readChunk.Pre, readChunk.Post, Millipede.Branch.arm_spec,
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
  case loop_step.i.then =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_then
    obtain ⟨-, ⟨-, -, hle⟩, ev, hw, hpe⟩ := hinv
    obtain ⟨e, hew, hname, hres⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_getbyte" ∧ _›
    have hgt : ¬ e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    refine ⟨?_, ⟨fun h => Bool.noConfusion h, fun hne => False.elim (hne rfl), hle⟩,
      ev ++ [e], by simp [hew, hw], ?_⟩
    · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
    · simpa using pureEvents_append hpe (pureEvents_getByte_eof hname hgt)
  case loop_step.i.else =>
    have hsp := Range.split_usize hsplit
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
    obtain ⟨-, ⟨hlen, hsuff, -⟩, ev, hw, hpe⟩ := hinv
    have hend : _ := hsuff (by simp)
    have hlenEq : _ := hlen hend
    obtain ⟨e, hew, hname, hres⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_getbyte" ∧ _›
    have hlt : e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    refine ⟨?_, ⟨fun _ => by simp [hsp.1], fun _ => hend, by omega⟩,
      ev ++ [e], by simp [hew, hw], ?_⟩
    · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
    · have hbyte : ∀ y : UInt64, y.toNat = e.answer.result % 2 ^ 64 →
          (e.answer.result % 2 ^ 64).toUInt8 = y.toUInt8 := fun y hy =>
        UInt8.toNat_inj.mp (by simp [UInt64.toNat_toUInt8, hy])
      have hpi : i < 65535 := by omega
      rw [take_set_succ_vec _ hpi, ← hbyte _ hres]
      simpa [hlenEq, hsp.1] using pureEvents_append hpe (pureEvents_getByte_byte hname hlt)
  case loop_exit.i =>
    obtain ⟨-, ⟨-, -, hle⟩, ev, hw, hpe⟩ := hinv
    exact ⟨ev, hw, hle, hpe⟩
  all_goals first
    | (obtain ⟨_, _⟩ := Range.split_usize hsplit
       try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq] at *
       exfalso
       omega)
    | (simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
       exfalso
       have : (255 : UInt64).toNat = 255 := rfl
       omega)

-- Initializes the compressor's tables, bit buffer, CRC, size, and `done` flag, and writes the
-- ten-byte gzip header.
attribute [local grind =] tables.Post in
public mp def gzipInit (r : &mut GzipRoot)
    ensures r'.done = false ∧ TablesOk r'.tabs ∧
      r'.bits.bits.toNat = 0 ∧ r'.bits.count.toNat = 0 ∧
      r'.crc = 0xFFFFFFFF ∧ r'.size = 0 ∧
      PureEvents events gzipHeaderBytes [] : Unit := do
  tables (&mut r.tabs)
  r.bits := ⟨0, 0⟩
  r.crc := 4294967295
  r.size := 0
  r.done := false
  emitHeader 1

private theorem pureEvents_read_write {e1 e2 : List Event} {r w : List UInt8}
    (h1 : PureEvents e1 [] r) (h2 : PureEvents e2 w []) : PureEvents (e1 ++ e2) w r := by
  simpa using pureEvents_append h1 h2

private theorem exitEvents_write_finish {e1 e2 : List Event} {out : List UInt8}
    (h1 : PureEvents e1 out []) (h2 : ExitEvents e2 [] []) : ExitEvents (e1 ++ e2) out [] := by
  simpa using exitEvents_append_left h1 h2

private theorem min_le_81920 {k : Nat} (hk : k ≤ 81920) : min k 81920 = k :=
  Nat.min_eq_left hk

private theorem crcFold_ofNat_toNat (crc : UInt64) (bs : List UInt8) :
    crcFold (UInt64.ofNat crc.toNat) bs = crcFold crc bs := by
  simp [UInt64.ofNat_toNat]

private theorem add_usizeToWord_toNat (s : UInt64) {n : Nat} (hn : n ≤ 65535) :
    (s + UInt64.ofNat n).toNat = (s.toNat + n) % 2 ^ 64 := by
  simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem length_take_arr65535 (v : Arr UInt8 65535) {n : Nat} (hn : n ≤ 65535) :
    (v.toList.take n).length = n := by
  simp [Vector.length_toList, hn]

private theorem gzipRunning_tabsOk {tabsOk : Prop} {bits : BitOut} {crc size : UInt64}
    {trace : List Event} (h : GzipRunning tabsOk bits crc size trace) : tabsOk :=
  h.1

private theorem take_zero_u8 (xs : List UInt8) : xs.take 0 = [] := List.take_zero

local grind_pattern take_zero_u8 => xs.take 0
local grind_pattern exitEvents_of_status => ExitEventsStatus status events w r
local grind_pattern pureEvents_read_write => PureEvents e1 [] r, PureEvents e2 w []
local grind_pattern exitEvents_write_finish => PureEvents e1 out [], ExitEvents e2 [] []
local grind_pattern min_le_81920 => min k 81920
local grind_pattern crcFold_ofNat_toNat => crcFold (UInt64.ofNat crc.toNat) bs
local grind_pattern add_usizeToWord_toNat => (s + UInt64.ofNat n).toNat
local grind_pattern length_take_arr65535 => (v.toList.take n).length
local grind_pattern gzipRunning_tabsOk => GzipRunning tabsOk bits crc size trace
local grind_pattern gzipRunning_step =>
  GzipRunning tabsOk bits' crc' size' (trace ++ events),
  GzipRunning tabsOk bits crc size trace, PureEvents events deflateChunk chunk,
  Spec.BlockValid chunk bits'.count.toNat b
local grind_pattern gzipRunning_step_empty =>
  GzipRunning tabsOk bits crc size trace, PureEvents events [] []
local grind_pattern gzipRunning_finish =>
  GzipRunning tabsOk bits crc size trace, ExitEvents events finBytes []

-- Reads one chunk, compresses it when non-empty, writes the compressed bytes, and reports whether
-- EOF was reached.
attribute [local grind =] crcBlock.Post packBlock.Post in
private mp def gzipBlock (r : &mut GzipRoot)
    ensures r'.done = r.done ∧ (GzipRunning (TablesOk r.tabs) r.bits r.crc r.size trace →
      GzipRunning (TablesOk r'.tabs) r'.bits r'.crc r'.size (trace ++ events)) : Bool := do
  let mut ended := false
  let len := readChunk (&mut r.raw) (&mut ended)
  if len == 0 then return ended
  r.crc := crcBlock (&r.raw) len r.crc
  r.size := r.size +% len.toUInt64
  let k := packBlock (&r.raw) len (&mut r.hashes) (&r.tabs) (&mut r.bits) (&mut r.packed)
  emitBytes (&r.packed) k
  return ended

-- Writes the final empty block, trailer, and exit event at end of input.
attribute [local grind =] finishStream.Post in
private mp def gzipFinish (r : &mut GzipRoot)
    ensures r'.done = true ∧ (GzipRunning (TablesOk r.tabs) r.bits r.crc r.size trace →
      GzipTraceOk (trace ++ events)) : Unit := do
  let t := finishStream (&mut r.bits) (&mut r.packed) r.crc r.size
  emitBytes (&r.packed) t
  r.done := true
  finish 0

-- Each step reads a block and writes its compressed form, and at the end of the input the last
-- block and the trailer.
attribute [local grind =] GzipStateOk gzipBlock.Post gzipFinish.Post in
public mp def gzipStep (r : &mut GzipRoot)
    ensures GzipStateOk r.done (TablesOk r.tabs) r.bits r.crc r.size trace →
      GzipStateOk r'.done (TablesOk r'.tabs) r'.bits r'.crc r'.size (trace ++ events) : Unit := do
  if r.done then return
  let ended := gzipBlock (&mut r)
  if ended then
    gzipFinish (&mut r)

mp program gzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.BitReader, Millipede.Lib.Crc32,
  Millipede.Examples.Lz4.Lz4Encode, Millipede.Examples.Gzip.Huffman,
  Millipede.Examples.Gzip.Inflate, Millipede.Examples.Gzip.Gzip,
  Millipede.Examples.Gzip.Deflate]
  (root : GzipRoot) init gzipInit step gzipStep
  trace (fun r t => r.model.StateOk t)
  invariant fun _ => True

/-- The trace invariant of `gzip` holds: `gzipInit` writes the header into the running state, and
`gzipStep` moves either to the next running state or through the trailer and `finish 0` to
`GzipTraceOk`. -/
public theorem gzip_traceObligations : gzip.TraceObligations where
  establishes _ _ root' events _ _ post := by
    obtain ⟨hd, ht, hb0, hc0, hcrc, hsz, hp⟩ := post
    cases hbt : root'.bits with
    | mk b c _ =>
      simp only [hbt] at hb0 hc0
      have hbi : b = 0 := UInt64.toNat_inj.mp hb0
      have hci : c = 0 := UInt64.toNat_inj.mp hc0
      subst hbi hci
      dsimp only [gzip.TraceInvariant, GzipModel.StateOk, GzipRoot.model]
      unfold GzipStateOk
      rw [ite_eq_right_iff.mpr (by simp [hd]), hbt, hcrc, hsz]
      exact gzipRunning_init ht hp
  preserves _ _ _ _ _ inv _ _ post := post inv
  enables _ _ _ := trivial

open Link Sim in
/-- Where the headline theorem holds of `gzip`, its sources meet their obligations, the contracts
of its reactor are those of `gzipInit` and `gzipStep`, and the oracle meets `gzip.Assumed`, every
prefix of the compiled program's trace meets `GzipTraceOk`: no event follows `exit`, once `exit` has
occurred the emitted bytes form a well-formed RFC 1952 member decoding to the input bytes, and
every prefix before `exit` extends to one. -/
public theorem gzip_encodes {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) gzip)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning gzip specs)
    (contracts : specs.contracts gzip.init = gzipInit.coreSpec.contract ∧
      specs.contracts gzip.step = gzipStep.coreSpec.contract)
    (meets : OracleMeets oracle gzip.Assumed)
    (starts : Reactor.start toolchain.width gzip = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → GzipTraceOk trace :=
  Io.Reactor.prefixInvariant
    (init := ⟨gzipInit.Pre, gzipInit.Post⟩)
    (step := ⟨gzipStep.Pre, gzipStep.Post⟩)
    holds obligations contracts meets starts
    gzip_traceObligations
    ⟨gzipTraceOk_prefixClosed, gzipTraceOk_nil, fun r t h => by
      dsimp only [gzip.TraceInvariant, GzipModel.StateOk, GzipRoot.model] at h
      cases hd : r.done <;> unfold GzipStateOk at h <;> rw [hd] at h
      · exact gzipTraceOk_of_running h
      · exact h⟩

/-! ## `Io.StdioEvent` projection bridges -/

/-- A `mp_putbyte` event on fd `1` projects to the same output byte under `Io.StdioEvent.writeByteOf`
and `wroteOf`. -/
public theorem stdio_writeByteOf_eq_wroteOf {e : Event} {b : UInt8}
    (hname : e.call.name = .cfn "mp_putbyte")
    (hargs : e.call.args = [1, b.toNat] ∨ e.call.args = [1, 0, b.toNat, 0]) :
    Io.StdioEvent.writeByteOf e = wroteOf e := by
  have hev : Io.StdioEvent.ofEvent e = some (.writeByte 1 b) :=
    Io.StdioEvent.ofEvent_putByte hname hargs
  have hb : b.toNat.toUInt8 = b := UInt8.ofNat_toNat
  rcases hargs with h | h <;>
    simp [Io.StdioEvent.writeByteOf, hev, wroteOf, hname, h, hb]

/-- A `mp_getbyte` event with a 1-word or 2-word `fd` projects to the same input byte under
`Io.StdioEvent.readByteOf` and `readOf`. -/
public theorem stdio_readByteOf_eq_readOf {e : Event} {fd : UInt64}
    (hname : e.call.name = .cfn "mp_getbyte")
    (hargs : e.call.args = [fd.toNat] ∨ e.call.args = [fd.toNat, 0]) :
    Io.StdioEvent.readByteOf e = readOf e := by
  have hev : Io.StdioEvent.ofEvent e =
      some (.readByte fd
        (if e.answer.result % 2 ^ 64 < 256 then some (e.answer.result % 2 ^ 64).toUInt8
        else none)) :=
    Io.StdioEvent.ofEvent_getByte hname hargs
  by_cases hlt : e.answer.result % 2 ^ 64 < 256 <;>
    simp [Io.StdioEvent.readByteOf, hev, readOf, hname, hlt]

end Millipede.Examples.Deflate

mp unit
