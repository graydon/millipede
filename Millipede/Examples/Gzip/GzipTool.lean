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
open Millipede.Lib.Io hiding flush putByte getByte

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
@[expose]
public def GunzipRoot.model (r : GunzipRoot) : GunzipModel :=
  ⟨r.g, r.crc, r.size⟩

/-- Model-level trace invariant for `gunzip`, parameterized by the buffer contents. -/
public abbrev GunzipModel.StateOk (m : GunzipModel) (inbuf : Arr UInt8 65536)
    (win : Arr UInt8 98304) (trace : List Event) : Prop :=
  if m.g.phase.toNat ≤ 2 then GunzipRunning m.g.snap inbuf win m.crc m.size trace
  else GunzipTraceOk trace

mp extern c "mp_getbyte"getByte (fd : UInt64) stack 64 cost 64 : UInt64

mp extern c "mp_putbyte"putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64

mp extern c "mp_flush"flush (fd : UInt64) stack 64 cost 1024 : UInt64

mp extern syscall 60 exit (status : UInt64) : UInt64

private theorem windowSlice_add_one {win : Arr UInt8 98304} {lo i : Nat} (hlt : lo + i < 98304) :
    WindowSlice win lo (lo + (i + 1)) = WindowSlice win lo (lo + i) ++ [win[lo + i]] := by
  have hlen : win.toList.length = 98304 := by simp
  simp only [WindowSlice, Nat.add_sub_cancel_left]
  rw [List.take_add_one,
    List.getElem?_eq_getElem
      (by
        rw [List.length_drop, hlen]
        omega),
    List.getElem_drop, Vector.getElem_toList]
  rfl

private theorem u64_ofNat_toNat_nat_lt {n : Nat} (hn : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' hn

set_option mp.autoProve false in
mp def finish (status : UInt64) requires status < 256 ensures
  ExitEventsStatus (UInt64.ofNat status) events [] [] : Unit := do
  let _ := flush 1
  let _ := exit status

mp prove finish by
  intro ctx _ w status
  have hf := flush.triple ctx
  have he := Io.exit_triple_status (sig := exit.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  vcgen [finish, finish.Pre, finish.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm, hf, he,
    Spec.bind_ite, hjoin]
  all_goals try exact trivial
  · exact ‹finish.Pre status›
  · obtain ⟨e₁, hw₁, hname₁, -⟩ := ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_flush" ∧ _›
    obtain ⟨e₂, hw₂, hname₂, hargs⟩ := ‹∃ e : Event, _ ∧ e.call.name = ExternName.syscall 60 ∧ _›
    dsimp only at hw₁ hw₂
    refine ⟨[e₁, e₂], by simp [hw₂, hw₁], ?_⟩
    simp only [finish.Post, UInt64.ofNat_toNat]
    exact exitEventsStatus_finish hname₁ hname₂ hargs
  · exact absurd ‹finish.Pre status› ‹¬finish.Pre status›

set_option mp.autoProve false in
-- Appends a byte of input to the buffer, which has room for it.
mp def pushByte (src : &mut (Arr UInt8 65536)) (p : &mut Positions) (x : UInt64) ensures
  (p.inPos.toNat ≤ p.inLen.toNat ∧ p.inLen.toNat < 65536) →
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
      UInt8.toNat_inj.mp (by simp [UInt64.toNat_toUInt8, UInt64.toNat_mod, UInt64.reduceToNat])
    refine ⟨?_, hadd, ?_, ?_, ?_, ?_⟩
    · rw [hadd]
      simpa [← hbx] using inBufSlice_pushByte hpos hlen ((x % 256 : UInt64).toUInt8)
    all_goals exact trivial

set_option mp.autoProve false in
-- Copies the `n` bytes of the window from `lo` to the front of `out`, and gives how many.
mp def stage (win : &(Arr UInt8 98304)) (lo : UInt64) (n : UInt64)
  (out : &mut (Arr UInt8 65536)) ensures
  (lo ≤ 98304 ∧ n ≤ 98304 - lo ∧ n ≤ 65536) →
    result = n ∧ out'.toList.take result = WindowSlice win lo (lo + n) :
  usize := do
  if lo > 98304 then
    return 0
  if n > 65536 then
    return 0
  if lo + n > 98304 then
    return 0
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
  all_goals
    try (
        intro ⟨hlo, hn, h65⟩
        omega)
  all_goals
    try (
        exfalso
        omega)
  all_goals
    try (
        rcases Range.split_usize ‹_› with ⟨_, _⟩
        exfalso
        omega)
  · refine ⟨fun _ => by simp, fun he => ?_, by simp [WindowSlice]⟩
    have hlen := congrArg List.length he
    simp [Millipede.length_range_usize 65536] at hlen
  · rcases Range.split_usize ‹_› with ⟨hsp1, hsp2⟩
    have hinv := ‹lo.toNat ≤ 98304 ∧ n.toNat ≤ 98304 - lo.toNat ∧ n.toNat ≤ 65536 → _›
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
    have hinv := ‹lo.toNat ≤ 98304 ∧ n.toNat ≤ 98304 - lo.toNat ∧ n.toNat ≤ 65536 → _›
    intro hb
    obtain ⟨hle, _, htake⟩ := hinv hb
    have hle' : pref.length ≤ n.toNat := hle (by simp)
    have hmin1 : min (pref.length + 1) n.toNat = pref.length + 1 := by omega
    have hmin2 : min pref.length n.toNat = pref.length := by omega
    refine
      ⟨fun _ => by
        simp
        omega, fun hs => ?_, ?_⟩
    · subst hs
      simp only [List.length_nil, Nat.add_zero] at hsp2
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [List.length_append, List.length_singleton, hmin1]
      rw [hmin2] at htake
      rw [← hsp1] at htake ⊢
      rw [take_set_succ_vec _ (by omega : i < 65536), htake, ←
        windowSlice_add_one (by omega : lo.toNat + i < 98304)]
  · have hinv := ‹lo.toNat ≤ 98304 ∧ n.toNat ≤ 98304 - lo.toNat ∧ n.toNat ≤ 65536 → _›
    intro hb
    obtain ⟨-, _, htake⟩ := hinv hb
    have hlen : ({ lo := 0, hi := 65536 } : Range usize).toList.length = 65536 :=
      Millipede.length_range_usize 65536
    have hmin : min 65536 n.toNat = n.toNat := by omega
    refine ⟨trivial, ?_⟩
    simpa [hlen, hmin] using htake

-- Whether the input has been read to its end.
mp def drained (g : &Gunzip) ensures
  result = (g.pos.eof && (g.pos.inPos == g.pos.inLen) && decide (g.z.bits.count.toNat < 8)) :
  Bool := g.pos.eof && g.pos.inPos == g.pos.inLen && g.z.bits.count < 8

set_option mp.autoProve false in
-- Writes `buf` (at most 81920 bytes) to standard output.
private mp def emitBytes (buf : &[UInt8]) requires buf.len ≤ 81920 ensures
  PureEvents events buf.toList [] : Unit := do
  for i in 0...<min buf.len 81920
      invariant pref _ => PureEvents events (buf.toList.take (min pref.length buf.len)) [] do
    let _ := putByte 1 buf[i].toUInt64

mp prove emitBytes by
  intro ctx _ w buf
  have hp := Io.putByte_triple (sig := putByte.sig) ctx rfl rfl
  have hp_post :
    ∀ (fd b : UInt64) (w : World) (v : UInt64 × World),
      Effect.call ctx (.externC "mp_putbyte") putByte.sig [Data.toVal fd, Data.toVal b] w
            (fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))) =
          some v →
        fd = 1 ∧ b.toNat < 256 → ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [] :=
    fun fd b w v hx hpre => Triple.post_of_eq_some v (hp fd b w) (fun _ => hpre) hx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitBytes, emitBytes.Pre, emitBytes.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm,
    hp, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
  · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    try simp only [Scalar.toNat_usize]
    omega
  case loop_entry.i => exact ⟨trivial, [], by simp, by simpa using pureEvents_nil⟩
  case loop_step.i.else =>
    try simp only [UInt8.toNat_toUInt64]
    exact UInt8.toNat_lt _
  case obligation.loop_step.i.else =>
    have := Range.split_usize hsplit
    have hlen := congrArg List.length hsplit
    unfold Slice.len at *
    try dsimp only [emitBytes.Pre] at *
    try simp only [Millipede.length_range_usize, List.length_append, List.length_cons] at hlen
    exfalso
    omega
  case obligation.loop_step.i.else =>
    simp only [decide_eq_true_eq] at h_else
    exfalso
    omega
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : buf.toList.length ≤ i
    · rw [if_pos (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨x_idx, hidx, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨r_call, hcall, hstep⟩
      simp [Op.spanIdx, Op.idx, Slice.len, dif_pos (by omega : i < buf.toList.length)] at hidx
      obtain ⟨-, hidx⟩ := hidx
      subst hidx
      try simp only [pure, Option.some.injEq, Loop.Step.next.injEq, Prod.mk.injEq] at hstep
      obtain ⟨e, hew, hpe⟩ := hp_post 1 _ _ _ hcall ⟨rfl, UInt8.toNat_lt _⟩
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      have hlt' : pref.length < buf.toList.length := by omega
      have htake :
        buf.toList.take (min (pref.length + 1) buf.len) =
          buf.toList.take (min pref.length buf.len) ++ [buf.toList[pref.length]] := by
        dsimp only [Slice.len]
        rw [show min (pref.length + 1) buf.toList.length = pref.length + 1 by omega,
          show min pref.length buf.toList.length = pref.length by omega, List.take_add_one,
          List.getElem?_eq_getElem hlt']
        rfl
      refine ⟨trivial, ev ++ [e], by simp [← hstep.1, hew, hw], ?_⟩
      have hbu8 : ∀ b : UInt8, b.toUInt64.toUInt8 = b := fun b => UInt8.toNat_inj.mp (by simp)
      rw [List.length_append, List.length_singleton, htake]
      simpa [Slice.toVector, hsp.1, hbu8] using pureEvents_append hinv hpe
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step hite a b hstep
    rw [hstep] at hite
    by_cases hc : buf.toList.length ≤ i
    · rw [if_pos (by simp [hc])] at hite
      try
        simp only [Millipede.Branch.arm, pure, Option.some.injEq, Loop.Step.brk.injEq,
          Prod.mk.injEq] at hite
      obtain ⟨-, -, ev, hw, hinv⟩ := hinv
      refine ⟨trivial, ev, hite.1 ▸ hw, ?_⟩
      try dsimp only [emitBytes.Pre, Slice.len] at h_pre ⊢
      try dsimp only [Slice.len] at hinv
      rw [show min pref.length buf.toList.length = buf.toList.length by omega] at hinv
      rw [Millipede.length_range_usize,
        show min 81920 buf.toList.length = buf.toList.length by omega]
      exact hinv
    · rw [if_neg (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      rcases Option.bind_eq_some_iff.mp hite with ⟨_, -, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨_, -, hstep⟩
      try simp only [pure, Option.some.injEq] at hstep
      cases hstep
  case loop_step.i => exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, -, ev, hew, hpe⟩ := hinv
    refine ⟨ev, hew, ?_⟩
    try dsimp only [emitBytes.Pre, emitBytes.Post, Slice.len] at h_pre hpe ⊢
    rw [Millipede.length_range_usize, show min 81920 buf.toList.length = buf.toList.length by omega,
      List.take_length] at hpe
    exact hpe

set_option mp.autoProve false in
-- Moves unread input to the front of `inbuf` and fills the rest from standard input.
private mp def fillInput (inbuf : &mut (Arr UInt8 65536)) (p : &mut Positions) ensures
  (p.inPos.toNat ≤ p.inLen.toNat ∧ p.inLen.toNat ≤ 65536) →
    ∃ newlyRead : List UInt8,
      PureEvents events [] newlyRead ∧
        p'.inLen.toNat ≤ 65536 ∧
        p'.inPos.toNat ≤ p'.inLen.toNat ∧
        p'.inPos = 0 ∧
        p'.outPos = p.outPos ∧
        p'.limit = p.limit ∧
        inBufSlice inbuf' p'.inPos.toNat p'.inLen.toNat =
          inBufSlice inbuf p.inPos.toNat p.inLen.toNat ++ newlyRead :
  Unit := do
  compact (&mut inbuf) (&mut p)
  for _ in 0...<65536
      invariant _ _ =>
      (p.inPos.toNat ≤ p.inLen.toNat ∧ p.inLen.toNat ≤ 65536) →
        ∃ newlyRead : List UInt8,
          PureEvents events [] newlyRead ∧
            p'.inLen.toNat ≤ 65536 ∧
            p'.inPos.toNat ≤ p'.inLen.toNat ∧
            p'.inPos = p.inPos ∧
            p'.outPos = p.outPos ∧
            p'.limit = p.limit ∧
            inBufSlice inbuf' p'.inPos.toNat p'.inLen.toNat =
              inBufSlice inbuf p.inPos.toNat p.inLen.toNat ++ newlyRead do
    if p.eof || p.inLen >= 65536 then
      break
    let x := getByte 0
    if x > 255 then
      p.eof := true
      break
    pushByte (&mut inbuf) (&mut p) x

mp prove fillInput by
  intro ctx _ w inbuf p
  have hget := Io.getByte_triple (sig := getByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [fillInput, fillInput.Pre, fillInput.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm,
    hget, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
  · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  all_goals try exact trivial
  all_goals
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      UInt64.reduceToNat, Scalar.toNat_usize] at *
  all_goals try omega
  · refine ⟨?_, [], by simp, fun ⟨hinp, hlen⟩ => ?_⟩
    · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
    · exact ⟨[], by simpa using pureEvents_nil, hlen, hinp, trivial, trivial, trivial, by simp⟩
  · obtain ⟨htr, -, ev, hw, hst⟩ := ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    exact ⟨htr, ev, hw, hst⟩
  · obtain ⟨-, -, ev, hw, hst⟩ := ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    obtain ⟨e, hew, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨hlt, _⟩ | ⟨_, hpe'⟩
    · exact False.elim (by omega)
    · refine ⟨?_, ev ++ [e], by simp [hew, hw], fun hb => ?_⟩
      · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
      · obtain ⟨nr, hpe, hlen, hinp, hp0, hout, hlim, hsl⟩ := hst hb
        exact ⟨nr, by simpa using pureEvents_append hpe hpe', hlen, hinp, hp0, hout, hlim, hsl⟩
  · obtain ⟨-, -, ev, hw, hst⟩ := ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    obtain ⟨e, hew, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    have hcond := ‹(if _ = true then Branch.arm _ _ else Branch.arm _ _) = some _›
    split at hcond
    · simp [Millipede.Branch.arm, pure] at hcond
      subst hcond
      contradiction
    · simp [Millipede.Branch.arm, pure] at hcond
      subst hcond
      simp only [decide_eq_true_eq, Nat.not_le] at *
      rcases hres with ⟨_hlt, hpe'⟩ | ⟨hge, _⟩
      · refine ⟨?_, ev ++ [e], by simp [hew, hw], fun hb => ?_⟩
        · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
        · obtain ⟨nr, hpe, _, hinp, hp0, hout, hlim, hsl⟩ := hst hb
          obtain ⟨hpush_sl, hpush_len, hpush_pos, _, hpush_out, hpush_lim⟩ :=
            ‹pushByte.Post _ _ _ _ _ _› ⟨hinp, by omega⟩
          have hbyte : ∀ y : UInt64, (y.toNat % 256).toUInt8 = y.toUInt8 := fun y =>
            UInt8.toNat_inj.mp (by simp [UInt64.toNat_toUInt8])
          refine
            ⟨nr ++ [‹UInt64›.toUInt8], by simpa using pureEvents_append hpe hpe', by omega, ?_,
              hpush_pos.trans hp0, hpush_out.trans hout, hpush_lim.trans hlim, ?_⟩
          · rw [hpush_pos]
            omega
          · rw [hpush_sl, hsl, List.append_assoc, hbyte]
      · exact False.elim (by omega)
  · obtain ⟨-, -, ev, hw, hst⟩ := ‹Guard.Tracks.holds ctx.width _ ∧ True ∧ ∃ events, _›
    refine ⟨ev, hw, fun hb => ?_⟩
    obtain ⟨hsl_c, hlen_c, hinp_c, _, hout_c, hlim_c⟩ := ‹compact.Post _ _ _ _ _› hb
    obtain ⟨nr, hpe, hlen, hinp, hp0, hout, hlim, hsl⟩ := hst ⟨by simp [hinp_c], by omega⟩
    refine ⟨nr, hpe, hlen, hinp, hp0.trans hinp_c, hout.trans hout_c, hlim.trans hlim_c, ?_⟩
    simpa [hsl_c, hinp_c] using hsl

set_option mp.autoProve false in
-- Peeks one more byte when `inPos = inLen` and `eof = false` after a valid member trailer.
private mp def peekMore (inbuf : &mut (Arr UInt8 65536)) (p : &mut Positions) ensures
  (p.inPos.toNat = p.inLen.toNat ∧ p.inLen.toNat ≤ 65536) →
    p'.outPos = p.outPos ∧
      p'.limit = p.limit ∧
      ((p'.eof = true ∧ p'.inPos = p'.inLen ∧ PureEvents events [] []) ∨
        (∃ b : UInt8,
          PureEvents events [] [b] ∧
            p'.inLen.toNat ≤ 65536 ∧
            p'.inPos.toNat ≤ p'.inLen.toNat ∧
            p'.inPos = 0 ∧ inBufSlice inbuf' p'.inPos.toNat p'.inLen.toNat = [b])) :
  Unit := do
  let x := getByte 0
  if x > 255 then
    p.eof := true
  else
    compact (&mut inbuf) (&mut p)
    pushByte (&mut inbuf) (&mut p) x

mp prove peekMore by
  intro ctx _ w inbuf p
  have hget := Io.getByte_triple (sig := getByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  vcgen [peekMore, peekMore.Pre, peekMore.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm,
    hget, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  all_goals simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
  · obtain ⟨e, hw, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨hlt, _⟩ | ⟨_, hpe'⟩
    · exact False.elim (by omega)
    · refine ⟨[e], hw, fun ⟨heq, _⟩ => ⟨rfl, rfl, Or.inl ⟨rfl, ?_, hpe'⟩⟩⟩
      exact UInt64.toNat_inj.mp heq
  · obtain ⟨e, hw, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨_hlt, hpe'⟩ | ⟨hge, _⟩
    · refine ⟨[e], hw, fun ⟨heq, h65⟩ => ?_⟩
      obtain ⟨hc_sl, hc_len, hc_pos, _, hc_out, hc_lim⟩ := ‹compact.Post _ _ _ _ _› ⟨by omega, h65⟩
      obtain ⟨hp_sl, hp_len, hp_pos, _, hp_out, hp_lim⟩ :=
        ‹pushByte.Post _ _ _ _ _ _› ⟨by simp [hc_pos], by omega⟩
      have hnil : inBufSlice inbuf p.inPos.toNat p.inLen.toNat = [] := by simp [inBufSlice, heq]
      refine
        ⟨hp_out.trans hc_out, hp_lim.trans hc_lim,
          Or.inr
            ⟨‹UInt64›.toUInt8, hpe', by omega, by simp [hp_pos, hc_pos], hp_pos.trans hc_pos, ?_⟩⟩
      rw [hp_sl, hc_pos, UInt64.toNat_zero, hc_sl, hnil, List.nil_append]
      congr 1
      exact UInt8.toNat_inj.mp (by simp [UInt64.toNat_toUInt8])
    · exact
        False.elim
          (by
            have := UInt64.le_iff_toNat_le.mp hge
            simp only [UInt64.reduceToNat] at this
            omega)

-- The trace invariant of `gunzip`: `GunzipRunning` while reading (`phase ≤ 2`), `GunzipTraceOk`
-- once finished (`phase > 2`).
@[expose]
public def GunzipStateOk (r : GunzipRoot) (trace : List Event) : Prop :=
  if r.g.phase.toNat ≤ 2 then GunzipRunning r.g.snap r.inbuf r.win r.crc r.size trace
  else GunzipTraceOk trace

/-- `GunzipStateOk` factors through `GunzipRoot.model` (`GunzipModel.StateOk`). -/
public theorem gunzipStateOk_eq_model (r : GunzipRoot) (trace : List Event) :
    GunzipStateOk r trace = r.model.StateOk r.inbuf r.win trace :=
  rfl

open Std.WP in
private theorem emitBytes_core_triple {ctx : Core.Ctx}
    (hspec :
      emitBytes.coreSpec.Holds ctx.width
        (ctx.env
          "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitBytes"))
    (buf : Slice UInt8) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitBytes")
        emitBytes.sig [Data.toVal buf] w fun b : PUnit => (Data.toVal b, []))
      (buf.len ≤ 81920) (fun v => ∃ ev, v.2 = w ++ ev ∧ emitBytes.Post buf v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Slice UInt8 => [Data.toVal x]) hspec
      (fun _ _ _ => Subsingleton.elim _ _) buf w)
    (fun hk =>
      ⟨hk, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, emitBytes.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true,
          Millipede.Data.toVal_slice, List.all_map, Function.comp_def, List.all_eq_true]
        intro _ _
        trivial⟩)
    (fun _ h => h)

/-- Simplifies the slice-length `if` emitted by `vcgen` for `&v[0...<k]`. -/
private theorem slice_toList_of_ite {n : Nat} {v : Vector UInt8 n} {s : Slice UInt8} {k : Nat}
    (h : if True ∧ k = n then s.toList = v.toList else s.toList = v.toList.take k) :
    s.toList = v.toList.take k := by
  by_cases hk : k = n <;> simp_all [List.take_of_length_le, Vector.length_toList]

set_option mp.autoProve false in
-- Emits newly decoded bytes, updates CRC and size, and slides the window.
private mp def stepOut (r : &mut GunzipRoot) (lo : UInt64) ensures
  (lo ≤ r.g.pos.outPos.toNat ∧ r.g.pos.outPos.toNat ≤ 98304 ∧ r.g.pos.outPos.toNat - lo ≤ 65536) →
    r'.g.phase = r.g.phase ∧
      r'.g.head = r.g.head ∧
        r'.g.z = r.g.z ∧
          r'.g.want = r.g.want ∧
            r'.inbuf = r.inbuf ∧
              (∀ hist : List UInt8,
                  WindowMatches hist r.g.pos.outPos.toNat r.win →
                    WindowMatches hist r'.g.pos.outPos.toNat r'.win ∧
                      r'.g.pos.outPos.toNat ≤ 32768 ∧
                      r'.g.pos.limit.toNat = r'.g.pos.outPos.toNat + 65536 ∧
                      r'.g.pos.inPos = r.g.pos.inPos ∧
                      r'.g.pos.inLen = r.g.pos.inLen ∧ r'.g.pos.eof = r.g.pos.eof) ∧
                (let added := WindowSlice r.win lo r.g.pos.outPos.toNat
       PureEvents events added [] ∧
                  r'.crc.toNat = (crcFold r.crc added).toNat ∧
                  r'.size.toNat = (r.size.toNat + added.length) % 2 ^ 64) :
  Unit := do
  let hi := r.g.pos.outPos
  if lo > hi then
    return
  if hi > 98304 then
    return
  if hi - lo > 65536 then
    return
  let n := hi - lo
  r.crc := crcRange (&r.win) lo hi r.crc
  r.size := r.size +% n
  let k := stage (&r.win) lo n (&mut r.outbuf)
  emitBytes (&r.outbuf[0...<k])
  slide (&mut r.win) (&mut r.g.pos)

mp prove stepOut by
  intro ctx hm w
  have he :=
    emitBytes_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitBytes"
        emitBytes.coreSpec (by simp [stepOut.specs]))
  mp_vcgen [he]
  all_goals try exact trivial
  all_goals
    try
      simp only [stepOut.Post, emitBytes.Post, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
        UInt64.reduceToNat, Scalar.toNat_u64, Nat.zero_add, Nat.sub_zero, List.drop_zero,
        sizeMax_eq] at *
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
  · have hlo : lo.toNat ≤ _ := Nat.le_of_not_lt ‹¬_ < lo.toNat›
    have hhi : _ ≤ 98304 := Nat.le_of_not_lt ‹¬98304 < _›
    have hn := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlo)
    rw [hn] at h_else_3
    obtain ⟨hk, -⟩ :=
      h_stage
        ⟨by omega, by
          rw [hn]
          omega, by
          rw [hn]
          omega⟩
    omega
  · have hlo : lo.toNat ≤ _ := Nat.le_of_not_lt ‹¬_ < lo.toNat›
    have hhi : _ ≤ 98304 := Nat.le_of_not_lt ‹¬98304 < _›
    have hn := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlo)
    rw [hn] at h_else_3
    obtain ⟨hk, -⟩ :=
      h_stage
        ⟨by omega, by
          rw [hn]
          omega, by
          rw [hn]
          omega⟩
    have hx := slice_toList_of_ite ‹if True ∧ _ = 65536 then _ else _›
    simp only [Slice.len, hx, List.length_take, Vector.length_toList]
    omega
  · obtain ⟨ev, hev, hpe⟩ := ‹∃ ev, _ ∧ PureEvents ev _ []›
    refine ⟨ev, hev, fun ⟨hlo, hhi, hdiff⟩ => ?_⟩
    have hn : (_ - lo).toNat = _ - lo.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlo)
    have hcrc := h_crcRange ⟨hlo, hhi, hdiff⟩
    obtain ⟨hk, hst_take⟩ :=
      h_stage
        ⟨by omega, by
          rw [hn]
          omega, by
          rw [hn]
          omega⟩
    have hslide := h_slide hhi
    have hx := slice_toList_of_ite ‹if True ∧ _ = 65536 then _ else _›
    refine ⟨trivial, trivial, trivial, trivial, trivial, hslide, ?_, ?_, ?_⟩
    · rw [hx] at hpe
      rw [← Nat.add_sub_of_le hlo, ← hn, ← hst_take]
      exact hpe
    · simpa [u64_ofNat_toNat_nat_lt (UInt64.toNat_lt _)] using hcrc
    · rw [UInt64.toNat_add, hn]
      refine congrArg (· % 2 ^ 64) (congrArg (_ + ·) ?_)
      simp only [WindowSlice, List.length_take, List.length_drop, Vector.length_toList]
      omega
  · exfalso
    have hlo : lo.toNat ≤ _ := Nat.le_of_not_lt ‹¬_ < lo.toNat›
    have hhi : _ ≤ 98304 := Nat.le_of_not_lt ‹¬98304 < _›
    have hn := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hlo)
    rw [hn] at h_else_3
    obtain ⟨hk, -⟩ :=
      h_stage
        ⟨by omega, by
          rw [hn]
          omega, by
          rw [hn]
          omega⟩
    omega

set_option mp.autoProve false in
public mp def gunzipInit (r : &mut GunzipRoot) ensures GunzipStateOk r' events : Unit := do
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
  · obtain ⟨e, hew, hname, -⟩ := ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_flush" ∧ _›
    refine ⟨[e], hew, ?_⟩
    obtain ⟨hp, hhs, _, _, _, _, _, hblk, hk, _⟩ := ‹startMember.Post _ _ _›
    unfold gunzipInit.Post GunzipStateOk
    dsimp only
    dsimp only at hp hhs hblk
    dsimp only [Gunzip.snap]
    rw [if_pos (by simp [hp, phaseHeader])]
    refine
      gunzipRunning_init
        ⟨?_, ?_, ?_, ?_, ?_, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, pureEvents_flush hname⟩
    · simp [hp, phaseHeader]
    · simp [hhs]
    · simp [hhs]
    · simp [hhs]
    · simp [hblk, modeHeader]

private theorem phase_le_two_of_ne {st : GzSnap} {win : Arr UInt8 98304} {p : Phase}
    (hm : MemberStateInv st win p) (hne3 : st.phase ≠ gPhaseError) (hne4 : st.phase ≠ gPhaseCheck) :
    st.phase.toNat ≤ 2 := by
  rcases hm with ⟨-, h⟩
  by_cases h0 : st.phase = gPhaseHeader
  · simp [h0, gPhaseHeader]
  by_cases h1 : st.phase = gPhaseData
  · simp [h1, gPhaseData]
  by_cases h2 : st.phase = gPhaseTrailer
  · simp [h2, gPhaseTrailer]
  simp [h0, h1, h2, hne4] at h
  exact absurd h.1 hne3

private theorem gunzipStep_eof_stopped_absurd {st_in st1 inbuf1 win1 p0 p1}
    (hrm : ReadMemberPostOf st_in st1 inbuf1 win1 p0 p1)
    (h :
      st_in.limit.toNat = st_in.outPos.toNat + 65536 ∧
        st1.eof = true ∧ st1.outPos = st_in.outPos ∧ st1.phase.toNat ≤ 2) :
    False := by
  rcases hrm.stopped with hgt | ⟨hb, _⟩ | hlt
  · omega
  · rw [← hrm.eof, h.2.1] at hb
    simp at hb
  · rw [hrm.limit, h.2.2.1, h.1] at hlt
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

private theorem u64_beq_false {a b : UInt64} (h : ¬(a == b) = true) : a ≠ b := fun heq =>
  h (beq_iff_eq.mpr heq)

private theorem u64_val_beq_true {x : UInt64} {n : Nat} (h : (↑x.toBitVec.toFin == n) = true)
    (hn : n < 2 ^ 64) : x = UInt64.ofNat n :=
  UInt64.toNat_inj.mp ((beq_iff_eq.mp h).trans (by simp [Nat.mod_eq_of_lt hn]))

private theorem u64_val_beq_false {x : UInt64} {n : Nat} (h : ¬(↑x.toBitVec.toFin == n) = true)
    (hn : n < 2 ^ 64) : x ≠ UInt64.ofNat n := fun heq =>
  h
    (beq_iff_eq.mpr
      (by
        rw [heq]
        simp [Nat.mod_eq_of_lt hn]))

private theorem cond_and_arm {a b : Bool} {p : Bool × PUnit}
    (h :
      (if a = true then Branch.arm "then" (pure (b, PUnit.unit))
        else Branch.arm "else" (pure (false, PUnit.unit))) =
        some p) :
    p = (a && b, PUnit.unit) := by
  cases a <;> simp [Millipede.Branch.arm, pure] at h <;> exact h.symm

open Std.WP in
private theorem fillInput_core_triple {ctx : Core.Ctx}
    (hspec :
      fillInput.coreSpec.Holds ctx.width
        (ctx.env
          "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.fillInput"))
    (inbuf : Arr UInt8 65536) (p : Positions) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.fillInput")
        fillInput.sig [Data.toVal inbuf, Data.toVal p] w
        fun b : PUnit × Arr UInt8 65536 × Positions =>
        (Data.toVal b.1, [Data.toVal b.2.1, Data.toVal b.2.2]))
      True
      (fun v => ∃ ev, v.2 = w ++ ev ∧ fillInput.Post inbuf p v.1.1 v.1.2.1 v.1.2.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 65536 × Positions =>
      [Data.toVal x.1, Data.toVal x.2]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h.2.1 h.2.2))
      (inbuf, p) w)
    (fun _ =>
      ⟨trivial, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, fillInput.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

open Std.WP in
private theorem stepOut_core_triple {ctx : Core.Ctx}
    (hspec :
      stepOut.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.stepOut"))
    (r : GunzipRoot) (lo : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.stepOut")
        stepOut.sig [Data.toVal r, Data.toVal lo] w fun b : PUnit × GunzipRoot =>
        (Data.toVal b.1, [Data.toVal b.2]))
      True (fun v => ∃ ev, v.2 = w ++ ev ∧ stepOut.Post r lo v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : GunzipRoot × UInt64 =>
      [Data.toVal x.1, Data.toVal x.2]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) h.2)
      (r, lo) w)
    (fun _ =>
      ⟨trivial, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, stepOut.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true,
          Bool.true_and, Core.Ty.admits_scalar_iff, Core.Scalar.size, Millipede.Data.toVal_u64]
        exact ⟨lo.toNat, rfl, lo.toNat_lt⟩⟩)
    (fun _ h => h)

open Std.WP in
private theorem peekMore_core_triple {ctx : Core.Ctx}
    (hspec :
      peekMore.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.peekMore"))
    (inbuf : Arr UInt8 65536) (p : Positions) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.peekMore")
        peekMore.sig [Data.toVal inbuf, Data.toVal p] w
        fun b : PUnit × Arr UInt8 65536 × Positions =>
        (Data.toVal b.1, [Data.toVal b.2.1, Data.toVal b.2.2]))
      True
      (fun v => ∃ ev, v.2 = w ++ ev ∧ peekMore.Post inbuf p v.1.1 v.1.2.1 v.1.2.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 65536 × Positions =>
      [Data.toVal x.1, Data.toVal x.2]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h.2.1 h.2.2))
      (inbuf, p) w)
    (fun _ =>
      ⟨trivial, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, peekMore.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

open Std.WP in
private theorem finish_core_triple {ctx : Core.Ctx}
    (hspec :
      finish.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finish"))
    (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finish")
        finish.sig [Data.toVal status] w fun b : PUnit => (Data.toVal b, []))
      (finish.Pre status) (fun v => ∃ ev, v.2 = w ++ ev ∧ finish.Post status v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun s => [Data.toVal s]) hspec
      (fun _ _ _ => Subsingleton.elim _ _) status w)
    (fun hpre =>
      ⟨hpre, by
        simp [finish.sig, Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed,
          Core.Ty.admits_scalar_iff, Core.Scalar.size, Millipede.Data.toVal_u64,
          Millipede.toNat_lt_u64]⟩)
    (fun _ h => h)

/-- Trailer check match predicate comparing `r.g.want` against `r.crc` and `r.size`. -/
private def TrailerMatches (r : GunzipRoot) : Prop :=
  r.g.want.crc.toNat = (r.crc.toNat ^^^ 4294967295) % 2 ^ 32 ∧
    r.g.want.size.toNat = r.size.toNat % 2 ^ 32

/-- Post-peek continuation payload when `checkTrailer` resets for the next member.
This is proof-only evidence. -/
private structure CheckTrailerNext (r r' : GunzipRoot) (events : List Event)
    (newlyRead2 : List UInt8) : Prop where
  /-- peek events are pure reads of `newlyRead2` -/
  pure : PureEvents events [] newlyRead2
  /-- at least one unseen bit remains for the next member -/
  unseenNe : unseenBits r'.inbuf r'.g.snap ≠ []
  /-- buffered input length fits in `inbuf` -/
  inLen : r'.g.pos.inLen.toNat ≤ 65536
  /-- input cursor does not exceed `inLen` -/
  inPos : r'.g.pos.inPos.toNat ≤ r'.g.pos.inLen.toNat
  /-- next member starts in `gPhaseHeader` -/
  phase : r'.g.phase = gPhaseHeader
  /-- next header state is reset -/
  head : r'.g.head = ⟨0, 0, 0⟩
  /-- next DEFLATE block starts in `modeHeader` -/
  block : r'.g.z.block = ⟨modeHeader, false, 0⟩
  /-- next Huffman tables satisfy `CodesInv` -/
  codes : CodesInv r'.g.z.codes
  /-- bit buffer is preserved across member reset -/
  bits : r'.g.z.bits = r.g.z.bits
  /-- next output cursor is `0` -/
  outPos : r'.g.pos.outPos = 0
  /-- next output limit is `65536` -/
  limit : r'.g.pos.limit = 65536
  /-- CRC register reset to `0xFFFFFFFF` -/
  crc : r'.crc = 4294967295
  /-- size register reset to `0` -/
  size : r'.size = 0
  /-- unseen bits after peek extend `r` by `newlyRead2` -/
  unseenEq :
    ∀ tail : List UInt8,
      unseenBits r'.inbuf r'.g.snap ++ Spec.bitsOf tail =
        unseenBits r.inbuf r.g.snap ++ Spec.bitsOf newlyRead2 ++ Spec.bitsOf tail

/-- Postcondition of `checkTrailer`. -/
private def CheckTrailerPost (r r' : GunzipRoot) (status : UInt64) (events : List Event) : Prop :=
  r.g.pos.inPos.toNat ≤ r.g.pos.inLen.toNat ∧ r.g.pos.inLen.toNat ≤ 65536 →
    (status = 2 ∧ PureEvents events [] [] ∧ ¬TrailerMatches r ∧ r'.g.phase = r.g.phase) ∨
      (status = 0 ∧
        PureEvents events [] [] ∧
        TrailerMatches r ∧
        r.g.pos.inPos = r.g.pos.inLen ∧ r.g.z.bits.count.toNat < 8 ∧ r'.g.phase = r.g.phase) ∨
      (status = 256 ∧
        TrailerMatches r ∧ ∃ newlyRead2 : List UInt8, CheckTrailerNext r r' events newlyRead2)

set_option mp.autoProve false in
-- Checks a completed member's trailer, peeks for a following member, and resets if more input
-- remains; returns 0 (done), 2 (bad trailer), or 256 (continue with next member).
private mp def checkTrailer (r : &mut GunzipRoot) ensures
  CheckTrailerPost r r' (UInt64.ofNat result) events : UInt64 := do
  let status := verdict (&r.g.want) r.crc r.size
  if status != 0 then
    return status
  if !r.g.pos.eof && r.g.pos.inPos == r.g.pos.inLen && r.g.z.bits.count < 8 then
    peekMore (&mut r.inbuf) (&mut r.g.pos)
    if drained (&r.g) then
      return 0
    startMember (&mut r.g)
    r.crc := 4294967295
    r.size := 0
    return 256
  if drained (&r.g) then
    return 0
  startMember (&mut r.g)
  r.crc := 4294967295
  r.size := 0
  return 256

private theorem verdict_match_iff {r : GunzipRoot} {v : UInt64}
    (hv : verdict.Post r.g.want r.crc r.size v) :
    (v.toNat = 0 ↔ TrailerMatches r) ∧ (v.toNat ≠ 0 → v = 2) := by
  simp only [verdict.Post, TrailerMatches] at hv ⊢
  by_cases hcond :
    (r.g.want.crc.toNat == (r.crc.toNat ^^^ 4294967295) % 4294967296 &&
        r.g.want.size.toNat == r.size.toNat % 4294967296) =
      true
  · have hpair := Bool.and_eq_true_iff.mp hcond
    have hmatch :
      r.g.want.crc.toNat = (r.crc.toNat ^^^ 4294967295) % 2 ^ 32 ∧
        r.g.want.size.toNat = r.size.toNat % 2 ^ 32 :=
      ⟨by simpa using beq_iff_eq.mp hpair.1, by simpa using beq_iff_eq.mp hpair.2⟩
    simp only [hcond, ↓reduceIte] at hv
    exact ⟨⟨fun _ => hmatch, fun _ => hv⟩, fun hne => absurd hv hne⟩
  · simp [hcond] at hv
    refine ⟨⟨fun h0 => by omega, fun hmatch => ?_⟩, fun _ => UInt64.toNat_inj.mp hv⟩
    exfalso
    exact
      hcond
        (Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr (by simpa using hmatch.1), beq_iff_eq.mpr (by simpa using hmatch.2)⟩)

private theorem checkTrailer_next_of_start {r r1 : GunzipRoot} {g2 : Gunzip} {events : List Event}
    {nr2 : List UInt8}
    (h1 :
      PureEvents events [] nr2 ∧
        unseenBits r1.inbuf r1.g.snap ≠ [] ∧
        r1.g.pos.inLen.toNat ≤ 65536 ∧
        r1.g.pos.inPos.toNat ≤ r1.g.pos.inLen.toNat ∧
        r1.g.z.bits = r.g.z.bits ∧
        ∀ tail : List UInt8,
          unseenBits r1.inbuf r1.g.snap ++ Spec.bitsOf tail =
            unseenBits r.inbuf r.g.snap ++ Spec.bitsOf nr2 ++ Spec.bitsOf tail)
    (hsm : startMember.Post r1.g PUnit.unit g2) :
    CheckTrailerNext r
      { r1 with
        g := g2, crc := 4294967295, size := 0 }
      events nr2 := by
  obtain ⟨hph, hhd, hrest1⟩ := hsm
  obtain ⟨hop, hlim, hrest2⟩ := hrest1
  obtain ⟨hinp, hinl, hrest3⟩ := hrest2
  obtain ⟨_, hblk, hrest4⟩ := hrest3
  obtain ⟨hcod, hbits⟩ := hrest4
  have hus_eq : unseenBits r1.inbuf g2.snap = unseenBits r1.inbuf r1.g.snap := by
    simp [unseenBits, Gunzip.snap, hinp, hinl, hbits]
  exact
    ⟨h1.1, by simpa [hus_eq] using h1.2.1, by simpa [hinl] using h1.2.2.1, by
      simpa [hinp, hinl] using h1.2.2.2.1, hph, hhd, hblk, hcod, hbits.trans h1.2.2.2.2.1, hop,
      hlim, rfl, rfl, by simpa [hus_eq] using h1.2.2.2.2.2⟩

private theorem checkTrailer_noPeek_next {r : GunzipRoot} {g2 : Gunzip}
    (h1 :
      TrailerMatches r ∧ r.g.pos.inPos.toNat ≤ r.g.pos.inLen.toNat ∧ r.g.pos.inLen.toNat ≤ 65536)
    (h2 :
      ¬(r.g.pos.eof = true ∧ r.g.pos.inPos = r.g.pos.inLen ∧ r.g.z.bits.count.toNat < 8) ∧
        ¬((!r.g.pos.eof) = true ∧
            (r.g.pos.inPos == r.g.pos.inLen) = true ∧ r.g.z.bits.count.toNat < 8))
    (hsm : startMember.Post r.g PUnit.unit g2) :
    ∃ newlyRead2 : List UInt8,
      CheckTrailerNext r
        { r with
          g := g2, crc := 4294967295, size := 0 }
        [] newlyRead2 := by
  have hus_ne : unseenBits r.inbuf r.g.snap ≠ [] := by
    apply unseenBits_ne_nil_of_slice_or_bits h1.2.2
    by_cases hlt : r.g.pos.inPos.toNat < r.g.pos.inLen.toNat
    · exact Or.inl hlt
    · right
      have heq : r.g.pos.inPos = r.g.pos.inLen := UInt64.toNat_inj.mp (by omega)
      by_cases h8 : r.g.z.bits.count.toNat < 8
      · exfalso
        cases he : r.g.pos.eof
        · exact h2.2 ⟨by simp [he], beq_iff_eq.mpr heq, h8⟩
        · exact h2.1 ⟨he, heq, h8⟩
      · dsimp only [Gunzip.snap]
        omega
  exact
    ⟨[],
      checkTrailer_next_of_start
        ⟨pureEvents_nil, hus_ne, h1.2.2, h1.2.1, rfl, fun tail => by simp [Spec.bitsOf]⟩ hsm⟩

mp prove checkTrailer by
  intro ctx hm w root
  have hpeek :=
    peekMore_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.peekMore"
        peekMore.coreSpec (by simp [checkTrailer.specs]))
  mp_vcgen [hpeek, Spec.bind_ite]
  all_goals try exact trivial
  all_goals try exact absurd ‹false = true› (by decide)
  all_goals try simp only [checkTrailer.Post, CheckTrailerPost, UInt64.ofNat_toNat] at *
  · -- status != 0 (bad trailer)
    have hvm := verdict_match_iff ‹verdict.Post _ _ _ _›
    have hne0 : (‹UInt64›).toNat ≠ 0 := bne_iff_ne.mp ‹(_ != 0) = true›
    refine
      ⟨[], by simp, fun _ =>
        Or.inl ⟨hvm.2 hne0, pureEvents_nil, fun hm => hne0 (hvm.1.mpr hm), trivial⟩⟩
  · -- status == 0, peeked, drained -> done (status = 0)
    obtain ⟨ev, hev, hpk⟩ := ‹∃ ev, _ ∧ peekMore.Post _ _ _ _ _ _ ev _›
    have hvm := verdict_match_iff ‹verdict.Post _ _ _ _›
    have h0 : (‹UInt64›).toNat = 0 :=
      Classical.byContradiction fun hne => ‹¬(_ != 0) = true› (bne_iff_ne.mpr hne)
    have hmatch : TrailerMatches root := hvm.1.mp h0
    refine ⟨ev, hev, fun ⟨_, hlen⟩ => ?_⟩
    have hinEq : root.g.pos.inPos = root.g.pos.inLen :=
      u64_beq_true ‹(root.g.pos.inPos == root.g.pos.inLen) = true›
    have hcnt8 : root.g.z.bits.count.toNat < 8 := by
      simpa [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] using
        ‹decide (root.g.z.bits.count < 8) = true›
    obtain ⟨_, _, hpk_res⟩ := hpk ⟨congrArg UInt64.toNat hinEq, hlen⟩
    rcases hpk_res with ⟨_, _, hpe'⟩ | ⟨b, _, hlen', _, _, hsl'⟩
    · exact Or.inr (Or.inl ⟨trivial, hpe', hmatch, hinEq, hcnt8, trivial⟩)
    · exfalso
      have hdr := ‹drained.Post _ _›
      simp only [drained.Post] at hdr
      have hne : (‹Positions›).inPos ≠ (‹Positions›).inLen := by
        have hlen1 := congrArg List.length hsl'
        simp [inBufSlice, List.length_take, List.length_drop, Vector.length_toList] at hlen1
        intro heq
        rw [heq] at hlen1
        omega
      simp_all [Bool.and_eq_true_iff, beq_iff_eq]
  · -- status == 0, peeked, not drained -> nextMember
    obtain ⟨ev, hev, hpk⟩ := ‹∃ ev, _ ∧ peekMore.Post _ _ _ _ _ _ ev _›
    have hvm := verdict_match_iff ‹verdict.Post _ _ _ _›
    have h0 : (‹UInt64›).toNat = 0 :=
      Classical.byContradiction fun hne => ‹¬(_ != 0) = true› (bne_iff_ne.mpr hne)
    have hmatch : TrailerMatches root := hvm.1.mp h0
    refine ⟨ev, hev, fun ⟨_, hlen⟩ => ?_⟩
    have hinEq : root.g.pos.inPos = root.g.pos.inLen :=
      u64_beq_true ‹(root.g.pos.inPos == root.g.pos.inLen) = true›
    have hcnt8 : root.g.z.bits.count.toNat < 8 := by
      simpa [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] using
        ‹decide (root.g.z.bits.count < 8) = true›
    obtain ⟨_, _, hpk_res⟩ := hpk ⟨congrArg UInt64.toNat hinEq, hlen⟩
    rcases hpk_res with ⟨heof', hinEq', hpe'⟩ | ⟨b, hpe', hlen', hpos', _, hsl'⟩
    · exfalso
      have hdr := ‹drained.Post _ _›
      simp only [drained.Post, heof', beq_iff_eq.mpr hinEq', decide_eq_true hcnt8,
        Bool.and_self] at hdr
      simp_all
    · let inbuf' : Arr UInt8 65536 := ‹Arr UInt8 65536›
      let pos' : Positions := ‹Positions›
      let r1 : GunzipRoot :=
        { root with
          inbuf := inbuf', g := { root.g with pos := pos' } }
      refine
        Or.inr
          (Or.inr
            ⟨trivial, hmatch, [b],
              checkTrailer_next_of_start (r1 := r1) ⟨hpe', ?_, hlen', hpos', rfl, fun tail => ?_⟩
                h_startMember⟩)
      · exact
          unseenBits_ne_nil_of_slice_or_bits hlen'
            (Or.inl
              (by
                have hlen1 := congrArg List.length hsl'
                dsimp only [r1, inbuf', pos', Gunzip.snap]
                simp [inBufSlice, List.length_take, List.length_drop, Vector.length_toList] at hlen1
                omega))
      · have hnil0 : inBufSlice root.inbuf root.g.pos.inPos.toNat root.g.pos.inLen.toNat = [] := by
          simp [inBufSlice, hinEq]
        dsimp only [r1, inbuf', pos', Gunzip.snap]
        simp only [unseenBits, Gunzip.snap, hsl', hnil0]
        rw [show [b] = [] ++ [b] from rfl, stream_append_bitsOf]
        simp only [List.nil_append, List.append_assoc]
  all_goals
    have hvm := verdict_match_iff ‹verdict.Post _ _ _ _›
    have h0 : (‹UInt64›).toNat = 0 :=
      Classical.byContradiction fun hne => ‹¬(_ != 0) = true› (bne_iff_ne.mpr hne)
    have hmatch : TrailerMatches root := hvm.1.mp h0
    first
    | ( have hdr := ‹drained.Post _ _›
        simp only [drained.Post] at hdr
        have htrue :
          (root.g.pos.eof && (root.g.pos.inPos == root.g.pos.inLen) &&
              decide (root.g.z.bits.count.toNat < 8)) =
            true := by
          simp_all
        have hp1 := Bool.and_eq_true_iff.mp htrue
        have hp2 := Bool.and_eq_true_iff.mp hp1.1
        exact
          ⟨[], by simp, fun _ =>
            Or.inr
              (Or.inl
                ⟨trivial, pureEvents_nil, hmatch, u64_beq_true hp2.2, decide_eq_true_eq.mp hp1.2,
                  trivial⟩)⟩)
    | ( refine
          ⟨[], by simp, fun ⟨hpos, hlen⟩ =>
            Or.inr
              (Or.inr
                ⟨trivial, hmatch,
                  checkTrailer_noPeek_next ⟨hmatch, hpos, hlen⟩ ⟨?_, ?_⟩ h_startMember⟩)⟩
        · have hdr := ‹drained.Post _ _›
          simp only [drained.Post] at hdr
          rintro ⟨h1', h2', h3'⟩
          simp_all [Bool.and_eq_true_iff, beq_iff_eq]
        · rintro ⟨h1', h2', h3'⟩
          simp_all [Bool.and_eq_true_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
            UInt64.reduceToNat])

open Std.WP in
private theorem checkTrailer_core_triple {ctx : Core.Ctx}
    (hspec :
      checkTrailer.coreSpec.Holds ctx.width
        (ctx.env
          "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.checkTrailer"))
    (r : GunzipRoot) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.checkTrailer")
        checkTrailer.sig [Data.toVal r] w fun b : UInt64 × GunzipRoot =>
        (Data.toVal b.1, [Data.toVal b.2]))
      True (fun v => ∃ ev, v.2 = w ++ ev ∧ checkTrailer.Post r v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : GunzipRoot => [Data.toVal x]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 h.2)
      r w)
    (fun _ =>
      ⟨trivial, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, checkTrailer.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

/-- Postcondition of `finishStep`: classifies the post-`stepOut` phase/EOF dispatch. -/
private def FinishStepPost (r : GunzipRoot) (lo hi before : Nat) (r' : GunzipRoot)
    (events : List Event) : Prop :=
  r.g.pos.inPos.toNat ≤ r.g.pos.inLen.toNat ∧ r.g.pos.inLen.toNat ≤ 65536 →
    (r.g.phase = gPhaseError ∧
        r'.g.phase = gPhaseError ∧
        ∃ e3 e4, events = e3 ++ e4 ∧ PureEvents e3 [] [] ∧ ExitEventsStatus 1 e4 [] []) ∨
      (r.g.phase = gPhaseCheck ∧
        ((r'.g.phase = gPhaseCheck ∧
            ∃ e3 e4,
              events = e3 ++ e4 ∧
                PureEvents e3 [] [] ∧ ExitEventsStatus 2 e4 [] [] ∧ ¬TrailerMatches r) ∨
          (r'.g.phase = gPhaseCheck ∧
            ∃ e3 e4,
              events = e3 ++ e4 ∧
                PureEvents e3 [] [] ∧
                ExitEventsStatus 0 e4 [] [] ∧
                TrailerMatches r ∧ r.g.pos.inPos = r.g.pos.inLen ∧ r.g.z.bits.count.toNat < 8) ∨
          (TrailerMatches r ∧
            ∃ newlyRead2 : List UInt8, CheckTrailerNext r r' events newlyRead2))) ∨
      (r.g.phase ≠ gPhaseError ∧
        r.g.phase ≠ gPhaseCheck ∧
        ((r.g.pos.eof = true ∧ hi = lo ∧ r.g.pos.inPos.toNat = before) ∨ (r' = r ∧ events = [])))

set_option mp.autoProve false in
-- Dispatches after `stepOut`: exits on decode error, checks trailer on `phaseCheck`, detects
-- truncated EOF mid-member, and calls `finish` whenever `status < 256`.
private mp def finishStep (r : &mut GunzipRoot) (lo hi before : UInt64) ensures
  FinishStepPost r lo hi before r' events : Unit := do
  if r.g.phase == phaseError then
    finish 1
  else if r.g.phase == phaseCheck then
    let status := checkTrailer (&mut r)
    if status < 256 then
      finish status
  else if r.g.pos.eof && hi == lo && r.g.pos.inPos == before then
    -- nothing more can be decoded, so the input ended inside a member
    r.g.phase := phaseError
    finish 1

mp prove finishStep by
  intro ctx hm w
  have hchk :=
    checkTrailer_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.checkTrailer"
        checkTrailer.coreSpec (by simp [finishStep.specs]))
  have hfin :=
    finish_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finish"
        finish.coreSpec (by simp [finishStep.specs]))
  mp_vcgen [hchk, hfin, Spec.bind_ite]
  all_goals try exact trivial
  all_goals try exact absurd ‹false = true› (by decide)
  all_goals
    try simp only [finish.Pre, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, decide_eq_true_eq] at *
  all_goals try omega
  · -- phaseError, status = 1 < 256 -> finish 1
    obtain ⟨ev4, hev4, hex4⟩ := ‹∃ ev, _ ∧ finish.Post 1 _ _ ev _›
    have hph : r.g.phase = gPhaseError := u64_beq_true ‹_›
    refine ⟨ev4, hev4, fun _ => Or.inl ⟨hph, hph, [], ev4, rfl, pureEvents_nil, ?_⟩⟩
    simpa [finish.Post] using hex4
  · -- phaseCheck, status < 256 -> finish status
    obtain ⟨ev3, hev3, hct⟩ := ‹∃ ev, _ ∧ checkTrailer.Post _ _ _ _ ev _›
    obtain ⟨ev4, hev4, hex4⟩ := ‹∃ ev, _ ∧ finish.Post _ _ _ ev _›
    have hph : r.g.phase = gPhaseCheck := u64_beq_true ‹_›
    refine ⟨ev3 ++ ev4, by simp [hev4, hev3], fun hb => ?_⟩
    simp only [checkTrailer.Post, CheckTrailerPost, UInt64.ofNat_toNat] at hct
    rcases hct hb with ⟨hst, hpe3, hbad, hph'⟩ | ⟨hst, hpe3, hok, hin, hcnt, hph'⟩ | ⟨hst, _, _⟩
    · subst hst
      exact
        Or.inr
          (Or.inl
            ⟨hph,
              Or.inl
                ⟨hph'.trans hph, ev3, ev4, rfl, hpe3, by simpa [finish.Post] using hex4, hbad⟩⟩)
    · subst hst
      exact
        Or.inr
          (Or.inl
            ⟨hph,
              Or.inr
                (Or.inl
                  ⟨hph'.trans hph, ev3, ev4, rfl, hpe3, by simpa [finish.Post] using hex4, hok, hin,
                    hcnt⟩)⟩)
    · exfalso
      have hst' := congrArg UInt64.toNat hst
      simp only [UInt64.reduceToNat] at hst'
      omega
  · -- phaseCheck, status >= 256 -> continue nextMember
    obtain ⟨ev3, hev3, hct⟩ := ‹∃ ev, _ ∧ checkTrailer.Post _ _ _ _ ev _›
    have hph : r.g.phase = gPhaseCheck := u64_beq_true ‹_›
    refine ⟨ev3, hev3, fun hb => ?_⟩
    simp only [checkTrailer.Post, CheckTrailerPost, UInt64.ofNat_toNat] at hct
    rcases hct hb with ⟨hst, _⟩ | ⟨hst, _⟩ | ⟨_, hok, nr2, hnext⟩
    · exfalso
      have hst' := congrArg UInt64.toNat hst
      simp only [UInt64.reduceToNat] at hst'
      omega
    · exfalso
      have hst' := congrArg UInt64.toNat hst
      simp only [UInt64.reduceToNat] at hst'
      omega
    · exact Or.inr (Or.inl ⟨hph, Or.inr (Or.inr ⟨hok, nr2, hnext⟩)⟩)
  · -- phase <= 2, eof && hi == lo && inPos == before -> finish 1
    obtain ⟨ev4, hev4, _⟩ := ‹∃ ev, _ ∧ finish.Post 1 _ _ ev _›
    have hneE : r.g.phase ≠ gPhaseError := u64_beq_false ‹_›
    have hneC : r.g.phase ≠ gPhaseCheck := u64_beq_false ‹_›
    have hall : r.g.pos.eof = true ∧ hi.toNat = lo.toNat ∧ r.g.pos.inPos.toNat = before.toNat :=
      ⟨‹r.g.pos.eof = true›, congrArg UInt64.toNat (u64_beq_true ‹(hi == lo) = true›),
        congrArg UInt64.toNat (u64_beq_true ‹(r.g.pos.inPos == before) = true›)⟩
    exact ⟨ev4, hev4, fun _ => Or.inr (Or.inr ⟨hneE, hneC, Or.inl hall⟩)⟩
  all_goals
    have hneE : r.g.phase ≠ gPhaseError := u64_beq_false ‹_›
    have hneC : r.g.phase ≠ gPhaseCheck := u64_beq_false ‹_›
    exact ⟨[], by simp, fun _ => Or.inr (Or.inr ⟨hneE, hneC, Or.inr ⟨rfl, rfl⟩⟩)⟩

open Std.WP in
private theorem finishStep_core_triple {ctx : Core.Ctx}
    (hspec :
      finishStep.coreSpec.Holds ctx.width
        (ctx.env
          "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finishStep"))
    (r : GunzipRoot) (args : UInt64 × UInt64 × UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finishStep")
        finishStep.sig [Data.toVal r, Data.toVal args.1, Data.toVal args.2.1, Data.toVal args.2.2] w
        fun b : PUnit × GunzipRoot => (Data.toVal b.1, [Data.toVal b.2]))
      True
      (fun v =>
        ∃ ev, v.2 = w ++ ev ∧ finishStep.Post r args.1 args.2.1 args.2.2 v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : GunzipRoot × UInt64 × UInt64 × UInt64 =>
      [Data.toVal x.1, Data.toVal x.2.1, Data.toVal x.2.2.1, Data.toVal x.2.2.2]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext (Subsingleton.elim _ _) h.2)
      (r, args) w)
    (fun _ =>
      ⟨trivial, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, finishStep.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

set_option mp.autoProve false in
public mp def gunzipStep (r : &mut GunzipRoot) ensures
  GunzipStateOk r trace → GunzipStateOk r' (trace ++ events) : Unit := do
  if r.g.phase > phaseTrailer then
    return
  fillInput (&mut r.inbuf) (&mut r.g.pos)
  let lo := r.g.pos.outPos
  let before := r.g.pos.inPos
  readMember (&mut r.g) (&r.inbuf) (&mut r.win)
  let hi := r.g.pos.outPos
  stepOut (&mut r) lo
  finishStep (&mut r) lo hi before

mp prove gunzipStep by
  intro ctx hm w
  have hfill :=
    fillInput_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.fillInput"
        fillInput.coreSpec (by simp [gunzipStep.specs]))
  have hstep :=
    stepOut_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.stepOut"
        stepOut.coreSpec (by simp [gunzipStep.specs]))
  have hfin :=
    finishStep_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finishStep"
        finishStep.coreSpec (by simp [gunzipStep.specs]))
  have hfin' :
    ∀ (r : GunzipRoot) (lo hi before : UInt64) (w : World),
      Std.WP.Triple
        (Effect.call ctx
          (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finishStep")
          finishStep.sig [Data.toVal r, Data.toVal lo, Data.toVal hi, Data.toVal before] w
          fun b : PUnit × GunzipRoot => (Data.toVal b.1, [Data.toVal b.2]))
        True
        (fun v => ∃ ev, v.2 = w ++ ev ∧ finishStep.Post r lo hi before v.1.1 v.1.2 w ev ctx.width)
        Lean.Order.bot :=
    fun r lo hi before w => hfin r (lo, hi, before) w
  mp_vcgen [hfill, hstep, hfin', Spec.bind_ite]
  all_goals try exact trivial
  · -- phase > phaseTrailer -> no-op
    refine ⟨[], by simp, fun hst => ?_⟩
    simpa [List.append_nil] using hst
  · -- phase ≤ phaseTrailer -> fillInput, readMember, stepOut, finishStep
    rename_i _u1 inbuf1 pos1 _w1 _hfi_ex _u2 g1 win1 _u3 r2 _w2 _hso_ex _u4 r3 _w3 _hfs_ex
    obtain ⟨ev1, hev1, hfi⟩ := _hfi_ex
    obtain ⟨ev2, hev2, hso⟩ := _hso_ex
    obtain ⟨ev3, hev3, hfs⟩ := _hfs_ex
    refine ⟨ev1 ++ ev2 ++ ev3, by simp [hev3, hev2, hev1, List.append_assoc], fun hst => ?_⟩
    have hple2 : r.g.phase.toNat ≤ 2 := by
      have hnot : ¬(2 < r.g.phase.toNat) := by
        simpa [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] using h_else
      omega
    have hr : GunzipRunning r.g.snap r.inbuf r.win r.crc r.size w := by
      simpa [GunzipStateOk, hple2] using hst
    obtain ⟨pastMember, prefixOut, curOut, p0, hpast⟩ := hr.atState
    obtain ⟨nr1, hpe1, h1len, h1pos, h1pos0, h1out, h1lim, h1sl⟩ := hfi ⟨hr.inPos, hr.inLen⟩
    have hsame : SameNonInput r.g.snap ({ r.g with pos := pos1 }).snap :=
      ⟨rfl, rfl, rfl, rfl, rfl, h1out, h1lim, rfl, rfl⟩
    have hus1 :
      unseenBits inbuf1 ({ r.g with pos := pos1 }).snap =
        unseenBits r.inbuf r.g.snap ++ Spec.bitsOf nr1 := by
      simp only [unseenBits, Gunzip.snap, h1sl]
      exact stream_append_bitsOf _ _ _
    have hminv_in := memberStateInv_sameNonInput hsame hpast.minv
    have hlim_le : pos1.limit.toNat ≤ 98304 := by
      have h1 := hr.outPos
      have h2 := hr.limit
      dsimp only [Gunzip.snap] at h1 h2
      rw [h1lim]
      omega
    have hout_le_lim : pos1.outPos.toNat ≤ pos1.limit.toNat := by
      have h2 := hr.limit
      dsimp only [Gunzip.snap] at h2
      rw [h1out, h1lim]
      omega
    obtain ⟨p1, hrm⟩ := h_readMember h1len h1pos hlim_le hout_le_lim hr.phaseLe p0 hminv_in
    have hso_pre :
      pos1.outPos.toNat ≤ g1.pos.outPos.toNat ∧
        g1.pos.outPos.toNat ≤ 98304 ∧ g1.pos.outPos.toNat - pos1.outPos.toNat ≤ 65536 :=
      ⟨hrm.outPosGe, by
        have h1 := hrm.outPosLe
        have h2 := hrm.limit
        dsimp only [Gunzip.snap] at h1 h2
        rw [h2] at h1
        omega, by
        have h1 := hrm.outPosLe
        have h2 := hrm.limit
        have h3 := hr.limit
        dsimp only [Gunzip.snap] at h1 h2 h3
        rw [h2, h1lim] at h1
        rw [h1out]
        omega⟩
    obtain ⟨hph2, hhd2, hz2, hw2, hib2, hslide2, hpe2, hcrc2, hsz2⟩ := hso hso_pre
    let hstepCtx : GunzipStepCtx :=
      ⟨r.g.snap, ({ r.g with pos := pos1 }).snap, g1.snap, r.inbuf, inbuf1, r.win, win1, r.crc,
        r2.crc, r.size, r2.size, w, ev1, ev2, nr1,
        WindowSlice win1 pos1.outPos.toNat g1.pos.outPos.toNat, p0, p1, pastMember, prefixOut,
        curOut⟩
    have hctxOk : hstepCtx.Ok :=
      ⟨hr, hpast, hsame, h1len, hus1, hpe1, hrm, hpe2, fun _ => rfl, fun _ => hcrc2, fun _ => hsz2⟩
    have hpos_r2 : r2.g.pos.inPos.toNat ≤ r2.g.pos.inLen.toNat ∧ r2.g.pos.inLen.toNat ≤ 65536 := by
      have hhi_le := hso_pre.2.1
      have hwm_self :
        WindowMatches (win1.toList.take g1.pos.outPos.toNat) g1.pos.outPos.toNat win1 :=
        ⟨by simp [List.length_take, Vector.length_toList, hhi_le],
          Or.inl (by simp [List.length_take, Vector.length_toList, hhi_le]), by
          simp [List.length_take, Vector.length_toList, hhi_le]⟩
      have hslide_p := hslide2 (win1.toList.take g1.pos.outPos.toNat) hwm_self
      have hlen1 := hrm.inLen
      have hpos1 := hrm.inPosLe
      dsimp only [Gunzip.snap] at hlen1 hpos1
      exact
        ⟨by
          rw [hslide_p.2.2.2.1, hslide_p.2.2.2.2.1]
          exact hpos1, by
          rw [hslide_p.2.2.2.2.1]
          dsimp only
          rw [hlen1]
          exact h1len⟩
    rcases hfs hpos_r2 with ⟨herr2, herr', e3, e4, rfl, hpe3, hex4⟩ | ⟨hchk2, hchk_arm⟩ |
      ⟨hneE2, hneC2, hstay_arm⟩
    · -- phaseError -> exit 1
      have herr1 : g1.phase = gPhaseError := hph2.symm.trans herr2
      have hgt : ¬(r3.g.phase.toNat ≤ 2) := by
        rw [herr']
        decide
      simp only [GunzipStateOk, hgt, ↓reduceIte]
      simpa [List.append_assoc] using
        gunzipRunning_step_exit hstepCtx hctxOk (.error hpe3 hex4 herr1)
    · have hchk1 : g1.phase = gPhaseCheck := hph2.symm.trans hchk2
      rcases hchk_arm with ⟨hchk', e3, e4, rfl, hpe3, hex4, hbad⟩ |
        ⟨hchk', e3, e4, rfl, hpe3, hex4, hok, hin2, hcnt2⟩ | ⟨hok, nr2, hnext⟩
      · -- bad trailer -> exit 2
        have hgt : ¬(r3.g.phase.toNat ≤ 2) := by
          rw [hchk']
          decide
        simp only [GunzipStateOk, hgt, ↓reduceIte]
        simpa [List.append_assoc] using
          gunzipRunning_step_exit hstepCtx hctxOk
            (.badTrailer hpe3 hex4 hchk1
              (by simpa [hstepCtx, Gunzip.snap, TrailerMatches, hw2] using hbad))
      · -- valid trailer at EOF -> exit 0
        have hgt : ¬(r3.g.phase.toNat ≤ 2) := by
          rw [hchk']
          decide
        have hne1 : g1.phase ≠ gPhaseError := by
          rw [hchk1]
          decide
        have hsl := hslide2 p1.hist (memberStateInv_window hrm.minv hne1)
        simp only [GunzipStateOk, hgt, ↓reduceIte]
        simpa [List.append_assoc] using
          gunzipRunning_step_exit hstepCtx hctxOk
            (.done hpe3 hex4 hchk1
              (by simpa [hstepCtx, Gunzip.snap, TrailerMatches, hw2] using hok.1)
              (by simpa [hstepCtx, Gunzip.snap, TrailerMatches, hw2] using hok.2)
              (by simpa [hstepCtx, Gunzip.snap, hsl.2.2.2.1, hsl.2.2.2.2.1] using hin2)
              (by simpa [hstepCtx, Gunzip.snap, hz2] using hcnt2))
      · -- valid trailer with more input -> continue nextMember
        have hne1 : g1.phase ≠ gPhaseError := by
          rw [hchk1]
          decide
        have hsl := hslide2 p1.hist (memberStateInv_window hrm.minv hne1)
        have hus_r2 : unseenBits r2.inbuf r2.g.snap = unseenBits inbuf1 g1.snap := by
          simp [unseenBits, Gunzip.snap, hib2, hsl.2.2.2.1, hsl.2.2.2.2.1, hz2]
        have hle2' : r3.g.phase.toNat ≤ 2 := by
          rw [hnext.phase]
          decide
        simp only [GunzipStateOk, hle2', ↓reduceIte]
        simpa [List.append_assoc] using
          gunzipRunning_step_continue hstepCtx hctxOk
            (.nextMember
              ⟨hnext.pure, hchk1, by simpa [hstepCtx, Gunzip.snap, TrailerMatches, hw2] using hok.1,
                by simpa [hstepCtx, Gunzip.snap, TrailerMatches, hw2] using hok.2, hnext.unseenNe,
                hnext.inLen, hnext.inPos, hnext.phase, congrArg GzHeader.state hnext.head,
                congrArg GzHeader.flg hnext.head, congrArg GzHeader.skip hnext.head, hnext.block,
                hnext.codes, hnext.bits.trans (by simp [hz2, hstepCtx, Gunzip.snap]), hnext.outPos,
                hnext.limit, fun tail => by simpa [hstepCtx, hus_r2] using hnext.unseenEq tail⟩
              hnext.crc hnext.size)
    · have hneE1 : g1.phase ≠ gPhaseError := fun e => hneE2 (hph2.trans e)
      have hneC1 : g1.phase ≠ gPhaseCheck := fun e => hneC2 (hph2.trans e)
      have hle2_1 : g1.phase.toNat ≤ 2 := phase_le_two_of_ne hrm.minv hneE1 hneC1
      have hsl := hslide2 p1.hist (memberStateInv_window hrm.minv hneE1)
      rcases hstay_arm with ⟨heof2, hhi_lo, _⟩ | ⟨rfl, rfl⟩
      · exfalso
        exact
          gunzipStep_eof_stopped_absurd hrm
            ⟨by
              dsimp only [Gunzip.snap]
              rw [h1lim, h1out]
              exact hr.limit, by simpa [Gunzip.snap, hsl.2.2.2.2.2] using heof2,
              UInt64.toNat_inj.mp hhi_lo, hle2_1⟩
      · have hle2' : r3.g.phase.toNat ≤ 2 := by
          rw [hph2]
          exact hle2_1
        simp only [GunzipStateOk, hle2', ↓reduceIte]
        simpa [List.append_assoc] using
          gunzipRunning_step_continue (st2 := r3.g.snap) (win2 := r3.win) hstepCtx hctxOk
            (.stayMember
              ⟨hle2_1, hph2, congrArg GzHeader.state hhd2, congrArg GzHeader.flg hhd2,
                congrArg GzHeader.skip hhd2, hz2, hsl.2.2.2.1, hsl.2.2.2.2.1, hsl.2.2.2.2.2,
                congrArg Trailer.crc hw2, congrArg Trailer.size hw2, hsl.2.1, hsl.2.2.1, hib2, rfl,
                hsl.1⟩
              rfl rfl)

mp program gunzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.BitReader, Millipede.Lib.Crc32, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Gzip.Huffman, Millipede.Examples.Gzip.Inflate, Millipede.Examples.Gzip.Gzip,
  Millipede.Examples.Gzip.Deflate](root : GunzipRoot) init gunzipInit step gunzipStep trace
  (fun r t => GunzipStateOk r t) invariant fun _ => True

/-- The trace invariant of `gunzip` holds: `gunzipInit` writes no payload yet into the running
state, and `gunzipStep` moves either to the next running state or to `GunzipTraceOk` on exit. -/
public theorem gunzip_traceObligations : gunzip.TraceObligations where
  establishes _ _w _ _ _ _ post := post
  preserves _ _w _ _ _ inv _ _ post := post inv
  enables _ _ _ := trivial

open Link Sim in
/-- Bundled compiler and runtime assumptions for a compiled reactor's trace theorem.
This is data and proof evidence. -/
public structure ReactorRun (entry : ProgramEntry) (initSpec stepSpec : Core.Spec)
    (assumed : Event → Prop) where
  /-- target compiler toolchain -/
  toolchain : Toolchain
  /-- oracle-indexed core environment -/
  meaning : Oracle → Core.Env
  /-- program specifications -/
  specs : ProgramSpecs
  /-- runtime oracle -/
  oracle : Oracle
  /-- initial reactor state -/
  sourceStart : Reactor.State
  /-- target machine semantics -/
  machine : Semantics
  /-- initial machine state -/
  start : machine.State
  /-- stack pointer accessor -/
  stackPointer : machine.State → Nat
  /-- top of stack address -/
  stackTop : Nat
  /-- optional stack bound -/
  stackBound : Option Nat
  /-- optional step bound -/
  stepBound : Option Nat
  /-- compiler headline simulation theorem holds -/
  holds :
    Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) entry) machine sourceStart
      start stackPointer stackTop stackBound stepBound
  /-- program sources meet their obligations -/
  obligations : SourceObligations toolchain meaning entry specs
  /-- reactor init and step contracts match `initSpec` and `stepSpec` -/
  contracts :
    specs.contracts entry.init = initSpec.contract ∧ specs.contracts entry.step = stepSpec.contract
  /-- oracle meets assumed environment properties -/
  meets : OracleMeets oracle assumed
  /-- reactor starts cleanly at `sourceStart` -/
  starts : Reactor.start toolchain.width entry = some sourceStart

open Link Sim in
/-- Where the headline theorem holds of `gunzip`, its sources meet their obligations, the
contracts of its reactor are those of `gunzipInit` and `gunzipStep`, and the oracle meets
`gunzip.Assumed`, every prefix of the compiled program's trace meets `GunzipTraceOk`: no event
follows `exit`, status `0` guarantees non-empty input decoding via `Spec.gunzip` to the emitted
bytes, and any non-zero `exit` guarantees empty input or `Spec.gunzip` returning `none`. -/
public theorem gunzip_decodes
    (run : ReactorRun gunzip gunzipInit.coreSpec gunzipStep.coreSpec gunzip.Assumed) :
    ∀ trace, run.machine.PrefixTraces run.start trace → GunzipTraceOk trace :=
  Io.Reactor.prefixInvariant (init := ⟨gunzipInit.Pre, gunzipInit.Post⟩) (step :=
    ⟨gunzipStep.Pre, gunzipStep.Post⟩) run.holds run.obligations run.contracts run.meets run.starts
    gunzip_traceObligations
    ⟨gunzipTraceOk_prefixClosed, gunzipTraceOk_nil, fun r t (h : gunzip.TraceInvariant r t) => by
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
`hashes`). This is data. -/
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
@[expose]
public def GzipRoot.model (r : GzipRoot) : GzipModel :=
  ⟨r.tabs, r.bits, r.crc, r.size, r.done⟩

/-- Model-level trace invariant for `gzip`. -/
public abbrev GzipModel.StateOk (m : GzipModel) (trace : List Event) : Prop :=
  GzipStateOk m.done (TablesOk m.tabs) m.bits m.crc m.size trace

set_option mp.autoProve false in
-- The CRC `crc` after the first `len` bytes of `raw`.
mp def crcBlock (raw : &(Arr UInt8 65535)) (len : usize) (crc : UInt64) ensures
  len ≤ 65535 → result = (crcFold crc.toUInt64 (raw.toList.take len)).toNat : UInt64 := do
  if len > 65535 then
    return crc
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
  case
    pre.Millipede.Lib.crc32.else =>
    simp only [crc32.Pre, crcTab.make.Post, Slice.len, Nat.sub_zero, List.drop_zero] at *
    refine ⟨h_make, ?_⟩
    by_cases h65 : len = 65535 <;> simp_all [List.length_take, Vector.length_toList] <;> omega
  case post.else =>
    simp only [crcBlock.Post, crc32.Post, Nat.sub_zero, List.drop_zero] at *
    have hx : x.toList = raw.toList.take len := by
      by_cases h65 : len = 65535 <;> simp_all [List.take_of_length_le, Vector.length_toList]
    intro _
    simpa [hx, UInt64.ofNat_toNat] using h_crc32

set_option mp.autoProve false in
-- Writes the ten-byte gzip header without a name or a time, made on Unix.
private mp def emitHeader (fd : UInt64) requires fd = 1 ensures
  PureEvents events gzipHeaderBytes [] : Unit := do
  let _ := putByte fd 31
  let _ := putByte fd 139
  let _ := putByte fd 8
  for _ in 0...<6
      invariant pref _ => PureEvents events (List.replicate pref.length 0) [] do
    let _ := putByte fd 0
  let _ := putByte fd 3

mp prove emitHeader by
  intro ctx _ w fd
  have hp := Io.putByte_triple (sig := putByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitHeader, emitHeader.Pre, emitHeader.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hp, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
  · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit =>
    simp only [Scalar.toNat_usize]
    omega
  case loop_entry => exact ⟨trivial, [], by simp, by simpa using pureEvents_nil⟩
  case loop_exit =>
    exact
      ⟨UInt64.toNat_inj.mp (by simpa [emitHeader.Pre] using h_pre), by simp [UInt64.reduceToNat]⟩
  case loop_exit =>
    obtain ⟨e₁, hw₁, hp₁⟩ := ‹∃ e, _ ∧ PureEvents [e] [(31 : UInt64).toUInt8] []›
    obtain ⟨e₂, hw₂, hp₂⟩ := ‹∃ e, _ ∧ PureEvents [e] [(139 : UInt64).toUInt8] []›
    obtain ⟨e₃, hw₃, hp₃⟩ := ‹∃ e, _ ∧ PureEvents [e] [(8 : UInt64).toUInt8] []›
    obtain ⟨-, -, ev, hw, hinv⟩ := hinv
    obtain ⟨e₄, hw₄, hp₄⟩ := ‹∃ e, _ ∧ PureEvents [e] [(3 : UInt64).toUInt8] []›
    refine ⟨[e₁, e₂, e₃] ++ ev ++ [e₄], by simp [hw₄, hw, hw₃, hw₂, hw₁], ?_⟩
    have hp :=
      pureEvents_append (pureEvents_append (pureEvents_append (pureEvents_append hp₁ hp₂) hp₃) hinv)
        hp₄
    simpa [emitHeader.Post, gzipHeaderBytes, Millipede.length_range_usize] using hp
  all_goals
    first
    |
      exact
        ⟨UInt64.toNat_inj.mp (by simpa [emitHeader.Pre] using h_pre), by simp [UInt64.reduceToNat]⟩
    | ( obtain ⟨-, -, ev, hw, hinv⟩ := hinv
        obtain ⟨e, hew, hpe⟩ := ‹∃ e, _›
        refine ⟨trivial, ev ++ [e], by simp [hew, hw], ?_⟩
        simpa [List.replicate_succ'] using pureEvents_append hinv hpe)

set_option mp.autoProve false in
-- Reads up to 65535 bytes into `raw`, setting `ended` when input reaches EOF.
private mp def readChunk (raw : &mut (Arr UInt8 65535)) (ended : &mut Bool) requires
  ended = false ensures result ≤ 65535 ∧ PureEvents events [] (raw'.toList.take result) : usize :=
  do
  let mut len : usize := 0
  for i in 0...<65535
      invariant pref suff =>
      (ended' = false → len' = pref.length) ∧
        (suff ≠ [] → ended' = false) ∧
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
  have hget := Io.getByte_triple (sig := getByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [readChunk, readChunk.Pre, readChunk.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm,
    hget, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
  · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    simp only [Scalar.toNat_usize]
    omega
  case
    loop_entry.i =>
    refine
      ⟨?_, ⟨fun _ => rfl, fun _ => h_pre, by omega⟩, [], by simp, by simpa using pureEvents_nil⟩
    simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
  case
    loop_step.i.then =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_then
    obtain ⟨-, ⟨-, -, hle⟩, ev, hw, hpe⟩ := hinv
    obtain ⟨e, hew, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨hlt, _⟩ | ⟨_, hpe'⟩
    · exact
        False.elim
          (by
            have := UInt64.lt_iff_toNat_lt.mp hlt
            simp only [UInt64.reduceToNat] at this
            omega)
    · refine
        ⟨?_, ⟨fun h => Bool.noConfusion h, fun hne => False.elim (hne rfl), hle⟩, ev ++ [e], by
          simp [hew, hw], ?_⟩
      · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
      · simpa using pureEvents_append hpe hpe'
  case loop_step.i.else =>
    have hsp := Range.split_usize hsplit
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_else
    obtain ⟨-, ⟨hlen, hsuff, -⟩, ev, hw, hpe⟩ := hinv
    have hend : _ := hsuff (by simp)
    have hlenEq : _ := hlen hend
    obtain ⟨e, hew, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨_hlt, hpe'⟩ | ⟨hge, _⟩
    · refine
        ⟨?_, ⟨fun _ => by simp [hsp.1], fun _ => hend, by omega⟩, ev ++ [e], by simp [hew, hw], ?_⟩
      · simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
      · have hpi : i < 65535 := by omega
        rw [take_set_succ_vec _ hpi]
        simpa [hlenEq, hsp.1] using pureEvents_append hpe hpe'
    · exact
        False.elim
          (by
            have := UInt64.le_iff_toNat_le.mp hge
            simp only [UInt64.reduceToNat] at this
            omega)
  case loop_exit.i =>
    obtain ⟨-, ⟨-, -, hle⟩, ev, hw, hpe⟩ := hinv
    exact ⟨ev, hw, hle, hpe⟩
  all_goals
    first
    | ( obtain ⟨_, _⟩ := Range.split_usize hsplit
        try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq] at *
        exfalso
        omega)
    | ( simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
        exfalso
        have : (255 : UInt64).toNat = 255 := rfl
        omega)

-- Initializes the compressor's tables, bit buffer, CRC, size, and `done` flag, and writes the
-- ten-byte gzip header.
attribute [local grind =] tables.Post in
public mp def gzipInit (r : &mut GzipRoot) ensures
  r'.done = false ∧
    TablesOk r'.tabs ∧
    r'.bits.bits.toNat = 0 ∧
    r'.bits.count.toNat = 0 ∧
    r'.crc = 0xFFFFFFFF ∧ r'.size = 0 ∧ PureEvents events gzipHeaderBytes [] :
  Unit := do
  tables (&mut r.tabs)
  r.bits := ⟨0, 0⟩
  r.crc := 4294967295
  r.size := 0
  r.done := false
  emitHeader 1

open Std.WP in
private theorem readChunk_core_triple {ctx : Core.Ctx}
    (hspec :
      readChunk.coreSpec.Holds ctx.width
        (ctx.env
          "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.readChunk"))
    (raw : Arr UInt8 65535) (ended : Bool) (w : World) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.readChunk")
        readChunk.sig [Data.toVal raw, Data.toVal ended] w fun b : usize × Arr UInt8 65535 × Bool =>
        (Data.toVal b.1, [Data.toVal b.2.1, Data.toVal b.2.2]))
      (ended = false)
      (fun v => ∃ ev, v.2 = w ++ ev ∧ readChunk.Post raw ended v.1.1 v.1.2.1 v.1.2.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 65535 × Bool =>
      [Data.toVal x.1, Data.toVal x.2]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
      (raw, ended) w)
    (fun hpre =>
      ⟨hpre, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, readChunk.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

private theorem pureEvents_read_write {e1 e2 : List Event} {r w : List UInt8}
    (h1 : PureEvents e1 [] r) (h2 : PureEvents e2 w []) : PureEvents (e1 ++ e2) w r := by
  simpa using pureEvents_append h1 h2

private theorem exitEvents_write_finish {e1 e2 : List Event} {out : List UInt8}
    (h1 : PureEvents e1 out []) (h2 : ExitEvents e2 [] []) : ExitEvents (e1 ++ e2) out [] := by
  simpa using exitEvents_append_left h1 h2

private theorem crcFold_ofNat_toNat (crc : UInt64) (bs : List UInt8) :
    crcFold (UInt64.ofNat crc.toNat) bs = crcFold crc bs := by simp [UInt64.ofNat_toNat]

private theorem add_usizeToWord_toNat (s : UInt64) {n : Nat} (hn : n ≤ 65535) :
    (s + UInt64.ofNat n).toNat = (s.toNat + n) % 2 ^ 64 := by
  simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem length_take_arr65535 (v : Arr UInt8 65535) {n : Nat} (hn : n ≤ 65535) :
    (v.toList.take n).length = n := by simp [Vector.length_toList, hn]

set_option mp.autoProve false in
-- Reads one chunk, compresses it when non-empty, writes the compressed bytes, and reports whether
-- EOF was reached.
private mp def gzipBlock (r : &mut GzipRoot) ensures
  r'.done = r.done ∧
    (GzipRunning (TablesOk r.tabs) r.bits r.crc r.size trace →
      GzipRunning (TablesOk r'.tabs) r'.bits r'.crc r'.size (trace ++ events)) :
  Bool := do
  let mut ended := false
  let len := readChunk (&mut r.raw) (&mut ended)
  if len == 0 then
    return ended
  r.crc := crcBlock (&r.raw) len r.crc
  r.size := r.size +% len.toUInt64
  let k := packBlock (&r.raw) len (&mut r.hashes) (&r.tabs) (&mut r.bits) (&mut r.packed)
  emitBytes (&r.packed[0...<k])
  return ended

mp prove gzipBlock by
  intro ctx hm w root
  have hread :=
    readChunk_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.readChunk"
        readChunk.coreSpec (by simp [gzipBlock.specs]))
  have hemit :=
    emitBytes_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitBytes"
        emitBytes.coreSpec (by simp [gzipBlock.specs]))
  mp_vcgen [hread, hemit, Spec.bind_ite]
  all_goals
    try
      simp only [gzipBlock.Post, readChunk.Post, emitBytes.Post, crcBlock.Pre, crcBlock.Post,
        packBlock.Pre, packBlock.Post, decide_eq_true_eq, beq_iff_eq, Nat.zero_add, Nat.sub_zero,
        List.drop_zero, sizeMax_eq, Scalar.toNat_usize, Scalar.bound_usize] at *
  all_goals try exact trivial
  all_goals try omega
  all_goals
    first
    | ( obtain ⟨ev1, hev1, hle, hpe1⟩ := ‹∃ ev, _ ∧ _ ≤ 65535 ∧ PureEvents ev [] _›
        refine ⟨ev1, hev1, trivial, fun hr => ?_⟩
        subst ‹_ = 0›
        exact gzipRunning_step_empty hr (by simpa using hpe1))
    | ( obtain ⟨_, _, hle, _⟩ := ‹∃ ev, _ ∧ _ ≤ 65535 ∧ PureEvents ev [] _›
        exact hle)
    | ( obtain ⟨hk, _⟩ := ‹_ ≤ 81920 ∧ _›
        have hx := slice_toList_of_ite ‹if True ∧ _ = 81920 then _ else _›
        simp only [Slice.len, hx, List.length_take, Vector.length_toList]
        omega)
    | ( obtain ⟨ev1, hev1, hle, hpe1⟩ := ‹∃ ev, _ ∧ _ ≤ 65535 ∧ PureEvents ev [] _›
        obtain ⟨ev2, hev2, hpe2⟩ := ‹∃ ev, _ ∧ PureEvents ev _ []›
        obtain ⟨hk, hblk⟩ := ‹_ ≤ 81920 ∧ _›
        have hcrc := ‹_ ≤ 65535 → _› hle
        have hx := slice_toList_of_ite ‹if True ∧ _ = 81920 then _ else _›
        refine ⟨ev1 ++ ev2, by simp [hev2, hev1], trivial, fun hr => ?_⟩
        obtain ⟨b, hbValid, hbApp⟩ := hblk hr.tabs
        rw [hx] at hpe2
        exact
          gzipRunning_step hr
            ⟨pureEvents_read_write hpe1 hpe2, by simpa [crcFold_ofNat_toNat] using hcrc, by
              rw [length_take_arr65535 _ hle]
              exact add_usizeToWord_toNat root.size hle, hbValid, by
              simpa [List.length_take, Vector.length_toList, hk] using hbApp⟩)

set_option mp.autoProve false in
-- Writes the final empty block, trailer, and exit event at end of input.
private mp def gzipFinish (r : &mut GzipRoot) ensures
  r'.done = true ∧
    (GzipRunning (TablesOk r.tabs) r.bits r.crc r.size trace → GzipTraceOk (trace ++ events)) :
  Unit := do
  let t := finishStream (&mut r.bits) (&mut r.packed) r.crc r.size
  emitBytes (&r.packed[0...<t])
  r.done := true
  finish 0

mp prove gzipFinish by
  intro ctx hm w
  have hemit :=
    emitBytes_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.emitBytes"
        emitBytes.coreSpec (by simp [gzipFinish.specs]))
  have hfin :=
    finish_core_triple (ctx := ctx)
      (hm "_private.Millipede.Examples.Gzip.GzipTool.0.Millipede.Examples.Deflate.finish"
        finish.coreSpec (by simp [gzipFinish.specs]))
  mp_vcgen [hemit, hfin]
  all_goals try exact trivial
  all_goals
    try
      simp only [gzipFinish.Post, finishStream.Post, emitBytes.Post, finish.Post, finish.Pre,
        UInt64.reduceToNat, Nat.zero_add, Nat.sub_zero, List.drop_zero, sizeMax_eq] at *
  all_goals try omega
  · obtain ⟨ht, _⟩ := ‹_ ≤ 81920 ∧ _›
    have hx := slice_toList_of_ite ‹if True ∧ _ = 81920 then _ else _›
    simp only [Slice.len, hx, List.length_take, Vector.length_toList]
    omega
  · obtain ⟨ht, happ⟩ := ‹_ ≤ 81920 ∧ _›
    obtain ⟨ev1, hev1, hpe1⟩ := ‹∃ ev, _ ∧ PureEvents ev _ []›
    obtain ⟨ev2, hev2, hex2⟩ := ‹∃ ev, _ ∧ ExitEventsStatus _ ev [] []›
    have hx := slice_toList_of_ite ‹if True ∧ _ = 81920 then _ else _›
    refine ⟨ev1 ++ ev2, by simp [hev2, hev1], trivial, fun hr => ?_⟩
    rw [hx] at hpe1
    exact
      gzipRunning_finish hr (exitEvents_write_finish hpe1 (exitEvents_of_status hex2))
        (by simpa [List.length_take, Vector.length_toList, ht] using happ.2.2)

-- Each step reads a block and writes its compressed form, and at the end of the input the last
-- block and the trailer.
attribute [local grind =] GzipStateOk gzipBlock.Post gzipFinish.Post in
public mp def gzipStep (r : &mut GzipRoot) ensures
  GzipStateOk r.done (TablesOk r.tabs) r.bits r.crc r.size trace →
    GzipStateOk r'.done (TablesOk r'.tabs) r'.bits r'.crc r'.size (trace ++ events) :
  Unit := do
  if r.done then
    return
  let ended := gzipBlock (&mut r)
  if ended then
    gzipFinish (&mut r)

mp program gzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.BitReader, Millipede.Lib.Crc32, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Gzip.Huffman, Millipede.Examples.Gzip.Inflate, Millipede.Examples.Gzip.Gzip,
  Millipede.Examples.Gzip.Deflate](root : GzipRoot) init gzipInit step gzipStep trace
  (fun r t => r.model.StateOk t) invariant fun _ => True

/-- The trace invariant of `gzip` holds: `gzipInit` writes the header into the running state, and
`gzipStep` moves either to the next running state or through the trailer and `finish 0` to
`GzipTraceOk`. -/
public theorem gzip_traceObligations : gzip.TraceObligations where
  establishes _ w root' events _ _ post := by
    obtain ⟨hd, ht, hrest⟩ := post
    obtain ⟨hb0, hc0, htail⟩ := hrest
    obtain ⟨hcrc, hsz, hp⟩ := htail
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
  preserves _ w _ _ _ inv _ _ post := post inv
  enables _ _ _ := trivial

open Link Sim in
/-- Where the headline theorem holds of `gzip`, its sources meet their obligations, the contracts
of its reactor are those of `gzipInit` and `gzipStep`, and the oracle meets `gzip.Assumed`, every
prefix of the compiled program's trace meets `GzipTraceOk`: no event follows `exit`, once `exit` has
occurred the emitted bytes form a well-formed RFC 1952 member decoding to the input bytes, and
every prefix before `exit` extends to one. -/
public theorem gzip_encodes
    (run : ReactorRun gzip gzipInit.coreSpec gzipStep.coreSpec gzip.Assumed) :
    ∀ trace, run.machine.PrefixTraces run.start trace → GzipTraceOk trace :=
  Io.Reactor.prefixInvariant (init := ⟨gzipInit.Pre, gzipInit.Post⟩) (step :=
    ⟨gzipStep.Pre, gzipStep.Post⟩) run.holds run.obligations run.contracts run.meets run.starts
    gzip_traceObligations
    ⟨gzipTraceOk_prefixClosed, gzipTraceOk_nil, fun r t (h : gzip.TraceInvariant r t) => by
      dsimp only [gzip.TraceInvariant, GzipModel.StateOk, GzipRoot.model] at h
      cases hd : r.done <;> unfold GzipStateOk at h <;> rw [hd] at h
      · exact gzipTraceOk_of_running h
      · exact h⟩

end Millipede.Examples.Deflate

mp unit
