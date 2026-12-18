module

public import Millipede.Examples.Gzip.Gzip
public import Millipede.Examples.Gzip.Deflate
public import Millipede.Examples.Gzip.GzipSpec
public import Millipede.Examples.Gzip.GzipEncodeProof
public import Millipede.Link.Traces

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

open Millipede Millipede.Lib Millipede.Examples.Udp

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

mp extern c "mp_getbyte" getByte (fd : UInt64) stack 64 cost 64 : UInt64
mp extern c "mp_putbyte" putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64
mp extern c "mp_flush" flush (fd : UInt64) stack 64 cost 1024 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

attribute [local grind .] exitEvents_finish in
mp def finish (status : UInt64) ensures ExitEvents events [] [] : Unit := do
  let _ := flush 1
  let _ := exit status

-- Appends a byte of input to the buffer, which has room for it.
mp def pushByte (src : &mut (Arr UInt8 65536)) (p : &mut Positions) (x : UInt64) : Unit := do
  if p.inLen < 65536 then
    src[p.inLen.toUsize] := (x % 256).toUInt8
    p.inLen := p.inLen + 1

-- Copies the `n` bytes of the window from `lo` to the front of `out`, and gives how many.
mp def stage (win : &(Arr UInt8 98304)) (lo : UInt64) (n : UInt64) (out : &mut (Arr UInt8 65536)) :
    usize := do
  if lo > 98304 || n > 98304 - lo || n > 65536 then return 0
  let base := lo.toUsize
  let count := n.toUsize
  for i in 0...<min count 65536 do
    out[i] := win[base + i]
  return count

-- Whether the input has been read to its end.
mp def drained (g : &Gunzip) : Bool :=
  g.pos.eof && g.pos.inPos == g.pos.inLen && g.z.bits.count < 8

public mp def gunzipInit (r : &mut GunzipRoot) : Unit := do
  startMember (&mut r.g)
  r.g.z.bits := ⟨0, 0, true⟩
  r.g.pos := ⟨0, 0, false, 0, 65536⟩
  r.crc := 4294967295
  r.size := 0

public mp def gunzipStep (r : &mut GunzipRoot) : Unit := do
  compact (&mut r.inbuf) (&mut r.g.pos)
  for _ in 0...<65536 do
    if r.g.pos.eof || r.g.pos.inLen >= 65536 then break
    let x := getByte 0
    if x > 255 then
      r.g.pos.eof := true
      break
    pushByte (&mut r.inbuf) (&mut r.g.pos) x
  let lo := r.g.pos.outPos
  let before := r.g.pos.inPos
  readMember (&mut r.g) (&r.inbuf) (&mut r.win)
  let hi := r.g.pos.outPos
  let mut n : UInt64 := 0
  if lo ≤ hi && hi ≤ 98304 then n := hi - lo
  r.crc := crcRange (&r.win) lo (lo +% n) r.crc
  r.size := r.size +% n
  let k := stage (&r.win) lo n (&mut r.outbuf)
  for i in 0...<min k 65536 do
    let _ := putByte 1 r.outbuf[i].toUInt64
  slide (&mut r.win) (&mut r.g.pos)
  let mut status : UInt64 := 256
  if r.g.phase == phaseError then
    status := 1
  else if r.g.phase == phaseCheck then
    status := verdict (&r.g.want) r.crc r.size
    if status == 0 && !drained (&r.g) then
      status := 256
      startMember (&mut r.g)
      r.crc := 4294967295
      r.size := 0
  else if r.g.pos.eof && n == 0 && r.g.pos.inPos == before then
    -- nothing more can be decoded, so the input ended inside a member
    status := 1
  if status < 256 then finish status

mp program gunzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.BitReader,
  Millipede.Examples.Net.Ipv4, Millipede.Examples.Net.Udp, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Gzip.Huffman, Millipede.Examples.Gzip.Inflate, Millipede.Examples.Gzip.Gzip,
  Millipede.Examples.Gzip.Deflate]
  (root : GunzipRoot) init gunzipInit step gunzipStep invariant fun _ => True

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
    exfalso; omega
  case post.else =>
    simp only [decide_eq_true_eq, Nat.zero_add, Nat.sub_zero, sizeMax_eq] at *
    omega
  case pre.Millipede.Examples.Udp.crc32.else =>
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

private theorem natBytes_8_small {n : Nat} (hn : n < 256) :
    Memory.natBytes n 8 = [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0] := by
  have h0 : Memory.natBytes 0 7 = [0, 0, 0, 0, 0, 0, 0] := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt hn, h0]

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
    simp only [Scalar.toNat_usize]; omega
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
    simp only [Scalar.toNat_usize]; omega
  case loop_entry.i =>
    exact ⟨trivial, [], by simp, by simpa using pureEvents_nil⟩
  case loop_step.i.else =>
    simp only [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
  case obligation.loop_step.i.else =>
    have := Range.split_usize hsplit
    exfalso; omega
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
      have hlt' : pref.length < buf.toList.length := by simp [Vector.length_toList]; omega
      have htake : buf.toList.take (min (pref.length + 1) len) =
          buf.toList.take (min pref.length len) ++ [buf[pref.length]] := by
        rw [show min (pref.length + 1) len = pref.length + 1 by omega,
          show min pref.length len = pref.length by omega,
          List.take_add_one, List.getElem?_eq_getElem hlt']; rfl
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
      (ended' = false → len' = pref.length) ∧ (suff ≠ [] → ended' = false) ∧ len' ≤ 65535 ∧
      PureEvents events [] (raw'.toList.take len') do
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
    simp only [Scalar.toNat_usize]; omega
  case loop_entry.i =>
    refine ⟨?_, ⟨fun _ => rfl, fun _ => h_pre, by omega⟩, [], by simp, by simpa using pureEvents_nil⟩
    simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, true_and]
  case loop_step.i.then =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_then
    obtain ⟨-, ⟨-, -, hle⟩, ev, hw, hpe⟩ := hinv
    obtain ⟨e, hew, hname, hres⟩ :=
      ‹∃ e : Event, _ ∧ e.call.name = ExternName.cfn "mp_getbyte" ∧ _›
    have hgt : ¬ e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl; omega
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
      have : (255 : UInt64).toNat = 255 := rfl; omega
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
       exfalso; omega)
    | (simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
       exfalso; have : (255 : UInt64).toNat = 255 := rfl; omega)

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

mp program gzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.BitReader,
  Millipede.Examples.Net.Ipv4, Millipede.Examples.Net.Udp, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Gzip.Huffman, Millipede.Examples.Gzip.Inflate, Millipede.Examples.Gzip.Gzip,
  Millipede.Examples.Gzip.Deflate]
  (root : GzipRoot) init gzipInit step gzipStep
  trace (fun r t => GzipStateOk r.done (TablesOk r.tabs) r.bits r.crc r.size t)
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
      dsimp only [gzip.TraceInvariant]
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
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor gzip_traceObligations
      ⟨gzipTraceOk_prefixClosed, gzipTraceOk_nil, fun r t h => by
        dsimp only [gzip.TraceInvariant] at h
        cases hd : r.done <;> unfold GzipStateOk at h <;> rw [hd] at h
        · exact gzipTraceOk_of_running h
        · exact h⟩
      contracts)
    meets starts

end Millipede.Examples.Deflate

mp unit
