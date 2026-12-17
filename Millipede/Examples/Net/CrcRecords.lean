module

public import Millipede.Meta
public import Millipede.Examples.Net.Udp
public import Millipede.Link.Traces

/-!
# A reactor that appends the CRC-32 of each record

`crcRecords` reads its input in records of 64 bytes and writes each record's CRC-32 as four bytes,
the low byte first, as a framing layer appends a frame check sequence. At the end of its input it
ends with status 0, and a last record shorter than 64 bytes has no CRC.

Each step reads one record into the buffer of its root, which holds 65536 bytes, and `recordCrc`
calls the CRC-32 of `Examples/Net/Udp.lean` on the first 64 bytes of the buffer. The contract of
`recordCrc` fixes its result as `Udp.crcFold 0xFFFFFFFF (buf.toList.take 64)`, and `recordsStep`
proves that every step either reads 64 bytes and writes their four-byte little-endian frame check
sequence `crcRecordBytes chunk`, or reads fewer than 64 bytes up to end-of-input and exits with
status 0. `crcRecords_correct` carries this prefix-closed framing invariant `CrcTraceOk` through the
headline theorem to every prefix of the compiled program's trace.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.CrcRecords

open Millipede

/-- The root of `crcRecords`: the buffer a record is read into. This is data. -/
public structure CrcRoot where
  /-- the bytes of the record being read -/
  buf : Arr UInt8 65536
  deriving Data

mp extern c "mp_readbyte" readByte (fd : UInt64) stack 32 cost 64 : UInt64
mp extern c "mp_writebyte" writeByte (fd : UInt64) (b : UInt64) stack 32 cost 64 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

/-! ## The CRC-32 record specification and trace model -/

/-- The input byte read by an event, empty for EOF or non-read events. -/
@[expose] public def readOf (e : Event) : List UInt8 :=
  if e.call.name = .cfn "mp_readbyte" ∧ e.answer.result % 2 ^ 64 < 256 then
    [(e.answer.result % 2 ^ 64).toUInt8]
  else []

/-- The input bytes read by a list of events. -/
@[expose] public def reads (events : List Event) : List UInt8 :=
  events.flatMap readOf

/-- The output byte written to standard output by an event. -/
@[expose] public def wroteOf (e : Event) : List UInt8 :=
  if e.call.name = .cfn "mp_writebyte" then
    match e.call.args with
    | [1, b] | [1, 0, b, 0] => [b.toUInt8]
    | _ => []
  else []

/-- The output bytes written by a list of events. -/
@[expose] public def writes (events : List Event) : List UInt8 :=
  events.flatMap wroteOf

/-- Whether no event in the list calls `exit`. -/
@[expose] public def NoExit (events : List Event) : Prop :=
  ∀ e ∈ events, e.call.name ≠ .syscall 60

/-- Whether no event follows an `exit` call. -/
@[expose] public def ExitAfter (events : List Event) : Prop :=
  ∀ before e after, events = before ++ e :: after → e.call.name = .syscall 60 → after = []

/-- Whether an `exit 0` call has occurred in the list. -/
@[expose] public def Exited0 (events : List Event) : Prop :=
  ∃ e ∈ events, e.call.name = .syscall 60 ∧ (e.call.args = [0] ∨ e.call.args = [0, 0])

/-- Events with no `exit` that write `w` and read `r`. -/
@[expose] public def PureEvents (events : List Event) (w r : List UInt8) : Prop :=
  NoExit events ∧ writes events = w ∧ reads events = r

/-- Events whose writes are `w`, reads are `r`, no event follows `exit`, and an `exit 0` occurs. -/
@[expose] public def ExitEvents (events : List Event) (w r : List UInt8) : Prop :=
  ExitAfter events ∧ Exited0 events ∧ writes events = w ∧ reads events = r

/-- The four-byte little-endian IEEE 802.3 CRC-32 frame check sequence of a byte list. -/
@[expose] public def crcRecordBytes (bs : List UInt8) : List UInt8 :=
  Lib.encodeLE 4 ((Udp.crcFold 0xFFFFFFFF bs).toNat ^^^ 0xFFFFFFFF)

/-- The concatenated four-byte CRC-32 frames for every complete 64-byte block of `bs`. -/
@[expose] public def crcBlocks (bs : List UInt8) : List UInt8 :=
  if bs.length < 64 then []
  else crcRecordBytes (bs.take 64) ++ crcBlocks (bs.drop 64)
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega

/-- A trace prefix up to the first exit call. -/
@[expose] public def cutExit (trace : List Event) : List Event :=
  (Link.Reactor.cutAtExit (fun c => c.name = .syscall 60) trace).1

/-- A trace of `crcRecords` is well framed when no event follows `exit`, every prefix's writes are
a prefix of the CRC-32 frames of its reads, and once `exit 0` occurs all complete 64-byte records
have had their four-byte CRC written. -/
@[expose] public def CrcTraceOk (trace : List Event) : Prop :=
  ExitAfter trace ∧ (∀ p, p <+: trace → writes p <+: crcBlocks (reads p)) ∧
    (¬ NoExit trace → Exited0 trace ∧ writes trace = crcBlocks (reads trace))

/-- The running invariant at reactor step boundaries before exit: no `exit` has occurred, the
number of input bytes read so far is a multiple of 64, and their CRC frames match `writes`. -/
@[expose] public def CrcRunning (trace : List Event) : Prop :=
  NoExit trace ∧ (reads trace).length % 64 = 0 ∧ writes trace = crcBlocks (reads trace)

/-- A step-boundary world invariant valid both before exit and once cut at exit. -/
@[expose] public def CrcInv (_ : Core.Val) (world : World) : Prop :=
  (NoExit world → CrcRunning world) ∧ CrcTraceOk (cutExit world)

theorem readOf_append (a b : List Event) : reads (a ++ b) = reads a ++ reads b :=
  List.flatMap_append

theorem wroteOf_append (a b : List Event) : writes (a ++ b) = writes a ++ writes b :=
  List.flatMap_append

private theorem pureEvents_nil : PureEvents [] [] [] :=
  ⟨(fun _ h => nomatch h), rfl, rfl⟩

private theorem pureEvents_append {a b : List Event} {wa wb ra rb : List UInt8}
    (ha : PureEvents a wa ra) (hb : PureEvents b wb rb) :
    PureEvents (a ++ b) (wa ++ wb) (ra ++ rb) :=
  ⟨fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact ha.1 e h
    · exact hb.1 e h,
    by simp [wroteOf_append, ha.2.1, hb.2.1], by simp [readOf_append, ha.2.2, hb.2.2]⟩

private theorem pureEvents_readByte_byte {e : Event}
    (hname : e.call.name = .cfn "mp_readbyte") (hlt : e.answer.result % 2 ^ 64 < 256) :
    PureEvents [e] [] [(e.answer.result % 2 ^ 64).toUInt8] :=
  ⟨fun x hx hex => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp [hname] at hex,
    by simp [writes, wroteOf, hname], by simp [reads, readOf, hname, hlt]⟩

private theorem pureEvents_readByte_eof {e : Event}
    (hname : e.call.name = .cfn "mp_readbyte") (hnlt : ¬ e.answer.result % 2 ^ 64 < 256) :
    PureEvents [e] [] [] :=
  ⟨fun x hx hex => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp [hname] at hex,
    by simp [writes, wroteOf, hname], by simp [reads, readOf, hname, hnlt]⟩

private theorem pureEvents_writeByte {e : Event} {b : UInt8}
    (hname : e.call.name = .cfn "mp_writebyte")
    (hargs : e.call.args = [1, b.toNat] ∨ e.call.args = [1, 0, b.toNat, 0]) :
    PureEvents [e] [b] [] := by
  refine ⟨fun x hx hex => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp [hname] at hex,
    ?_, by simp [reads, readOf, hname]⟩
  have hb : b.toNat.toUInt8 = b := UInt8.ofNat_toNat
  rcases hargs with h | h <;> simp [writes, wroteOf, hname, h, hb]

private theorem exitEvents_append_left {a b : List Event} {wa wb ra rb : List UInt8}
    (ha : PureEvents a wa ra) (hb : ExitEvents b wb rb) :
    ExitEvents (a ++ b) (wa ++ wb) (ra ++ rb) := by
  refine ⟨?_, ?_, by simp [wroteOf_append, ha.2.1, hb.2.2.1],
    by simp [readOf_append, ha.2.2, hb.2.2.2]⟩
  · intro before e after heq hex
    rcases List.append_eq_append_iff.mp heq with ⟨s, -, hbeq⟩ | ⟨s, haeq, hbeq⟩
    · exact hb.1 s e after hbeq hex
    · cases s with
      | nil =>
        simp only [List.nil_append] at hbeq
        exact hb.1 [] e after hbeq.symm hex
      | cons y s' =>
        simp only [List.cons_append, List.cons.injEq] at hbeq
        exact absurd hex (ha.1 e (by rw [haeq, hbeq.1]; simp))
  · obtain ⟨e, he, hex, hargs⟩ := hb.2.1
    exact ⟨e, List.mem_append_right a he, hex, hargs⟩

private theorem crcBlocks_of_lt {bs : List UInt8} (h : bs.length < 64) : crcBlocks bs = [] := by
  unfold crcBlocks
  simp [h]

private theorem crcBlocks_of_le {bs : List UInt8} (h : 64 ≤ bs.length) :
    crcBlocks bs = crcRecordBytes (bs.take 64) ++ crcBlocks (bs.drop 64) := by
  conv => lhs; unfold crcBlocks
  simp [Nat.not_lt.mpr h]

private theorem crcBlocks_append_of_mod {xs ys : List UInt8} (hx : xs.length % 64 = 0) :
    crcBlocks (xs ++ ys) = crcBlocks xs ++ crcBlocks ys := by
  cases xs with
  | nil => simp [crcBlocks_of_lt]
  | cons b rest =>
    have h64 : 64 ≤ (b :: rest).length := by simp at hx ⊢; omega
    have h64app : 64 ≤ ((b :: rest) ++ ys).length := by
      simp only [List.length_append]; omega
    rw [crcBlocks_of_le h64app, crcBlocks_of_le h64]
    have hmod : ((b :: rest).drop 64).length % 64 = 0 := by
      simp only [List.length_drop, List.length_cons] at hx ⊢; omega
    have ih := crcBlocks_append_of_mod (ys := ys) hmod
    simp only [List.take_append_of_le_length h64, List.drop_append_of_le_length h64] at *
    rw [ih, List.append_assoc]
termination_by xs.length

private theorem crcBlocks_prefix_of_mod {xs ys : List UInt8} (hx : xs.length % 64 = 0) :
    crcBlocks xs <+: crcBlocks (xs ++ ys) :=
  ⟨crcBlocks ys, (crcBlocks_append_of_mod hx).symm⟩

private theorem crcBlocks_append_lt {xs ys : List UInt8} (hx : xs.length % 64 = 0)
    (hy : ys.length < 64) : crcBlocks (xs ++ ys) = crcBlocks xs := by
  rw [crcBlocks_append_of_mod hx, crcBlocks_of_lt hy, List.append_nil]

private theorem natBytes_8_small {n : Nat} (hn : n < 256) :
    Memory.natBytes n 8 = [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0] := by
  have h0 : Memory.natBytes 0 7 = [0, 0, 0, 0, 0, 0, 0] := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt hn, h0]

open Std.WP in
private theorem writeByte_triple (ctx : Core.Ctx) (fd b : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.externC "mp_writebyte") writeByte.sig
        [Data.toVal fd, Data.toVal b] w fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (fd = 1 ∧ b.toNat < 256)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [])
      Lean.Order.bot := by
  apply Triple.intro
  rintro ⟨rfl, hb⟩
  have h1 : Memory.natBytes 1 8 = [1, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hbase := @Effect.extern_triple UInt64 ctx (.externC "mp_writebyte") writeByte.sig
    [Data.toVal (1 : UInt64), Data.toVal b] w (fun x : UInt64 => (Data.toVal x, []))
    (.cfn "mp_writebyte") (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.cfn "mp_writebyte") writeByte.sig
      [Data.toVal (1 : UInt64), Data.toVal b] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        writeByte.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, UInt64.toNat_one, h1, natBytes_8_small hb,
        Core.Layout.bytesToNat, Nat.mod_eq_of_lt hb,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        writeByte.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, pureEvents_writeByte rfl ?_⟩
  have hbu : b.toUInt8.toNat = b.toNat := by
    simp [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hb]
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [writeByte.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, UInt64.toNat_one, h1, natBytes_8_small hb,
      Core.Layout.bytesToNat, Nat.mod_eq_of_lt hb, Millipede.toNat_lt_u64] at hparams
    subst hparams; simp [hbu]
  · simp (disch := first | omega | decide) [writeByte.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
      Millipede.toNat_lt_u64] at hparams
    subst hparams; simp [hbu]

open Std.WP in
private theorem exit0_triple (ctx : Core.Ctx) (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall 60) exit.sig
        [Data.toVal status] w fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (status = 0)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ ExitEvents [e] [] [])
      Lean.Order.bot := by
  apply Triple.intro
  rintro rfl
  have h0 : Memory.natBytes 0 8 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hbase := @Effect.extern_triple UInt64 ctx (.syscall 60) exit.sig
    [Data.toVal (0 : UInt64)] w (fun x : UInt64 => (Data.toVal x, []))
    (.syscall 60) (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.syscall 60) exit.sig
      [Data.toVal (0 : UInt64)] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        exit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, UInt64.toNat_zero, h0,
        Core.Layout.bytesToNat, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        exit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, cr, hcr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hcr
  refine ⟨_, hw.trans hworld, ?_, ?_, ?_, ?_⟩
  · intro before e after heq _
    cases before with
    | nil => cases heq; rfl
    | cons _ bs => cases bs <;> cases heq
  · refine ⟨_, List.mem_singleton.mpr rfl, rfl, ?_⟩
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [exit.sig, Core.externParams,
        Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, UInt64.toNat_zero, h0, Core.Layout.bytesToNat] at hparams
      subst hparams; exact Or.inr rfl
    · simp (disch := first | omega | decide) [exit.sig, Core.externParams,
        Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes] at hparams
      subst hparams; exact Or.inl rfl
  · simp [writes, wroteOf]
  · simp [reads, readOf]

private theorem take_set_succ_vec {α : Type} {n : Nat} (v : Vector α n) {i : Nat} (hi : i < n)
    (b : α) : (v.set i b).toList.take (i + 1) = v.toList.take i ++ [b] := by
  rw [Vector.toList_set, List.take_add_one, List.take_set,
    List.set_eq_of_length_le (by simp; omega)]
  simp [hi]

private theorem encodeLE_four (v : UInt64) :
    Lib.encodeLE 4 v.toNat = [(v &&& 255).toUInt8, (v >>> 8 &&& 255).toUInt8,
      (v >>> 16 &&& 255).toUInt8, (v >>> 24 &&& 255).toUInt8] := by
  simp [Lib.encodeLE, Lib.encodeBE_four]

private theorem u64_and_255_lt (v : UInt64) : (v &&& 255).toNat < 256 := by
  simp only [UInt64.toNat_and, UInt64.reduceToNat]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem pureEvents_crcRecordBytes (e0 e1 e2 e3 : Event) (r : UInt64)
    (bs : List UInt8) (hcrc : r.toNat = (Udp.crcFold 0xFFFFFFFF bs).toNat)
    (hp0 : PureEvents [e0] [((r ^^^ 4294967295) &&& 255).toUInt8] [])
    (hp1 : PureEvents [e1] [((r ^^^ 4294967295) >>> 8 &&& 255).toUInt8] [])
    (hp2 : PureEvents [e2] [((r ^^^ 4294967295) >>> 16 &&& 255).toUInt8] [])
    (hp3 : PureEvents [e3] [((r ^^^ 4294967295) >>> 24 &&& 255).toUInt8] []) :
    PureEvents [e0, e1, e2, e3] (crcRecordBytes bs) [] := by
  have hfcs : (r ^^^ (4294967295 : UInt64)).toNat =
      (Udp.crcFold 0xFFFFFFFF bs).toNat ^^^ 0xFFFFFFFF := by
    rw [UInt64.toNat_xor, hcrc]; rfl
  rw [crcRecordBytes, ← hfcs, encodeLE_four]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    pureEvents_append hp0 (pureEvents_append hp1 (pureEvents_append hp2 hp3))

/-! ## The reactor functions -/

set_option mp.autoProve false in
public mp def recordCrc (buf : &(Arr UInt8 65536))
    ensures result = (Udp.crcFold 0xFFFFFFFF (buf.toList.take 64)).toNat : UInt64 := do
  let tab := Udp.crcTab.make ()
  Udp.crc32 (&tab) (&buf[0...<64]) 0xFFFFFFFF

mp prove recordCrc by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try simp_all only [recordCrc.Post, Udp.crc32.Pre, Udp.crc32.Post, Udp.crcTab.make.Post,
      Slice.len, true_and, Nat.reduceEqDiff, ite_false, Nat.sub_zero, List.drop_zero,
      List.length_take, Vector.length_toList, UInt64.reduceToNat,
      show Nat.toUInt64 4294967295 = 0xFFFFFFFF by decide]
  all_goals first
    | exact trivial
    | decide
    | omega

set_option mp.autoProve false in
public mp def recordsInit (r : &mut CrcRoot) ensures r' = r : Unit := do
  ()

mp prove recordsInit by
  mp_vcgen
  all_goals simp [recordsInit.Post]

private theorem recordsStep_ok_branch {ev : List Event} {e0 e1 e2 e3 : Event}
    {r : UInt64} {bs : List UInt8}
    (hlen : bs.length = 64) (hpe : PureEvents ev [] bs)
    (hcrc : r.toNat = (Udp.crcFold 0xFFFFFFFF bs).toNat)
    (hp0 : PureEvents [e0] [((r ^^^ 4294967295) &&& 255).toUInt8] [])
    (hp1 : PureEvents [e1] [((r ^^^ 4294967295) >>> 8 &&& 255).toUInt8] [])
    (hp2 : PureEvents [e2] [((r ^^^ 4294967295) >>> 16 &&& 255).toUInt8] [])
    (hp3 : PureEvents [e3] [((r ^^^ 4294967295) >>> 24 &&& 255).toUInt8] []) :
    ∃ rEv : List Event, ∃ wEv : List Event, ∃ chunk : List UInt8,
      ev ++ [e0, e1, e2, e3] = rEv ++ wEv ∧ chunk.length = 64 ∧
      PureEvents rEv [] chunk ∧ PureEvents wEv (crcRecordBytes chunk) [] :=
  ⟨ev, [e0, e1, e2, e3], bs, rfl, hlen, hpe,
    pureEvents_crcRecordBytes e0 e1 e2 e3 r bs hcrc hp0 hp1 hp2 hp3⟩

private abbrev StepLoopInv (w : World) (pref suff : List Nat)
    (s : Option Empty × World × CrcRoot × Bool) : Prop :=
  ∃ ev : List Event, s.2.1 = w ++ ev ∧ (suff ≠ [] → s.2.2.2 = false) ∧
    (s.2.2.2 = false → PureEvents ev [] (s.2.2.1.buf.toList.take pref.length)) ∧
    (s.2.2.2 = true → (reads ev).length < 64 ∧ writes ev = [] ∧ NoExit ev)

set_option mp.autoProve false in
public mp def recordsStep (r : &mut CrcRoot)
    ensures (∃ rEv : List Event, ∃ wEv : List Event, ∃ chunk : List UInt8,
        events = rEv ++ wEv ∧ chunk.length = 64 ∧
        PureEvents rEv [] chunk ∧ PureEvents wEv (crcRecordBytes chunk) []) ∨
      (∃ chunk : List UInt8, chunk.length < 64 ∧ ExitEvents events [] chunk) : Unit := do
  let mut ended := false
  for i in 0...<64 do
    let c := readByte 0
    if c > 255 then
      ended := true
      break
    r.buf[i] := c.toUInt8
  if ended then
    let _ := exit 0
  else
    let fcs := recordCrc (&r.buf) ^^^ 0xFFFFFFFF
    let _ := writeByte 1 (fcs &&& 255)
    let _ := writeByte 1 ((fcs >>> 8) &&& 255)
    let _ := writeByte 1 ((fcs >>> 16) &&& 255)
    let _ := writeByte 1 ((fcs >>> 24) &&& 255)

mp prove recordsStep by
  intro ctx _ w r
  have hget := readByte.triple ctx
  have hwb := writeByte_triple ctx
  have hex := exit0_triple ctx
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  vcgen [recordsStep, recordsStep.Pre, recordsStep.Post, Millipede.Branch.arm_spec,
    -Millipede.Branch.arm, hget, hwb, hex, Millipede.Spec.bind_ite, hjoin] invariants
    · fun pref suff s => StepLoopInv w pref suff s
  all_goals mp_name_vcs
  case post =>
    exact ⟨[], by simp, fun _ => rfl, fun _ => pureEvents_nil, fun h => Bool.noConfusion h⟩
  case post.then =>
    have : (0 : UInt64) = 0 := rfl
    try simp only [this, true_and]
    obtain ⟨ev, hw, -, -, htrue⟩ := ‹∃ ev : List Event, _ = w ++ ev ∧ _›
    obtain ⟨hlen, hwr, hno⟩ := htrue h_then
    have hpe : PureEvents ev [] (reads ev) := ⟨hno, hwr, rfl⟩
    obtain ⟨e, hew, hexit⟩ := ‹∃ e : Event, _ ∧ ExitEvents [e] [] []›
    unfold recordsStep.Post
    refine Exists.intro (ev ++ [e]) (And.intro ?_ (Or.inr (Exists.intro (reads ev) ⟨hlen, ?_⟩)))
    · simpa [hw, List.append_assoc] using hew
    · simpa using exitEvents_append_left hpe hexit
  case pre.Millipede.Examples.CrcRecords.recordCrc.else => exact trivial
  case post.else => exact u64_and_255_lt _
  case post.else => exact u64_and_255_lt _
  case post.else => exact u64_and_255_lt _
  case post.else => exact u64_and_255_lt _
  case post.else =>
    obtain ⟨ev, hw, -, hfalse, -⟩ := ‹∃ ev : List Event, _ = w ++ ev ∧ _›
    have hpe := hfalse (Bool.eq_false_iff.mpr h_else)
    simp only [Millipede.length_range_usize] at hpe
    have hcrc := ‹recordCrc.Post _ _›
    rename_i _ _ hex0 _ _ _ hex1 _ _ _ hex2 _ _ _ hex3
    rw [recordCrc.Post] at hcrc
    obtain ⟨e0, he0, hp0⟩ := hex0
    obtain ⟨e1, he1, hp1⟩ := hex1
    obtain ⟨e2, he2, hp2⟩ := hex2
    obtain ⟨e3, he3, hp3⟩ := hex3
    unfold recordsStep.Post
    refine Exists.intro (ev ++ [e0, e1, e2, e3]) (And.intro ?_ (Or.inl ?_))
    · rw [he3, he2, he1, he0, hw]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · exact recordsStep_ok_branch (by simp) hpe hcrc hp0 hp1 hp2 hp3
  case post.then =>
    have hsp := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_then
    obtain ⟨ev, hw, hcont, hfalse, -⟩ := ‹∃ ev : List Event, _ = w ++ ev ∧ _›
    have hp := hfalse (hcont (by simp))
    obtain ⟨e, hew, hname, hres⟩ := ‹∃ e : Event, _ ∧ e.call.name = .cfn "mp_readbyte" ∧ _›
    have hgt : ¬ e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    have hstep := pureEvents_append hp (pureEvents_readByte_eof hname hgt)
    refine Exists.intro (ev ++ [e])
      (And.intro ?_ (And.intro (fun h => absurd rfl h)
        (And.intro (fun h => Bool.noConfusion h) (fun _ => ?_))))
    · simpa [hw, List.append_assoc] using hew
    · have hlen : (reads (ev ++ [e])).length < 64 := by
        simp [hstep.2.2, List.length_take, Vector.length_toList]
        omega
      exact And.intro hlen (And.intro hstep.2.1 hstep.1)
  case post.else =>
    have hsp := Range.split_usize ‹_ = _ ++ _ :: _›
    obtain ⟨ev, hw, hcont, hfalse, -⟩ := ‹∃ ev : List Event, _ = w ++ ev ∧ _›
    have hb := hcont (by simp)
    have hp := hfalse hb
    obtain ⟨e, hew, hname, hres⟩ := ‹∃ e : Event, _ ∧ e.call.name = .cfn "mp_readbyte" ∧ _›
    have hlt : e.answer.result % 2 ^ 64 < 256 := by
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    have hstep := pureEvents_append hp (pureEvents_readByte_byte hname hlt)
    have hbyte : ∀ y : UInt64, y.toNat = e.answer.result % 2 ^ 64 →
        (e.answer.result % 2 ^ 64).toUInt8 = y.toUInt8 := fun y hy =>
      UInt8.toNat_inj.mp (by simp [UInt64.toNat_toUInt8, hy])
    refine Exists.intro (ev ++ [e]) ?_
    refine And.intro ?_ (And.intro (fun _ => hb) (And.intro (fun _ => ?_)
      (fun h => absurd (hb.symm.trans h) (by decide))))
    · simpa [hw, List.append_assoc] using hew
    · rw [List.length_append, List.length_singleton, ← hsp.1,
        take_set_succ_vec _ (by omega), hsp.1, ← hbyte _ hres]
      exact hstep
  all_goals
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [id_eq, Scalar.toNat, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      UInt64.reduceToNat] at *
    have : (255 : UInt64).toNat = 255 := rfl
    omega

mp program crcRecords units [Millipede.Examples.Net.Ipv4, Millipede.Examples.Net.Udp]
  (root : CrcRoot) init recordsInit step recordsStep invariant fun _ => True

/-! ## Trace correctness -/

private theorem noExit_append {a b : List Event} :
    NoExit (a ++ b) ↔ NoExit a ∧ NoExit b := by
  simp [NoExit, List.mem_append, or_imp, forall_and]

private theorem exitAfter_append_left {a b : List Event} (ha : NoExit a) (hb : ExitAfter b) :
    ExitAfter (a ++ b) := by
  intro before e after heq hex
  rcases List.append_eq_append_iff.mp heq with ⟨s, -, hbeq⟩ | ⟨s, haeq, hbeq⟩
  · exact hb s e after hbeq hex
  · cases s with
    | nil =>
      simp only [List.nil_append] at hbeq
      exact hb [] e after hbeq.symm hex
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hbeq
      exact absurd hex (ha e (by rw [haeq, hbeq.1]; simp))

private theorem exitAfter_of_noExit {a : List Event} (h : NoExit a) : ExitAfter a := by
  intro before e after heq hex
  exact absurd hex (h e (by
    rw [heq]
    simp))

private theorem cutExit_eq_of_noExit : ∀ {a : List Event}, NoExit a → cutExit a = a
  | [], _ => rfl
  | e :: rest, h => by
    have hne : e.call.name ≠ .syscall 60 := h e List.mem_cons_self
    have hrest : NoExit rest := fun x hx => h x (List.mem_cons_of_mem e hx)
    simp only [cutExit, Link.Reactor.cutAtExit, hne, decide_false, Bool.false_eq_true, ite_false]
    congr 1
    exact cutExit_eq_of_noExit hrest

private theorem cutExit_append_of_noExit :
    ∀ {a b : List Event}, NoExit a → cutExit (a ++ b) = a ++ cutExit b
  | [], b, _ => rfl
  | e :: rest, b, h => by
    have hne : e.call.name ≠ .syscall 60 := h e List.mem_cons_self
    have hrest : NoExit rest := fun x hx => h x (List.mem_cons_of_mem e hx)
    have ih := cutExit_append_of_noExit (b := b) hrest
    simpa [cutExit, Link.Reactor.cutAtExit, hne] using ih

private theorem cutExit_append_of_exited :
    ∀ {a b : List Event}, ¬ NoExit a → cutExit (a ++ b) = cutExit a
  | [], _, h => absurd (fun _ hmem => nomatch hmem) h
  | e :: rest, b, h => by
    by_cases hex : e.call.name = .syscall 60
    · simp [cutExit, Link.Reactor.cutAtExit, hex]
    · have hrest : ¬ NoExit rest := fun hno => h fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hex
        · exact hno x hmem
      have ih := cutExit_append_of_exited (b := b) hrest
      simpa [cutExit, Link.Reactor.cutAtExit, hex] using ih

private theorem cutExit_of_exitEvents :
    ∀ {a : List Event}, ExitAfter a → Exited0 a → cutExit a = a
  | [], _, ⟨_, hmem, _⟩ => nomatch hmem
  | e :: rest, hea, he0 => by
    by_cases hex : e.call.name = .syscall 60
    · have hnil := hea [] e rest rfl hex
      subst hnil
      simp [cutExit, Link.Reactor.cutAtExit, hex]
    · have hre0 : Exited0 rest := by
        obtain ⟨x, hx, hxc, hxa⟩ := he0
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd hxc hex
        · exact ⟨x, hmem, hxc, hxa⟩
      have hrea : ExitAfter rest := fun before x after h =>
        hea (e :: before) x after (by simp [h])
      simpa [cutExit, Link.Reactor.cutAtExit, hex] using cutExit_of_exitEvents hrea hre0

private theorem writes_eq_nil_prefix {a p : List Event} (ha : writes a = []) (hp : p <+: a) :
    writes p = [] := by
  obtain ⟨rest, rfl⟩ := hp
  rw [wroteOf_append] at ha
  exact (List.append_eq_nil_iff.mp ha).1

private theorem reads_eq_nil_prefix {a p : List Event} (ha : reads a = []) (hp : p <+: a) :
    reads p = [] := by
  obtain ⟨rest, rfl⟩ := hp
  rw [readOf_append] at ha
  exact (List.append_eq_nil_iff.mp ha).1

private theorem writes_prefix_of_prefix {p a : List Event} (hp : p <+: a) :
    writes p <+: writes a := by
  obtain ⟨rest, rfl⟩ := hp
  exact ⟨writes rest, (wroteOf_append p rest).symm⟩

private theorem crcBlocks_of_len64 {chunk : List UInt8} (h : chunk.length = 64) :
    crcBlocks chunk = crcRecordBytes chunk := by
  rw [crcBlocks_of_le (by omega), crcBlocks_of_lt (by
    simp
    omega)]
  simp [List.take_of_length_le, h]

private theorem prefix_append_cases {α : Type} {p a b : List α} (h : p <+: a ++ b) :
    p <+: a ∨ ∃ q, p = a ++ q ∧ q <+: b := by
  obtain ⟨rest, hrest⟩ := h
  rcases List.append_eq_append_iff.mp hrest with ⟨s, hp, _⟩ | ⟨s, rfl, hb⟩
  · exact Or.inl ⟨s, hp.symm⟩
  · exact Or.inr ⟨s, rfl, ⟨rest, hb.symm⟩⟩

private theorem crcTraceOk_nil : CrcTraceOk (cutExit []) :=
  ⟨exitAfter_of_noExit (fun _ h => nomatch h),
    fun p hp => by
      obtain rfl := List.prefix_nil.mp hp
      simp [writes],
    fun h => absurd (fun _ hmem => nomatch hmem) h⟩

private theorem crcTraceOk_prefixClosed : Trace.PrefixClosed (fun t => CrcTraceOk (cutExit t)) := by
  intro a b ⟨c, hc⟩ ha
  subst hc
  by_cases hnb : NoExit b
  · have hcb : cutExit b = b := cutExit_eq_of_noExit hnb
    have hca : cutExit (b ++ c) = b ++ cutExit c := cutExit_append_of_noExit hnb
    rw [hcb]
    rw [hca] at ha
    refine ⟨exitAfter_of_noExit hnb, fun p hp => ha.2.1 p (hp.trans ⟨cutExit c, rfl⟩),
      fun h => absurd hnb h⟩
  · simpa [cutExit_append_of_exited hnb] using ha

open Link in
/-- The trace invariant of `crcRecords`: every prefix up to `exit` writes only a prefix of the
CRC-32 frames of the bytes read so far, and on `exit 0` writes every complete 64-byte record's
frame. -/
public theorem crcRecords_traceObligations (toolchain : Toolchain) (specs : ProgramSpecs)
    (contracts : specs.contracts crcRecords.init = recordsInit.coreSpec.contract ∧
      specs.contracts crcRecords.step = recordsStep.coreSpec.contract) :
    TraceObligations toolchain crcRecords specs (fun _ => True) CrcInv
      (fun t => CrcTraceOk (cutExit t)) where
  establishes root _ root' r events hreq hens finals hworld _ := by
    rw [contracts.1] at hreq hens
    obtain ⟨x, hx, res, hr, _⟩ := hens.2
    subst hr
    have hev : events = [] := by simpa using hworld.symm
    subst hev
    rw [hworld]
    exact ⟨fun _ => ⟨(fun _ h => nomatch h), by simp [reads],
      by simp [writes, reads, crcBlocks_of_lt]⟩, crcTraceOk_nil⟩
  preserves root world inv root' r events hreq hens finals hworld _ := by
    obtain ⟨hrun, hok⟩ := inv
    rw [contracts.2] at hreq hens
    obtain ⟨x, hx, pre⟩ := hreq
    obtain ⟨⟨_, out⟩, added, _, hworld', post⟩ := hens x hx pre
    obtain rfl : events = added := by simpa [hworld] using hworld'
    rw [hworld]
    by_cases hnw : NoExit world
    · have hcw : cutExit world = world := cutExit_eq_of_noExit hnw
      have hwok : CrcTraceOk world := hcw ▸ hok
      have hcw_run := hrun hnw
      rcases post with ⟨rEv, wEv, chunk, rfl, hlen, ⟨hnoR, hwR, hrR⟩, ⟨hnoW, hwW, hrW⟩⟩ |
          ⟨chunk, hlt, hexAfter, hex0, hwE, hrE⟩
      · have hnoEv : NoExit (rEv ++ wEv) := noExit_append.mpr ⟨hnoR, hnoW⟩
        have hnoAll : NoExit (world ++ (rEv ++ wEv)) := noExit_append.mpr ⟨hnw, hnoEv⟩
        have hmodAll : (reads (world ++ (rEv ++ wEv))).length % 64 = 0 := by
          simp [readOf_append, hcw_run.2.1, hrR, hrW, hlen]
        have hwrAll :
            writes (world ++ (rEv ++ wEv)) = crcBlocks (reads (world ++ (rEv ++ wEv))) := by
          simp only [wroteOf_append, readOf_append, hrR, hrW, hwR, hwW, List.append_nil,
            List.nil_append, hcw_run.2.2, crcBlocks_append_of_mod hcw_run.2.1,
            crcBlocks_of_len64 hlen]
        refine ⟨fun _ => ⟨hnoAll, hmodAll, hwrAll⟩, ?_⟩
        rw [cutExit_eq_of_noExit hnoAll]
        refine ⟨exitAfter_of_noExit hnoAll, ?_, fun h => absurd hnoAll h⟩
        intro p hp
        rcases prefix_append_cases hp with hpW | ⟨q, rfl, hq⟩
        · exact hwok.2.1 p hpW
        · rcases prefix_append_cases hq with hqR | ⟨q', rfl, hq'⟩
          · have hwq : writes q = [] := writes_eq_nil_prefix hwR hqR
            simp only [wroteOf_append, readOf_append, hwq, List.append_nil, hcw_run.2.2]
            exact crcBlocks_prefix_of_mod hcw_run.2.1
          · have hrq' : reads q' = [] := reads_eq_nil_prefix hrW hq'
            have hwrq' : writes q' <+: crcRecordBytes chunk := by
              simpa [hwW] using writes_prefix_of_prefix hq'
            obtain ⟨rest, hrest⟩ := hwrq'
            refine ⟨rest, ?_⟩
            simp only [wroteOf_append, readOf_append, hwR, hrR, hrq', List.nil_append,
              List.append_nil, hcw_run.2.2, crcBlocks_append_of_mod hcw_run.2.1,
              crcBlocks_of_len64 hlen, List.append_assoc, ← hrest]
      · have hnoAll : ¬ NoExit (world ++ events) := fun h =>
          absurd hex0.choose_spec.2.1 (h _ (List.mem_append_right world hex0.choose_spec.1))
        refine ⟨fun h => absurd h hnoAll, ?_⟩
        rw [cutExit_append_of_noExit hnw, cutExit_of_exitEvents hexAfter hex0]
        refine ⟨exitAfter_append_left hnw hexAfter, ?_, fun _ => ?_⟩
        · intro p hp
          rcases prefix_append_cases hp with hpW | ⟨q, rfl, hq⟩
          · exact hwok.2.1 p hpW
          · have hwq : writes q = [] := writes_eq_nil_prefix hwE hq
            simp only [wroteOf_append, readOf_append, hwq, List.append_nil, hcw_run.2.2]
            exact crcBlocks_prefix_of_mod hcw_run.2.1
        · obtain ⟨e, he, hex, hargs⟩ := hex0
          refine ⟨⟨e, List.mem_append_right world he, hex, hargs⟩, ?_⟩
          simp only [wroteOf_append, readOf_append, hwE, hrE, List.append_nil, hcw_run.2.2]
          rw [crcBlocks_append_lt hcw_run.2.1 hlt]
    · have hc := cutExit_append_of_exited hnw (b := events)
      have hnoAll : ¬ NoExit (world ++ events) := fun h => hnw (noExit_append.mp h).1
      exact ⟨fun h => absurd h hnoAll, hc ▸ hok⟩
  gives :=
    { closed := crcTraceOk_prefixClosed
      empty := crcTraceOk_nil
      implies := fun _ _ h => h.2 }

open Link Sim in
/-- Where the headline theorem holds of `crcRecords`, its sources meet their obligations and the
reactor contracts are those of `recordsInit` and `recordsStep`, every trace prefix of the
compiled program up to `exit` writes only prefixes of the IEEE 802.3 CRC-32 frames of the 64-byte
records read so far, and once `exit 0` occurs every complete 64-byte record has had its four-byte
CRC written. -/
public theorem crcRecords_correct {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) crcRecords)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning crcRecords specs)
    (contracts : specs.contracts crcRecords.init = recordsInit.coreSpec.contract ∧
      specs.contracts crcRecords.step = recordsStep.coreSpec.contract)
    (starts : Reactor.start toolchain.width crcRecords = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → CrcTraceOk (cutExit trace) :=
  holds.prefixTraces_of_invariant obligations
    (crcRecords_traceObligations toolchain specs contracts) (fun _ _ => trivial) starts

end Millipede.Examples.CrcRecords

mp unit
