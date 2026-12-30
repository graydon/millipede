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
CRC does not match. It has written the blocks before the fault by then, as a streaming
decompressor does.

The programs read and write through `scripts/examples/bufio.c`, whose functions buffer 64 KiB in
each direction, and `mp_flush` writes out the output before each exit.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede Millipede.Lib
open Millipede.Lib.Io hiding flush putByte getByte

/-- The descriptor the programs read. -/
public abbrev stdin : UInt64 :=
  0

/-- The descriptor the programs write. -/
public abbrev stdout : UInt64 :=
  1

/-- What `getByte` returns at the end of the input or on an error; every byte is below it. -/
public abbrev endOfInput : UInt64 :=
  256

/-- The exit status of a program that has done its work. -/
public abbrev exitOk : UInt64 :=
  0

/-- The exit status of `lz4d` on a frame that is malformed or ends early. -/
public abbrev exitMalformed : UInt64 :=
  1

/-- The exit status of `lz4d` when the trailer's CRC does not match the bytes written. -/
public abbrev exitBadCrc : UInt64 :=
  2

/-- The exit status of `lz4c` when a block does not fit its buffer. -/
public abbrev exitNoRoom : UInt64 :=
  3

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
flag, and hiding the 64 KiB scratch buffers (`raw`, `packed`, `hashes`, `field`). This is data. -/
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

mp extern c "mp_getbyte"getByte (fd : UInt64) stack 64 cost 64 : UInt64

mp extern c "mp_putbyte"putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64

mp extern c "mp_flush"flush (fd : UInt64) stack 64 cost 1024 : UInt64

mp extern syscall 60 exit (status : UInt64) : UInt64

/-! ## I/O helpers -/

set_option mp.autoProve false in
private mp def finish (status : UInt64) requires status < 256 ensures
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
    obtain ⟨e₂, hw₂, hexit⟩ := ‹∃ e : Event, _ ∧ IsExitStatusEvent status e›
    dsimp only at hw₁ hw₂
    rw [hw₂, hw₁]
    simpa only [finish.Post, UInt64.ofNat_toNat] using Io.StdioLoop.finish_events hname₁ hexit
  · exact absurd ‹finish.Pre status› ‹¬finish.Pre status›

set_option mp.autoProve false in
private mp def emitSlice (data : &[UInt8]) ensures PureEvents events data.toList [] : Unit := do
  let mut i : usize := 0
  for _ in data
      invariant pref _ =>
      i' = pref.length ∧ i' ≤ data.len ∧ PureEvents events (data.toList.take i') [] do
    let _ := putByte 1 data[i].toUInt64
    i := i + 1

mp prove emitSlice by
  intro ctx _ w data
  have hp := Io.putByte_triple (sig := putByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [emitSlice, emitSlice.Pre, emitSlice.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm,
    hp, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
  · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit._counter =>
    have := data.bounded
    simp only [Scalar.toNat_usize, Slice.len, sizeMax_eq] at *
    omega
  case loop_entry._counter =>
    exact
      ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds], ⟨rfl, Nat.zero_le _⟩, [], by simp, by
        simpa using pureEvents_nil⟩
  case loop_exit._counter =>
    obtain ⟨-, ⟨hi, _⟩, ev, hw, hpe⟩ := hinv
    rw [hi] at hpe
    have hlen : (Range.mk (0 : usize) data.len).toList.length = data.toList.length := by
      simp [Range.toList, Slice.len]
    rw [hlen, List.take_of_length_le (Nat.le_refl _)] at hpe
    exact ⟨ev, hw, hpe⟩
  all_goals
    first
    | ( simp only [UInt8.toNat_toUInt64]
        exact UInt8.toNat_lt _)
    | ( obtain ⟨-, ⟨hi, _⟩, -, -, -⟩ := hinv
        have hsp := Range.split_usize hsplit
        have hbd := data.bounded
        have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
        try dsimp only at *
        simp only [Scalar.toNat_usize, h1_one, Scalar.bound, sizeMax_eq, Slice.len] at *
        exfalso
        omega)
    | ( obtain ⟨-, ⟨hi, _⟩, ev, hw, hpe⟩ := hinv
        obtain ⟨e, hew, hpe_e⟩ := ‹∃ e : Event, _ ∧ PureEvents [e] _ []›
        have hsp := Range.split_usize hsplit
        have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
        try dsimp only at *
        refine
          ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds], ⟨by simp [hi, h1_one], by omega⟩,
            ev ++ [e], by simp [hew, hw], ?_⟩
        have hbu8 : ∀ u : UInt8, u.toUInt64.toUInt8 = u := fun u => UInt8.toNat_inj.mp (by simp)
        rw [hbu8] at hpe_e
        simp only [Nat.zero_add, ← Vector.getElem_toList, Slice.toList_toVector] at hpe_e
        rw [Io.StdioLoop.take_succ_eq (by omega)]
        exact Io.StdioLoop.pureEvents_step_write hpe hpe_e)

open Std.WP in
private theorem finish_core_triple (ctx : Core.Ctx) (status : UInt64) (w : World)
    (hspec :
      finish.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish")) :
    Std.WP.Triple
      (Effect.call ctx (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish")
        finish.sig [Data.toVal status] w fun b : PUnit => (Data.toVal b, []))
      (finish.Pre status) (fun v => ∃ ev, v.2 = w ++ ev ∧ finish.Post status v.1 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : UInt64 => [Data.toVal x]) hspec
      (fun _ _ _ => Subsingleton.elim _ _) status w)
    (fun hs =>
      ⟨hs, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, finish.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

private theorem admitsPassed_slice_u8 (width : Core.Width) (data : Slice UInt8) :
    Core.Ty.admitsPassed width (.slice false (.scalar .u8)) (Data.toVal data) = true := by
  simp only [Core.Ty.admitsPassed, Data.toVal_slice, List.all_map, List.all_eq_true,
    Function.comp_def]
  intro b _
  simp only [Data.toVal_u8, Core.Ty.admits_scalar_iff, Core.Scalar.size]
  exact ⟨b.toNat, rfl, b.toNat_lt⟩

open Std.WP in
private theorem emitSlice_core_triple (ctx : Core.Ctx) (data : Slice UInt8) (w : World)
    (hspec :
      emitSlice.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitSlice")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitSlice") emitSlice.sig
        [Data.toVal data] w fun b : PUnit => (Data.toVal b, []))
      True (fun v => ∃ ev, v.2 = w ++ ev ∧ emitSlice.Post data v.1 w ev ctx.width) Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Slice UInt8 => [Data.toVal x]) hspec
      (fun _ _ _ => Subsingleton.elim _ _) data w)
    (fun _ =>
      ⟨trivial, by
        simp only [emitSlice.sig, Core.Sig.admitsArgs, Core.admitsArgList, admitsPassed_slice_u8,
          Bool.and_true]⟩)
    (fun _ h => h)

/-- Bundled metadata for deriving a `Std.WP.Triple` for a `Lz4Root → R` effectful helper.
This is data. -/
private structure RootCallSpec (R : Type) [Data R] [Data.Inj R] where
  /-- Core symbol name of the callee -/
  fnName : String
  /-- Core signature of the callee -/
  sig : Core.Sig
  /-- `sig.params` takes one `&mut Lz4Root` -/
  paramsEq : sig.params = [.ref true (Data.ty Lz4Root)]
  /-- Lean precondition on `Lz4Root` -/
  pre : Lz4Root → Prop
  /-- Lean postcondition -/
  post : Lz4Root → R → Lz4Root → World → List Event → Core.Width → Prop

open Std.WP in
private theorem rootFn_core_triple {R : Type} [Data R] [Data.Inj R] (spec : RootCallSpec R)
    (ctx : Core.Ctx)
    (hspec :
      (Millipede.Effect.spec spec.sig (fun x : Lz4Root => [Data.toVal x]) spec.pre
            (fun b : R × Lz4Root => (Data.toVal b.1, [Data.toVal b.2]))
            (fun width x b w' ev => spec.post x b.1 b.2 w' ev width)).Holds
        ctx.width (ctx.env spec.fnName)) :
    ∀ (r : Lz4Root) (w : World),
      Std.WP.Triple
        (Effect.call ctx (.fn spec.fnName) spec.sig [Data.toVal r] w fun b : R × Lz4Root =>
          (Data.toVal b.1, [Data.toVal b.2]))
        (spec.pre r) (fun v => ∃ ev, v.2 = w ++ ev ∧ spec.post r v.1.1 v.1.2 w ev ctx.width)
        Lean.Order.bot :=
  fun r w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Lz4Root => [Data.toVal x]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h
        exact Prod.ext (Millipede.Data.toVal_inj.mp h.1) (Millipede.Data.toVal_inj.mp h.2))
      r w)
    (fun h =>
      ⟨h, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, Core.Sig.admitsArgs,
          spec.paramsEq, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

private theorem slice_toList_eq_take {cap k : Nat} {arr : Arr UInt8 cap} {sl : Slice UInt8}
    (h :
      if 0 = 0 ∧ k - 0 = cap then sl.toList = arr.toList
      else sl.toList = (arr.toList.drop 0).take (k - 0)) :
    sl.toList = arr.toList.take k := by
  split at h
  · rename_i hf
    have hk : k = cap := by omega
    rw [h, hk, List.take_of_length_le (by simp)]
  · simpa using h

set_option mp.autoProve false in
private mp def readRawBlock (raw : &mut (Arr UInt8 blockMax)) ensures
  result ≤ blockMax ∧ PureEvents events [] (raw'.toList.take result) : usize := do
  let mut got : usize := 0
  for i in 0...<blockMax
      invariant pref suff =>
      (suff ≠ [] → got' = pref.length) ∧
        got' ≤ blockMax ∧ PureEvents events [] (raw'.toList.take got') do
    let c := getByte 0
    if c >= endOfInput then
      break
    raw[i] := c.toUInt8
    got := i + 1
  return got

mp prove readRawBlock by
  intro ctx _ w raw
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
    exact
      ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds], ⟨fun _ => rfl, by omega⟩, [], by simp, by
        simpa using pureEvents_nil⟩
  case
    loop_step.i =>
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h_then
    obtain ⟨htracks, ⟨-, hle⟩, ev, hw, hpe⟩ := hinv
    obtain ⟨e, hew, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨hlt, _⟩ | ⟨_, hpe'⟩
    · have : (‹UInt64›).toNat < 256 := hlt
      omega
    · exact
        ⟨by simpa [Guard.Tracks.holds, Guard.Admits.holds] using htracks,
          ⟨fun h => absurd rfl h, hle⟩, ev ++ [e], by simp [hew, hw],
          Io.StdioLoop.pureEvents_step_eof hpe hpe'⟩
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h_else
    obtain ⟨-, ⟨hgot, -⟩, ev, hw, hpe⟩ := hinv
    obtain ⟨e, hew, hres⟩ := ‹∃ e : Event, _ ∧ (_ ∧ PureEvents [e] [] _ ∨ _ ∧ PureEvents [e] [] [])›
    rcases hres with ⟨_, hpe'⟩ | ⟨hge, _⟩
    · refine
        ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds], ⟨fun _ => by simp [hsp.1], by omega⟩,
          ev ++ [e], by simp [hew, hw], ?_⟩
      have hgotEq : _ := hgot (by simp)
      rw [Io.StdioLoop.take_set_append _ (by omega)]
      simpa [hgotEq, hsp.1] using Io.StdioLoop.pureEvents_step_read hpe hpe'
    · exact absurd (UInt64.le_iff_toNat_le.mp hge) h_else
  case loop_exit.i =>
    obtain ⟨-, ⟨-, hle⟩, ev, hw, hpe⟩ := hinv
    exact ⟨ev, hw, hle, hpe⟩
  all_goals
    first
    | ( obtain ⟨_, _⟩ := Range.split_usize hsplit
        try
          simp only [Scalar.toNat_usize, Scalar.bound, sizeMax_eq, decide_eq_true_eq,
            UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
        exfalso
        omega)
    | ( try
          simp only [Guard.Tracks.holds, Guard.Admits.holds, Scalar.bound, sizeMax_eq,
            decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *
        omega)

open Std.WP in
private theorem readRawBlock_core_triple (ctx : Core.Ctx) (raw : Arr UInt8 blockMax) (w : World)
    (hspec :
      readRawBlock.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readRawBlock")) :
    Std.WP.Triple
      (Effect.call ctx
        (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readRawBlock")
        readRawBlock.sig [Data.toVal raw] w fun b : usize × Arr UInt8 blockMax =>
        (Data.toVal b.1, [Data.toVal b.2]))
      True (fun v => ∃ ev, v.2 = w ++ ev ∧ readRawBlock.Post raw v.1.1 v.1.2 w ev ctx.width)
      Lean.Order.bot :=
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 blockMax => [Data.toVal x]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 h.2)
      raw w)
    (fun _ =>
      ⟨trivial, by
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, readRawBlock.sig,
          Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed, Bool.and_true]⟩)
    (fun _ h => h)

set_option mp.autoProve false in
private mp def readField (field : &mut (Arr UInt8 headerSize)) (n : usize) requires
  n ≤ headerSize ensures result ≤ n ∧ PureEvents events [] (field'.toList.take result) : usize := do
  let mut got : usize := 0
  for i in 0...<min n headerSize
      invariant pref suff =>
      (suff ≠ [] → got' = pref.length) ∧
        got' ≤ n ∧ PureEvents events [] (field'.toList.take got') do
    let c := getByte 0
    if c >= endOfInput then
      break
    field[i] := c.toUInt8
    got := i + 1
  return got

mp prove readField by
  intro ctx _ w field n
  have hget := Io.getByte_triple (sig := getByte.sig) ctx rfl rfl
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hloop := @Millipede.Guard.runWith_tracks _ ctx.width
  vcgen [readField, readField.Pre, readField.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm,
    hget, Spec.bind_ite, hjoin, hloop, -Loop.runWith_spec] invariants
  · fun _ _ s => (∃ ev, s.2.1 = w ++ ev) ∧ Millipede.Guard.Tracks.holds ctx.width s.2
  mp_name_vcs
  case loop_limit.i =>
    simp only [Scalar.toNat_usize, readField.Pre, headerSize] at *
    omega
  case loop_entry.i =>
    exact
      ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds], ⟨fun _ => rfl, by omega⟩, [], by simp, by
        simpa using pureEvents_nil⟩
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    by_cases hc : n ≤ i
    · rw [ite_eq_left (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [ite_eq_right (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      have hn_le : n ≤ headerSize := by simpa [readField.Pre] using ‹readField.Pre field n›.1
      exact
        Io.StdioLoop.readArr_step_next
          ⟨⟨getByte.sig, ctx, w, n, by decide, hn_le, hget⟩, i, pref, suff, _, hsp.1.symm, hinv⟩ hc
          hite
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    dsimp only [Millipede.Branch.arm] at hite
    have hn_le : n ≤ headerSize := by simpa [readField.Pre] using ‹readField.Pre field n›.1
    simpa [Io.StdioLoop.ReadArrInv, hsplit] using
      Io.StdioLoop.readArr_step_brk
        ⟨⟨getByte.sig, ctx, w, n, by decide, hn_le, hget⟩, i, pref, suff, _, hsp.1.symm, hinv⟩ hite
  case loop_step.i => exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, ⟨-, hle⟩, ev, hw, hpe⟩ := hinv
    exact ⟨ev, hw, hle, hpe⟩
  all_goals
    first
    | ( obtain ⟨_, _⟩ := Range.split_usize hsplit
        have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
        try
          simp only [readField.Pre, headerSize, Scalar.toNat_usize, h1_one, Scalar.bound,
            sizeMax_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
            UInt64.reduceToNat] at *
        exfalso
        omega)
    | ( have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
        try
          simp only [readField.Pre, headerSize, Guard.Tracks.holds, Guard.Admits.holds,
            Scalar.toNat_usize, h1_one, Scalar.bound, sizeMax_eq, decide_eq_true_eq,
            UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *
        omega)

set_option mp.autoProve false in
private mp def readPacked (packed : &mut (Arr UInt8 packedMax)) (n : usize) requires
  n ≤ packedMax ensures result ≤ n ∧ PureEvents events [] (packed'.toList.take result) : usize := do
  let mut got : usize := 0
  for i in 0...<min n packedMax
      invariant pref suff =>
      (suff ≠ [] → got' = pref.length) ∧
        got' ≤ n ∧ PureEvents events [] (packed'.toList.take got') do
    let c := getByte 0
    if c >= endOfInput then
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
    exact
      ⟨by simp [Guard.Tracks.holds, Guard.Admits.holds], ⟨fun _ => rfl, by omega⟩, [], by simp, by
        simpa using pureEvents_nil⟩
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    by_cases hc : n ≤ i
    · rw [ite_eq_left (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm, Pure.pure] at hite
      cases hite
    · rw [ite_eq_right (by simp [hc])] at hite
      dsimp only [Millipede.Branch.arm] at hite
      have hn_le : n ≤ packedMax := by simpa [readPacked.Pre] using ‹readPacked.Pre packed n›.1
      exact
        Io.StdioLoop.readArr_step_next
          ⟨⟨getByte.sig, ctx, w, n, by decide, hn_le, hget⟩, i, pref, suff, _, hsp.1.symm, hinv⟩ hc
          hite
  case loop_step.i =>
    have hsp := Range.split_usize hsplit
    rename_i step arr_v a hstep
    have hite := ‹(if decide (n ≤ i) = true then _ else _) = some _›
    rw [hstep] at hite
    dsimp only [Millipede.Branch.arm] at hite
    have hn_le : n ≤ packedMax := by simpa [readPacked.Pre] using ‹readPacked.Pre packed n›.1
    simpa [Io.StdioLoop.ReadArrInv, hsplit] using
      Io.StdioLoop.readArr_step_brk
        ⟨⟨getByte.sig, ctx, w, n, by decide, hn_le, hget⟩, i, pref, suff, _, hsp.1.symm, hinv⟩ hite
  case loop_step.i => exact Empty.elim ‹Empty›
  case loop_exit.i =>
    obtain ⟨-, ⟨-, hle⟩, ev, hw, hpe⟩ := hinv
    exact ⟨ev, hw, hle, hpe⟩
  all_goals
    first
    | ( obtain ⟨_, _⟩ := Range.split_usize hsplit
        have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
        try
          simp only [readPacked.Pre, packedMax, Scalar.toNat_usize, h1_one, Scalar.bound,
            sizeMax_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
            UInt64.reduceToNat] at *
        exfalso
        omega)
    | ( have h1_one : Scalar.toNat (1 : usize) = 1 := by decide
        try
          simp only [readPacked.Pre, packedMax, Guard.Tracks.holds, Guard.Admits.holds,
            Scalar.toNat_usize, h1_one, Scalar.bound, sizeMax_eq, decide_eq_true_eq,
            UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *
        omega)

private theorem admits_arr_usize {cap : Nat} (width : Core.Width) (arr : Arr UInt8 cap) {n : usize}
    (hn : n < 2 ^ 32) :
    Core.admitsArgList width [.ref true (Data.ty (Arr UInt8 cap)), .scalar .usize]
        [Data.toVal arr, Data.toVal n] =
      true := by
  simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits, Core.admitsArgList,
    Core.Ty.admitsPassed, Bool.and_true, Bool.true_and, Core.Ty.admits_scalar_iff, Core.Scalar.size,
    Millipede.Data.toVal_usize]
  exact ⟨n, rfl, Millipede.Effect.lt_pow_bits _ hn⟩

open Std.WP in
private theorem readField_core_triple (ctx : Core.Ctx)
    (hspec :
      readField.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField")) :
    ∀ (field : Arr UInt8 headerSize) (n : usize) (w : World),
      Std.WP.Triple
        (Effect.call ctx
          (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField")
          readField.sig [Data.toVal field, Data.toVal n] w fun b : usize × Arr UInt8 headerSize =>
          (Data.toVal b.1, [Data.toVal b.2]))
        (n ≤ headerSize ∧ n < 2 ^ 32)
        (fun v => ∃ ev, v.2 = w ++ ev ∧ readField.Post field n v.1.1 v.1.2 w ev ctx.width)
        Lean.Order.bot :=
  fun field n w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 headerSize × usize =>
      [Data.toVal x.1, Data.toVal x.2]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 h.2)
      (field, n) w)
    (fun ⟨h1, h2⟩ => ⟨by simpa [readField.Pre] using ⟨h1, h2⟩, admits_arr_usize _ field h2⟩)
    (fun _ h => h)

open Std.WP in
private theorem readPacked_core_triple (ctx : Core.Ctx)
    (hspec :
      readPacked.coreSpec.Holds ctx.width
        (ctx.env "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked")) :
    ∀ (packed : Arr UInt8 packedMax) (n : usize) (w : World),
      Std.WP.Triple
        (Effect.call ctx
          (.fn "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked")
          readPacked.sig [Data.toVal packed, Data.toVal n] w fun b : usize × Arr UInt8 packedMax =>
          (Data.toVal b.1, [Data.toVal b.2]))
        (n ≤ packedMax ∧ n < 2 ^ 32)
        (fun v => ∃ ev, v.2 = w ++ ev ∧ readPacked.Post packed n v.1.1 v.1.2 w ev ctx.width)
        Lean.Order.bot :=
  fun packed n w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple (vals := fun x : Arr UInt8 packedMax × usize =>
      [Data.toVal x.1, Data.toVal x.2]) hspec
      (fun _ _ h => by
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact Prod.ext h.1 h.2)
      (packed, n) w)
    (fun ⟨h1, h2⟩ => ⟨by simpa [readPacked.Pre] using ⟨h1, h2⟩, admits_arr_usize _ packed h2⟩)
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

/-- The prefix-closed property of `lz4c`'s traces. No event follows `exit`; once `exit` has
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
  refine ⟨?_, ?_, ?_⟩
  · intro before e after h _
    cases before <;> cases h
  · intro h
    rcases h with ⟨_, he, -⟩
    cases he
  · refine ⟨[], Spec.frameBytes [] [], ?_⟩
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
  · obtain ⟨moreIn, moreOut, hpair⟩ := hext
    exact
      ⟨Io.StdioEvent.inputBytes suf ++ moreIn, Io.StdioEvent.outputBytes suf ++ moreOut, by
        simpa [List.append_assoc] using hpair.1, by simpa [List.append_assoc] using hpair.2⟩

private theorem lz4cTraceOk_of_running {crc : UInt64} {trace : List Event}
    (hr : Lz4cRunning crc trace) : Lz4cTraceOk trace := by
  have hno := hr.1
  obtain ⟨pairs, hfst, hrest⟩ := hr.2
  have hpairs := hrest.1
  have hout := hrest.2.1
  refine ⟨fun before e after heq hex => ?_, fun ⟨e, he, hex⟩ => absurd hex (hno e he), ?_⟩
  · have hmem : e ∈ trace := by
      rw [heq]
      simp
    exact absurd hex (hno e hmem)
  · refine ⟨[], Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace)), ?_⟩
    have hstream :
      Io.StdioEvent.outputBytes trace ++
          Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace)) =
        Spec.frameBytes (pairs.map Prod.snd) (Io.StdioEvent.inputBytes trace) := by
      rw [hout, Spec.frameBytes, List.append_assoc]
    have henc :
      Spec.EncodesFrame (Io.StdioEvent.inputBytes trace)
        (Io.StdioEvent.outputBytes trace ++
          Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace))) :=
      ⟨pairs, hfst, hpairs, hstream⟩
    exact ⟨by simpa using henc, by simpa using Spec.decodeFrame_of_encodesFrame henc⟩

/-- The trace invariant of `lz4c` over `Lz4Root.model`. -/
@[expose]
public def Lz4cStateOk (m : Lz4Model) (trace : List Event) : Prop :=
  if m.done then Lz4cTraceOk trace else Lz4cRunning m.crc trace

private theorem lz4cTraceOk_of_running_trailer {crc : UInt64} {trace evTrailer evFin : List Event}
    (hr : Lz4cRunning crc trace)
    (htr :
      PureEvents evTrailer (Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace))) [])
    (hfin : ExitEventsStatus exitOk evFin [] []) : Lz4cTraceOk (trace ++ evTrailer ++ evFin) := by
  have hno := hr.1
  obtain ⟨pairs, hfst, hrest⟩ := hr.2
  have hpairs := hrest.1
  have hout := hrest.2.1
  have hnoPre : NoExit (trace ++ evTrailer) := Io.StdioLoop.noExit_append2 hno htr.1
  have hin :
    Io.StdioEvent.inputBytes (trace ++ evTrailer ++ evFin) = Io.StdioEvent.inputBytes trace := by
    simp [Io.StdioEvent.inputBytes_append, htr.2.2, hfin.2.2.2]
  have hout' :
    Io.StdioEvent.outputBytes (trace ++ evTrailer ++ evFin) =
      Io.StdioEvent.outputBytes trace ++
        Spec.trailerBytes (Spec.crc32 (Io.StdioEvent.inputBytes trace)) := by
    simp [Io.StdioEvent.outputBytes_append, htr.2.1, hfin.2.2.1]
  have henc :
    Spec.EncodesFrame (Io.StdioEvent.inputBytes (trace ++ evTrailer ++ evFin))
      (Io.StdioEvent.outputBytes (trace ++ evTrailer ++ evFin)) := by
    rw [hin, hout', hout, List.append_assoc]
    exact ⟨pairs, hfst, hpairs, by simp [Spec.frameBytes]⟩
  have hdec := Spec.decodeFrame_of_encodesFrame henc
  exact
    ⟨Io.StdioLoop.noAfterExit_append hnoPre hfin.1, fun _ => ⟨henc, hdec⟩, [], [], by
      simpa using henc, by simpa using hdec⟩

set_option mp.autoProve false in
public mp def compressInit (r : &mut Lz4Root) ensures Lz4cStateOk r'.model events : Unit := do
  r.crc := crcMask
  r.done := false
  let k := putHeader (&mut r.packed)
  emitSlice (&r.packed[0...<k])

mp prove compressInit by
  intro ctx hm w
  have hep :=
    emitSlice_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitSlice" emitSlice.coreSpec
        (by simp [compressInit.specs]))
  mp_vcgen [hep]
  all_goals try exact trivial
  · obtain ⟨hk, _⟩ := ‹putHeader.Post _ _ _›
    rw [hk]
    decide
  · obtain ⟨hk, htake⟩ := ‹putHeader.Post _ _ _›
    obtain ⟨ev, hev, hpe⟩ := ‹∃ ev, _ ∧ emitSlice.Post _ _ _ _ _›
    refine ⟨ev, hev, ?_⟩
    unfold emitSlice.Post at hpe
    have hslice : ‹Slice UInt8›.toList = Spec.headerBytes := by
      have h1 := slice_toList_eq_take ‹if 0 = 0 ∧ _ - 0 = 66064 then _ else _›
      rw [hk] at h1
      exact h1.trans htake
    rw [hslice] at hpe
    unfold compressInit.Post
    simp only [Lz4cStateOk, Lz4Root.model, Bool.false_eq_true, ↓reduceIte]
    refine
      ⟨hpe.1, [], hpe.2.2.symm, (fun _ h => by cases h), by simpa using hpe.2.1, by
        simp [hpe.2.2, crcMask, crcFold]⟩
  · exfalso
    obtain ⟨hk, _⟩ := ‹putHeader.Post _ _ _›
    exact
      ‹¬(0 ≤ _ ∧ _ ≤ 66064)›
        (by
          rw [hk]; decide)

/-- Bundled evidence for one block step of `compressBlock`. This is a mix of data and
proof-only evidence. -/
private structure Lz4cBlockStep where
  /-- root state before the step -/
  r : Lz4Root
  /-- root state after the step -/
  rMid : Lz4Root
  /-- trace prior to this step -/
  trace : List Event
  /-- events produced by reading raw input -/
  evRead : List Event
  /-- events produced by emitting the compressed block -/
  evBlock : List Event
  /-- byte count read -/
  len : Nat
  /-- updated raw buffer -/
  raw' : Arr UInt8 blockMax
  /-- world before reading -/
  w : World
  /-- target word width -/
  ctxWidth : Core.Width
  /-- running invariant holds before the step -/
  hr : Lz4cRunning r.crc trace
  /-- reactor has not finished yet -/
  hdone : r.done = false
  /-- `readRawBlock` postcondition -/
  hread : readRawBlock.Post r.raw len raw' w evRead ctxWidth
  /-- either zero bytes were read, or a non-empty block was packed and emitted -/
  hblock :
    (len = 0 ∧ evBlock = [] ∧ rMid = ⟨raw', r.packed, r.hashes, r.crc, r.field, r.done⟩) ∨
      (0 < len ∧
        ∃ (k : Nat) (hashes' : Arr UInt64 hashCount) (packed' : Arr UInt8 packedMax) (crc' : UInt64)
          (sl : Slice UInt8),
          tryPackBlock.Post raw' len r.hashes r.packed r.crc k hashes' packed' crc' ∧
            sl.toList = packed'.toList.take k ∧
            PureEvents evBlock sl.toList [] ∧
            rMid = ⟨raw', packed', hashes', crc', r.field, r.done⟩)

private theorem lz4cRunning_step_block (st : Lz4cBlockStep) :
    Lz4cRunning st.rMid.crc (st.trace ++ st.evRead ++ st.evBlock) ∧ st.rMid.done = false := by
  have hno := st.hr.1
  obtain ⟨pairs, hfst, hrest⟩ := st.hr.2
  have hpairs := hrest.1
  have hout := hrest.2.1
  have hcrc := hrest.2.2
  obtain ⟨hlen_le, hpe_read⟩ := st.hread
  rcases st.hblock with ⟨h0, hev0, hrmid⟩ |
    ⟨hlen_pos, k, hashes', packed', crc', sl, hpack, hsl, hemit, hrmid⟩
  · rw [hrmid, hev0]
    have hno' : NoExit (st.trace ++ st.evRead ++ []) := by
      simpa using Io.StdioLoop.noExit_append2 hno hpe_read.1
    refine ⟨⟨hno', pairs, ?_, hpairs, ?_, ?_⟩, st.hdone⟩
    · simp [Io.StdioEvent.inputBytes_append, hpe_read.2.2, h0, hfst]
    · simp [Io.StdioEvent.outputBytes_append, hpe_read.2.1, hout]
    · simp [Io.StdioEvent.inputBytes_append, hpe_read.2.2, h0, hcrc]
  · rw [hrmid]
    have hcrc' := hpack.1
    have hgt := hpack.2.1
    have hk_le := hpack.2.2.1
    have hframe := hpack.2.2.2.1
    have henc := hpack.2.2.2.2
    rw [hsl] at hemit
    have hno' : NoExit (st.trace ++ st.evRead ++ st.evBlock) :=
      Io.StdioLoop.noExit_append3 hno hpe_read.1 hemit.1
    let rawSlice := st.raw'.toList.take st.len
    let packedSlice := (packed'.toList.drop fieldSize).take (k - fieldSize)
    have hvalid : Spec.ValidBlockPair rawSlice packedSlice := by
      refine ⟨?_, ?_, ?_, ?_, henc⟩
      · simp only [rawSlice, List.length_take, Vector.length_toList, blockMax]
        omega
      · simp only [rawSlice, List.length_take, Vector.length_toList, blockMax]
        omega
      · simp only [packedSlice, List.length_take, List.length_drop, Vector.length_toList, fieldSize,
          packedMax]
        omega
      · simp only [packedSlice, List.length_take, List.length_drop, Vector.length_toList, fieldSize,
          packedMax]
        omega
    refine ⟨⟨hno', pairs ++ [(rawSlice, packedSlice)], ?_, ?_, ?_, ?_⟩, st.hdone⟩
    · simp [Io.StdioEvent.inputBytes_append, hpe_read.2.2, hemit.2.2, hfst, rawSlice]
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hpairs p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        exact hvalid
    · simp only [Io.StdioEvent.outputBytes_append, hpe_read.2.1, hemit.2.1, hout, hframe,
        List.nil_append, List.append_nil, List.map_append, List.map_cons, List.map_nil,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc, packedSlice,
        fieldSize]
    · rw [Io.StdioEvent.inputBytes_append, Io.StdioEvent.inputBytes_append, hpe_read.2.2, hemit.2.2,
        List.append_nil, Spec.crcFold_append, ← hcrc]
      exact UInt64.toNat_inj.mp (by simpa [rawSlice] using hcrc')

set_option mp.autoProve false in
private mp def compressBlock (r : &mut Lz4Root) requires r.done = false ensures
  r'.done = r.done ∧ (Lz4cRunning r.crc trace → Lz4cRunning r'.crc (trace ++ events)) : Bool := do
  let len := readRawBlock (&mut r.raw)
  if len > 0 then
    let k := tryPackBlock (&r.raw) len (&mut r.hashes) (&mut r.packed) (&mut r.crc)
    emitSlice (&r.packed[0...<k])
  return len < blockMax

mp prove compressBlock by
  intro ctx hm w
  have hread :=
    readRawBlock_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readRawBlock"
        readRawBlock.coreSpec (by simp [compressBlock.specs]))
  have hemit :=
    emitSlice_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitSlice" emitSlice.coreSpec
        (by simp [compressBlock.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hpack :=
    fun (raw : Arr UInt8 blockMax) (len : usize) (hashes : Arr UInt64 hashCount)
      (packed : Arr UInt8 packedMax) (crc : UInt64) =>
    Millipede.Effect.triple_weaken (tryPackBlock.spec raw len hashes packed crc)
      (fun (h : len ≤ blockMax ∧ len < 2 ^ 32) => by simpa [tryPackBlock.Pre] using h)
      (fun _ h => h)
  mp_vcgen [hread, hemit, Spec.bind_ite, hjoin, hpack]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try
      simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
        List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try exact ⟨_, rfl⟩
  all_goals try exact ⟨_, ‹_ = _ ++ _›⟩
  all_goals
    try (
        simp only [readRawBlock.Post, tryPackBlock.Pre, tryPackBlock.Post] at *
        omega)
  all_goals try decide
  · -- Op.spanElems / emitSlice / tracks inside then branch
    have hpack_p := ‹tryPackBlock.Post _ _ r.hashes r.packed r.crc _ _ _ _›
    exact
      ⟨by
        have := hpack_p.2.2.1; omega, by simp [sizeMax_eq]⟩
  · subst_vars
    have hread_p := ‹readRawBlock.Post r.raw _ _ w _ ctx.width›
    have hif := ‹(if decide (0 < _) = true then _ else _) = some _›
    split at hif
    · rename_i hpos
      dsimp only [Millipede.Branch.arm] at hif
      rcases Option.bind_eq_some_iff.mp hif with ⟨r1, hr1, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨sp, hsp, hrest1⟩
      rcases Option.bind_eq_some_iff.mp hrest1 with ⟨sl, hsl, hrest2⟩
      rcases Option.bind_eq_some_iff.mp hrest2 with ⟨r2, hr2, hpure⟩
      try simp only [pure, Option.some.injEq, Prod.mk.injEq] at hpure
      have hpack_post :=
        Triple.post_of_eq_some r1 (hpack _ _ r.hashes r.packed r.crc)
          (fun _ => ⟨hread_p.1, Nat.lt_of_le_of_lt hread_p.1 (by decide)⟩) hr1
      have hlen_le : r1.1 ≤ 66064 := hpack_post.2.2.1
      have hsl_eq : sl.toList = r1.2.2.1.toList.take r1.1 := by
        rw [Op.span, ite_eq_left ⟨Nat.zero_le r1.1, hlen_le⟩] at hsp
        cases hsp
        rw [Op.spanElems, Op.sliceArr,
          dite_eq_left
            (by
              simp [sizeMax_eq]; omega)] at hsl
        simp only [pure, Option.some.injEq] at hsl
        rw [← hsl]
        simp
      have hemit_post := Triple.post_of_eq_some r2 (hemit sl _) (fun _ => trivial) hr2
      obtain ⟨ev_e, hev_e, hpe_e⟩ := hemit_post
      have hev_eq := List.append_cancel_left (hev_e.symm.trans hpure.1)
      rw [← hev_eq] at hpure ⊢
      have hdone_eq : _ = r.done := congrArg (fun p => p.2.done) hpure.2.symm
      refine
        ⟨_, by
          (try simp only [List.append_assoc]); rfl, hdone_eq, fun hpre => ?_⟩
      have hmid :=
        (lz4cRunning_step_block
            ⟨r, _, _, _, _, _, _, w, ctx.width, hpre, h_pre, hread_p,
              Or.inr
                ⟨of_decide_eq_true hpos, r1.1, r1.2.1, r1.2.2.1, r1.2.2.2, sl, hpack_post, hsl_eq,
                  hpe_e, congrArg Prod.snd hpure.2.symm⟩⟩).1
      simpa only [List.append_assoc] using hmid
    · rename_i hneg
      try simp only [Millipede.Branch.arm, pure, Option.some.injEq, Prod.mk.injEq] at hif
      have hx3_nil := List.append_right_eq_self.mp hif.1.symm
      have hdone_eq : _ = r.done := congrArg (fun p => p.2.done) hif.2.symm
      refine
        ⟨_, by
          rw [hx3_nil]; try simp only [List.append_assoc]; rfl, hdone_eq, fun hpre => ?_⟩
      have hmid :=
        (lz4cRunning_step_block
            ⟨r, _, _, _, [], _, _, w, ctx.width, hpre, h_pre, hread_p,
              Or.inl
                ⟨by
                  (try simp only [decide_eq_true_eq] at hneg); omega, rfl,
                  congrArg Prod.snd hif.2.symm⟩⟩).1
      dsimp only at hmid
      simpa only [List.append_assoc] using hmid

set_option mp.autoProve false in
private mp def compressFinish (r : &mut Lz4Root) ensures
  r'.done = true ∧ (Lz4cRunning r.crc trace → Lz4cTraceOk (trace ++ events)) : Unit := do
  let t := putTrailer (&mut r.packed) r.crc
  emitSlice (&r.packed[0...<t])
  r.done := true
  finish 0

mp prove compressFinish by
  intro ctx hm w
  have hemit :=
    emitSlice_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitSlice" emitSlice.coreSpec
        (by simp [compressFinish.specs]))
  have hfin :=
    finish_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish" finish.coreSpec
        (by simp [compressFinish.specs]))
  mp_vcgen [hemit, hfin]
  all_goals try exact trivial
  · obtain ⟨ht_len, _⟩ := ‹putTrailer.Post r.packed r.crc _ _›
    rw [ht_len]
    decide
  · simp [finish.Pre]
  · obtain ⟨ht_len, ht_bytes⟩ := ‹putTrailer.Post r.packed r.crc _ _›
    obtain ⟨ev1, rfl, hemit_tr⟩ := ‹∃ ev, _ ∧ emitSlice.Post _ _ _ _ _›
    obtain ⟨ev2, rfl, hfin_p⟩ := ‹∃ ev, _ ∧ finish.Post _ _ _ _ _›
    have hsl := slice_toList_eq_take ‹if 0 = 0 ∧ _ - 0 = 66064 then _ else _›
    rw [ht_len] at hsl
    refine ⟨ev1 ++ ev2, by simp only [List.append_assoc], rfl, fun hpre => ?_⟩
    have hcrc : r.crc = crcFold crcMask (Io.StdioEvent.inputBytes w) := by
      obtain ⟨_, _, hrest⟩ := hpre.2
      exact hrest.2.2
    rw [hcrc, ← Spec.crc32] at ht_bytes
    simp only [emitSlice.Post] at hemit_tr
    rw [hsl, ht_bytes] at hemit_tr
    simpa only [List.append_assoc] using lz4cTraceOk_of_running_trailer hpre hemit_tr hfin_p
  · exfalso
    obtain ⟨ht_len, _⟩ := ‹putTrailer.Post r.packed r.crc _ _›
    exact
      ‹¬(0 ≤ _ ∧ _ ≤ 66064)›
        (by
          rw [ht_len]; decide)

private abbrev compressBlockSpec : RootCallSpec Bool :=
  ⟨"_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressBlock", compressBlock.sig,
    rfl, compressBlock.Pre, compressBlock.Post⟩

private abbrev compressFinishSpec : RootCallSpec PUnit :=
  ⟨"_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.compressFinish",
    compressFinish.sig, rfl, compressFinish.Pre, compressFinish.Post⟩

set_option mp.autoProve false in
public mp def compressStep (r : &mut Lz4Root) ensures
  Lz4cStateOk r.model trace → Lz4cStateOk r'.model (trace ++ events) : Unit := do
  if r.done then
    return
  let ended := compressBlock (&mut r)
  if ended then
    compressFinish (&mut r)

mp prove compressStep by
  intro ctx hm w
  have hblk :=
    rootFn_core_triple compressBlockSpec ctx
      (hm compressBlockSpec.fnName compressBlock.coreSpec (by simp [compressStep.specs]))
  have hfin :=
    rootFn_core_triple compressFinishSpec ctx
      (hm compressFinishSpec.fnName compressFinish.coreSpec (by simp [compressStep.specs]))
  dsimp only [compressBlockSpec] at hblk
  dsimp only [compressFinishSpec] at hfin
  mp_vcgen [hblk, hfin]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  · exact ⟨[], by simp, fun h => by simpa using h⟩
  · exact Bool.eq_false_iff.mpr ‹¬r.done = true›
  · -- ended = true
    subst_vars
    refine
      ⟨_, by
        (try simp only [List.append_assoc]); rfl, fun hpre => ?_⟩
    have hnot : ¬r.done = true := ‹¬r.done = true›
    dsimp only [Lz4cStateOk, Lz4Root.model] at hpre ⊢
    rw [ite_eq_right hnot] at hpre
    have hblk_p := ‹compressBlock.Post r true _ w _ ctx.width›
    have hfin_p := ‹compressFinish.Post _ PUnit.unit _ _ _ ctx.width›
    rw [ite_eq_left hfin_p.1]
    have hres := hfin_p.2 (hblk_p.2 hpre)
    try simp only [List.append_assoc] at hres
    exact hres
  · -- ended = false
    subst_vars
    refine ⟨_, rfl, fun hpre => ?_⟩
    have hnot : ¬r.done = true := ‹¬r.done = true›
    dsimp only [Lz4cStateOk, Lz4Root.model] at hpre ⊢
    rw [ite_eq_right hnot] at hpre
    have hblk_p := ‹compressBlock.Post r false _ w _ ctx.width›
    rw [ite_eq_right
        (by
          rw [hblk_p.1]; exact hnot)]
    exact hblk_p.2 hpre

mp program lz4c units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Crc32, Millipede.Examples.Lz4.Lz4Decode, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Lz4.Lz4Frame](root : Lz4Root) init compressInit step compressStep trace
  (fun r t => Lz4cStateOk r.model t) invariant fun _ => True

/-- The `lz4c` trace invariant obligations. -/
public theorem lz4c_traceObligations : lz4c.TraceObligations where
  establishes _root _w _ev _pre _good _post h := h
  preserves _r _r' _w _ev _width inv _pre _good post := post inv
  enables _r _w _inv := trivial

/-- Bundled trace-refinement witness for `lz4c`. -/
public def lz4cRefinement : Io.ReactorRefinement Lz4Root lz4c Lz4cTraceOk where
  init := ⟨compressInit.Pre, compressInit.Post⟩
  step := ⟨compressStep.Pre, compressStep.Post⟩
  assumed := lz4c.Assumed
  inv := lz4c.TraceInvariant
  traces := lz4c_traceObligations
  gives :=
    ⟨lz4cTraceOk_prefixClosed, lz4cTraceOk_nil, fun _ _ h => by
      dsimp only [lz4c.TraceInvariant] at h
      unfold Lz4cStateOk at h
      split at h
      · exact h
      · exact lz4cTraceOk_of_running h⟩

/-- Where the headline theorem holds of `lz4c`, every prefix of the compiled program's trace
satisfies `Lz4cTraceOk`. -/
public theorem lz4c_encodes (h : Io.ReactorHeadline lz4cRefinement) :
    ∀ trace, h.machine.PrefixTraces h.start trace → Lz4cTraceOk trace :=
  Io.Reactor.prefixInvariantOf h

/-! ## Decompressor (`lz4d`) -/

private theorem decodeBlocks_append_block {compBlocks comp out acc : List UInt8}
    (hdb : ∀ t, Spec.decodeBlocks (compBlocks ++ t) [] = Spec.decodeBlocks t acc)
    (hpos : 0 < comp.length) (hle : comp.length ≤ packedMax)
    (hdec : Spec.decompress comp blockMax = some out) :
    ∀ t,
      Spec.decodeBlocks ((compBlocks ++ (Spec.le32 comp.length ++ comp)) ++ t) [] =
        Spec.decodeBlocks t (acc ++ out) := by
  intro t
  rw [List.append_assoc, List.append_assoc, hdb]
  conv =>
    lhs
    unfold Spec.decodeBlocks
  have hlt_range : comp.length < fieldRange := by
    have : packedMax < fieldRange := by decide
    omega
  have hlen4 : (Spec.le32 comp.length).length = fieldSize := Spec.le32_length _
  have hne4 : ¬(Spec.le32 comp.length ++ (comp ++ t)).length < fieldSize := by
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
  rw [dite_eq_right hne4]
  simp [List.length_append, htake, hdrop, Spec.decodeLE_le32 hlt_range, hle, htake_c, hdrop_c, hdec,
    hne_nil]

private theorem decodeBlocks_trailer {compBlocks tr acc : List UInt8}
    (hdb : ∀ t, Spec.decodeBlocks (compBlocks ++ t) [] = Spec.decodeBlocks t acc)
    (htr : tr = Spec.le32 (Spec.crc32 acc)) :
    Spec.decodeBlocks (compBlocks ++ (Spec.le32 0 ++ tr)) [] = some acc := by
  rw [hdb]
  unfold Spec.decodeBlocks
  have hlen0 : (Spec.le32 0).length = fieldSize := Spec.le32_length 0
  have hlen_tr : tr.length = fieldSize := by
    rw [htr]
    exact Spec.le32_length _
  have hlt_crc : Spec.crc32 acc < fieldRange := by
    unfold Spec.crc32
    exact Nat.mod_lt _ (by decide)
  have hne4 : ¬(Spec.le32 0 ++ tr).length < fieldSize := by simp [List.length_append, hlen0]
  have htake : (Spec.le32 0 ++ tr).take fieldSize = Spec.le32 0 := List.take_left' hlen0
  have hdrop : (Spec.le32 0 ++ tr).drop fieldSize = tr := List.drop_left' hlen0
  rw [dite_eq_right hne4, htake, hdrop]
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
    (∀ status w r,
      ExitEventsStatus status trace w r →
        status = exitOk ∨ status = exitMalformed ∨ status = exitBadCrc)

/-- The trace invariant of `lz4d` over `Lz4Root.model`. -/
@[expose]
public def Lz4dStateOk (m : Lz4Model) (trace : List Event) : Prop :=
  if m.done then Lz4dTraceOk trace else Lz4dRunning m.crc trace

private theorem lz4dTraceOk_of_running {crc : UInt64} {trace : List Event}
    (hr : Lz4dRunning crc trace) : Lz4dTraceOk trace := by
  refine ⟨fun before e after heq hex => ?_, ?_, ?_⟩
  · have hmem : e ∈ trace := by
      rw [heq]
      simp
    exact absurd hex (hr.1 e hmem)
  · intro _ _ hex
    obtain ⟨e, hmem, hrest⟩ := hex.2.1
    exact absurd hrest.1 (hr.1 e hmem)
  · intro _ _ _ hex
    obtain ⟨e, hmem, hrest⟩ := hex.2.1
    exact absurd hrest.1 (hr.1 e hmem)

private theorem lz4dTraceOk_nil : Lz4dTraceOk [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro before _ _ heq _
    cases before <;> cases heq
  · intro _ _ hex
    obtain ⟨_, hmem, _⟩ := hex.2.1
    cases hmem
  · intro _ _ _ hex
    obtain ⟨_, hmem, _⟩ := hex.2.1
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
    obtain ⟨e, hmem, hrest⟩ := hex.2.1
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hmem
    have hfull : (before ++ e :: after) ++ t2 = before ++ e :: (after ++ t2) := by
      simp only [List.append_assoc, List.cons_append]
    have hemp := h.1 before e (after ++ t2) hfull hrest.1
    have ht2 : t2 = [] := (List.append_eq_nil_iff.mp hemp).2
    subst ht2
    exact h.2.1 w r (by simpa using hex)
  · intro status w r hex
    obtain ⟨e, hmem, hrest⟩ := hex.2.1
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hmem
    have hfull : (before ++ e :: after) ++ t2 = before ++ e :: (after ++ t2) := by
      simp only [List.append_assoc, List.cons_append]
    have hemp := h.1 before e (after ++ t2) hfull hrest.1
    have ht2 : t2 = [] := (List.append_eq_nil_iff.mp hemp).2
    subst ht2
    exact h.2.2 status w r (by simpa using hex)

private theorem lz4dTraceOk_of_exit {pre evFin : List Event} {status : UInt64} (hno : NoExit pre)
    (hfin : ExitEventsStatus status evFin [] [])
    (hstat : status = exitOk ∨ status = exitMalformed ∨ status = exitBadCrc)
    (hdec :
      status = exitOk →
        Spec.decodeFrame (Io.StdioEvent.inputBytes (pre ++ evFin)) =
          some (Io.StdioEvent.outputBytes (pre ++ evFin))) :
    Lz4dTraceOk (pre ++ evFin) := by
  refine ⟨Io.StdioLoop.noAfterExit_append hno hfin.1, fun w r hex => ?_, fun s w r hex => ?_⟩
  · obtain ⟨hs, hw, hr⟩ := Io.StdioLoop.exitEventsStatus_unique hno hfin hex
    subst hw hr
    exact hdec hs.symm
  · obtain ⟨hs, -, -⟩ := Io.StdioLoop.exitEventsStatus_unique hno hfin hex
    subst hs
    exact hstat

set_option mp.autoProve false in
public mp def decompressInit (r : &mut Lz4Root) ensures Lz4dStateOk r'.model events : Unit := do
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
  have hread :=
    readField_core_triple ctx
      (hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField"
        readField.coreSpec (by simp [decompressInit.specs]))
  have hfin :=
    finish_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish" finish.coreSpec
        (by simp [decompressInit.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  mp_vcgen [hread, hfin, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try
      simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
        List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try (simp only [fieldSize, headerSize]; constructor <;> decide)
  all_goals try simp [finish.Pre]
  all_goals
    try (
        subst_vars
        refine
          ⟨_, by
            (try simp only [List.append_assoc]); rfl, ?_⟩
        have hread_p := ‹readField.Post _ _ _ _ _ _ _›
        have hfin_p := ‹finish.Post _ _ _ _ _›
        unfold decompressInit.Post
        dsimp only [Lz4dStateOk, Lz4Root.model]
        rw [ite_eq_left rfl]
        unfold finish.Post at hfin_p
        exact
          lz4dTraceOk_of_exit hread_p.2.1 hfin_p (Or.inr (Or.inl rfl))
            (fun h => absurd h (by decide)))
  · -- got >= headerSize, okHdr
    subst_vars
    refine ⟨_, rfl, ?_⟩
    have hread_p := ‹readField.Post _ _ _ _ _ _ _›
    unfold decompressInit.Post
    dsimp only [Lz4dStateOk, Lz4Root.model]
    rw [ite_eq_right Bool.false_ne_true]
    obtain ⟨hle, hpe⟩ := hread_p
    have hgot : ‹usize› = headerSize := by
      have : ¬‹usize› < 8 := by simpa using ‹¬decide (‹usize› < 8) = true›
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
    rw [List.take_of_length_le (by simp [hgot, headerSize]), hchk] at hpe
    refine
      ⟨hpe.1, [], by simpa using hpe.2.2, fun tail => by simp [hpe.2.1], by
        simp [hpe.2.1]; decide⟩

set_option mp.autoProve false in
private mp def decompressTrailer (r : &mut Lz4Root) requires ¬r.done = true ensures
  r'.done = true ∧
    (∀ pre ev0,
      Lz4dRunning r.crc pre →
        PureEvents ev0 [] (Spec.le32 0) → Lz4dTraceOk ((pre ++ ev0) ++ events)) :
  Unit := do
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
  have hread :=
    readPacked_core_triple ctx
      (hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked"
        readPacked.coreSpec (by simp [decompressTrailer.specs]))
  have hfin :=
    finish_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish" finish.coreSpec
        (by simp [decompressTrailer.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  mp_vcgen [hread, hfin, Spec.bind_ite, hjoin]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try
      simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
        List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try (simp only [fieldSize, headerSize]; constructor <;> decide)
  all_goals try simp [finish.Pre]
  · -- got < fieldSize
    subst_vars
    refine
      ⟨_, by
        (try simp only [List.append_assoc]); rfl, rfl, fun pre ev0 hrun hpe0 => ?_⟩
    have hread_p := ‹readPacked.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    have hno := Io.StdioLoop.noExit_append3 hrun.1 hpe0.1 hread_p.2.1
    have hres :=
      lz4dTraceOk_of_exit hno
        (by simpa [List.append_assoc, finish.Post, exitMalformed] using hfin_p)
        (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
    simpa [List.append_assoc] using hres
  · -- got >= fieldSize, !okTr
    subst_vars
    refine
      ⟨_, by
        (try simp only [List.append_assoc]); rfl, rfl, fun pre ev0 hrun hpe0 => ?_⟩
    have hread_p := ‹readPacked.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    have hno := Io.StdioLoop.noExit_append3 hrun.1 hpe0.1 hread_p.2.1
    have hres :=
      lz4dTraceOk_of_exit hno (by simpa [List.append_assoc, finish.Post, exitBadCrc] using hfin_p)
        (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
    simpa [List.append_assoc] using hres
  · -- got >= fieldSize, okTr
    subst_vars
    refine
      ⟨_, by
        (try simp only [List.append_assoc]); rfl, rfl, fun pre ev0 hrun hpe0 => ?_⟩
    have hread_p := ‹readPacked.Post _ _ _ _ _ _ _›
    have hfin_p := ‹finish.Post _ _ _ _ _›
    have hno_pre := hrun.1
    obtain ⟨compBlocks, hin_pre, hdb_pre, hcrc_pre⟩ := hrun.2
    obtain ⟨hle_r, hpe_r⟩ := hread_p
    have hgot : ‹usize› = fieldSize := by
      have : ¬‹usize› < 4 := by simpa using ‹¬decide (‹usize› < 4) = true›
      have : ‹usize› ≤ 4 := by simpa [fieldSize] using hle_r
      simp only [fieldSize]
      omega
    have hchk :
      ‹Arr UInt8 packedMax›.toList.take fieldSize =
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
    have hno_mid := Io.StdioLoop.noExit_append3 hno_pre hpe0.1 hpe_r.1
    have hres :=
      lz4dTraceOk_of_exit (status := exitOk) hno_mid
        (by simpa [List.append_assoc, finish.Post, exitOk] using hfin_p) (Or.inl rfl) ?_
    · simpa [List.append_assoc] using hres
    · intro _
      have hdec_blocks := decodeBlocks_trailer hdb_pre hchk
      have hhb : Spec.headerBytes.length = headerSize := by decide
      simp [Io.StdioEvent.inputBytes_append, Io.StdioEvent.outputBytes_append, hin_pre, hpe0.2.2,
        hpe_r.2.2, hfin_p.2.2, hpe0.2.1, hpe_r.2.1, hfin_p.2.1, List.append_assoc, Spec.decodeFrame,
        List.take_left' hhb, List.drop_left' hhb, hhb, hdec_blocks]

private abbrev decompressTrailerSpec : RootCallSpec PUnit :=
  ⟨"_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressTrailer",
    decompressTrailer.sig, rfl, decompressTrailer.Pre, decompressTrailer.Post⟩

private theorem lz4dTraceOk_malformed {pre ev evFin : List Event} (hno_pre : NoExit pre)
    (hno_ev : NoExit ev) (hfin : ExitEventsStatus exitMalformed evFin [] []) :
    Lz4dTraceOk ((pre ++ ev) ++ evFin) :=
  lz4dTraceOk_of_exit (Io.StdioLoop.noExit_append2 hno_pre hno_ev) hfin (Or.inr (Or.inl rfl))
    (fun h => absurd h (by decide))

/-- Bundled evidence for one successful block-decompression step of `decompressBlock`.
This is a mix of data and proof-only evidence. -/
private structure Lz4dBlockStep where
  /-- CRC accumulator before the block -/
  crc : UInt64
  /-- CRC accumulator after the block -/
  crc' : UInt64
  /-- prior trace -/
  pre : List Event
  /-- events from reading the 4-byte block length -/
  evF : List Event
  /-- events from reading the compressed block -/
  evP : List Event
  /-- events from emitting the decompressed block -/
  evE : List Event
  /-- compressed block buffer -/
  packed : Arr UInt8 packedMax
  /-- decompressed block buffer -/
  raw : Arr UInt8 blockMax
  /-- compressed block length -/
  size : UInt64
  /-- decompressed block length -/
  outLen : usize
  /-- running invariant before the step -/
  hrun : Lz4dRunning crc pre
  /-- `evF` read `Spec.le32 size.toNat` -/
  hpeF : PureEvents evF [] (Spec.le32 size.toNat)
  /-- `evP` read the compressed bytes -/
  hpeP : PureEvents evP [] (packed.toList.take size.toNat)
  /-- `evE` emitted the decompressed bytes -/
  hpeE : PureEvents evE (raw.toList.take outLen) []
  /-- compressed block is non-empty -/
  hsz_pos : 0 < size.toNat
  /-- compressed block fits in `packedMax` -/
  hsz_le : size.toNat ≤ packedMax
  /-- `Spec.decompress` produces the decompressed bytes -/
  hdec : Spec.decompress (packed.toList.take size.toNat) blockMax = some (raw.toList.take outLen)
  /-- updated CRC accumulator matches `crcFold` -/
  hcrc' : crc'.toNat = (crcFold crc (raw.toList.take outLen)).toNat

private theorem lz4dRunning_block_step (st : Lz4dBlockStep) :
    Lz4dRunning st.crc' (st.pre ++ st.evF ++ st.evP ++ st.evE) := by
  have hno_pre := st.hrun.1
  obtain ⟨compBlocks, hin_pre, hrest⟩ := st.hrun.2
  have hdb_pre := hrest.1
  have hcrc_pre := hrest.2
  have hsz_pos := st.hsz_pos
  have hsz_le := st.hsz_le
  have htake_pos : 0 < (st.packed.toList.take st.size.toNat).length := by
    simp [packedMax]
    omega
  have htake_le : (st.packed.toList.take st.size.toNat).length ≤ packedMax := by
    simp [packedMax]
    omega
  have hdb' := decodeBlocks_append_block hdb_pre htake_pos htake_le st.hdec
  rw [List.length_take, Vector.length_toList,
    Nat.min_eq_left (by simpa [packedMax] using hsz_le)] at hdb'
  have hno_all : NoExit (st.pre ++ st.evF ++ st.evP ++ st.evE) :=
    Io.StdioLoop.noExit_append2 (Io.StdioLoop.noExit_append3 hno_pre st.hpeF.1 st.hpeP.1) st.hpeE.1
  refine
    ⟨hno_all, compBlocks ++ (Spec.le32 st.size.toNat ++ st.packed.toList.take st.size.toNat), ?_,
      fun tail => ?_, ?_⟩
  · simp only [Io.StdioEvent.inputBytes_append, hin_pre, st.hpeF.2.2, st.hpeP.2.2, st.hpeE.2.2,
      List.append_nil, List.append_assoc]
  · simpa [Io.StdioEvent.outputBytes_append, st.hpeF.2.1, st.hpeP.2.1, st.hpeE.2.1,
      List.append_assoc] using hdb' tail
  · simp only [Io.StdioEvent.outputBytes_append, st.hpeF.2.1, st.hpeP.2.1, st.hpeE.2.1,
      List.append_nil]
    rw [Spec.crcFold_append, ← hcrc_pre]
    exact
      UInt64.toNat_inj.mp
        (by simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)] using st.hcrc')

set_option mp.autoProve false in
private mp def decompressBlock (r : &mut Lz4Root) requires ¬r.done = true ensures
  ∀ pre, Lz4dRunning r.crc pre → Lz4dStateOk r'.model (pre ++ events) : Unit := do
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
          emitSlice (&r.raw[0...<outLen])

mp prove decompressBlock by
  intro ctx hm w
  have hreadF :=
    readField_core_triple ctx
      (hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readField"
        readField.coreSpec (by simp [decompressBlock.specs]))
  have hreadP :=
    readPacked_core_triple ctx
      (hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.readPacked"
        readPacked.coreSpec (by simp [decompressBlock.specs]))
  have htr :=
    rootFn_core_triple decompressTrailerSpec ctx
      (hm decompressTrailerSpec.fnName decompressTrailer.coreSpec (by simp [decompressBlock.specs]))
  dsimp only [decompressTrailerSpec] at htr
  have hemit :=
    emitSlice_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.emitSlice" emitSlice.coreSpec
        (by simp [decompressBlock.specs]))
  have hfin :=
    finish_core_triple ctx (hspec :=
      hm "_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.finish" finish.coreSpec
        (by simp [decompressBlock.specs]))
  have hjoin := @Millipede.Guard.bindJoin_world_tracks _ ctx.width
  have hlen := fun (field : Arr UInt8 headerSize) =>
    Millipede.Effect.triple_weaken (tryBlockLength.spec field) (fun (_ : True) => trivial)
      (fun _ h => h)
  have hunp :=
    fun (packed : Arr UInt8 packedMax) (size : UInt64) (raw : Arr UInt8 blockMax) (crc : UInt64) =>
    Millipede.Effect.triple_weaken (tryUnpackBlock.spec packed size raw crc)
      (fun (_ : True) => trivial) (fun _ h => h)
  mp_vcgen [hreadF, hreadP, htr, hemit, hfin, Spec.bind_ite, hjoin, hlen, hunp]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  all_goals
    try
      simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds,
        List.self_eq_append_right, exists_eq, and_self, and_true]
  all_goals try (simp only [fieldSize, headerSize]; constructor <;> decide)
  all_goals try simp [finish.Pre]
  all_goals try exact h_pre
  all_goals try exact Bool.eq_false_iff.mpr h_pre
  all_goals
    try (
        simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, sizeMax_eq] at *
        first
        | (constructor <;> omega)
        | omega)
  all_goals
    try (
        subst_vars
        refine
          ⟨_, by
            (try simp only [List.append_assoc]); rfl, fun pre hrun => ?_⟩
        have hfin_p := ‹finish.Post 1 _ _ _ _›
        simp only [Lz4dStateOk, Lz4Root.model, ↓reduceIte]
        first
        | ( have hread_p := ‹readField.Post _ _ _ _ _ _ _›
            have hreadp_p := ‹readPacked.Post _ _ _ _ _ _ _›
            simpa [List.append_assoc] using
              lz4dTraceOk_malformed hrun.1 (Io.StdioLoop.noExit_append2 hread_p.2.1 hreadp_p.2.1)
                (by simpa [List.append_assoc, finish.Post, exitMalformed] using hfin_p))
        | ( have hread_p := ‹readField.Post _ _ _ _ _ _ _›
            simpa [List.append_assoc] using
              lz4dTraceOk_malformed hrun.1 hread_p.2.1
                (by simpa [List.append_assoc, finish.Post, exitMalformed] using hfin_p)))
  case post.else.then =>
    subst_vars
    refine
      ⟨_, by
        (try simp only [List.append_assoc]); rfl, fun pre hrun => ?_⟩
    have hread_p := ‹readField.Post _ _ _ _ _ _ _›
    have htr_p := ‹decompressTrailer.Post _ _ _ _ _ _›
    obtain ⟨hdone_t, hok_t⟩ := htr_p
    simp only [Lz4dStateOk, Lz4Root.model, hdone_t, ↓reduceIte]
    have hgot :=
      Nat.le_antisymm hread_p.1
        (Nat.not_lt.mp (by simpa [fieldSize] using ‹¬decide (_ < 4) = true›))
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
    refine
      ⟨_, by
        (try simp only [List.append_assoc]); rfl, fun pre hrun => ?_⟩
    have hread_p := ‹readField.Post _ _ _ _ _ _ _›
    have hreadp_p := ‹readPacked.Post _ _ _ _ _ _ _›
    have hemit_p := ‹emitSlice.Post _ _ _ _ _›
    have hdone_f : ‹Lz4Root›.done = false := Bool.eq_false_iff.mpr h_pre
    simp only [Lz4dStateOk, Lz4Root.model, hdone_f, Bool.false_eq_true, ↓reduceIte]
    have hgotF :=
      Nat.le_antisymm hread_p.1
        (Nat.not_lt.mp (by simpa [fieldSize] using ‹¬decide (_ < 4) = true›))
    have hnot_sz := ‹¬decide ((66064 : UInt64) < _) = true›
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hnot_sz
    have hle_sz := Nat.not_lt.mp hnot_sz
    have hne0_sz := ‹¬(_ == (0 : UInt64)) = true›
    simp only [beq_iff_eq] at hne0_sz
    have hpos_sz := Nat.pos_of_ne_zero (fun h => hne0_sz (UInt64.toNat_inj.mp h))
    have hgotB :=
      Nat.le_antisymm hreadp_p.1
        (Nat.not_lt.mp (by simpa using ‹¬decide (_ < UInt64.toNat _) = true›))
    have hnot_out := ‹¬decide (65536 < _) = true›
    simp only [decide_eq_true_eq] at hnot_out
    have hout_le : _ ≤ 65536 := Nat.not_lt.mp hnot_out
    obtain ⟨_, hdec, hcrc'⟩ := (‹tryUnpackBlock.Post _ _ _ _ _ _ _›).1 hout_le
    have hhdr_eq :=
      (Spec.eq_le32_of_decodeLE (by simp [fieldSize]) (Nat.lt_of_le_of_lt hle_sz (by decide))).mp
        (‹tryBlockLength.Post _ _›).1.symm
    have hpeF := hread_p.2
    rw [hgotF, hhdr_eq] at hpeF
    have hpeP := hreadp_p.2
    rw [hgotB] at hpeP
    simp only [emitSlice.Post] at hemit_p
    rw [slice_toList_eq_take ‹if 0 = 0 ∧ _ - 0 = 65536 then _ else _›] at hemit_p
    simpa [List.append_assoc] using
      lz4dRunning_block_step
        ⟨_, _, pre, _, _, _, _, _, _, _, hrun, hpeF, hpeP, hemit_p, hpos_sz, hle_sz, hdec, by
          simpa [UInt64.ofNat_toNat] using hcrc'⟩

private abbrev decompressBlockSpec : RootCallSpec PUnit :=
  ⟨"_private.Millipede.Examples.Lz4.Lz4.0.Millipede.Examples.Lz4.decompressBlock",
    decompressBlock.sig, rfl, decompressBlock.Pre, decompressBlock.Post⟩

set_option mp.autoProve false in
public mp def decompressStep (r : &mut Lz4Root) ensures
  Lz4dStateOk r.model trace → Lz4dStateOk r'.model (trace ++ events) : Unit := do
  if !r.done then
    decompressBlock (&mut r)

mp prove decompressStep by
  intro ctx hm w
  have hblk :=
    rootFn_core_triple decompressBlockSpec ctx
      (hm decompressBlockSpec.fnName decompressBlock.coreSpec (by simp [decompressStep.specs]))
  dsimp only [decompressBlockSpec] at hblk
  mp_vcgen [hblk]
  all_goals try exact trivial
  all_goals try mp_split_hyps
  · exact Bool.eq_false_iff.mp (by simpa using ‹(!r.done) = true›)
  · subst_vars
    refine ⟨_, rfl, fun hpre => ?_⟩
    have hnot : ¬r.done = true := Bool.eq_false_iff.mp (by simpa using ‹(!r.done) = true›)
    dsimp only [Lz4dStateOk, Lz4Root.model] at hpre
    rw [ite_eq_right hnot] at hpre
    exact ‹decompressBlock.Post r PUnit.unit _ w _ ctx.width› w hpre
  · exact ⟨[], by simp, fun h => by simpa using h⟩

mp program lz4d units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Crc32, Millipede.Examples.Lz4.Lz4Decode, Millipede.Examples.Lz4.Lz4Encode,
  Millipede.Examples.Lz4.Lz4Frame](root : Lz4Root) init decompressInit step decompressStep trace
  (fun r t => Lz4dStateOk r.model t) invariant fun _ => True

/-- The `lz4d` trace invariant obligations. -/
public theorem lz4d_traceObligations : lz4d.TraceObligations where
  establishes _root _w _ev _pre _good _post h := h
  preserves _r _r' _w _ev _width inv _pre _good post := post inv
  enables _r _w _inv := trivial

/-- Bundled trace-refinement witness for `lz4d`. -/
public def lz4dRefinement : Io.ReactorRefinement Lz4Root lz4d Lz4dTraceOk where
  init := ⟨decompressInit.Pre, decompressInit.Post⟩
  step := ⟨decompressStep.Pre, decompressStep.Post⟩
  assumed := lz4d.Assumed
  inv := lz4d.TraceInvariant
  traces := lz4d_traceObligations
  gives :=
    ⟨lz4dTraceOk_prefixClosed, lz4dTraceOk_nil, fun _ _ h => by
      dsimp only [lz4d.TraceInvariant] at h
      unfold Lz4dStateOk at h
      split at h
      · exact h
      · exact lz4dTraceOk_of_running h⟩

/-- Where the headline theorem holds of `lz4d`, every prefix of the compiled program's trace
satisfies `Lz4dTraceOk`. -/
public theorem lz4d_decodes (h : Io.ReactorHeadline lz4dRefinement) :
    ∀ trace, h.machine.PrefixTraces h.start trace → Lz4dTraceOk trace :=
  Io.Reactor.prefixInvariantOf h

end Millipede.Examples.Lz4

mp unit
