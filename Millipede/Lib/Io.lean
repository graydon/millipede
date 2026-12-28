module

public import Millipede.Lib.Sys
public import Millipede.Link.Traces

/-!
# Buffered reading and writing

Helpers over the bulk system calls of `Millipede.Lib.Sys`, which a program imports to read and
write a descriptor a block at a time. `writeAll` writes every byte of a slice, calling `write`
again for what a short write leaves, and `readBlock` reads one block of at most 4096 bytes.

`Input` and `Output` buffer a descriptor for a reader or writer of single bytes, such as a
decompressor. Each holds the descriptor and its counts, and its 4096 bytes are an array the caller
keeps beside it, because a slice is taken of an array, not of a field reached through a
reference. Its counts are words rather than sizes, so that an `Input` or `Output` fits in every
call that passes it. `getByte` gives the next byte of an `Input`, or 256 at the end of the input or after an
error, which it records in `failed`. `putByte` appends a byte to an `Output` and writes the block
out when it is full, and `flush` writes out what it holds; a failed write is recorded in
`failed`, and the bytes after it are dropped.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Lib.Io

open Millipede.Lib.Sys

/-- Linux `read` system call number (`0`). -/
public abbrev sysReadNr : Nat :=
  0

/-- Linux `write` system call number (`1`). -/
public abbrev sysWriteNr : Nat :=
  1

/-- Linux `exit` system call number (`60`). -/
public abbrev sysExitNr : Nat :=
  60

/- Validate a raw read or receive count `r` against buffer capacity `cap`. -/
public mp def readCount (r : Int64) (cap : usize)
    ensures (∀ n, result = ok n → n ≤ cap) ∧ (result = ok 0 → r = 0) :
    Result Int64 usize := do
  if r < 0 then
    return err r
  if r > cap.toInt64 then
    return err errIo
  return ok r.toUsize

/- Write at most `data.len` bytes from `data` once, returning the count written or a negated errno. -/
public mp def writeOnce (fd : UInt64) (data : &[UInt8])
    ensures (∀ n, result = ok n → n ≤ data.len) ∧
      Trace.Always (Trace.Calls (.syscall sysWriteNr)) events ∧
      ∃ e, events = [e] ∧ e.call.name = .syscall sysWriteNr ∧ e.call.bytesIn = data.toList :
    Result Int64 usize := do
  let r := fdWrite fd data
  if r < 0 then
    return err r
  if r > data.len.toInt64 then
    return err errIo
  return ok r.toUsize

/- One write of the bytes of `data` from `off`: the offset past the bytes written, which is `off`
when nothing was written. -/
public mp def writeSome (fd : UInt64) (data : &[UInt8]) (off : usize)
    ensures result ≤ data.len ∧ Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : usize := do
  if off ≥ data.len then
    return data.len
  let r := fdWrite fd (&data[off...<data.len])
  if r ≤ 0 || r > (data.len - off).toInt64 then
    return off
  return off + r.toUsize

/- Write every byte of `data` to `fd`, calling `write` again for short writes and returning `ok ()`
or a negated errno. -/
public mp def tryWriteAll (fd : UInt64) (data : &[UInt8])
    ensures Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Int64 Unit := do
  let mut off : usize := 0
  let mut errCode : Int64 := 0
  for _ in data invariant _ _ => off' ≤ data.len ∧ Trace.Always (Trace.Calls (.syscall sysWriteNr)) events do
    if errCode == 0 && off < data.len then
      let r := writeOnce fd (&data[off...<data.len])
      match r with
      | ok n =>
        if n == 0 then
          errCode := errIo
        else
          off := off + n
      | err e =>
        errCode := e
  if errCode != 0 then
    return err errCode
  if off == data.len then
    return ok ()
  return err errIo

/- Whether every byte of `data` is written to `fd`. A write that writes nothing ends the loop. -/
public mp def writeAll (fd : UInt64) (data : &[UInt8])
    ensures Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Bool := do
  let mut off : usize := 0
  let mut ok := true
  for _ in data invariant _ _ => off' ≤ data.len ∧ Trace.Always (Trace.Calls (.syscall sysWriteNr)) events do
    if ok && off < data.len then
      let next := writeSome fd data off
      if next == off then
        ok := false
      off := next
  return ok && off == data.len

/- One read of at most 4096 bytes from `fd` into the front of `buf`: the number of bytes read, 0 at
the end of the input or on an error. -/
public mp def readBlock (fd : UInt64) (buf : &mut Arr UInt8 4096)
    ensures result ≤ 4096 ∧ Trace.Always (Trace.Calls (.syscall sysReadNr)) events : usize := do
  let r := fdRead fd (&mut buf[0...<4096])
  if r < 0 || r > 4096 then
    return 0
  return r.toUsize

/-- A descriptor read through a buffer of 4096 bytes, of which `len` are read and `pos` given out.
This is data. -/
public structure Input where
  /-- the descriptor -/
  fd : UInt64
  /-- the bytes of the buffer given out -/
  pos : UInt64
  /-- the bytes of the buffer read -/
  len : UInt64
  /-- whether the input has ended -/
  ended : Bool
  /-- whether a read failed -/
  failed : Bool
  deriving Data

/-- A descriptor written through a buffer of 4096 bytes, of which `len` are waiting. This is data. -/
public structure Output where
  /-- the descriptor -/
  fd : UInt64
  /-- the bytes of the buffer waiting to be written -/
  len : UInt64
  /-- whether a write failed -/
  failed : Bool
  deriving Data

/- An `Input` of `fd` with nothing read. -/
public mp def Input.start (inp : &mut Input) (fd : UInt64)
    ensures inp'.fd.toNat = fd ∧ inp'.pos.toNat = 0 ∧ inp'.len.toNat = 0 ∧
      inp'.ended = false ∧ inp'.failed = false :
    Unit := do
  inp.fd := fd
  inp.pos := 0
  inp.len := 0
  inp.ended := false
  inp.failed := false

/- The next byte of `inp`, whose buffer is `buf`, or 256 at the end of the input. -/
public mp def getByte (inp : &mut Input) (buf : &mut Arr UInt8 4096)
    ensures result ≤ 256 ∧ Trace.Always (Trace.Calls (.syscall sysReadNr)) events : UInt64 := do
  if inp.pos < inp.len && inp.len ≤ 4096 then
    let b := buf[inp.pos.toUsize]
    inp.pos := inp.pos + 1
    return b.toUInt64
  if inp.ended then
    return 256
  let r := fdRead inp.fd (&mut buf[0...<4096])
  if r ≤ 0 || r > 4096 then
    inp.ended := true
    inp.failed := r != 0
    inp.pos := 0
    inp.len := 0
    return 256
  inp.pos := 1
  inp.len := r.toUInt64
  return buf[0].toUInt64

/- An `Output` of `fd` with nothing waiting. -/
public mp def Output.start (out : &mut Output) (fd : UInt64)
    ensures out'.fd.toNat = fd ∧ out'.len.toNat = 0 ∧ out'.failed = false : Unit := do
  out.fd := fd
  out.len := 0
  out.failed := false

/- Write out the bytes waiting in `out`, whose buffer is `buf`: whether every write so far
succeeded. -/
public mp def flush (out : &mut Output) (buf : &mut Arr UInt8 4096)
    ensures out'.len.toNat = 0 ∧ Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Bool := do
  let n : usize := if out.len > 4096 then 4096 else out.len.toUsize
  out.len := 0
  if out.failed || n == 0 then
    return !out.failed
  let ok := writeAll out.fd (&buf[0...<n])
  out.failed := !ok
  return !out.failed

/- Append `b` to `out`, whose buffer is `buf`, writing the buffer out first when it is full. -/
public mp def putByte (out : &mut Output) (buf : &mut Arr UInt8 4096) (b : UInt8)
    ensures Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Unit := do
  if out.len < 4096 then
    buf[out.len.toUsize] := b
    out.len := out.len + 1
  else
    let _ := flush (&mut out) (&mut buf)
    buf[0] := b
    out.len := 1

/-! ## Typed stdio trace events and reactor trace bridge -/

/-- A typed standard I/O or exit event projected from a raw extern `Event`. -/
public inductive StdioEvent where
  /-- A byte read from `fd`, or `none` on end of input or error. -/
  | readByte (fd : UInt64) (res : Option UInt8)
  /-- A single byte written to `fd`. -/
  | writeByte (fd : UInt64) (b : UInt8)
  /-- A buffer flush on `fd`. -/
  | flush (fd : UInt64)
  /-- Process termination via `exit` with `status`. -/
  | exit (status : UInt64)
  deriving @[expose] DecidableEq, Repr

/-- Project a raw extern `Event` into `StdioEvent` when it is `mp_getbyte`, `mp_putbyte`,
`mp_flush`, or `syscall 60` (`exit`). -/
@[expose]
public def StdioEvent.ofEvent (e : Event) : Option StdioEvent :=
  let decodeU64 : List Nat → Option UInt64
    | [w] => some (UInt64.ofNat w)
    | [lo, hi] => some (UInt64.ofNat (lo + hi * 2 ^ 32))
    | _ => none
  let decodeU64Pair : List Nat → Option (UInt64 × UInt64)
    | [a, b] => some (UInt64.ofNat a, UInt64.ofNat b)
    | [aLo, aHi, bLo, bHi] =>
      some (UInt64.ofNat (aLo + aHi * 2 ^ 32), UInt64.ofNat (bLo + bHi * 2 ^ 32))
    | _ => none
  match e.call.name with
  | .cfn "mp_getbyte" =>
    (decodeU64 e.call.args).map fun fd =>
      let res :=
        if e.answer.result % 2 ^ 64 < 256 then some (e.answer.result % 2 ^ 64).toUInt8
        else none
      .readByte fd res
  | .cfn "mp_putbyte" =>
    (decodeU64Pair e.call.args).map fun (fd, b) => .writeByte fd b.toUInt8
  | .cfn "mp_flush" => (decodeU64 e.call.args).map .flush
  | .syscall n => if n == sysExitNr then (decodeU64 e.call.args).map .exit else none
  | _ => none

/-- The byte read by a single `Event`, if `StdioEvent.ofEvent` projects it to `readByte _ (some b)`. -/
@[expose]
public def StdioEvent.readByteOf (e : Event) : List UInt8 :=
  match StdioEvent.ofEvent e with
  | some (.readByte _ (some b)) => [b]
  | _ => []

/-- The byte written by a single `Event`, if `StdioEvent.ofEvent` projects it to `writeByte _ b`. -/
@[expose]
public def StdioEvent.writeByteOf (e : Event) : List UInt8 :=
  match StdioEvent.ofEvent e with
  | some (.writeByte _ b) => [b]
  | _ => []

/-- All bytes read via `StdioEvent.readByte` along `trace` before end of input. -/
@[expose]
public def StdioEvent.inputBytes (trace : List Event) : List UInt8 :=
  trace.flatMap StdioEvent.readByteOf

/-- All bytes written via `StdioEvent.writeByte` along `trace`. -/
@[expose]
public def StdioEvent.outputBytes (trace : List Event) : List UInt8 :=
  trace.flatMap StdioEvent.writeByteOf

@[simp]
public theorem StdioEvent.inputBytes_nil : StdioEvent.inputBytes [] = [] :=
  rfl

@[simp]
public theorem StdioEvent.inputBytes_cons (e : Event) (t : List Event) :
    StdioEvent.inputBytes (e :: t) = StdioEvent.readByteOf e ++ StdioEvent.inputBytes t :=
  rfl

@[simp]
public theorem StdioEvent.inputBytes_append (a b : List Event) :
    StdioEvent.inputBytes (a ++ b) = StdioEvent.inputBytes a ++ StdioEvent.inputBytes b := by
  simp [StdioEvent.inputBytes]

@[simp]
public theorem StdioEvent.outputBytes_nil : StdioEvent.outputBytes [] = [] :=
  rfl

@[simp]
public theorem StdioEvent.outputBytes_cons (e : Event) (t : List Event) :
    StdioEvent.outputBytes (e :: t) = StdioEvent.writeByteOf e ++ StdioEvent.outputBytes t :=
  rfl

@[simp]
public theorem StdioEvent.outputBytes_append (a b : List Event) :
    StdioEvent.outputBytes (a ++ b) = StdioEvent.outputBytes a ++ StdioEvent.outputBytes b := by
  simp [StdioEvent.outputBytes]

/-- A `mp_getbyte` event with a 1-word or 2-word `fd` projects to `StdioEvent.readByte`. -/
public theorem StdioEvent.ofEvent_getByte {e : Event} {fd : UInt64}
    (hname : e.call.name = .cfn "mp_getbyte")
    (hargs : e.call.args = [fd.toNat] ∨ e.call.args = [fd.toNat, 0]) :
    StdioEvent.ofEvent e =
      some (.readByte fd
        (if e.answer.result % 2 ^ 64 < 256 then some (e.answer.result % 2 ^ 64).toUInt8
        else none)) := by
  rcases hargs with h | h <;>
    simp [StdioEvent.ofEvent, hname, h, UInt64.ofNat_toNat]

/-- A `mp_putbyte` event with 64-bit or 32-bit `(fd, b)` arguments projects to
`StdioEvent.writeByte`. -/
public theorem StdioEvent.ofEvent_putByte {e : Event} {fd : UInt64} {b : UInt8}
    (hname : e.call.name = .cfn "mp_putbyte")
    (hargs : e.call.args = [fd.toNat, b.toNat] ∨ e.call.args = [fd.toNat, 0, b.toNat, 0]) :
    StdioEvent.ofEvent e = some (.writeByte fd b) := by
  rcases hargs with h | h <;>
    simp [StdioEvent.ofEvent, hname, h, UInt64.ofNat_toNat]

/-- A `mp_flush` event with a 1-word or 2-word `fd` projects to `StdioEvent.flush`. -/
public theorem StdioEvent.ofEvent_flush {e : Event} {fd : UInt64}
    (hname : e.call.name = .cfn "mp_flush")
    (hargs : e.call.args = [fd.toNat] ∨ e.call.args = [fd.toNat, 0]) :
    StdioEvent.ofEvent e = some (.flush fd) := by
  rcases hargs with h | h <;>
    simp [StdioEvent.ofEvent, hname, h, UInt64.ofNat_toNat]

/-- An `exit` (`syscall 60`) event with a 1-word or 2-word `status` projects to
`StdioEvent.exit`. -/
public theorem StdioEvent.ofEvent_exit {e : Event} {status : UInt64}
    (hname : e.call.name = .syscall sysExitNr)
    (hargs : e.call.args = [status.toNat] ∨ e.call.args = [status.toNat, 0]) :
    StdioEvent.ofEvent e = some (.exit status) := by
  rcases hargs with h | h <;>
    simp [StdioEvent.ofEvent, hname, h, UInt64.ofNat_toNat]

/-- No event of `trace` calls the exit syscall. -/
@[expose]
public def NoExit (trace : List Event) : Prop :=
  Trace.Always (fun e => e.call.name ≠ .syscall sysExitNr) trace

@[simp]
public theorem noExit_nil : NoExit [] := by simp [NoExit]

@[simp]
public theorem noExit_cons {e : Event} {t : List Event} :
    NoExit (e :: t) ↔ e.call.name ≠ .syscall sysExitNr ∧ NoExit t := by simp [NoExit]

@[simp]
public theorem noExit_append {a b : List Event} : NoExit (a ++ b) ↔ NoExit a ∧ NoExit b := by
  simp [NoExit]

/-- `events` makes no exit call, writes `w` via `StdioEvent.outputBytes`, and reads `r` via
`StdioEvent.inputBytes`. -/
@[expose]
public def PureEvents (events : List Event) (w r : List UInt8) : Prop :=
  NoExit events ∧ StdioEvent.outputBytes events = w ∧ StdioEvent.inputBytes events = r

public theorem pureEvents_nil : PureEvents [] [] [] := ⟨noExit_nil, rfl, rfl⟩

public theorem pureEvents_append {a b : List Event} {wa wb ra rb : List UInt8}
    (ha : PureEvents a wa ra) (hb : PureEvents b wb rb) :
    PureEvents (a ++ b) (wa ++ wb) (ra ++ rb) :=
  ⟨noExit_append.mpr ⟨ha.1, hb.1⟩, by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩

public theorem pureEvents_putByte {e : Event} {b : UInt8}
    (hname : e.call.name = .cfn "mp_putbyte")
    (hargs : e.call.args = [1, b.toNat] ∨ e.call.args = [1, 0, b.toNat, 0]) :
    PureEvents [e] [b] [] := by
  have he : StdioEvent.ofEvent e = some (.writeByte 1 b) :=
    StdioEvent.ofEvent_putByte hname (by simpa using hargs)
  refine ⟨by simp [NoExit, hname], ?_, ?_⟩
  · simp [StdioEvent.outputBytes, StdioEvent.writeByteOf, he]
  · simp [StdioEvent.inputBytes, StdioEvent.readByteOf, he]

public theorem pureEvents_getByte_byte {e : Event}
    (hname : e.call.name = .cfn "mp_getbyte")
    (hargs : e.call.args = [0] ∨ e.call.args = [0, 0])
    (hlt : e.answer.result % 2 ^ 64 < 256) :
    PureEvents [e] [] [(e.answer.result % 2 ^ 64).toUInt8] := by
  have he : StdioEvent.ofEvent e =
      some (.readByte 0 (some (e.answer.result % 2 ^ 64).toUInt8)) := by
    have h := StdioEvent.ofEvent_getByte (fd := 0) hname hargs
    simpa [hlt] using h
  refine ⟨by simp [NoExit, hname], ?_, ?_⟩
  · simp [StdioEvent.outputBytes, StdioEvent.writeByteOf, he]
  · simp [StdioEvent.inputBytes, StdioEvent.readByteOf, he]

public theorem pureEvents_getByte_eof {e : Event}
    (hname : e.call.name = .cfn "mp_getbyte")
    (hargs : e.call.args = [0] ∨ e.call.args = [0, 0])
    (hnlt : ¬ e.answer.result % 2 ^ 64 < 256) :
    PureEvents [e] [] [] := by
  have he : StdioEvent.ofEvent e = some (.readByte 0 none) := by
    have h := StdioEvent.ofEvent_getByte (fd := 0) hname hargs
    simpa [hnlt] using h
  refine ⟨by simp [NoExit, hname], ?_, ?_⟩
  · simp [StdioEvent.outputBytes, StdioEvent.writeByteOf, he]
  · simp [StdioEvent.inputBytes, StdioEvent.readByteOf, he]

public theorem pureEvents_flush {e : Event} (hname : e.call.name = .cfn "mp_flush") :
    PureEvents [e] [] [] := by
  refine ⟨by simp [NoExit, hname], ?_, ?_⟩
  · simp [StdioEvent.outputBytes, StdioEvent.writeByteOf, StdioEvent.ofEvent, hname]
  · simp [StdioEvent.inputBytes, StdioEvent.readByteOf, StdioEvent.ofEvent, hname]

/-- `events` ends with an exit call, writes `w` via `StdioEvent.outputBytes`, and reads `r` via
`StdioEvent.inputBytes`. -/
@[expose]
public def ExitEvents (events : List Event) (w r : List UInt8) : Prop :=
  (∀ before e after, events = before ++ e :: after → e.call.name = .syscall sysExitNr →
    after = []) ∧
  Trace.Eventually (Trace.Calls (.syscall sysExitNr)) events ∧
  StdioEvent.outputBytes events = w ∧ StdioEvent.inputBytes events = r

public theorem exitEvents_finish {e₁ e₂ : Event}
    (h₁ : e₁.call.name = .cfn "mp_flush") (h₂ : e₂.call.name = .syscall sysExitNr) :
    ExitEvents [e₁, e₂] [] [] := by
  refine ⟨?_, ⟨e₂, by simp, h₂⟩, ?_, ?_⟩
  · intro before e after h heq
    cases before with
    | nil => cases h; simp [h₁] at heq
    | cons x before' =>
      cases before' with
      | nil => cases h; rfl
      | cons y before'' => simp at h
  · simp [StdioEvent.outputBytes, StdioEvent.writeByteOf, StdioEvent.ofEvent, h₁, h₂]
  · simp [StdioEvent.inputBytes, StdioEvent.readByteOf, StdioEvent.ofEvent, h₁, h₂]

public theorem exitEvents_append_left {a b : List Event} {w₁ w₂ r₁ r₂ : List UInt8}
    (ha : PureEvents a w₁ r₁) (hb : ExitEvents b w₂ r₂) :
    ExitEvents (a ++ b) (w₁ ++ w₂) (r₁ ++ r₂) := by
  refine ⟨?_, ?_, by simp [ha.2.1, hb.2.2.1], by simp [ha.2.2, hb.2.2.2]⟩
  · intro before e after heq hex
    rcases List.append_eq_append_iff.mp heq with ⟨s, -, hbeq⟩ | ⟨s, haeq, hbeq⟩
    · exact hb.1 s e after hbeq hex
    · cases s with
      | nil =>
        simp only [List.nil_append] at hbeq
        exact hb.1 [] e after hbeq.symm hex
      | cons y s' =>
        simp only [List.cons_append, List.cons.injEq] at hbeq
        have hmem : e ∈ a := by rw [haeq, hbeq.1]; simp
        exact absurd hex (ha.1 e hmem)
  · obtain ⟨e, he, hex⟩ := hb.2.1
    exact ⟨e, List.mem_append_right a he, hex⟩

/-- `events` ends with an `exit status` syscall, writes `w`, and reads `r`. -/
@[expose]
public def ExitEventsStatus (status : UInt64) (events : List Event) (w r : List UInt8) : Prop :=
  (∀ before e after, events = before ++ e :: after → e.call.name = .syscall sysExitNr →
    after = []) ∧
  (∃ e ∈ events, e.call.name = .syscall sysExitNr ∧ StdioEvent.ofEvent e = some (.exit status)) ∧
  StdioEvent.outputBytes events = w ∧ StdioEvent.inputBytes events = r

public theorem exitEvents_of_status {status : UInt64} {events : List Event} {w r : List UInt8}
    (h : ExitEventsStatus status events w r) : ExitEvents events w r :=
  ⟨h.1, let ⟨e, he, hname, _⟩ := h.2.1; ⟨e, he, hname⟩, h.2.2⟩

public theorem exitEventsStatus_finish {status : UInt64} {e₁ e₂ : Event}
    (h₁ : e₁.call.name = .cfn "mp_flush")
    (h₂ : e₂.call.name = .syscall sysExitNr)
    (ha₂ : e₂.call.args = [status.toNat] ∨ e₂.call.args = [status.toNat, 0]) :
    ExitEventsStatus status [e₁, e₂] [] [] := by
  have he₂ := StdioEvent.ofEvent_exit h₂ ha₂
  have h1w : StdioEvent.writeByteOf e₁ = [] := by
    simp [StdioEvent.writeByteOf, StdioEvent.ofEvent, h₁]
  have h1r : StdioEvent.readByteOf e₁ = [] := by
    simp [StdioEvent.readByteOf, StdioEvent.ofEvent, h₁]
  refine ⟨?_, ⟨e₂, by simp, h₂, he₂⟩, ?_, ?_⟩
  · intro before e after h heq
    cases before with
    | nil => cases h; simp [h₁] at heq
    | cons x before' =>
      cases before' with
      | nil => cases h; rfl
      | cons y before'' => simp at h
  · simp only [StdioEvent.outputBytes, List.flatMap_cons, List.flatMap_nil, h1w,
      List.nil_append, List.append_nil]
    simp [StdioEvent.writeByteOf, he₂]
  · simp only [StdioEvent.inputBytes, List.flatMap_cons, List.flatMap_nil, h1r,
      List.nil_append, List.append_nil]
    simp [StdioEvent.readByteOf, he₂]

public theorem exitEventsStatus_append_left {status : UInt64} {a b : List Event}
    {w₁ w₂ r₁ r₂ : List UInt8}
    (ha : PureEvents a w₁ r₁) (hb : ExitEventsStatus status b w₂ r₂) :
    ExitEventsStatus status (a ++ b) (w₁ ++ w₂) (r₁ ++ r₂) := by
  refine ⟨?_, ?_, by simp [ha.2.1, hb.2.2.1], by simp [ha.2.2, hb.2.2.2]⟩
  · intro before e after heq hex
    rcases List.append_eq_append_iff.mp heq with ⟨s, -, hbeq⟩ | ⟨s, haeq, hbeq⟩
    · exact hb.1 s e after hbeq hex
    · cases s with
      | nil =>
        simp only [List.nil_append] at hbeq
        exact hb.1 [] e after hbeq.symm hex
      | cons y s' =>
        simp only [List.cons_append, List.cons.injEq] at hbeq
        have hmem : e ∈ a := by rw [haeq, hbeq.1]; simp
        exact absurd hex (ha.1 e hmem)
  · obtain ⟨e, he, hname, hof⟩ := hb.2.1
    exact ⟨e, List.mem_append_right a he, hname, hof⟩

public theorem natBytes_8_small {n : Nat} (hn : n < 256) :
    Memory.natBytes n 8 = [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0] := by
  have h0 : Memory.natBytes 0 7 = [0, 0, 0, 0, 0, 0, 0] := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt hn, h0]

open Std.WP in
public theorem putByte_triple {sig : Core.Sig} (ctx : Core.Ctx)
    (hpar : sig.params = [.scalar .u64, .scalar .u64])
    (hres : sig.result = .scalar .u64) (fd b : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.externC "mp_putbyte") sig
        [Data.toVal fd, Data.toVal b] w fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (fd = 1 ∧ b.toNat < 256)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [])
      Lean.Order.bot := by
  apply Triple.intro
  rintro ⟨rfl, hb⟩
  have h1 : Memory.natBytes 1 8 = [1, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hbase := @Effect.extern_triple UInt64 ctx (.externC "mp_putbyte") sig
    [Data.toVal (1 : UInt64), Data.toVal b] w (fun x : UInt64 => (Data.toVal x, []))
    (.cfn "mp_putbyte") (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.cfn "mp_putbyte") sig
      [Data.toVal (1 : UInt64), Data.toVal b] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        hpar, hres, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, UInt64.toNat_one, h1, natBytes_8_small hb,
        Core.Layout.bytesToNat, Nat.mod_eq_of_lt hb,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        hpar, hres, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, pureEvents_putByte rfl ?_⟩
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [hpar, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, UInt64.toNat_one, h1, natBytes_8_small hb,
      Core.Layout.bytesToNat, Nat.mod_eq_of_lt hb, Millipede.toNat_lt_u64] at hparams
    subst hparams
    simp [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hb]
  · simp (disch := first | omega | decide) [hpar, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
      Millipede.toNat_lt_u64] at hparams
    subst hparams
    simp [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hb]

open Std.WP in
public theorem getByte_triple {sig : Core.Sig} (ctx : Core.Ctx)
    (hpar : sig.params = [.scalar .u64])
    (hres : sig.result = .scalar .u64) (fd : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.externC "mp_getbyte") sig [Data.toVal fd] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (fd = 0)
      (fun v => ∃ e, v.2 = w ++ [e] ∧
        ((v.1 < 256 ∧ PureEvents [e] [] [v.1.toUInt8]) ∨
         (v.1 ≥ 256 ∧ PureEvents [e] [] [])))
      Lean.Order.bot := by
  apply Triple.intro
  rintro rfl
  have h0 : Memory.natBytes 0 8 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hbase := @Effect.extern_triple UInt64 ctx (.externC "mp_getbyte") sig
    [Data.toVal (0 : UInt64)] w (fun x : UInt64 => (Data.toVal x, []))
    (.cfn "mp_getbyte") (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.cfn "mp_getbyte") sig [Data.toVal (0 : UInt64)] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        hpar, hres, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, h0, Core.Layout.bytesToNat,
        Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        hpar, hres, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, hvr, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, bytesIn, _, hparams, hworld, hres_eq⟩ := Effect.callExtern_answered hr
  let e : Event := {
    call := {
      name := .cfn "mp_getbyte"
      args := params.flatMap (fun x => x.words)
      bytesIn := bytesIn
    }
    answer := ctx.oracle w {
      name := .cfn "mp_getbyte"
      args := params.flatMap (fun x => x.words)
      bytesIn := bytesIn
    }
  }
  refine ⟨e, hw.trans hworld, ?_⟩
  have hargs :
      (params.flatMap fun x => x.words) = [0] ∨
      (params.flatMap fun x => x.words) = [0, 0] := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [hpar, Core.externParams,
        Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, h0, Core.Layout.bytesToNat] at hparams
      subst hparams
      exact Or.inr rfl
    · simp (disch := first | omega | decide) [hpar, Core.externParams,
        Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes] at hparams
      subst hparams
      exact Or.inl rfl
  have hr_eq : r.result = Data.toVal v.1 := (congrArg Prod.fst hvr).symm
  rw [hr_eq] at hres_eq
  have hxres_aux : ∀ (ans : ExternAnswer) (b : List UInt8),
      Core.externResult ctx.width sig.result ans b = some (Data.toVal v.1) →
      v.1.toNat = ans.result % 2 ^ 64 := by
    intro ans b hans
    rw [hres, Core.externResult_scalar (by decide)] at hans
    have h1 := Option.some.inj hans
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp only [Core.Scalar.size] at h1
      simpa [Data.toVal_u64, Core.Val.u64] using h1.symm
    · simp only [Core.Scalar.size] at h1
      simpa [Data.toVal_u64, Core.Val.u64] using h1.symm
  have hxres := hxres_aux _ _ hres_eq
  by_cases hlt : v.1 < 256
  · exact Or.inl ⟨hlt, by
      have hlt_nat : v.1.toNat < 256 := hlt
      have hpe := @pureEvents_getByte_byte e rfl hargs (by rw [← hxres]; exact hlt_nat)
      have hbyte : UInt8.ofNat (e.answer.result % 2 ^ 64) = v.1.toUInt8 := by
        apply UInt8.toNat_inj.mp
        dsimp [e]
        simp [hxres]
      simpa [hbyte] using hpe⟩
  · exact Or.inr ⟨Nat.le_of_not_lt hlt, by
      have hge : v.1 ≥ 256 := Nat.le_of_not_lt hlt
      have hnlt_nat : ¬ v.1.toNat < 256 := by
        have : 256 ≤ v.1.toNat := hge
        omega
      exact @pureEvents_getByte_eof e rfl hargs (by rw [← hxres]; exact hnlt_nat)⟩

open Std.WP in
public theorem exit_triple_status {sig : Core.Sig} (ctx : Core.Ctx)
    (hpar : sig.params = [.scalar .u64])
    (hres : sig.result = .scalar .u64) (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall sysExitNr) sig [Data.toVal status] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (status.toNat < 256)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = .syscall sysExitNr ∧
        (e.call.args = [status.toNat] ∨ e.call.args = [status.toNat, 0]))
      Lean.Order.bot := by
  apply Triple.intro
  intro hb
  have hbase := @Effect.extern_triple UInt64 ctx (.syscall sysExitNr) sig
    [Data.toVal status] w (fun x : UInt64 => (Data.toVal x, []))
    (.syscall sysExitNr) (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.syscall sysExitNr) sig [Data.toVal status] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        hpar, hres, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, natBytes_8_small hb, Core.Layout.bytesToNat,
        Nat.mod_eq_of_lt hb, Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        hpar, hres, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, rfl, ?_⟩
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [hpar, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, natBytes_8_small hb, Core.Layout.bytesToNat,
      Nat.mod_eq_of_lt hb, Millipede.toNat_lt_u64] at hparams
    subst hparams
    exact Or.inr rfl
  · simp (disch := first | omega | decide) [hpar, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
      Millipede.toNat_lt_u64] at hparams
    subst hparams
    exact Or.inl rfl

open Link Sim in
/-- Bridge a `ReactorTraces` invariant and a `Trace.Gives` refinement to every prefix trace of
a compiled machine via `Link.Headline.Holds.prefixTraces_of_invariant`. -/
public theorem Reactor.prefixInvariant {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {entry : ProgramEntry} {specs : ProgramSpecs} {oracle : Oracle}
    {sourceStart : Link.Reactor.State} {machine : Semantics} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    {R : Type} [Data R] {init step : Effect.ReactorContract R} {assumed : Event → Prop}
    {inv : R → World → Prop} {P : List Event → Prop}
    (holds :
      Headline.Holds (Link.Reactor.semantics toolchain.exits (meaning oracle) entry)
        machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning entry specs)
    (contracts :
      specs.contracts entry.init = (init.spec entry.reactorSig).contract ∧
        specs.contracts entry.step = (step.spec entry.reactorSig).contract)
    (meets : OracleMeets oracle assumed)
    (starts : Link.Reactor.start toolchain.width entry = some sourceStart)
    (traces : Effect.ReactorTraces init step assumed inv)
    (gives : Trace.Gives inv P) :
    ∀ trace, machine.PrefixTraces start trace → P trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor traces gives contracts) meets starts

end Millipede.Lib.Io

mp unit
