module

public import Millipede.Lib.Reactor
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

/-- `inp` is freshly initialized for descriptor `fd`, with an empty buffer and no EOF or error. -/
public abbrev Input.Fresh (inp : Input) (fd : Nat) : Prop :=
  inp.fd.toNat = fd ∧ inp.pos.toNat = 0 ∧ inp.len.toNat = 0 ∧
    inp.ended = false ∧ inp.failed = false

/- An `Input` of `fd` with nothing read. -/
public mp def Input.start (inp : &mut Input) (fd : UInt64)
    ensures inp'.Fresh fd :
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

private theorem noAfterExit_pair {e₁ e₂ : Event} (h₁ : e₁.call.name ≠ .syscall sysExitNr) :
    ∀ before e after, [e₁, e₂] = before ++ e :: after → e.call.name = .syscall sysExitNr →
      after = [] := by
  rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) e after h heq
  · cases h
    exact absurd heq h₁
  · cases h
    rfl
  · simp at h

private theorem noAfterExit_append_left {a b : List Event} (ha : NoExit a)
    (hb : ∀ before e after, b = before ++ e :: after → e.call.name = .syscall sysExitNr →
      after = []) :
    ∀ before e after, a ++ b = before ++ e :: after → e.call.name = .syscall sysExitNr →
      after = [] := by
  intro before e after heq hex
  rcases List.append_eq_append_iff.mp heq with ⟨s, -, hbeq⟩ | ⟨s, haeq, hbeq⟩
  · exact hb s e after hbeq hex
  · cases s with
    | nil => exact hb [] e after (by simpa using hbeq.symm) hex
    | cons y s' =>
      simp only [List.cons_append, List.cons.injEq] at hbeq
      exact absurd hex (ha e (by
        rw [haeq, hbeq.1]
        simp))

/-- A flush followed by an exit syscall satisfies `ExitEvents` with empty I/O bytes; proved by
combining `noAfterExit_pair` with the `StdioEvent` projections of `mp_flush` and `exit`. -/
public theorem exitEvents_finish {e₁ e₂ : Event}
    (h₁ : e₁.call.name = .cfn "mp_flush") (h₂ : e₂.call.name = .syscall sysExitNr) :
    ExitEvents [e₁, e₂] [] [] := by
  refine ⟨noAfterExit_pair (by simp [h₁]), ⟨e₂, by simp, h₂⟩, ?_, ?_⟩
  · simp [StdioEvent.outputBytes, StdioEvent.writeByteOf, StdioEvent.ofEvent, h₁, h₂]
  · simp [StdioEvent.inputBytes, StdioEvent.readByteOf, StdioEvent.ofEvent, h₁, h₂]

/-- Prepending a pure event prefix preserves `ExitEvents` and concatenates I/O bytes; proved by
`noAfterExit_append_left` and linearity of `outputBytes` and `inputBytes`. -/
public theorem exitEvents_append_left {a b : List Event} {w₁ w₂ r₁ r₂ : List UInt8}
    (ha : PureEvents a w₁ r₁) (hb : ExitEvents b w₂ r₂) :
    ExitEvents (a ++ b) (w₁ ++ w₂) (r₁ ++ r₂) := by
  obtain ⟨hno, hex, hio⟩ := hb
  refine ⟨noAfterExit_append_left ha.1 hno, ?_, by simp [ha.2.1, hio.1], by simp [ha.2.2, hio.2]⟩
  obtain ⟨e, he, hcall⟩ := hex
  exact ⟨e, List.mem_append_right a he, hcall⟩

/-- `events` ends with an `exit status` syscall, writes `w`, and reads `r`. -/
@[expose]
public def ExitEventsStatus (status : UInt64) (events : List Event) (w r : List UInt8) : Prop :=
  (∀ before e after, events = before ++ e :: after → e.call.name = .syscall sysExitNr →
    after = []) ∧
  (∃ e ∈ events, e.call.name = .syscall sysExitNr ∧ StdioEvent.ofEvent e = some (.exit status)) ∧
  StdioEvent.outputBytes events = w ∧ StdioEvent.inputBytes events = r

/-- Forget the specific exit status of an `ExitEventsStatus` witness to obtain `ExitEvents`,
keeping the no-after-exit witness and I/O byte equalities unchanged. -/
public theorem exitEvents_of_status {status : UInt64} {events : List Event} {w r : List UInt8}
    (h : ExitEventsStatus status events w r) : ExitEvents events w r := by
  obtain ⟨e, he, hrest⟩ := h.2.1
  exact ⟨h.1, ⟨e, he, hrest.1⟩, h.2.2⟩

/-- A flush followed by an `exit status` syscall satisfies `ExitEventsStatus` with empty I/O bytes;
proved from `noAfterExit_pair` and `StdioEvent.ofEvent_exit`. -/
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
  refine ⟨noAfterExit_pair (by simp [h₁]), ⟨e₂, by simp, h₂, he₂⟩, ?_, ?_⟩
  · simp only [StdioEvent.outputBytes, List.flatMap_cons, List.flatMap_nil, h1w,
      List.nil_append, List.append_nil]
    simp [StdioEvent.writeByteOf, he₂]
  · simp only [StdioEvent.inputBytes, List.flatMap_cons, List.flatMap_nil, h1r,
      List.nil_append, List.append_nil]
    simp [StdioEvent.readByteOf, he₂]

/-- Prepending a pure event prefix preserves `ExitEventsStatus` and concatenates I/O bytes; proved
by `noAfterExit_append_left` and `List.mem_append_right`. -/
public theorem exitEventsStatus_append_left {status : UInt64} {a b : List Event}
    {w₁ w₂ r₁ r₂ : List UInt8}
    (ha : PureEvents a w₁ r₁) (hb : ExitEventsStatus status b w₂ r₂) :
    ExitEventsStatus status (a ++ b) (w₁ ++ w₂) (r₁ ++ r₂) := by
  obtain ⟨hno, hex, hio⟩ := hb
  refine ⟨noAfterExit_append_left ha.1 hno, ?_, by simp [ha.2.1, hio.1], by simp [ha.2.2, hio.2]⟩
  obtain ⟨e, he, hrest⟩ := hex
  exact ⟨e, List.mem_append_right a he, hrest⟩

/-- Eight little-endian bytes of a natural number below 256. -/
public theorem natBytes_8_small {n : Nat} (hn : n < 256) :
    Memory.natBytes n 8 = [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0] := by
  have h0 : Memory.natBytes 0 7 = [0, 0, 0, 0, 0, 0, 0] := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt hn, h0]

/-- Specification of a scalar-`UInt64` extern call: callee, trace event name, signature, and
`UInt64` argument list. This is data. -/
private structure U64ExternCall where
  /-- Core callee being invoked -/
  callee : Core.Callee
  /-- extern event name recorded in the trace -/
  externName : ExternName
  /-- Core signature of the extern -/
  sig : Core.Sig
  /-- scalar `UInt64` arguments passed to the extern -/
  args : List UInt64

/-- Validity conditions for a scalar-`UInt64` extern call with byte-bounded arguments. This is
proof-only evidence. -/
private structure U64ExternCall.Valid (call : U64ExternCall) : Prop where
  /-- the callee dispatches to `ctx.callExtern externName` for every context, arguments, and world -/
  nameEq : ∀ (ctx : Core.Ctx) (vs : List Core.Val) (w : World),
    ctx.call call.callee call.sig vs w = ctx.callExtern call.externName call.sig vs w
  /-- every parameter in `sig` is a scalar `UInt64` matching `args` -/
  paramsEq : call.sig.params = call.args.map (fun _ => .scalar .u64)
  /-- the result type in `sig` is a scalar `UInt64` -/
  resultEq : call.sig.result = .scalar .u64
  /-- every argument fits in a byte so its 32-bit high word is zero -/
  argsSmall : ∀ x ∈ call.args, x.toNat < 256

/-- Outcome of a scalar-`UInt64` extern call: the single trace event `e`, its world update, its
name and word-encoded arguments, and the returned `UInt64` value. This is proof-only evidence. -/
private structure U64ExternOutcome (call : U64ExternCall) (w : World) (v : UInt64 × World)
    (e : Event) : Prop where
  /-- the call appends `e` to `w` -/
  worldEq : v.2 = w ++ [e]
  /-- the event records `call.externName` -/
  nameEq : e.call.name = call.externName
  /-- the event arguments are the 64-bit or zero-extended 32-bit encoding of `call.args` -/
  argsEq : e.call.args = call.args.map UInt64.toNat ∨
    e.call.args = call.args.flatMap (fun x => [x.toNat, 0])
  /-- the returned `UInt64` equals the low 64 bits of the oracle answer -/
  resultEq : v.1.toNat = e.answer.result % 2 ^ 64

private theorem syscallForm_u64 (sig : Core.Sig) (xs : List UInt64)
    (hpar : sig.params = xs.map fun _ => .scalar .u64) (hres : sig.result = .scalar .u64) :
    sig.syscallForm = true := by
  simp only [Core.Sig.syscallForm, hpar, hres, Bool.and_true]
  induction xs with
  | nil => rfl
  | cons _ _ _ => simp

private theorem externParams_u64_w32 (xs : List UInt64) (hsmall : ∀ x ∈ xs, x.toNat < 256) :
    Core.externParams ⟨32, Or.inl rfl⟩ (xs.map fun _ => .scalar .u64) (xs.map Data.toVal) =
      some (xs.map fun x => ⟨[x.toNat, 0], none, [], false⟩) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x.toNat < 256 := hsmall x (by simp)
    have hrest : ∀ y ∈ rest, y.toNat < 256 := fun y hy => hsmall y (by simp [hy])
    have hlt : x.toNat < Core.Scalar.size ⟨32, Or.inl rfl⟩ .u64 := by
      simp only [Core.Scalar.size]
      exact Millipede.toNat_lt_u64 x
    simp only [List.map_cons, Core.externParams, ih hrest, Data.toVal_u64]
    rw [Core.externParam_scalar]
    simp [hlt, Core.scalarWords, Core.Scalar.bytes, Core.Width.bytes, natBytes_8_small hx,
      Core.Layout.bytesToNat, Nat.mod_eq_of_lt hx]

private theorem externParams_u64_w64 (xs : List UInt64) :
    Core.externParams ⟨64, Or.inr rfl⟩ (xs.map fun _ => .scalar .u64) (xs.map Data.toVal) =
      some (xs.map fun x => ⟨[x.toNat], none, [], false⟩) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hlt : x.toNat < Core.Scalar.size ⟨64, Or.inr rfl⟩ .u64 := by
      simp only [Core.Scalar.size]
      exact Millipede.toNat_lt_u64 x
    simp only [List.map_cons, Core.externParams, ih, Data.toVal_u64]
    rw [Core.externParam_scalar]
    simp [hlt, Core.scalarWords, Core.Scalar.bytes, Core.Width.bytes,
      Core.Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt (Millipede.toNat_lt_u64 x)]

private theorem externFinals_u64_params {width : Core.Width} (xs : List UInt64)
    (words : UInt64 → List Nat) (out : List UInt8) :
    Core.externFinals width (xs.map fun x => ⟨words x, none, [], false⟩) out = some ⟨[], out⟩ := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa [Core.externFinals] using ih

private theorem externResult_u64_toNat {width : Core.Width} {ans : ExternAnswer}
    {rest : List UInt8} {x : UInt64}
    (h : Core.externResult width (.scalar .u64) ans rest = some (Data.toVal x)) :
    x.toNat = ans.result % 2 ^ 64 := by
  rw [Core.externResult_scalar (by decide)] at h
  have h1 := Option.some.inj h
  rcases width with ⟨_, hwt | hwt⟩ <;> subst hwt <;>
    simpa [Core.Scalar.size, Data.toVal_u64, Core.Val.u64] using h1.symm

private theorem externParams_u64 (width : Core.Width) (xs : List UInt64)
    (hsmall : ∀ x ∈ xs, x.toNat < 256) :
    ∃ words : UInt64 → List Nat,
      Core.externParams width (xs.map fun _ => .scalar .u64) (xs.map Data.toVal) =
        some (xs.map fun x => ⟨words x, none, [], false⟩) ∧
      ((xs.map fun x => (⟨words x, none, [], false⟩ : Core.ExternParam)).flatMap (·.words) =
          xs.map UInt64.toNat ∨
        (xs.map fun x => (⟨words x, none, [], false⟩ : Core.ExternParam)).flatMap (·.words) =
          xs.flatMap (fun x => [x.toNat, 0])) := by
  rcases width with ⟨_, hwt | hwt⟩ <;> subst hwt
  · exact ⟨fun x => [x.toNat, 0], externParams_u64_w32 xs hsmall,
      Or.inr (by simp [List.flatMap_map])⟩
  · exact ⟨fun x => [x.toNat], externParams_u64_w64 xs,
      Or.inl (by induction xs <;> simp_all)⟩

open Std.WP in
/-- Parametric Hoare triple for any scalar-`UInt64` extern call whose arguments fit in a byte.
Factors the 32/64-bit `ctx.width` split and `Effect.extern_triple` unfolding shared by `putByte`,
`getByte`, and `exit`. -/
private theorem extern_u64_triple (ctx : Core.Ctx) (call : U64ExternCall) (w : World) :
    Std.WP.Triple
      (Effect.call ctx call.callee call.sig (call.args.map Data.toVal) w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      call.Valid
      (fun v => ∃ e, U64ExternOutcome call w v e)
      Lean.Order.bot := by
  apply Triple.intro
  intro hvalid
  have hsf := syscallForm_u64 call.sig call.args hvalid.paramsEq hvalid.resultEq
  have hbase := @Effect.extern_triple UInt64 ctx call.callee call.sig
    (call.args.map Data.toVal) w (fun x : UInt64 => (Data.toVal x, []))
    call.externName (fun vs w' => hvalid.nameEq ctx vs w')
  obtain ⟨words, hparams_eq, hwords⟩ := externParams_u64 ctx.width call.args hvalid.argsSmall
  have hpre : ∃ r, ctx.callExtern call.externName call.sig (call.args.map Data.toVal) w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    simp only [Core.Ctx.callExtern, hsf, Bool.or_true, ↓reduceIte, hvalid.paramsEq,
      hvalid.resultEq, hparams_eq, externFinals_u64_params,
      Core.externResult_scalar (s := .u64) (by decide), Core.Scalar.size, Prod.mk.injEq,
      Data.toVal_u64, Core.Val.u64, Core.Val.scalar.injEq, true_and, and_true, Option.some.injEq,
      exists_eq_left', Millipede.Effect.exists_toNat_u64]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, hrest⟩ := Triple.option_some hbase hpre
  obtain ⟨r, hmatch⟩ := hrest
  rw [hv]
  obtain ⟨params, hrest1⟩ := Effect.callExtern_answered hmatch.called
  obtain ⟨_, _, hrest2⟩ := hrest1
  obtain ⟨hparams, hworld, hres_eq⟩ := hrest2
  rw [hvalid.paramsEq, hparams_eq] at hparams
  cases hparams
  have hr_eq : r.result = Data.toVal v.1 := (congrArg Prod.fst hmatch.encoded).symm
  rw [hr_eq, hvalid.resultEq] at hres_eq
  exact ⟨_, ⟨hmatch.worldEq.trans hworld, rfl, hwords, externResult_u64_toNat hres_eq⟩⟩

/-- An event that is an `exit status` syscall with a 1-word or 2-word argument list. -/
public abbrev IsExitStatusEvent (status : UInt64) (e : Event) : Prop :=
  e.call.name = .syscall sysExitNr ∧
    (e.call.args = [status.toNat] ∨ e.call.args = [status.toNat, 0])

open Std.WP in
/-- Hoare triple for `mp_putbyte` on stdout with a byte-valued `UInt64`, proved by specializing
`extern_u64_triple` and projecting the trace event via `pureEvents_putByte`. -/
public theorem putByte_triple {sig : Core.Sig} (ctx : Core.Ctx)
    (hpar : sig.params = [.scalar .u64, .scalar .u64])
    (hres : sig.result = .scalar .u64) :
    ∀ (fd b : UInt64) (w : World),
      Std.WP.Triple
        (Effect.call ctx (Core.Callee.externC "mp_putbyte") sig
          [Data.toVal fd, Data.toVal b] w fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
        (fd = 1 ∧ b.toNat < 256)
        (fun v => ∃ e, v.2 = w ++ [e] ∧ PureEvents [e] [b.toUInt8] [])
        Lean.Order.bot := by
  intro fd b w
  by_cases hok : fd = 1 ∧ b.toNat < 256
  · obtain ⟨rfl, hb⟩ := hok
    let call : U64ExternCall := ⟨.externC "mp_putbyte", .cfn "mp_putbyte", sig, [1, b]⟩
    refine Millipede.Effect.triple_weaken (extern_u64_triple ctx call w)
      (fun _ => ⟨fun _ _ _ => rfl, hpar, hres, fun x hx => by
        simp only [call, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · decide
        · exact hb⟩) ?_
    rintro v ⟨e, hout⟩
    have hb8 : b.toUInt8.toNat = b.toNat := by simp [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hb]
    exact ⟨e, hout.worldEq, pureEvents_putByte hout.nameEq (by simpa [call, hb8] using hout.argsEq)⟩
  · exact Triple.intro fun h => absurd h hok

open Std.WP in
/-- Hoare triple for `mp_getbyte` on stdin distinguishing a byte from EOF, proved by specializing
`extern_u64_triple` and splitting on whether the returned word is below 256. -/
public theorem getByte_triple {sig : Core.Sig} (ctx : Core.Ctx)
    (hpar : sig.params = [.scalar .u64])
    (hres : sig.result = .scalar .u64) :
    ∀ (fd : UInt64) (w : World),
      Std.WP.Triple
        (Effect.call ctx (Core.Callee.externC "mp_getbyte") sig [Data.toVal fd] w
          fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
        (fd = 0)
        (fun v => ∃ e, v.2 = w ++ [e] ∧
          ((v.1 < 256 ∧ PureEvents [e] [] [v.1.toUInt8]) ∨
           (v.1 ≥ 256 ∧ PureEvents [e] [] [])))
        Lean.Order.bot := by
  intro fd w
  by_cases hfd : fd = 0
  · subst hfd
    let call : U64ExternCall := ⟨.externC "mp_getbyte", .cfn "mp_getbyte", sig, [0]⟩
    refine Millipede.Effect.triple_weaken (extern_u64_triple ctx call w)
      (fun _ => ⟨fun _ _ _ => rfl, hpar, hres, fun x hx => by
        simp only [call, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        decide⟩) ?_
    rintro v ⟨e, hout⟩
    have hargs : e.call.args = [0] ∨ e.call.args = [0, 0] := by simpa [call] using hout.argsEq
    refine ⟨e, hout.worldEq, ?_⟩
    by_cases hlt : v.1 < 256
    · have hlt_ans : e.answer.result % 2 ^ 64 < 256 := by
        rw [← hout.resultEq]
        exact hlt
      have hbyte : (e.answer.result % 2 ^ 64).toUInt8 = v.1.toUInt8 :=
        UInt8.toNat_inj.mp (by simp [← hout.resultEq])
      exact Or.inl ⟨hlt, by simpa [hbyte] using pureEvents_getByte_byte hout.nameEq hargs hlt_ans⟩
    · have hge : v.1 ≥ 256 := Nat.le_of_not_lt hlt
      exact Or.inr ⟨hge, pureEvents_getByte_eof hout.nameEq hargs (by
        rw [← hout.resultEq]
        exact Nat.not_lt.mpr (hge : 256 ≤ v.1.toNat))⟩
  · exact Triple.intro fun h => absurd h hfd

open Std.WP in
/-- Hoare triple for `syscall 60` with a byte-valued exit status, proved by specializing
`extern_u64_triple` to the exit syscall. -/
public theorem exit_triple_status {sig : Core.Sig} (ctx : Core.Ctx)
    (hpar : sig.params = [.scalar .u64])
    (hres : sig.result = .scalar .u64) :
    ∀ (status : UInt64) (w : World),
      Std.WP.Triple
        (Effect.call ctx (Core.Callee.syscall sysExitNr) sig [Data.toVal status] w
          fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
        (status.toNat < 256)
        (fun v => ∃ e, v.2 = w ++ [e] ∧ IsExitStatusEvent status e)
        Lean.Order.bot := by
  intro status w
  let call : U64ExternCall := ⟨.syscall sysExitNr, .syscall sysExitNr, sig, [status]⟩
  refine Millipede.Effect.triple_weaken (extern_u64_triple ctx call w)
    (fun hb => ⟨fun _ _ _ => rfl, hpar, hres, fun x hx => by
      simp only [call, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact hb⟩) ?_
  rintro v ⟨e, hout⟩
  exact ⟨e, hout.worldEq, hout.nameEq, by simpa [call] using hout.argsEq⟩

/-! ## Reusable `StdioLoop` trace helpers -/

namespace StdioLoop

/-- Combine a flush event and an exit-status event into an `ExitEventsStatus` trace suffix using
`exitEventsStatus_finish`. -/
public theorem finish_events {status : UInt64} {w : World} {e₁ e₂ : Event}
    (hflush : e₁.call.name = .cfn "mp_flush") (hexit : IsExitStatusEvent status e₂) :
    ∃ ev, w ++ [e₁] ++ [e₂] = w ++ ev ∧ ExitEventsStatus status ev [] [] :=
  ⟨[e₁, e₂], by simp, exitEventsStatus_finish hflush hexit.1 hexit.2⟩

/-- Writing `b` at index `i` of a byte vector extends its `i`-byte prefix by `[b]`, proved by list
extensionality splitting on `j = i`. -/
public theorem take_set_append {cap : Nat} (v : Vector UInt8 cap) {i : Nat} (hi : i < cap)
    (b : UInt8) :
    (v.set i b hi).toList.take (i + 1) = v.toList.take i ++ [b] := by
  apply List.ext_getElem (by
    simp
    omega)
  intro j hj1 _
  rw [List.getElem_take]
  simp only [Vector.toList_set]
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self, List.getElem_append_right (by
      simp
      omega)]
    simp
  · have hj_lt : j < i := by
      simp at hj1
      omega
    rw [List.getElem_set_ne (Ne.symm hji), List.getElem_append_left (by
      simp
      omega), List.getElem_take]

/-- Taking one more byte from a list extends its `i`-byte prefix by `[xs[i]]`, rewriting via
`List.take_add_one`. -/
public theorem take_succ_eq {xs : List UInt8} {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

/-- Prepending a pure event prefix preserves the no-event-after-exit property by
`noAfterExit_append_left`. -/
public theorem noAfterExit_append {a b : List Event} (ha : NoExit a)
    (hb : ∀ before e after, b = before ++ e :: after → e.call.name = .syscall sysExitNr →
      after = []) :
    ∀ before e after, a ++ b = before ++ e :: after → e.call.name = .syscall sysExitNr →
      after = [] :=
  noAfterExit_append_left ha hb

/-- Concatenating two `NoExit` traces preserves `NoExit` via `noExit_append`. -/
public theorem noExit_append2 {a b : List Event} (ha : NoExit a) (hb : NoExit b) :
    NoExit (a ++ b) :=
  noExit_append.mpr ⟨ha, hb⟩

/-- Concatenating three `NoExit` traces preserves `NoExit` by applying `noExit_append` twice. -/
public theorem noExit_append3 {a b c : List Event} (ha : NoExit a) (hb : NoExit b)
    (hc : NoExit c) : NoExit (a ++ b ++ c) :=
  noExit_append.mpr ⟨noExit_append.mpr ⟨ha, hb⟩, hc⟩

/-- Agreement between two `ExitEventsStatus` witnesses on the same exit-terminated trace. This is
proof-only evidence. -/
public structure ExitStatusMatch (trace : List Event) (status s : UInt64)
    (w r : List UInt8) : Prop where
  /-- the two exit statuses are equal -/
  statusEq : s = status
  /-- the reported output bytes match `outputBytes trace` -/
  outputEq : w = StdioEvent.outputBytes trace
  /-- the reported input bytes match `inputBytes trace` -/
  inputEq : r = StdioEvent.inputBytes trace

/-- When `pre` has no exit event and `evFin` ends with `ExitEventsStatus status`, any
`ExitEventsStatus s` witness on `pre ++ evFin` agrees on status and I/O bytes because both exit
events must be the unique last event of `evFin`. -/
public theorem exitEventsStatus_unique {pre evFin : List Event} {status s : UInt64}
    {w r : List UInt8} (hno : NoExit pre) (hfin : ExitEventsStatus status evFin [] [])
    (hex : ExitEventsStatus s (pre ++ evFin) w r) :
    ExitStatusMatch (pre ++ evFin) status s w r := by
  obtain ⟨e0, he0_mem, he0_rest⟩ := hfin.2.1
  obtain ⟨e1, he1_mem, he1_rest⟩ := hex.2.1
  have he1_fin : e1 ∈ evFin := (List.mem_append.mp he1_mem).resolve_left (fun h =>
    absurd he1_rest.1 (hno e1 h))
  obtain ⟨b0, a0, hsplit0⟩ := List.mem_iff_append.mp he0_mem
  obtain ⟨b1, a1, hsplit1⟩ := List.mem_iff_append.mp he1_fin
  have ha0 : a0 = [] := hfin.1 b0 e0 a0 hsplit0 he0_rest.1
  have ha1 : a1 = [] := hfin.1 b1 e1 a1 hsplit1 he1_rest.1
  subst ha0 ha1
  have hlast : e0 = e1 := by simpa using congrArg List.getLast? (hsplit0.symm.trans hsplit1)
  subst hlast
  cases he1_rest.2.symm.trans he0_rest.2
  have hio := hex.2.2
  exact ⟨rfl, hio.1.symm, hio.2.symm⟩

/-- Loop-invariant step for a `putByte` loop that appends one byte `b` to `out`, proved by
`pureEvents_append`. -/
public theorem pureEvents_step_write {ev : List Event} {e : Event} {out : List UInt8} {b : UInt8}
    (hinv : PureEvents ev out []) (he : PureEvents [e] [b] []) :
    PureEvents (ev ++ [e]) (out ++ [b]) [] := by
  simpa using pureEvents_append hinv he

/-- Loop-invariant step for a `getByte` loop that appends one read byte `b` to `inp`, proved by
`pureEvents_append`. -/
public theorem pureEvents_step_read {ev : List Event} {e : Event} {inp : List UInt8} {b : UInt8}
    (hinv : PureEvents ev [] inp) (he : PureEvents [e] [] [b]) :
    PureEvents (ev ++ [e]) [] (inp ++ [b]) := by
  simpa using pureEvents_append hinv he

/-- Loop-invariant step for a `getByte` loop on EOF with no byte read, proved by
`pureEvents_append`. -/
public theorem pureEvents_step_eof {ev : List Event} {e : Event} {inp : List UInt8}
    (hinv : PureEvents ev [] inp) (he : PureEvents [e] [] []) :
    PureEvents (ev ++ [e]) [] inp := by
  simpa using pureEvents_append hinv he

open Std.WP in
/-- Shared loop context for a `getByte` array-reading loop with capacity `cap`. This is a mix of
data and proof-only evidence. -/
public structure ReadArrCtx (cap : Nat) where
  /-- Core signature of `mp_getbyte` -/
  getSig : Core.Sig
  /-- Core execution context -/
  ctx : Core.Ctx
  /-- world before the loop started -/
  wStart : World
  /-- maximum bytes to read, at most `cap` -/
  n : usize
  /-- `cap` fits in 32 bits -/
  hcap : cap < 2 ^ 32
  /-- `n` fits in `cap` -/
  hn : n ≤ cap
  /-- `mp_getbyte` Hoare triple for `getSig` -/
  hget : ∀ (fd : UInt64) (w' : World), Std.WP.Triple
    (Effect.call ctx (.externC "mp_getbyte") getSig [Data.toVal fd] w'
      fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
    (fd = 0)
    (fun v => ∃ e, v.2 = w' ++ [e] ∧
      ((v.1 < 256 ∧ PureEvents [e] [] [v.1.toUInt8]) ∨
       (v.1 ≥ 256 ∧ PureEvents [e] [] [])))
    Lean.Order.bot

/-- Loop invariant for an array-reading loop at state `s` after `pref` with `suff` left. -/
@[expose]
public def ReadArrInv {cap : Nat} (rc : ReadArrCtx cap) (pref suff : List Nat)
    (s : World × Arr UInt8 cap × usize) : Prop :=
  Millipede.Guard.Tracks.holds rc.ctx.width s ∧
    ((suff ≠ [] → s.2.2 = pref.length) ∧ s.2.2 ≤ rc.n) ∧
    ∃ ev, s.1 = rc.wStart ++ ev ∧ PureEvents ev [] (s.2.1.toList.take s.2.2)

open Std.WP in
/-- Single-iteration state and invariant evidence for `readArr_step_next` and `readArr_step_brk`.
This is a mix of data and proof-only evidence. -/
public structure ReadArrStep (cap : Nat) where
  /-- shared loop context -/
  rc : ReadArrCtx cap
  /-- current loop index -/
  idx : Nat
  /-- indices processed before `idx` -/
  pref : List Nat
  /-- indices remaining after `idx` -/
  suff : List Nat
  /-- loop state at iteration entry -/
  s : World × Arr UInt8 cap × usize
  /-- `pref.length` equals `idx` -/
  hpref : pref.length = idx
  /-- loop invariant holds at entry -/
  hinv : ReadArrInv rc pref (idx :: suff) s

/-- Monadic step body for reading one byte with `mp_getbyte` into a fixed-size array and stopping
at EOF. -/
public noncomputable abbrev readArrStepBody {cap : Nat} {ρ : Type} (rc : ReadArrCtx cap) (idx : Nat)
    (s : World × Arr UInt8 cap × usize) : Option (Loop.Step ρ (World × Arr UInt8 cap × usize)) := do
  let r_get ← Effect.call rc.ctx (.externC "mp_getbyte") rc.getSig
    [Data.toVal (0 : UInt64)] s.1 fun x : UInt64 => (Data.toVal x, ([] : List Core.Val))
  if decide ((256 : UInt64) ≤ r_get.1) = true then
    pure (@Loop.Step.brk ρ (World × Arr UInt8 cap × usize) (r_get.2, s.2.1, s.2.2))
  else do
    let u8 ← Op.wordToU8 r_get.1
    let arr2 ← Op.set s.2.1 idx u8
    let a2 ← Op.add (idx : usize) 1
    pure (@Loop.Step.next ρ (World × Arr UInt8 cap × usize) (r_get.2, arr2, a2))

open Std.WP in
/-- Loop-body `Loop.Step.next` transition for reading one byte into a fixed-size array with
`mp_getbyte` before EOF, proved by unpacking the monadic step and extending the prefix with
`take_set_append` and `pureEvents_step_read`. -/
public theorem readArr_step_next {cap : Nat} {ρ : Type} {out : World × Arr UInt8 cap × usize}
    (st : ReadArrStep cap) (hlt : ¬ st.rc.n ≤ st.idx)
    (hite : readArrStepBody (ρ := ρ) st.rc st.idx st.s =
      some (@Loop.Step.next ρ (World × Arr UInt8 cap × usize) out)) :
    ReadArrInv st.rc (st.pref ++ [st.idx]) st.suff out := by
  have hcap := st.rc.hcap
  have hn := st.rc.hn
  have hcnt := st.hinv.2.1
  have hgot := hcnt.1
  obtain ⟨ev, hw, hpe⟩ := st.hinv.2.2
  rcases Option.bind_eq_some_iff.mp hite with ⟨r_get, hget_call, hrest⟩
  obtain ⟨e, hew, hres⟩ :=
    Millipede.Triple.post_of_eq_some r_get (st.rc.hget 0 _) (fun _ => rfl) hget_call
  by_cases h256 : 256 ≤ r_get.1.toNat
  · rw [ite_eq_left (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
      using h256)] at hrest
    cases hrest
  · rw [ite_eq_right (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
      using h256)] at hrest
    rcases Option.bind_eq_some_iff.mp hrest with ⟨u8_val, hu8, hrest2⟩
    rcases Option.bind_eq_some_iff.mp hrest2 with ⟨arr_val, harr, hrest3⟩
    rcases Option.bind_eq_some_iff.mp hrest3 with ⟨add_val, hadd, hnext⟩
    simp only [Op.wordToU8, ite_eq_left (by omega : r_get.1.toNat < 256), pure,
      Option.some.injEq] at hu8
    subst hu8
    simp only [Op.set, dite_eq_left (by omega : st.idx < cap), pure, Option.some.injEq] at harr
    subst harr
    simp only [Op.add, Scalar.toNat_usize, Scalar.bound, sizeMax_eq,
      ite_eq_left (by omega : st.idx + 1 < 2 ^ 32), pure, Option.some.injEq] at hadd
    subst hadd
    simp only [pure, Option.some.injEq, Loop.Step.next.injEq] at hnext
    subst hnext
    rcases hres with ⟨_, hpe'⟩ | ⟨hge, _⟩
    · refine ⟨by simp [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds],
        ⟨fun _ => by simp [st.hpref], Nat.succ_le_of_lt (Nat.lt_of_not_le hlt)⟩, ev ++ [e],
        by simp [hew, hw], ?_⟩
      have hgot0 : st.s.2.2 = st.idx := (hgot (by simp)).trans st.hpref
      rw [hgot0] at hpe
      rw [take_set_append st.s.2.1 (by omega)]
      exact pureEvents_step_read hpe hpe'
    · exact absurd (UInt64.le_iff_toNat_le.mp hge) h256

open Std.WP in
/-- Loop-body `Loop.Step.brk` transition for reading into a fixed-size array with `mp_getbyte` on
reaching the bound `n` or EOF, proved by case analysis on the guard and `pureEvents_step_eof`. -/
public theorem readArr_step_brk {cap : Nat} {ρ : Type} {out : World × Arr UInt8 cap × usize}
    (st : ReadArrStep cap)
    (hite : (if decide (st.rc.n ≤ st.idx) = true then
        pure (@Loop.Step.brk ρ (World × Arr UInt8 cap × usize) st.s)
      else readArrStepBody (ρ := ρ) st.rc st.idx st.s) =
      some (@Loop.Step.brk ρ (World × Arr UInt8 cap × usize) out)) :
    ReadArrInv st.rc (st.pref ++ st.idx :: st.suff) [] out := by
  have htracks := st.hinv.1
  have hcnt := st.hinv.2.1
  have hle := hcnt.2
  obtain ⟨ev, hw, hpe⟩ := st.hinv.2.2
  by_cases hc : st.rc.n ≤ st.idx
  · rw [ite_eq_left (by simp [hc])] at hite
    simp only [pure, Option.some.injEq, Loop.Step.brk.injEq] at hite
    subst hite
    exact ⟨htracks, ⟨fun h => absurd rfl h, hle⟩, ev, hw, hpe⟩
  · rw [ite_eq_right (by simp [hc])] at hite
    rcases Option.bind_eq_some_iff.mp hite with ⟨r_get, hget_call, hrest⟩
    obtain ⟨e, hew, hres⟩ :=
      Millipede.Triple.post_of_eq_some r_get (st.rc.hget 0 _) (fun _ => rfl) hget_call
    by_cases h256 : 256 ≤ r_get.1.toNat
    · rw [ite_eq_left (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
        using h256)] at hrest
      simp only [pure, Option.some.injEq, Loop.Step.brk.injEq] at hrest
      subst hrest
      rcases hres with ⟨hlt, _⟩ | ⟨_, hpe'⟩
      · have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
        simp [UInt64.reduceToNat] at hlt'
        omega
      · exact ⟨by simp [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds],
          ⟨fun h => absurd rfl h, hle⟩, ev ++ [e], by simp [hew, hw], pureEvents_step_eof hpe hpe'⟩
    · rw [ite_eq_right (by simpa [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
        using h256)] at hrest
      rcases Option.bind_eq_some_iff.mp hrest with ⟨_, -, hrest2⟩
      rcases Option.bind_eq_some_iff.mp hrest2 with ⟨_, -, hrest3⟩
      rcases Option.bind_eq_some_iff.mp hrest3 with ⟨_, -, hnext⟩
      cases hnext

end StdioLoop

open Link Sim in
/-- Bundled reactor contract and trace-refinement witness for `entry` and target property `P`.
This is a mix of data and proof-only evidence. -/
public structure ReactorRefinement (R : Type) [Data R] (entry : ProgramEntry)
    (P : List Event → Prop) where
  /-- init function contract -/
  init : Effect.ReactorContract R
  /-- step function contract -/
  step : Effect.ReactorContract R
  /-- extern assumption predicate -/
  assumed : Event → Prop
  /-- trace invariant over `(R, World)` -/
  inv : R → World → Prop
  /-- proof that `init` and `step` establish and preserve `inv` -/
  traces : Effect.ReactorTraces init step assumed inv
  /-- proof that `inv` implies the prefix-closed trace property `P` -/
  gives : Trace.Gives inv P

open Link Sim in
/-- Bundled compiled-machine headline assumptions matching a `ReactorRefinement`. This is a mix of
data and proof-only evidence. -/
public structure ReactorHeadline {R : Type} [Data R] {entry : ProgramEntry}
    {P : List Event → Prop} (ref : ReactorRefinement R entry P) where
  /-- target toolchain -/
  toolchain : Toolchain
  /-- oracle-indexed Core environment -/
  meaning : Oracle → Core.Env
  /-- program specification table -/
  specs : ProgramSpecs
  /-- extern call oracle -/
  oracle : Oracle
  /-- initial source-reactor state -/
  sourceStart : Link.Reactor.State
  /-- target machine semantics -/
  machine : Semantics
  /-- initial machine state -/
  start : machine.State
  /-- stack-pointer projection on machine states -/
  stackPointer : machine.State → Nat
  /-- initial top of stack -/
  stackTop : Nat
  /-- optional static stack bound -/
  stackBound : Option Nat
  /-- optional per-step instruction bound -/
  stepBound : Option Nat
  /-- headline soundness theorem for the compiled machine -/
  holds :
    Headline.Holds (Link.Reactor.semantics toolchain.exits (meaning oracle) entry)
      machine sourceStart start stackPointer stackTop stackBound stepBound
  /-- source obligations for the reactor -/
  obligations : SourceObligations toolchain meaning entry specs
  /-- init contract registered in `specs` -/
  initContract : specs.contracts entry.init = (ref.init.spec entry.reactorSig).contract
  /-- step contract registered in `specs` -/
  stepContract : specs.contracts entry.step = (ref.step.spec entry.reactorSig).contract
  /-- oracle satisfies the assumed extern event predicate -/
  meets : OracleMeets oracle ref.assumed
  /-- source reactor starts in `sourceStart` -/
  starts : Link.Reactor.start toolchain.width entry = some sourceStart

open Link Sim in
/-- Build a `ReactorHeadline` from a `Millipede.Lib.Reactor.HeadlineCtx` whose contracts and
assumed event predicate match `ref`. -/
@[expose]
public def ReactorHeadline.ofHeadlineCtx {R : Type} [Data R]
    {spec : Millipede.Lib.Reactor.HeadlineSpec} {P : List Event → Prop}
    {ref : ReactorRefinement R spec.entry P}
    (ctx : Millipede.Lib.Reactor.HeadlineCtx spec)
    (hinit : spec.initSpec.contract = (ref.init.spec spec.entry.reactorSig).contract)
    (hstep : spec.stepSpec.contract = (ref.step.spec spec.entry.reactorSig).contract)
    (hassumed : spec.assumed = ref.assumed) :
    ReactorHeadline ref where
  toolchain := ctx.toolchain
  meaning := ctx.meaning
  specs := ctx.specs
  oracle := ctx.oracle
  sourceStart := ctx.sourceStart
  machine := ctx.machine
  start := ctx.start
  stackPointer := ctx.stackPointer
  stackTop := ctx.stackTop
  stackBound := ctx.stackBound
  stepBound := ctx.stepBound
  holds := ctx.holds
  obligations := ctx.obligations
  initContract := ctx.initContract.trans hinit
  stepContract := ctx.stepContract.trans hstep
  meets := Eq.mp (congrArg (OracleMeets ctx.oracle) hassumed) ctx.meets
  starts := ctx.starts

open Link Sim in
/-- Bridge a `ReactorRefinement` and a matching `ReactorHeadline` to every prefix trace of a
compiled machine via `Link.Headline.Holds.prefixTraces_of_invariant`. -/
public theorem Reactor.prefixInvariant {R : Type} [Data R] {entry : ProgramEntry}
    {P : List Event → Prop} (ref : ReactorRefinement R entry P) (h : ReactorHeadline ref) :
    ∀ trace, h.machine.PrefixTraces h.start trace → P trace :=
  h.holds.prefixTraces_of_invariant h.obligations
    (TraceObligations.ofReactor ref.traces ref.gives ⟨h.initContract, h.stepContract⟩)
    h.meets h.starts

open Link Sim in
/-- Lift a `ReactorRefinement` through a `ReactorHeadline` to every prefix trace of the compiled
machine by delegating to `Reactor.prefixInvariant`. -/
public theorem Reactor.prefixInvariantOf {R : Type} [Data R] {entry : ProgramEntry}
    {P : List Event → Prop} {ref : ReactorRefinement R entry P} (h : ReactorHeadline ref) :
    ∀ trace, h.machine.PrefixTraces h.start trace → P trace :=
  Reactor.prefixInvariant ref h

end Millipede.Lib.Io

mp unit
