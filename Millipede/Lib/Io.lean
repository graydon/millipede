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
      Trace.Always (Trace.Calls (.syscall 1)) events ∧
      ∃ e, events = [e] ∧ e.call.name = .syscall 1 ∧ e.call.bytesIn = data.toList :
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
    ensures result ≤ data.len ∧ Trace.Always (Trace.Calls (.syscall 1)) events : usize := do
  if off ≥ data.len then
    return data.len
  let r := fdWrite fd (&data[off...<data.len])
  if r ≤ 0 || r > (data.len - off).toInt64 then
    return off
  return off + r.toUsize

/- Write every byte of `data` to `fd`, calling `write` again for short writes and returning `ok ()`
or a negated errno. -/
public mp def tryWriteAll (fd : UInt64) (data : &[UInt8])
    ensures Trace.Always (Trace.Calls (.syscall 1)) events : Result Int64 Unit := do
  let mut off : usize := 0
  let mut errCode : Int64 := 0
  for _ in data invariant _ _ => off' ≤ data.len ∧ Trace.Always (Trace.Calls (.syscall 1)) events do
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
    ensures Trace.Always (Trace.Calls (.syscall 1)) events : Bool := do
  let mut off : usize := 0
  let mut ok := true
  for _ in data invariant _ _ => off' ≤ data.len ∧ Trace.Always (Trace.Calls (.syscall 1)) events do
    if ok && off < data.len then
      let next := writeSome fd data off
      if next == off then
        ok := false
      off := next
  return ok && off == data.len

/- One read of at most 4096 bytes from `fd` into the front of `buf`: the number of bytes read, 0 at
the end of the input or on an error. -/
public mp def readBlock (fd : UInt64) (buf : &mut Arr UInt8 4096)
    ensures result ≤ 4096 ∧ Trace.Always (Trace.Calls (.syscall 0)) events : usize := do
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
    ensures result ≤ 256 ∧ Trace.Always (Trace.Calls (.syscall 0)) events : UInt64 := do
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
    ensures out'.len.toNat = 0 ∧ Trace.Always (Trace.Calls (.syscall 1)) events : Bool := do
  let n : usize := if out.len > 4096 then 4096 else out.len.toUsize
  out.len := 0
  if out.failed || n == 0 then
    return !out.failed
  let ok := writeAll out.fd (&buf[0...<n])
  out.failed := !ok
  return !out.failed

/- Append `b` to `out`, whose buffer is `buf`, writing the buffer out first when it is full. -/
public mp def putByte (out : &mut Output) (buf : &mut Arr UInt8 4096) (b : UInt8)
    ensures Trace.Always (Trace.Calls (.syscall 1)) events : Unit := do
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
  | .syscall 60 => (decodeU64 e.call.args).map .exit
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
  have hb : (UInt64.ofNat b.toNat).toUInt8 = b := by simp
  rcases hargs with h | h <;>
    simp [StdioEvent.ofEvent, hname, h, UInt64.ofNat_toNat, hb]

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
    (hname : e.call.name = .syscall 60)
    (hargs : e.call.args = [status.toNat] ∨ e.call.args = [status.toNat, 0]) :
    StdioEvent.ofEvent e = some (.exit status) := by
  rcases hargs with h | h <;>
    simp [StdioEvent.ofEvent, hname, h, UInt64.ofNat_toNat]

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
