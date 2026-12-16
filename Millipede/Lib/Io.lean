module

public import Millipede.Lib.Sys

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

/- One write of the bytes of `data` from `off`: the offset past the bytes written, which is `off`
when nothing was written. -/
mp def writeSome (fd : UInt64) (data : &[UInt8]) (off : usize) ensures result ≤ data.len : usize := do
  if off ≥ data.len then
    return data.len
  let r := fdWrite fd (&data[off...<data.len])
  if r ≤ 0 || r > (data.len - off).toInt64 then
    return off
  return off + r.toUsize

/- Whether every byte of `data` is written to `fd`. A write that writes nothing ends the loop. -/
public mp def writeAll (fd : UInt64) (data : &[UInt8]) : Bool := do
  let mut off : usize := 0
  let mut ok := true
  for _ in data invariant _ _ => off' ≤ data.len do
    if ok && off < data.len then
      let next := writeSome fd data off
      if next == off then
        ok := false
      off := next
  return ok && off == data.len

/- One read of at most 4096 bytes from `fd` into the front of `buf`: the number of bytes read, 0 at
the end of the input or on an error. -/
mp def readBlock (fd : UInt64) (buf : &mut Arr UInt8 4096) ensures result ≤ 4096 : usize := do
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
mp def Input.start (inp : &mut Input) (fd : UInt64) : Unit := do
  inp.fd := fd
  inp.pos := 0
  inp.len := 0
  inp.ended := false
  inp.failed := false

/- The next byte of `inp`, whose buffer is `buf`, or 256 at the end of the input. -/
mp def getByte (inp : &mut Input) (buf : &mut Arr UInt8 4096) ensures result ≤ 256 : UInt64 := do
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
public mp def Output.start (out : &mut Output) (fd : UInt64) : Unit := do
  out.fd := fd
  out.len := 0
  out.failed := false

/- Write out the bytes waiting in `out`, whose buffer is `buf`: whether every write so far
succeeded. -/
public mp def flush (out : &mut Output) (buf : &mut Arr UInt8 4096) : Bool := do
  let mut n := out.len
  if n > 4096 then
    n := 4096
  if !out.failed && n > 0 then
    let ok := writeAll out.fd (&buf[0...<n.toUsize])
    out.failed := !ok
  out.len := 0
  return !out.failed

/- Append `b` to `out`, whose buffer is `buf`, writing the buffer out first when it is full. -/
public mp def putByte (out : &mut Output) (buf : &mut Arr UInt8 4096) (b : UInt8) : Unit := do
  if out.len < 4096 then
    buf[out.len.toUsize] := b
    out.len := out.len + 1
  else
    let _ := flush (&mut out) (&mut buf)
    buf[0] := b
    out.len := 1

end Millipede.Lib.Io

mp unit
