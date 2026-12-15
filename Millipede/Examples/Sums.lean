module

public import Millipede.Examples.Udp
public import Millipede.Examples.SumAdler
public import Millipede.Examples.SumFnv
public import Millipede.Examples.SumHex
public import Millipede.Lib.Args

/-!
# Checksums of a file

`sums` reads its input a block of 4096 bytes at a time and writes one line: the CRC-32 of zlib and
gzip, the Adler-32 of zlib and the 64-bit FNV-1a hash of the input, and the number of its bytes,
each in hexadecimal and separated by spaces. The input is the file its first argument names, or
standard input when it has none. It exits with status 0, or 1 when the input cannot be opened or
read or the line cannot be written.

The program is linked from ten modules, each compiled alone: the CRC-32 of
`Millipede.Examples.Udp` with the modules it imports, `Millipede.Lib.Bytes` and
`Millipede.Examples.Ipv4`; the system calls, buffered output and command line of `Millipede.Lib`;
`SumAdler`, `SumFnv` and `SumHex`; and this module, which holds the root and the reactor.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Sums

open Millipede.Lib.Sys Millipede.Lib.Io Millipede.Lib.Args

/-- The bytes `sums` reads at a time, and the size of its output buffer. -/
public abbrev blockLen : Nat := 4096

/-- The CRC-32 starts from all ones in its low 32 bits, and its result is complemented by them. -/
public abbrev crcOnes : UInt64 := 0xFFFFFFFF

/-- The bit of a word that `openArg` sets in a result that is not a descriptor. -/
public abbrev failBit : UInt64 := 0x8000000000000000

/-- The hexadecimal digits of a 32-bit checksum. -/
public abbrev digits32 : UInt64 := 8

/-- The hexadecimal digits of a 64-bit checksum. -/
public abbrev digits64 : UInt64 := 16

/-- The checksums of the input read so far. This is data. -/
public structure Sums where
  /-- the descriptor of the input -/
  fd : UInt64
  /-- the CRC-32 before its final complement -/
  crc : UInt64
  /-- the sums of Adler-32 -/
  adler : Adler
  /-- the FNV-1a hash -/
  fnv : UInt64
  /-- the number of bytes -/
  count : UInt64
  deriving Data

/-- The root of `sums`. This is data. -/
public structure SumsRoot where
  /-- the checksums -/
  sums : Sums
  /-- standard output -/
  out : Output
  /-- the block read -/
  block : Arr UInt8 blockLen
  /-- the buffer of standard output -/
  outBuf : Arr UInt8 blockLen
  deriving Data

/- Start the checksums of `fd`. -/
mp def sumsStart (st : &mut Sums) (fd : UInt64) : Unit := do
  st.fd := fd
  st.crc := crcOnes
  adlerStart (&mut st.adler)
  st.fnv := fnvBasis
  st.count := 0

/- Read one block into `block` and add it to the checksums: `ok` of the number of bytes read, 0
at the end of the input, or `err` when the read fails. -/
mp def absorb (st : &mut Sums) (block : &mut Arr UInt8 blockLen) : Result Unit usize := do
  let r := fdRead st.fd (&mut block[0...<blockLen])
  if r == 0 then
    return ok 0
  -- `r` is an `Int64`, which the size `blockLen` is not, so the bound is written as a numeral
  if r < 0 || r > 4096 then
    return err ()
  let n := r.toUsize
  let tab := Udp.crcTab.make ()
  st.crc := Udp.crc32 (&tab) (&block[0...<n]) st.crc
  adlerUpdate (&mut st.adler) (&block[0...<n])
  st.fnv := fnvUpdate st.fnv (&block[0...<n])
  st.count := st.count +% n.toUInt64
  return ok n

/- Write the line of the checksums to `out` and flush it: whether it was written. -/
mp def report (st : &Sums) (out : &mut Output) (buf : &mut Arr UInt8 blockLen) : Bool := do
  putHex (&mut out) (&mut buf) (st.crc ^^^ crcOnes) digits32
  putByte (&mut out) (&mut buf) ' '
  putHex (&mut out) (&mut buf) (adlerValue (&st.adler)) digits32
  putByte (&mut out) (&mut buf) ' '
  putHex (&mut out) (&mut buf) st.fnv digits64
  putByte (&mut out) (&mut buf) ' '
  putHex (&mut out) (&mut buf) st.count digits64
  putByte (&mut out) (&mut buf) '\n'
  return flush (&mut out) (&mut buf)

mp def sumsInit (r : &mut SumsRoot) : Unit := do
  let fd := openArg (&mut r.block) 1 0
  if fd ≥ failBit then
    let _ := sysExit 1
  else
    sumsStart (&mut r.sums) fd
    Output.start (&mut r.out) 1

mp def sumsStep (r : &mut SumsRoot) : Unit := do
  match absorb (&mut r.sums) (&mut r.block) with
  | ok n =>
    if n == 0 then
      let written := report (&r.sums) (&mut r.out) (&mut r.outBuf)
      let _ := sysExit (if written then 0 else 1)
  | err _ =>
    let _ := sysExit 1

mp program sums units [Millipede.Lib.Bytes, Millipede.Examples.Ipv4, Millipede.Examples.Udp,
    Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Examples.SumAdler,
    Millipede.Examples.SumFnv, Millipede.Examples.SumHex]
  (root : SumsRoot) init sumsInit step sumsStep invariant fun _ => True

end Millipede.Examples.Sums

mp unit
