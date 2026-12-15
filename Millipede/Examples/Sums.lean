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
  block : Arr UInt8 4096
  /-- the buffer of standard output -/
  outBuf : Arr UInt8 4096
  deriving Data

/- Start the checksums of `fd`. -/
mp def sumsStart (st : &mut Sums) (fd : UInt64) : Unit := do
  st.fd := fd
  st.crc := 0xFFFFFFFF
  adlerStart (&mut st.adler)
  st.fnv := 0xcbf29ce484222325
  st.count := 0

/- Read one block into `block` and add it to the checksums: the number of bytes read, 0 at the
end of the input, or more than 4096 on an error. -/
mp def absorb (st : &mut Sums) (block : &mut Arr UInt8 4096) : usize := do
  let r := fdRead st.fd (&mut block[0...<4096])
  if r == 0 then
    return 0
  if r < 0 || r > 4096 then
    return 4097
  let n := r.toUsize
  let tab := Udp.crcTab.make ()
  st.crc := Udp.crc32 (&tab) (&block[0...<n]) st.crc
  adlerUpdate (&mut st.adler) (&block[0...<n])
  st.fnv := fnvUpdate st.fnv (&block[0...<n])
  st.count := st.count +% n.toUInt64
  return n

/- Write the line of the checksums to `out` and flush it: whether it was written. -/
mp def report (st : &Sums) (out : &mut Output) (buf : &mut Arr UInt8 4096) : Bool := do
  putHex (&mut out) (&mut buf) (st.crc ^^^ 0xFFFFFFFF) 8
  putByte (&mut out) (&mut buf) 32
  putHex (&mut out) (&mut buf) (adlerValue (&st.adler)) 8
  putByte (&mut out) (&mut buf) 32
  putHex (&mut out) (&mut buf) st.fnv 16
  putByte (&mut out) (&mut buf) 32
  putHex (&mut out) (&mut buf) st.count 16
  putByte (&mut out) (&mut buf) 10
  return flush (&mut out) (&mut buf)

mp def sumsInit (r : &mut SumsRoot) : Unit := do
  let fd := openArg (&mut r.block) 1 0
  if fd ≥ 0x8000000000000000 then
    let _ := sysExit 1
  else
    sumsStart (&mut r.sums) fd
    Output.start (&mut r.out) 1

mp def sumsStep (r : &mut SumsRoot) : Unit := do
  let n := absorb (&mut r.sums) (&mut r.block)
  if n > 4096 then
    let _ := sysExit 1
  else if n == 0 then
    let ok := report (&r.sums) (&mut r.out) (&mut r.outBuf)
    let _ := sysExit (if ok then 0 else 1)

mp program sums units [Millipede.Lib.Bytes, Millipede.Examples.Ipv4, Millipede.Examples.Udp,
    Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Examples.SumAdler,
    Millipede.Examples.SumFnv, Millipede.Examples.SumHex]
  (root : SumsRoot) init sumsInit step sumsStep invariant fun _ => True

end Millipede.Examples.Sums

mp unit
