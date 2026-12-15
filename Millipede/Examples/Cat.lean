module

public import Millipede.Lib.Args

/-!
# A `cat` that copies a block at a time

`cat` copies its input to standard output in blocks of 4096 bytes. The input is the file its
first argument names, or standard input when it has none. `catInit` opens the input, and each
`catStep` reads one block with a single `read` and writes it with `writeAll`, so the program makes
one system call for each block rather than one for each byte. It exits with status 0 at the end of
the input, and with 1 when the input cannot be opened or a read or write fails.

The root holds the input's descriptor and the block. A step passes the block to `copyBlock` by
reference, which slices it for the read and for the write.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux"

namespace Millipede.Examples.Cat

open Millipede.Lib.Sys Millipede.Lib.Io Millipede.Lib.Args

/-- The bytes `cat` copies at a time. -/
public abbrev blockLen : Nat := 4096

/-- The bit of a word that `openArg` sets in a result that is not a descriptor. -/
public abbrev failBit : UInt64 := 0x8000000000000000

/-- The descriptor of standard output. -/
public abbrev stdoutFd : UInt64 := 1

/-- The root of `cat`. This is data. -/
public structure CatRoot where
  /-- the descriptor of the input -/
  fd : UInt64
  /-- the block read and then written -/
  block : Arr UInt8 blockLen
  deriving Data

mp def catInit (r : &mut CatRoot) : Unit := do
  r.fd := openArg (&mut r.block) 1 0
  if r.fd ≥ failBit then
    let _ := sysExit 1

/- Copy one block of `fd` to standard output through `block`, and exit at the end of the input or
on an error. -/
mp def copyBlock (fd : UInt64) (block : &mut Arr UInt8 blockLen) : Unit := do
  let n := fdRead fd (&mut block[0...<blockLen])
  -- `n` is an `Int64`, which the size `blockLen` is not, so the bound is written as a numeral
  if n == 0 then
    let _ := sysExit 0
  else if n < 0 || n > 4096 then
    let _ := sysExit 1
  else
    let written := writeAll stdoutFd (&block[0...<n.toUsize])
    if !written then
      let _ := sysExit 1

mp def catStep (r : &mut CatRoot) : Unit := do
  copyBlock r.fd (&mut r.block)

mp program cat units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args]
  (root : CatRoot) init catInit step catStep invariant fun _ => True

end Millipede.Examples.Cat

mp unit
