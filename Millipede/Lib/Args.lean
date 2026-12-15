module

public import Millipede.Lib.Io

/-!
# The command line

A program reads its command line from the file `/proc/self/cmdline`, which Linux fills with the
arguments, each followed by a zero byte, the program's name first. Reading it needs no support
from the process's start or from the loader model, and the file's bytes reach the program as the
answer of a `read`, an event like any other.

`readCmdline` reads the first 4096 bytes of the command line into a buffer. `argStart` and
`argEnd` find the bounds of an argument in them, and `openArg` opens the path an argument names
for reading, which a tool such as `cat` or `gzip` does with its first argument, and gives a
descriptor the caller names, such as standard input's, when there is no such argument. The
contracts of `readCmdline` and `openArg` say that each of their events opens, reads or closes a
file, `ReadsFile`, so a program's monitor can let them pass.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux"

namespace Millipede.Lib.Args

open Millipede.Lib.Sys

/-- An event that opens, reads or closes a file. -/
@[expose] public def ReadsFile (e : Event) : Prop :=
  e.call.name = .cfn "mp_open" ∨ e.call.name = .syscall 0 ∨ e.call.name = .syscall 3

/- Read the command line into the front of `buf`: the number of bytes read, at most 4096, and 0
when the file cannot be opened. -/
attribute [local grind =] ReadsFile Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
mp def readCmdline (buf : &mut Arr UInt8 4096)
    ensures result ≤ 4096 ∧ Trace.Always ReadsFile events : usize := do
  let path : Arr UInt8 18 :=
    #v[47, 112, 114, 111, 99, 47, 115, 101, 108, 102, 47, 99, 109, 100, 108, 105, 110, 101]
  let r := openAt (&path[0...<18]) 0 0
  if r < 0 then
    return 0
  let fd := r.toUInt64
  let mut len : usize := 0
  let mut ended := false
  for _ in 0...<4096 invariant _ _ => len' ≤ 4096 ∧ Trace.Always ReadsFile events do
    if !ended && len < 4096 then
      let n := fdRead fd (&mut buf[len...<4096])
      if n ≤ 0 || n > (4096 - len).toInt64 then
        ended := true
      else
        len := len + n.toUsize
  let _ := fdClose fd
  return len

/- Where argument `index` of the command line held in the first `len` bytes of `buf` starts: the
offset after the `index`-th zero byte, or `len` when there are fewer arguments. -/
mp def argStart (buf : &Arr UInt8 4096) (len : usize) (index : UInt64)
    requires len ≤ 4096 ensures result ≤ len : usize := do
  if index == 0 then
    return 0
  let mut seen : UInt64 := 0
  let mut start := len
  for i in 0...<4096 invariant _ _ => start' ≤ len do
    if seen != index && i < len then
      if buf[i] == 0 then
        seen := seen +% 1
        if seen == index then
          start := i + 1
  return start

/- Where the argument that starts at `start` ends: the offset of the first zero byte at or after
`start` in the first `len` bytes of `buf`, or `len`. -/
mp def argEnd (buf : &Arr UInt8 4096) (len : usize) (start : usize)
    requires start ≤ len ∧ len ≤ 4096 ensures start ≤ result ∧ result ≤ len : usize := do
  let mut stop := len
  for i in 0...<4096 invariant _ _ => start ≤ stop' ∧ stop' ≤ len do
    if start ≤ i && i < stop then
      if buf[i] == 0 then
        stop := i
  return stop

/- Open for reading the path that argument `index` of the command line names, with `buf` to hold
the command line: the descriptor, or `absent` when there is no such argument. -/
attribute [local grind =] ReadsFile in
mp def openArg (buf : &mut Arr UInt8 4096) (index : UInt64) (absent : UInt64)
    ensures Trace.Always ReadsFile events : UInt64 := do
  let len := readCmdline (&mut buf)
  let start := argStart (&buf) len index
  if start ≥ len then
    return absent
  let stop := argEnd (&buf) len start
  return bitsToUInt64 (openAt (&buf[start...<stop]) 0 0)

end Millipede.Lib.Args

mp unit
