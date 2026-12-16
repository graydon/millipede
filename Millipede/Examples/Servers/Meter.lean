module

public import Millipede.Examples.Servers.MeterLog

/-!
# A metrics writer with a budget per step

`meter` reads its input one byte per step and counts the control bytes, the printable bytes and
the bytes above 126. Every 64th step logs the three counters, each step logs the byte as a record,
and at the end of the input it logs the counters and exits with the number of bytes read, modulo
256. Its records go through `logRecord` of `MeterLog`, whose declared budget of four `log.out`
events is all that this module reads of it.

`flush` logs three records in a loop, so its inferred budget is three times four, and `meterStep`
declares `events [log.out ≤ 16]`: a record of the byte and possibly a flush. Whatever the input,
one step writes at most 16 log events, which `Link.Headline.events_within` carries to the
machine. `dumpRecords`, which would log a record for each byte of a 64-byte buffer under a
budget of four, is refused, because its loop multiplies the budget of `logRecord` by 64.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Meter

/-- The kinds of byte that `meter` counts: control bytes, printable bytes and bytes above 126. -/
public abbrev kinds : Nat := 3

/-- The index of the count of control bytes, those below the space. -/
public abbrev controlKind : Nat := 0

/-- The index of the count of printable bytes, from the space up to `~`. -/
public abbrev printableKind : Nat := 1

/-- The index of the count of the bytes from DEL up. -/
public abbrev highKind : Nat := 2

/-- The steps between two logs of the counters. -/
public abbrev flushEvery : UInt64 := 64

/-- The tag of a record that logs a counter, the byte of `#`. -/
public abbrev countTag : UInt64 := 35

/-- The tag of a record that logs a byte read, the byte of `B`. -/
public abbrev byteTag : UInt64 := 66

/-- The descriptor of standard input. -/
public abbrev stdinFd : UInt64 := 0

/-- What `meterRead` gives at the end of input, one more than the largest byte. -/
public abbrev endOfInput : UInt64 := 256

/-- The status `meter` exits with is its count of bytes modulo this. -/
public abbrev statusRange : UInt64 := 256

/-- The root of `meter`: the bytes read and the counts of each kind. This is data. -/
public structure MeterRoot where
  /-- the number of bytes read, wrapping -/
  seen : UInt64
  /-- the counts of control bytes, printable bytes and bytes above 126, wrapping -/
  counts : Arr UInt64 kinds
  deriving Data

mp extern c "mp_readbyte" meterRead (fd : UInt64) effects [stdio.in] stack 32 cost 64 : UInt64
mp extern syscall 60 meterExit (status : UInt64) effects [proc] : UInt64

-- Log the three counters, one record each.
mp def flush (log : &Cap "log.out") (r : &MeterRoot) : Unit := do
  for i in 0...<kinds do
    logRecord (&log) countTag r.counts[i]

public mp def meterInit (r : &mut MeterRoot) : Unit := do
  r.seen := 0

public mp def meterStep (r : &mut MeterRoot) (input : &Cap "stdio.in") (log : &Cap "log.out")
    (proc : &Cap "proc") effects [stdio.in, log.out, proc] events [log.out ≤ 16] : Unit := do
  let c := meterRead stdinFd
  if c ≥ endOfInput then
    flush (&log) (&r)
    let _ := meterExit (r.seen % statusRange)
  else
    if (r.seen +% 1) % flushEvery == 0 then
      flush (&log) (&r)
    logRecord (&log) byteTag c
    r.seen := r.seen +% 1
    if c < ' ' then
      r.counts[controlKind] := r.counts[controlKind] +% 1
    else if c ≤ '~' then
      r.counts[printableKind] := r.counts[printableKind] +% 1
    else
      r.counts[highKind] := r.counts[highKind] +% 1

example : flush.budgets = [("log.out", 12), ("log", 12)] := rfl

/-- error: the declared budget 4 of `log.out` events is below the inferred bound 256 -/
#guard_msgs in
mp def dumpRecords (log : &Cap "log.out") (bytes : &Arr UInt8 64) events [log.out ≤ 4] :
    Unit := do
  for i in 0...<64 do
    logRecord (&log) byteTag bytes[i].toUInt64

mp program meter units [Millipede.Examples.Servers.MeterLog]
  (root : MeterRoot) init meterInit step meterStep invariant fun _ => True

end Millipede.Examples.Meter

mp unit
