module

public import Millipede.Examples.MeterLog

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

/-- The root of `meter`: the bytes read and the counts of each kind. This is data. -/
public structure MeterRoot where
  /-- the number of bytes read, wrapping -/
  seen : UInt64
  /-- the counts of control bytes, printable bytes and bytes above 126, wrapping -/
  counts : Arr UInt64 3
  deriving Data

mp extern c "mp_readbyte" meterRead (fd : UInt64) effects [stdio.in] stack 32 cost 64 : UInt64
mp extern syscall 60 meterExit (status : UInt64) effects [proc] : UInt64

-- Log the three counters, one record each.
mp def flush (log : &Cap "log.out") (r : &MeterRoot) : Unit := do
  for i in 0...<3 do
    logRecord (&log) 35 r.counts[i]

mp def meterInit (r : &mut MeterRoot) : Unit := do
  r.seen := 0

mp def meterStep (r : &mut MeterRoot) (input : &Cap "stdio.in") (log : &Cap "log.out")
    (proc : &Cap "proc") effects [stdio.in, log.out, proc] events [log.out ≤ 16] : Unit := do
  let c := meterRead 0
  if c > 255 then
    flush (&log) (&r)
    let _ := meterExit (r.seen % 256)
  else
    if r.seen % 64 == 63 then
      flush (&log) (&r)
    logRecord (&log) 66 c
    r.seen := r.seen +% 1
    if c < 32 then
      r.counts[0] := r.counts[0] +% 1
    else if c < 127 then
      r.counts[1] := r.counts[1] +% 1
    else
      r.counts[2] := r.counts[2] +% 1

example : flush.budgets = [("log.out", 12), ("log", 12)] := rfl

/-- error: the declared budget 4 of `log.out` events is below the inferred bound 256 -/
#guard_msgs in
mp def dumpRecords (log : &Cap "log.out") (bytes : &Arr UInt8 64) events [log.out ≤ 4] :
    Unit := do
  for i in 0...<64 do
    logRecord (&log) 66 bytes[i].toUInt64

mp program meter units [Millipede.Examples.MeterLog]
  (root : MeterRoot) init meterInit step meterStep invariant fun _ => True

end Millipede.Examples.Meter

mp unit
