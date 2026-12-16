module

public import Millipede.Lib.Args

/-!
# A UDP echo server

`udpEcho PORT` binds a UDP socket to port `PORT` of the loopback address 127.0.0.1 and sends each
datagram it receives, of up to 1536 bytes, back to its sender. An empty datagram ends it with
status 0. It exits with status 2 when its argument is not a port from 1 to 65535, and with 1 when
the socket cannot be bound or a receive fails.

`udpEchoInit` reads the port from the command line with the helpers of `Millipede.Lib.Args`,
makes the socket with the system calls `socket` and `bind`, and keeps its descriptor in the root.
Each `udpEchoStep` receives one datagram with the C function `socketRecvFrom`, which also gives the
sender's address, and answers it with the system call `sendto` to that address. Each extern answers
an `Int64`, negative on an error.

The monitor `echoProtocol` steps on these bulk events: a receive moves it to answering, a send
moves it back to waiting, and after a receive it accepts the exit in place of the send. The
contract of `echoOnce` says that the monitor runs over each step's events from waiting to waiting,
or to closed when the step exits, which `monitor_step` and `grind` prove from the triples of the
two externs.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux"

namespace Millipede.Examples.UdpEcho

open Millipede.Lib.Sys Millipede.Lib.Args

/-- The root of `udpEcho`. This is data. -/
public structure EchoRoot where
  /-- the socket's descriptor -/
  fd : UInt64
  /-- the datagram received and sent back -/
  datagram : Arr UInt8 1536
  /-- the address of the datagram's sender, a `sockaddr_in` -/
  peer : Arr UInt8 16
  /-- the command line -/
  line : Arr UInt8 4096
  deriving Data

/-- The phase of the echo protocol: waiting for a datagram, answering one, or closed by the exit.
This is proof-only data. -/
public inductive EchoPhase where
  /-- before a receive -/
  | waiting
  /-- after a receive, before its answer -/
  | answering
  /-- after the exit -/
  | closed

/-- The echo protocol as a monitor: a receive is answered by one send, or by the exit. -/
@[expose] public def echoProtocol : Trace.Monitor EchoPhase where
  start := .waiting
  step phase e :=
    match phase with
    | .waiting => if e.call.name = .cfn "mp_recvfrom" then some .answering else none
    | .answering =>
      if e.call.name = .syscall 44 then some .waiting
      else if e.call.name = .syscall 60 then some .closed
      else none
    | .closed => none

/- The number written in decimal in bytes `start` to `stop` of `buf`, or 0 when one of them is not
a digit or the number is larger than 65535. -/
mp def parsePort (buf : &Arr UInt8 4096) (start : usize) (stop : usize) ensures result < 65536 :
    UInt64 := do
  let mut port : UInt64 := 0
  let mut ok := start < stop
  for i in 0...<4096 do
    if ok && start ≤ i && i < stop then
      let d := buf[i]
      if d < 48 || d > 57 || port > 6553 then
        ok := false
      else
        port := port * 10 + (d - 48).toUInt64
  if !ok || port > 65535 then
    return 0
  return port

/- The socket bound to `port` of 127.0.0.1, or a negative number on an error. -/
mp def bindLoopback (port : UInt64) requires port < 65536 : Int64 := do
  let fd := socketOpen 2 2 0
  if fd < 0 then
    return fd
  let addr : Arr UInt8 16 := #v[2, 0, (port / 256).toUInt8, (port % 256).toUInt8, 127, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0]
  let bound := socketBind fd.toUInt64 (&addr[0...<16])
  if bound != 0 then
    return -1
  return fd

public mp def udpEchoInit (r : &mut EchoRoot) : Unit := do
  let len := readCmdline (&mut r.line)
  let start := argStart (&r.line) len 1
  let stop := argEnd (&r.line) len start
  let port := parsePort (&r.line) start stop
  if port == 0 then
    let _ := sysExit 2
  else
    let fd := bindLoopback port
    if fd < 0 then
      let _ := sysExit 1
    else
      r.fd := fd.toUInt64

/- Receive one datagram on `fd` and send it back to its sender. -/
mp def echoOnce (fd : UInt64) (datagram : &mut Arr UInt8 1536) (peer : &mut Arr UInt8 16)
    ensures echoProtocol.run .waiting events = some .waiting ∨
      echoProtocol.run .waiting events = some .closed : Unit := do
  let n := socketRecvFrom fd (&mut datagram[0...<1536]) (&mut peer[0...<16])
  if n == 0 then
    let _ := sysExit 0
  else if n < 0 || n > 1536 then
    let _ := sysExit 1
  else
    let _ := socketSendTo fd (&datagram[0...<n.toUsize]) 0 (&peer[0...<16])

public mp def udpEchoStep (r : &mut EchoRoot) : Unit := do
  echoOnce r.fd (&mut r.datagram) (&mut r.peer)

mp program udpEcho units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args]
  (root : EchoRoot) init udpEchoInit step udpEchoStep invariant fun _ => True

end Millipede.Examples.UdpEcho

mp unit
