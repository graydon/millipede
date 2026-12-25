module

public import Millipede.Meta

/-!
# System calls that move buffers

The externs a program uses to read and write files and sockets a buffer at a time. Each moves a
byte slice, which crosses the call as the word of its address and the word of its length, so
`fdRead fd (&mut buf[0...<n])` is the system call `read(fd, buf, n)`. The triple `mp extern`
proves of each states the event exactly: the bytes of every shared slice it passes, and, for an
exclusive slice, that the slice afterwards holds the answer's bytes from its front, as
`Core.layBytes` lays them. Each answers an `Int64`, which is whatever the system answers, and
Linux answers an error as its negated number, so a program tests `r < 0` before it converts a
count with `r.toUsize` or a descriptor with `r.toUInt64`.

The system calls are those `SyscallSpec.linux` models with their buffers, on every Linux target:
`read`, `write`, `close`, `socket`, `connect`, `sendto`, `bind`, `exit` and `exit_group`. macOS and
Windows offer `read`, `write` and `exit`, and `exit_group` on macOS. Opening a path and receiving a
datagram with its sender are C functions, because `openat` takes a path ended by a zero byte rather
than a length and `recvfrom` writes the sender's address length through a pointer, neither of which
is a slice; the C functions are in `scripts/examples/sys.c`, written with raw Linux system calls.
`openAt` opens a path of at most 255 bytes relative to the working directory, and a program reads
its command line by opening `/proc/self/cmdline`, whose arguments each end with a zero byte.
`clockGet` reads a clock with `clock_gettime`, which writes a `timespec` through a pointer with
no length, so it is a C function too. So are `fdPoll`, which takes a count of 8-byte records
rather than a length in bytes, `fdIoctl`, whose pointer has a length that only the request
implies, and `fdNonblock`, which reads and sets a descriptor's flags with two calls of `fcntl`.

The `try*` wrappers convert raw `Int64` returns into linear `Result Int64` values with verified
bounds and event provenance, while `sockaddrIn`, `pollfdSet`, `pollfdRevents`, `pollOne` and
`readClockMillis` pack and decode socket addresses, poll records and monotonic timestamps. The
word-answering forms `sysSocket`, `sysBind`, `sysSendTo`, `recvFrom` and `sysExit` remain for
callers that expect `UInt64` or `usize`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux"

namespace Millipede.Lib.Sys

/- `read(fd, buf, buf.len)`: the number of bytes read into the front of `buf`, 0 at the end of
the input, or a negated error number. -/
mp extern syscall 0 fdRead (fd : UInt64) (buf : &mut [UInt8]) : Int64
/- `write(fd, data, data.len)`: the number of bytes of the front of `data` written, or a negated
error number. -/
mp extern syscall 1 fdWrite (fd : UInt64) (data : &[UInt8]) : Int64
/- `close(fd)`: 0, or a negated error number. -/
mp extern syscall 3 fdClose (fd : UInt64) : Int64
/- `socket(domain, kind, protocol)`: the new socket's descriptor, or a negated error number. -/
mp extern syscall 41 socketOpen (domain : UInt64) (kind : UInt64) (protocol : UInt64) : Int64
/- `connect(fd, addr, addr.len)`, where `addr` holds a socket address such as a `sockaddr_in`: 0,
or a negated error number. -/
mp extern syscall 42 socketConnect (fd : UInt64) (addr : &[UInt8]) : Int64
/- `sendto(fd, data, data.len, fl, addr, addr.len)`: the number of bytes sent, or a negated error
number. -/
mp extern syscall 44 socketSendTo (fd : UInt64) (data : &[UInt8]) (fl : UInt64) (addr : &[UInt8])
    : Int64
/- `bind(fd, addr, addr.len)`: 0, or a negated error number. -/
mp extern syscall 49 socketBind (fd : UInt64) (addr : &[UInt8]) : Int64
/- `exit_group(status)`, which ends every thread of the process. -/
mp extern syscall 231 exitGroup (status : UInt64) : UInt64

/- `openat(AT_FDCWD, path, fl, mode)` with the bytes of `path` followed by a zero byte: the new
descriptor, or a negated error number. A path longer than 255 bytes is refused with
`ENAMETOOLONG`. -/
mp extern c "mp_open" openAt (path : &[UInt8]) (fl : UInt64) (mode : UInt64)
  stack 320 cost 1536 : Int64
/- `recvfrom(fd, buf, buf.len, 0, peer, &len)` with `len` at most `peer.len`: the number of bytes
received into the front of `buf`, with the sender's address at the front of `peer`, or a negated
error number. -/
mp extern c "mp_recvfrom" socketRecvFrom (fd : UInt64) (buf : &mut [UInt8]) (peer : &mut [UInt8])
  stack 64 cost 64 : Int64
/- `clock_gettime(clock, ts)` when `ts` has room for a `timespec`, its seconds and then its
nanoseconds as little-endian words of eight bytes: 0, or a negated error number. -/
mp extern c "mp_clock_gettime" clockGet (clock : UInt64) (ts : &mut [UInt8])
  stack 16 cost 64 : Int64
/- `poll(fds, fds.len / 8, timeout)`, where `fds` holds `struct pollfd` records of 8 bytes, each a
descriptor and the events wanted, and the call writes back the events that happened: the number
of ready descriptors, 0 when `timeout` milliseconds passed, or a negated error number. -/
mp extern c "mp_poll" fdPoll (fds : &mut [UInt8]) (timeout : UInt64) stack 16 cost 64 : Int64
/- `ioctl(fd, request, arg)` when `arg` has room for the 40 bytes of a `struct ifreq`, which the
call may write back: 0, or a negated error number. -/
mp extern c "mp_ioctl" fdIoctl (fd : UInt64) (request : UInt64) (arg : &mut [UInt8])
  stack 16 cost 64 : Int64
/- Make `fd` non-blocking, so that reading it with nothing to read answers `-EAGAIN`: 0, or a
negated error number. -/
mp extern c "mp_nonblock" fdNonblock (fd : UInt64) stack 16 cost 64 : Int64
/- `getrandom(buf, buf.len, flags)`: the number of random bytes written into `buf`, or a negated
error number. -/
mp extern c "mp_getrandom" getRandom (buf : &mut [UInt8]) (fl : UInt64)
  stack 16 cost 64 : Int64

/- `socket(domain, kind, protocol)`: the new socket's descriptor. -/
mp extern syscall 41 sysSocket (domain : UInt64) (kind : UInt64) (protocol : UInt64) : UInt64
/- `sendto(fd, data, data.len, fl, addr, addr.len)`: the number of bytes sent. -/
mp extern syscall 44 sysSendTo (fd : UInt64) (data : &[UInt8]) (fl : UInt64) (addr : &[UInt8])
    : usize
/- `bind(fd, addr, addr.len)`. -/
mp extern syscall 49 sysBind (fd : UInt64) (addr : &[UInt8]) : UInt64
/- `exit(status)`, which ends the process. -/
mp extern syscall 60 sysExit (status : UInt64) : UInt64
/- `recvfrom` as `socketRecvFrom`: the number of bytes received, or a count above any buffer's
length on an error. -/
mp extern c "mp_recvfrom" recvFrom (fd : UInt64) (buf : &mut [UInt8]) (peer : &mut [UInt8])
  stack 64 cost 64 : usize

/-! ## POSIX constants -/

/-- The descriptor of standard input. -/
public abbrev stdinFd : UInt64 := 0
/-- The descriptor of standard output. -/
public abbrev stdoutFd : UInt64 := 1
/-- The descriptor of standard error. -/
public abbrev stderrFd : UInt64 := 2

/-- The IPv4 socket domain `AF_INET`. -/
public abbrev afInet : UInt64 := 2
/-- The byte-stream socket type `SOCK_STREAM`. -/
public abbrev sockStream : UInt64 := 1
/-- The datagram socket type `SOCK_DGRAM`. -/
public abbrev sockDgram : UInt64 := 2
/-- The socket flag `SOCK_NONBLOCK`. -/
public abbrev sockNonblock : UInt64 := 0x800

/-- Open flag for reading only, `O_RDONLY`. -/
public abbrev oRdonly : UInt64 := 0
/-- Open flag for writing only, `O_WRONLY`. -/
public abbrev oWronly : UInt64 := 1
/-- Open flag for reading and writing, `O_RDWR`. -/
public abbrev oRdwr : UInt64 := 2
/-- Open flag to create a missing file, `O_CREAT`. -/
public abbrev oCreat : UInt64 := 0x40
/-- Open flag to truncate an existing file, `O_TRUNC`. -/
public abbrev oTrunc : UInt64 := 0x200
/-- Open flag for non-blocking I/O, `O_NONBLOCK`. -/
public abbrev oNonblock : UInt64 := 0x800

/-- The `poll` event mask for readable data, `POLLIN`. -/
public abbrev pollIn : UInt64 := 1
/-- The `poll` event mask for writable space, `POLLOUT`. -/
public abbrev pollOut : UInt64 := 4

/-- The monotonic clock identifier `CLOCK_MONOTONIC`. -/
public abbrev clockMonotonic : UInt64 := 1

/-- The negated Linux I/O error number `-EIO`. -/
public abbrev errIo : Int64 := -5
/-- The negated Linux non-blocking error number `-EAGAIN`. -/
public abbrev errAgain : Int64 := -11
/-- The negated Linux invalid-argument error number `-EINVAL`. -/
public abbrev errInvalid : Int64 := -22

/-! ## Verified system call wrappers -/

/- Open `path` relative to the working directory, returning its descriptor or a negated errno. -/
public mp def tryOpen (path : &[UInt8]) (fl : UInt64) (mode : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_open" ∧ e.call.bytesIn = path.toList :
    Result Int64 UInt64 := do
  let r := openAt path fl mode
  if r < 0 then
    return err r
  return ok r.toUInt64

/- Close `fd`, returning `ok ()` when `close` answers 0 or a negated errno. -/
public mp def tryClose (fd : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 3 : Result Int64 Unit := do
  let r := fdClose fd
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Create a socket, returning its descriptor or a negated errno. -/
public mp def trySocket (domain : UInt64) (kind : UInt64) (protocol : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 41 : Result Int64 UInt64 := do
  let r := socketOpen domain kind protocol
  if r < 0 then
    return err r
  return ok r.toUInt64

/- Bind `fd` to the socket address `addr`, returning `ok ()` on 0 or a negated errno. -/
public mp def tryBind (fd : UInt64) (addr : &[UInt8])
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 49 ∧ e.call.bytesIn = addr.toList :
    Result Int64 Unit := do
  let r := socketBind fd addr
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Connect `fd` to the socket address `addr`, returning `ok ()` on 0 or a negated errno. -/
public mp def tryConnect (fd : UInt64) (addr : &[UInt8])
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 42 ∧ e.call.bytesIn = addr.toList :
    Result Int64 Unit := do
  let r := socketConnect fd addr
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Send `data` on `fd` to `addr`, returning the byte count at most `data.len` or a negated errno. -/
public mp def trySendTo (fd : UInt64) (data : &[UInt8]) (fl : UInt64) (addr : &[UInt8])
    ensures (∀ n, result = ok n → n ≤ data.len) ∧
      ∃ e, events = [e] ∧ e.call.name = .syscall 44 ∧ e.call.bytesIn = data.toList ++ addr.toList :
    Result Int64 usize := do
  let r := socketSendTo fd data fl addr
  if r < 0 then
    return err r
  if r > data.len.toInt64 then
    return err errIo
  return ok r.toUsize

/- Mark `fd` non-blocking, returning `ok ()` on 0 or a negated errno. -/
public mp def tryNonblock (fd : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_nonblock" : Result Int64 Unit := do
  let r := fdNonblock fd
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Fill the first `len` bytes of `buf` with random bytes via `getrandom`, returning `len` or a
negated errno. -/
public mp def tryGetRandom (buf : &mut Arr UInt8 96) (len : usize) (fl : UInt64) requires
    len ≤ 96 ensures (∀ n, result = ok n → n = len.toInt64) ∧
      Trace.Always (Trace.Calls (.cfn "mp_getrandom")) events : Result Int64 Int64 := do
  let mut off : usize := 0
  let mut errCode : Int64 := 0
  for _ in 0...<96
      invariant _ _ => off' ≤ len ∧ Trace.Always (Trace.Calls (.cfn "mp_getrandom")) events do
    if errCode == 0 && off < len then
      let r := getRandom (&mut buf[off...<len]) fl
      if r < 0 then
        errCode := r
      else if r == 0 || r > (len - off).toInt64 then
        errCode := errIo
      else
        off := off + r.toUsize
  if errCode != 0 then
    return err errCode
  if off == len then
    return ok off.toInt64
  return err errIo

/- Encode an IPv4 `sockaddr_in` for `ip0.ip1.ip2.ip3` and `port` into `addr`. -/
set_option mp.autoProve false in
public mp def sockaddrIn (ip0 : UInt8) (ip1 : UInt8) (ip2 : UInt8) (ip3 : UInt8) (port : UInt64)
    (addr : &mut Arr UInt8 16) requires port < 65536
    ensures addr'.toList.map UInt8.toNat =
      [2, 0, port / 256, port % 256, ip0, ip1, ip2, ip3, 0, 0, 0, 0, 0, 0, 0, 0] : Unit := do
  addr := #v[2, 0, (port / 256).toUInt8, (port % 256).toUInt8, ip0, ip1, ip2, ip3,
    0, 0, 0, 0, 0, 0, 0, 0]

mp prove sockaddrIn by
  mp_vcgen
  all_goals simp_all [sockaddrIn.Pre, sockaddrIn.Post, UInt64.toNat_toUInt8,
    UInt64.toNat_div, UInt64.toNat_mod] <;> omega

/- Write the 8-byte `struct pollfd` for `fd` and `events` at record index `slot` of `fds`. -/
public mp def pollfdSet (fds : &mut [UInt8]) (slot : usize) (fd : UInt64) (events : UInt64)
    requires slot * 8 + 8 ≤ fds.len : Unit := do
  let off := slot * 8
  fds[off] := (fd % 256).toUInt8
  fds[off + 1] := ((fd >>> 8) % 256).toUInt8
  fds[off + 2] := ((fd >>> 16) % 256).toUInt8
  fds[off + 3] := ((fd >>> 24) % 256).toUInt8
  fds[off + 4] := (events % 256).toUInt8
  fds[off + 5] := ((events >>> 8) % 256).toUInt8
  fds[off + 6] := 0
  fds[off + 7] := 0

/- Read the 16-bit `revents` field from record index `slot` of `fds`. -/
public mp def pollfdRevents (fds : &[UInt8]) (slot : usize) requires slot * 8 + 8 ≤ fds.len
    ensures result < 65536 : UInt64 := do
  let off := slot * 8
  fds[off + 6].toUInt64 + fds[off + 7].toUInt64 * 256

/- Poll a single descriptor `fd` for `eventsWanted` up to `timeout` ms, writing its `revents`
into `reventsOut` and returning whether it became ready. -/
public mp def pollOne (fd : UInt64) (eventsWanted : UInt64) (timeout : UInt64)
    (reventsOut : &mut UInt64)
    ensures (result = ok false → reventsOut' = 0) ∧ reventsOut' < 65536 ∧
      ∃ e, events = [e] ∧ e.call.name = .cfn "mp_poll" : Result Int64 Bool := do
  let mut fds : Arr UInt8 8 := .replicate _ 0
  pollfdSet (&mut fds[0...<8]) 0 fd eventsWanted
  let r := fdPoll (&mut fds[0...<8]) timeout
  if r < 0 then
    reventsOut := 0
    return err r
  if r == 0 then
    reventsOut := 0
    return ok false
  if r == 1 then
    reventsOut := pollfdRevents (&fds[0...<8]) 0
    return ok true
  reventsOut := 0
  return err errIo

/- Read `clock` into `now` in milliseconds, returning `ok ()` or a negated errno. -/
public mp def readClockMillis (clock : UInt64) (now : &mut UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_clock_gettime" : Result Int64 Unit := do
  let mut tsp : Arr UInt8 16 := .replicate _ 0
  let r := clockGet clock (&mut tsp[0...<16])
  if r != 0 then
    return err (if r < 0 then r else errInvalid)
  let secs := tsp[0].toUInt64 ||| (tsp[1].toUInt64 <<< 8) ||| (tsp[2].toUInt64 <<< 16) ||| (tsp[3].toUInt64 <<< 24) |||
    (tsp[4].toUInt64 <<< 32) ||| (tsp[5].toUInt64 <<< 40) ||| (tsp[6].toUInt64 <<< 48) ||| (tsp[7].toUInt64 <<< 56)
  let nsec := tsp[8].toUInt64 ||| (tsp[9].toUInt64 <<< 8) ||| (tsp[10].toUInt64 <<< 16) ||| (tsp[11].toUInt64 <<< 24) |||
    (tsp[12].toUInt64 <<< 32) ||| (tsp[13].toUInt64 <<< 40) ||| (tsp[14].toUInt64 <<< 48) ||| (tsp[15].toUInt64 <<< 56)
  now := secs *% 1000 +% nsec / 1000000
  return ok ()

end Millipede.Lib.Sys

mp unit
