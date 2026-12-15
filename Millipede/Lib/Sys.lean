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
`read`, `write`, `close`, `socket`, `connect`, `sendto`, `bind` and `exit`. macOS and Windows
offer `read`, `write` and `exit`. Opening a path and receiving a datagram with its sender are C
functions, because `openat` takes a path ended by a zero byte rather than a length and
`recvfrom` writes the sender's address length through a pointer, neither of which is a slice; the
C functions are in `scripts/examples/sys.c`, written with raw Linux system calls. `openAt`
opens a path of at most 255 bytes relative to the working directory, and a program reads its
command line by opening `/proc/self/cmdline`, whose arguments each end with a zero byte.
`clockGet` reads a clock with `clock_gettime`, which writes a `timespec` through a pointer with
no length, so it is a C function too. So are `fdPoll`, which takes a count of 8-byte records
rather than a length in bytes, `fdIoctl`, whose pointer has a length that only the request
implies, and `fdNonblock`, which reads and sets a descriptor's flags with two calls of `fcntl`.

The word-answering forms `sysSocket`, `sysBind`, `sysSendTo`, `recvFrom` and `sysExit` remain for
the UDP echo server, `cat` and `sums`, in which an error reads as a number of at least `2^63`.
-/

set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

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

end Millipede.Lib.Sys

mp unit
