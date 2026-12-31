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
/- `lseek(fd, offset, whence)`: the new file offset, or a negated error number. -/
mp extern syscall 8 fdLseek (fd : UInt64) (offset : UInt64) (whence : UInt64) : Int64
/- `pread64(fd, buf, buf.len, offset)`: bytes read, or a negated error number. -/
mp extern syscall 17 fdPread (fd : UInt64) (buf : &mut [UInt8]) (offset : UInt64) : Int64
/- `pwrite64(fd, data, data.len, offset)`: bytes written, or a negated error number. -/
mp extern syscall 18 fdPwrite (fd : UInt64) (data : &[UInt8]) (offset : UInt64) : Int64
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
/- `listen(fd, backlog)`: 0, or a negated error number. -/
mp extern syscall 50 socketListen (fd : UInt64) (backlog : UInt64) : Int64
/- `getdents64(fd, buf, buf.len)`: bytes read into `buf`, 0 at end, or a negated error number. -/
mp extern syscall 217 getdents64 (fd : UInt64) (buf : &mut [UInt8]) : Int64
/- `exit_group(status)`, which ends every thread of the process. -/
mp extern syscall 231 exitGroup (status : UInt64) : UInt64
/- `dup3(oldfd, newfd, flags)`: `newfd`, or a negated error number. -/
mp extern syscall 292 sysDup3 (oldfd : UInt64) (newfd : UInt64) (fl : UInt64) : Int64
/- `getrandom(buf, buf.len, flags)`: the number of random bytes written into `buf`, or a negated
error number. -/
mp extern syscall 318 getRandom (buf : &mut [UInt8]) (fl : UInt64) : Int64

/- `openat(AT_FDCWD, path, fl, mode)` with the bytes of `path` followed by a zero byte: the new
descriptor, or a negated error number. A path longer than 255 bytes is refused with
`ENAMETOOLONG`, and an embedded NUL byte is refused with `EINVAL`. -/
mp extern c "mp_open" openAt (path : &[UInt8]) (fl : UInt64) (mode : UInt64)
  stack 320 cost 1536 : Int64
/- `openat2(dirfd, path, &how, sizeof(how))` with `RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS`,
refusing paths longer than 255 bytes (`ENAMETOOLONG`), embedded NUL bytes (`EINVAL`), and any
traversal or symlink escape outside `dirfd`. -/
mp extern c "mp_open_beneath" openBeneath (dirfd : UInt64) (path : &[UInt8]) (fl : UInt64)
  (mode : UInt64) stack 352 cost 1536 : Int64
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
/- `accept(fd, peer, &len)` with `len` at most `peer.len`: the accepted descriptor, or a negated
error number. -/
mp extern c "mp_accept" socketAccept (fd : UInt64) (peer : &mut [UInt8])
  stack 32 cost 64 : Int64
/- `setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &1, 4)`: 0, or a negated error number. -/
mp extern c "mp_setsockopt_reuseaddr" socketReuseAddr (fd : UInt64)
  stack 16 cost 64 : Int64
/- `fstat(fd, &st)` packing `(st_size:8, st_mode:4, st_mtime:4)` into `out16`: 0, or a negated
error number. -/
mp extern c "mp_fstat_size" fdFstatSize (fd : UInt64) (out16 : &mut [UInt8])
  stack 192 cost 128 : Int64
/- `newfstatat(AT_FDCWD, path, &st, AT_SYMLINK_NOFOLLOW)` packing `(size:8, mode:4, mtime:4)`
into `out16`: 0, or a negated error number. -/
mp extern c "mp_lstat_path" lstatPath (path : &[UInt8]) (out16 : &mut [UInt8])
  stack 448 cost 1536 : Int64
/- `mkdirat(AT_FDCWD, path, mode)`: 0, or a negated error number. -/
mp extern c "mp_mkdirat" mkdirAt (path : &[UInt8]) (mode : UInt64)
  stack 320 cost 1536 : Int64
/- `unlinkat(AT_FDCWD, path, fl)`: 0, or a negated error number. -/
mp extern c "mp_unlinkat" unlinkAt (path : &[UInt8]) (fl : UInt64)
  stack 320 cost 1536 : Int64
/- `renameat(AT_FDCWD, oldPath, AT_FDCWD, newPath)`: 0, or a negated error number. -/
mp extern c "mp_renameat" renameAt (oldPath : &[UInt8]) (newPath : &[UInt8])
  stack 576 cost 2048 : Int64
/- `openat2(dirfd, path, O_PATH | O_NOFOLLOW, RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` followed by
`newfstatat(fd, "", &st, AT_EMPTY_PATH)`, packing `(size:8, mode:4, mtime:4)` into `out16`. -/
mp extern c "mp_lstat_beneath" lstatBeneath (dirfd : UInt64) (path : &[UInt8])
  (out16 : &mut [UInt8]) stack 512 cost 1536 : Int64
/- `mkdirat` on the parent directory resolved beneath `dirfd` with `RESOLVE_BENEATH |
RESOLVE_NO_SYMLINKS`: 0, or a negated error number. -/
mp extern c "mp_mkdir_beneath" mkdirBeneath (dirfd : UInt64) (path : &[UInt8]) (mode : UInt64)
  stack 640 cost 1536 : Int64
/- `unlinkat` on the parent directory resolved beneath `dirfd` with `RESOLVE_BENEATH |
RESOLVE_NO_SYMLINKS`: 0, or a negated error number. -/
mp extern c "mp_unlink_beneath" unlinkBeneath (dirfd : UInt64) (path : &[UInt8]) (fl : UInt64)
  stack 640 cost 1536 : Int64
/- `renameat` with both parent directories resolved beneath `dirfd` with `RESOLVE_BENEATH |
RESOLVE_NO_SYMLINKS`: 0, or a negated error number. -/
mp extern c "mp_rename_beneath" renameBeneath (dirfd : UInt64) (oldPath : &[UInt8])
  (newPath : &[UInt8]) stack 960 cost 2048 : Int64
/- `fork()`: 0 in child, child PID in parent, or a negated error number. -/
mp extern c "mp_fork" sysFork (unused : UInt64)
  stack 16 cost 64 : Int64
/- `setsid()`: new session ID, or a negated error number. -/
mp extern c "mp_setsid" sysSetsid (unused : UInt64)
  stack 16 cost 64 : Int64
/- `ioctl(fd, request, arg)` with scalar `arg`. -/
mp extern c "mp_ioctl_int" fdIoctlInt (fd : UInt64) (request : UInt64) (arg : UInt64)
  stack 16 cost 64 : Int64
/- `wait4(pid, &st, options, NULL)`: child pid, 0 on `WNOHANG`, or a negated error number. -/
mp extern c "mp_wait4" wait4 (pid : UInt64) (statusOut : &mut [UInt8]) (options : UInt64)
  stack 32 cost 64 : Int64
/- `execve("/bin/sh", ...)` (`"/bin/sh"` when `cmd.len == 0`, or `"/bin/sh", "-c", cmd`),
exiting with 127 on failure. -/
mp extern c "mp_exec_sh" execSh (cmd : &[UInt8])
  stack 608 cost 1536 : UInt64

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
/-- Open flag requiring a directory, `O_DIRECTORY`. -/
public abbrev oDirectory : UInt64 := 0x10000
/-- Open flag refusing a trailing symbolic link, `O_NOFOLLOW`. -/
public abbrev oNofollow : UInt64 := 0x20000
/-- `lseek` whence `SEEK_SET`. -/
public abbrev seekSet : UInt64 := 0
/-- `lseek` whence `SEEK_CUR`. -/
public abbrev seekCur : UInt64 := 1
/-- `lseek` whence `SEEK_END`. -/
public abbrev seekEnd : UInt64 := 2
/-- `unlinkat` flag `AT_REMOVEDIR`. -/
public abbrev atRemovedir : UInt64 := 0x200

/-- The `poll` event mask for readable data, `POLLIN`. -/
public abbrev pollIn : UInt64 := 1
/-- The `poll` event mask for writable space, `POLLOUT`. -/
public abbrev pollOut : UInt64 := 4
/-- The `poll` event mask for error condition, `POLLERR`. -/
public abbrev pollErr : UInt64 := 8
/-- The `poll` event mask for hangup, `POLLHUP`. -/
public abbrev pollHup : UInt64 := 16
/-- Open flag `O_NOCTTY` (do not assign controlling terminal). -/
public abbrev oNoctty : UInt64 := 0x100
/-- `ioctl` request `TIOCSPTLCK` (unlock PTY slave). -/
public abbrev tiocsptlck : UInt64 := 0x40045431
/-- `ioctl` request `TIOCGPTN` (query PTY slave number). -/
public abbrev tiocgptn : UInt64 := 0x80045430
/-- `ioctl` request `TIOCSCTTY` (set controlling terminal). -/
public abbrev tiocsctty : UInt64 := 0x540E
/-- `ioctl` request `TIOCSWINSZ` (set terminal window size). -/
public abbrev tiocswinsz : UInt64 := 0x5414
/-- `ioctl` request `TCGETS` (get `termios`). -/
public abbrev tcgets : UInt64 := 0x5401
/-- `ioctl` request `TCSETS` (set `termios`). -/
public abbrev tcsets : UInt64 := 0x5402
/-- `waitpid` option `WNOHANG`. -/
public abbrev wNoHang : UInt64 := 1

/-- The monotonic clock identifier `CLOCK_MONOTONIC`. -/
public abbrev clockMonotonic : UInt64 := 1

/-- The negated Linux I/O error number `-EIO`. -/
public abbrev errIo : Int64 := -5
/-- The negated Linux non-blocking error number `-EAGAIN`. -/
public abbrev errAgain : Int64 := -11
/-- The negated Linux invalid-argument error number `-EINVAL`. -/
public abbrev errInvalid : Int64 := -22

/-! ## Formal `sys.c` shim specification (`SysShimSpec`) -/

private abbrev u64Mod : Nat := 2 ^ 64
private abbrev u64NegEnameTooLong : Nat := u64Mod - 36
private abbrev u64NegEinval : Nat := u64Mod - 22
private abbrev maxPathLen : Nat := 255
public abbrev statBufSize : Nat := 16
private abbrev winsizeBufSize : Nat := 40
private abbrev maxSockAddrLen : Nat := 128
private abbrev maxShellCmdLen : Nat := 511
private abbrev shellCmdErrorExit : Nat := 127

private def pathGuardSpec (e : Event) (len : Nat) (pre : Prop := True) : Prop :=
  (pre → len > maxPathLen → e.answer.result % u64Mod = u64NegEnameTooLong) ∧
  (pre → len ≤ maxPathLen → (0 : UInt8) ∈ e.call.bytesIn →
    e.answer.result % u64Mod = u64NegEinval)

/-- The ABI, length-cap, NUL-guard, and buffer-size contract that every remaining `mp extern c`
shim in `scripts/examples/sys.c` satisfies on x86-64 Linux. -/
public def SysShimSpec (e : Event) : Prop :=
  match e.call.name with
  | .cfn "mp_open" =>
    e.call.args.length = 3 ∧
    e.call.bytesIn.length = e.call.args.headD 0 ∧
    pathGuardSpec e (e.call.args.headD 0)
  | .cfn "mp_open_beneath" =>
    e.call.args.length = 4 ∧
    e.call.bytesIn.length = e.call.args.getD 1 0 ∧
    pathGuardSpec e (e.call.args.getD 1 0)
  | .cfn "mp_recvfrom" =>
    e.call.args.length = 3 ∧
    e.answer.bytesOut.length ≤ e.call.args.getD 1 0 + min (e.call.args.getD 2 0) maxSockAddrLen
  | .cfn "mp_clock_gettime" =>
    e.call.args.length = 2 ∧
    (e.call.args.getD 1 0 < statBufSize → e.answer.result % u64Mod = u64NegEinval)
  | .cfn "mp_poll" =>
    e.call.args.length = 2 ∧
    e.answer.bytesOut.length ≤ e.call.args.headD 0
  | .cfn "mp_ioctl" =>
    e.call.args.length = 3 ∧
    (e.call.args.getD 2 0 < winsizeBufSize → e.answer.result % u64Mod = u64NegEinval)
  | .cfn "mp_nonblock" => e.call.args.length = 1
  | .cfn "mp_accept" => e.call.args.length = 2
  | .cfn "mp_setsockopt_reuseaddr" => e.call.args.length = 1
  | .cfn "mp_fstat_size" =>
    e.call.args.length = 2 ∧
    (e.call.args.getD 1 0 < statBufSize → e.answer.result % u64Mod = u64NegEinval) ∧
    (e.answer.result % u64Mod = 0 → e.answer.bytesOut.length = statBufSize)
  | .cfn "mp_lstat_path" =>
    e.call.args.length = 2 ∧
    e.call.bytesIn.length = e.call.args.headD 0 ∧
    (e.call.args.getD 1 0 < statBufSize → e.answer.result % u64Mod = u64NegEinval) ∧
    pathGuardSpec e (e.call.args.headD 0) (e.call.args.getD 1 0 ≥ statBufSize)
  | .cfn "mp_mkdirat" =>
    e.call.args.length = 2 ∧
    e.call.bytesIn.length = e.call.args.headD 0 ∧
    pathGuardSpec e (e.call.args.headD 0)
  | .cfn "mp_unlinkat" =>
    e.call.args.length = 2 ∧
    e.call.bytesIn.length = e.call.args.headD 0 ∧
    pathGuardSpec e (e.call.args.headD 0)
  | .cfn "mp_renameat" =>
    e.call.args.length = 2 ∧
    e.call.bytesIn.length = e.call.args.headD 0 + e.call.args.getD 1 0 ∧
    (e.call.args.headD 0 > maxPathLen ∨ e.call.args.getD 1 0 > maxPathLen →
      e.answer.result % u64Mod = u64NegEnameTooLong) ∧
    (e.call.args.headD 0 ≤ maxPathLen → e.call.args.getD 1 0 ≤ maxPathLen →
      (0 : UInt8) ∈ e.call.bytesIn → e.answer.result % u64Mod = u64NegEinval)
  | .cfn "mp_lstat_beneath" =>
    e.call.args.length = 3 ∧
    e.call.bytesIn.length = e.call.args.getD 1 0 ∧
    (e.call.args.getD 2 0 < statBufSize → e.answer.result % u64Mod = u64NegEinval) ∧
    pathGuardSpec e (e.call.args.getD 1 0) (e.call.args.getD 2 0 ≥ statBufSize)
  | .cfn "mp_mkdir_beneath" =>
    e.call.args.length = 3 ∧
    e.call.bytesIn.length = e.call.args.getD 1 0 ∧
    pathGuardSpec e (e.call.args.getD 1 0)
  | .cfn "mp_unlink_beneath" =>
    e.call.args.length = 3 ∧
    e.call.bytesIn.length = e.call.args.getD 1 0 ∧
    pathGuardSpec e (e.call.args.getD 1 0)
  | .cfn "mp_rename_beneath" =>
    e.call.args.length = 3 ∧
    e.call.bytesIn.length = e.call.args.getD 1 0 + e.call.args.getD 2 0 ∧
    (e.call.args.getD 1 0 > maxPathLen ∨ e.call.args.getD 2 0 > maxPathLen →
      e.answer.result % u64Mod = u64NegEnameTooLong) ∧
    (e.call.args.getD 1 0 ≤ maxPathLen → e.call.args.getD 2 0 ≤ maxPathLen →
      (0 : UInt8) ∈ e.call.bytesIn → e.answer.result % u64Mod = u64NegEinval)
  | .cfn "mp_fork" => e.call.args.length = 1
  | .cfn "mp_setsid" => e.call.args.length = 1
  | .cfn "mp_ioctl_int" => e.call.args.length = 3
  | .cfn "mp_wait4" => e.call.args.length = 3
  | .cfn "mp_exec_sh" =>
    e.call.args.length = 1 ∧
    e.call.bytesIn.length = e.call.args.headD 0 ∧
    (e.call.args.headD 0 > maxShellCmdLen ∨ (0 : UInt8) ∈ e.call.bytesIn →
      e.answer.result % u64Mod = shellCmdErrorExit)
  | _ => True

/-! ## Verified system call wrappers -/

private theorem natBytes_8_split (v : Nat) :
    Memory.natBytes v 8 = Memory.natBytes v 4 ++ Memory.natBytes (v / 2 ^ 32) 4 := by
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
  simp only [Memory.natBytes, hr8, hr4, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  have h4 : v / 256 ^ 4 = v / 2 ^ 32 := by omega
  have h5 : v / 256 ^ 5 = v / 2 ^ 32 / 256 ^ 1 := by omega
  have h6 : v / 256 ^ 6 = v / 2 ^ 32 / 256 ^ 2 := by omega
  have h7 : v / 256 ^ 7 = v / 2 ^ 32 / 256 ^ 3 := by omega
  simp [h4, h5, h6, h7]

private theorem scalarWords_w64_u64 (x : UInt64) :
    Core.scalarWords ⟨64, Or.inr rfl⟩ (Memory.natBytes x.toNat 8) = [x.toNat] := by
  simp [Core.scalarWords, Core.Width.bytes, Core.Layout.bytesToNat_natBytes,
    Nat.mod_eq_of_lt (Millipede.toNat_lt_u64 x)]

private theorem scalarWords_w32_u64 (x : UInt64) :
    Core.scalarWords ⟨32, Or.inl rfl⟩ (Memory.natBytes x.toNat 8) =
      [x.toNat % 2 ^ 32, x.toNat / 2 ^ 32] := by
  have h4 : (Memory.natBytes x.toNat 4).length = 4 := Memory.natBytes_length _ _
  have hlt : x.toNat / 2 ^ 32 < 2 ^ 32 := by
    have := Millipede.toNat_lt_u64 x
    omega
  simp only [Core.scalarWords, Core.Width.bytes, natBytes_8_split]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
  simp [Core.Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt hlt]

/-- Data describing one extern or syscall call returning `Int64`, optionally with an output
slice. This is data. -/
private structure ExternCallSpec where
  /-- Core callee reference -/
  callee : Core.Callee
  /-- Core extern signature -/
  sig : Core.Sig
  /-- Core argument values -/
  args : List Core.Val
  /-- external event name -/
  name : ExternName
  /-- event arguments on 64-bit targets -/
  args64 : List Nat
  /-- event arguments on 32-bit targets -/
  args32 : List Nat
  /-- input bytes recorded in the event -/
  bytesIn : List UInt8

/-- Postcondition evidence for an `Int64`-returning extern call with no output slice. This is
proof-only evidence. -/
private structure ExternI64Event (w : World) (name : ExternName) (args64 args32 : List Nat)
    (bytesIn : List UInt8) (v : Int64 × World) (e : Event) : Prop where
  /-- the call appends event `e` to `w` -/
  worldEq : v.2 = w ++ [e]
  /-- the event names `name` -/
  nameEq : e.call.name = name
  /-- the event arguments match the 64-bit or 32-bit encoding -/
  argsEq : e.call.args = args64 ∨ e.call.args = args32
  /-- the input bytes match `bytesIn` -/
  bytesInEq : e.call.bytesIn = bytesIn
  /-- the returned `Int64` holds the low 64 bits of the answer -/
  resultEq : v.1.toBitVec.toNat = e.answer.result % 2 ^ 64

/-- Postcondition evidence for an `Int64`-returning extern call that also writes an output slice.
This is proof-only evidence. -/
private structure ExternI64SliceEvent (w : World) (name : ExternName) (args64 args32 : List Nat)
    (buf : Slice UInt8) (v : (Int64 × Slice UInt8) × World) (e : Event) : Prop where
  /-- the call appends event `e` to `w` -/
  worldEq : v.2 = w ++ [e]
  /-- the event names `name` -/
  nameEq : e.call.name = name
  /-- the event arguments match the 64-bit or 32-bit encoding -/
  argsEq : e.call.args = args64 ∨ e.call.args = args32
  /-- the output slice holds `Core.layBytes` of `buf` and `e.answer.bytesOut` -/
  bytesOutEq : v.1.2.toList = Core.layBytes buf.toList e.answer.bytesOut
  /-- the returned `Int64` holds the low 64 bits of the answer -/
  resultEq : v.1.1.toBitVec.toNat = e.answer.result % 2 ^ 64

attribute [grind →] ExternI64Event.worldEq ExternI64Event.nameEq ExternI64Event.argsEq
  ExternI64Event.bytesInEq ExternI64Event.resultEq
attribute [grind →] ExternI64SliceEvent.worldEq ExternI64SliceEvent.nameEq
  ExternI64SliceEvent.argsEq ExternI64SliceEvent.bytesOutEq ExternI64SliceEvent.resultEq

/-- Operational reduction facts for an `Int64`-returning extern call in context `ctx`. This is
proof-only evidence. -/
private structure ExternI64Impl (ctx : Core.Ctx) (spec : ExternCallSpec) : Prop where
  /-- `ctx.call` dispatches `spec.callee` to `ctx.callExtern spec.name` -/
  callEq : ∀ args' world',
    ctx.call spec.callee spec.sig args' world' = ctx.callExtern spec.name spec.sig args' world'
  /-- on 32-bit targets `ctx.callExtern` queries the oracle with `spec.args32` -/
  width32 : ctx.width = ⟨32, Or.inl rfl⟩ →
    ∀ w', ctx.callExtern spec.name spec.sig spec.args w' =
      let out := World.callExtern ctx.oracle w' ⟨spec.name, spec.args32, spec.bytesIn⟩
      some ⟨Core.Val.scalar .i64 (out.answer.result % 2 ^ 64), [], out.world⟩
  /-- on 64-bit targets `ctx.callExtern` queries the oracle with `spec.args64` -/
  width64 : ctx.width = ⟨64, Or.inr rfl⟩ →
    ∀ w', ctx.callExtern spec.name spec.sig spec.args w' =
      let out := World.callExtern ctx.oracle w' ⟨spec.name, spec.args64, spec.bytesIn⟩
      some ⟨Core.Val.scalar .i64 (out.answer.result % 2 ^ 64), [], out.world⟩

/-- Operational reduction facts for an `Int64`-plus-slice extern call in context `ctx`. This is
proof-only evidence. -/
private structure ExternI64SliceImpl (ctx : Core.Ctx) (spec : ExternCallSpec)
    (buf : Slice UInt8) : Prop where
  /-- `ctx.call` dispatches `spec.callee` to `ctx.callExtern spec.name` -/
  callEq : ∀ args' world',
    ctx.call spec.callee spec.sig args' world' = ctx.callExtern spec.name spec.sig args' world'
  /-- on 32-bit targets `ctx.callExtern` queries the oracle with `spec.args32` and lays bytes -/
  width32 : ctx.width = ⟨32, Or.inl rfl⟩ →
    ∀ w', ctx.callExtern spec.name spec.sig spec.args w' =
      let out := World.callExtern ctx.oracle w' ⟨spec.name, spec.args32, spec.bytesIn⟩
      some ⟨Core.Val.scalar .i64 (out.answer.result % 2 ^ 64),
        [Core.Val.agg ((Core.layBytes buf.toList out.answer.bytesOut).map Core.byteVal)],
        out.world⟩
  /-- on 64-bit targets `ctx.callExtern` queries the oracle with `spec.args64` and lays bytes -/
  width64 : ctx.width = ⟨64, Or.inr rfl⟩ →
    ∀ w', ctx.callExtern spec.name spec.sig spec.args w' =
      let out := World.callExtern ctx.oracle w' ⟨spec.name, spec.args64, spec.bytesIn⟩
      some ⟨Core.Val.scalar .i64 (out.answer.result % 2 ^ 64),
        [Core.Val.agg ((Core.layBytes buf.toList out.answer.bytesOut).map Core.byteVal)],
        out.world⟩

open Std.WP in
private theorem extern_i64_triple (ctx : Core.Ctx) (spec : ExternCallSpec) (w : World)
    (himpl : ExternI64Impl ctx spec) :
    Std.WP.Triple
      (Effect.call ctx spec.callee spec.sig spec.args w
        fun x : Int64 => (Data.toVal x, ([] : List Core.Val)))
      True
      (fun v => ∃ e, ExternI64Event w spec.name spec.args64 spec.args32 spec.bytesIn v e)
      Lean.Order.bot := by
  have hbase := @Effect.extern_triple Int64 ctx spec.callee spec.sig spec.args w
    (fun x : Int64 => (Data.toVal x, [])) spec.name himpl.callEq
  refine Effect.triple_weaken hbase (fun _ => ?_) (fun v hv => ?_)
  · have hpos : 0 < 2 ^ 64 := by decide
    rcases hwt : ctx.width with ⟨_, hw | hw⟩ <;> subst hw
    · simp [himpl.width32 hwt, Effect.exists_toNat_i64, Data.toVal_i64]
      exact Nat.mod_lt _ hpos
    · simp [himpl.width64 hwt, Effect.exists_toNat_i64, Data.toVal_i64]
      exact Nat.mod_lt _ hpos
  · obtain ⟨r, h1⟩ := hv
    have hr := h1.1
    have henc := h1.2
    have hw := h1.3
    have hwidth : ctx.width = ⟨32, Or.inl rfl⟩ ∨ ctx.width = ⟨64, Or.inr rfl⟩ := by
      rcases ctx.width with ⟨_, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hwidth with hwt | hwt
    · simp only [himpl.width32 hwt, Data.toVal_i64, World.callExtern] at hr henc hw
      have hr' := Option.some.inj hr
      rw [← hr'] at henc hw
      exact ⟨_, ⟨hw, rfl, Or.inr rfl, rfl, by simpa using henc⟩⟩
    · simp only [himpl.width64 hwt, Data.toVal_i64, World.callExtern] at hr henc hw
      have hr' := Option.some.inj hr
      rw [← hr'] at henc hw
      exact ⟨_, ⟨hw, rfl, Or.inl rfl, rfl, by simpa using henc⟩⟩

/-- `Core.byteVal` is injective on byte lists. -/
private theorem map_byteVal_inj {xs ys : List UInt8}
    (h : xs.map Core.byteVal = ys.map Core.byteVal) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Core.byteVal, Core.Val.scalar.injEq, true_and] at h
      rw [UInt8.toNat_inj.mp h.1, ih h.2]

open Std.WP in
private theorem extern_i64_slice_triple {ctx : Core.Ctx} {spec : ExternCallSpec}
    {buf : Slice UInt8} (w : World) (himpl : ExternI64SliceImpl ctx spec buf) :
    Std.WP.Triple
      (Effect.call ctx spec.callee spec.sig spec.args w
        fun x : Int64 × Slice UInt8 => (Data.toVal x.1, [Data.toVal x.2]))
      True
      (fun v => ∃ e, ExternI64SliceEvent w spec.name spec.args64 spec.args32 buf v e)
      Lean.Order.bot := by
  have hbase := @Effect.extern_triple (Int64 × Slice UInt8) ctx spec.callee spec.sig spec.args w
    (fun x => (Data.toVal x.1, [Data.toVal x.2])) spec.name himpl.callEq
  refine Effect.triple_weaken hbase (fun _ => ?_) (fun v hv => ?_)
  · have hpos : 0 < 2 ^ 64 := by decide
    rcases hwt : ctx.width with ⟨_, hw | hw⟩ <;> subst hw
    · simp [himpl.width32 hwt, Effect.exists_toNat_i64, Data.toVal_i64, Data.toVal_slice,
        Effect.map_toVal_u8, Slice.bounded]
      exact Nat.mod_lt _ hpos
    · simp [himpl.width64 hwt, Effect.exists_toNat_i64, Data.toVal_i64, Data.toVal_slice,
        Effect.map_toVal_u8, Slice.bounded]
      exact Nat.mod_lt _ hpos
  · obtain ⟨r, h1⟩ := hv
    have hr := h1.1
    have henc := h1.2
    have hw := h1.3
    have hwidth : ctx.width = ⟨32, Or.inl rfl⟩ ∨ ctx.width = ⟨64, Or.inr rfl⟩ := by
      rcases ctx.width with ⟨_, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hwidth with hwt | hwt
    · simp only [himpl.width32 hwt, Data.toVal_i64, Data.toVal_slice, Effect.map_toVal_u8,
        World.callExtern] at hr henc hw
      have hr' := Option.some.inj hr
      rw [← hr'] at henc hw
      have hres : v.1.1.toBitVec.toNat =
          (ctx.oracle w ⟨spec.name, spec.args32, spec.bytesIn⟩).result % 2 ^ 64 := by
        simpa using congrArg Prod.fst henc
      have hbuf : v.1.2.toList =
          Core.layBytes buf.toList
            (ctx.oracle w ⟨spec.name, spec.args32, spec.bytesIn⟩).bytesOut := by
        have hm := congrArg Prod.snd henc
        simp only [List.cons.injEq, Core.Val.agg.injEq, and_true] at hm
        exact map_byteVal_inj hm
      exact ⟨_, ⟨hw, rfl, Or.inr rfl, hbuf, hres⟩⟩
    · simp only [himpl.width64 hwt, Data.toVal_i64, Data.toVal_slice, Effect.map_toVal_u8,
        World.callExtern] at hr henc hw
      have hr' := Option.some.inj hr
      rw [← hr'] at henc hw
      have hres : v.1.1.toBitVec.toNat =
          (ctx.oracle w ⟨spec.name, spec.args64, spec.bytesIn⟩).result % 2 ^ 64 := by
        simpa using congrArg Prod.fst henc
      have hbuf : v.1.2.toList =
          Core.layBytes buf.toList
            (ctx.oracle w ⟨spec.name, spec.args64, spec.bytesIn⟩).bytesOut := by
        have hm := congrArg Prod.snd henc
        simp only [List.cons.injEq, Core.Val.agg.injEq, and_true] at hm
        exact map_byteVal_inj hm
      exact ⟨_, ⟨hw, rfl, Or.inl rfl, hbuf, hres⟩⟩

/- Open `path` relative to the working directory, returning its descriptor or a negated errno. -/
set_option mp.autoProve false in
public mp def tryOpen (path : &[UInt8]) (fl : UInt64) (mode : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_open" ∧
      (e.call.args = [path.len, fl, mode] ∨
        e.call.args = [path.len, fl % 2 ^ 32, fl / 2 ^ 32, mode % 2 ^ 32, mode / 2 ^ 32]) ∧
      e.call.bytesIn = path.toList ∧
      (∀ fd, result = ok fd → fd.toNat = e.answer.result % 2 ^ 64) :
    Result Int64 UInt64 := do
  let r := openAt path fl mode
  if r < 0 then
    return err r
  return ok r.toUInt64

open Std.WP in
private theorem openAt_args_triple (ctx : Core.Ctx) (path : Slice UInt8) (fl mode : UInt64)
    (w : World) :
    Std.WP.Triple
      (Effect.call ctx (.externC "mp_open") openAt.sig
        [Data.toVal path, Data.toVal fl, Data.toVal mode] w
        fun x : Int64 => (Data.toVal x, ([] : List Core.Val)))
      True
      (fun v => ∃ e, ExternI64Event w (.cfn "mp_open")
        [path.len, fl.toNat, mode.toNat]
        [path.len, fl.toNat % 2 ^ 32, fl.toNat / 2 ^ 32, mode.toNat % 2 ^ 32, mode.toNat / 2 ^ 32]
        path.toList v e)
      Lean.Order.bot := by
  let spec : ExternCallSpec :=
    { callee := .externC "mp_open", sig := openAt.sig
      args := [Data.toVal path, Data.toVal fl, Data.toVal mode], name := .cfn "mp_open"
      args64 := [path.len, fl.toNat, mode.toNat]
      args32 := [path.len, fl.toNat % 2 ^ 32, fl.toNat / 2 ^ 32,
        mode.toNat % 2 ^ 32, mode.toNat / 2 ^ 32]
      bytesIn := path.toList }
  refine extern_i64_triple ctx spec w ⟨fun _ _ => rfl, ?w32, ?w64⟩
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, openAt.sig, Core.externParams, Core.externParam_scalar,
      Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8, Core.externResult_scalar,
      Core.externFinals, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64, Nat.reducePow,
      scalarWords_w32_u64, Slice.len]
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, openAt.sig, Core.externParams, Core.externParam_scalar,
      Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8, Core.externResult_scalar,
      Core.externFinals, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64, Nat.reducePow,
      scalarWords_w64_u64, Slice.len]

mp prove tryOpen by
  intro ctx _ world
  have h_open := openAt_args_triple ctx
  mp_vcgen [h_open]
  all_goals try simp only [tryOpen.Post, Millipede.sizeMax_eq] at *
  all_goals try (
    exfalso
    omega)
  all_goals grind

/- Open `path` strictly beneath directory descriptor `dirfd` (`openat2` with
`RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS`), returning its descriptor or a negated errno. -/
set_option mp.autoProve false in
public mp def tryOpenBeneath (dirfd : UInt64) (path : &[UInt8]) (fl : UInt64) (mode : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_open_beneath" ∧
      (e.call.args = [dirfd, path.len, fl, mode] ∨
        e.call.args = [dirfd % 2 ^ 32, dirfd / 2 ^ 32, path.len,
          fl % 2 ^ 32, fl / 2 ^ 32, mode % 2 ^ 32, mode / 2 ^ 32]) ∧
      e.call.bytesIn = path.toList ∧
      (∀ fd, result = ok fd → fd.toNat = e.answer.result % 2 ^ 64) :
    Result Int64 UInt64 := do
  let r := openBeneath dirfd path fl mode
  if r < 0 then
    return err r
  return ok r.toUInt64

open Std.WP in
private theorem openBeneath_args_triple (ctx : Core.Ctx) {dirfd : UInt64} {path : Slice UInt8}
    {fl mode : UInt64} {w : World} :
    Std.WP.Triple
      (Effect.call ctx (.externC "mp_open_beneath") openBeneath.sig
        [Data.toVal dirfd, Data.toVal path, Data.toVal fl, Data.toVal mode] w
        fun x : Int64 => (Data.toVal x, ([] : List Core.Val)))
      True
      (fun v => ∃ e, ExternI64Event w (.cfn "mp_open_beneath")
        [dirfd.toNat, path.len, fl.toNat, mode.toNat]
        [dirfd.toNat % 2 ^ 32, dirfd.toNat / 2 ^ 32, path.len, fl.toNat % 2 ^ 32, fl.toNat / 2 ^ 32,
          mode.toNat % 2 ^ 32, mode.toNat / 2 ^ 32]
        path.toList v e)
      Lean.Order.bot := by
  let spec : ExternCallSpec :=
    { callee := .externC "mp_open_beneath", sig := openBeneath.sig
      args := [Data.toVal dirfd, Data.toVal path, Data.toVal fl, Data.toVal mode]
      name := .cfn "mp_open_beneath"
      args64 := [dirfd.toNat, path.len, fl.toNat, mode.toNat]
      args32 := [dirfd.toNat % 2 ^ 32, dirfd.toNat / 2 ^ 32, path.len, fl.toNat % 2 ^ 32,
        fl.toNat / 2 ^ 32, mode.toNat % 2 ^ 32, mode.toNat / 2 ^ 32]
      bytesIn := path.toList }
  refine extern_i64_triple ctx spec w ⟨fun _ _ => rfl, ?w32, ?w64⟩
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, openBeneath.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.externFinals, Core.Scalar.size, Core.Scalar.bytes,
      Millipede.toNat_lt_u64, Nat.reducePow, scalarWords_w32_u64, Slice.len]
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, openBeneath.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.externFinals, Core.Scalar.size, Core.Scalar.bytes,
      Millipede.toNat_lt_u64, Nat.reducePow, scalarWords_w64_u64, Slice.len]

mp prove tryOpenBeneath by
  intro ctx _ world
  have h_open := @openBeneath_args_triple ctx
  mp_vcgen [h_open]
  all_goals try simp only [tryOpenBeneath.Post, Millipede.sizeMax_eq] at *
  all_goals try (
    exfalso
    omega)
  all_goals grind

/- Close `fd`, returning `ok ()` when `close` answers 0 or a negated errno. -/
set_option mp.autoProve false in
public mp def tryClose (fd : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 3 ∧
      (e.call.args = [fd] ∨ e.call.args = [fd % 2 ^ 32, fd / 2 ^ 32]) :
    Result Int64 Unit := do
  let r := fdClose fd
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

open Std.WP in
private theorem fdClose_args_triple (ctx : Core.Ctx) (fd : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (.syscall 3) fdClose.sig [Data.toVal fd] w
        fun x : Int64 => (Data.toVal x, ([] : List Core.Val)))
      True
      (fun v => ∃ e, ExternI64Event w (.syscall 3) [fd.toNat]
        [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32] [] v e)
      Lean.Order.bot := by
  let spec : ExternCallSpec :=
    { callee := .syscall 3, sig := fdClose.sig, args := [Data.toVal fd], name := .syscall 3
      args64 := [fd.toNat], args32 := [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32], bytesIn := [] }
  refine extern_i64_triple ctx spec w ⟨fun _ _ => rfl, ?w32, ?w64⟩
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, fdClose.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_u64, Core.externResult_scalar, Core.externFinals,
      Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64, Nat.reducePow,
      scalarWords_w32_u64]
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, fdClose.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_u64, Core.externResult_scalar, Core.externFinals,
      Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64, Nat.reducePow,
      scalarWords_w64_u64]

mp prove tryClose by
  intro ctx _ world
  have h_close := fdClose_args_triple ctx
  mp_vcgen [h_close]
  all_goals try simp only [tryClose.Post] at *
  all_goals grind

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
      Trace.Always (Trace.Calls (.syscall 318)) events : Result Int64 Int64 := do
  let mut off : usize := 0
  let mut errCode : Int64 := 0
  for _ in 0...<96
      invariant _ _ => off' ≤ len ∧ Trace.Always (Trace.Calls (.syscall 318)) events do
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
  let secs := tsp[0].toUInt64 ||| (tsp[1].toUInt64 <<< 8) |||
    (tsp[2].toUInt64 <<< 16) ||| (tsp[3].toUInt64 <<< 24) |||
    (tsp[4].toUInt64 <<< 32) ||| (tsp[5].toUInt64 <<< 40) |||
    (tsp[6].toUInt64 <<< 48) ||| (tsp[7].toUInt64 <<< 56)
  let nsec := tsp[8].toUInt64 ||| (tsp[9].toUInt64 <<< 8) |||
    (tsp[10].toUInt64 <<< 16) ||| (tsp[11].toUInt64 <<< 24) |||
    (tsp[12].toUInt64 <<< 32) ||| (tsp[13].toUInt64 <<< 40) |||
    (tsp[14].toUInt64 <<< 48) ||| (tsp[15].toUInt64 <<< 56)
  now := secs *% 1000 +% nsec / 1000000
  return ok ()

/- Listen on socket `fd` with `backlog`, returning `ok ()` on 0 or a negated errno. -/
public mp def tryListen (fd : UInt64) (backlog : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 50 : Result Int64 Unit := do
  let r := socketListen fd backlog
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Accept a connection on listening socket `fd`, writing peer address to `peer`. -/
public mp def tryAccept (fd : UInt64) (peer : &mut Arr UInt8 16)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_accept" : Result Int64 UInt64 := do
  let r := socketAccept fd (&mut peer[0...<16])
  if r < 0 then
    return err r
  return ok r.toUInt64

/- Enable `SO_REUSEADDR` on socket `fd`. -/
public mp def trySetsockoptReuseaddr (fd : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_setsockopt_reuseaddr" :
    Result Int64 Unit := do
  let r := socketReuseAddr fd
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Reposition read/write file offset on `fd`. -/
public mp def tryLseek (fd : UInt64) (offset : UInt64) (whence : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 8 : Result Int64 Int64 := do
  let r := fdLseek fd offset whence
  if r < 0 then
    return err r
  return ok r

/- Read up to `len` (`≤ 512`) bytes from `fd` at `offset` into `buf`, returning byte count or
negated errno. -/
set_option mp.autoProve false in
public mp def tryPread (fd : UInt64) (buf : &mut Arr UInt8 512) (len : usize) (offset : UInt64)
    requires len ≤ 512
    ensures (∀ n, result = ok n → n ≤ len) ∧
      ∃ e, events = [e] ∧ e.call.name = .syscall 17 ∧
        (e.call.args = [fd, len, offset] ∨
          e.call.args = [fd % 2 ^ 32, fd / 2 ^ 32, len, offset % 2 ^ 32, offset / 2 ^ 32]) :
    Result Int64 usize := do
  let r := fdPread fd (&mut buf[0...<len]) offset
  if r < 0 then
    return err r
  if r > len.toInt64 then
    return err errIo
  return ok r.toUsize

open Std.WP in
private theorem fdPread_args_triple (ctx : Core.Ctx) {fd : UInt64} {buf : Slice UInt8}
    {offset : UInt64} {w : World} :
    Std.WP.Triple
      (Effect.call ctx (.syscall 17) fdPread.sig
        [Data.toVal fd, Data.toVal buf, Data.toVal offset] w
        fun x : Int64 × Slice UInt8 => (Data.toVal x.1, [Data.toVal x.2]))
      True
      (fun v => ∃ e, ExternI64SliceEvent w (.syscall 17)
        [fd.toNat, buf.toList.length, offset.toNat]
        [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, buf.toList.length,
          offset.toNat % 2 ^ 32, offset.toNat / 2 ^ 32]
        buf v e)
      Lean.Order.bot := by
  let spec : ExternCallSpec :=
    { callee := .syscall 17, sig := fdPread.sig
      args := [Data.toVal fd, Data.toVal buf, Data.toVal offset], name := .syscall 17
      args64 := [fd.toNat, buf.toList.length, offset.toNat]
      args32 := [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, buf.toList.length,
        offset.toNat % 2 ^ 32, offset.toNat / 2 ^ 32]
      bytesIn := [] }
  refine extern_i64_slice_triple (ctx := ctx) (spec := spec) (buf := buf) w
    ⟨fun _ _ => rfl, ?w32, ?w64⟩
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, fdPread.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64,
      Nat.reducePow, scalarWords_w32_u64]
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, fdPread.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64,
      Nat.reducePow, scalarWords_w64_u64]

mp prove tryPread by
  intro ctx _ world
  have h_pread := @fdPread_args_triple ctx
  mp_vcgen [h_pread]
  all_goals try simp only [tryPread.Pre, tryPread.Post, Millipede.sizeMax_eq] at *
  all_goals try (
    change False
    omega)
  all_goals grind

/- Write up to `data.len` bytes to `fd` at `offset`, returning byte count or negated errno. -/
set_option mp.autoProve false in
public mp def tryPwrite (fd : UInt64) (data : &[UInt8]) (offset : UInt64)
    ensures (∀ n, result = ok n → n ≤ data.len) ∧
      ∃ e, events = [e] ∧ e.call.name = .syscall 18 ∧
        (e.call.args = [fd, data.len, offset] ∨
          e.call.args = [fd % 2 ^ 32, fd / 2 ^ 32, data.len, offset % 2 ^ 32, offset / 2 ^ 32]) ∧
        e.call.bytesIn = data.toList :
    Result Int64 usize := do
  let r := fdPwrite fd data offset
  if r < 0 then
    return err r
  if r > data.len.toInt64 then
    return err errIo
  return ok r.toUsize

open Std.WP in
private theorem fdPwrite_args_triple (ctx : Core.Ctx) {fd : UInt64} {data : Slice UInt8}
    {offset : UInt64} {w : World} :
    Std.WP.Triple
      (Effect.call ctx (.syscall 18) fdPwrite.sig
        [Data.toVal fd, Data.toVal data, Data.toVal offset] w
        fun x : Int64 => (Data.toVal x, ([] : List Core.Val)))
      True
      (fun v => ∃ e, ExternI64Event w (.syscall 18)
        [fd.toNat, data.len, offset.toNat]
        [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, data.len,
          offset.toNat % 2 ^ 32, offset.toNat / 2 ^ 32]
        data.toList v e)
      Lean.Order.bot := by
  let spec : ExternCallSpec :=
    { callee := .syscall 18, sig := fdPwrite.sig
      args := [Data.toVal fd, Data.toVal data, Data.toVal offset], name := .syscall 18
      args64 := [fd.toNat, data.len, offset.toNat]
      args32 := [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, data.len,
        offset.toNat % 2 ^ 32, offset.toNat / 2 ^ 32]
      bytesIn := data.toList }
  refine extern_i64_triple ctx spec w ⟨fun _ _ => rfl, ?w32, ?w64⟩
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, fdPwrite.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.externFinals, Core.Scalar.size, Core.Scalar.bytes,
      Millipede.toNat_lt_u64, Nat.reducePow, scalarWords_w32_u64, Slice.len]
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, fdPwrite.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.externFinals, Core.Scalar.size, Core.Scalar.bytes,
      Millipede.toNat_lt_u64, Nat.reducePow, scalarWords_w64_u64, Slice.len]

mp prove tryPwrite by
  intro ctx _ world
  have h_pwrite := @fdPwrite_args_triple ctx
  mp_vcgen [h_pwrite]
  all_goals try simp only [tryPwrite.Post, Millipede.sizeMax_eq] at *
  all_goals try (
    exfalso
    omega)
  all_goals grind

/- Stat open file descriptor `fd` into `out16` (`size:8, mode:4, mtime:4`). -/
set_option mp.autoProve false in
public mp def tryFstatSize (fd : UInt64) (out16 : &mut Arr UInt8 statBufSize)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_fstat_size" ∧
      (e.call.args = [fd, statBufSize] ∨
        e.call.args = [fd % 2 ^ 32, fd / 2 ^ 32, statBufSize]) :
    Result Int64 Unit := do
  let r := fdFstatSize fd (&mut out16[0...<statBufSize])
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

open Std.WP in
private theorem fdFstatSize_args_triple (ctx : Core.Ctx) (fd : UInt64) (out16 : Slice UInt8)
    (w : World) :
    Std.WP.Triple
      (Effect.call ctx (.externC "mp_fstat_size") fdFstatSize.sig
        [Data.toVal fd, Data.toVal out16] w
        fun x : Int64 × Slice UInt8 => (Data.toVal x.1, [Data.toVal x.2]))
      True
      (fun v => ∃ e, ExternI64SliceEvent w (.cfn "mp_fstat_size")
        [fd.toNat, out16.toList.length]
        [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, out16.toList.length]
        out16 v e)
      Lean.Order.bot := by
  let spec : ExternCallSpec :=
    { callee := .externC "mp_fstat_size", sig := fdFstatSize.sig
      args := [Data.toVal fd, Data.toVal out16], name := .cfn "mp_fstat_size"
      args64 := [fd.toNat, out16.toList.length]
      args32 := [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, out16.toList.length]
      bytesIn := out16.toList }
  refine extern_i64_slice_triple (ctx := ctx) (spec := spec) (buf := out16) w
    ⟨fun _ _ => rfl, ?w32, ?w64⟩
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, fdFstatSize.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64,
      Nat.reducePow, scalarWords_w32_u64]
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, fdFstatSize.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64,
      Nat.reducePow, scalarWords_w64_u64]

mp prove tryFstatSize by
  intro ctx _ world
  have h_fstat := fdFstatSize_args_triple ctx
  mp_vcgen [h_fstat]
  all_goals try simp only [tryFstatSize.Pre, tryFstatSize.Post, Millipede.sizeMax_eq] at *
  all_goals try (
    change False
    omega)
  all_goals grind

/- Lstat `path` relative to CWD into `out16` (`size:8, mode:4, mtime:4`). -/
public mp def tryLstatPath (path : &[UInt8]) (out16 : &mut Arr UInt8 statBufSize)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_lstat_path" :
    Result Int64 Unit := do
  let r := lstatPath path (&mut out16[0...<statBufSize])
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Create directory `path` relative to CWD with `mode`. -/
public mp def tryMkdirAt (path : &[UInt8]) (mode : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_mkdirat" ∧ e.call.bytesIn = path.toList :
    Result Int64 Unit := do
  let r := mkdirAt path mode
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Unlink `path` relative to CWD with `fl`. -/
public mp def tryUnlinkAt (path : &[UInt8]) (fl : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_unlinkat" ∧ e.call.bytesIn = path.toList :
    Result Int64 Unit := do
  let r := unlinkAt path fl
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Rename `oldPath` to `newPath` relative to CWD. -/
public mp def tryRenameAt (oldPath : &[UInt8]) (newPath : &[UInt8])
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_renameat" ∧
      e.call.bytesIn = oldPath.toList ++ newPath.toList : Result Int64 Unit := do
  let r := renameAt oldPath newPath
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Read `getdents64` records from directory `fd` into `buf`. -/
set_option mp.autoProve false in
public mp def tryGetdents64 (fd : UInt64) (buf : &mut Arr UInt8 512)
    ensures (∀ n, result = ok n → n ≤ 512) ∧
      ∃ e, events = [e] ∧ e.call.name = .syscall 217 ∧
        (e.call.args = [fd, 512] ∨ e.call.args = [fd % 2 ^ 32, fd / 2 ^ 32, 512]) :
    Result Int64 usize := do
  let r := getdents64 fd (&mut buf[0...<512])
  if r < 0 then
    return err r
  if r > 512 then
    return err errIo
  return ok r.toUsize

open Std.WP in
private theorem getdents64_args_triple (ctx : Core.Ctx) (fd : UInt64) (buf : Slice UInt8)
    (w : World) :
    Std.WP.Triple
      (Effect.call ctx (.syscall 217) getdents64.sig
        [Data.toVal fd, Data.toVal buf] w
        fun x : Int64 × Slice UInt8 => (Data.toVal x.1, [Data.toVal x.2]))
      True
      (fun v => ∃ e, ExternI64SliceEvent w (.syscall 217)
        [fd.toNat, buf.toList.length]
        [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, buf.toList.length]
        buf v e)
      Lean.Order.bot := by
  let spec : ExternCallSpec :=
    { callee := .syscall 217, sig := getdents64.sig
      args := [Data.toVal fd, Data.toVal buf], name := .syscall 217
      args64 := [fd.toNat, buf.toList.length]
      args32 := [fd.toNat % 2 ^ 32, fd.toNat / 2 ^ 32, buf.toList.length]
      bytesIn := [] }
  refine extern_i64_slice_triple (ctx := ctx) (spec := spec) (buf := buf) w
    ⟨fun _ _ => rfl, ?w32, ?w64⟩
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, getdents64.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64,
      Nat.reducePow, scalarWords_w32_u64]
  · intro hwt w'
    simp [spec, hwt, Core.Ctx.callExtern, Core.Sig.syscallForm, getdents64.sig, Core.externParams,
      Core.externParam_scalar, Data.toVal_slice, Data.toVal_u64, Effect.map_toVal_u8,
      Core.externResult_scalar, Core.Scalar.size, Core.Scalar.bytes, Millipede.toNat_lt_u64,
      Nat.reducePow, scalarWords_w64_u64]

mp prove tryGetdents64 by
  intro ctx _ world
  have h_getdents := getdents64_args_triple ctx
  mp_vcgen [h_getdents]
  all_goals try simp only [tryGetdents64.Pre, tryGetdents64.Post, Millipede.sizeMax_eq] at *
  all_goals try (
    change False
    omega)
  all_goals grind

/- Poll two descriptors `fd0` and `fd1` up to `timeout` ms, writing `revents` to `rev0` and `rev1`
and returning the ready count (`0`, `1`, or `2`). -/
public mp def pollTwo (fd0 ev0 fd1 ev1 timeout : UInt64) (rev0 rev1 : &mut UInt64)
    ensures rev0' < 65536 ∧ rev1' < 65536 ∧
      ∃ e, events = [e] ∧ e.call.name = .cfn "mp_poll" : Result Int64 UInt64 := do
  let mut fds : Arr UInt8 16 := .replicate _ 0
  pollfdSet (&mut fds[0...<16]) 0 fd0 ev0
  pollfdSet (&mut fds[0...<16]) 1 fd1 ev1
  let r := fdPoll (&mut fds[0...<16]) timeout
  if r < 0 then
    rev0 := 0
    rev1 := 0
    return err r
  if r == 0 then
    rev0 := 0
    rev1 := 0
    return ok 0
  if r > 2 then
    rev0 := 0
    rev1 := 0
    return err errIo
  rev0 := pollfdRevents (&fds[0...<16]) 0
  rev1 := pollfdRevents (&fds[0...<16]) 1
  return ok r.toUInt64

/- Read a little-endian 32-bit word at `off` from `buf`. -/
public mp def readU32LE (buf : &Arr UInt8 64) (off : usize) requires off + 4 ≤ 64 : UInt64 := do
  buf[off].toUInt64 ||| (buf[off + 1].toUInt64 <<< 8) |||
    (buf[off + 2].toUInt64 <<< 16) ||| (buf[off + 3].toUInt64 <<< 24)

/- Write a little-endian 32-bit word `v` at `off` in `buf`. -/
public mp def writeU32LE (buf : &mut Arr UInt8 64) (off : usize) (v : UInt64)
    requires off + 4 ≤ 64 : Unit := do
  buf[off] := (v % 256).toUInt8
  buf[off + 1] := ((v >>> 8) % 256).toUInt8
  buf[off + 2] := ((v >>> 16) % 256).toUInt8
  buf[off + 3] := ((v >>> 24) % 256).toUInt8

/- Extract decimal ASCII digits of `ptn` in reverse order into `digits`, returning digit count
(`1..12`). -/
public mp def extractDecDigits (ptn : UInt64) (digits : &mut Arr UInt8 12)
    ensures 1 ≤ result ∧ result ≤ 12 : usize := do
  if ptn == 0 then
    digits[0] := 48
    return 1
  let mut n : usize := 0
  let mut v := ptn
  for _ in 0...<12 invariant _ _ => n' ≤ 12 do
    if v > 0 && n < 12 then
      digits[n] := (48 + (v % 10)).toUInt8
      v := v / 10
      n := n + 1
  if n == 0 || n > 12 then
    digits[0] := 48
    return 1
  return n

/-- 9-byte ASCII path `"/dev/ptmx"`. -/
@[expose]
public def devPtmxPath : List UInt8 :=
  [47, 100, 101, 118, 47, 112, 116, 109, 120]

/-- 9-byte ASCII prefix `"/dev/pts/"`. -/
@[expose]
public def devPtsPrefix : List UInt8 :=
  [47, 100, 101, 118, 47, 112, 116, 115, 47]

/-- Event emitted while opening a PTY master (`/dev/ptmx`) or spawning a slave PTY child
(`/dev/pts/<N>`): permits only `/dev/ptmx` or `/dev/pts/...` `mp_open`, PTY/process control
externs (`mp_ioctl`, `mp_ioctl_int`, `mp_fork`, `mp_setsid`, `mp_exec_sh`), and raw syscalls
(`close`, `dup3`, `exit_group`). -/
@[expose]
public def PtySpawnEvent (e : Event) : Prop :=
  (e.call.name = .cfn "mp_open" ∧
    (e.call.bytesIn = devPtmxPath ∨ e.call.bytesIn.take 9 = devPtsPrefix)) ∨
  e.call.name = .cfn "mp_ioctl" ∨ e.call.name = .cfn "mp_ioctl_int" ∨
  e.call.name = .cfn "mp_fork" ∨ e.call.name = .cfn "mp_setsid" ∨
  e.call.name = .cfn "mp_exec_sh" ∨
  e.call.name = .syscall 3 ∨ e.call.name = .syscall 292 ∨ e.call.name = .syscall 231

/-- Byte-literal equality `(#b"/dev/ptmx").toList = devPtmxPath`. -/
private theorem devPtmxLiteral_eq : (#b"/dev/ptmx").toList = devPtmxPath := by
  decide

/-- Taking the first 9 bytes of a slice of length `9 ≤ plen` whose prefix matches `devPtsPrefix`
yields `devPtsPrefix`. -/
private theorem take9_take_devPts {v : Vector UInt8 32} {plen : Nat} (hlo : 9 ≤ plen)
    (hpfx : ∀ k < 9, v[k]! = devPtsPrefix[k]!) :
    ((v.toList.drop 0).take (plen - 0)).take 9 = devPtsPrefix := by
  apply List.ext_getElem
  · simp only [Nat.sub_zero, List.drop_zero, List.length_take, Vector.length_toList, devPtsPrefix,
      List.length_cons, List.length_nil]
    omega
  · intro i hi1 hi2
    have hi9 : i < 9 := by
      simp only [devPtsPrefix, List.length_cons, List.length_nil] at hi2
      omega
    have hvl : i < v.toList.length := by
      rw [Vector.length_toList]
      omega
    have h1 : (((v.toList.drop 0).take (plen - 0)).take 9)[i]'hi1 = v.toList[i]'hvl := by
      simp [List.getElem_take]
    rw [h1]
    have hk := hpfx i hi9
    have hvi : v[i]! = v.toList[i]'hvl := by
      rw [getElem!_pos v i (by omega)]
      rfl
    have hdi : devPtsPrefix[i]! = devPtsPrefix[i]'hi2 := by
      rw [getElem!_pos devPtsPrefix i hi2]
    rw [← hvi, ← hdi]
    exact hk

/-- Every `mp_ioctl` event satisfies `PtySpawnEvent`. -/
@[grind →]
private theorem ptySpawnEvent_of_ioctl {w : List Event}
    (h : Trace.Always (fun e => e.call.name = .cfn "mp_ioctl") w) :
    Trace.Always PtySpawnEvent w :=
  Trace.Always.mono h fun _ he => Or.inr (Or.inl he)

/- Format `"/dev/pts/<ptn>"` into `ptsBuf`, returning its byte length (`9..21`) with the 9-byte
`"/dev/pts/"` prefix preserved. -/
attribute [local grind =] devPtsPrefix in
public mp def formatPtsPath (ptn : UInt64) (ptsBuf : &mut Arr UInt8 32)
    ensures 9 ≤ result ∧ result ≤ 21 ∧
      ∀ k < 9, ptsBuf'[k]! = devPtsPrefix[k]! : usize := do
  ptsBuf[0] := 47
  ptsBuf[1] := 100
  ptsBuf[2] := 101
  ptsBuf[3] := 118
  ptsBuf[4] := 47
  ptsBuf[5] := 112
  ptsBuf[6] := 116
  ptsBuf[7] := 115
  ptsBuf[8] := 47
  let mut digits : Arr UInt8 12 := .replicate _ 0
  let n := extractDecDigits ptn (&mut digits)
  let mut pos : usize := 9
  for j in 0...<12 invariant _ _ =>
      9 ≤ pos' ∧ pos' ≤ 21 ∧ ∀ k < 9, ptsBuf'[k]! = devPtsPrefix[k]! do
    if j < n && pos < 21 then
      ptsBuf[pos] := digits[n - 1 - j]
      pos := pos + 1
  return pos

/- Open `/dev/ptmx`, unlock its slave (`TIOCSPTLCK`), query its PTY number (`TIOCGPTN`),
format `/dev/pts/<N>` into `ptsBuf`, and return the master fd. -/
attribute [local grind =] PtySpawnEvent devPtmxPath devPtmxLiteral_eq Trace.always_append
  Trace.always_cons in
attribute [local grind .] Trace.always_nil in
public mp def tryOpenPtyMaster (ptsBuf : &mut Arr UInt8 32)
    ensures Trace.Always PtySpawnEvent events : Result Int64 UInt64 := do
  match tryOpen (&"/dev/ptmx") (oRdwr ||| oNoctty) 0 with
  | err e => return err e
  | ok fd =>
    let mut arg : Arr UInt8 64 := .replicate _ 0
    let r1 := fdIoctl fd tiocsptlck (&mut arg[0...<64])
    if r1 < 0 then
      let _ := fdClose fd
      return err r1
    let r2 := fdIoctl fd tiocgptn (&mut arg[0...<64])
    if r2 < 0 then
      let _ := fdClose fd
      return err r2
    let ptn := readU32LE (&arg) 0
    let _ := formatPtsPath ptn (&mut ptsBuf)
    return ok fd

/- Set terminal window size `rows` x `cols` on `fd` via `TIOCSWINSZ`. -/
attribute [local grind =] Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
public mp def trySetWinsize (fd rows cols : UInt64)
    ensures Trace.Always (fun e => e.call.name = .cfn "mp_ioctl") events : Result Int64 Unit := do
  let mut arg : Arr UInt8 64 := .replicate _ 0
  let r16 := if rows > 65535 then 65535 else rows
  let c16 := if cols > 65535 then 65535 else cols
  arg[0] := (r16 % 256).toUInt8
  arg[1] := ((r16 >>> 8) % 256).toUInt8
  arg[2] := (c16 % 256).toUInt8
  arg[3] := ((c16 >>> 8) % 256).toUInt8
  let r := fdIoctl fd tiocswinsz (&mut arg[0...<64])
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Open the slave PTY path `pts[0...<plen]` whose 9-byte prefix is `"/dev/pts/"`. -/
attribute [local grind =] PtySpawnEvent take9_take_devPts Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
private mp def openPtsSlave (pts : &Arr UInt8 32) (plen : usize)
    requires 9 ≤ plen ∧ plen ≤ 21 ∧ ∀ k < 9, pts[k]! = devPtsPrefix[k]!
    ensures Trace.Always PtySpawnEvent events : Result Int64 UInt64 := do
  return tryOpen (&pts[0...<plen]) oRdwr 0

/- Close `fd` when it is above standard I/O descriptors (`fd > 2`). -/
attribute [local grind =] PtySpawnEvent Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
private mp def closeIfAbove2 (fd : UInt64)
    ensures Trace.Always PtySpawnEvent events : Unit := do
  if fd > 2 then
    let _ := fdClose fd
    return ()
  else
    return ()

/- Fork a child on the slave PTY of `masterFd` and exec `/bin/sh` (`cmd.len == 0`) or
`/bin/sh -c cmd`. -/
attribute [local grind =] PtySpawnEvent Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
public mp def tryForkExecPty (masterFd : UInt64) (cmd : &[UInt8]) (rows cols : UInt64)
    ensures Trace.Always PtySpawnEvent events : Result Int64 UInt64 := do
  if cmd.len > maxShellCmdLen then
    return err errInvalid
  let pid := sysFork 0
  if pid < 0 then
    return err pid
  if pid == 0 then
    let _ := sysSetsid 0
    let mut arg : Arr UInt8 64 := .replicate _ 0
    let r := fdIoctl masterFd tiocgptn (&mut arg[0...<64])
    if r < 0 then
      let _ := exitGroup 126
      return err errIo
    let ptn := readU32LE (&arg) 0
    let mut pts : Arr UInt8 32 := .replicate _ 0
    let plen := formatPtsPath ptn (&mut pts)
    match openPtsSlave (&pts) plen with
    | err _ =>
      let _ := exitGroup 126
      return err errIo
    | ok sfd =>
      let _ := fdIoctlInt sfd tiocsctty 0
      match trySetWinsize sfd rows cols with
      | ok _ => let _ := 0
      | err _ => let _ := 0
      let _ := sysDup3 sfd 0 0
      let _ := sysDup3 sfd 1 0
      let _ := sysDup3 sfd 2 0
      closeIfAbove2 sfd
      closeIfAbove2 masterFd
      let _ := execSh cmd
      let _ := exitGroup shellCmdErrorExit
      return err errIo
  return ok pid.toUInt64

/- Wait for child `pid` with `options`, writing 4-byte LE wait status to `statusOut`. -/
public mp def tryWaitPid (pid : UInt64) (statusOut : &mut Arr UInt8 4) (options : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_wait4" : Result Int64 UInt64 := do
  let r := wait4 pid (&mut statusOut[0...<4]) options
  if r < 0 then
    return err r
  return ok r.toUInt64

/- Apply raw-mode termios flags to a 64-byte `termios` buffer. -/
public mp def ttyMakeRaw (raw : &mut Arr UInt8 64) : Unit := do
  let iflag := readU32LE (&raw) 0 &&& 0xfffffa14
  let oflag := readU32LE (&raw) 4 &&& 0xfffffffe
  let cflag := (readU32LE (&raw) 8 &&& 0xfffffecf) ||| 0x0030
  let lflag := readU32LE (&raw) 12 &&& 0xffff7fb4
  writeU32LE (&mut raw) 0 iflag
  writeU32LE (&mut raw) 4 oflag
  writeU32LE (&mut raw) 8 cflag
  writeU32LE (&mut raw) 12 lflag
  raw[22] := 0
  raw[23] := 1

/- Save `termios` into `saved` via `TCGETS` and switch `fd` to raw mode via `TCSETS`. -/
attribute [local grind =] Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
public mp def tryTtyRaw (fd : UInt64) (saved : &mut Arr UInt8 64)
    ensures Trace.Always (fun e => e.call.name = .cfn "mp_ioctl") events : Result Int64 Unit := do
  let r := fdIoctl fd tcgets (&mut saved[0...<64])
  if r < 0 then
    return err r
  let mut raw : Arr UInt8 64 := .replicate _ 0
  for i in 0...<64 do
    raw[i] := saved[i]
  ttyMakeRaw (&mut raw)
  let r2 := fdIoctl fd tcsets (&mut raw[0...<64])
  if r2 == 0 then
    return ok ()
  return err (if r2 < 0 then r2 else errInvalid)

/- Restore `termios` from `saved` via `TCSETS`. -/
public mp def tryTtyRestore (fd : UInt64) (saved : &Arr UInt8 64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_ioctl" : Result Int64 Unit := do
  let mut buf : Arr UInt8 64 := .replicate _ 0
  for i in 0...<64 do
    buf[i] := saved[i]
  let r := fdIoctl fd tcsets (&mut buf[0...<64])
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Return whether `fd` is a TTY (`TCGETS` succeeds). -/
public mp def isTty (fd : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_ioctl" : Bool := do
  let mut buf : Arr UInt8 64 := .replicate _ 0
  let r := fdIoctl fd tcgets (&mut buf[0...<64])
  return r == 0

/- Lstat `path` strictly beneath `dirfd` (`openat2` `RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS`) into
`out16` (`size:8, mode:4, mtime:4`). -/
public mp def tryLstatBeneath (dirfd : UInt64) (path : &[UInt8])
    (out16 : &mut Arr UInt8 statBufSize)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_lstat_beneath" :
    Result Int64 Unit := do
  let r := lstatBeneath dirfd path (&mut out16[0...<statBufSize])
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Create directory `path` strictly beneath `dirfd` (`openat2` `RESOLVE_BENEATH |
RESOLVE_NO_SYMLINKS`) with `mode`. -/
public mp def tryMkdirBeneath (dirfd : UInt64) (path : &[UInt8]) (mode : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_mkdir_beneath" ∧
      e.call.bytesIn = path.toList : Result Int64 Unit := do
  let r := mkdirBeneath dirfd path mode
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Unlink `path` strictly beneath `dirfd` (`openat2` `RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS`)
with `fl`. -/
public mp def tryUnlinkBeneath (dirfd : UInt64) (path : &[UInt8]) (fl : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_unlink_beneath" ∧
      e.call.bytesIn = path.toList : Result Int64 Unit := do
  let r := unlinkBeneath dirfd path fl
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

/- Rename `oldPath` to `newPath` strictly beneath `dirfd` (`openat2` `RESOLVE_BENEATH |
RESOLVE_NO_SYMLINKS`). -/
public mp def tryRenameBeneath (dirfd : UInt64) (oldPath : &[UInt8]) (newPath : &[UInt8])
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_rename_beneath" ∧
      e.call.bytesIn = oldPath.toList ++ newPath.toList : Result Int64 Unit := do
  let r := renameBeneath dirfd oldPath newPath
  if r == 0 then
    return ok ()
  return err (if r < 0 then r else errInvalid)

end Millipede.Lib.Sys

mp unit
