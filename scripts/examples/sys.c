/* The C functions that the programs of Millipede/Examples declare with `mp extern c`,
   written with raw Linux system calls so that they link without the C library. `mp_readbyte`
   reads one byte from a file descriptor and returns it, or 256 at the end of the input or on an
   error, and `mp_writebyte` writes one byte and returns what `write` returns. `mp_open`,
   `mp_open`, `mp_open_beneath`, `mp_recvfrom`, `mp_clock_gettime`, `mp_poll`, `mp_ioctl`, `mp_nonblock`,
   `mp_accept`, `mp_setsockopt_reuseaddr`, `mp_fstat_size`, `mp_lstat_path`, `mp_lstat_beneath`,
   `mp_mkdirat`, `mp_mkdir_beneath`, `mp_unlinkat`, `mp_unlink_beneath`, `mp_renameat`,
   `mp_rename_beneath`, `mp_fork`, `mp_setsid`, `mp_ioctl_int`, `mp_wait4`, and
   `mp_exec_sh` are the remaining C shims of Millipede/Lib/Sys.lean whose system calls take
   non-slice pointers or NUL-terminated paths. `mp_send` is that of Millipede/Examples/Wg/WgSend.lean. */
#include <stdint.h>

enum {
  /* x86-64 Linux syscall numbers */
  SYS_READ = 0,
  SYS_WRITE = 1,
  SYS_CLOSE = 3,
  SYS_FSTAT = 5,
  SYS_POLL = 7,
  SYS_IOCTL = 16,
  SYS_ACCEPT = 43,
  SYS_SENDTO = 44,
  SYS_RECVFROM = 45,
  SYS_SETSOCKOPT = 54,
  SYS_FORK = 57,
  SYS_EXECVE = 59,
  SYS_WAIT4 = 61,
  SYS_FCNTL = 72,
  SYS_SETSID = 112,
  SYS_CLOCK_GETTIME = 228,
  SYS_EXIT_GROUP = 231,
  SYS_OPENAT = 257,
  SYS_MKDIRAT = 258,
  SYS_NEWFSTATAT = 262,
  SYS_UNLINKAT = 263,
  SYS_RENAMEAT = 264,
  SYS_OPENAT2 = 437,

  /* Errno values */
  SYS_EINVAL = 22,
  SYS_ENAMETOOLONG = 36,

  /* Directory / openat2 / fcntl / socket constants */
  SYS_AT_FDCWD = -100,
  SYS_AT_SYMLINK_NOFOLLOW = 0x100,
  SYS_AT_EMPTY_PATH = 0x1000,
  SYS_O_DIRECTORY = 0200000,
  SYS_O_NOFOLLOW = 0400000,
  SYS_O_PATH = 010000000,
  SYS_RESOLVE_NO_SYMLINKS = 0x04,
  SYS_RESOLVE_BENEATH = 0x08,
  SYS_F_GETFL = 3,
  SYS_F_SETFL = 4,
  SYS_O_NONBLOCK = 04000,
  SYS_SOL_SOCKET = 1,
  SYS_SO_REUSEADDR = 2,

  /* ABI record sizes and offsets (x86-64 Linux) */
  SYS_POLLFD_SIZE = 8,
  SYS_TIMESPEC_SIZE = 16,
  SYS_IFREQ_SIZE = 40,
  SYS_SOCKADDR_IN_SIZE = 16,
  SYS_PEER_ADDR_MAX = 128,
  SYS_STAT_SIZE = 144,
  SYS_STAT_MODE_OFF = 24,
  SYS_STAT_SIZE_OFF = 48,
  SYS_STAT_MTIME_OFF = 88,
  SYS_STAT16_SIZE = 16,
  SYS_PATH_BUF_SIZE = 256,
  SYS_CMD_BUF_SIZE = 512,
  SYS_READBYTE_EOF = 256,
  SYS_EXEC_FAIL_STATUS = 127
};

struct sys_open_how {
  uint64_t flags;
  uint64_t mode;
  uint64_t resolve;
};

static long syscall3(long number, long a, long b, long c) {
  long result;
  __asm__ volatile("syscall"
                   : "=a"(result)
                   : "a"(number), "D"(a), "S"(b), "d"(c)
                   : "rcx", "r11", "memory");
  return result;
}

static long syscall6(long number, long a, long b, long c, long d, long e, long f) {
  long result;
  register long r10 __asm__("r10") = d;
  register long r8 __asm__("r8") = e;
  register long r9 __asm__("r9") = f;
  __asm__ volatile("syscall"
                   : "=a"(result)
                   : "a"(number), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return result;
}

/* Copy `len` bytes from `src` to `dst` and NUL-terminate, rejecting `len >= cap` with
   `-SYS_ENAMETOOLONG` and embedded NUL bytes (`0x00`) with `-SYS_EINVAL`. */
static long copy_cstr(char *dst, uint64_t cap, const unsigned char *src, uint64_t len) {
  if (len >= cap) return -SYS_ENAMETOOLONG;
  for (uint64_t i = 0; i < len; i++) {
    if (src[i] == 0) return -SYS_EINVAL;
    dst[i] = (char)src[i];
  }
  dst[len] = 0;
  return 0;
}

/* `openat(AT_FDCWD, path, flags, mode)` with embedded-NUL guard and length cap 255. */
uint64_t mp_open(const unsigned char *path, uint64_t len, uint64_t flags, uint64_t mode) {
  char name[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  return (uint64_t)syscall6(SYS_OPENAT, SYS_AT_FDCWD, (long)name, (long)flags, (long)mode, 0, 0);
}

/* `openat2(dirfd, path, &how, sizeof(how))` with `RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS`,
   embedded-NUL guard, and length cap 255. */
uint64_t mp_open_beneath(uint64_t dirfd, const unsigned char *path, uint64_t len, uint64_t flags,
                         uint64_t mode) {
  char name[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  struct sys_open_how how;
  how.flags = flags;
  how.mode = mode;
  how.resolve = SYS_RESOLVE_BENEATH | SYS_RESOLVE_NO_SYMLINKS;
  return (uint64_t)syscall6(SYS_OPENAT2, (long)dirfd, (long)name, (long)&how,
                            (long)sizeof(how), 0, 0);
}

/* `recvfrom(fd, buf, len, 0, peer, &size)` with `size` at most `peer_len`. */
uint64_t mp_recvfrom(uint64_t fd, unsigned char *buf, uint64_t len, unsigned char *peer,
                     uint64_t peer_len) {
  unsigned int size = peer_len > SYS_PEER_ADDR_MAX ? SYS_PEER_ADDR_MAX : (unsigned int)peer_len;
  return (uint64_t)syscall6(SYS_RECVFROM, (long)fd, (long)buf, (long)len, 0, (long)peer,
                            (long)&size);
}

/* `sendto(fd, msg, len, 0, dest, 16)`: the first 16 bytes of `dest` are an IPv4 `sockaddr_in`,
   and the bytes after them tell the monitor of `wg` which peer the datagram is for. */
uint64_t mp_send(uint64_t fd, const unsigned char *msg, uint64_t len, const unsigned char *dest,
                 uint64_t dest_len) {
  if (dest_len < SYS_SOCKADDR_IN_SIZE) return (uint64_t)-SYS_EINVAL;
  return (uint64_t)syscall6(SYS_SENDTO, (long)fd, (long)msg, (long)len, 0, (long)dest,
                            SYS_SOCKADDR_IN_SIZE);
}

/* `clock_gettime(clock, ts)` into the `len` bytes at `ts`, or -EINVAL when they are fewer than
   the 16 bytes of an x86-64 `timespec`. */
uint64_t mp_clock_gettime(uint64_t clock, unsigned char *ts, uint64_t len) {
  if (len < SYS_TIMESPEC_SIZE) return (uint64_t)-SYS_EINVAL;
  return (uint64_t)syscall3(SYS_CLOCK_GETTIME, (long)clock, (long)ts, 0);
}

/* `poll(fds, len / 8, timeout)` over the `struct pollfd` records of 8 bytes at `fds`. */
uint64_t mp_poll(unsigned char *fds, uint64_t len, uint64_t timeout) {
  return (uint64_t)syscall3(SYS_POLL, (long)fds, (long)(len / SYS_POLLFD_SIZE),
                            (long)(int)timeout);
}

/* `ioctl(fd, request, arg)`, or -EINVAL when the `len` bytes at `arg` are fewer than the 40 of an
   x86-64 `struct ifreq`. */
uint64_t mp_ioctl(uint64_t fd, uint64_t request, unsigned char *arg, uint64_t len) {
  if (len < SYS_IFREQ_SIZE) return (uint64_t)-SYS_EINVAL;
  return (uint64_t)syscall3(SYS_IOCTL, (long)fd, (long)request, (long)arg);
}

/* `fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK)`. */
uint64_t mp_nonblock(uint64_t fd) {
  long flags = syscall3(SYS_FCNTL, (long)fd, SYS_F_GETFL, 0);
  if (flags < 0) return (uint64_t)flags;
  return (uint64_t)syscall3(SYS_FCNTL, (long)fd, SYS_F_SETFL, flags | SYS_O_NONBLOCK);
}

uint64_t mp_readbyte(uint64_t fd) {
  unsigned char byte;
  return syscall3(SYS_READ, (long)fd, (long)&byte, 1) == 1 ? byte : SYS_READBYTE_EOF;
}

uint64_t mp_writebyte(uint64_t fd, uint64_t b) {
  unsigned char byte = (unsigned char)b;
  return (uint64_t)syscall3(SYS_WRITE, (long)fd, (long)&byte, 1);
}

/* `mp_putbyte` of Millipede/Examples/Kv/KvProto.lean writes one byte to standard output. */
uint64_t mp_putbyte(uint8_t b) {
  return (uint64_t)syscall3(SYS_WRITE, 1, (long)&b, 1);
}

/* `accept(fd, peer, &size)` with `size` at most `peer_len` (or NULL when `peer_len == 0`). */
uint64_t mp_accept(uint64_t fd, unsigned char *peer, uint64_t peer_len) {
  if (peer_len == 0) return (uint64_t)syscall3(SYS_ACCEPT, (long)fd, 0, 0);
  unsigned int size = peer_len > SYS_PEER_ADDR_MAX ? SYS_PEER_ADDR_MAX : (unsigned int)peer_len;
  return (uint64_t)syscall3(SYS_ACCEPT, (long)fd, (long)peer, (long)&size);
}

/* `setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &1, 4)`: 0, or a negated error number. */
uint64_t mp_setsockopt_reuseaddr(uint64_t fd) {
  int val = 1;
  return (uint64_t)syscall6(SYS_SETSOCKOPT, (long)fd, SYS_SOL_SOCKET, SYS_SO_REUSEADDR,
                            (long)&val, (long)sizeof(val), 0);
}

static void write_le64(unsigned char *dst, uint64_t v) {
  for (int i = 0; i < 8; i++) dst[i] = (unsigned char)((v >> (8 * i)) & 0xff);
}

static void write_le32(unsigned char *dst, uint32_t v) {
  for (int i = 0; i < 4; i++) dst[i] = (unsigned char)((v >> (8 * i)) & 0xff);
}

static void pack_stat16(const unsigned char *st, unsigned char *out16) {
  uint64_t sz = 0;
  uint32_t mode = 0;
  uint32_t mtime = 0;
  for (int i = 0; i < 8; i++) sz |= ((uint64_t)st[SYS_STAT_SIZE_OFF + i]) << (8 * i);
  for (int i = 0; i < 4; i++) mode |= ((uint32_t)st[SYS_STAT_MODE_OFF + i]) << (8 * i);
  for (int i = 0; i < 4; i++) mtime |= ((uint32_t)st[SYS_STAT_MTIME_OFF + i]) << (8 * i);
  write_le64(out16, sz);
  write_le32(out16 + 8, mode);
  write_le32(out16 + 12, mtime);
}

/* `fstat(fd, &st)` packing little-endian `(st_size:8, st_mode:4, st_mtime:4)` into `out16`. */
uint64_t mp_fstat_size(uint64_t fd, unsigned char *out16, uint64_t out16_len) {
  unsigned char st[SYS_STAT_SIZE];
  if (out16_len < SYS_STAT16_SIZE) return (uint64_t)-SYS_EINVAL;
  long r = syscall3(SYS_FSTAT, (long)fd, (long)st, 0);
  if (r < 0) return (uint64_t)r;
  pack_stat16(st, out16);
  return 0;
}

/* `newfstatat(AT_FDCWD, path, &st, AT_SYMLINK_NOFOLLOW)` packing `(size:8, mode:4, mtime:4)`. */
uint64_t mp_lstat_path(const unsigned char *path, uint64_t len, unsigned char *out16,
                       uint64_t out16_len) {
  char name[SYS_PATH_BUF_SIZE];
  unsigned char st[SYS_STAT_SIZE];
  if (out16_len < SYS_STAT16_SIZE) return (uint64_t)-SYS_EINVAL;
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  long r = syscall6(SYS_NEWFSTATAT, SYS_AT_FDCWD, (long)name, (long)st,
                    SYS_AT_SYMLINK_NOFOLLOW, 0, 0);
  if (r < 0) return (uint64_t)r;
  pack_stat16(st, out16);
  return 0;
}

/* `mkdirat(AT_FDCWD, path, mode)`: 0, or a negated error number. */
uint64_t mp_mkdirat(const unsigned char *path, uint64_t len, uint64_t mode) {
  char name[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  return (uint64_t)syscall3(SYS_MKDIRAT, SYS_AT_FDCWD, (long)name, (long)mode);
}

/* `unlinkat(AT_FDCWD, path, flags)`: 0, or a negated error number. */
uint64_t mp_unlinkat(const unsigned char *path, uint64_t len, uint64_t flags) {
  char name[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  return (uint64_t)syscall3(SYS_UNLINKAT, SYS_AT_FDCWD, (long)name, (long)flags);
}

/* `renameat(AT_FDCWD, oldp, AT_FDCWD, newp)`: 0, or a negated error number. */
uint64_t mp_renameat(const unsigned char *oldp, uint64_t oldlen, const unsigned char *newp,
                     uint64_t newlen) {
  char oname[SYS_PATH_BUF_SIZE], nname[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(oname, sizeof(oname), oldp, oldlen);
  if (err < 0) return (uint64_t)err;
  err = copy_cstr(nname, sizeof(nname), newp, newlen);
  if (err < 0) return (uint64_t)err;
  return (uint64_t)syscall6(SYS_RENAMEAT, SYS_AT_FDCWD, (long)oname, SYS_AT_FDCWD,
                            (long)nname, 0, 0);
}

/* Resolve the parent directory of relative `path` beneath `dirfd` using
   `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` and return the parent fd along with a
   pointer to the final non-empty, non-`.`/`..` path component. Sets `*close_fd_out` to the
   opened parent fd (or `-1` when `dirfd` itself is used). */
static long open_parent_beneath(uint64_t dirfd, const char *path, uint64_t len,
                                const char **base_out, long *close_fd_out) {
  if (len == 0 || path[len - 1] == '/') return -SYS_EINVAL;
  long slash = -1;
  for (uint64_t i = 0; i < len; i++) {
    if (path[i] == '/') slash = (long)i;
  }
  const char *base = (slash < 0) ? path : (path + slash + 1);
  uint64_t blen = (slash < 0) ? len : (len - (uint64_t)slash - 1);
  if (blen == 0) return -SYS_EINVAL;
  if (blen == 1 && base[0] == '.') return -SYS_EINVAL;
  if (blen == 2 && base[0] == '.' && base[1] == '.') return -SYS_EINVAL;
  *base_out = base;
  if (slash < 0) {
    *close_fd_out = -1;
    return (long)dirfd;
  }
  if (slash == 0) return -SYS_EINVAL;
  char parent[SYS_PATH_BUF_SIZE];
  for (long i = 0; i < slash; i++) parent[i] = path[i];
  parent[slash] = 0;
  struct sys_open_how how;
  how.flags = SYS_O_PATH | SYS_O_DIRECTORY;
  how.mode = 0;
  how.resolve = SYS_RESOLVE_BENEATH | SYS_RESOLVE_NO_SYMLINKS;
  long pfd = syscall6(SYS_OPENAT2, (long)dirfd, (long)parent, (long)&how, (long)sizeof(how), 0, 0);
  if (pfd < 0) return pfd;
  *close_fd_out = pfd;
  return pfd;
}

/* `openat2(dirfd, path, O_PATH | O_NOFOLLOW, RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` followed by
   `newfstatat(fd, "", &st, AT_EMPTY_PATH)` packing `(size:8, mode:4, mtime:4)` into `out16`. */
uint64_t mp_lstat_beneath(uint64_t dirfd, const unsigned char *path, uint64_t len,
                          unsigned char *out16, uint64_t out16_len) {
  char name[SYS_PATH_BUF_SIZE];
  unsigned char st[SYS_STAT_SIZE];
  if (out16_len < SYS_STAT16_SIZE) return (uint64_t)-SYS_EINVAL;
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  struct sys_open_how how;
  how.flags = SYS_O_PATH | SYS_O_NOFOLLOW;
  how.mode = 0;
  how.resolve = SYS_RESOLVE_BENEATH | SYS_RESOLVE_NO_SYMLINKS;
  long fd = syscall6(SYS_OPENAT2, (long)dirfd, (long)name, (long)&how, (long)sizeof(how), 0, 0);
  if (fd < 0) return (uint64_t)fd;
  long r = syscall6(SYS_NEWFSTATAT, fd, (long)"", (long)st, SYS_AT_EMPTY_PATH, 0, 0);
  syscall3(SYS_CLOSE, fd, 0, 0);
  if (r < 0) return (uint64_t)r;
  pack_stat16(st, out16);
  return 0;
}

/* `mkdirat` on the parent directory resolved beneath `dirfd` with `RESOLVE_BENEATH |
   RESOLVE_NO_SYMLINKS`. */
uint64_t mp_mkdir_beneath(uint64_t dirfd, const unsigned char *path, uint64_t len, uint64_t mode) {
  char name[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  const char *base = 0;
  long close_fd = -1;
  long pfd = open_parent_beneath(dirfd, name, len, &base, &close_fd);
  if (pfd < 0) return (uint64_t)pfd;
  long r = syscall3(SYS_MKDIRAT, pfd, (long)base, (long)mode);
  if (close_fd >= 0) syscall3(SYS_CLOSE, close_fd, 0, 0);
  return (uint64_t)r;
}

/* `unlinkat` on the parent directory resolved beneath `dirfd` with `RESOLVE_BENEATH |
   RESOLVE_NO_SYMLINKS`. */
uint64_t mp_unlink_beneath(uint64_t dirfd, const unsigned char *path, uint64_t len,
                           uint64_t flags) {
  char name[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(name, sizeof(name), path, len);
  if (err < 0) return (uint64_t)err;
  const char *base = 0;
  long close_fd = -1;
  long pfd = open_parent_beneath(dirfd, name, len, &base, &close_fd);
  if (pfd < 0) return (uint64_t)pfd;
  long r = syscall3(SYS_UNLINKAT, pfd, (long)base, (long)flags);
  if (close_fd >= 0) syscall3(SYS_CLOSE, close_fd, 0, 0);
  return (uint64_t)r;
}

/* `renameat` with both parent directories resolved beneath `dirfd` with `RESOLVE_BENEATH |
   RESOLVE_NO_SYMLINKS`. */
uint64_t mp_rename_beneath(uint64_t dirfd, const unsigned char *oldp, uint64_t oldlen,
                           const unsigned char *newp, uint64_t newlen) {
  char oname[SYS_PATH_BUF_SIZE], nname[SYS_PATH_BUF_SIZE];
  long err = copy_cstr(oname, sizeof(oname), oldp, oldlen);
  if (err < 0) return (uint64_t)err;
  err = copy_cstr(nname, sizeof(nname), newp, newlen);
  if (err < 0) return (uint64_t)err;
  const char *obase = 0, *nbase = 0;
  long oclose = -1, nclose = -1;
  long opfd = open_parent_beneath(dirfd, oname, oldlen, &obase, &oclose);
  if (opfd < 0) return (uint64_t)opfd;
  long npfd = open_parent_beneath(dirfd, nname, newlen, &nbase, &nclose);
  if (npfd < 0) {
    if (oclose >= 0) syscall3(SYS_CLOSE, oclose, 0, 0);
    return (uint64_t)npfd;
  }
  long r = syscall6(SYS_RENAMEAT, opfd, (long)obase, npfd, (long)nbase, 0, 0);
  if (oclose >= 0) syscall3(SYS_CLOSE, oclose, 0, 0);
  if (nclose >= 0) syscall3(SYS_CLOSE, nclose, 0, 0);
  return (uint64_t)r;
}

/* `fork()`: 0 in child, child PID in parent, or a negated error number. */
uint64_t mp_fork(uint64_t unused) {
  (void)unused;
  return (uint64_t)syscall3(SYS_FORK, 0, 0, 0);
}

/* `setsid()`: new session ID, or a negated error number. */
uint64_t mp_setsid(uint64_t unused) {
  (void)unused;
  return (uint64_t)syscall3(SYS_SETSID, 0, 0, 0);
}

/* `ioctl(fd, request, arg)` with scalar `arg`. */
uint64_t mp_ioctl_int(uint64_t fd, uint64_t request, uint64_t arg) {
  return (uint64_t)syscall3(SYS_IOCTL, (long)fd, (long)request, (long)arg);
}

/* `wait4(pid, &st, options, NULL)`: child pid, 0 on `WNOHANG`, or a negated error number. */
uint64_t mp_wait4(uint64_t pid, unsigned char *status_out, uint64_t status_len,
                  uint64_t options) {
  int st = 0;
  long r = syscall6(SYS_WAIT4, (long)pid, (long)&st, (long)options, 0, 0, 0);
  if (r < 0) return (uint64_t)r;
  if (status_len >= 4) write_le32(status_out, (uint32_t)st);
  return (uint64_t)r;
}

/* `execve("/bin/sh", ...)` (`"/bin/sh"` when `cmd_len == 0`, or `"/bin/sh", "-c", cmd`),
   exiting with 127 if `execve` fails. */
uint64_t mp_exec_sh(const unsigned char *cmd, uint64_t cmd_len) {
  char cbuf[SYS_CMD_BUF_SIZE];
  if (copy_cstr(cbuf, sizeof(cbuf), cmd, cmd_len) < 0) syscall3(SYS_EXIT_GROUP, SYS_EXEC_FAIL_STATUS, 0, 0);
  const char *envp[3] = { "TERM=xterm-256color", "PATH=/usr/local/bin:/usr/bin:/bin", 0 };
  if (cmd_len == 0) {
    const char *argv[2] = { "/bin/sh", 0 };
    syscall3(SYS_EXECVE, (long)"/bin/sh", (long)argv, (long)envp);
  } else {
    const char *argv[4] = { "/bin/sh", "-c", cbuf, 0 };
    syscall3(SYS_EXECVE, (long)"/bin/sh", (long)argv, (long)envp);
  }
  syscall3(SYS_EXIT_GROUP, SYS_EXEC_FAIL_STATUS, 0, 0);
  return SYS_EXEC_FAIL_STATUS;
}
