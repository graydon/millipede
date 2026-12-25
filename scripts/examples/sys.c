/* The C functions that the programs of Millipede/Examples declare with `mp extern c`,
   written with raw Linux system calls so that they link without the C library. `mp_readbyte`
   reads one byte from a file descriptor and returns it, or 256 at the end of the input or on an
   error, and `mp_writebyte` writes one byte and returns what `write` returns. `mp_open` and
   `mp_recvfrom`, `mp_clock_gettime`, `mp_poll`, `mp_ioctl` and `mp_nonblock` are the C functions
   of Millipede/Lib/Sys.lean, whose system calls take arguments that are not slices. `mp_send` is
   that of Millipede/Examples/Wg/WgSend.lean. */
#include <stdint.h>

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

/* `openat(AT_FDCWD, path, flags, mode)` with the `len` bytes at `path` followed by a zero byte,
   or -ENAMETOOLONG when they are more than 255. */
uint64_t mp_open(const unsigned char *path, uint64_t len, uint64_t flags, uint64_t mode) {
  char name[256];
  if (len > 255) return (uint64_t)-36;
  for (uint64_t i = 0; i < len; i++) name[i] = (char)path[i];
  name[len] = 0;
  return (uint64_t)syscall6(257, -100, (long)name, (long)flags, (long)mode, 0, 0);
}

/* `recvfrom(fd, buf, len, 0, peer, &size)` with `size` at most `peer_len`. */
uint64_t mp_recvfrom(uint64_t fd, unsigned char *buf, uint64_t len, unsigned char *peer,
                     uint64_t peer_len) {
  unsigned int size = peer_len > 128 ? 128 : (unsigned int)peer_len;
  return (uint64_t)syscall6(45, (long)fd, (long)buf, (long)len, 0, (long)peer, (long)&size);
}

/* `sendto(fd, msg, len, 0, dest, 16)`: the first 16 bytes of `dest` are an IPv4 `sockaddr_in`,
   and the bytes after them tell the monitor of `wg` which peer the datagram is for. */
uint64_t mp_send(uint64_t fd, const unsigned char *msg, uint64_t len, const unsigned char *dest,
                 uint64_t dest_len) {
  if (dest_len < 16) return (uint64_t)-22;
  return (uint64_t)syscall6(44, (long)fd, (long)msg, (long)len, 0, (long)dest, 16);
}

/* `clock_gettime(clock, ts)` into the `len` bytes at `ts`, or -EINVAL when they are fewer than
   the 16 bytes of an x86-64 `timespec`. */
uint64_t mp_clock_gettime(uint64_t clock, unsigned char *ts, uint64_t len) {
  if (len < 16) return (uint64_t)-22;
  return (uint64_t)syscall3(228, (long)clock, (long)ts, 0);
}

/* `poll(fds, len / 8, timeout)` over the `struct pollfd` records of 8 bytes at `fds`. */
uint64_t mp_poll(unsigned char *fds, uint64_t len, uint64_t timeout) {
  return (uint64_t)syscall3(7, (long)fds, (long)(len / 8), (long)(int)timeout);
}

/* `ioctl(fd, request, arg)`, or -EINVAL when the `len` bytes at `arg` are fewer than the 40 of an
   x86-64 `struct ifreq`. */
uint64_t mp_ioctl(uint64_t fd, uint64_t request, unsigned char *arg, uint64_t len) {
  if (len < 40) return (uint64_t)-22;
  return (uint64_t)syscall3(16, (long)fd, (long)request, (long)arg);
}

/* `fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK)`. */
uint64_t mp_nonblock(uint64_t fd) {
  long flags = syscall3(72, (long)fd, 3, 0);
  if (flags < 0) return (uint64_t)flags;
  return (uint64_t)syscall3(72, (long)fd, 4, flags | 04000);
}

uint64_t mp_readbyte(uint64_t fd) {
  unsigned char byte;
  return syscall3(0, (long)fd, (long)&byte, 1) == 1 ? byte : 256;
}

uint64_t mp_writebyte(uint64_t fd, uint64_t b) {
  unsigned char byte = (unsigned char)b;
  return (uint64_t)syscall3(1, (long)fd, (long)&byte, 1);
}

/* `mp_putbyte` of Millipede/Examples/Kv/KvProto.lean writes one byte to standard output. */
uint64_t mp_putbyte(uint8_t b) {
  return (uint64_t)syscall3(1, 1, (long)&b, 1);
}

/* `getrandom(buf, len, flags)`: the number of random bytes written, or a negated error number. */
uint64_t mp_getrandom(unsigned char *buf, uint64_t len, uint64_t flags) {
  return (uint64_t)syscall3(318, (long)buf, (long)len, (long)flags);
}

/* `listen(fd, backlog)`: 0, or a negated error number. */
uint64_t mp_listen(uint64_t fd, uint64_t backlog) {
  return (uint64_t)syscall3(50, (long)fd, (long)backlog, 0);
}

/* `accept(fd, peer, &size)` with `size` at most `peer_len` (or NULL when `peer_len == 0`). */
uint64_t mp_accept(uint64_t fd, unsigned char *peer, uint64_t peer_len) {
  if (peer_len == 0) return (uint64_t)syscall3(43, (long)fd, 0, 0);
  unsigned int size = peer_len > 128 ? 128 : (unsigned int)peer_len;
  return (uint64_t)syscall3(43, (long)fd, (long)peer, (long)&size);
}

/* `setsockopt(fd, SOL_SOCKET=1, SO_REUSEADDR=2, &1, 4)`: 0, or a negated error number. */
uint64_t mp_setsockopt_reuseaddr(uint64_t fd) {
  int val = 1;
  return (uint64_t)syscall6(54, (long)fd, 1, 2, (long)&val, (long)sizeof(val), 0);
}

/* `lseek(fd, offset, whence)`: new file offset, or a negated error number. */
uint64_t mp_lseek(uint64_t fd, uint64_t offset, uint64_t whence) {
  return (uint64_t)syscall3(8, (long)fd, (long)offset, (long)whence);
}

/* `pread64(fd, buf, len, offset)`: bytes read, or a negated error number. */
uint64_t mp_pread(uint64_t fd, unsigned char *buf, uint64_t len, uint64_t offset) {
  return (uint64_t)syscall6(17, (long)fd, (long)buf, (long)len, (long)offset, 0, 0);
}

/* `pwrite64(fd, buf, len, offset)`: bytes written, or a negated error number. */
uint64_t mp_pwrite(uint64_t fd, const unsigned char *buf, uint64_t len, uint64_t offset) {
  return (uint64_t)syscall6(18, (long)fd, (long)buf, (long)len, (long)offset, 0, 0);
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
  for (int i = 0; i < 8; i++) sz |= ((uint64_t)st[48 + i]) << (8 * i);
  for (int i = 0; i < 4; i++) mode |= ((uint32_t)st[24 + i]) << (8 * i);
  for (int i = 0; i < 4; i++) mtime |= ((uint32_t)st[88 + i]) << (8 * i);
  write_le64(out16, sz);
  write_le32(out16 + 8, mode);
  write_le32(out16 + 12, mtime);
}

/* `fstat(fd, &st)` packing little-endian `(st_size:8, st_mode:4, st_mtime:4)` into `out16`. */
uint64_t mp_fstat_size(uint64_t fd, unsigned char *out16, uint64_t out16_len) {
  unsigned char st[144];
  if (out16_len < 16) return (uint64_t)-22;
  long r = syscall3(5, (long)fd, (long)st, 0);
  if (r < 0) return (uint64_t)r;
  pack_stat16(st, out16);
  return 0;
}

/* `newfstatat(AT_FDCWD, path, &st, AT_SYMLINK_NOFOLLOW)` packing `(size:8, mode:4, mtime:4)`. */
uint64_t mp_lstat_path(const unsigned char *path, uint64_t len, unsigned char *out16,
                       uint64_t out16_len) {
  char name[256];
  unsigned char st[144];
  if (len > 255) return (uint64_t)-36;
  if (out16_len < 16) return (uint64_t)-22;
  for (uint64_t i = 0; i < len; i++) name[i] = (char)path[i];
  name[len] = 0;
  long r = syscall6(262, -100, (long)name, (long)st, 0x100, 0, 0);
  if (r < 0) return (uint64_t)r;
  pack_stat16(st, out16);
  return 0;
}

/* `mkdirat(AT_FDCWD, path, mode)`: 0, or a negated error number. */
uint64_t mp_mkdirat(const unsigned char *path, uint64_t len, uint64_t mode) {
  char name[256];
  if (len > 255) return (uint64_t)-36;
  for (uint64_t i = 0; i < len; i++) name[i] = (char)path[i];
  name[len] = 0;
  return (uint64_t)syscall3(258, -100, (long)name, (long)mode);
}

/* `unlinkat(AT_FDCWD, path, flags)`: 0, or a negated error number. */
uint64_t mp_unlinkat(const unsigned char *path, uint64_t len, uint64_t flags) {
  char name[256];
  if (len > 255) return (uint64_t)-36;
  for (uint64_t i = 0; i < len; i++) name[i] = (char)path[i];
  name[len] = 0;
  return (uint64_t)syscall3(263, -100, (long)name, (long)flags);
}

/* `renameat(AT_FDCWD, oldp, AT_FDCWD, newp)`: 0, or a negated error number. */
uint64_t mp_renameat(const unsigned char *oldp, uint64_t oldlen, const unsigned char *newp,
                     uint64_t newlen) {
  char oname[256], nname[256];
  if (oldlen > 255 || newlen > 255) return (uint64_t)-36;
  for (uint64_t i = 0; i < oldlen; i++) oname[i] = (char)oldp[i];
  oname[oldlen] = 0;
  for (uint64_t i = 0; i < newlen; i++) nname[i] = (char)newp[i];
  nname[newlen] = 0;
  return (uint64_t)syscall6(264, -100, (long)oname, -100, (long)nname, 0, 0);
}

/* `getdents64(fd, buf, len)`: bytes read into `buf`, 0 at end, or a negated error number. */
uint64_t mp_getdents64(uint64_t fd, unsigned char *buf, uint64_t len) {
  return (uint64_t)syscall3(217, (long)fd, (long)buf, (long)len);
}
