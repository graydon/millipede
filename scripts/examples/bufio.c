/* The buffered byte I/O that Millipede/Examples/Lz4/Lz4.lean declares with `mp extern c`, written
   with raw Linux system calls so that it links without the C library. `mp_getbyte` returns the next
   byte of a file descriptor, or 256 at the end of the input or on an error, reading 64 KiB at a
   time. `mp_putbyte` appends a byte to a buffer of 64 KiB, which it writes out when it is full, and
   `mp_flush` writes out what the buffer holds. One buffer serves each direction, so a program reads
   one descriptor and writes one. */
#include <stdint.h>

static long syscall3(long number, long a, long b, long c) {
  long result;
  __asm__ volatile("syscall"
                   : "=a"(result)
                   : "a"(number), "D"(a), "S"(b), "d"(c)
                   : "rcx", "r11", "memory");
  return result;
}

static unsigned char in_buf[65536];
static long in_pos, in_len;
static unsigned char out_buf[65536];
static long out_len;

uint64_t mp_getbyte(uint64_t fd) {
  if (in_pos == in_len) {
    long got = syscall3(0, (long)fd, (long)in_buf, sizeof in_buf);
    if (got <= 0) return 256;
    in_pos = 0;
    in_len = got;
  }
  return in_buf[in_pos++];
}

uint64_t mp_flush(uint64_t fd) {
  long done = 0;
  while (done < out_len) {
    long wrote = syscall3(1, (long)fd, (long)(out_buf + done), out_len - done);
    if (wrote <= 0) break;
    done += wrote;
  }
  out_len = 0;
  return (uint64_t)done;
}

uint64_t mp_putbyte(uint64_t fd, uint64_t b) {
  if (out_len == sizeof out_buf) mp_flush(fd);
  out_buf[out_len++] = (unsigned char)b;
  return 1;
}
