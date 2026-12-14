/* The C functions that the programs of Millipede/Examples declare with `mp extern c`,
   written with raw Linux system calls so that they link without the C library. `mp_readbyte`
   reads one byte from a file descriptor and returns it, or 256 at the end of the input or on an
   error, and `mp_writebyte` writes one byte and returns what `write` returns. */
#include <stdint.h>

static long syscall3(long number, long a, long b, long c) {
  long result;
  __asm__ volatile("syscall"
                   : "=a"(result)
                   : "a"(number), "D"(a), "S"(b), "d"(c)
                   : "rcx", "r11", "memory");
  return result;
}

uint64_t mp_readbyte(uint64_t fd) {
  unsigned char byte;
  return syscall3(0, (long)fd, (long)&byte, 1) == 1 ? byte : 256;
}

uint64_t mp_writebyte(uint64_t fd, uint64_t b) {
  unsigned char byte = (unsigned char)b;
  return (uint64_t)syscall3(1, (long)fd, (long)&byte, 1);
}

/* `mp_putbyte` of Millipede/Examples/KvProto.lean writes one byte to standard output. */
uint64_t mp_putbyte(uint8_t b) {
  return (uint64_t)syscall3(1, 1, (long)&b, 1);
}
