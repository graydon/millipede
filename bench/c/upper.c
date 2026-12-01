/* upper: reads up to 64 bytes at a time from descriptor 0, upper-cases the ASCII letters and
   writes them, retrying partial writes. Exit 0 at end of input, 1 on an impossible count, 2 on a
   failed write. */
#include "rt.h"

static u8 buf[64];

int cmain(void) {
  for (;;) {
    u64 r = sys_read(0, buf, 64);
    if (r == 0) return 0;
    if (r > 64) return 1;
    for (u64 i = 0; i < r; i++) {
      u8 c = buf[i];
#ifdef BENCH_WRONG /* a seeded bug for scripts/measure/bench.sh --selftest */
      if (c >= 97 && c <= 122) buf[i] = c - 31;
#else
      if (c >= 97 && c <= 122) buf[i] = c - 32;
#endif
    }
    u64 off = 0;
    for (int k = 0; k < 64 && off < r; k++) {
      u64 w = sys_write(1, buf + off, r - off);
      if (w == 0 || w > r - off) return 2;
      off += w;
    }
  }
}
