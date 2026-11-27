/* revchunks: reads up to 16 bytes at a time from descriptor 0, reverses them and writes them.
   Exit 0 at end of input, 1 on an impossible count. */
#include "rt.h"

static u8 buf[16];

int cmain(void) {
  for (;;) {
    u64 n = sys_read(0, buf, 16);
    if (n == 0) return 0;
    if (n > 16) return 1;
    for (u64 i = 0; i < n / 2; i++) {
      u64 j = n - 1 - i;
      u8 a = buf[i], b = buf[j];
      buf[i] = b;
      buf[j] = a;
    }
    sys_write(1, buf, n);
  }
}
