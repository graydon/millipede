/* C versions of the example functions of Millipede/Examples/Basic.lean, written as a C programmer
   would write them, for scripts/bench.sh, which compiles this file with gcc -O1 and compares. */
#include <stdint.h>

uint64_t c_kind_of(uint64_t c) {
  static const uint64_t openers[3] = {40, 91, 123};
  for (uint64_t i = 0; i < 3; i++)
    if (openers[i] == c) return i;
  return 3;
}

uint64_t c_capped(uint64_t n) {
  uint64_t bound = n < 5 ? n : 5, c = 0;
  for (uint64_t i = 0; i < bound; i++) { n++; c++; }
  return c * 100 + n;
}

uint64_t c_checksum(const uint64_t *a) {
  uint64_t s1 = 0, s2 = 0;
  for (uint64_t i = 0; i < 16; i++) {
    s1 = (s1 + a[i]) % 65521;
    s2 = (s2 + s1) % 65521;
  }
  return (s2 << 16) | s1;
}

uint64_t c_isqrt(uint64_t x) {
  uint64_t lo = 0, hi = 4294967296;
  for (int k = 0; k < 32; k++) {
    uint64_t mid = lo + (hi - lo) / 2;
    if (mid * mid <= x) lo = mid; else hi = mid;
  }
  return lo;
}

uint64_t c_count_above(const uint8_t *buf, uint8_t t) {
  uint64_t n = 0;
  for (int i = 0; i < 64; i++) if (buf[i] > t) n++;
  return n;
}
