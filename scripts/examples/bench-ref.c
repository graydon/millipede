/* C versions of the example functions of Millipede/Examples/Small/Basic.lean, written as a C programmer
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

/* crc32 of Millipede/Examples/Net/Udp.lean, over at most 65536 bytes. */
uint64_t c_crc32(const uint64_t *tab, const uint8_t *s, uint64_t len, uint64_t init) {
  uint64_t c = init;
  uint64_t n = len < 65536 ? len : 65536;
  for (uint64_t i = 0; i < n; i++) c = tab[(uint8_t)c ^ s[i]] ^ (c >> 8);
  return c;
}

/* fnvUpdate of Millipede/Examples/Sums/SumFnv.lean. */
uint64_t c_fnv(uint64_t h, const uint8_t *s, uint64_t len) {
  for (uint64_t i = 0; i < len; i++) h = (h ^ s[i]) * 0x100000001b3ull;
  return h;
}

/* A ChaCha20 quarter round as Millipede/Examples/Crypto/CtA.lean writes it, on 64-bit words masked to
   32 bits. */
static inline __attribute__((always_inline)) void quarter(uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d) {
  *a = (*a + *b) & 0xffffffff; *d ^= *a; *d = ((*d << 16) | (*d >> 16)) & 0xffffffff;
  *c = (*c + *d) & 0xffffffff; *b ^= *c; *b = ((*b << 12) | (*b >> 20)) & 0xffffffff;
  *a = (*a + *b) & 0xffffffff; *d ^= *a; *d = ((*d << 8) | (*d >> 24)) & 0xffffffff;
  *c = (*c + *d) & 0xffffffff; *b ^= *c; *b = ((*b << 7) | (*b >> 25)) & 0xffffffff;
}

/* doubleRoundStep of Millipede/Examples/Crypto/CtA.lean. */
void c_double_round(uint64_t *x) {
  quarter(&x[0], &x[4], &x[8], &x[12]); quarter(&x[1], &x[5], &x[9], &x[13]);
  quarter(&x[2], &x[6], &x[10], &x[14]); quarter(&x[3], &x[7], &x[11], &x[15]);
  quarter(&x[0], &x[5], &x[10], &x[15]); quarter(&x[1], &x[6], &x[11], &x[12]);
  quarter(&x[2], &x[7], &x[8], &x[13]); quarter(&x[3], &x[4], &x[9], &x[14]);
}
