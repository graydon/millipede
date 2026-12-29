/* The timing driver of scripts/bench.sh. For each Millipede/Lib kernel it calls the version
   compiled by Millipede and the C version of bench-ref.c on the same arguments, through function
   pointers so that neither call is inlined, checks that their outputs agree, and prints the time
   per call of each and their ratio. */
#include <stdint.h>
#include <stdio.h>
#include <time.h>

extern uint64_t mp_crc32(const uint64_t *, const uint8_t *, uint64_t, uint64_t)
    __asm__("Millipede.Lib.crc32");
extern uint64_t mp_ct_eq(const uint8_t *, uint64_t, const uint8_t *, uint64_t)
    __asm__("Millipede.Lib.Crypto.Ct.ctEqBytes");
extern void mp_double_round(uint64_t *) __asm__("Millipede.Lib.Crypto.Ct.doubleRoundStep");
extern void mp_chacha_block(const uint64_t *, uint64_t *)
    __asm__("Millipede.Lib.Crypto.Ct.chachaBlock");
extern void mp_sha256(const uint8_t *, uint64_t, uint8_t *)
    __asm__("Millipede.Lib.Crypto.Sha256.sha256");
extern void mp_blake2s(const uint8_t *, uint64_t, uint8_t *)
    __asm__("Millipede.Lib.Crypto.Blake2s.hash");

uint64_t c_crc32(const uint64_t *, const uint8_t *, uint64_t, uint64_t);
uint64_t c_ct_eq(const uint8_t *, uint64_t, const uint8_t *, uint64_t);
void c_double_round(uint64_t *);
void c_chacha_block(const uint64_t *, uint64_t *);
void c_sha256(const uint8_t *, uint64_t, uint8_t *);
void c_blake2s(const uint8_t *, uint64_t, uint8_t *);

typedef uint64_t (*fnCrc)(const uint64_t *, const uint8_t *, uint64_t, uint64_t);
typedef uint64_t (*fnCtEq)(const uint8_t *, uint64_t, const uint8_t *, uint64_t);
typedef void (*fnRound)(uint64_t *);
typedef void (*fnBlock)(const uint64_t *, uint64_t *);
typedef void (*fnHash)(const uint8_t *, uint64_t, uint8_t *);

enum {
  CRC_BYTES = 65536,
  CRC_CALLS = 1000,
  EQ_BYTES = 4096,
  EQ_CALLS = 20000,
  ROUND_CALLS = 2000000,
  BLOCK_CALLS = 200000,
  HASH_BYTES = 4096,
  HASH_CALLS = 2000
};

static uint8_t bufA[CRC_BYTES];
static uint8_t bufB[EQ_BYTES];

static uint64_t arg(uint64_t k) { return (k * 0x9E3779B97F4A7C15ull) ^ (k >> 7); }

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static double timeCrc(fnCrc volatile f, uint64_t *sum) {
  static uint64_t tab[256];
  for (uint64_t i = 0; i < 256; i++) {
    uint64_t c = i;
    for (int k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >> 1) : c >> 1;
    tab[i] = c;
  }
  uint64_t s = 0;
  double t0 = now();
  for (uint64_t k = 0; k < CRC_CALLS; k++) s += f(tab, bufA, CRC_BYTES, k);
  *sum = s;
  return (now() - t0) * 1e9 / CRC_CALLS;
}

static double timeCtEq(fnCtEq volatile f, uint64_t *sum) {
  uint64_t s = 0;
  double t0 = now();
  for (uint64_t k = 0; k < EQ_CALLS; k++) {
    bufB[k % EQ_BYTES] ^= (uint8_t)(k & 1);
    s += f(bufA, EQ_BYTES, bufB, EQ_BYTES) & 1;
    bufB[k % EQ_BYTES] ^= (uint8_t)(k & 1);
  }
  *sum = s;
  return (now() - t0) * 1e9 / EQ_CALLS;
}

static double timeRound(fnRound volatile f, uint64_t *sum) {
  uint64_t x[16], s = 0;
  for (int i = 0; i < 16; i++) x[i] = arg(i) & 0xffffffff;
  double t0 = now();
  for (uint64_t k = 0; k < ROUND_CALLS; k++) f(x);
  for (int i = 0; i < 16; i++) s += x[i];
  *sum = s;
  return (now() - t0) * 1e9 / ROUND_CALLS;
}

static double timeBlock(fnBlock volatile f, uint64_t *sum) {
  uint64_t in[16], out[16], s = 0;
  for (int i = 0; i < 16; i++) in[i] = arg(i) & 0xffffffff;
  double t0 = now();
  for (uint64_t k = 0; k < BLOCK_CALLS; k++) {
    in[12] = k & 0xffffffff;
    f(in, out);
    s += out[0] ^ out[15];
  }
  *sum = s;
  return (now() - t0) * 1e9 / BLOCK_CALLS;
}

static double timeHash(fnHash volatile f, uint64_t *sum) {
  uint8_t out[32];
  uint64_t s = 0;
  double t0 = now();
  for (uint64_t k = 0; k < HASH_CALLS; k++) {
    bufA[0] = (uint8_t)k;
    f(bufA, HASH_BYTES, out);
    for (int i = 0; i < 32; i++) s = (s * 131) ^ out[i];
  }
  *sum = s;
  return (now() - t0) * 1e9 / HASH_CALLS;
}

static int report(const char *name, double mp, uint64_t mpSum, double c, uint64_t cSum) {
  printf("%-12s millipede %9.2f ns  gcc -O1 %9.2f ns  ratio %5.2f\n", name, mp, c, mp / c);
  if (mpSum != cSum) {
    printf("%-12s results differ (mp=%#llx c=%#llx)\n", name,
           (unsigned long long)mpSum, (unsigned long long)cSum);
    return 1;
  }
  return 0;
}

int main(void) {
  int bad = 0;
  uint64_t a, b;
  double m, c;
  for (int i = 0; i < CRC_BYTES; i++) bufA[i] = (uint8_t)arg(i);
  for (int i = 0; i < EQ_BYTES; i++) bufB[i] = bufA[i];
  m = timeCrc(mp_crc32, &a); c = timeCrc(c_crc32, &b); bad |= report("crc32", m, a, c, b);
  m = timeCtEq(mp_ct_eq, &a); c = timeCtEq(c_ct_eq, &b); bad |= report("ctEqBytes", m, a, c, b);
  m = timeRound(mp_double_round, &a); c = timeRound(c_double_round, &b);
  bad |= report("doubleRound", m, a, c, b);
  m = timeBlock(mp_chacha_block, &a); c = timeBlock(c_chacha_block, &b);
  bad |= report("chachaBlock", m, a, c, b);
  m = timeHash(mp_sha256, &a); c = timeHash(c_sha256, &b); bad |= report("sha256", m, a, c, b);
  m = timeHash(mp_blake2s, &a); c = timeHash(c_blake2s, &b); bad |= report("blake2s", m, a, c, b);
  return bad;
}
