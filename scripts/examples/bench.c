/* The timing driver of scripts/bench.sh. For each example function it calls the version compiled
   by Millipede and the C version of bench-ref.c on the same arguments, through function pointers
   so that neither call is inlined, checks that the sums of their results agree, and prints the time
   per call of each and their ratio. */
#include <stdint.h>
#include <stdio.h>
#include <time.h>

extern uint64_t mp_kind_of(uint64_t) __asm__("Millipede.Examples.kindOf");
extern uint64_t mp_capped(uint64_t) __asm__("Millipede.Examples.capped");
extern uint64_t mp_checksum(const uint64_t *) __asm__("Millipede.Examples.checksum");
extern uint64_t mp_isqrt(uint64_t) __asm__("Millipede.Examples.isqrt");
extern uint64_t mp_count_above(const uint8_t *, uint8_t) __asm__("Millipede.Examples.countAbove");
uint64_t c_kind_of(uint64_t);
uint64_t c_capped(uint64_t);
uint64_t c_checksum(const uint64_t *);
uint64_t c_isqrt(uint64_t);
uint64_t c_count_above(const uint8_t *, uint8_t);

typedef uint64_t (*fn1)(uint64_t);
typedef uint64_t (*fnWords)(const uint64_t *);
typedef uint64_t (*fnBytes)(const uint8_t *, uint8_t);

enum { CALLS = 4000000 };

/* The argument of call k: a cheap pseudo-random word. */
static uint64_t arg(uint64_t k) { return (k * 0x9E3779B97F4A7C15ull) ^ (k >> 7); }

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* Time CALLS calls of f, returning nanoseconds per call and the sum of the results in *sum. */
static double time1(fn1 volatile f, uint64_t *sum) {
  uint64_t s = 0;
  double t0 = now();
  for (uint64_t k = 0; k < CALLS; k++) s += f(arg(k));
  *sum = s;
  return (now() - t0) * 1e9 / CALLS;
}

/* Time CALLS calls of f on a buffer of sixteen words, one of which changes with each call. */
static double timeWords(fnWords volatile f, uint64_t *sum) {
  uint64_t words[16], s = 0;
  for (int i = 0; i < 16; i++) words[i] = arg(i);
  double t0 = now();
  for (uint64_t k = 0; k < CALLS; k++) {
    words[k % 16] = arg(k);
    s += f(words);
  }
  *sum = s;
  return (now() - t0) * 1e9 / CALLS;
}

/* Time CALLS calls of f on a buffer of 64 bytes, one of which changes with each call. */
static double timeBytes(fnBytes volatile f, uint64_t *sum) {
  uint8_t bytes[64];
  uint64_t s = 0;
  for (int i = 0; i < 64; i++) bytes[i] = (uint8_t)arg(i);
  double t0 = now();
  for (uint64_t k = 0; k < CALLS; k++) {
    bytes[k % 64] = (uint8_t)arg(k);
    s += f(bytes, (uint8_t)k);
  }
  *sum = s;
  return (now() - t0) * 1e9 / CALLS;
}

static int report(const char *name, double mp, uint64_t mpSum, double c, uint64_t cSum) {
  printf("%-12s millipede %7.2f ns  gcc -O1 %7.2f ns  ratio %5.2f\n", name, mp, c, mp / c);
  if (mpSum != cSum) {
    printf("%-12s results differ\n", name);
    return 1;
  }
  return 0;
}

int main(void) {
  int bad = 0;
  uint64_t a, b;
  double m, c;
  m = time1(mp_kind_of, &a); c = time1(c_kind_of, &b); bad |= report("kindOf", m, a, c, b);
  m = time1(mp_capped, &a); c = time1(c_capped, &b); bad |= report("capped", m, a, c, b);
  m = timeWords(mp_checksum, &a); c = timeWords(c_checksum, &b); bad |= report("checksum", m, a, c, b);
  m = time1(mp_isqrt, &a); c = time1(c_isqrt, &b); bad |= report("isqrt", m, a, c, b);
  m = timeBytes(mp_count_above, &a); c = timeBytes(c_count_above, &b);
  bad |= report("countAbove", m, a, c, b);
  return bad;
}
