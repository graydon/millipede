/* Seeded bugs for the test of `wg` against boringtun in scripts/test-examples.sh. The script makes
   the symbol of one function weak in a copy of the objects of `wg` and links this file with them,
   so the call reaches the seeded function, and the harness must then report a failure. Built with
   -DSEED_MAC, `mac1` writes a MAC of zeros, which boringtun refuses. Built with -DSEED_TAG,
   `tagHolds` accepts every tag, so `wg` writes a forged packet to its device. Built with
   -DSEED_WINDOW, the window's `fresh` accepts every counter, so `wg` writes a replayed packet to
   its device twice. */
#include <stdint.h>

#ifdef SEED_MAC
void seeded_mac1(const unsigned char *pub, const unsigned char *msg, uint64_t len,
                 unsigned char *out) __asm__("Millipede.Examples.Wg.mac1");
void seeded_mac1(const unsigned char *pub, const unsigned char *msg, uint64_t len,
                 unsigned char *out) {
  (void)pub;
  (void)msg;
  (void)len;
  for (int i = 0; i < 16; i++) out[i] = 0;
}
#endif

#ifdef SEED_TAG
uint64_t seeded_tag_holds(uint64_t diff) __asm__("Millipede.Lib.Crypto.Aead.tagHolds");
uint64_t seeded_tag_holds(uint64_t diff) {
  (void)diff;
  return ~(uint64_t)0;
}
#endif

#ifdef SEED_WINDOW
uint64_t seeded_fresh(const void *w, uint64_t c) __asm__("Millipede.Examples.Wg.fresh");
uint64_t seeded_fresh(const void *w, uint64_t c) {
  (void)w;
  (void)c;
  return 1;
}
#endif
