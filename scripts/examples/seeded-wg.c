/* Seeded bugs for the corpora `cookie` and `noise` in scripts/test-examples.sh. The script makes
   the symbols of `hchacha20` of Millipede/Examples/Wg/WgCookie.lean and of `stampAfter` of
   WgResponder.lean weak in copies of their objects and links this file with them, so the calls
   reach these functions: the first writes a subkey of zeros and the second takes every timestamp
   for a later one, and the comparison with the reference must fail on both corpora. */
#include <stdint.h>

void seeded_hchacha20(const uint8_t *key, const uint8_t *nonce, uint8_t *out)
    __asm__("Millipede.Examples.Wg.hchacha20");
void seeded_hchacha20(const uint8_t *key, const uint8_t *nonce, uint8_t *out) {
  (void)key;
  (void)nonce;
  for (int i = 0; i < 32; i++) out[i] = 0;
}

uint8_t seeded_stamp_after(const uint8_t *a, const uint8_t *b)
    __asm__("Millipede.Examples.Wg.stampAfter");
uint8_t seeded_stamp_after(const uint8_t *a, const uint8_t *b) {
  (void)a;
  (void)b;
  return 1;
}
