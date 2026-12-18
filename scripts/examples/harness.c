/* The C side of scripts/test-examples.sh. `harness NAME` reads one call of the example function
   NAME per line of standard input, as decimal numbers separated by spaces, calls the function
   compiled by Millipede through the C calling convention, and prints its result in decimal. An
   array parameter takes the rest of the line as its first elements and zeros after them, and is
   passed as a pointer. The functions are named by their symbols, which are the Lean names of the
   `mp def`s. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t kind_of(uint64_t c) __asm__("Millipede.Examples.kindOf");
extern uint64_t capped(uint64_t n) __asm__("Millipede.Examples.capped");
extern uint64_t checksum(const uint64_t *a) __asm__("Millipede.Examples.checksum");
extern uint64_t isqrt(uint64_t x) __asm__("Millipede.Examples.isqrt");
extern uint64_t count_above(const uint8_t *buf, uint8_t t)
    __asm__("Millipede.Examples.countAbove");

/* The reader parsers of Millipede/Examples/Features/ReaderA.lean and ReaderB.lean. A reader parameter
   is a slice, a pointer and a length, and a pointer to its window, the positions `lo` and `hi` of
   the bytes it has left. */
struct window { uint64_t lo; uint64_t hi; };
extern uint64_t reader_number(const uint8_t *data, uint64_t len, struct window *w)
    __asm__("Millipede.Examples.Reader.number");
extern uint64_t sum_of_two(const uint8_t *buf) __asm__("Millipede.Examples.Reader.sumOfTwo");
extern uint64_t two_records(const uint8_t *buf) __asm__("Millipede.Examples.Reader.twoRecords");
extern uint64_t two_digits(const uint8_t *buf) __asm__("Millipede.Examples.Reader.twoDigits");

/* Run the parsers on a line that holds a length `n` and then up to 16 bytes: the three parsers
   of the 16 bytes, then `number` on the first `n` of them, with the window it leaves. */
static void run_cursor(const uint64_t *nums) {
  uint8_t buf[16];
  for (int i = 0; i < 16; i++) buf[i] = (uint8_t)nums[i + 1];
  uint64_t n = nums[0] < 16 ? nums[0] : 16;
  struct window w = {0, n};
  uint64_t r = reader_number(buf, n, &w);
  printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
         sum_of_two(buf), two_records(buf), two_digits(buf), r, w.lo, w.hi);
}

/* The arenas of Millipede/Lib, laid out as Millipede lays out their structures, and the
   `Result` an operation returns, a tag word that is 0 for `ok` and 1 for `err` and a payload. */
struct bump8 { uint64_t cells[8]; uint64_t used; };
struct pool8 { uint64_t cells[8]; uint8_t full[8]; };
struct result { uint64_t tag; uint64_t value; };

extern struct result bump_alloc(struct bump8 *b, uint64_t v) __asm__("Millipede.Lib.Bump8.alloc");
extern struct result bump_get_checked(const struct bump8 *b, uint64_t i)
    __asm__("Millipede.Lib.Bump8.getChecked");
extern void bump_reset(struct bump8 *b) __asm__("Millipede.Lib.Bump8.reset");
extern struct result pool_alloc(struct pool8 *p, uint64_t v) __asm__("Millipede.Lib.Pool8.alloc");
extern uint64_t pool_get(const struct pool8 *p, uint64_t k) __asm__("Millipede.Lib.Pool8.get");
extern uint64_t pool_free(struct pool8 *p, uint64_t k) __asm__("Millipede.Lib.Pool8.free");

/* The serialisers of Millipede/Examples/Features/WireA.lean and WireB.lean: a header of six words, and the
calls that write a response into a slice, a pointer and a length. */
struct header { uint64_t id, flags, questions, answers, authority, additional; };
extern struct result wire_answer(uint8_t *out, uint64_t out_len, const struct header *h,
                                 const uint8_t *body, uint64_t body_len)
    __asm__("Millipede.Examples.Wire.answer");
extern struct result wire_answer_sticky(uint8_t *out, uint64_t out_len, const struct header *h)
    __asm__("Millipede.Examples.Wire.answerSticky");

/* Print a result as the test expects: the value of `ok`, or E for `err`. */
static void print_result(const char *sep, struct result r) {
  if (r.tag == 0) printf("%s%" PRIu64, sep, r.value);
  else printf("%sE", sep);
}

/* The AEAD of Millipede/Examples/Crypto/Aead.lean. `aeadSeal` takes a key of 32 bytes, a nonce of 12, the
   additional data and the plaintext as slices, and the output as a slice, and `aeadOpen` the key,
   the nonce, and the additional data, the ciphertext, the tag and the output as slices, and it
   leaves the output as it was when the tag does not hold. */
extern struct result aead_seal(const uint8_t *key, const uint8_t *nonce, const uint8_t *aad,
                               uint64_t aad_len, const uint8_t *pt, uint64_t pt_len,
                               uint8_t *out, uint64_t out_len)
    __asm__("Millipede.Examples.Aead.aeadSeal");
extern struct result aead_open(const uint8_t *key, const uint8_t *nonce, const uint8_t *aad,
                               uint64_t aad_len, const uint8_t *ct, uint64_t ct_len,
                               const uint8_t *tag, uint64_t tag_len, uint8_t *out,
                               uint64_t out_len)
    __asm__("Millipede.Examples.Aead.aeadOpen");

/* The byte `j` of the input `stream` of the case `seed`, which reference.py computes alike: 0 is
   the key, 1 the nonce, 2 the additional data and 3 the plaintext. */
static uint8_t gen(uint64_t seed, uint64_t stream, uint64_t j) {
  return (uint8_t)(seed * 167 + stream * 59 + j * 13 + (j >> 8) * 7 + (j * j >> 5));
}

/* The plaintext of section 2.8.2 of RFC 8439, which the case of seed 0 seals with the key, nonce
   and additional data of that section. */
static const char rfc_plaintext[] = "Ladies and Gentlemen of the class of '99: If I could offer "
                                    "you only one tip for the future, sunscreen would be it.";

/* Run a line that holds a seed, the lengths of the additional data and of the plaintext, whether
   the output of `aeadSeal` is one byte too short, and one more than the position of a byte to
   flip in the sealed message before `aeadOpen`, or 0. Print the result of the seal and the bytes
   it wrote, then the result of the open and the plaintext, or for `err` whether the output kept
   the bytes it held. */
static uint8_t aead_aad[16400], aead_pt[16400], aead_sealed[16400], aead_out[16384];
static void run_aead(const uint64_t *nums) {
  uint64_t seed = nums[0], aad_len = nums[1], pt_len = nums[2], tamper = nums[4];
  uint8_t key[32], nonce[12];
  if (aad_len > 16385) aad_len = 16385;
  if (pt_len > 16385) pt_len = 16385;
  for (uint64_t j = 0; j < 32; j++) key[j] = gen(seed, 0, j);
  for (uint64_t j = 0; j < 12; j++) nonce[j] = gen(seed, 1, j);
  for (uint64_t j = 0; j < aad_len; j++) aead_aad[j] = gen(seed, 2, j);
  for (uint64_t j = 0; j < pt_len; j++) aead_pt[j] = gen(seed, 3, j);
  if (seed == 0) {
    static const uint8_t n[12] = {7, 0, 0, 0, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47};
    static const uint8_t a[12] = {0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3,
                                  0xc4, 0xc5, 0xc6, 0xc7};
    for (int j = 0; j < 32; j++) key[j] = (uint8_t)(0x80 + j);
    memcpy(nonce, n, 12);
    memcpy(aead_aad, a, 12);
    memcpy(aead_pt, rfc_plaintext, sizeof rfc_plaintext - 1);
    aad_len = 12;
    pt_len = sizeof rfc_plaintext - 1;
  }
  uint64_t room = pt_len + 16 - (nums[3] ? 1 : 0);
  memset(aead_sealed, 0, sizeof aead_sealed);
  struct result r = aead_seal(key, nonce, aead_aad, aad_len, aead_pt, pt_len, aead_sealed, room);
  print_result("", r);
  for (uint64_t i = 0; r.tag == 0 && i < r.value; i++) printf(" %u", aead_sealed[i]);
  if (r.tag != 0) {
    printf("\n");
    return;
  }
  if (tamper > 0 && tamper <= r.value) aead_sealed[tamper - 1] ^= 1;
  memset(aead_out, 0xaa, sizeof aead_out);
  r = aead_open(key, nonce, aead_aad, aad_len, aead_sealed, pt_len, aead_sealed + pt_len, 16,
                aead_out, sizeof aead_out);
  print_result(" ", r);
  if (r.tag == 0) {
    for (uint64_t i = 0; i < r.value; i++) printf(" %u", aead_out[i]);
  } else {
    int kept = 1;
    for (size_t i = 0; i < sizeof aead_out; i++) kept &= aead_out[i] == 0xaa;
    printf(kept ? " kept" : " changed");
  }
  printf("\n");
}

/* The record layer of Millipede/Examples/Crypto/Record.lean. `openRecord` takes the key, the nonce, a
   record and a receive buffer as slices, and the count of bytes the buffer holds. */
extern struct result open_record(const uint8_t *key, const uint8_t *nonce, const uint8_t *rec,
                                 uint64_t rec_len, uint8_t *buf, uint64_t buf_len,
                                 uint64_t *used)
    __asm__("Millipede.Examples.Record.openRecord");

/* Run a line that holds a seed, the plaintext lengths of two records, and which record to forge
   by flipping the last byte of its tag, 1 or 2, or 0. Seal each record with `aeadSeal` and its
   header as the additional data, open both in turn into one buffer, and print the result of each
   open, the count of bytes held, those bytes, and whether the rest of the buffer kept its bytes. */
static uint8_t rec_buf[4096], rec_wire[4100], rec_pt[4000];
static void run_record(const uint64_t *nums) {
  uint64_t seed = nums[0], tamper = nums[3], used = 0;
  uint8_t key[32], nonce[12];
  for (uint64_t j = 0; j < 32; j++) key[j] = gen(seed, 0, j);
  for (uint64_t j = 0; j < 12; j++) nonce[j] = gen(seed, 1, j);
  memset(rec_buf, 0xaa, sizeof rec_buf);
  for (uint64_t k = 0; k < 2; k++) {
    uint64_t len = nums[1 + k] > 4000 ? 4000 : nums[1 + k];
    for (uint64_t j = 0; j < len; j++) rec_pt[j] = gen(seed, 3 + k, j);
    rec_wire[0] = 23;
    rec_wire[1] = (uint8_t)(len >> 8);
    rec_wire[2] = (uint8_t)len;
    aead_seal(key, nonce, rec_wire, 3, rec_pt, len, rec_wire + 3, len + 16);
    if (tamper == k + 1) rec_wire[len + 18] ^= 1;
    struct result r = open_record(key, nonce, rec_wire, len + 19, rec_buf, sizeof rec_buf, &used);
    print_result(k ? " " : "", r);
  }
  printf(" %" PRIu64, used);
  for (uint64_t i = 0; i < used; i++) printf(" %u", rec_buf[i]);
  int kept = 1;
  for (uint64_t i = used; i < sizeof rec_buf; i++) kept &= rec_buf[i] == 0xaa;
  printf(kept ? " kept\n" : " changed\n");
}

/* BLAKE2s of Millipede/Examples/Crypto/Blake2s.lean and HMAC-BLAKE2s and the key derivation of
   Millipede/Examples/Crypto/Hkdf.lean. `blake2s` takes the key, the data and the output as slices and
   gives `err` for a key or an output it cannot take, whose layout is one word, the tag. The
   others take keys and outputs of fixed size as pointers. */
extern uint64_t b2_blake2s(const uint8_t *key, uint64_t key_len, const uint8_t *data,
                           uint64_t data_len, uint8_t *out, uint64_t out_len)
    __asm__("Millipede.Examples.Blake2s.blake2s");
extern void b2_hash(const uint8_t *data, uint64_t data_len, uint8_t *out)
    __asm__("Millipede.Examples.Blake2s.hash");
extern void b2_mix_hash(uint8_t *h, const uint8_t *data, uint64_t data_len)
    __asm__("Millipede.Examples.Blake2s.mixHash");
extern void b2_mac(const uint8_t *key, const uint8_t *data, uint64_t data_len, uint8_t *out)
    __asm__("Millipede.Examples.Blake2s.mac");
extern void b2_hmac(const uint8_t *key, const uint8_t *data, uint64_t data_len, uint8_t *out)
    __asm__("Millipede.Examples.Blake2s.hmac");
extern void b2_kdf1(const uint8_t *key, const uint8_t *in, uint64_t in_len, uint8_t *t1)
    __asm__("Millipede.Examples.Blake2s.kdf1");
extern void b2_kdf2(const uint8_t *key, const uint8_t *in, uint64_t in_len, uint8_t *t1,
                    uint8_t *t2) __asm__("Millipede.Examples.Blake2s.kdf2");
extern void b2_kdf3(const uint8_t *key, const uint8_t *in, uint64_t in_len, uint8_t *t1,
                    uint8_t *t2, uint8_t *t3) __asm__("Millipede.Examples.Blake2s.kdf3");

static void print_bytes(const uint8_t *p, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) printf(" %u", p[i]);
}

/* Run a line that holds a seed and the lengths of the key, the data and the output of `blake2s`,
   and print its result and the bytes it wrote. */
static uint8_t b2_data[65600];
static void run_blake2s(const uint64_t *nums) {
  uint64_t seed = nums[0], key_len = nums[1] > 64 ? 64 : nums[1];
  uint64_t data_len = nums[2] > 65537 ? 65537 : nums[2], out_len = nums[3] > 64 ? 64 : nums[3];
  uint8_t key[64], out[64];
  for (uint64_t j = 0; j < key_len; j++) key[j] = gen(seed, 0, j);
  for (uint64_t j = 0; j < data_len; j++) b2_data[j] = gen(seed, 3, j);
  memset(out, 0, sizeof out);
  uint64_t r = b2_blake2s(key, key_len, b2_data, data_len, out, out_len);
  if (r != 0) printf("E");
  else print_bytes(out, out_len);
  printf("\n");
}

/* Run a line that holds a seed, the length of the data, up to 65536, and the length of the input
   of the key derivation, up to 32. Print the hash of the data, its MAC and HMAC under a key of 32
   bytes, the transcript step from the key, and the outputs of `kdf1`, `kdf2` and `kdf3` from the
   key and the input. */
static void run_hkdf(const uint64_t *nums) {
  uint64_t seed = nums[0], data_len = nums[1] > 65536 ? 65536 : nums[1];
  uint64_t in_len = nums[2] > 32 ? 32 : nums[2];
  uint8_t key[32], in[32], out[32], t[6][32];
  for (uint64_t j = 0; j < 32; j++) key[j] = gen(seed, 0, j);
  for (uint64_t j = 0; j < 32; j++) in[j] = gen(seed, 1, j);
  for (uint64_t j = 0; j < data_len; j++) b2_data[j] = gen(seed, 3, j);
  b2_hash(b2_data, data_len, out);
  print_bytes(out, 32);
  b2_mac(key, b2_data, data_len, out);
  print_bytes(out, 16);
  b2_hmac(key, b2_data, data_len, out);
  print_bytes(out, 32);
  memcpy(out, key, 32);
  b2_mix_hash(out, b2_data, data_len);
  print_bytes(out, 32);
  b2_kdf1(key, in, in_len, t[0]);
  b2_kdf2(key, in, in_len, t[1], t[2]);
  b2_kdf3(key, in, in_len, t[3], t[4], t[5]);
  for (int k = 0; k < 6; k++) print_bytes(t[k], 32);
  printf("\n");
}

/* X25519 of Millipede/Examples/Crypto/X25519.lean. `x25519` takes the output, the scalar and the point,
   `publicKey` the private key and the output, and `isZero` a shared secret. */
extern void x_x25519(uint8_t *out, const uint8_t *scalar, const uint8_t *point)
    __asm__("Millipede.Examples.X25519.x25519");
extern void x_public_key(const uint8_t *scalar, uint8_t *pub)
    __asm__("Millipede.Examples.X25519.publicKey");
extern uint8_t x_is_zero(const uint8_t *k) __asm__("Millipede.Examples.X25519.isZero");

/* Run a line that holds a scalar and a point of 32 bytes each, and print the shared secret, or Z
   when it is zero. For the base point 9, the public key must equal it. A line of one number `n`
   runs the iteration of section 5.2 of RFC 7748 `n` times from `k = u = 9` and prints `k`. */
static void run_x25519(const uint64_t *nums, int count) {
  uint8_t k[32], u[32], out[32];
  for (int j = 0; j < 32; j++) {
    k[j] = (uint8_t)nums[j];
    u[j] = (uint8_t)nums[32 + j];
  }
  if (count == 1) {
    memset(k, 0, 32);
    k[0] = 9;
    memcpy(u, k, 32);
    for (uint64_t i = 0; i < nums[0]; i++) {
      x_x25519(out, k, u);
      memcpy(u, k, 32);
      memcpy(k, out, 32);
    }
    print_bytes(k, 32);
    printf("\n");
    return;
  }
  x_x25519(out, k, u);
  int base = u[0] == 9;
  for (int j = 1; j < 32; j++) base &= u[j] == 0;
  if (base) {
    uint8_t pub[32];
    x_public_key(k, pub);
    if (memcmp(pub, out, 32)) printf("publicKey differs: ");
  }
  if (x_is_zero(out)) printf("Z\n");
  else {
    print_bytes(out, 32);
    printf("\n");
  }
}

/* WireGuard's cookies of Millipede/Examples/Wg/WgCookie.lean and the responder's half of its handshake
   of Millipede/Examples/Wg/WgResponder.lean, with the initiator's half of WgHandshake.lean. A Bool is
   returned in a byte. */
extern void wg_hchacha20(const uint8_t *key, const uint8_t *nonce, uint8_t *out)
    __asm__("Millipede.Examples.Wg.hchacha20");
extern uint8_t wg_xseal(const uint8_t *key, const uint8_t *nonce, const uint8_t *aad,
                        uint64_t aad_len, const uint8_t *pt, uint64_t pt_len, uint8_t *out,
                        uint64_t out_len) __asm__("Millipede.Examples.Wg.xaeadSeal");
extern uint8_t wg_xopen(const uint8_t *key, const uint8_t *nonce, const uint8_t *aad,
                        uint64_t aad_len, const uint8_t *ct, uint64_t ct_len, const uint8_t *tag,
                        uint64_t tag_len, uint8_t *out, uint64_t out_len)
    __asm__("Millipede.Examples.Wg.xaeadOpen");
extern void wg_cookie_key(const uint8_t *pub, uint8_t *out) __asm__("Millipede.Examples.Wg.cookieKey");
extern void wg_make_cookie(const uint8_t *secret, const uint8_t *addr, uint8_t *out)
    __asm__("Millipede.Examples.Wg.makeCookie");
extern void wg_mac2_of(const uint8_t *cookie, const uint8_t *msg, uint64_t len, uint8_t *out)
    __asm__("Millipede.Examples.Wg.mac2Of");
extern uint8_t wg_seal_cookie(const uint8_t *key, const uint8_t *nonce, const uint8_t *cookie,
                              const uint8_t *mac1, uint8_t *out)
    __asm__("Millipede.Examples.Wg.sealCookie");
extern uint8_t wg_open_cookie(const uint8_t *key, const uint8_t *reply, uint64_t len,
                              const uint8_t *mac1, uint8_t *cookie)
    __asm__("Millipede.Examples.Wg.openCookie");
extern void wg_mac1(const uint8_t *pub, const uint8_t *msg, uint64_t len, uint8_t *out)
    __asm__("Millipede.Examples.Wg.mac1");
extern uint8_t wg_mac1_ok(const uint8_t *pub, const uint8_t *msg, uint64_t len)
    __asm__("Millipede.Examples.Wg.mac1Ok");
extern uint8_t wg_mac2_ok(const uint8_t *cookie, const uint8_t *msg, uint64_t len)
    __asm__("Millipede.Examples.Wg.mac2Ok");

/* The vectors of sections 2.2.1 and A.3.1 of draft-irtf-cfrg-xchacha-03, which the case of seed
   0 runs: the key and nonce of HChaCha20, and the nonce of XChaCha20-Poly1305, whose key, additional
   data and plaintext are those of RFC 8439 that the case `aead` runs. */
static const uint8_t hchacha_nonce[16] = {0, 0, 0, 9, 0, 0, 0, 0x4a, 0, 0, 0, 0,
                                          0x31, 0x41, 0x59, 0x27};

/* Run a line that holds a seed, the length of a plaintext, up to 256, and one more than the
   position of a byte to flip in the sealed message before it is opened, or 0. Print the subkey of
   HChaCha20, the result of XChaCha20-Poly1305's seal and its bytes, the result of its open and the
   plaintext, or whether the output kept its bytes, then the cookie key, a cookie, a second MAC,
   a cookie reply sealed and opened, and the checks of both MACs of a message carrying them, right
   and with a bit flipped. */
static uint8_t ck_pt[300], ck_sealed[320], ck_out[300], ck_msg[148];
static void run_cookie(const uint64_t *nums) {
  uint64_t seed = nums[0], pt_len = nums[1] > 256 ? 256 : nums[1], tamper = nums[2];
  uint8_t key[32], nonce[24], aad[16], out[32], hkey[32], hnonce[24], m[16];
  uint64_t aad_len = 16;
  for (uint64_t j = 0; j < 32; j++) key[j] = gen(seed, 0, j);
  for (uint64_t j = 0; j < 24; j++) nonce[j] = gen(seed, 1, j);
  for (uint64_t j = 0; j < 16; j++) aad[j] = gen(seed, 2, j);
  for (uint64_t j = 0; j < pt_len; j++) ck_pt[j] = gen(seed, 3, j);
  memcpy(hkey, key, 32);
  memcpy(hnonce, nonce, 24);
  if (seed == 0) {
    static const uint8_t a[12] = {0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3,
                                  0xc4, 0xc5, 0xc6, 0xc7};
    for (int j = 0; j < 32; j++) key[j] = (uint8_t)(0x80 + j), hkey[j] = (uint8_t)j;
    for (int j = 0; j < 24; j++) nonce[j] = (uint8_t)(0x40 + j);
    memcpy(hnonce, hchacha_nonce, 16);
    memcpy(aad, a, 12);
    aad_len = 12;
    memcpy(ck_pt, rfc_plaintext, sizeof rfc_plaintext - 1);
    pt_len = sizeof rfc_plaintext - 1;
  }
  wg_hchacha20(hkey, hnonce, out);
  print_bytes(out, 32);
  memset(ck_sealed, 0, sizeof ck_sealed);
  uint8_t ok = wg_xseal(key, nonce, aad, aad_len, ck_pt, pt_len, ck_sealed, pt_len + 16);
  printf(" %u", ok);
  print_bytes(ck_sealed, pt_len + 16);
  if (tamper > 0 && tamper <= pt_len + 16) ck_sealed[tamper - 1] ^= 1;
  memset(ck_out, 0xaa, sizeof ck_out);
  ok = wg_xopen(key, nonce, aad, aad_len, ck_sealed, pt_len, ck_sealed + pt_len, 16, ck_out,
                pt_len);
  printf(" %u", ok);
  if (ok) print_bytes(ck_out, pt_len);
  else {
    int kept = 1;
    for (uint64_t i = 0; i < pt_len; i++) kept &= ck_out[i] == 0xaa;
    printf(kept ? " kept" : " changed");
  }
  wg_cookie_key(key, out);
  print_bytes(out, 32);
  uint8_t cookie[16], reply[64], opened[16];
  wg_make_cookie(key, nonce, cookie);
  print_bytes(cookie, 16);
  wg_mac2_of(cookie, ck_pt, pt_len, m);
  print_bytes(m, 16);
  memset(reply, 0, sizeof reply);
  reply[0] = 3;
  memcpy(reply + 8, nonce, 24);
  ok = wg_seal_cookie(out, nonce, cookie, aad, reply + 32);
  printf(" %u", ok);
  print_bytes(reply + 32, 32);
  if (tamper > 0 && tamper <= 64) reply[tamper - 1] ^= 1;
  memset(opened, 0xaa, sizeof opened);
  ok = wg_open_cookie(out, reply, 64, aad, opened);
  printf(" %u", ok);
  print_bytes(opened, 16);
  for (uint64_t j = 0; j < 148; j++) ck_msg[j] = gen(seed, 4, j);
  wg_mac1(key, ck_msg, 116, ck_msg + 116);
  wg_mac2_of(cookie, ck_msg, 132, ck_msg + 132);
  print_bytes(ck_msg + 116, 32);
  printf(" %u %u", wg_mac1_ok(key, ck_msg, 148), wg_mac2_ok(cookie, ck_msg, 148));
  ck_msg[seed % 148] ^= 1;
  printf(" %u %u\n", wg_mac1_ok(key, ck_msg, 148), wg_mac2_ok(cookie, ck_msg, 148));
}

/* The handshake's messages. `initiation` and `consume` are the initiator's of WgHandshake.lean,
   with the public keys of both peers in a `Statics`; `consumeInit` and `respond` the responder's,
   with what it keeps of an initiation in an `Init`. */
struct statics { uint8_t pub[32], peer[32]; };
struct init { uint8_t peer[32], stamp[12], ck[32], h[32], epub[32]; uint64_t sender; };
extern uint8_t wg_initiation(const struct statics *keys, const uint8_t *priv, const uint8_t *eph,
                             uint64_t sender, const uint8_t *ts, uint8_t *ck, uint8_t *h,
                             uint8_t *msg) __asm__("Millipede.Examples.Wg.initiation");
extern uint8_t wg_consume(const struct statics *keys, const uint8_t *priv, const uint8_t *psk,
                          const uint8_t *eph, const uint8_t *ck0, const uint8_t *h0,
                          const uint8_t *resp, uint64_t len, uint8_t *send, uint8_t *recv)
    __asm__("Millipede.Examples.Wg.consume");
extern uint8_t wg_consume_init(const uint8_t *priv, const uint8_t *pub, const uint8_t *msg,
                               uint64_t len, struct init *init)
    __asm__("Millipede.Examples.Wg.consumeInit");
extern uint8_t wg_respond(const uint8_t *psk, const uint8_t *eph, const struct init *init,
                          uint64_t index, uint8_t *msg, uint8_t *send, uint8_t *recv)
    __asm__("Millipede.Examples.Wg.respond");
extern uint8_t wg_stamp_after(const uint8_t *a, const uint8_t *b)
    __asm__("Millipede.Examples.Wg.stampAfter");

/* Run a line that holds a seed and one more than the position of a byte of the initiation to flip
   before the responder takes it, or 0. Print the initiation, what the responder takes from it,
   the response with both transport keys of the responder, and the initiator's result with its
   keys, then three comparisons of timestamps. */
static void run_noise(const uint64_t *nums) {
  uint64_t seed = nums[0], tamper = nums[1];
  uint8_t spriv_i[32], spriv_r[32], psk[32], epriv_i[32], epriv_r[32], ts[12], ts2[12];
  uint8_t ck[32], h[32], msg[256], resp[256], send_r[32], recv_r[32], send_i[32], recv_i[32];
  struct statics keys;
  struct init init;
  for (int j = 0; j < 32; j++) {
    spriv_i[j] = gen(seed, 0, j);
    spriv_r[j] = gen(seed, 1, j);
    psk[j] = gen(seed, 2, j);
    epriv_i[j] = gen(seed, 3, j);
    epriv_r[j] = gen(seed, 4, j);
  }
  for (int j = 0; j < 12; j++) ts[j] = gen(seed, 5, j);
  uint64_t sender = (seed * 7919 + 1) & 0xffffffff, index = (seed * 104729 + 3) & 0xffffffff;
  x_public_key(spriv_i, keys.pub);
  x_public_key(spriv_r, keys.peer);
  memset(msg, 0, sizeof msg);
  uint8_t ok = wg_initiation(&keys, spriv_i, epriv_i, sender, ts, ck, h, msg);
  printf("%u", ok);
  print_bytes(msg, 148);
  if (tamper > 0 && tamper <= 148) msg[tamper - 1] ^= 1;
  memset(&init, 0, sizeof init);
  ok = wg_consume_init(spriv_r, keys.peer, msg, 148, &init);
  printf(" %u", ok);
  if (ok) {
    print_bytes(init.peer, 32);
    print_bytes(init.stamp, 12);
    printf(" %" PRIu64, init.sender);
    memset(resp, 0, sizeof resp);
    ok = wg_respond(psk, epriv_r, &init, index, resp, send_r, recv_r);
    printf(" %u", ok);
    print_bytes(resp, 92);
    print_bytes(send_r, 32);
    print_bytes(recv_r, 32);
    ok = wg_consume(&keys, spriv_i, psk, epriv_i, ck, h, resp, 92, send_i, recv_i);
    printf(" %u", ok);
    print_bytes(send_i, 32);
    print_bytes(recv_i, 32);
  }
  memcpy(ts2, ts, 12);
  ts2[11 - seed % 12] ^= 1;
  printf(" %u %u %u\n", wg_stamp_after(ts, ts), wg_stamp_after(ts2, ts), wg_stamp_after(ts, ts2));
}

/* Run a line of arena operations, pairs of an operation and its argument, from an empty arena:
   1 allocates, 2 reads, and 3 resets a bump arena or frees a key of a pool. */
static void run_arena(int pool, const uint64_t *nums, int count) {
  struct bump8 b = {{0}, 0};
  struct pool8 p = {{0}, {0}};
  for (int i = 0; i + 1 < count; i += 2) {
    const char *sep = i == 0 ? "" : " ";
    uint64_t op = nums[i], arg = nums[i + 1];
    if (!pool && op == 1) print_result(sep, bump_alloc(&b, arg));
    else if (!pool && op == 2) print_result(sep, bump_get_checked(&b, arg));
    else if (!pool && op == 3) { bump_reset(&b); printf("%sR", sep); }
    else if (pool && op == 1) print_result(sep, pool_alloc(&p, arg));
    else if (pool && op == 2) printf("%s%" PRIu64, sep, pool_get(&p, arg));
    else if (pool && op == 3) printf("%s%" PRIu64, sep, pool_free(&p, arg));
  }
  printf("\n");
}

/* Run both serialisers on a line that holds the length of the buffer, up to 64, the six fields of
   a header, the length of the body and its bytes, and print each result and the bytes it wrote. */
static void run_wire(const uint64_t *nums) {
  uint64_t out_len = nums[0] < 64 ? nums[0] : 64;
  struct header h = {nums[1], nums[2], nums[3], nums[4], nums[5], nums[6]};
  uint64_t body_len = nums[7] < 64 ? nums[7] : 64;
  uint8_t body[64], out[64];
  for (int i = 0; i < 64; i++) body[i] = (uint8_t)nums[i + 8];
  for (int sticky = 0; sticky < 2; sticky++) {
    memset(out, 0, sizeof out);
    struct result r = sticky ? wire_answer_sticky(out, out_len, &h)
                             : wire_answer(out, out_len, &h, body, body_len);
    print_result(sticky ? " " : "", r);
    for (uint64_t i = 0; r.tag == 0 && i < r.value; i++) printf(" %u", out[i]);
  }
  printf("\n");
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: harness NAME < calls\n");
    return 2;
  }
  const char *name = argv[1];
  char line[4096];
  while (fgets(line, sizeof line, stdin)) {
    uint64_t nums[128] = {0};
    int count = 0, used;
    for (char *p = line; count < 128 && sscanf(p, "%" SCNu64 "%n", &nums[count], &used) == 1;
         p += used)
      count++;
    if (count == 0) continue;
    if (!strcmp(name, "cursor")) {
      run_cursor(nums);
      continue;
    }
    if (!strcmp(name, "wire")) {
      run_wire(nums);
      continue;
    }
    if (!strcmp(name, "aead")) {
      run_aead(nums);
      continue;
    }
    if (!strcmp(name, "record")) {
      run_record(nums);
      continue;
    }
    if (!strcmp(name, "blake2s")) {
      run_blake2s(nums);
      continue;
    }
    if (!strcmp(name, "hkdf")) {
      run_hkdf(nums);
      continue;
    }
    if (!strcmp(name, "x25519")) {
      run_x25519(nums, count);
      continue;
    }
    if (!strcmp(name, "cookie")) {
      run_cookie(nums);
      continue;
    }
    if (!strcmp(name, "noise")) {
      run_noise(nums);
      continue;
    }
    if (!strcmp(name, "bump") || !strcmp(name, "pool")) {
      run_arena(!strcmp(name, "pool"), nums, count);
      continue;
    }
    uint64_t words[16];
    uint8_t bytes[64];
    for (int i = 0; i < 16; i++) words[i] = nums[i];
    for (int i = 0; i < 64; i++) bytes[i] = (uint8_t)nums[i + 1];
    uint64_t r;
    if (!strcmp(name, "kindOf")) r = kind_of(nums[0]);
    else if (!strcmp(name, "capped")) r = capped(nums[0]);
    else if (!strcmp(name, "checksum")) r = checksum(words);
    else if (!strcmp(name, "isqrt")) r = isqrt(nums[0]);
    else if (!strcmp(name, "countAbove")) r = count_above(bytes, (uint8_t)nums[0]);
    else {
      fprintf(stderr, "harness: unknown function %s\n", name);
      return 2;
    }
    printf("%llu\n", (unsigned long long)r);
  }
  return 0;
}
