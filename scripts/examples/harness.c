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

/* The cursor parsers of Millipede/Examples/CursorA.lean and CursorB.lean. A cursor parameter is a
   slice, a pointer and a length, and a pointer to its window, the positions `lo` and `hi` of the
   bytes it has left. */
struct window { uint64_t lo; uint64_t hi; };
extern uint64_t cursor_number(const uint8_t *data, uint64_t len, struct window *w)
    __asm__("Millipede.Examples.Cursor.number");
extern uint64_t sum_of_two(const uint8_t *buf) __asm__("Millipede.Examples.Cursor.sumOfTwo");
extern uint64_t two_records(const uint8_t *buf) __asm__("Millipede.Examples.Cursor.twoRecords");
extern uint64_t two_digits(const uint8_t *buf) __asm__("Millipede.Examples.Cursor.twoDigits");

/* Run the parsers on a line that holds a length `n` and then up to 16 bytes: the three parsers
   of the 16 bytes, then `number` on the first `n` of them, with the window it leaves. */
static void run_cursor(const uint64_t *nums) {
  uint8_t buf[16];
  for (int i = 0; i < 16; i++) buf[i] = (uint8_t)nums[i + 1];
  uint64_t n = nums[0] < 16 ? nums[0] : 16;
  struct window w = {0, n};
  uint64_t r = cursor_number(buf, n, &w);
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

/* The serialisers of Millipede/Examples/WireA.lean and WireB.lean: a header of six words, and the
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

/* The AEAD of Millipede/Examples/Aead.lean. `aeadSeal` takes a key of 32 bytes, a nonce of 12, the
   additional data and the plaintext as slices, and the output as a slice, and `aeadOpen` the key,
   the nonce, the additional data, the ciphertext, the tag of 16 bytes and an output of 16384
   bytes, which it leaves as it was when the tag does not hold. */
extern struct result aead_seal(const uint8_t *key, const uint8_t *nonce, const uint8_t *aad,
                               uint64_t aad_len, const uint8_t *pt, uint64_t pt_len,
                               uint8_t *out, uint64_t out_len)
    __asm__("Millipede.Examples.Aead.aeadSeal");
extern struct result aead_open(const uint8_t *key, const uint8_t *nonce, const uint8_t *aad,
                               uint64_t aad_len, const uint8_t *ct, uint64_t ct_len,
                               const uint8_t *tag, uint8_t *out)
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
  r = aead_open(key, nonce, aead_aad, aad_len, aead_sealed, pt_len, aead_sealed + pt_len,
                aead_out);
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
