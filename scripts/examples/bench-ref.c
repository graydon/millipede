/* C versions of the benchmarked Millipede/Lib kernels (Crc32, Crypto.CtA, Crypto.Sha256, and
   Crypto.Blake2s), written as a C programmer would write them, for scripts/bench.sh, which
   compiles this file with gcc -O1 and compares runtime and instruction counts. */
#include <stdint.h>
#include <string.h>

/* crc32 of Millipede/Lib/Crc32.lean, over at most 65536 bytes. */
uint64_t c_crc32(const uint64_t *tab, const uint8_t *s, uint64_t len, uint64_t init) {
  uint64_t c = init;
  uint64_t n = len < 65536 ? len : 65536;
  for (uint64_t i = 0; i < n; i++) c = tab[(uint8_t)c ^ s[i]] ^ (c >> 8);
  return c;
}

/* ctEqBytes of Millipede/Lib/Crypto/CtA.lean. */
uint64_t c_ct_eq(const uint8_t *a, uint64_t alen, const uint8_t *b, uint64_t blen) {
  if (alen != blen || alen > 4096) return 0;
  uint64_t acc = 0;
  for (uint64_t i = 0; i < alen; i++) acc |= (uint64_t)(a[i] ^ b[i]);
  return ((acc | (0 - acc)) >> 63) - 1;
}

/* A ChaCha20 quarter round as Millipede/Lib/Crypto/CtA.lean writes it, on 64-bit words masked to
   32 bits. */
static inline __attribute__((always_inline)) void quarter(uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d) {
  *a = (*a + *b) & 0xffffffff; *d ^= *a; *d = ((*d << 16) | (*d >> 16)) & 0xffffffff;
  *c = (*c + *d) & 0xffffffff; *b ^= *c; *b = ((*b << 12) | (*b >> 20)) & 0xffffffff;
  *a = (*a + *b) & 0xffffffff; *d ^= *a; *d = ((*d << 8) | (*d >> 24)) & 0xffffffff;
  *c = (*c + *d) & 0xffffffff; *b ^= *c; *b = ((*b << 7) | (*b >> 25)) & 0xffffffff;
}

/* doubleRoundStep of Millipede/Lib/Crypto/CtA.lean. */
void c_double_round(uint64_t *x) {
  quarter(&x[0], &x[4], &x[8], &x[12]); quarter(&x[1], &x[5], &x[9], &x[13]);
  quarter(&x[2], &x[6], &x[10], &x[14]); quarter(&x[3], &x[7], &x[11], &x[15]);
  quarter(&x[0], &x[5], &x[10], &x[15]); quarter(&x[1], &x[6], &x[11], &x[12]);
  quarter(&x[2], &x[7], &x[8], &x[13]); quarter(&x[3], &x[4], &x[9], &x[14]);
}

/* chachaBlock of Millipede/Lib/Crypto/CtA.lean. */
void c_chacha_block(const uint64_t *in, uint64_t *out) {
  uint64_t st[16];
  for (int i = 0; i < 16; i++) st[i] = in[i];
  for (int r = 0; r < 10; r++) c_double_round(st);
  for (int i = 0; i < 16; i++) out[i] = (st[i] + in[i]) & 0xffffffff;
}

/* SHA-256 of Millipede/Lib/Crypto/Sha256.lean (FIPS 180-4). */
static const uint32_t sha256_k[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
};

static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }

void c_sha256_compress(uint32_t h[8], const uint8_t blk[64]) {
  uint32_t w[64];
  for (int i = 0; i < 16; i++) {
    w[i] = ((uint32_t)blk[4 * i] << 24) | ((uint32_t)blk[4 * i + 1] << 16) |
           ((uint32_t)blk[4 * i + 2] << 8) | (uint32_t)blk[4 * i + 3];
  }
  for (int i = 16; i < 64; i++) {
    uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
    uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
    w[i] = w[i - 16] + s0 + w[i - 7] + s1;
  }
  uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
  for (int i = 0; i < 64; i++) {
    uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
    uint32_t ch = (e & f) ^ (~e & g);
    uint32_t t1 = hh + s1 + ch + sha256_k[i] + w[i];
    uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
    uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint32_t t2 = s0 + maj;
    hh = g; g = f; f = e; e = d + t1;
    d = c; c = b; b = a; a = t1 + t2;
  }
  h[0] += a; h[1] += b; h[2] += c; h[3] += d;
  h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

void c_sha256(const uint8_t *msg, uint64_t len, uint8_t out[32]) {
  uint32_t h[8] = {
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  };
  uint64_t off = 0;
  while (off + 64 <= len) { c_sha256_compress(h, msg + off); off += 64; }
  uint8_t blk[64];
  uint64_t rem = len - off;
  memset(blk, 0, sizeof(blk));
  if (rem) memcpy(blk, msg + off, rem);
  blk[rem] = 0x80;
  if (rem >= 56) {
    c_sha256_compress(h, blk);
    memset(blk, 0, sizeof(blk));
  }
  uint64_t bits = len * 8;
  for (int i = 0; i < 8; i++) blk[56 + i] = (uint8_t)(bits >> (56 - 8 * i));
  c_sha256_compress(h, blk);
  for (int i = 0; i < 8; i++) {
    out[4 * i] = (uint8_t)(h[i] >> 24);
    out[4 * i + 1] = (uint8_t)(h[i] >> 16);
    out[4 * i + 2] = (uint8_t)(h[i] >> 8);
    out[4 * i + 3] = (uint8_t)h[i];
  }
}

/* BLAKE2s-256 of Millipede/Lib/Crypto/Blake2s.lean (RFC 7693). */
static const uint32_t blake2s_iv[8] = {
  0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
  0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19
};

static const uint8_t blake2s_sigma[10][16] = {
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
  {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
  {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4},
  {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
  {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13},
  {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
  {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11},
  {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
  {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5},
  {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}
};

static inline void b2s_g(uint32_t v[16], int a, int b, int c, int d, uint32_t x, uint32_t y) {
  v[a] = v[a] + v[b] + x; v[d] = rotr32(v[d] ^ v[a], 16);
  v[c] = v[c] + v[d];     v[b] = rotr32(v[b] ^ v[c], 12);
  v[a] = v[a] + v[b] + y; v[d] = rotr32(v[d] ^ v[a], 8);
  v[c] = v[c] + v[d];     v[b] = rotr32(v[b] ^ v[c], 7);
}

void c_blake2s_compress(uint32_t h[8], const uint32_t m[16], uint64_t t, int last) {
  uint32_t v[16];
  for (int i = 0; i < 8; i++) { v[i] = h[i]; v[i + 8] = blake2s_iv[i]; }
  v[12] ^= (uint32_t)t;
  v[13] ^= (uint32_t)(t >> 32);
  if (last) v[14] ^= 0xffffffffu;
  for (int r = 0; r < 10; r++) {
    const uint8_t *s = blake2s_sigma[r];
    b2s_g(v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
    b2s_g(v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
    b2s_g(v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
    b2s_g(v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
    b2s_g(v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
    b2s_g(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
    b2s_g(v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
    b2s_g(v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
  }
  for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[i + 8];
}

void c_blake2s(const uint8_t *data, uint64_t len, uint8_t out[32]) {
  uint32_t h[8];
  for (int i = 0; i < 8; i++) h[i] = blake2s_iv[i];
  h[0] ^= 0x01010020u;
  uint64_t blocks = len == 0 ? 1 : (len + 63) / 64;
  for (uint64_t b = 0; b < blocks; b++) {
    uint8_t blk[64];
    memset(blk, 0, sizeof(blk));
    uint64_t off = b * 64;
    uint64_t take = off < len ? (len - off < 64 ? len - off : 64) : 0;
    if (take) memcpy(blk, data + off, take);
    uint32_t m[16];
    for (int k = 0; k < 16; k++) {
      m[k] = (uint32_t)blk[4 * k] | ((uint32_t)blk[4 * k + 1] << 8) |
             ((uint32_t)blk[4 * k + 2] << 16) | ((uint32_t)blk[4 * k + 3] << 24);
    }
    int last = (b + 1 == blocks);
    c_blake2s_compress(h, m, last ? len : (b + 1) * 64, last);
  }
  for (int i = 0; i < 32; i++) out[i] = (uint8_t)(h[i / 4] >> ((i % 4) * 8));
}
