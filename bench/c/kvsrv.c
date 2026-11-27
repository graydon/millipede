/* kvsrv: a key-value server over a binary protocol, as Tests/FormatKVSrv.lean. It reads at most
   256 bytes from descriptor 0, answers each request in order with one write, and exits 0 at the
   end of the input or 1 at the first malformed request.
     request  = id:u16be op:u8 (op 1 get, 3 delete: key; op 2 put: key value)
     key      = len:u8 (<= 16) bytes;  value = len:u16be (<= 32) bytes
     response = id:u16be status:u8 (0: value; 1: nothing; 2: code:u8, 1 store full, 2 no such key)
   The store holds four keys. */
#include "rt.h"

#define CAP 256

static u8 inb[CAP];
static u64 inLen;

struct Entry {
  u8 used;
  u8 klen, vlen;
  u8 key[16], val[32];
};
static struct Entry tab[4];
static u8 out[64];

static int find(const u8 *k, u64 n) {
  for (int i = 0; i < 4; i++) {
    if (!tab[i].used || tab[i].klen != n) continue;
    u64 j = 0;
    while (j < n && tab[i].key[j] == k[j]) j++;
    if (j == n) return i;
  }
  return -1;
}

int cmain(void) {
  while (inLen < CAP) {
    long r = sys_read(0, inb + inLen, CAP - inLen);
    if (r <= 0 || (u64)r > CAP - inLen) break;
    inLen += r;
  }
  u64 pos = 0;
  while (pos < inLen) {
    if (pos + 3 > inLen) return 1;
    u8 id0 = inb[pos], id1 = inb[pos + 1], op = inb[pos + 2];
    if (op < 1 || op > 3) return 1;
    u64 p = pos + 3;
    if (p + 1 > inLen) return 1;
    u64 kn = inb[p];
    if (kn > 16 || p + 1 + kn > inLen) return 1;
    const u8 *k = inb + p + 1;
    p += 1 + kn;
    const u8 *v = 0;
    u64 vn = 0;
    if (op == 2) {
      if (p + 2 > inLen) return 1;
      vn = (u64)inb[p] << 8 | inb[p + 1];
      if (vn > 32 || p + 2 + vn > inLen) return 1;
      v = inb + p + 2;
      p += 2 + vn;
    }
    u64 n = 0;
    out[n++] = id0;
    out[n++] = id1;
    int i = find(k, kn);
    if (op == 1) {
      if (i >= 0) {
        out[n++] = 0;
        out[n++] = 0;
        out[n++] = tab[i].vlen;
        for (u64 j = 0; j < tab[i].vlen; j++) out[n++] = tab[i].val[j];
      } else {
        out[n++] = 2;
        out[n++] = 2;
      }
    } else if (op == 2) {
      if (i < 0)
        for (int s = 0; s < 4; s++)
          if (!tab[s].used) { i = s; break; }
      if (i >= 0) {
        tab[i].used = 1;
        tab[i].klen = kn;
        for (u64 j = 0; j < kn; j++) tab[i].key[j] = k[j];
        tab[i].vlen = vn;
        for (u64 j = 0; j < vn; j++) tab[i].val[j] = v[j];
        out[n++] = 1;
      } else {
        out[n++] = 2;
        out[n++] = 1;
      }
    } else {
      if (i >= 0) {
        tab[i].used = 0;
        out[n++] = 1;
      } else {
        out[n++] = 2;
        out[n++] = 2;
      }
    }
    sys_write(1, out, n);
    pos = p;
  }
  return 0;
}
