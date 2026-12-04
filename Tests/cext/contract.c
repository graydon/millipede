/* Calls sum2 and tri of Tests/Contract/Probe.lean from C with lent memory placed as the export
   contract allows (Pre.lent in Millipede/Link/X64Abi.lean): the shared range of sum2, its array's
   32 bytes, in read-only memory, both on a mapped page that ends where an unmapped page begins and
   in the object's .rodata, below the stack; a writable range and a result range on such pages and in .bss. Each check that fails
   exits with its own status; a write to a read-only byte or a read past a range faults. */
typedef unsigned long u64;

struct tri { u64 a, b, c; };
extern u64 Millipede_sum2(const u64 *s) __asm__("Millipede.Tests.Sep.A.sum2");
extern void Millipede_tri(struct tri *res, u64 *x) __asm__("Millipede.Tests.Sep.RefEntryPtr.tri");

static long sys(long n, long a, long b, long c, long d, long e, long f) {
  long r;
  register long r10 __asm__("r10") = d, r8 __asm__("r8") = e, r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return r;
}
static void die(long code) { sys(60, code, 0, 0, 0, 0, 0); for (;;) {} }

static const u64 roData[4] = {5, 7, 0, 0};
static u64 bssX;
static struct tri bssRes;

/* Two pages: the first read-write, the second inaccessible. */
static unsigned char *pages(void) {
  long p = sys(9, 0, 8192, 3, 0x22, -1, 0);
  if (p < 0) die(90);
  if (sys(10, p + 4096, 4096, 0, 0, 0, 0) != 0) die(91);
  return (unsigned char *)p;
}

void _start(void) {
  /* sum2 of an array of four cells at the end of a read-only page */
  unsigned char *p = pages();
  u64 *s = (u64 *)(p + 4096 - 32);
  s[0] = 3; s[1] = 4; s[2] = 0; s[3] = 0;
  p[4096 - 33] = 0xA5;
  if (sys(10, (long)p, 4096, 1, 0, 0, 0) != 0) die(92);
  if (Millipede_sum2(s) != 3 + 4 * 2) die(1);
  if (s[0] != 3 || s[1] != 4 || p[4096 - 33] != 0xA5) die(2);
  /* sum2 of a slice in .rodata, below the stack */
  if (Millipede_sum2(roData) != 5 + 7 * 2) die(3);
  /* tri with the word and the result at the end of writable pages, beside guard bytes */
  unsigned char *q = pages();
  u64 *x = (u64 *)(q + 4096 - 8);
  struct tri *res = (struct tri *)(q + 4096 - 8 - 8 - sizeof(struct tri));
  *x = 10;
  q[0] = 0x5A; ((u64 *)res)[3] = 0x1234;
  Millipede_tri(res, x);
  if (*x != 11 || res->a != 11 || res->b != 22 || res->c != 33) die(4);
  if (q[0] != 0x5A || ((u64 *)res)[3] != 0x1234) die(5);
  /* tri with the word and the result in .bss, below the stack */
  bssX = 1;
  Millipede_tri(&bssRes, &bssX);
  if (bssX != 2 || bssRes.a != 2 || bssRes.b != 4 || bssRes.c != 6) die(6);
  die(0);
}
