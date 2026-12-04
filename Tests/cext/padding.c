/* Calls the functions of Tests/Contract/PadProbe.lean from C and prints, for each call, the bytes
   it leaves in the memory the caller lends: a struct of two words and a byte (24 bytes, padding at
   17..23) and an InBuf of capacity 16 (40 bytes, padding at 33..39). The lent bytes start as 0xA5
   in every run; the stack below the caller is filled with the byte given as the first argument
   and the call is made below a gap of the size given as the second, so two runs with different
   arguments place the callee's frame differently over different stale bytes. Each line is the
   function's name and the lent bytes in hex. */
typedef unsigned long u64;
typedef unsigned char u8;

struct pad3 { u64 a, b; u8 c; };
struct inbuf { u8 bytes[16]; u64 start, len; u8 eof; };
extern void pp_set(struct pad3 *p);
extern struct pad3 *pp_mk(struct pad3 *res, u64 x);
extern void pp_swap(struct pad3 *p, struct pad3 *q);
extern void pp_compact(struct inbuf *b);
extern struct inbuf *pp_new(struct inbuf *res);

static long sys(long n, long a, long b, long c) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
  return r;
}
static char out[4096];
static int at;
static void put(const char *s) { while (*s) out[at++] = *s++; }
static void hex(const void *p, int n) {
  const u8 *b = p;
  for (int i = 0; i < n; i++) { out[at++] = "0123456789abcdef"[b[i] >> 4]; out[at++] = "0123456789abcdef"[b[i] & 15]; }
  out[at++] = '\n';
}
static void fill(void *p, u8 v, int n) { volatile u8 *b = p; for (int i = 0; i < n; i++) b[i] = v; }

static u8 stale;
/* Fills 8 KiB of the stack below the caller with the stale byte. */
__attribute__((noinline)) static void dirty(void) { volatile u8 big[8192]; for (int i = 0; i < 8192; i++) big[i] = stale; }

static struct pad3 p, q;
static struct inbuf ib;

__attribute__((noinline)) static void calls(void) {
  fill(&p, 0xA5, sizeof p); p.a = 1; p.b = 2; p.c = 3;
  dirty(); pp_set(&p); put("set "); hex(&p, sizeof p);
  fill(&p, 0xA5, sizeof p);
  dirty(); pp_mk(&p, 40); put("mk "); hex(&p, sizeof p);
  fill(&p, 0xA5, sizeof p); p.a = 1; p.b = 2; p.c = 3;
  fill(&q, 0xA5, sizeof q); q.a = 4; q.b = 5; q.c = 6;
  dirty(); pp_swap(&p, &q); put("swap "); hex(&p, sizeof p); put("swap' "); hex(&q, sizeof q);
  fill(&ib, 0xA5, sizeof ib); for (int i = 0; i < 16; i++) ib.bytes[i] = i; ib.start = 3; ib.len = 9; ib.eof = 1;
  dirty(); pp_compact(&ib); put("compact "); hex(&ib, sizeof ib);
  fill(&ib, 0xA5, sizeof ib);
  dirty(); pp_new(&ib); put("new "); hex(&ib, sizeof ib);
}

__attribute__((noinline)) static void gapped(int gap) {
  volatile u8 g[gap];
  g[0] = 0;
  calls();
  g[gap - 1] = 0;
}

void cmain(long argc, char **argv) {
  stale = argc > 1 ? (u8)argv[1][0] : 0x11;
  int gap = argc > 2 ? (argv[2][0] - '0') * 64 + 8 : 8;
  gapped(gap);
  sys(1, 1, (long)out, at);
  sys(60, 0, 0, 0);
}
__asm__(".globl _start\n_start:\n mov (%rsp), %rdi\n lea 8(%rsp), %rsi\n and $-16, %rsp\n call cmain\n hlt\n");
