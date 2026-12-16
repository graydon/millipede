/* Call the selected sample functions of Millipede.Tests.SelectSamples for AArch64 and RISC-V 64,
   compiled freestanding and executed under qemu. `call_checked` calls a sample with canaries in
   every callee-saved register and records any change in `saved_bad`, and the C callees check
   that `sp` is 16-byte aligned at each call. Exits with status 0 when every check passes. */
typedef unsigned long u64;
typedef unsigned int u32;
typedef unsigned long size_t;

typedef struct { u64 quot, rem; } pair;

u64 mp_add3(u64, u64, u64);
pair mp_divrem(u64, u64);
u64 mp_shifts(u64, u64);
u64 mp_sum8(u64, u64, u64, u64, u64, u64, u64, u64);
u64 mp_call8(u64);
u64 mp_rotate(u64, u64, u64);
u64 mp_memops(u64 *, u64);
u64 mp_write(u64, const void *, u64);
u64 mp_compare(u64, u64);
u64 mp_loop(u64);
u64 mp_imm(u64);
u64 mp_callsaved(u64, u64);

/* ---- The system interface ---- */

#define SYS_CLOSE 57
#define SYS_PIPE2 59
#define SYS_READ 63
#define SYS_WRITE 64

#if defined(__aarch64__)
static long sys3(long n, long a, long b, long c) {
  register long x8 __asm__("x8") = n;
  register long x0 __asm__("x0") = a;
  register long x1 __asm__("x1") = b;
  register long x2 __asm__("x2") = c;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
  return x0;
}
__asm__("  .text\n  .globl _start\n_start:\n  mov x29, xzr\n  mov x30, xzr\n  bl harness_main\n"
        "  mov x8, #94\n  svc 0\n");
#elif defined(__riscv)
static long sys3(long n, long a, long b, long c) {
  register long a7 __asm__("a7") = n;
  register long a0 __asm__("a0") = a;
  register long a1 __asm__("a1") = b;
  register long a2 __asm__("a2") = c;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2) : "memory");
  return a0;
}
__asm__("  .text\n  .globl _start\n_start:\n  mv s0, zero\n  call harness_main\n"
        "  li a7, 94\n  ecall\n");
#else
#error "an AArch64 or RISC-V 64 target"
#endif

void *memcpy(void *d, const void *s, size_t n) {
  unsigned char *a = d;
  const unsigned char *b = s;
  while (n--) *a++ = *b++;
  return d;
}

void *memset(void *d, int c, size_t n) {
  unsigned char *a = d;
  while (n--) *a++ = (unsigned char)c;
  return d;
}

static int my_memcmp(const void *a, const void *b, size_t n) {
  const unsigned char *p = a, *q = b;
  for (size_t i = 0; i < n; i++) {
    if (p[i] != q[i]) return (int)p[i] - (int)q[i];
  }
  return 0;
}

static void say(const char *s) {
  size_t n = 0;
  while (s[n]) n++;
  sys3(SYS_WRITE, 1, (long)s, (long)n);
}

static void say_u64(u64 v) {
  char buf[24];
  int i = 24;
  do { buf[--i] = (char)('0' + (v % 10)); v /= 10; } while (v);
  sys3(SYS_WRITE, 1, (long)(buf + i), (long)(24 - i));
}

static int failures;
u64 misaligned;
u64 saved_bad;

static char *put_str(char *p, const char *s) {
  while (*s) *p++ = *s++;
  return p;
}

static char *put_u64(char *p, u64 v) {
  char tmp[24];
  int i = 0;
  do { tmp[i++] = (char)('0' + (v % 10)); v /= 10; } while (v);
  while (i > 0) *p++ = tmp[--i];
  return p;
}

static void fmt1(char *buf, const char *fn, u64 a, const char *suffix) {
  char *p = put_str(buf, fn);
  *p++ = '(';
  p = put_u64(p, a);
  *p++ = ')';
  p = put_str(p, suffix);
  *p = 0;
}

static void fmt2(char *buf, const char *fn, u64 a, u64 b) {
  char *p = put_str(buf, fn);
  *p++ = '(';
  p = put_u64(p, a);
  *p++ = ',';
  p = put_u64(p, b);
  *p++ = ')';
  *p = 0;
}

static void check(const char *what, u64 got, u64 want) {
  if (got != want) {
    say("FAIL "); say(what); say(": got "); say_u64(got); say(", want "); say_u64(want);
    say("\n");
    failures++;
  }
}

/* ---- C callees with stack-alignment check ---- */

u64 c_sum8_impl(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f, u64 g, u64 h) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h;
}

u64 c_triple_impl(u64 x, u64 y, u64 z) {
  return x * 100 + y * 10 + z;
}

u64 c_sum8(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f, u64 g, u64 h);
u64 c_triple(u64 x, u64 y, u64 z);

#if defined(__aarch64__)
__asm__(
  "  .text\n"
  "  .globl c_sum8\n"
  "  .type c_sum8,%function\n"
  "c_sum8:\n"
  "  mov x16, sp\n"
  "  tst x16, #15\n"
  "  b.eq 1f\n"
  "  adrp x17, misaligned\n"
  "  ldr x16, [x17, :lo12:misaligned]\n"
  "  add x16, x16, #1\n"
  "  str x16, [x17, :lo12:misaligned]\n"
  "1:\n"
  "  b c_sum8_impl\n"
  "  .globl c_triple\n"
  "  .type c_triple,%function\n"
  "c_triple:\n"
  "  mov x16, sp\n"
  "  tst x16, #15\n"
  "  b.eq 1f\n"
  "  adrp x17, misaligned\n"
  "  ldr x16, [x17, :lo12:misaligned]\n"
  "  add x16, x16, #1\n"
  "  str x16, [x17, :lo12:misaligned]\n"
  "1:\n"
  "  b c_triple_impl\n");
#else
__asm__(
  "  .text\n"
  "  .globl c_sum8\n"
  "  .type c_sum8,@function\n"
  "c_sum8:\n"
  "  andi t0, sp, 15\n"
  "  beqz t0, 1f\n"
  "  la t1, misaligned\n"
  "  ld t0, 0(t1)\n"
  "  addi t0, t0, 1\n"
  "  sd t0, 0(t1)\n"
  "1:\n"
  "  j c_sum8_impl\n"
  "  .globl c_triple\n"
  "  .type c_triple,@function\n"
  "c_triple:\n"
  "  andi t0, sp, 15\n"
  "  beqz t0, 1f\n"
  "  la t1, misaligned\n"
  "  ld t0, 0(t1)\n"
  "  addi t0, t0, 1\n"
  "  sd t0, 0(t1)\n"
  "1:\n"
  "  j c_triple_impl\n");
#endif

/* ---- Callee-saved register checker ---- */

u64 canary_vals[12] = {
  0x1111111111111111ull, 0x2222222222222222ull, 0x3333333333333333ull, 0x4444444444444444ull,
  0x5555555555555555ull, 0x6666666666666666ull, 0x7777777777777777ull, 0x8888888888888888ull,
  0x9999999999999999ull, 0xAAAAAAAAAAAAAAAAull, 0xBBBBBBBBBBBBBBBBull, 0xCCCCCCCCCCCCCCCCull
};

u64 call_checked(void *f, u64 a, u64 b, u64 c);

#if defined(__aarch64__)
__asm__(
  "  .text\n"
  "  .globl call_checked\n"
  "  .type call_checked,%function\n"
  "call_checked:\n"
  "  stp x19, x20, [sp, #-96]!\n"
  "  stp x21, x22, [sp, #16]\n"
  "  stp x23, x24, [sp, #32]\n"
  "  stp x25, x26, [sp, #48]\n"
  "  stp x27, x28, [sp, #64]\n"
  "  stp x29, x30, [sp, #80]\n"
  "  mov x16, x0\n"
  "  mov x0, x1\n"
  "  mov x1, x2\n"
  "  mov x2, x3\n"
  "  adrp x17, canary_vals\n"
  "  add x17, x17, :lo12:canary_vals\n"
  "  ldp x19, x20, [x17]\n"
  "  ldp x21, x22, [x17, #16]\n"
  "  ldp x23, x24, [x17, #32]\n"
  "  ldp x25, x26, [x17, #48]\n"
  "  ldp x27, x28, [x17, #64]\n"
  "  ldr x29, [x17, #80]\n"
  "  blr x16\n"
  "  adrp x17, canary_vals\n"
  "  add x17, x17, :lo12:canary_vals\n"
  "  mov x11, #0\n"
  "  ldr x9, [x17, #0]\n  cmp x19, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #8]\n  cmp x20, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #16]\n  cmp x21, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #24]\n  cmp x22, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #32]\n  cmp x23, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #40]\n  cmp x24, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #48]\n  cmp x25, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #56]\n  cmp x26, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #64]\n  cmp x27, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #72]\n  cmp x28, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  ldr x9, [x17, #80]\n  cmp x29, x9\n  cset x10, ne\n  orr x11, x11, x10\n"
  "  adrp x17, saved_bad\n"
  "  ldr x9, [x17, :lo12:saved_bad]\n"
  "  orr x9, x9, x11\n"
  "  str x9, [x17, :lo12:saved_bad]\n"
  "  ldp x21, x22, [sp, #16]\n"
  "  ldp x23, x24, [sp, #32]\n"
  "  ldp x25, x26, [sp, #48]\n"
  "  ldp x27, x28, [sp, #64]\n"
  "  ldp x29, x30, [sp, #80]\n"
  "  ldp x19, x20, [sp], #96\n"
  "  ret\n");
#else
__asm__(
  "  .text\n"
  "  .globl call_checked\n"
  "  .type call_checked,@function\n"
  "call_checked:\n"
  "  addi sp, sp, -112\n"
  "  sd s0, 0(sp)\n  sd s1, 8(sp)\n  sd s2, 16(sp)\n  sd s3, 24(sp)\n"
  "  sd s4, 32(sp)\n  sd s5, 40(sp)\n  sd s6, 48(sp)\n  sd s7, 56(sp)\n"
  "  sd s8, 64(sp)\n  sd s9, 72(sp)\n  sd s10, 80(sp)\n  sd s11, 88(sp)\n"
  "  sd ra, 96(sp)\n"
  "  mv t0, a0\n"
  "  mv a0, a1\n"
  "  mv a1, a2\n"
  "  mv a2, a3\n"
  "  la t1, canary_vals\n"
  "  ld s0, 0(t1)\n  ld s1, 8(t1)\n  ld s2, 16(t1)\n  ld s3, 24(t1)\n"
  "  ld s4, 32(t1)\n  ld s5, 40(t1)\n  ld s6, 48(t1)\n  ld s7, 56(t1)\n"
  "  ld s8, 64(t1)\n  ld s9, 72(t1)\n  ld s10, 80(t1)\n  ld s11, 88(t1)\n"
  "  jalr ra, 0(t0)\n"
  "  la t1, canary_vals\n"
  "  li t4, 0\n"
  "  ld t2, 0(t1)\n  xor t3, s0, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 8(t1)\n  xor t3, s1, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 16(t1)\n  xor t3, s2, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 24(t1)\n  xor t3, s3, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 32(t1)\n  xor t3, s4, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 40(t1)\n  xor t3, s5, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 48(t1)\n  xor t3, s6, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 56(t1)\n  xor t3, s7, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 64(t1)\n  xor t3, s8, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 72(t1)\n  xor t3, s9, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 80(t1)\n  xor t3, s10, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  ld t2, 88(t1)\n  xor t3, s11, t2\n  sltu t3, zero, t3\n  or t4, t4, t3\n"
  "  la t1, saved_bad\n"
  "  ld t2, 0(t1)\n"
  "  or t2, t2, t4\n"
  "  sd t2, 0(t1)\n"
  "  ld s0, 0(sp)\n  ld s1, 8(sp)\n  ld s2, 16(sp)\n  ld s3, 24(sp)\n"
  "  ld s4, 32(sp)\n  ld s5, 40(sp)\n  ld s6, 48(sp)\n  ld s7, 56(sp)\n"
  "  ld s8, 64(sp)\n  ld s9, 72(sp)\n  ld s10, 80(sp)\n  ld s11, 88(sp)\n"
  "  ld ra, 96(sp)\n"
  "  addi sp, sp, 112\n"
  "  ret\n");
#endif

static u64 shifts(u64 x, u64 n) { return (x << (n % 64)) ^ (x >> ((n + 1) % 64)); }

static u64 compare(u64 a, u64 b) {
  return (a == b) | (a != b) << 1 | (a < b) << 2 | (a <= b) << 3 | (a > b) << 4 | (a >= b) << 5;
}

static u64 loop(u64 n) {
  u64 sum = 0;
  for (u64 i = 0; i < n; i++) sum += i * i;
  return sum;
}

static u64 imm(u64 x) {
  return ((x + 0xFFFFFFFFull) ^ 0x8000000000000005ull) - 0xFFFFFFFFFFFFFFFFull + (x - 0x80000000ull);
}

int harness_main(void) {
  static const u64 values[] = {0, 1, 2, 3, 7, 63, 64, 65, 1000, 0x7FFFFFFF, 0x80000000,
                               0xFFFFFFFF, 0x123456789ABCDEFull, 0x8000000000000000ull,
                               0xFFFFFFFFFFFFFFFFull};
  const int count = (int)(sizeof values / sizeof values[0]);
  char name[64];
  for (int i = 0; i < count; i++) {
    u64 a = values[i];
    for (int j = 0; j < count; j++) {
      u64 b = values[j];
      fmt2(name, "mp_add3", (u64)i, (u64)j);
      check(name, call_checked((void *)mp_add3, a, b, a ^ b), a + b + (a ^ b));
      pair qr = mp_divrem(a, b);
      fmt2(name, "mp_divrem quot ", (u64)i, (u64)j);
      check(name, qr.quot, b ? a / b : 0);
      fmt2(name, "mp_divrem rem ", (u64)i, (u64)j);
      check(name, qr.rem, b ? a % b : 0);
      fmt2(name, "mp_shifts", (u64)i, (u64)j);
      check(name, call_checked((void *)mp_shifts, a, b, 0), shifts(a, b));
      fmt2(name, "mp_compare", (u64)i, (u64)j);
      check(name, call_checked((void *)mp_compare, a, b, 0), compare(a, b));
      fmt2(name, "mp_rotate", (u64)i, (u64)j);
      check(name, call_checked((void *)mp_rotate, a, b, a + 3), (a + 3) * 100 + a * 10 + b);
      fmt2(name, "mp_callsaved", (u64)i, (u64)j);
      check(name, call_checked((void *)mp_callsaved, a, b, 0),
            (a * 100 + b * 10 + a) + 2 * (b * 100 + a * 10 + b));
    }
    fmt1(name, "mp_sum8", (u64)i, "");
    check(name, mp_sum8(a, a + 1, a * 3, 5, a ^ 9, 6, a + 7, 8),
          a + 2 * (a + 1) + 3 * (a * 3) + 4 * 5 + 5 * (a ^ 9) + 6 * 6 + 7 * (a + 7) + 8 * 8);
    fmt1(name, "mp_call8", (u64)i, "");
    check(name, call_checked((void *)mp_call8, a, 0, 0),
          c_sum8(a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7) + a);
    fmt1(name, "mp_imm", (u64)i, "");
    check(name, call_checked((void *)mp_imm, a, 0, 0), imm(a));
    u64 buf[2] = {0x1122334455667788ull, 0xAAAAAAAAAAAAAAAAull};
    u64 word = (a & ~0xFFFF0000FF000000ull) | 0xAB000000ull | 0x1234000000000000ull;
    fmt1(name, "mp_memops", (u64)i, "");
    check(name, mp_memops(buf, a), word + 0x7788 + 0x77);
    fmt1(name, "mp_memops", (u64)i, " store");
    check(name, buf[1], 0xAAAAAAAA00000000ull | (word & 0xFFFFFFFF));
  }
  for (u64 n = 0; n < 40; n += 3) {
    fmt1(name, "mp_loop", n, "");
    check(name, call_checked((void *)mp_loop, n, 0, 0), loop(n));
  }
  static const char text[] = "select: write\n";
  int pipefd[2];
  if (sys3(SYS_PIPE2, (long)pipefd, 0, 0) != 0) return 2;
  check("mp_write", mp_write((u64)pipefd[1], text, sizeof text - 1), (sizeof text - 1) * 1001);
  char back[sizeof text] = {0};
  check("mp_write bytes", (u64)sys3(SYS_READ, pipefd[0], (long)back, sizeof text - 1),
        sizeof text - 1);
  check("mp_write text", (u64)my_memcmp(back, text, sizeof text - 1), 0);
  sys3(SYS_CLOSE, pipefd[0], 0, 0);
  sys3(SYS_CLOSE, pipefd[1], 0, 0);
  check("callee-saved registers kept", saved_bad, 0);
  check("stack aligned at calls", misaligned, 0);
  if (failures == 0) say("harness: ok\n");
  return failures == 0 ? 0 : 1;
}
