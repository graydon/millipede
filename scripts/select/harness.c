/* Call the selected sample functions of Millipede.Tests.SelectSamples and compare each result
   with the value computed here. `call_checked` calls a sample with known values in the
   callee-saved registers and checks them afterwards, and the C callees check that the stack is
   16-byte aligned at each call. Exits with status 0 when every check passes. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

typedef uint64_t u64;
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

static int failures;
static int misaligned;

static void check(const char *what, u64 got, u64 want) {
  if (got != want) {
    printf("FAIL %s: got %llu, want %llu\n", what, (unsigned long long)got,
           (unsigned long long)want);
    failures++;
  }
}

/* The frame address of an -O0 function is its entry rsp minus 8, a multiple of 16 exactly when
   the caller's rsp was at the call. */
#define CHECK_ALIGNED() \
  if (((uintptr_t)__builtin_frame_address(0)) % 16 != 0) misaligned++

u64 c_sum8(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f, u64 g, u64 h) {
  CHECK_ALIGNED();
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h;
}

u64 c_triple(u64 x, u64 y, u64 z) {
  CHECK_ALIGNED();
  return x * 100 + y * 10 + z;
}

/* call_checked(f, a, b, c) calls f(a, b, c) with fixed values in rbx, rbp and r12-r15, and sets
   saved_bad when f changes one of them. */
u64 saved_bad;
u64 call_checked(void *f, u64 a, u64 b, u64 c);
__asm__(
  ".text\n"
  ".globl call_checked\n"
  "call_checked:\n"
  "  push %rbx\n  push %rbp\n  push %r12\n  push %r13\n  push %r14\n  push %r15\n"
  "  sub $8, %rsp\n"
  "  mov %rdi, %rax\n  mov %rsi, %rdi\n  mov %rdx, %rsi\n  mov %rcx, %rdx\n"
  "  mov $0x1111111111111111, %rbx\n  mov $0x5555555555555555, %rbp\n"
  "  mov $0x1212121212121212, %r12\n  mov $0x1313131313131313, %r13\n"
  "  mov $0x1414141414141414, %r14\n  mov $0x1515151515151515, %r15\n"
  "  call *%rax\n"
  "  xor %ecx, %ecx\n"
  "  mov $0x1111111111111111, %rdx\n  cmp %rdx, %rbx\n  setne %cl\n  or %rcx, saved_bad(%rip)\n"
  "  mov $0x5555555555555555, %rdx\n  cmp %rdx, %rbp\n  setne %cl\n  or %rcx, saved_bad(%rip)\n"
  "  mov $0x1212121212121212, %rdx\n  cmp %rdx, %r12\n  setne %cl\n  or %rcx, saved_bad(%rip)\n"
  "  mov $0x1313131313131313, %rdx\n  cmp %rdx, %r13\n  setne %cl\n  or %rcx, saved_bad(%rip)\n"
  "  mov $0x1414141414141414, %rdx\n  cmp %rdx, %r14\n  setne %cl\n  or %rcx, saved_bad(%rip)\n"
  "  mov $0x1515151515151515, %rdx\n  cmp %rdx, %r15\n  setne %cl\n  or %rcx, saved_bad(%rip)\n"
  "  add $8, %rsp\n"
  "  pop %r15\n  pop %r14\n  pop %r13\n  pop %r12\n  pop %rbp\n  pop %rbx\n"
  "  ret\n");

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

int main(void) {
  static const u64 values[] = {0, 1, 2, 3, 7, 63, 64, 65, 1000, 0x7FFFFFFF, 0x80000000,
                               0xFFFFFFFF, 0x123456789ABCDEFull, 0x8000000000000000ull,
                               0xFFFFFFFFFFFFFFFFull};
  const int count = sizeof values / sizeof values[0];
  char name[64];
  for (int i = 0; i < count; i++) {
    u64 a = values[i];
    for (int j = 0; j < count; j++) {
      u64 b = values[j];
      sprintf(name, "mp_add3(%d,%d)", i, j);
      check(name, call_checked((void *)mp_add3, a, b, a ^ b), a + b + (a ^ b));
      pair qr = mp_divrem(a, b);
      sprintf(name, "mp_divrem quot (%d,%d)", i, j);
      check(name, qr.quot, b ? a / b : 0);
      sprintf(name, "mp_divrem rem (%d,%d)", i, j);
      check(name, qr.rem, b ? a % b : 0);
      sprintf(name, "mp_shifts(%d,%d)", i, j);
      check(name, call_checked((void *)mp_shifts, a, b, 0), shifts(a, b));
      sprintf(name, "mp_compare(%d,%d)", i, j);
      check(name, call_checked((void *)mp_compare, a, b, 0), compare(a, b));
      sprintf(name, "mp_rotate(%d,%d)", i, j);
      check(name, call_checked((void *)mp_rotate, a, b, a + 3), (a + 3) * 100 + a * 10 + b);
      sprintf(name, "mp_callsaved(%d,%d)", i, j);
      check(name, call_checked((void *)mp_callsaved, a, b, 0),
            (a * 100 + b * 10 + a) + 2 * (b * 100 + a * 10 + b));
    }
    sprintf(name, "mp_sum8(%d)", i);
    check(name, mp_sum8(a, a + 1, a * 3, 5, a ^ 9, 6, a + 7, 8),
          a + 2 * (a + 1) + 3 * (a * 3) + 4 * 5 + 5 * (a ^ 9) + 6 * 6 + 7 * (a + 7) + 8 * 8);
    sprintf(name, "mp_call8(%d)", i);
    check(name, call_checked((void *)mp_call8, a, 0, 0),
          c_sum8(a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7) + a);
    sprintf(name, "mp_imm(%d)", i);
    check(name, call_checked((void *)mp_imm, a, 0, 0), imm(a));
    u64 buf[2] = {0x1122334455667788ull, 0xAAAAAAAAAAAAAAAAull};
    u64 word = (a & ~0xFFFF0000FF000000ull) | 0xAB000000ull | 0x1234000000000000ull;
    sprintf(name, "mp_memops(%d)", i);
    check(name, mp_memops(buf, a), word + 0x7788 + 0x77);
    sprintf(name, "mp_memops(%d) store", i);
    check(name, buf[1], 0xAAAAAAAA00000000ull | (word & 0xFFFFFFFF));
  }
  for (u64 n = 0; n < 40; n += 3) {
    sprintf(name, "mp_loop(%llu)", (unsigned long long)n);
    check(name, call_checked((void *)mp_loop, n, 0, 0), loop(n));
  }
  static const char text[] = "select: write\n";
  int pipefd[2];
  if (pipe(pipefd) != 0) return 2;
  check("mp_write", mp_write(pipefd[1], text, sizeof text - 1), (sizeof text - 1) * 1001);
  char back[sizeof text] = {0};
  check("mp_write bytes", read(pipefd[0], back, sizeof text - 1), sizeof text - 1);
  check("mp_write text", memcmp(back, text, sizeof text - 1), 0);
  check("callee-saved registers kept", saved_bad, 0);
  check("stack aligned at calls", misaligned, 0);
  if (failures == 0) printf("harness: ok\n");
  return failures == 0 ? 0 : 1;
}
