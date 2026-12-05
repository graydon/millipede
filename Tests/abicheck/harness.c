/* The C side of scripts/check/abi-check.sh, which checks that the exports of Tests/Abi/Lib.lean
   and their calls of C functions follow the System V AMD64 calling convention.

   Every call of an export goes through the trampoline `tramp`, which forwards the six argument
   registers and four stack words to the address in `tramp_real`, after loading canaries into the
   callee-saved registers rbx, rbp and r12-r15. After the call it records in `tramp_bad` each of
   them that changed, and it records rsp before and after the call, the hidden result address rdi
   and the returned rax. `tramp` enters its callee with rsp + 8 a multiple of 16.

   The C functions that the exports call check that rsp + 8 is a multiple of 16 at their entry,
   write a buffer below their frame and overwrite every caller-saved register before they return.

   Each case runs in a child process, so a case that crashes fails alone. A case marked as a known
   deviation must fail, and the harness reports it; a known deviation that passes fails the run, so
   the table of deviations stays true. The first argument selects a mutant, a stub between the
   trampoline and every export that breaks one rule of the convention; under a mutant the harness
   exits with status 0 only when some case that should pass fails. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

typedef uint64_t u64;

u64 tramp_real, tramp_bad, tramp_rdi, tramp_rax, tramp_rsp_in, tramp_rsp_out, tramp_target;
u64 c_bad;

__asm__(
  ".text\n"
  ".globl tramp\n"
  "tramp:\n"
  "  push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n"
  "  sub $40, %rsp\n"
  "  mov 96(%rsp), %rax\n mov %rax, 0(%rsp)\n"
  "  mov 104(%rsp), %rax\n mov %rax, 8(%rsp)\n"
  "  mov 112(%rsp), %rax\n mov %rax, 16(%rsp)\n"
  "  mov 120(%rsp), %rax\n mov %rax, 24(%rsp)\n"
  "  mov %rdi, tramp_rdi(%rip)\n"
  "  mov %rsp, tramp_rsp_in(%rip)\n"
  "  movabs $0x1111111111111111, %rbx\n"
  "  movabs $0x2222222222222222, %rbp\n"
  "  movabs $0x3333333333333333, %r12\n"
  "  movabs $0x4444444444444444, %r13\n"
  "  movabs $0x5555555555555555, %r14\n"
  "  movabs $0x6666666666666666, %r15\n"
  "  call *tramp_target(%rip)\n"
  "  mov %rax, tramp_rax(%rip)\n"
  "  mov %rsp, tramp_rsp_out(%rip)\n"
  "  movabs $0x1111111111111111, %r11\n cmp %r11, %rbx\n je 1f\n orq $1, tramp_bad(%rip)\n1:\n"
  "  movabs $0x2222222222222222, %r11\n cmp %r11, %rbp\n je 1f\n orq $2, tramp_bad(%rip)\n1:\n"
  "  movabs $0x3333333333333333, %r11\n cmp %r11, %r12\n je 1f\n orq $4, tramp_bad(%rip)\n1:\n"
  "  movabs $0x4444444444444444, %r11\n cmp %r11, %r13\n je 1f\n orq $8, tramp_bad(%rip)\n1:\n"
  "  movabs $0x5555555555555555, %r11\n cmp %r11, %r14\n je 1f\n orq $16, tramp_bad(%rip)\n1:\n"
  "  movabs $0x6666666666666666, %r11\n cmp %r11, %r15\n je 1f\n orq $32, tramp_bad(%rip)\n1:\n"
  "  add $40, %rsp\n"
  "  pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n"
  "  ret\n"
  /* the mutants: each stands between tramp and the export */
  "mut_rbx:\n  xor %ebx, %ebx\n  jmp *tramp_real(%rip)\n"
  "mut_swap:\n  xchg %rdi, %rsi\n  jmp *tramp_real(%rip)\n"
  "mut_align:\n  call *tramp_real(%rip)\n  ret\n"
  "mut_rdx:\n  sub $8, %rsp\n  call *tramp_real(%rip)\n  add $8, %rsp\n  not %rdx\n  ret\n"
  "mut_retptr:\n  sub $8, %rsp\n  call *tramp_real(%rip)\n  add $8, %rsp\n  add $8, %rax\n  ret\n"
  "mut_stack:\n  sub $40, %rsp\n"
  "  mov 56(%rsp), %rax\n mov %rax, 8(%rsp)\n"
  "  mov 48(%rsp), %rax\n mov %rax, 0(%rsp)\n"
  "  mov 64(%rsp), %rax\n mov %rax, 16(%rsp)\n"
  "  mov 72(%rsp), %rax\n mov %rax, 24(%rsp)\n"
  "  call *tramp_real(%rip)\n  add $40, %rsp\n  ret\n"
);
void tramp(void);
void mut_rbx(void), mut_swap(void), mut_align(void), mut_rdx(void), mut_retptr(void), mut_stack(void);

/* ---- the C functions that the exports call ---- */

/* Records a misaligned entry; `fa` is the function's frame address, which is rsp at entry - 8. */
static void entry_check(void *fa) {
  if (((uintptr_t)fa + 16) % 16 != 0) c_bad |= 1;
}
/* Writes 128 bytes below the frame and overwrites the caller-saved registers but rax and rdx. */
#define CLOBBER do { volatile char junk[128]; memset((char *)junk, 0xa5, sizeof junk); \
  __asm__ volatile("mov $0x5a5a5a5a, %%ecx\n mov %%rcx, %%rsi\n mov %%rcx, %%rdi\n mov %%rcx, %%r8\n" \
    "mov %%rcx, %%r9\n mov %%rcx, %%r10\n mov %%rcx, %%r11" ::: "rcx", "rsi", "rdi", "r8", "r9", \
    "r10", "r11", "memory"); } while (0)

u64 c_w1(u64 a) {
  entry_check(__builtin_frame_address(0));
  CLOBBER;
  return a * 5 + 1;
}
u64 c_w6(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f) {
  entry_check(__builtin_frame_address(0));
  CLOBBER;
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f;
}
u64 c_bytes(const unsigned char *s, u64 n, u64 x) {
  entry_check(__builtin_frame_address(0));
  u64 k = 0;
  for (u64 i = 0; i < n; i++) k = k * 10 + s[i];
  CLOBBER;
  return k + 100000 * x;
}
struct pair { u64 lo, hi; };
struct pair c_pair(u64 a) {
  entry_check(__builtin_frame_address(0));
  CLOBBER;
  struct pair p = { a * 2, a + 7 };
  return p;
}

/* ---- the exports ---- */
#define MP(n) mpc_Millipede_Tests_Abi_Lib_##n
struct tri { u64 a, b, c; };
u64 MP(w1)(u64);
u64 MP(w2)(u64, u64);
u64 MP(w3)(u64, u64, u64);
u64 MP(w4)(u64, u64, u64, u64);
u64 MP(w5)(u64, u64, u64, u64, u64);
u64 MP(w6)(u64, u64, u64, u64, u64, u64);
void MP(addTo)(u64 *, u64);
u64 MP(readRef)(const u64 *, u64);
u64 MP(sliceSum)(const u64 *, u64, u64);
struct pair MP(pairRet)(u64, u64);
struct tri MP(triRet)(u64, u64, u64);
u64 MP(pairArg)(struct pair, u64);
u64 MP(triArg)(struct tri, u64);
struct pair MP(mkPair)(u64, u64);
u64 MP(narrow)(u64, u64);
unsigned char MP(byteRet)(u64);
void MP(fillSlice)(u64 *, u64, u64);
u64 MP(callW1)(u64, u64, u64, u64, u64, u64);
u64 MP(callW6)(u64, u64, u64, u64, u64, u64);
u64 MP(callBytes)(u64);
u64 MP(callPair)(u64);
#ifdef WIDE
#define MW(n) mpc_Millipede_Tests_Abi_Wide_##n
u64 MW(w7)(u64, u64, u64, u64, u64, u64, u64);
u64 MW(w8)(u64, u64, u64, u64, u64, u64, u64, u64);
u64 MW(w9)(u64, u64, u64, u64, u64, u64, u64, u64, u64);
#endif

/* Calls `fn` through the trampoline as a function of type `T`. */
#define VIA(T, fn) (tramp_target = (u64)(mutant ? mutant : (void (*)(void))(fn)), \
  tramp_real = (u64)(fn), (T)(void (*)(void))tramp)

static void (*mutant)(void);
static const char *why;

/* Whether the trampoline saw the callee-saved registers and rsp kept, and no C callee saw a
   misaligned entry. */
static int invariants(void) {
  if (tramp_bad) { why = "a callee-saved register changed"; return 0; }
  if (tramp_rsp_in != tramp_rsp_out) { why = "rsp changed across the call"; return 0; }
  if (c_bad) { why = "a C callee was entered with rsp + 8 not a multiple of 16"; return 0; }
  return 1;
}
#define EXPECT(e) do { if (!(e)) { why = "wrong value: " #e; return 0; } } while (0)

static int t_w1(void) { EXPECT(VIA(u64 (*)(u64), MP(w1))(41) == 42); return invariants(); }
static int t_w2(void) { EXPECT(VIA(u64 (*)(u64, u64), MP(w2))(1, 10) == 21); return invariants(); }
static int t_w3(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64), MP(w3))(1, 10, 100) == 321); return invariants();
}
static int t_w4(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64), MP(w4))(1, 10, 100, 1000) == 4321); return invariants();
}
static int t_w5(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64, u64), MP(w5))(1, 10, 100, 1000, 10000) == 54321);
  return invariants();
}
static int t_w6(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64, u64, u64), MP(w6))(1, 10, 100, 1000, 10000, 100000)
    == 654321);
  return invariants();
}
static int t_addTo(void) {
  u64 v = 30;
  VIA(void (*)(u64 *, u64), MP(addTo))(&v, 12);
  EXPECT(v == 42); return invariants();
}
static int t_readRef(void) {
  u64 v = 30;
  EXPECT(VIA(u64 (*)(const u64 *, u64), MP(readRef))(&v, 4) == 42); return invariants();
}
static int t_sliceSum(void) {
  u64 a[4] = { 3, 4, 100, 100 };
  EXPECT(VIA(u64 (*)(const u64 *, u64, u64), MP(sliceSum))(a, 2, 1000) == 1011);
  return invariants();
}
static int t_pairRet(void) {
  struct pair p = VIA(struct pair (*)(u64, u64), MP(pairRet))(10, 20);
  EXPECT(p.lo == 11 && p.hi == 22); return invariants();
}
static int t_triRet(void) {
  struct tri t = VIA(struct tri (*)(u64, u64, u64), MP(triRet))(10, 20, 30);
  EXPECT(t.a == 11 && t.b == 22 && t.c == 33);
  if (tramp_rax != tramp_rdi) { why = "rax is not the hidden result address"; return 0; }
  return invariants();
}
static int t_pairArg(void) {
  struct pair p = { 1, 10 };
  EXPECT(VIA(u64 (*)(struct pair, u64), MP(pairArg))(p, 100) == 321); return invariants();
}
static int t_triArg(void) {
  struct tri t = { 1, 10, 100 };
  EXPECT(VIA(u64 (*)(struct tri, u64), MP(triArg))(t, 1000) == 4321); return invariants();
}
static int t_mkPair(void) {
  struct pair p = VIA(struct pair (*)(u64, u64), MP(mkPair))(10, 20);
  EXPECT(p.lo == 11 && p.hi == 22); return invariants();
}
/* The narrow arguments come with their upper bits set, which the convention allows. */
static int t_narrow(void) {
  EXPECT(VIA(u64 (*)(u64, u64), MP(narrow))(0xffffffffffffff05, 1000) == 1005);
  return invariants();
}
static int t_byteRet(void) {
  EXPECT(VIA(unsigned char (*)(u64), MP(byteRet))(0x341) == 0x42); return invariants();
}
static int t_fillSlice(void) {
  u64 a[4] = { 0, 0, 7, 7 };
  VIA(void (*)(u64 *, u64, u64), MP(fillSlice))(a, 2, 40);
  EXPECT(a[0] == 40 && a[1] == 41 && a[2] == 7); return invariants();
}
static int t_callW1(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64, u64, u64), MP(callW1))(1, 10, 100, 1000, 10000, 100000)
    == 654321 + 6);
  return invariants();
}
static int t_callW6(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64, u64, u64), MP(callW6))(1, 10, 100, 1000, 10000, 100000)
    == 8 * 654321);
  return invariants();
}
static int t_callBytes(void) {
  EXPECT(VIA(u64 (*)(u64), MP(callBytes))(2) == 31415 + 200000 + 2); return invariants();
}
static int t_callPair(void) {
  EXPECT(VIA(u64 (*)(u64), MP(callPair))(5) == 30 + 12 + 5); return invariants();
}
#ifdef WIDE
static int t_w7(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64, u64, u64, u64), MW(w7))(1, 2, 3, 4, 5, 6, 7) == 140);
  return invariants();
}
static int t_w8(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64, u64, u64, u64, u64), MW(w8))(1, 2, 3, 4, 5, 6, 7, 8)
    == 204);
  return invariants();
}
static int t_w9(void) {
  EXPECT(VIA(u64 (*)(u64, u64, u64, u64, u64, u64, u64, u64, u64), MW(w9))
    (1, 2, 3, 4, 5, 6, 7, 8, 9) == 285);
  return invariants();
}
#endif

#ifndef KNOWN_PAIRARG
#define KNOWN_PAIRARG 0
#endif
#ifndef KNOWN_TRIARG
#define KNOWN_TRIARG 0
#endif

/* A case: its name, its test, and whether it is a known deviation from the convention. */
struct test { const char *name; int (*run)(void); int known; };
static const struct test tests[] = {
  { "C calls a function of 1 word", t_w1, 0 },
  { "C calls a function of 2 words", t_w2, 0 },
  { "C calls a function of 3 words", t_w3, 0 },
  { "C calls a function of 4 words", t_w4, 0 },
  { "C calls a function of 5 words", t_w5, 0 },
  { "C calls a function of 6 words", t_w6, 0 },
  { "C calls a function of a &mut word", t_addTo, 0 },
  { "C calls a function of a shared reference", t_readRef, 0 },
  { "C calls a function of a slice", t_sliceSum, 0 },
  { "C calls a function of a two-word result", t_pairRet, 0 },
  { "C calls a function of a result through memory", t_triRet, 0 },
  { "C calls a function of a two-word struct by value", t_pairArg, KNOWN_PAIRARG },
  { "C calls a function of a three-word struct by value", t_triArg, KNOWN_TRIARG },
  { "C calls a function of a two-word struct result", t_mkPair, 0 },
  { "C calls a function of a byte argument with its upper bits set", t_narrow, 0 },
  { "C calls a function of a byte result", t_byteRet, 0 },
  { "C calls a function of a mutable slice", t_fillSlice, 0 },
  { "Millipede calls C with 1 word, values live across", t_callW1, 0 },
  { "Millipede calls C with 6 words, values live across", t_callW6, 0 },
  { "Millipede calls C with a byte slice", t_callBytes, 0 },
  { "Millipede calls C for a two-word result", t_callPair, 0 },
#ifdef WIDE
  { "C calls a function of 7 words", t_w7, 0 },
  { "C calls a function of 8 words", t_w8, 0 },
  { "C calls a function of 9 words", t_w9, 0 },
#endif
};

int main(int argc, char **argv) {
  const char *mut = argc > 1 ? argv[1] : "";
  if (!strcmp(mut, "rbx")) mutant = mut_rbx;
  else if (!strcmp(mut, "swap")) mutant = mut_swap;
  else if (!strcmp(mut, "align")) mutant = mut_align;
  else if (!strcmp(mut, "rdx")) mutant = mut_rdx;
  else if (!strcmp(mut, "retptr")) mutant = mut_retptr;
  else if (!strcmp(mut, "stack")) mutant = mut_stack;
  else if (*mut) { fprintf(stderr, "unknown mutant %s\n", mut); return 2; }
  int fails = 0, n = sizeof tests / sizeof tests[0];
  for (int i = 0; i < n; i++) {
    int fd[2];
    if (pipe(fd)) return 2;
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      close(fd[0]);
      why = "";
      int ok = tests[i].run();
      if (write(fd[1], why, strlen(why)) < 0) _exit(3);
      _exit(ok ? 0 : 1);
    }
    close(fd[1]);
    char buf[200] = "crashed";
    ssize_t r = read(fd[0], buf, sizeof buf - 1);
    if (r > 0) buf[r] = 0;
    close(fd[0]);
    int st;
    waitpid(pid, &st, 0);
    int ok = WIFEXITED(st) && WEXITSTATUS(st) == 0;
    if (!WIFEXITED(st)) strcpy(buf, "crashed");
    if (*mut) { if (!ok && !tests[i].known) fails++; continue; }
    if (ok && !tests[i].known) printf("abi-check: ok: %s\n", tests[i].name);
    else if (!ok && tests[i].known) printf("abi-check: known deviation: %s (%s)\n", tests[i].name, buf);
    else if (ok) { printf("abi-check: FAIL: %s conforms, so it is no longer a known deviation\n", tests[i].name); fails++; }
    else { printf("abi-check: FAIL: %s (%s)\n", tests[i].name, buf); fails++; }
  }
  if (*mut) {
    printf("abi-check: mutant %s: %s\n", mut, fails ? "caught" : "NOT caught");
    return fails ? 0 : 1;
  }
  return fails ? 1 : 0;
}
