/* The C side of the calling-convention conformance test, compiled by gcc and linked with the
   objects that scripts/abi/Gen.lean compiles from Millipede/Tests/AbiCases.lean.

   C calls each Millipede function `mp_*` through `abi_enter`, which loads canaries into the
   callee-saved registers rbx, rbp and r12 to r15 before the call and records them after it, so a
   check finds a callee that does not preserve them. Each C function a Millipede function calls
   is entered through a trampoline, which records rsp and rdi at entry, calls the C function
   `NAME_impl`, and then overwrites every caller-saved register the convention leaves undefined,
   the bits of a byte result above the byte included, so a caller that relies on more than the
   convention promises computes a wrong value. Every C function checks that rsp was a multiple of
   16 at the call and that each argument is the one the Millipede caller was built to pass.

   The script defines HAVE_<case> for each case the compiler accepted, so a refused case is left
   out. The harness prints a FAIL line for each failed check and exits with status 1 when any
   check fails. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

static int checks, failures;

static void check(int ok, const char *where, const char *what, uint64_t got, uint64_t want) {
  checks++;
  if (!ok) {
    failures++;
    printf("FAIL %s: %s: got %#llx, want %#llx\n", where, what, (unsigned long long)got,
           (unsigned long long)want);
  }
}

#define EQ(where, what, got, want) \
  do { uint64_t g_ = (uint64_t)(got), w_ = (uint64_t)(want); \
       check(g_ == w_, where, what, g_, w_); } while (0)

/* The fold of the Millipede cases: h := h * 31 + w from 7. */
static uint64_t fold(const uint64_t *words, int n) {
  uint64_t h = 7;
  for (int i = 0; i < n; i++) h = h * 31 + words[i];
  return h;
}
#define FOLD(...) fold((const uint64_t[]){__VA_ARGS__}, \
                       sizeof((const uint64_t[]){__VA_ARGS__}) / sizeof(uint64_t))

/* ---- Entering Millipede: canaries in the callee-saved registers ---- */

/* `abi_enter` is called with the arguments of the Millipede function `abi_target`. It pops its
   own return address, so the callee finds its stack arguments where the C caller put them, saves
   the caller's callee-saved registers, loads the canaries, calls the target, stores the six
   registers into `abi_after`, restores the caller's, and returns the target's rax and rdx. */
void *abi_target;
uint64_t abi_ret, abi_saved[6], abi_after[6];
uint64_t abi_rsp_before, abi_rsp_after;
static const uint64_t canary[6] = {
  0xC0DE0000000000B1ull, 0xC0DE0000000000B2ull, 0xC0DE0000000000B3ull,
  0xC0DE0000000000B4ull, 0xC0DE0000000000B5ull, 0xC0DE0000000000B6ull};
__asm__(
  "  .text\n"
  "  .globl abi_enter\n"
  "  .type abi_enter,@function\n"
  "abi_enter:\n"
  "  popq abi_ret(%rip)\n"
  "  movq %rbx, abi_saved+0(%rip)\n"
  "  movq %rbp, abi_saved+8(%rip)\n"
  "  movq %r12, abi_saved+16(%rip)\n"
  "  movq %r13, abi_saved+24(%rip)\n"
  "  movq %r14, abi_saved+32(%rip)\n"
  "  movq %r15, abi_saved+40(%rip)\n"
  "  movabsq $0xC0DE0000000000B1, %rbx\n"
  "  movabsq $0xC0DE0000000000B2, %rbp\n"
  "  movabsq $0xC0DE0000000000B3, %r12\n"
  "  movabsq $0xC0DE0000000000B4, %r13\n"
  "  movabsq $0xC0DE0000000000B5, %r14\n"
  "  movabsq $0xC0DE0000000000B6, %r15\n"
  "  movq %rsp, abi_rsp_before(%rip)\n"
  "  call *abi_target(%rip)\n"
  "  movq %rsp, abi_rsp_after(%rip)\n"
  "  movq %rbx, abi_after+0(%rip)\n"
  "  movq %rbp, abi_after+8(%rip)\n"
  "  movq %r12, abi_after+16(%rip)\n"
  "  movq %r13, abi_after+24(%rip)\n"
  "  movq %r14, abi_after+32(%rip)\n"
  "  movq %r15, abi_after+40(%rip)\n"
  "  movq abi_saved+0(%rip), %rbx\n"
  "  movq abi_saved+8(%rip), %rbp\n"
  "  movq abi_saved+16(%rip), %r12\n"
  "  movq abi_saved+24(%rip), %r13\n"
  "  movq abi_saved+32(%rip), %r14\n"
  "  movq abi_saved+40(%rip), %r15\n"
  "  pushq abi_ret(%rip)\n"
  "  ret\n");
extern char abi_enter[];

/* `VIA(f)(args)` calls the Millipede function `f` through `abi_enter`, and `VIA_AS(T, f)` does
   so at the function pointer type `T`. */
#define VIA(fn) ((__typeof__(&fn))(abi_target = (void *)(fn), (void *)abi_enter))
#define VIA_AS(type, fn) ((type)(abi_target = (void *)(fn), (void *)abi_enter))

static const char *const saved_names[6] = {"rbx", "rbp", "r12", "r13", "r14", "r15"};

/* Check what the last call through `abi_enter` left: the canaries and the stack pointer. */
static void saved_ok(const char *where) {
  for (int i = 0; i < 6; i++) {
    char what[64];
    snprintf(what, sizeof what, "callee-saved %s", saved_names[i]);
    EQ(where, what, abi_after[i], canary[i]);
  }
  EQ(where, "rsp after the return", abi_rsp_after, abi_rsp_before);
}

/* ---- Entering C: trampolines ---- */

/* `TRAMP name, mode` defines the symbol `name`, which a Millipede function calls. It records rsp
   and rdi at the call in `tr_rsp` and `tr_rdi`, calls `name_impl` on a stack aligned again, so a
   misaligned caller is reported rather than crashing the C code, then fills rcx, rsi, rdi and
   r8 to r11 with garbage, and rax and rdx as far as the result leaves them undefined: mode 0 for
   no result, 1 for one word, 2 for two words, 3 for a byte or Bool, 4 for two bytes, 5 for a word
   and a byte, 6 for the hidden result pointer in rax. */
uint64_t tr_ret, tr_rsp, tr_rdi;
__asm__(
  "  .macro TRAMP name, mode\n"
  "  .globl \\name\n"
  "  .type \\name,@function\n"
  "\\name:\n"
  "  popq tr_ret(%rip)\n"
  "  movq %rsp, tr_rsp(%rip)\n"
  "  movq %rdi, tr_rdi(%rip)\n"
  "  andq $-16, %rsp\n"
  "  call \\name\\()_impl\n"
  "  movq tr_rsp(%rip), %rsp\n"
  "  movabsq $0xBAD0BAD0BAD0BAD0, %rcx\n"
  "  movq %rcx, %rsi\n  movq %rcx, %rdi\n  movq %rcx, %r8\n  movq %rcx, %r9\n"
  "  movq %rcx, %r10\n  movq %rcx, %r11\n"
  "  .if \\mode == 0\n  movq %rcx, %rax\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 1 || \\mode == 6\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 3\n  movzbl %al, %eax\n  movabsq $0x5A5A5A5A5A5A5A00, %r11\n"
  "  orq %r11, %rax\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 4\n  movzwl %ax, %eax\n  movabsq $0x5A5A5A5A5A5A0000, %r11\n"
  "  orq %r11, %rax\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 5\n  movzbl %dl, %edx\n  movabsq $0x5A5A5A5A5A5A5A00, %r11\n"
  "  orq %r11, %rdx\n  .endif\n"
  "  movq %rcx, %r11\n"
  "  pushq tr_ret(%rip)\n"
  "  ret\n"
  "  .endm\n"
  "  .text\n"
  "  TRAMP c_take0, 1\n  TRAMP c_take1, 1\n  TRAMP c_take2, 1\n  TRAMP c_take3, 1\n"
  "  TRAMP c_take4, 1\n  TRAMP c_take5, 1\n  TRAMP c_take6, 1\n  TRAMP c_take7, 1\n"
  "  TRAMP c_take8, 1\n  TRAMP c_mixed, 1\n  TRAMP c_ret_u8, 3\n  TRAMP c_ret_bool, 3\n"
  "  TRAMP c_bytes, 1\n  TRAMP c_void, 0\n  TRAMP cimp_take8, 1\n  TRAMP cimp_take7, 1\n"
  "  TRAMP cimp_pair, 2\n  TRAMP cimp_small, 4\n  TRAMP cimp_wide, 5\n"
  "  TRAMP cimp_triple, 6\n  TRAMP cimp_hidden8, 6\n  TRAMP cimp_ref, 0\n"
  "  TRAMP c_ref, 0\n  TRAMP c_pair, 2\n  TRAMP cimp_slice, 1\n  TRAMP cimp_slice_late, 1\n  TRAMP cimp_param_small, 1\n");

/* The word every Millipede caller of the second direction was given, which its C callee checks
   its arguments against. */
static uint64_t g_x;

/* Check that rsp was a multiple of 16 at the call into C. */
static void entry_ok(const char *where) { EQ(where, "rsp % 16 at the call", tr_rsp % 16, 0); }

/* Check that a pointer argument points into the Millipede caller's frame, above the call. */
static void in_caller_frame(const char *where, const void *p) {
  uint64_t a = (uint64_t)p;
  check(a >= tr_rsp && a < tr_rsp + 4096, where, "pointer into the caller's frame", a, tr_rsp);
}

/* The callee `c_take{n}` or `cimp_take{n}` checks that argument i is g_x + i and folds them. */
static uint64_t take(const char *where, int n, const uint64_t *a) {
  entry_ok(where);
  for (int i = 0; i < n; i++) {
    char what[32];
    snprintf(what, sizeof what, "argument %d", i + 1);
    EQ(where, what, a[i], g_x + i + 1);
  }
  return fold(a, n);
}

uint64_t c_take0_impl(void) { return take("c_take0", 0, NULL); }
uint64_t c_take1_impl(uint64_t a) { return take("c_take1", 1, (uint64_t[]){a}); }
uint64_t c_take2_impl(uint64_t a, uint64_t b) { return take("c_take2", 2, (uint64_t[]){a, b}); }
uint64_t c_take3_impl(uint64_t a, uint64_t b, uint64_t c) {
  return take("c_take3", 3, (uint64_t[]){a, b, c});
}
uint64_t c_take4_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
  return take("c_take4", 4, (uint64_t[]){a, b, c, d});
}
uint64_t c_take5_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) {
  return take("c_take5", 5, (uint64_t[]){a, b, c, d, e});
}
uint64_t c_take6_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f) {
  return take("c_take6", 6, (uint64_t[]){a, b, c, d, e, f});
}
uint64_t c_take7_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                      uint64_t g) {
  return take("c_take7", 7, (uint64_t[]){a, b, c, d, e, f, g});
}
uint64_t c_take8_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                      uint64_t g, uint64_t h) {
  return take("c_take8", 8, (uint64_t[]){a, b, c, d, e, f, g, h});
}
uint64_t cimp_take7_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                         uint64_t g) {
  return take("cimp_take7", 7, (uint64_t[]){a, b, c, d, e, f, g});
}
uint64_t cimp_take8_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                         uint64_t g, uint64_t h) {
  return take("cimp_take8", 8, (uint64_t[]){a, b, c, d, e, f, g, h});
}

/* A Bool argument is received as a byte, so the check sees bits 1 to 7, which must be zero. */
uint64_t c_mixed_impl(uint8_t a, uint8_t b, uint64_t c, size_t d, uint8_t e, uint8_t f, uint8_t g,
                      uint64_t h) {
  const char *w = "c_mixed";
  entry_ok(w);
  EQ(w, "argument 1 (u8)", a, (uint8_t)g_x);
  EQ(w, "argument 2 (Bool)", b, g_x < 1000);
  EQ(w, "argument 3 (u64)", c, g_x);
  EQ(w, "argument 4 (usize)", d, g_x);
  EQ(w, "argument 5 (u8)", e, 0xCD);
  EQ(w, "argument 6 (Bool)", f, 0);
  EQ(w, "argument 7 (u8, stack)", g, (uint8_t)g_x);
  EQ(w, "argument 8 (u64, stack)", h, g_x);
  return FOLD(a, b, c, d, e, f, g, h);
}

uint8_t c_ret_u8_impl(uint64_t x) {
  entry_ok("c_ret_u8");
  EQ("c_ret_u8", "argument", x, g_x);
  return (uint8_t)(x * 3);
}

_Bool c_ret_bool_impl(uint64_t x) {
  entry_ok("c_ret_bool");
  EQ("c_ret_bool", "argument", x, g_x);
  return x & 1;
}

/* `c_bytes` gets a slice of the caller's array [1, 2, 3, 4, 5], folds it and writes byte 4. */
uint64_t c_bytes_impl(uint8_t *p, size_t n, uint64_t x) {
  const char *w = "c_bytes";
  entry_ok(w);
  in_caller_frame(w, p);
  EQ(w, "slice length", n, 5);
  EQ(w, "argument 3", x, g_x);
  uint64_t h = 7;
  for (size_t i = 0; i < n && i < 5; i++) {
    EQ(w, "slice element", p[i], i + 1);
    h = h * 31 + p[i];
  }
  if (n == 5) p[4] = (uint8_t)(x + 7);
  return h;
}

static uint64_t g_void;
void c_void_impl(uint64_t x) {
  entry_ok("c_void");
  g_void = x;
}

struct P2 { uint64_t a, b; };
struct B2 { uint8_t a, b; };
struct WB { uint64_t w; uint8_t b; };
struct T3 { uint64_t a, b, c; };
struct A4 { uint64_t v[4]; };
struct E2 { uint64_t tag; union { uint64_t w; uint8_t b; } u; };

void c_ref_impl(uint64_t *p, uint64_t d) {
  const char *w = "c_ref";
  entry_ok(w);
  in_caller_frame(w, p);
  EQ(w, "referenced word", *p, g_x);
  EQ(w, "argument 2", d, 9);
  *p += d;
}

struct P2 c_pair_impl(uint64_t a, uint64_t b) {
  entry_ok("c_pair");
  EQ("c_pair", "argument 1", a, g_x);
  EQ("c_pair", "argument 2", b, 5);
  return (struct P2){a * 3, b + 1};
}

struct P2 cimp_pair_impl(uint64_t a, uint64_t b) {
  entry_ok("cimp_pair");
  EQ("cimp_pair", "argument 1", a, g_x);
  EQ("cimp_pair", "argument 2", b, 5);
  return (struct P2){a * 3, b + 1};
}

struct B2 cimp_small_impl(uint8_t a, uint8_t b) {
  entry_ok("cimp_small");
  EQ("cimp_small", "argument 1", a, 0x12);
  EQ("cimp_small", "argument 2", b, 0x34);
  return (struct B2){b, a};
}

struct WB cimp_wide_impl(uint64_t w, uint8_t b) {
  entry_ok("cimp_wide");
  EQ("cimp_wide", "argument 1", w, g_x);
  EQ("cimp_wide", "argument 2", b, 0x9A);
  return (struct WB){w ^ 0xFFFF, (uint8_t)(b + 1)};
}

/* The hidden result pointer arrives in rdi and must point into the caller's frame. */
struct T3 cimp_triple_impl(uint64_t a, uint64_t b, uint64_t c) {
  const char *w = "cimp_triple";
  entry_ok(w);
  in_caller_frame(w, (void *)tr_rdi);
  EQ(w, "hidden result pointer % 8", tr_rdi % 8, 0);
  EQ(w, "argument 1", a, g_x);
  EQ(w, "argument 2", b, 2);
  EQ(w, "argument 3", c, 3);
  return (struct T3){a + 100, b + 200, c + 300};
}

struct T3 cimp_hidden8_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e,
                            uint64_t f, uint64_t g, uint64_t h) {
  const char *w = "cimp_hidden8";
  in_caller_frame(w, (void *)tr_rdi);
  EQ(w, "hidden result pointer % 8", tr_rdi % 8, 0);
  uint64_t s = take(w, 8, (uint64_t[]){a, b, c, d, e, f, g, h});
  return (struct T3){s, f, h};
}

void cimp_ref_impl(uint64_t *p, uint64_t d) {
  const char *w = "cimp_ref";
  entry_ok(w);
  in_caller_frame(w, p);
  EQ(w, "reference % 8", (uint64_t)p % 8, 0);
  EQ(w, "referenced word", *p, g_x);
  EQ(w, "argument 2", d, 9);
  *p += d;
}

uint64_t cimp_slice_impl(const uint64_t *p, size_t n) {
  const char *w = "cimp_slice";
  entry_ok(w);
  in_caller_frame(w, p);
  EQ(w, "slice length", n, 3);
  if (n != 3) return 0;
  EQ(w, "slice element 0", p[0], g_x);
  EQ(w, "slice element 1", p[1], 2);
  EQ(w, "slice element 2", p[2], 3);
  return fold(p, 3);
}

uint64_t cimp_slice_late_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e,
                              const uint64_t *p, size_t n) {
  const char *w = "cimp_slice_late";
  entry_ok(w);
  uint64_t args[5] = {a, b, c, d, e};
  for (int i = 0; i < 5; i++) EQ(w, "word argument", args[i], g_x + i + 2);
  in_caller_frame(w, p);
  EQ(w, "slice length (stack)", n, 3);
  if (n != 3) return 0;
  EQ(w, "slice element 0", p[0], g_x);
  return FOLD(a, b, c, d, e, n, p[0], p[1], p[2]);
}

uint64_t cimp_param_small_impl(struct B2 s, uint64_t x) {
  const char *w = "cimp_param_small";
  entry_ok(w);
  EQ(w, "field 0", s.a, 0x56);
  EQ(w, "field 1", s.b, 0x78);
  EQ(w, "argument 2", x, g_x);
  return FOLD(s.a, s.b, x);
}

/* ---- The Millipede functions ---- */

uint64_t mp_args0(void);
uint64_t mp_args1(uint64_t);
uint64_t mp_args2(uint64_t, uint64_t);
uint64_t mp_args3(uint64_t, uint64_t, uint64_t);
uint64_t mp_args4(uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t mp_args5(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t mp_args6(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t mp_args7(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t mp_args8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t mp_mixed(uint8_t, _Bool, uint64_t, size_t, uint8_t, _Bool, uint8_t, uint64_t);
uint64_t mp_unit_param(uint64_t, uint64_t);
uint8_t mp_ret_u8(uint64_t);
_Bool mp_ret_bool(uint64_t, uint64_t);
struct P2 mp_ret_pair(uint64_t, uint64_t);
struct B2 mp_ret_small(uint8_t, uint8_t);
struct WB mp_ret_wide(uint64_t, uint8_t);
struct E2 mp_ret_enum(uint64_t, uint8_t, _Bool);
struct T3 mp_ret_triple(uint64_t, uint64_t, uint64_t);
struct T3 mp_ret_hidden8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t);
struct A4 mp_ret_arr(uint64_t);
uint64_t mp_param_small(struct B2, uint64_t);
void mp_ref_add(uint64_t *, uint64_t);
uint64_t mp_ref_read(const uint64_t *);
void mp_ref_u8(uint8_t *);
void mp_ref_field(struct T3 *, uint64_t);
uint64_t mp_slice_sum(const uint64_t *, size_t);
void mp_slice_fill(uint8_t *, size_t, uint8_t);
void mp_slice_fill2(uint8_t *, size_t, uint8_t);
uint64_t mp_slice_late(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint64_t *, size_t);
uint64_t mp_slice_stack(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        const uint8_t *, size_t, uint64_t);
uint64_t mp_x_call0(uint64_t), mp_x_call1(uint64_t), mp_x_call2(uint64_t), mp_x_call3(uint64_t),
  mp_x_call4(uint64_t), mp_x_call5(uint64_t), mp_x_call6(uint64_t), mp_x_call7(uint64_t),
  mp_x_call8(uint64_t), mp_x_mixed(uint64_t), mp_x_ret_u8(uint64_t), mp_x_ret_bool(uint64_t),
  mp_x_bytes(uint64_t), mp_x_void(uint64_t), mp_x_ref(uint64_t), mp_x_pair(uint64_t),
  mp_y_take8(uint64_t), mp_y_take7(uint64_t), mp_y_pair(uint64_t), mp_y_small(uint64_t),
  mp_y_wide(uint64_t), mp_y_triple(uint64_t), mp_y_hidden8(uint64_t), mp_y_ref(uint64_t),
  mp_y_slice(uint64_t), mp_y_slice_late(uint64_t), mp_y_param_small(uint64_t),
  mp_z_outer(uint64_t, uint64_t);

/* Distinct words for argument i, with high and low bits set. */
static uint64_t arg(int i) { return 0x1000000000000000ull * (uint64_t)(i + 1) + 0x1111ull * (uint64_t)(i + 3); }

/* Garbage for the upper half of the word of a byte argument. The convention leaves every bit
   above the byte undefined, and gcc and clang callers extend a byte to 32 bits but never to 64. */
#define DIRTY 0xA5A5A5A500000000ull

static void test_c_calls_millipede(void) {
  uint64_t a[8];
  for (int i = 0; i < 8; i++) a[i] = arg(i);
#ifdef HAVE_mp_args0
  EQ("mp_args0", "result", VIA(mp_args0)(), fold(a, 0)); saved_ok("mp_args0");
#endif
#ifdef HAVE_mp_args1
  EQ("mp_args1", "result", VIA(mp_args1)(a[0]), fold(a, 1)); saved_ok("mp_args1");
#endif
#ifdef HAVE_mp_args2
  EQ("mp_args2", "result", VIA(mp_args2)(a[0], a[1]), fold(a, 2)); saved_ok("mp_args2");
#endif
#ifdef HAVE_mp_args3
  EQ("mp_args3", "result", VIA(mp_args3)(a[0], a[1], a[2]), fold(a, 3)); saved_ok("mp_args3");
#endif
#ifdef HAVE_mp_args4
  EQ("mp_args4", "result", VIA(mp_args4)(a[0], a[1], a[2], a[3]), fold(a, 4));
  saved_ok("mp_args4");
#endif
#ifdef HAVE_mp_args5
  EQ("mp_args5", "result", VIA(mp_args5)(a[0], a[1], a[2], a[3], a[4]), fold(a, 5));
  saved_ok("mp_args5");
#endif
#ifdef HAVE_mp_args6
  EQ("mp_args6", "result", VIA(mp_args6)(a[0], a[1], a[2], a[3], a[4], a[5]), fold(a, 6));
  saved_ok("mp_args6");
#endif
#ifdef HAVE_mp_args7
  EQ("mp_args7", "result", VIA(mp_args7)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]), fold(a, 7));
  saved_ok("mp_args7");
#endif
#ifdef HAVE_mp_args8
  EQ("mp_args8", "result", VIA(mp_args8)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]),
     fold(a, 8));
  saved_ok("mp_args8");
#endif
#ifdef HAVE_mp_mixed
  {
    uint64_t want = FOLD(0xAB, 1, a[2], a[3], 0xCD, 0, 0xEF, a[7]);
    EQ("mp_mixed", "result", VIA(mp_mixed)(0xAB, 1, a[2], a[3], 0xCD, 0, 0xEF, a[7]), want);
    saved_ok("mp_mixed");
    /* The same call with garbage above each byte and Bool, which the callee must ignore. */
    typedef uint64_t (*wide8)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t);
    EQ("mp_mixed", "result with garbage above the bytes",
       VIA_AS(wide8, mp_mixed)(DIRTY | 0xAB, DIRTY | 1, a[2], a[3], DIRTY | 0xCD, DIRTY | 0,
                               DIRTY | 0xEF, a[7]), want);
    saved_ok("mp_mixed");
  }
#endif
#ifdef HAVE_mp_unit_param
  EQ("mp_unit_param", "result", VIA(mp_unit_param)(a[0], a[1]), fold(a, 2));
  saved_ok("mp_unit_param");
#endif
#ifdef HAVE_mp_ret_u8
  EQ("mp_ret_u8", "result", VIA(mp_ret_u8)(0x1234567890ABCDEFull), 0xEF);
  saved_ok("mp_ret_u8");
#endif
#ifdef HAVE_mp_ret_bool
  {
    /* Read the result as a byte, whose bits 1 to 7 must be zero. */
    typedef uint8_t (*byte2)(uint64_t, uint64_t);
    EQ("mp_ret_bool", "result of 3 < 5", VIA_AS(byte2, mp_ret_bool)(3, 5), 1);
    saved_ok("mp_ret_bool");
    EQ("mp_ret_bool", "result of 5 < 3", VIA_AS(byte2, mp_ret_bool)(5, 3), 0);
    saved_ok("mp_ret_bool");
  }
#endif
#ifdef HAVE_mp_ret_pair
  {
    struct P2 r = VIA(mp_ret_pair)(a[0], a[1]);
    saved_ok("mp_ret_pair");
    EQ("mp_ret_pair", "field 0 (rax)", r.a, a[0] * 3);
    EQ("mp_ret_pair", "field 1 (rdx)", r.b, a[1] + 1);
  }
#endif
#ifdef HAVE_mp_ret_small
  {
    struct B2 r = VIA(mp_ret_small)(0x12, 0x34);
    saved_ok("mp_ret_small");
    EQ("mp_ret_small", "field 0", r.a, 0x34);
    EQ("mp_ret_small", "field 1", r.b, 0x12);
  }
#endif
#ifdef HAVE_mp_ret_wide
  {
    struct WB r = VIA(mp_ret_wide)(a[0], 0x77);
    saved_ok("mp_ret_wide");
    EQ("mp_ret_wide", "field 0 (rax)", r.w, a[0]);
    EQ("mp_ret_wide", "field 1 (dl)", r.b, 0x77);
  }
#endif
#ifdef HAVE_mp_ret_enum
  {
    struct E2 r = VIA(mp_ret_enum)(a[0], 0x66, 1);
    saved_ok("mp_ret_enum");
    EQ("mp_ret_enum", "tag of constructor 0", r.tag, 0);
    EQ("mp_ret_enum", "payload word", r.u.w, a[0]);
    r = VIA(mp_ret_enum)(a[0], 0x66, 0);
    saved_ok("mp_ret_enum");
    EQ("mp_ret_enum", "tag of constructor 1", r.tag, 1);
    EQ("mp_ret_enum", "payload byte", r.u.b, 0x66);
  }
#endif
#ifdef HAVE_mp_ret_triple
  {
    struct T3 r = VIA(mp_ret_triple)(a[0], a[1], a[2]);
    saved_ok("mp_ret_triple");
    EQ("mp_ret_triple", "field 0", r.a, a[2]);
    EQ("mp_ret_triple", "field 1", r.b, a[0]);
    EQ("mp_ret_triple", "field 2", r.c, a[1]);
    /* The same call with the hidden pointer explicit: rax must return it, and the callee must
       write only the three words it points at. */
    struct { uint64_t before; struct T3 t; uint64_t after; } buf = {1, {0, 0, 0}, 2};
    typedef void *(*hidden3)(struct T3 *, uint64_t, uint64_t, uint64_t);
    void *back = VIA_AS(hidden3, mp_ret_triple)(&buf.t, a[0], a[1], a[2]);
    saved_ok("mp_ret_triple");
    EQ("mp_ret_triple", "rax holds the hidden pointer", back, &buf.t);
    EQ("mp_ret_triple", "field 0 through the hidden pointer", buf.t.a, a[2]);
    EQ("mp_ret_triple", "word before the result", buf.before, 1);
    EQ("mp_ret_triple", "word after the result", buf.after, 2);
  }
#endif
#ifdef HAVE_mp_ret_hidden8
  {
    struct T3 r = VIA(mp_ret_hidden8)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    saved_ok("mp_ret_hidden8");
    EQ("mp_ret_hidden8", "field 0, the fold", r.a, fold(a, 8));
    EQ("mp_ret_hidden8", "field 1, argument 6", r.b, a[5]);
    EQ("mp_ret_hidden8", "field 2, argument 8", r.c, a[7]);
    struct T3 t = {0, 0, 0};
    typedef void *(*hidden8)(struct T3 *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t);
    void *back = VIA_AS(hidden8, mp_ret_hidden8)(&t, a[0], a[1], a[2], a[3], a[4], a[5], a[6],
                                                 a[7]);
    saved_ok("mp_ret_hidden8");
    EQ("mp_ret_hidden8", "rax holds the hidden pointer", back, &t);
  }
#endif
#ifdef HAVE_mp_ret_arr
  {
    struct A4 r = VIA(mp_ret_arr)(a[0]);
    saved_ok("mp_ret_arr");
    for (int i = 0; i < 4; i++) EQ("mp_ret_arr", "element", r.v[i], a[0] + i);
  }
#endif
#ifdef HAVE_mp_param_small
  {
    EQ("mp_param_small", "result", VIA(mp_param_small)((struct B2){0x21, 0x43}, a[0]),
       FOLD(0x21, 0x43, a[0]));
    saved_ok("mp_param_small");
    /* The structure is one word with garbage above its two bytes. */
    typedef uint64_t (*words2)(uint64_t, uint64_t);
    EQ("mp_param_small", "result with garbage above the structure",
       VIA_AS(words2, mp_param_small)(0xA5A5A5A5A5A50000ull | 0x4321, a[0]),
       FOLD(0x21, 0x43, a[0]));
    saved_ok("mp_param_small");
  }
#endif
#ifdef HAVE_mp_ref_add
  {
    uint64_t w[3] = {11, a[0], 13};
    VIA(mp_ref_add)(&w[1], a[1]);
    saved_ok("mp_ref_add");
    EQ("mp_ref_add", "the referenced word", w[1], a[0] + a[1]);
    EQ("mp_ref_add", "the word before", w[0], 11);
    EQ("mp_ref_add", "the word after", w[2], 13);
  }
#endif
#ifdef HAVE_mp_ref_read
  EQ("mp_ref_read", "result", VIA(mp_ref_read)(&a[3]), a[3]);
  saved_ok("mp_ref_read");
#endif
#ifdef HAVE_mp_ref_u8
  {
    uint8_t b[8] = {0xA0, 0xA1, 0xA2, 0xF3, 0xA4, 0xA5, 0xA6, 0xA7};
    VIA(mp_ref_u8)(&b[3]);
    saved_ok("mp_ref_u8");
    for (int i = 0; i < 8; i++)
      EQ("mp_ref_u8", "byte", b[i], i == 3 ? (uint8_t)(0xF3 + 0x11) : 0xA0 + i);
  }
#endif
#ifdef HAVE_mp_ref_field
  {
    struct T3 t = {1, 2, 3};
    VIA(mp_ref_field)(&t, a[4]);
    saved_ok("mp_ref_field");
    EQ("mp_ref_field", "field 0", t.a, 1);
    EQ("mp_ref_field", "field 1", t.b, a[4]);
    EQ("mp_ref_field", "field 2", t.c, 3);
  }
#endif
#ifdef HAVE_mp_slice_sum
  for (size_t n = 0; n <= 8; n += 4) {
    EQ("mp_slice_sum", "result", VIA(mp_slice_sum)(a, n), fold(a, (int)n));
    saved_ok("mp_slice_sum");
  }
#endif
#ifdef HAVE_mp_slice_fill
  {
    uint8_t b[8] = {1, 1, 1, 1, 1, 1, 1, 1};
    VIA(mp_slice_fill)(&b[2], 4, 0x40);
    saved_ok("mp_slice_fill");
    for (int i = 0; i < 8; i++)
      EQ("mp_slice_fill", "byte", b[i], i >= 2 && i < 6 ? 0x40 + i - 2 : 1);
  }
#endif
#ifdef HAVE_mp_slice_fill2
  {
    uint8_t b[8] = {1, 1, 1, 1, 1, 1, 1, 1};
    VIA(mp_slice_fill2)(&b[2], 4, 0x40);
    saved_ok("mp_slice_fill2");
    for (int i = 0; i < 8; i++)
      EQ("mp_slice_fill2", "byte", b[i], i >= 2 && i < 6 ? 0x40 + i - 2 : 1);
  }
#endif
#ifdef HAVE_mp_slice_late
  EQ("mp_slice_late", "result", VIA(mp_slice_late)(a[0], a[1], a[2], a[3], a[4], &a[5], 3),
     FOLD(a[0], a[1], a[2], a[3], a[4], 3, a[5], a[6]));
  saved_ok("mp_slice_late");
#endif
#ifdef HAVE_mp_slice_stack
  {
    const uint8_t bytes[2] = {0x9C, 0x9D};
    EQ("mp_slice_stack", "result",
       VIA(mp_slice_stack)(a[0], a[1], a[2], a[3], a[4], a[5], bytes, 2, a[7]),
       FOLD(a[0], a[1], a[2], a[3], a[4], a[5], 2, 0x9C, a[7]));
    saved_ok("mp_slice_stack");
  }
#endif
}

/* Call `fn(x)` for a Millipede function that calls C, and check its result and the registers. */
#define OUT(fn, x, want) \
  do { g_x = (x); tr_rsp = 1; \
       EQ(#fn, "result", VIA(fn)(g_x), want); saved_ok(#fn); \
       check(tr_rsp != 1, #fn, "the C callee was called", tr_rsp, 0); } while (0)

static void test_millipede_calls_c(void) {
  const uint64_t x = 0x0123456789ABCDEFull, s = 700;
  uint64_t o[9];
  for (int i = 0; i < 9; i++) o[i] = x + i + 1;
  (void)o; (void)s;
#ifdef HAVE_mp_x_call0
  OUT(mp_x_call0, x, fold(o, 0) + x);
#endif
#ifdef HAVE_mp_x_call1
  OUT(mp_x_call1, x, fold(o, 1) + x);
#endif
#ifdef HAVE_mp_x_call2
  OUT(mp_x_call2, x, fold(o, 2) + x);
#endif
#ifdef HAVE_mp_x_call3
  OUT(mp_x_call3, x, fold(o, 3) + x);
#endif
#ifdef HAVE_mp_x_call4
  OUT(mp_x_call4, x, fold(o, 4) + x);
#endif
#ifdef HAVE_mp_x_call5
  OUT(mp_x_call5, x, fold(o, 5) + x);
#endif
#ifdef HAVE_mp_x_call6
  OUT(mp_x_call6, x, fold(o, 6) + x);
#endif
#ifdef HAVE_mp_x_call7
  OUT(mp_x_call7, x, fold(o, 7) + x);
#endif
#ifdef HAVE_mp_x_call8
  OUT(mp_x_call8, x, fold(o, 8) + x);
#endif
#ifdef HAVE_mp_x_mixed
  OUT(mp_x_mixed, x, FOLD((uint8_t)x, 0, x, x, 0xCD, 0, (uint8_t)x, x) + x);
  OUT(mp_x_mixed, s, FOLD((uint8_t)s, 1, s, s, 0xCD, 0, (uint8_t)s, s) + s);
#endif
#ifdef HAVE_mp_x_ret_u8
  OUT(mp_x_ret_u8, x, (uint8_t)(x * 3) + x);
#endif
#ifdef HAVE_mp_x_ret_bool
  OUT(mp_x_ret_bool, x, 100);
  OUT(mp_x_ret_bool, s, 200);
#endif
#ifdef HAVE_mp_x_bytes
  OUT(mp_x_bytes, x, FOLD(1, 2, 3, 4, 5) + (uint8_t)(x + 7));
#endif
#ifdef HAVE_mp_x_void
  g_void = 0;
  OUT(mp_x_void, x, x + 1);
  EQ("mp_x_void", "the argument c_void received", g_void, x);
#endif
#ifdef HAVE_mp_x_ref
  OUT(mp_x_ref, x, x + 9);
#endif
#ifdef HAVE_mp_x_pair
  OUT(mp_x_pair, x, FOLD(x * 3, 6));
#endif
#ifdef HAVE_mp_y_take8
  OUT(mp_y_take8, x, fold(o, 8) + x);
#endif
#ifdef HAVE_mp_y_take7
  OUT(mp_y_take7, x, fold(o, 7) + x);
#endif
#ifdef HAVE_mp_y_pair
  OUT(mp_y_pair, x, FOLD(x * 3, 6, x));
#endif
#ifdef HAVE_mp_y_small
  OUT(mp_y_small, x, FOLD(0x34, 0x12, x));
#endif
#ifdef HAVE_mp_y_wide
  OUT(mp_y_wide, x, FOLD(x ^ 0xFFFF, 0x9B, x));
#endif
#ifdef HAVE_mp_y_triple
  OUT(mp_y_triple, x, FOLD(x + 100, 202, 303, x));
#endif
#ifdef HAVE_mp_y_hidden8
  OUT(mp_y_hidden8, x, FOLD(fold(o, 8), o[5], o[7], x));
#endif
#ifdef HAVE_mp_y_ref
  OUT(mp_y_ref, x, x + 9);
#endif
#ifdef HAVE_mp_y_slice
  OUT(mp_y_slice, x, FOLD(x, 2, 3) + x);
#endif
#ifdef HAVE_mp_y_slice_late
  OUT(mp_y_slice_late, x, FOLD(x + 2, x + 3, x + 4, x + 5, x + 6, 3, x, 2, 3) + x);
#endif
#ifdef HAVE_mp_y_param_small
  OUT(mp_y_param_small, x, FOLD(0x56, 0x78, x) + x);
#endif
#ifdef HAVE_mp_z
  {
    const uint64_t y = 0x5555;
    g_x = x; tr_rsp = 1;
    EQ("mp_z_outer", "result", VIA(mp_z_outer)(x, y), fold(o, 1) + 2 + x + y);
    saved_ok("mp_z_outer");
  }
#endif
}

int main(void) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  test_c_calls_millipede();
  test_millipede_calls_c();
  printf("abi harness: %d checks, %d failed\n", checks, failures);
  return failures == 0 ? 0 : 1;
}
