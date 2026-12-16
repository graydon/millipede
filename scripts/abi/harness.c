/* The C side of the calling-convention conformance test, compiled by gcc and linked with the
   objects that scripts/abi/Gen.lean compiles from Millipede/Tests/AbiCases.lean.

   C calls each Millipede function `mp_*` through `abi_enter`, which loads canaries into the
   callee-saved registers rbx, rbp and r12 to r15 before the call and records them after it, so a
   check finds a callee that does not preserve them. Each C function a Millipede function calls
   is entered through a trampoline, which records rsp and rdi at entry, calls a C function that
   checks the call, and then overwrites every caller-saved register the convention leaves
   undefined, including the bits above a byte result, so a caller that relies on more than the
   convention promises computes a wrong value. Every C function checks that rsp was a multiple of
   16 at the call and that each argument is the one the Millipede caller was built to pass.

   Every Millipede function is declared weak, so a case the compiler refused has a null address
   and is left out. The harness prints a FAIL line for each failed check and exits with status 1
   when any check fails. */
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

/* `TRAMP name, mode, impl, n` defines the symbol `name`, which a Millipede function calls. It
   records rsp and rdi at the call, the name and `n` in `tr_rsp`, `tr_rdi`, `tr_name` and `tr_n`,
   and calls `impl` on a stack aligned again, so a misaligned caller is reported rather than
   crashing the C code. It then fills rcx, rsi, rdi and r8 to r11 with garbage, and rax and rdx
   as far as the result leaves them undefined: mode 0 for no result, 1 for one word, 2 for two
   words, 3 for a byte or Bool, 4 for two bytes, 5 for a word and a byte, 6 for the hidden result
   pointer in rax, 7 for 32 bits. */
uint64_t tr_ret, tr_rsp, tr_rdi, tr_n;
const char *tr_name;
__asm__(
  "  .macro TRAMP name, mode, impl, n=0\n"
  "  .pushsection .rodata\n"
  "\\name\\()_str: .asciz \"\\name\"\n"
  "  .popsection\n"
  "  .globl \\name\n"
  "  .type \\name,@function\n"
  "\\name:\n"
  "  popq tr_ret(%rip)\n"
  "  movq %rsp, tr_rsp(%rip)\n"
  "  movq %rdi, tr_rdi(%rip)\n"
  "  movq $\\n, tr_n(%rip)\n"
  "  leaq \\name\\()_str(%rip), %r11\n"
  "  movq %r11, tr_name(%rip)\n"
  "  andq $-16, %rsp\n"
  "  call \\impl\n"
  "  movq tr_rsp(%rip), %rsp\n"
  "  movabsq $0xBAD0BAD0BAD0BAD0, %rcx\n"
  "  movq %rcx, %rsi\n  movq %rcx, %rdi\n  movq %rcx, %r8\n  movq %rcx, %r9\n"
  "  movq %rcx, %r10\n"
  "  .if \\mode == 0\n  movq %rcx, %rax\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 1 || \\mode == 6\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 3\n  movzbl %al, %eax\n  movabsq $0x5A5A5A5A5A5A5A00, %r11\n"
  "  orq %r11, %rax\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 4\n  movzwl %ax, %eax\n  movabsq $0x5A5A5A5A5A5A0000, %r11\n"
  "  orq %r11, %rax\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 7\n  movl %eax, %eax\n  movabsq $0x5A5A5A5A00000000, %r11\n"
  "  orq %r11, %rax\n  movq %rcx, %rdx\n  .endif\n"
  "  .if \\mode == 5\n  movzbl %dl, %edx\n  movabsq $0x5A5A5A5A5A5A5A00, %r11\n"
  "  orq %r11, %rdx\n  .endif\n"
  "  movq %rcx, %r11\n"
  "  pushq tr_ret(%rip)\n"
  "  ret\n"
  "  .endm\n"
  "  .text\n"
  "  TRAMP c_take0, 1, take_impl, 0\n  TRAMP c_take1, 1, take_impl, 1\n"
  "  TRAMP c_take2, 1, take_impl, 2\n  TRAMP c_take3, 1, take_impl, 3\n"
  "  TRAMP c_take4, 1, take_impl, 4\n  TRAMP c_take5, 1, take_impl, 5\n"
  "  TRAMP c_take6, 1, take_impl, 6\n  TRAMP c_take7, 1, take_impl, 7\n"
  "  TRAMP c_take8, 1, take_impl, 8\n  TRAMP c_take9, 1, take_impl, 9\n"
  "  TRAMP c_take10, 1, take_impl, 10\n  TRAMP cimp_take7, 1, take_impl, 7\n"
  "  TRAMP cimp_take8, 1, take_impl, 8\n  TRAMP c_mixed, 1, mixed_impl\n"
  "  TRAMP c_ret_u8, 3, ret_u8_impl\n  TRAMP c_ret_bool, 3, ret_bool_impl\n"
  "  TRAMP c_ret_long, 1, ret_long_impl\n  TRAMP c_ret_u32, 7, ret_u32_impl\n"
  "  TRAMP c_ret_int, 7, ret_int_impl\n  TRAMP c_take_int, 1, take_int_impl\n"
  "  TRAMP c_take_u32, 1, take_u32_impl\n  TRAMP c_take_u32_stack, 1, take_u32_stack_impl\n"
  "  TRAMP c_bytes, 1, bytes_impl\n  TRAMP c_void, 0, void_impl\n"
  "  TRAMP c_ref, 0, ref_impl\n  TRAMP cimp_ref, 0, ref_impl\n"
  "  TRAMP c_pair, 2, pair_impl\n  TRAMP cimp_pair, 2, pair_impl\n"
  "  TRAMP cimp_small, 4, small_impl\n  TRAMP cimp_wide, 5, wide_impl\n"
  "  TRAMP c_triple, 6, triple_impl\n  TRAMP c_hidden7, 6, hidden7_impl\n"
  "  TRAMP cimp_triple, 6, triple_impl\n  TRAMP cimp_hidden8, 6, hidden8_impl\n"
  "  TRAMP cimp_slice, 1, slice_impl\n  TRAMP cimp_slice_late, 1, slice_late_impl\n"
  "  TRAMP cimp_param_small, 1, param_small_impl\n");

/* The word every Millipede caller of the second direction was given, which its C callee checks
   its arguments against. */
static uint64_t g_x;

/* Start a C callee: check that rsp was a multiple of 16 at the call, and name the callee `w`. */
#define ENTER() const char *w = tr_name; EQ(w, "rsp % 16 at the call", tr_rsp % 16, 0)

/* Check that a pointer argument points into the Millipede caller's frame, above the call. */
static void in_caller_frame(const char *w, const void *p) {
  uint64_t a = (uint64_t)p;
  check(a >= tr_rsp && a < tr_rsp + 4096, w, "pointer into the caller's frame", a, tr_rsp);
}

/* `c_take{n}` and `cimp_take{n}` check that each of their `n` words is g_x + i and fold them. */
uint64_t take_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                   uint64_t g, uint64_t h, uint64_t i, uint64_t j) {
  ENTER();
  const uint64_t words[10] = {a, b, c, d, e, f, g, h, i, j};
  for (uint64_t i = 0; i < tr_n; i++) {
    char what[32];
    snprintf(what, sizeof what, "argument %d", (int)i + 1);
    EQ(w, what, words[i], g_x + i + 1);
  }
  return fold(words, (int)tr_n);
}

/* A Bool argument is received as a byte, so the check sees bits 1 to 7, which must be zero. */
uint64_t mixed_impl(uint8_t a, uint8_t b, uint64_t c, size_t d, uint8_t e, uint8_t f, uint8_t g,
                    uint64_t h) {
  ENTER();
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

uint8_t ret_u8_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return (uint8_t)(x * 3); }
_Bool ret_bool_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return x & 1; }
long ret_long_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return -(long)(x & 0xFF) - 1; }
unsigned ret_u32_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return (unsigned)(x * 3); }
int ret_int_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return (int)(x * 3); }

/* `c_take_int` checks the 32 bits of its two `int` arguments, the low bits of g_x and -7. */
uint64_t take_int_impl(int a, int b) {
  ENTER();
  EQ(w, "argument 1 (int)", (unsigned)a, (unsigned)g_x);
  EQ(w, "argument 2 (int)", (unsigned)b, (unsigned)-7);
  return (unsigned)a ^ (unsigned)b;
}

uint64_t take_u32_impl(unsigned a, unsigned b) {
  ENTER();
  EQ(w, "argument 1 (unsigned)", a, (unsigned)g_x);
  EQ(w, "argument 2 (unsigned)", b, 0x80000001u);
  return a ^ b;
}

uint64_t take_u32_stack_impl(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4,
                             uint64_t a5, uint64_t a6, unsigned a7, unsigned s0, int s1) {
  ENTER();
  const uint64_t regs[7] = {a0, a1, a2, a3, a4, a5, a6};
  for (int i = 0; i < 7; i++) {
    char what[32];
    snprintf(what, sizeof what, "argument %d", i + 1);
    EQ(w, what, regs[i], g_x);
  }
  EQ(w, "argument 8 (unsigned)", a7, (unsigned)g_x);
  EQ(w, "argument 9 (unsigned, stack)", s0, 0x80000001u);
  EQ(w, "argument 10 (int, stack)", (unsigned)s1, (unsigned)-7);
  return a7 ^ s0 ^ (unsigned)s1;
}

/* `c_bytes` gets a slice of the caller's array [1, 2, 3, 4, 5], folds it and writes byte 4. */
uint64_t bytes_impl(uint8_t *p, size_t n, uint64_t x) {
  ENTER();
  in_caller_frame(w, p);
  EQ(w, "slice length", n, 5);
  EQ(w, "argument 3", x, g_x);
  if (n != 5) return 0;
  for (size_t i = 0; i < 5; i++) EQ(w, "slice element", p[i], i + 1);
  uint64_t h = FOLD(p[0], p[1], p[2], p[3], p[4]);
  p[4] = (uint8_t)(x + 7);
  return h;
}

static uint64_t g_void;
void void_impl(uint64_t x) { ENTER(); g_void = x; }

struct P2 { uint64_t a, b; };
struct B2 { uint8_t a, b; };
struct WB { uint64_t w; uint8_t b; };
struct T3 { uint64_t a, b, c; };
struct A4 { uint64_t v[4]; };
struct E2 { uint64_t tag; union { uint64_t w; uint8_t b; } u; };

void ref_impl(uint64_t *p, uint64_t d) {
  ENTER();
  in_caller_frame(w, p);
  EQ(w, "reference % 8", (uint64_t)p % 8, 0);
  EQ(w, "referenced word", *p, g_x);
  EQ(w, "argument 2", d, 9);
  *p += d;
}

struct P2 pair_impl(uint64_t a, uint64_t b) {
  ENTER();
  EQ(w, "argument 1", a, g_x);
  EQ(w, "argument 2", b, 5);
  return (struct P2){a * 3, b + 1};
}

struct B2 small_impl(uint8_t a, uint8_t b) {
  ENTER();
  EQ(w, "argument 1", a, 0x12);
  EQ(w, "argument 2", b, 0x34);
  return (struct B2){b, a};
}

struct WB wide_impl(uint64_t x, uint8_t b) {
  ENTER();
  EQ(w, "argument 1", x, g_x);
  EQ(w, "argument 2", b, 0x9A);
  return (struct WB){x ^ 0xFFFF, (uint8_t)(b + 1)};
}

/* The hidden result pointer arrives in rdi and must point into the caller's frame. */
static void hidden_ok(const char *w) {
  in_caller_frame(w, (void *)tr_rdi);
  EQ(w, "hidden result pointer % 8", tr_rdi % 8, 0);
}

struct T3 triple_impl(uint64_t a, uint64_t b, uint64_t c) {
  ENTER();
  hidden_ok(w);
  EQ(w, "argument 1", a, g_x);
  EQ(w, "argument 2", b, 2);
  EQ(w, "argument 3", c, 3);
  return (struct T3){a + 100, b + 200, c + 300};
}

struct T3 hidden7_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                       uint64_t g) {
  hidden_ok(tr_name);
  tr_n = 7;
  return (struct T3){take_impl(a, b, c, d, e, f, g, 0, 0, 0), f, g};
}

struct T3 hidden8_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                       uint64_t g, uint64_t h) {
  hidden_ok(tr_name);
  tr_n = 8;
  return (struct T3){take_impl(a, b, c, d, e, f, g, h, 0, 0), f, h};
}

uint64_t slice_impl(const uint64_t *p, size_t n) {
  ENTER();
  in_caller_frame(w, p);
  EQ(w, "slice length", n, 3);
  if (n != 3) return 0;
  for (int i = 0; i < 3; i++) EQ(w, "slice element", p[i], i == 0 ? g_x : (uint64_t)i + 1);
  return fold(p, 3);
}

uint64_t slice_late_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e,
                         const uint64_t *p, size_t n) {
  ENTER();
  const uint64_t words[5] = {a, b, c, d, e};
  for (int i = 0; i < 5; i++) EQ(w, "word argument", words[i], g_x + i + 2);
  in_caller_frame(w, p);
  EQ(w, "slice length (stack)", n, 3);
  if (n != 3) return 0;
  EQ(w, "slice element 0", p[0], g_x);
  return FOLD(a, b, c, d, e, n, p[0], p[1], p[2]);
}

uint64_t param_small_impl(struct B2 s, uint64_t x) {
  ENTER();
  EQ(w, "field 0", s.a, 0x56);
  EQ(w, "field 1", s.b, 0x78);
  EQ(w, "argument 2", x, g_x);
  return FOLD(s.a, s.b, x);
}

/* ---- The Millipede functions, weak so a refused case is null ---- */

#define MP extern __attribute__((weak))
typedef uint64_t words8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t);
MP words8 mp_args0, mp_args1, mp_args2, mp_args3, mp_args4, mp_args5, mp_args6, mp_args7,
  mp_args8;
MP uint64_t mp_mixed(uint8_t, _Bool, uint64_t, size_t, uint8_t, _Bool, uint8_t, uint64_t);
MP uint64_t mp_unit_param(uint64_t, uint64_t);
MP uint8_t mp_ret_u8(uint64_t);
MP _Bool mp_ret_bool(uint64_t, uint64_t);
MP long mp_i64_ops(long, long), mp_i64_sar(long);
MP _Bool mp_i64_lt(long, long);
MP int mp_i32_ops(int, int);
MP long mp_i32_wide(int);
MP _Bool mp_i32_lt(int, int);
MP unsigned mp_u32_wrap(unsigned, unsigned);
MP uint64_t mp_u32_wide(unsigned);
MP struct P2 mp_ret_pair(uint64_t, uint64_t);
MP struct P2 mp_mul_wide(uint64_t, uint64_t);
MP uint64_t mp_mul_hi_keep(uint64_t, uint64_t, uint64_t);
MP struct B2 mp_ret_small(uint8_t, uint8_t);
MP struct WB mp_ret_wide(uint64_t, uint8_t);
MP struct E2 mp_ret_enum(uint64_t, uint8_t, _Bool);
MP struct T3 mp_ret_triple(uint64_t, uint64_t, uint64_t);
MP struct T3 mp_ret_hidden8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t);
MP struct A4 mp_ret_arr(uint64_t);
MP uint64_t mp_param_small(struct B2, uint64_t);
MP void mp_ref_add(uint64_t *, uint64_t);
MP uint64_t mp_ref_read(const uint64_t *);
MP void mp_ref_u8(uint8_t *);
MP void mp_ref_field(struct T3 *, uint64_t);
MP uint64_t mp_slice_sum(const uint64_t *, size_t);
MP void mp_slice_fill(uint8_t *, size_t, uint8_t), mp_slice_fill2(uint8_t *, size_t, uint8_t);
MP uint64_t mp_slice_late(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint64_t *,
                          size_t);
MP uint64_t mp_slice_stack(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           const uint8_t *, size_t, uint64_t);
typedef uint64_t word1(uint64_t);
MP word1 mp_x_call0, mp_x_call1, mp_x_call2, mp_x_call3, mp_x_call4, mp_x_call5, mp_x_call6,
  mp_x_call7, mp_x_call8, mp_x_call9, mp_x_call10, mp_x_mixed, mp_x_ret_u8, mp_x_ret_bool,
  mp_x_ret_long, mp_x_ret_u32, mp_x_ret_int, mp_x_take_int, mp_x_take_u32, mp_x_take_u32_stack,
  mp_x_bytes, mp_x_void, mp_x_ref,
  mp_x_pair, mp_x_triple, mp_x_hidden7, mp_y_take8, mp_y_take7, mp_y_pair, mp_y_small, mp_y_wide, mp_y_triple, mp_y_hidden8,
  mp_y_ref, mp_y_slice, mp_y_slice_late, mp_y_param_small;
MP uint64_t mp_z_outer(uint64_t, uint64_t);

/* `CASE(f) { … }` runs the block when the compiler accepted `f`. */
#define CASE(fn) if ((void *)(fn) != NULL)

/* Distinct words for argument i, with high and low bits set. */
static uint64_t arg(int i) {
  return 0x1000000000000000ull * (uint64_t)(i + 1) + 0x1111ull * (uint64_t)(i + 3);
}

/* Garbage for the upper half of the word of a byte argument. The convention leaves every bit
   above the byte undefined, and gcc and clang callers extend a byte to 32 bits but never to 64. */
#define DIRTY 0xA5A5A5A500000000ull

static void test_c_calls_millipede(void) {
  uint64_t a[8];
  for (int i = 0; i < 8; i++) a[i] = arg(i);
  /* `mp_args{n}` is called with eight words, of which it reads the first n, as C allows. */
  words8 *const args[9] = {mp_args0, mp_args1, mp_args2, mp_args3, mp_args4, mp_args5,
                           mp_args6, mp_args7, mp_args8};
  for (int n = 0; n <= 8; n++) {
    char name[16];
    snprintf(name, sizeof name, "mp_args%d", n);
    CASE(args[n]) {
      EQ(name, "result", VIA_AS(words8 *, args[n])(a[0], a[1], a[2], a[3], a[4], a[5], a[6],
                                                   a[7]), fold(a, n));
      saved_ok(name);
    }
  }
  CASE(mp_mixed) {
    uint64_t want = FOLD(0xAB, 1, a[2], a[3], 0xCD, 0, 0xEF, a[7]);
    EQ("mp_mixed", "result", VIA(mp_mixed)(0xAB, 1, a[2], a[3], 0xCD, 0, 0xEF, a[7]), want);
    saved_ok("mp_mixed");
    EQ("mp_mixed", "result with garbage above the bytes",
       VIA_AS(words8 *, mp_mixed)(DIRTY | 0xAB, DIRTY | 1, a[2], a[3], DIRTY | 0xCD, DIRTY | 0,
                                  DIRTY | 0xEF, a[7]), want);
    saved_ok("mp_mixed");
  }
  CASE(mp_unit_param) {
    EQ("mp_unit_param", "result", VIA(mp_unit_param)(a[0], a[1]), fold(a, 2));
    saved_ok("mp_unit_param");
  }
  CASE(mp_ret_u8) {
    EQ("mp_ret_u8", "result", VIA(mp_ret_u8)(0x1234567890ABCDEFull), 0xEF);
    saved_ok("mp_ret_u8");
  }
  /* The signed operations: a division, remainder, comparison or shift that reads the words as
     unsigned gives a different result. */
  CASE(mp_i64_ops) {
    EQ("mp_i64_ops", "result of -7000 and 3", VIA(mp_i64_ops)(-7000, 3), -2333001);
    saved_ok("mp_i64_ops");
    EQ("mp_i64_ops", "result of 7001 and -3", VIA(mp_i64_ops)(7001, -3), -2333000 + 2);
    saved_ok("mp_i64_ops");
  }
  CASE(mp_i64_lt) {
    typedef uint8_t (*byte2)(uint64_t, uint64_t);
    EQ("mp_i64_lt", "result of -1 < 1", VIA_AS(byte2, mp_i64_lt)(-1, 1), 1);
    saved_ok("mp_i64_lt");
    EQ("mp_i64_lt", "result of 1 < -1", VIA_AS(byte2, mp_i64_lt)(1, -1), 0);
    saved_ok("mp_i64_lt");
  }
  CASE(mp_i64_sar) {
    EQ("mp_i64_sar", "result of -64", VIA(mp_i64_sar)(-64), -8);
    saved_ok("mp_i64_sar");
  }
  /* An `int` argument has undefined bits above its 32, and an `int` result is read in its 32. */
  CASE(mp_i32_ops) {
    typedef uint64_t (*word2)(uint64_t, uint64_t);
    EQ("mp_i32_ops", "result of -7 and 2", (unsigned)VIA(mp_i32_ops)(-7, 2), (unsigned)-301);
    saved_ok("mp_i32_ops");
    EQ("mp_i32_ops", "result of 7001 and -3 with garbage above them",
       VIA_AS(word2, mp_i32_ops)(DIRTY | 7001u, DIRTY | (unsigned)-3) & 0xFFFFFFFFull,
       (unsigned)-233298);
    saved_ok("mp_i32_ops");
  }
  CASE(mp_i32_wide) {
    EQ("mp_i32_wide", "result of -5", VIA(mp_i32_wide)(-5), (uint64_t)-5);
    saved_ok("mp_i32_wide");
    EQ("mp_i32_wide", "result of -5 with garbage above it",
       VIA_AS(word1 *, mp_i32_wide)(DIRTY | (unsigned)-5), (uint64_t)-5);
    saved_ok("mp_i32_wide");
    EQ("mp_i32_wide", "result of 5 with garbage above it",
       VIA_AS(word1 *, mp_i32_wide)(DIRTY | 5u), 5);
    saved_ok("mp_i32_wide");
  }
  CASE(mp_i32_lt) {
    typedef uint8_t (*byte2)(uint64_t, uint64_t);
    EQ("mp_i32_lt", "result of -1 < 1", VIA_AS(byte2, mp_i32_lt)(DIRTY | 0xFFFFFFFFu, DIRTY | 1u),
       1);
    saved_ok("mp_i32_lt");
    EQ("mp_i32_lt", "result of 1 < -1", VIA_AS(byte2, mp_i32_lt)(DIRTY | 1u, DIRTY | 0xFFFFFFFFu),
       0);
    saved_ok("mp_i32_lt");
  }
  /* A 32-bit argument has undefined bits above it, as a byte does. */
  CASE(mp_u32_wrap) {
    typedef uint64_t (*word2)(uint64_t, uint64_t);
    EQ("mp_u32_wrap", "result", (uint32_t)VIA(mp_u32_wrap)(0xFFFFFFF0u, 0x20u), 0x10);
    saved_ok("mp_u32_wrap");
    EQ("mp_u32_wrap", "result >= 2^31",
       (uint32_t)VIA(mp_u32_wrap)(0x80000000u, 0x20u), 0x80000020u);
    saved_ok("mp_u32_wrap");
    EQ("mp_u32_wrap", "the bits above the result",
       VIA_AS(word2, mp_u32_wrap)(DIRTY | 0xFFFFFFF0u, DIRTY | 0x20u) & 0xFFFFFFFFull, 0x10);
    saved_ok("mp_u32_wrap");
  }
  CASE(mp_u32_wide) {
    EQ("mp_u32_wide", "result with garbage above the argument",
       VIA_AS(word1 *, mp_u32_wide)(DIRTY | 0x89ABCDEFu), 0x89ABCDEFu);
    saved_ok("mp_u32_wide");
  }
  CASE(mp_ret_bool) {
    /* Read the result as a byte, whose bits 1 to 7 must be zero. */
    typedef uint8_t (*byte2)(uint64_t, uint64_t);
    EQ("mp_ret_bool", "result of 3 < 5", VIA_AS(byte2, mp_ret_bool)(3, 5), 1);
    saved_ok("mp_ret_bool");
    EQ("mp_ret_bool", "result of 5 < 3", VIA_AS(byte2, mp_ret_bool)(5, 3), 0);
    saved_ok("mp_ret_bool");
  }
  CASE(mp_ret_pair) {
    struct P2 r = VIA(mp_ret_pair)(a[0], a[1]);
    saved_ok("mp_ret_pair");
    EQ("mp_ret_pair", "field 0 (rax)", r.a, a[0] * 3);
    EQ("mp_ret_pair", "field 1 (rdx)", r.b, a[1] + 1);
  }
  CASE(mp_mul_wide) {
    unsigned __int128 p = (unsigned __int128)a[6] * a[7];
    struct P2 r = VIA(mp_mul_wide)(a[6], a[7]);
    saved_ok("mp_mul_wide");
    EQ("mp_mul_wide", "low word", r.a, (uint64_t)p);
    EQ("mp_mul_wide", "high word", r.b, (uint64_t)(p >> 64));
    r = VIA(mp_mul_wide)(~0ull, ~0ull);
    EQ("mp_mul_wide", "low word of the largest product", r.a, 1);
    EQ("mp_mul_wide", "high word of the largest product", r.b, ~0ull - 1);
  }
  CASE(mp_mul_hi_keep) {
    uint64_t want = (uint64_t)(((unsigned __int128)a[5] * a[6]) >> 64) + a[7];
    EQ("mp_mul_hi_keep", "result", VIA(mp_mul_hi_keep)(a[5], a[6], a[7]), want);
    saved_ok("mp_mul_hi_keep");
  }
  CASE(mp_ret_small) {
    struct B2 r = VIA(mp_ret_small)(0x12, 0x34);
    saved_ok("mp_ret_small");
    EQ("mp_ret_small", "field 0", r.a, 0x34);
    EQ("mp_ret_small", "field 1", r.b, 0x12);
  }
  CASE(mp_ret_wide) {
    struct WB r = VIA(mp_ret_wide)(a[0], 0x77);
    saved_ok("mp_ret_wide");
    EQ("mp_ret_wide", "field 0 (rax)", r.w, a[0]);
    EQ("mp_ret_wide", "field 1 (dl)", r.b, 0x77);
  }
  CASE(mp_ret_enum) {
    struct E2 r = VIA(mp_ret_enum)(a[0], 0x66, 1);
    saved_ok("mp_ret_enum");
    EQ("mp_ret_enum", "tag of constructor 0", r.tag, 0);
    EQ("mp_ret_enum", "payload word", r.u.w, a[0]);
    r = VIA(mp_ret_enum)(a[0], 0x66, 0);
    saved_ok("mp_ret_enum");
    EQ("mp_ret_enum", "tag of constructor 1", r.tag, 1);
    EQ("mp_ret_enum", "payload byte", r.u.b, 0x66);
  }
  CASE(mp_ret_triple) {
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
  CASE(mp_ret_hidden8) {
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
  CASE(mp_ret_arr) {
    struct A4 r = VIA(mp_ret_arr)(a[0]);
    saved_ok("mp_ret_arr");
    for (int i = 0; i < 4; i++) EQ("mp_ret_arr", "element", r.v[i], a[0] + i);
  }
  CASE(mp_param_small) {
    EQ("mp_param_small", "result", VIA(mp_param_small)((struct B2){0x21, 0x43}, a[0]),
       FOLD(0x21, 0x43, a[0]));
    saved_ok("mp_param_small");
    /* The structure is one word with garbage above its two bytes. */
    typedef uint64_t (*words2)(uint64_t, uint64_t);
    EQ("mp_param_small", "result with garbage above the structure",
       VIA_AS(words2, mp_param_small)(DIRTY | 0x4321, a[0]), FOLD(0x21, 0x43, a[0]));
    saved_ok("mp_param_small");
  }
  CASE(mp_ref_add) {
    uint64_t r[3] = {11, a[0], 13};
    VIA(mp_ref_add)(&r[1], a[1]);
    saved_ok("mp_ref_add");
    EQ("mp_ref_add", "the referenced word", r[1], a[0] + a[1]);
    EQ("mp_ref_add", "the word before", r[0], 11);
    EQ("mp_ref_add", "the word after", r[2], 13);
  }
  CASE(mp_ref_read) {
    EQ("mp_ref_read", "result", VIA(mp_ref_read)(&a[3]), a[3]);
    saved_ok("mp_ref_read");
  }
  CASE(mp_ref_u8) {
    uint8_t b[8] = {0xA0, 0xA1, 0xA2, 0xF3, 0xA4, 0xA5, 0xA6, 0xA7};
    VIA(mp_ref_u8)(&b[3]);
    saved_ok("mp_ref_u8");
    for (int i = 0; i < 8; i++)
      EQ("mp_ref_u8", "byte", b[i], i == 3 ? (uint8_t)(0xF3 + 0x11) : 0xA0 + i);
  }
  CASE(mp_ref_field) {
    struct T3 t = {1, 2, 3};
    VIA(mp_ref_field)(&t, a[4]);
    saved_ok("mp_ref_field");
    EQ("mp_ref_field", "field 0", t.a, 1);
    EQ("mp_ref_field", "field 1", t.b, a[4]);
    EQ("mp_ref_field", "field 2", t.c, 3);
  }
  CASE(mp_slice_sum) for (size_t n = 0; n <= 8; n += 4) {
    EQ("mp_slice_sum", "result", VIA(mp_slice_sum)(a, n), fold(a, (int)n));
    saved_ok("mp_slice_sum");
  }
  void (*const fills[2])(uint8_t *, size_t, uint8_t) = {mp_slice_fill, mp_slice_fill2};
  for (int f = 0; f < 2; f++) CASE(fills[f]) {
    const char *name = f == 0 ? "mp_slice_fill" : "mp_slice_fill2";
    uint8_t b[8] = {1, 1, 1, 1, 1, 1, 1, 1};
    VIA_AS(void (*)(uint8_t *, size_t, uint8_t), fills[f])(&b[2], 4, 0x40);
    saved_ok(name);
    for (int i = 0; i < 8; i++) EQ(name, "byte", b[i], i >= 2 && i < 6 ? 0x40 + i - 2 : 1);
  }
  CASE(mp_slice_late) {
    EQ("mp_slice_late", "result", VIA(mp_slice_late)(a[0], a[1], a[2], a[3], a[4], &a[5], 3),
       FOLD(a[0], a[1], a[2], a[3], a[4], 3, a[5], a[6]));
    saved_ok("mp_slice_late");
  }
  CASE(mp_slice_stack) {
    const uint8_t bytes[2] = {0x9C, 0x9D};
    EQ("mp_slice_stack", "result",
       VIA(mp_slice_stack)(a[0], a[1], a[2], a[3], a[4], a[5], bytes, 2, a[7]),
       FOLD(a[0], a[1], a[2], a[3], a[4], a[5], 2, 0x9C, a[7]));
    saved_ok("mp_slice_stack");
  }
}

/* A Millipede function of one word that calls C, with the word it is given and its result. */
struct out { const char *name; word1 *fn; uint64_t x, want; };

static void test_millipede_calls_c(void) {
  const uint64_t x = 0x0123456789ABCDEFull, s = 700;
  uint64_t o[11];
  for (int i = 0; i < 11; i++) o[i] = x + i + 1;
  const struct out outs[] = {
    {"mp_x_call0", mp_x_call0, x, fold(o, 0) + x}, {"mp_x_call1", mp_x_call1, x, fold(o, 1) + x},
    {"mp_x_call2", mp_x_call2, x, fold(o, 2) + x}, {"mp_x_call3", mp_x_call3, x, fold(o, 3) + x},
    {"mp_x_call4", mp_x_call4, x, fold(o, 4) + x}, {"mp_x_call5", mp_x_call5, x, fold(o, 5) + x},
    {"mp_x_call6", mp_x_call6, x, fold(o, 6) + x}, {"mp_x_call7", mp_x_call7, x, fold(o, 7) + x},
    {"mp_x_call8", mp_x_call8, x, fold(o, 8) + x},
    {"mp_x_call9", mp_x_call9, x, fold(o, 9) + x}, {"mp_x_call10", mp_x_call10, x, fold(o, 10) + x},
    {"mp_x_mixed", mp_x_mixed, x, FOLD((uint8_t)x, 0, x, x, 0xCD, 0, (uint8_t)x, x) + x},
    {"mp_x_mixed", mp_x_mixed, s, FOLD((uint8_t)s, 1, s, s, 0xCD, 0, (uint8_t)s, s) + s},
    {"mp_x_ret_u8", mp_x_ret_u8, x, (uint8_t)(x * 3) + x},
    {"mp_x_ret_bool", mp_x_ret_bool, x, 100}, {"mp_x_ret_bool", mp_x_ret_bool, s, 200},
    {"mp_x_ret_long", mp_x_ret_long, x, 100},
    {"mp_x_ret_u32", mp_x_ret_u32, x, (uint64_t)(uint32_t)(x * 3) + x},
    {"mp_x_ret_int", mp_x_ret_int, x, (uint64_t)(long)(int)(x * 3) + x},
    {"mp_x_take_int", mp_x_take_int, x, (uint64_t)((unsigned)x ^ (unsigned)-7) + x},
    {"mp_x_take_u32", mp_x_take_u32, x, (uint64_t)((unsigned)x ^ 0x80000001u) + x},
    {"mp_x_take_u32", mp_x_take_u32, s, (uint64_t)((unsigned)s ^ 0x80000001u) + s},
    {"mp_x_take_u32_stack", mp_x_take_u32_stack, x,
     (uint64_t)((unsigned)x ^ 0x80000001u ^ (unsigned)-7) + x},
    {"mp_x_bytes", mp_x_bytes, x, FOLD(1, 2, 3, 4, 5) + (uint8_t)(x + 7)},
    {"mp_x_void", mp_x_void, x, x + 1},
    {"mp_x_ref", mp_x_ref, x, x + 9}, {"mp_x_pair", mp_x_pair, x, FOLD(x * 3, 6)},
    {"mp_x_triple", mp_x_triple, x, FOLD(x + 100, 202, 303, x)},
    {"mp_x_hidden7", mp_x_hidden7, x, FOLD(fold(o, 7), o[5], o[6], x)},
    {"mp_y_take8", mp_y_take8, x, fold(o, 8) + x}, {"mp_y_take7", mp_y_take7, x, fold(o, 7) + x},
    {"mp_y_pair", mp_y_pair, x, FOLD(x * 3, 6, x)},
    {"mp_y_small", mp_y_small, x, FOLD(0x34, 0x12, x)},
    {"mp_y_wide", mp_y_wide, x, FOLD(x ^ 0xFFFF, 0x9B, x)},
    {"mp_y_triple", mp_y_triple, x, FOLD(x + 100, 202, 303, x)},
    {"mp_y_hidden8", mp_y_hidden8, x, FOLD(fold(o, 8), o[5], o[7], x)},
    {"mp_y_ref", mp_y_ref, x, x + 9},
    {"mp_y_slice", mp_y_slice, x, FOLD(x, 2, 3) + x},
    {"mp_y_slice_late", mp_y_slice_late, x,
     FOLD(x + 2, x + 3, x + 4, x + 5, x + 6, 3, x, 2, 3) + x},
    {"mp_y_param_small", mp_y_param_small, x, FOLD(0x56, 0x78, x) + x},
  };
  for (size_t i = 0; i < sizeof outs / sizeof outs[0]; i++) CASE(outs[i].fn) {
    g_x = outs[i].x;
    g_void = tr_rsp = 1;
    EQ(outs[i].name, "result", VIA_AS(word1 *, outs[i].fn)(g_x), outs[i].want);
    saved_ok(outs[i].name);
    check(tr_rsp != 1, outs[i].name, "the C callee was called", tr_rsp, 0);
    if (outs[i].fn == mp_x_void) EQ("mp_x_void", "the argument c_void received", g_void, g_x);
  }
  CASE(mp_z_outer) {
    g_x = x;
    EQ("mp_z_outer", "result", VIA(mp_z_outer)(x, 0x5555), fold(o, 1) + 2 + x + 0x5555);
    saved_ok("mp_z_outer");
  }
}

int main(void) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  test_c_calls_millipede();
  test_millipede_calls_c();
  printf("abi harness: %d checks, %d failed\n", checks, failures);
  return failures == 0 ? 0 : 1;
}
