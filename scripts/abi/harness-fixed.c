/* The C side of the calls-of-C conformance test for AArch64 and RISC-V 64, compiled freestanding
   and linked with the objects that scripts/abi/Gen.lean compiles from Millipede/Tests/AbiCases.lean
   for the target.

   C calls each Millipede function `mp_*` through `abi_enter`, which loads canaries into the
   callee-saved registers before the call and records them after it, so a check finds a callee that
   does not preserve them. Each C function a Millipede function calls is entered through a
   trampoline, which records the stack pointer at entry, calls a C function that checks the call,
   and then overwrites every caller-saved register the convention leaves undefined, including the
   bits above a byte result, so a caller that relies on more than the convention promises computes
   a wrong value. Every C function checks that sp was a multiple of 16 at the call and that each
   argument is the one the Millipede caller was built to pass: eight words arrive in the argument
   registers x0 to x7 or a0 to a7, and the ninth and tenth on the stack.

   The cases are those of scripts/abi/harness.c in both directions. A hidden result pointer goes in
   x8 on AArch64, with the other words from x0, and as the first word on RISC-V, both when C calls
   Millipede and when Millipede calls C, through `extern c` or an import.

   Every Millipede function is declared weak, so a case that was refused or not compiled has a null
   address and is left out. The harness prints a FAIL line for each failed check and exits with
   status 1 when any check fails. */
typedef unsigned long uint64_t;
typedef unsigned char uint8_t;
typedef unsigned long size_t;

/* ---- The system interface ---- */

#if defined(__aarch64__)
#define SYS_WRITE 64
#define SYS_EXIT 94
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
#define SYS_WRITE 64
#define SYS_EXIT 94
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

/* The compiler may call these for a copy or a fill. */
void *memcpy(void *d, const void *s, size_t n) {
  uint8_t *a = d; const uint8_t *b = s;
  while (n--) *a++ = *b++;
  return d;
}
void *memset(void *d, int c, size_t n) {
  uint8_t *a = d;
  while (n--) *a++ = (uint8_t)c;
  return d;
}

static void say(const char *s) {
  size_t n = 0;
  while (s[n]) n++;
  sys3(SYS_WRITE, 1, (long)s, (long)n);
}

static void say_num(uint64_t v, int base) {
  char buf[24];
  int i = 24;
  do { buf[--i] = "0123456789abcdef"[v % base]; v /= base; } while (v);
  sys3(SYS_WRITE, 1, (long)(buf + i), (long)(24 - i));
}

static int checks, failures;

static void check(int ok, const char *where, const char *what, uint64_t got, uint64_t want) {
  checks++;
  if (!ok) {
    failures++;
    say("FAIL "); say(where); say(": "); say(what); say(": got 0x"); say_num(got, 16);
    say(", want 0x"); say_num(want, 16); say("\n");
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

/* `abi_enter` is called with the arguments of the Millipede function `abi_target`. It saves the
   caller's callee-saved registers and return address in `abi_saved` rather than on the stack, so
   the callee finds its stack arguments where the C caller put them, loads the canaries, calls the
   target, stores the registers into `abi_after` and the stack pointer after the call into
   `abi_sp_after`, restores the caller's, and returns the target's result registers. */
void *abi_target;
uint64_t abi_sp_before, abi_sp_after;
#if defined(__aarch64__)
#define NSAVED 11
static const char *const saved_names[NSAVED] = {"x19", "x20", "x21", "x22", "x23", "x24", "x25",
                                                "x26", "x27", "x28", "x29"};
#else
#define NSAVED 12
static const char *const saved_names[NSAVED] = {"s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7",
                                                "s8", "s9", "s10", "s11"};
#endif
uint64_t abi_after[NSAVED], abi_saved[NSAVED + 1];
uint64_t abi_canary[NSAVED] = {
  0xC0DE0000000000B1ull, 0xC0DE0000000000B2ull, 0xC0DE0000000000B3ull, 0xC0DE0000000000B4ull,
  0xC0DE0000000000B5ull, 0xC0DE0000000000B6ull, 0xC0DE0000000000B7ull, 0xC0DE0000000000B8ull,
  0xC0DE0000000000B9ull, 0xC0DE0000000000BAull, 0xC0DE0000000000BBull
#if defined(__riscv)
  , 0xC0DE0000000000BCull
#endif
};
#if defined(__aarch64__)
__asm__(
  "  .text\n  .globl abi_enter\n  .type abi_enter,%function\nabi_enter:\n"
  "  adrp x16, abi_saved\n  add x16, x16, :lo12:abi_saved\n"
  "  stp x19, x20, [x16]\n  stp x21, x22, [x16, #16]\n  stp x23, x24, [x16, #32]\n"
  "  stp x25, x26, [x16, #48]\n  stp x27, x28, [x16, #64]\n  stp x29, x30, [x16, #80]\n"
  "  adrp x16, abi_canary\n  add x16, x16, :lo12:abi_canary\n"
  "  ldp x19, x20, [x16]\n  ldp x21, x22, [x16, #16]\n  ldp x23, x24, [x16, #32]\n"
  "  ldp x25, x26, [x16, #48]\n  ldp x27, x28, [x16, #64]\n  ldr x29, [x16, #80]\n"
  "  adrp x16, abi_target\n  ldr x16, [x16, :lo12:abi_target]\n"
  "  adrp x17, abi_sp_before\n  mov x9, sp\n  str x9, [x17, :lo12:abi_sp_before]\n"
  "  blr x16\n"
  "  adrp x17, abi_sp_after\n  mov x9, sp\n  str x9, [x17, :lo12:abi_sp_after]\n"
  "  adrp x16, abi_after\n  add x16, x16, :lo12:abi_after\n"
  "  stp x19, x20, [x16]\n  stp x21, x22, [x16, #16]\n  stp x23, x24, [x16, #32]\n"
  "  stp x25, x26, [x16, #48]\n  stp x27, x28, [x16, #64]\n  str x29, [x16, #80]\n"
  "  adrp x16, abi_saved\n  add x16, x16, :lo12:abi_saved\n"
  "  ldp x19, x20, [x16]\n  ldp x21, x22, [x16, #16]\n  ldp x23, x24, [x16, #32]\n"
  "  ldp x25, x26, [x16, #48]\n  ldp x27, x28, [x16, #64]\n  ldp x29, x30, [x16, #80]\n"
  "  ret\n");
#else
__asm__(
  "  .text\n  .globl abi_enter\n  .type abi_enter,@function\nabi_enter:\n"
  "  la t0, abi_saved\n"
  "  sd s0, 0(t0)\n  sd s1, 8(t0)\n  sd s2, 16(t0)\n  sd s3, 24(t0)\n  sd s4, 32(t0)\n"
  "  sd s5, 40(t0)\n  sd s6, 48(t0)\n  sd s7, 56(t0)\n  sd s8, 64(t0)\n  sd s9, 72(t0)\n"
  "  sd s10, 80(t0)\n  sd s11, 88(t0)\n  sd ra, 96(t0)\n"
  "  la t0, abi_canary\n"
  "  ld s0, 0(t0)\n  ld s1, 8(t0)\n  ld s2, 16(t0)\n  ld s3, 24(t0)\n  ld s4, 32(t0)\n"
  "  ld s5, 40(t0)\n  ld s6, 48(t0)\n  ld s7, 56(t0)\n  ld s8, 64(t0)\n  ld s9, 72(t0)\n"
  "  ld s10, 80(t0)\n  ld s11, 88(t0)\n"
  "  la t1, abi_sp_before\n  sd sp, 0(t1)\n"
  "  la t0, abi_target\n  ld t0, 0(t0)\n  jalr ra, 0(t0)\n"
  "  la t1, abi_sp_after\n  sd sp, 0(t1)\n"
  "  la t1, abi_after\n"
  "  sd s0, 0(t1)\n  sd s1, 8(t1)\n  sd s2, 16(t1)\n  sd s3, 24(t1)\n  sd s4, 32(t1)\n"
  "  sd s5, 40(t1)\n  sd s6, 48(t1)\n  sd s7, 56(t1)\n  sd s8, 64(t1)\n  sd s9, 72(t1)\n"
  "  sd s10, 80(t1)\n  sd s11, 88(t1)\n"
  "  la t1, abi_saved\n"
  "  ld s0, 0(t1)\n  ld s1, 8(t1)\n  ld s2, 16(t1)\n  ld s3, 24(t1)\n  ld s4, 32(t1)\n"
  "  ld s5, 40(t1)\n  ld s6, 48(t1)\n  ld s7, 56(t1)\n  ld s8, 64(t1)\n  ld s9, 72(t1)\n"
  "  ld s10, 80(t1)\n  ld s11, 88(t1)\n  ld ra, 96(t1)\n"
  "  ret\n");
#endif
extern char abi_enter[];

/* `VIA(f)(args)` calls the Millipede function `f` through `abi_enter`, and `VIA_AS(T, f)` does so
   at the function pointer type `T`. */
#define VIA(fn) ((__typeof__(&fn))(abi_target = (void *)(fn), (void *)abi_enter))
#define VIA_AS(type, fn) ((type)(abi_target = (void *)(fn), (void *)abi_enter))

/* Check what the last call through `abi_enter` left: the canaries and the stack pointer. */
static void saved_ok(const char *where) {
  for (int i = 0; i < NSAVED; i++) {
    char what[32] = "callee-saved ";
    int n = 13;
    for (const char *s = saved_names[i]; *s; s++) what[n++] = *s;
    what[n] = 0;
    EQ(where, what, abi_after[i], abi_canary[i]);
  }
  EQ(where, "sp after the return", abi_sp_after, abi_sp_before);
}

/* ---- Entering C: trampolines ---- */

/* `TRAMP name, mode, impl, n` defines the symbol `name`, which a Millipede function calls. It
   records the stack pointer at the call, the return address, the name and `n` in `tr_sp`, `tr_ret`,
   `tr_name` and `tr_n`, and calls `impl` with the stack as it found it, so the arguments on the
   stack reach `impl` too. It then fills every caller-saved register except the result registers with
   garbage: mode 0 for no result, 1 for one word, 2 for two words, 3 for a byte or Bool, 4 for two
   bytes, 5 for a word and a byte, 6 for a result through a hidden pointer, which the convention does
   not give back, 7 for 32 bits. Mode 6 records the hidden pointer, in `x8` on AArch64 and `a0` on RISC-V, in
   `tr_hidden`, and passes `tr_spare` in its place when it does not point into the caller's frame,
   so a wrong pointer fails a check instead of the process. */
uint64_t tr_sp, tr_ret, tr_n, tr_hidden, tr_spare[4];
const char *tr_name;
#if defined(__aarch64__)
__asm__(
  "  .macro TRAMP name, mode, impl, n=0\n"
  "  .pushsection .rodata\n"
  "\\name\\()_str: .asciz \"\\name\"\n"
  "  .popsection\n"
  "  .globl \\name\n"
  "  .type \\name,%function\n"
  "\\name:\n"
  "  mov x16, sp\n"
  "  adrp x17, tr_sp\n  str x16, [x17, :lo12:tr_sp]\n"
  "  adrp x17, tr_ret\n  str x30, [x17, :lo12:tr_ret]\n"
  "  mov x16, #\\n\n  adrp x17, tr_n\n  str x16, [x17, :lo12:tr_n]\n"
  "  adrp x16, \\name\\()_str\n  add x16, x16, :lo12:\\name\\()_str\n"
  "  adrp x17, tr_name\n  str x16, [x17, :lo12:tr_name]\n"
  "  .if \\mode == 6\n  adrp x17, tr_hidden\n  str x8, [x17, :lo12:tr_hidden]\n"
  "  mov x16, sp\n  sub x16, x8, x16\n  cmp x16, #4095\n  b.ls 1f\n"
  "  adrp x8, tr_spare\n  add x8, x8, :lo12:tr_spare\n1:\n  .endif\n"
  "  bl \\impl\n"
  "  movz x9, #0xBAD0\n  movk x9, #0xBAD0, lsl #16\n  movk x9, #0xBAD0, lsl #32\n"
  "  movk x9, #0xBAD0, lsl #48\n"
  "  mov x2, x9\n  mov x3, x9\n  mov x4, x9\n  mov x5, x9\n  mov x6, x9\n  mov x7, x9\n"
  "  mov x8, x9\n  mov x10, x9\n  mov x11, x9\n  mov x12, x9\n  mov x13, x9\n  mov x14, x9\n"
  "  mov x15, x9\n  mov x16, x9\n  mov x17, x9\n  mov x18, x9\n"
  "  .if \\mode == 0 || \\mode == 6\n  mov x0, x9\n  mov x1, x9\n  .endif\n"
  "  .if \\mode == 1\n  mov x1, x9\n  .endif\n"
  "  .if \\mode == 3\n  and x0, x0, #0xff\n  movz x10, #0x5A5A, lsl #48\n  orr x0, x0, x10\n"
  "  mov x1, x9\n  .endif\n"
  "  .if \\mode == 4\n  and x0, x0, #0xffff\n  movz x10, #0x5A5A, lsl #48\n  orr x0, x0, x10\n"
  "  mov x1, x9\n  .endif\n"
  "  .if \\mode == 7\n  mov w0, w0\n  movz x10, #0x5A5A, lsl #48\n  orr x0, x0, x10\n"
  "  mov x1, x9\n  .endif\n"
  "  .if \\mode == 5\n  and x1, x1, #0xff\n  movz x10, #0x5A5A, lsl #48\n  orr x1, x1, x10\n"
  "  .endif\n"
  "  adrp x16, tr_ret\n  ldr x30, [x16, :lo12:tr_ret]\n"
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
  "  TRAMP cimp_slice, 1, slice_impl\n  TRAMP cimp_slice_late, 1, slice_late_impl\n"
  "  TRAMP cimp_param_small, 1, param_small_impl\n"
  "  TRAMP c_triple, 6, triple_impl\n  TRAMP c_hidden7, 6, hidden7_impl\n"
  "  TRAMP cimp_triple, 6, triple_impl\n  TRAMP cimp_hidden8, 6, hidden8_impl\n");
#else
__asm__(
  "  .macro TRAMP name, mode, impl, n=0\n"
  "  .pushsection .rodata\n"
  "\\name\\()_str: .asciz \"\\name\"\n"
  "  .popsection\n"
  "  .globl \\name\n"
  "  .type \\name,@function\n"
  "\\name:\n"
  "  la t1, tr_sp\n  sd sp, 0(t1)\n  la t1, tr_ret\n  sd ra, 0(t1)\n"
  "  li t0, \\n\n  la t1, tr_n\n  sd t0, 0(t1)\n"
  "  la t0, \\name\\()_str\n  la t1, tr_name\n  sd t0, 0(t1)\n"
  "  .if \\mode == 6\n  la t1, tr_hidden\n  sd a0, 0(t1)\n  sub t0, a0, sp\n  li t1, 4096\n"
  "  bltu t0, t1, 1f\n  la a0, tr_spare\n1:\n  .endif\n"
  "  call \\impl\n"
  "  li t0, 0x2AD02AD02AD02AD0\n"
  "  mv a2, t0\n  mv a3, t0\n  mv a4, t0\n  mv a5, t0\n  mv a6, t0\n  mv a7, t0\n"
  "  mv t1, t0\n  mv t2, t0\n  mv t3, t0\n  mv t4, t0\n  mv t5, t0\n  mv t6, t0\n"
  "  .if \\mode == 0 || \\mode == 6\n  mv a0, t0\n  mv a1, t0\n  .endif\n"
  "  .if \\mode == 1\n  mv a1, t0\n  .endif\n"
  "  .if \\mode == 3\n  andi a0, a0, 255\n  li t1, 0x5A5A5A5A5A5A5A00\n  or a0, a0, t1\n"
  "  mv a1, t0\n  .endif\n"
  "  .if \\mode == 4\n  slli a0, a0, 48\n  srli a0, a0, 48\n  li t1, 0x5A5A5A5A5A5A0000\n"
  "  or a0, a0, t1\n  mv a1, t0\n  .endif\n"
  "  .if \\mode == 7\n  slli a0, a0, 32\n  srli a0, a0, 32\n  li t1, 0x5A5A5A5A00000000\n"
  "  or a0, a0, t1\n  mv a1, t0\n  .endif\n"
  "  .if \\mode == 5\n  andi a1, a1, 255\n  li t1, 0x5A5A5A5A5A5A5A00\n  or a1, a1, t1\n  .endif\n"
  "  la t1, tr_ret\n  ld ra, 0(t1)\n  ret\n"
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
  "  TRAMP cimp_slice, 1, slice_impl\n  TRAMP cimp_slice_late, 1, slice_late_impl\n"
  "  TRAMP cimp_param_small, 1, param_small_impl\n"
  "  TRAMP c_triple, 6, triple_impl\n  TRAMP c_hidden7, 6, hidden7_impl\n"
  "  TRAMP cimp_triple, 6, triple_impl\n  TRAMP cimp_hidden8, 6, hidden8_impl\n");
#endif

/* The word every Millipede caller was given, which its C callee checks its arguments against. */
static uint64_t g_x;

/* Start a C callee: check that sp was a multiple of 16 at the call, and name the callee `w`. */
#define ENTER() const char *w = tr_name; EQ(w, "sp % 16 at the call", tr_sp % 16, 0)

/* Check that a pointer argument points into the Millipede caller's frame, above the call. */
static void in_caller_frame(const char *w, const void *p) {
  uint64_t a = (uint64_t)p;
  check(a >= tr_sp && a < tr_sp + 4096, w, "pointer into the caller's frame", a, tr_sp);
}

/* `c_take{n}` and `cimp_take{n}` check that each of their `n` words is g_x + i + 1 and fold them. */
uint64_t take_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                   uint64_t g, uint64_t h, uint64_t i, uint64_t j) {
  ENTER();
  const uint64_t words[10] = {a, b, c, d, e, f, g, h, i, j};
#ifdef SEED_SWAP
  const uint64_t seeded[2] = {words[1], words[0]}; /* a seeded bug: the first two words swapped */
  for (uint64_t k = 0; k < tr_n; k++) {
    char what[16] = "argument ";
    what[9] = (char)('0' + (k + 1) / 10 % 10);
    what[10] = (char)('0' + (k + 1) % 10);
    what[11] = 0;
    EQ(w, what, k < 2 ? seeded[k] : words[k], g_x + k + 1);
  }
  return fold(words, (int)tr_n);
#endif
  for (uint64_t k = 0; k < tr_n; k++) {
    char what[16] = "argument ";
    what[9] = (char)('0' + (k + 1) / 10 % 10);
    what[10] = (char)('0' + (k + 1) % 10);
    what[11] = 0;
    EQ(w, what, words[k], g_x + k + 1);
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
  EQ(w, "argument 7 (u8)", g, (uint8_t)g_x);
  EQ(w, "argument 8 (u64)", h, g_x);
  return FOLD(a, b, c, d, e, f, g, h);
}

uint8_t ret_u8_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return (uint8_t)(x * 3); }
_Bool ret_bool_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return x & 1; }
long ret_long_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return -(long)(x & 0xFF) - 1; }
unsigned ret_u32_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return (unsigned)(x * 3); }
int ret_int_impl(uint64_t x) { ENTER(); EQ(w, "argument", x, g_x); return (int)(x * 3); }

/* `c_take_int`, `c_take_u32` and `c_take_u32_stack` check 32-bit scalar arguments, including
   RISC-V's 64-bit sign extension of both `int` and `unsigned` in registers and stack slots. */
#ifdef __riscv
uint64_t take_int_impl(long a, long b) {
  ENTER();
  EQ(w, "argument 1 (int)", (uint64_t)a, (uint64_t)(long)(int)g_x);
  EQ(w, "argument 2 (int)", (uint64_t)b, (uint64_t)(long)-7);
  return (unsigned)a ^ (unsigned)b;
}

uint64_t take_u32_impl(uint64_t a, uint64_t b) {
  ENTER();
  EQ(w, "argument 1 (unsigned)", a, (uint64_t)(long)(int)(unsigned)g_x);
  EQ(w, "argument 2 (unsigned)", b, (uint64_t)(long)(int)0x80000001u);
  return (unsigned)a ^ (unsigned)b;
}

uint64_t take_u32_stack_impl(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4,
                             uint64_t a5, uint64_t a6, uint64_t a7, uint64_t s0, uint64_t s1) {
  ENTER();
  const uint64_t regs[7] = {a0, a1, a2, a3, a4, a5, a6};
  for (int i = 0; i < 7; i++) EQ(w, "word argument", regs[i], g_x);
  EQ(w, "argument 8 (unsigned reg)", a7, (uint64_t)(long)(int)(unsigned)g_x);
  EQ(w, "argument 9 (unsigned stack)", s0, (uint64_t)(long)(int)0x80000001u);
  EQ(w, "argument 10 (int stack)", s1, (uint64_t)(long)-7);
  return (unsigned)a7 ^ (unsigned)s0 ^ (unsigned)s1;
}
#else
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
  for (int i = 0; i < 7; i++) EQ(w, "word argument", regs[i], g_x);
  EQ(w, "argument 8 (unsigned reg)", a7, (unsigned)g_x);
  EQ(w, "argument 9 (unsigned stack)", s0, 0x80000001u);
  EQ(w, "argument 10 (int stack)", (unsigned)s1, (unsigned)-7);
  return a7 ^ s0 ^ (unsigned)s1;
}
#endif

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

void ref_impl(uint64_t *p, uint64_t d) {
  ENTER();
  in_caller_frame(w, p);
  EQ(w, "reference % 8", (uint64_t)p % 8, 0);
  EQ(w, "referenced word", *p, g_x);
  EQ(w, "argument 2", d, 9);
  *p += d;
}

struct T3 { uint64_t a, b, c; };

/* `c_triple` and `c_hidden7` return three words through the hidden result pointer, which must
   point into the caller's frame. */
struct T3 triple_impl(uint64_t a, uint64_t b, uint64_t c) {
  ENTER();
  check(tr_hidden >= tr_sp && tr_hidden < tr_sp + 4096, w, "hidden result pointer", tr_hidden,
        tr_sp);
  EQ(w, "argument 1", a, g_x);
  EQ(w, "argument 2", b, 2);
  EQ(w, "argument 3", c, 3);
  return (struct T3){a + 100, b + 200, c + 300};
}

struct T3 hidden7_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                       uint64_t g) {
  check(tr_hidden >= tr_sp && tr_hidden < tr_sp + 4096, tr_name, "hidden result pointer",
        tr_hidden, tr_sp);
  tr_n = 7;
  return (struct T3){take_impl(a, b, c, d, e, f, g, 0, 0, 0), f, g};
}

struct T3 hidden8_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
                       uint64_t g, uint64_t h) {
  check(tr_hidden >= tr_sp && tr_hidden < tr_sp + 4096, tr_name, "hidden result pointer",
        tr_hidden, tr_sp);
  tr_n = 8;
  return (struct T3){take_impl(a, b, c, d, e, f, g, h, 0, 0), f, h};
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
  EQ(w, "slice length", n, 3);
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
typedef uint64_t word1(uint64_t);
MP word1 mp_x_call0, mp_x_call1, mp_x_call2, mp_x_call3, mp_x_call4, mp_x_call5, mp_x_call6,
  mp_x_call7, mp_x_call8, mp_x_call9, mp_x_call10, mp_x_mixed, mp_x_ret_u8, mp_x_ret_bool,
  mp_x_ret_long, mp_x_ret_u32, mp_x_ret_int, mp_x_take_int, mp_x_take_u32, mp_x_take_u32_stack,
  mp_x_bytes, mp_x_void, mp_x_ref, mp_x_pair, mp_x_triple, mp_x_hidden7, mp_y_triple, mp_y_hidden8, mp_y_take8, mp_y_take7, mp_y_pair, mp_y_small,
  mp_y_wide, mp_y_ref, mp_y_slice, mp_y_slice_late, mp_y_param_small;
MP uint64_t mp_z_outer(uint64_t, uint64_t);

struct A4 { uint64_t v[4]; };
struct E2 { uint64_t tag; union { uint64_t w; uint8_t b; } u; };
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

/* `CASE(f) { … }` runs the block when the compiler accepted `f`. */
#define CASE(fn) if ((void *)(fn) != 0)

/* Distinct words for argument i, with high and low bits set. */
static uint64_t arg(int i) {
  return 0x1000000000000000ull * (uint64_t)(i + 1) + 0x1111ull * (uint64_t)(i + 3);
}

/* Garbage for the upper bits of the word of a byte argument, which the convention leaves
   undefined. */
#define DIRTY 0xA5A5A5A500000000ull

/* C calls each Millipede function of the first direction and checks its results, the memory it
   writes and the callee-saved registers. On RISC-V `mp_ret_triple` is also called with its hidden
   result pointer as an explicit first word, as the psABI passes it, to check that it writes only
   the words the pointer points at. */
static void test_c_calls_millipede(void) {
  uint64_t a[8];
  for (int i = 0; i < 8; i++) a[i] = arg(i);
  /* `mp_args{n}` is called with eight words, of which it reads the first n, as C allows. */
  words8 *const args[9] = {mp_args0, mp_args1, mp_args2, mp_args3, mp_args4, mp_args5,
                           mp_args6, mp_args7, mp_args8};
  for (int n = 0; n <= 8; n++) {
    char name[16] = "mp_args0";
    name[7] = (char)('0' + n);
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
  /* An `int` argument has undefined bits above its 32 on AArch64; on RISC-V both `int` and
     `unsigned` results are sign-extended to 64 bits. */
  CASE(mp_i32_ops) {
    typedef uint64_t (*word2)(uint64_t, uint64_t);
    EQ("mp_i32_ops", "result of -7 and 2", (unsigned)VIA(mp_i32_ops)(-7, 2), (unsigned)-301);
    saved_ok("mp_i32_ops");
#ifdef __riscv
    EQ("mp_i32_ops", "sign-extended word of -7 and 2",
       VIA_AS(word2, mp_i32_ops)(-7, 2), (uint64_t)(long)-301);
    saved_ok("mp_i32_ops");
    EQ("mp_i32_ops", "result of 7001 and -3 with garbage above them",
       VIA_AS(word2, mp_i32_ops)(DIRTY | 7001u, DIRTY | (unsigned)-3), (uint64_t)(long)-233298);
#else
    EQ("mp_i32_ops", "result of 7001 and -3 with garbage above them",
       VIA_AS(word2, mp_i32_ops)(DIRTY | 7001u, DIRTY | (unsigned)-3) & 0xFFFFFFFFull,
       (unsigned)-233298);
#endif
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
  /* A 32-bit argument has undefined bits above it on AArch64; RISC-V sign-extends 32-bit scalar
     results to 64 bits, including `UInt32` values `>= 2^31`. */
  CASE(mp_u32_wrap) {
    typedef uint64_t (*word2)(uint64_t, uint64_t);
    EQ("mp_u32_wrap", "result", (unsigned)VIA(mp_u32_wrap)(0xFFFFFFF0u, 0x20u), 0x10);
    saved_ok("mp_u32_wrap");
    EQ("mp_u32_wrap", "result >= 2^31",
       (unsigned)VIA(mp_u32_wrap)(0x80000000u, 0x20u), 0x80000020u);
    saved_ok("mp_u32_wrap");
#ifdef __riscv
    EQ("mp_u32_wrap", "unsigned compare >= 2^31",
       VIA(mp_u32_wrap)(0x80000000u, 0x20u) < 0x90000000u, 1);
    saved_ok("mp_u32_wrap");
    EQ("mp_u32_wrap", "sign-extended word >= 2^31",
       VIA_AS(word2, mp_u32_wrap)(0xFFFFFFFF80000000ull, 0x20u), 0xFFFFFFFF80000020ull);
    saved_ok("mp_u32_wrap");
    EQ("mp_u32_wrap", "the bits above the result",
       VIA_AS(word2, mp_u32_wrap)(DIRTY | 0xFFFFFFF0u, DIRTY | 0x20u), 0x10);
#else
    EQ("mp_u32_wrap", "the bits above the result",
       VIA_AS(word2, mp_u32_wrap)(DIRTY | 0xFFFFFFF0u, DIRTY | 0x20u) & 0xFFFFFFFFull, 0x10);
#endif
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
    EQ("mp_ret_pair", "field 0", r.a, a[0] * 3);
    EQ("mp_ret_pair", "field 1", r.b, a[1] + 1);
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
    EQ("mp_ret_wide", "field 0", r.w, a[0]);
    EQ("mp_ret_wide", "field 1", r.b, 0x77);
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
#if defined(__riscv)
    struct { uint64_t before; struct T3 t; uint64_t after; } buf = {1, {0, 0, 0}, 2};
    typedef void (*hidden3)(struct T3 *, uint64_t, uint64_t, uint64_t);
    VIA_AS(hidden3, mp_ret_triple)(&buf.t, a[0], a[1], a[2]);
    saved_ok("mp_ret_triple");
    EQ("mp_ret_triple", "field 0 through the hidden pointer", buf.t.a, a[2]);
    EQ("mp_ret_triple", "word before the result", buf.before, 1);
    EQ("mp_ret_triple", "word after the result", buf.after, 2);
#endif
  }
  CASE(mp_ret_hidden8) {
    struct T3 r = VIA(mp_ret_hidden8)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    saved_ok("mp_ret_hidden8");
    EQ("mp_ret_hidden8", "field 0, the fold", r.a, fold(a, 8));
    EQ("mp_ret_hidden8", "field 1, argument 6", r.b, a[5]);
    EQ("mp_ret_hidden8", "field 2, argument 8", r.c, a[7]);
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
    /* Nine words: the last goes on the stack. */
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
    {"mp_x_call8", mp_x_call8, x, fold(o, 8) + x}, {"mp_x_call9", mp_x_call9, x, fold(o, 9) + x},
    {"mp_x_call10", mp_x_call10, x, fold(o, 10) + x},
    {"mp_x_mixed", mp_x_mixed, x, FOLD((uint8_t)x, 0, x, x, 0xCD, 0, (uint8_t)x, x) + x},
    {"mp_x_mixed", mp_x_mixed, s, FOLD((uint8_t)s, 1, s, s, 0xCD, 0, (uint8_t)s, s) + s},
    {"mp_x_ret_u8", mp_x_ret_u8, x, (uint8_t)(x * 3) + x},
    {"mp_x_ret_bool", mp_x_ret_bool, x, 100}, {"mp_x_ret_bool", mp_x_ret_bool, s, 200},
    {"mp_x_ret_long", mp_x_ret_long, x, 100},
    {"mp_x_ret_u32", mp_x_ret_u32, x, (uint64_t)(unsigned)(x * 3) + x},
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
    {"mp_y_triple", mp_y_triple, x, FOLD(x + 100, 202, 303, x)},
    {"mp_y_hidden8", mp_y_hidden8, x, FOLD(fold(o, 8), o[5], o[7], x)},
    {"mp_y_take8", mp_y_take8, x, fold(o, 8) + x}, {"mp_y_take7", mp_y_take7, x, fold(o, 7) + x},
    {"mp_y_pair", mp_y_pair, x, FOLD(x * 3, 6, x)},
    {"mp_y_small", mp_y_small, x, FOLD(0x34, 0x12, x)},
    {"mp_y_wide", mp_y_wide, x, FOLD(x ^ 0xFFFF, 0x9B, x)},
    {"mp_y_ref", mp_y_ref, x, x + 9},
    {"mp_y_slice", mp_y_slice, x, FOLD(x, 2, 3) + x},
    {"mp_y_slice_late", mp_y_slice_late, x,
     FOLD(x + 2, x + 3, x + 4, x + 5, x + 6, 3, x, 2, 3) + x},
    {"mp_y_param_small", mp_y_param_small, x, FOLD(0x56, 0x78, x) + x},
  };
  for (size_t i = 0; i < sizeof outs / sizeof outs[0]; i++) CASE(outs[i].fn) {
    g_x = outs[i].x;
    g_void = tr_sp = 1;
    EQ(outs[i].name, "result", VIA_AS(word1 *, outs[i].fn)(g_x), outs[i].want);
    saved_ok(outs[i].name);
    check(tr_sp != 1, outs[i].name, "the C callee was called", tr_sp, 0);
    if (outs[i].fn == mp_x_void) EQ("mp_x_void", "the argument c_void received", g_void, g_x);
  }
  CASE(mp_z_outer) {
    g_x = x;
    typedef uint64_t (*word2)(uint64_t, uint64_t);
    EQ("mp_z_outer", "result", VIA_AS(word2, mp_z_outer)(x, 0x5555), fold(o, 1) + 2 + x + 0x5555);
    saved_ok("mp_z_outer");
  }
}

int harness_main(void) {
  test_c_calls_millipede();
  test_millipede_calls_c();
  say("abi harness: "); say_num(checks, 10); say(" checks, "); say_num(failures, 10);
  say(" failed\n");
  return failures == 0 ? 0 : 1;
}
