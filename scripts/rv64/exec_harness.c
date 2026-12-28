/* Runs generated RV64IM or RV32IM machine-code cases under qemu-riscv64 / qemu-riscv32 and prints
   the final state. Compile with `-DRV_XLEN=64` (default) or `-DRV_XLEN=32`.

   Each case provides its starting values for x1..x31, an anchor register (rotated across x1..x31
   and initialized to OUT_ADDR), and its exact encoded machine bytes. Before each case the scratch
   region at SCRATCH_ADDR is filled with the same byte pattern the Lean model starts from, and the
   code region at CODE_BASE is remapped so QEMU discards any cached translations. After the case
   runs, the harness prints `case <idx> <x1> ... <x31> <scratch_hex>`. */
#ifndef RV_XLEN
#define RV_XLEN 64
#endif

typedef unsigned long uint64_t;
typedef unsigned int uint32_t;
typedef unsigned char uint8_t;
typedef unsigned long size_t;

#if RV_XLEN == 32
typedef uint32_t rv_word_t;
#define RV_WORD_BYTES 4U
#define RV_HEX_SHIFT 28
#define RV_LOAD_OPCODE 0x00002003U  /* lw */
#define RV_STORE_OPCODE 0x00002023U /* sw */
#else
typedef uint64_t rv_word_t;
#define RV_WORD_BYTES 8U
#define RV_HEX_SHIFT 60
#define RV_LOAD_OPCODE 0x00003003U  /* ld */
#define RV_STORE_OPCODE 0x00003023U /* sd */
#endif

#define SYS_WRITE 64
#define SYS_EXIT 93
#define SYS_MUNMAP 215
#define SYS_MMAP 222

#define PROT_READ 1
#define PROT_WRITE 2
#define PROT_EXEC 4
#define MAP_PRIVATE 0x02
#define MAP_ANONYMOUS 0x20
#define MAP_FIXED 0x10

#define SCRATCH_ADDR 0x10000000UL
#define SCRATCH_SIZE 4096
#define OUT_ADDR 0x10002000UL
#define OUT_SIZE 4096
#define CODE_MAP_ADDR 0x1FFFF000UL
#define CODE_MAP_SIZE 8192
#define CODE_BASE 0x20000000UL

struct CaseDesc {
  rv_word_t anchor;   /* 1..31 */
  rv_word_t runnable; /* 1 to execute, 0 if stuck in the Lean model */
  rv_word_t nbytes;
  rv_word_t regs[31]; /* x1..x31 */
  uint8_t code[];
};

extern const struct CaseDesc *const rv_cases[];
extern const rv_word_t rv_case_count;

rv_word_t rv_saved[16];
static char out_buf[16384];
static size_t out_len;

static long sys6(long n, long a0, long a1, long a2, long a3, long a4, long a5) {
  register long a7 __asm__("a7") = n;
  register long r0 __asm__("a0") = a0;
  register long r1 __asm__("a1") = a1;
  register long r2 __asm__("a2") = a2;
  register long r3 __asm__("a3") = a3;
  register long r4 __asm__("a4") = a4;
  register long r5 __asm__("a5") = a5;
  __asm__ volatile("ecall"
                   : "+r"(r0)
                   : "r"(a7), "r"(r1), "r"(r2), "r"(r3), "r"(r4), "r"(r5)
                   : "memory");
  return r0;
}

__asm__(
  "  .text\n"
  "  .globl _start\n"
  "_start:\n"
  "  mv s0, zero\n"
  "  call main\n"
  "  li a7, 93\n"
  "  ecall\n"
);

void *memcpy(void *d, const void *s, size_t n) {
  uint8_t *a = d;
  const uint8_t *b = s;
  while (n--) *a++ = *b++;
  return d;
}

void *memset(void *d, int c, size_t n) {
  uint8_t *a = d;
  while (n--) *a++ = (uint8_t)c;
  return d;
}

#if RV_XLEN == 32
__asm__(
  "  .macro rv_ld r, idx, base\n"
  "  lw \\r, (\\idx * 4)(\\base)\n"
  "  .endm\n"
  "  .macro rv_sd r, idx, base\n"
  "  sw \\r, (\\idx * 4)(\\base)\n"
  "  .endm\n"
);
#else
__asm__(
  "  .macro rv_ld r, idx, base\n"
  "  ld \\r, (\\idx * 8)(\\base)\n"
  "  .endm\n"
  "  .macro rv_sd r, idx, base\n"
  "  sd \\r, (\\idx * 8)(\\base)\n"
  "  .endm\n"
);
#endif

__asm__(
  "  .text\n"
  "  .globl rv_enter\n"
  "  .type rv_enter, @function\n"
  "rv_enter:\n"
  "  la t0, rv_saved\n"
  "  rv_sd ra, 0, t0\n"
  "  rv_sd sp, 1, t0\n"
  "  rv_sd gp, 2, t0\n"
  "  rv_sd tp, 3, t0\n"
  "  rv_sd s0, 4, t0\n"
  "  rv_sd s1, 5, t0\n"
  "  rv_sd s2, 6, t0\n"
  "  rv_sd s3, 7, t0\n"
  "  rv_sd s4, 8, t0\n"
  "  rv_sd s5, 9, t0\n"
  "  rv_sd s6, 10, t0\n"
  "  rv_sd s7, 11, t0\n"
  "  rv_sd s8, 12, t0\n"
  "  rv_sd s9, 13, t0\n"
  "  rv_sd s10, 14, t0\n"
  "  rv_sd s11, 15, t0\n"
  "  bnez a1, .Lenter_t1\n"
  "  mv t0, a0\n"
  "  rv_ld x1, 0, t0\n"
  "  rv_ld x2, 1, t0\n"
  "  rv_ld x3, 2, t0\n"
  "  rv_ld x4, 3, t0\n"
  "  rv_ld x6, 5, t0\n"
  "  rv_ld x7, 6, t0\n"
  "  rv_ld x8, 7, t0\n"
  "  rv_ld x9, 8, t0\n"
  "  rv_ld x10, 9, t0\n"
  "  rv_ld x11, 10, t0\n"
  "  rv_ld x12, 11, t0\n"
  "  rv_ld x13, 12, t0\n"
  "  rv_ld x14, 13, t0\n"
  "  rv_ld x15, 14, t0\n"
  "  rv_ld x16, 15, t0\n"
  "  rv_ld x17, 16, t0\n"
  "  rv_ld x18, 17, t0\n"
  "  rv_ld x19, 18, t0\n"
  "  rv_ld x20, 19, t0\n"
  "  rv_ld x21, 20, t0\n"
  "  rv_ld x22, 21, t0\n"
  "  rv_ld x23, 22, t0\n"
  "  rv_ld x24, 23, t0\n"
  "  rv_ld x25, 24, t0\n"
  "  rv_ld x26, 25, t0\n"
  "  rv_ld x27, 26, t0\n"
  "  rv_ld x28, 27, t0\n"
  "  rv_ld x29, 28, t0\n"
  "  rv_ld x30, 29, t0\n"
  "  rv_ld x31, 30, t0\n"
  "  li t0, 0x1FFFFFFC\n"
  "  jalr zero, 0(t0)\n"
  ".Lenter_t1:\n"
  "  mv t1, a0\n"
  "  rv_ld x1, 0, t1\n"
  "  rv_ld x2, 1, t1\n"
  "  rv_ld x3, 2, t1\n"
  "  rv_ld x4, 3, t1\n"
  "  rv_ld x5, 4, t1\n"
  "  rv_ld x7, 6, t1\n"
  "  rv_ld x8, 7, t1\n"
  "  rv_ld x9, 8, t1\n"
  "  rv_ld x10, 9, t1\n"
  "  rv_ld x11, 10, t1\n"
  "  rv_ld x12, 11, t1\n"
  "  rv_ld x13, 12, t1\n"
  "  rv_ld x14, 13, t1\n"
  "  rv_ld x15, 14, t1\n"
  "  rv_ld x16, 15, t1\n"
  "  rv_ld x17, 16, t1\n"
  "  rv_ld x18, 17, t1\n"
  "  rv_ld x19, 18, t1\n"
  "  rv_ld x20, 19, t1\n"
  "  rv_ld x21, 20, t1\n"
  "  rv_ld x22, 21, t1\n"
  "  rv_ld x23, 22, t1\n"
  "  rv_ld x24, 23, t1\n"
  "  rv_ld x25, 24, t1\n"
  "  rv_ld x26, 25, t1\n"
  "  rv_ld x27, 26, t1\n"
  "  rv_ld x28, 27, t1\n"
  "  rv_ld x29, 28, t1\n"
  "  rv_ld x30, 29, t1\n"
  "  rv_ld x31, 30, t1\n"
  "  li t1, 0x1FFFFFFC\n"
  "  jalr zero, 0(t1)\n"
  "\n"
  "  .globl rv_epilogue_t0\n"
  "  .type rv_epilogue_t0, @function\n"
  "rv_epilogue_t0:\n"
  "  li t0, 0x10002000\n"
  "  rv_sd x1, 0, t0\n"
  "  rv_sd x2, 1, t0\n"
  "  rv_sd x3, 2, t0\n"
  "  rv_sd x4, 3, t0\n"
  "  rv_sd x6, 5, t0\n"
  "  rv_sd x7, 6, t0\n"
  "  rv_sd x8, 7, t0\n"
  "  rv_sd x9, 8, t0\n"
  "  rv_sd x10, 9, t0\n"
  "  rv_sd x11, 10, t0\n"
  "  rv_sd x12, 11, t0\n"
  "  rv_sd x13, 12, t0\n"
  "  rv_sd x14, 13, t0\n"
  "  rv_sd x15, 14, t0\n"
  "  rv_sd x16, 15, t0\n"
  "  rv_sd x17, 16, t0\n"
  "  rv_sd x18, 17, t0\n"
  "  rv_sd x19, 18, t0\n"
  "  rv_sd x20, 19, t0\n"
  "  rv_sd x21, 20, t0\n"
  "  rv_sd x22, 21, t0\n"
  "  rv_sd x23, 22, t0\n"
  "  rv_sd x24, 23, t0\n"
  "  rv_sd x25, 24, t0\n"
  "  rv_sd x26, 25, t0\n"
  "  rv_sd x27, 26, t0\n"
  "  rv_sd x28, 27, t0\n"
  "  rv_sd x29, 28, t0\n"
  "  rv_sd x30, 29, t0\n"
  "  rv_sd x31, 30, t0\n"
  "  j .Lrestore\n"
  "\n"
  "  .globl rv_epilogue_t1\n"
  "  .type rv_epilogue_t1, @function\n"
  "rv_epilogue_t1:\n"
  "  li t1, 0x10002000\n"
  "  rv_sd x1, 0, t1\n"
  "  rv_sd x2, 1, t1\n"
  "  rv_sd x3, 2, t1\n"
  "  rv_sd x4, 3, t1\n"
  "  rv_sd x5, 4, t1\n"
  "  rv_sd x7, 6, t1\n"
  "  rv_sd x8, 7, t1\n"
  "  rv_sd x9, 8, t1\n"
  "  rv_sd x10, 9, t1\n"
  "  rv_sd x11, 10, t1\n"
  "  rv_sd x12, 11, t1\n"
  "  rv_sd x13, 12, t1\n"
  "  rv_sd x14, 13, t1\n"
  "  rv_sd x15, 14, t1\n"
  "  rv_sd x16, 15, t1\n"
  "  rv_sd x17, 16, t1\n"
  "  rv_sd x18, 17, t1\n"
  "  rv_sd x19, 18, t1\n"
  "  rv_sd x20, 19, t1\n"
  "  rv_sd x21, 20, t1\n"
  "  rv_sd x22, 21, t1\n"
  "  rv_sd x23, 22, t1\n"
  "  rv_sd x24, 23, t1\n"
  "  rv_sd x25, 24, t1\n"
  "  rv_sd x26, 25, t1\n"
  "  rv_sd x27, 26, t1\n"
  "  rv_sd x28, 27, t1\n"
  "  rv_sd x29, 28, t1\n"
  "  rv_sd x30, 29, t1\n"
  "  rv_sd x31, 30, t1\n"
  ".Lrestore:\n"
  "  la t0, rv_saved\n"
  "  rv_ld ra, 0, t0\n"
  "  rv_ld sp, 1, t0\n"
  "  rv_ld gp, 2, t0\n"
  "  rv_ld tp, 3, t0\n"
  "  rv_ld s0, 4, t0\n"
  "  rv_ld s1, 5, t0\n"
  "  rv_ld s2, 6, t0\n"
  "  rv_ld s3, 7, t0\n"
  "  rv_ld s4, 8, t0\n"
  "  rv_ld s5, 9, t0\n"
  "  rv_ld s6, 10, t0\n"
  "  rv_ld s7, 11, t0\n"
  "  rv_ld s8, 12, t0\n"
  "  rv_ld s9, 13, t0\n"
  "  rv_ld s10, 14, t0\n"
  "  rv_ld s11, 15, t0\n"
  "  ret\n"
);

extern void rv_enter(const rv_word_t *regs, rv_word_t use_t1);
extern char rv_epilogue_t0[];
extern char rv_epilogue_t1[];

static uint32_t encode_ld_word(uint32_t rd, uint32_t rs1, uint32_t imm12) {
  return RV_LOAD_OPCODE | (rd << 7) | (rs1 << 15) | ((imm12 & 0xFFFU) << 20);
}

static uint32_t encode_sd_word(uint32_t rs2, uint32_t rs1, uint32_t imm12) {
  return RV_STORE_OPCODE | ((imm12 & 0x1FU) << 7) | (rs1 << 15) | (rs2 << 20) |
         (((imm12 >> 5) & 0x7FU) << 25);
}

static uint32_t encode_jr(uint32_t rs1) {
  return 0x00000067U | (rs1 << 15);
}

static void buf_flush(void) {
  size_t off = 0;
  while (off < out_len) {
    long written = sys6(SYS_WRITE, 1, (long)(out_buf + off), (long)(out_len - off), 0, 0, 0);
    if (written <= 0) break;
    off += (size_t)written;
  }
  out_len = 0;
}

static void buf_putc(char c) {
  if (out_len >= sizeof(out_buf)) buf_flush();
  out_buf[out_len++] = c;
}

static void buf_puts(const char *s) {
  while (*s) buf_putc(*s++);
}

static void buf_put_dec(rv_word_t v) {
  char tmp[24];
  int i = 0;
  do {
    tmp[i++] = (char)('0' + (v % 10));
    v /= 10;
  } while (v);
  while (i > 0) buf_putc(tmp[--i]);
}

static void buf_put_hex_word(rv_word_t v) {
  static const char hex[] = "0123456789abcdef";
  for (int shift = RV_HEX_SHIFT; shift >= 0; shift -= 4) {
    buf_putc(hex[(v >> shift) & 0xFU]);
  }
}

static void buf_put_hex8(uint8_t v) {
  static const char hex[] = "0123456789abcdef";
  buf_putc(hex[(v >> 4) & 0xFU]);
  buf_putc(hex[v & 0xFU]);
}

static void die(const char *msg) {
  out_len = 0;
  buf_puts("exec_harness: ");
  buf_puts(msg);
  buf_putc('\n');
  buf_flush();
}

int main(void) {
  long scratch_res = sys6(SYS_MMAP, (long)SCRATCH_ADDR, SCRATCH_SIZE, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
  if (scratch_res != (long)SCRATCH_ADDR) {
    die("mmap scratch failed");
    return 1;
  }
  long out_res = sys6(SYS_MMAP, (long)OUT_ADDR, OUT_SIZE, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
  if (out_res != (long)OUT_ADDR) {
    die("mmap out page failed");
    return 1;
  }
  uint8_t *scratch = (uint8_t *)SCRATCH_ADDR;
  volatile rv_word_t *rv_out = (volatile rv_word_t *)OUT_ADDR;

  for (rv_word_t c = 0; c < rv_case_count; c++) {
    const struct CaseDesc *desc = rv_cases[c];
    if (!desc->runnable) {
      buf_puts("case ");
      buf_put_dec(c);
      buf_puts(" stuck\n");
      buf_flush();
      continue;
    }
    if (desc->anchor < 1 || desc->anchor > 31 || desc->nbytes > 4000 || (desc->nbytes % 4) != 0) {
      die("invalid case descriptor");
      return 1;
    }
    for (int i = 0; i < SCRATCH_SIZE; i++) {
      scratch[i] = (uint8_t)((i * 37 + 11) % 256);
    }
    sys6(SYS_MUNMAP, (long)CODE_MAP_ADDR, CODE_MAP_SIZE, 0, 0, 0, 0);
    long code_res = sys6(SYS_MMAP, (long)CODE_MAP_ADDR, CODE_MAP_SIZE,
                         PROT_READ | PROT_WRITE | PROT_EXEC,
                         MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    if (code_res != (long)CODE_MAP_ADDR) {
      die("mmap code region failed");
      return 1;
    }

    uint32_t anchor = (uint32_t)desc->anchor;
    uint32_t use_t1 = (anchor == 5U) ? 1U : 0U;
    uint32_t tmp = use_t1 ? 6U : 5U;

    volatile uint32_t *pre = (volatile uint32_t *)(CODE_BASE - 4);
    *pre = encode_ld_word(tmp, anchor, 32U * RV_WORD_BYTES);

    uint8_t *code_dst = (uint8_t *)CODE_BASE;
    memcpy(code_dst, desc->code, (size_t)desc->nbytes);

    volatile uint32_t *stub = (volatile uint32_t *)(CODE_BASE + desc->nbytes);
    stub[0] = encode_sd_word(tmp, anchor, (tmp - 1U) * RV_WORD_BYTES);
    stub[1] = encode_ld_word(tmp, anchor, 31U * RV_WORD_BYTES);
    stub[2] = encode_jr(tmp);

    rv_out[31] = (rv_word_t)(use_t1 ? (void *)rv_epilogue_t1 : (void *)rv_epilogue_t0);
    rv_out[32] = desc->regs[tmp - 1U];

    rv_enter(desc->regs, use_t1);

    buf_puts("case ");
    buf_put_dec(c);
    for (int r = 0; r < 31; r++) {
      buf_putc(' ');
      buf_put_hex_word(rv_out[r]);
    }
    buf_putc(' ');
    for (int i = 0; i < SCRATCH_SIZE; i++) {
      buf_put_hex8(scratch[i]);
    }
    buf_putc('\n');
    buf_flush();
  }
  return 0;
}
