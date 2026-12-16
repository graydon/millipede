/* Runs generated RV64IM machine-code cases under qemu-riscv64 and prints the final state.

   Each case provides its starting values for x1..x31, an anchor register (rotated across x1..x31
   and initialized to OUT_ADDR), and its exact encoded machine bytes. Before each case the scratch
   region at SCRATCH_ADDR is filled with the same byte pattern the Lean model starts from, and the
   code region at CODE_BASE is remapped so QEMU discards any cached translations. After the case
   runs, the harness prints `case <idx> <x1> ... <x31> <scratch_hex>`. */
typedef unsigned long uint64_t;
typedef unsigned int uint32_t;
typedef unsigned char uint8_t;
typedef unsigned long size_t;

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
  uint64_t anchor;   /* 1..31 */
  uint64_t runnable; /* 1 to execute, 0 if stuck in the Lean model */
  uint64_t nbytes;
  uint64_t regs[31]; /* x1..x31 */
  uint8_t code[];
};

extern const struct CaseDesc *const rv64_cases[];
extern const uint64_t rv64_case_count;

uint64_t rv_saved[16];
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

__asm__(
  "  .text\n"
  "  .globl rv_enter\n"
  "  .type rv_enter, @function\n"
  "rv_enter:\n"
  "  la t0, rv_saved\n"
  "  sd ra, 0(t0)\n"
  "  sd sp, 8(t0)\n"
  "  sd gp, 16(t0)\n"
  "  sd tp, 24(t0)\n"
  "  sd s0, 32(t0)\n"
  "  sd s1, 40(t0)\n"
  "  sd s2, 48(t0)\n"
  "  sd s3, 56(t0)\n"
  "  sd s4, 64(t0)\n"
  "  sd s5, 72(t0)\n"
  "  sd s6, 80(t0)\n"
  "  sd s7, 88(t0)\n"
  "  sd s8, 96(t0)\n"
  "  sd s9, 104(t0)\n"
  "  sd s10, 112(t0)\n"
  "  sd s11, 120(t0)\n"
  "  bnez a1, .Lenter_t1\n"
  "  mv t0, a0\n"
  "  ld x1, 0(t0)\n"
  "  ld x2, 8(t0)\n"
  "  ld x3, 16(t0)\n"
  "  ld x4, 24(t0)\n"
  "  ld x6, 40(t0)\n"
  "  ld x7, 48(t0)\n"
  "  ld x8, 56(t0)\n"
  "  ld x9, 64(t0)\n"
  "  ld x10, 72(t0)\n"
  "  ld x11, 80(t0)\n"
  "  ld x12, 88(t0)\n"
  "  ld x13, 96(t0)\n"
  "  ld x14, 104(t0)\n"
  "  ld x15, 112(t0)\n"
  "  ld x16, 120(t0)\n"
  "  ld x17, 128(t0)\n"
  "  ld x18, 136(t0)\n"
  "  ld x19, 144(t0)\n"
  "  ld x20, 152(t0)\n"
  "  ld x21, 160(t0)\n"
  "  ld x22, 168(t0)\n"
  "  ld x23, 176(t0)\n"
  "  ld x24, 184(t0)\n"
  "  ld x25, 192(t0)\n"
  "  ld x26, 200(t0)\n"
  "  ld x27, 208(t0)\n"
  "  ld x28, 216(t0)\n"
  "  ld x29, 224(t0)\n"
  "  ld x30, 232(t0)\n"
  "  ld x31, 240(t0)\n"
  "  li t0, 0x1FFFFFFC\n"
  "  jalr zero, 0(t0)\n"
  ".Lenter_t1:\n"
  "  mv t1, a0\n"
  "  ld x1, 0(t1)\n"
  "  ld x2, 8(t1)\n"
  "  ld x3, 16(t1)\n"
  "  ld x4, 24(t1)\n"
  "  ld x5, 32(t1)\n"
  "  ld x7, 48(t1)\n"
  "  ld x8, 56(t1)\n"
  "  ld x9, 64(t1)\n"
  "  ld x10, 72(t1)\n"
  "  ld x11, 80(t1)\n"
  "  ld x12, 88(t1)\n"
  "  ld x13, 96(t1)\n"
  "  ld x14, 104(t1)\n"
  "  ld x15, 112(t1)\n"
  "  ld x16, 120(t1)\n"
  "  ld x17, 128(t1)\n"
  "  ld x18, 136(t1)\n"
  "  ld x19, 144(t1)\n"
  "  ld x20, 152(t1)\n"
  "  ld x21, 160(t1)\n"
  "  ld x22, 168(t1)\n"
  "  ld x23, 176(t1)\n"
  "  ld x24, 184(t1)\n"
  "  ld x25, 192(t1)\n"
  "  ld x26, 200(t1)\n"
  "  ld x27, 208(t1)\n"
  "  ld x28, 216(t1)\n"
  "  ld x29, 224(t1)\n"
  "  ld x30, 232(t1)\n"
  "  ld x31, 240(t1)\n"
  "  li t1, 0x1FFFFFFC\n"
  "  jalr zero, 0(t1)\n"
  "\n"
  "  .globl rv_epilogue_t0\n"
  "  .type rv_epilogue_t0, @function\n"
  "rv_epilogue_t0:\n"
  "  li t0, 0x10002000\n"
  "  sd x1, 0(t0)\n"
  "  sd x2, 8(t0)\n"
  "  sd x3, 16(t0)\n"
  "  sd x4, 24(t0)\n"
  "  sd x6, 40(t0)\n"
  "  sd x7, 48(t0)\n"
  "  sd x8, 56(t0)\n"
  "  sd x9, 64(t0)\n"
  "  sd x10, 72(t0)\n"
  "  sd x11, 80(t0)\n"
  "  sd x12, 88(t0)\n"
  "  sd x13, 96(t0)\n"
  "  sd x14, 104(t0)\n"
  "  sd x15, 112(t0)\n"
  "  sd x16, 120(t0)\n"
  "  sd x17, 128(t0)\n"
  "  sd x18, 136(t0)\n"
  "  sd x19, 144(t0)\n"
  "  sd x20, 152(t0)\n"
  "  sd x21, 160(t0)\n"
  "  sd x22, 168(t0)\n"
  "  sd x23, 176(t0)\n"
  "  sd x24, 184(t0)\n"
  "  sd x25, 192(t0)\n"
  "  sd x26, 200(t0)\n"
  "  sd x27, 208(t0)\n"
  "  sd x28, 216(t0)\n"
  "  sd x29, 224(t0)\n"
  "  sd x30, 232(t0)\n"
  "  sd x31, 240(t0)\n"
  "  j .Lrestore\n"
  "\n"
  "  .globl rv_epilogue_t1\n"
  "  .type rv_epilogue_t1, @function\n"
  "rv_epilogue_t1:\n"
  "  li t1, 0x10002000\n"
  "  sd x1, 0(t1)\n"
  "  sd x2, 8(t1)\n"
  "  sd x3, 16(t1)\n"
  "  sd x4, 24(t1)\n"
  "  sd x5, 32(t1)\n"
  "  sd x7, 48(t1)\n"
  "  sd x8, 56(t1)\n"
  "  sd x9, 64(t1)\n"
  "  sd x10, 72(t1)\n"
  "  sd x11, 80(t1)\n"
  "  sd x12, 88(t1)\n"
  "  sd x13, 96(t1)\n"
  "  sd x14, 104(t1)\n"
  "  sd x15, 112(t1)\n"
  "  sd x16, 120(t1)\n"
  "  sd x17, 128(t1)\n"
  "  sd x18, 136(t1)\n"
  "  sd x19, 144(t1)\n"
  "  sd x20, 152(t1)\n"
  "  sd x21, 160(t1)\n"
  "  sd x22, 168(t1)\n"
  "  sd x23, 176(t1)\n"
  "  sd x24, 184(t1)\n"
  "  sd x25, 192(t1)\n"
  "  sd x26, 200(t1)\n"
  "  sd x27, 208(t1)\n"
  "  sd x28, 216(t1)\n"
  "  sd x29, 224(t1)\n"
  "  sd x30, 232(t1)\n"
  "  sd x31, 240(t1)\n"
  ".Lrestore:\n"
  "  la t0, rv_saved\n"
  "  ld ra, 0(t0)\n"
  "  ld sp, 8(t0)\n"
  "  ld gp, 16(t0)\n"
  "  ld tp, 24(t0)\n"
  "  ld s0, 32(t0)\n"
  "  ld s1, 40(t0)\n"
  "  ld s2, 48(t0)\n"
  "  ld s3, 56(t0)\n"
  "  ld s4, 64(t0)\n"
  "  ld s5, 72(t0)\n"
  "  ld s6, 80(t0)\n"
  "  ld s7, 88(t0)\n"
  "  ld s8, 96(t0)\n"
  "  ld s9, 104(t0)\n"
  "  ld s10, 112(t0)\n"
  "  ld s11, 120(t0)\n"
  "  ret\n"
);

extern void rv_enter(const uint64_t *regs, uint64_t use_t1);
extern char rv_epilogue_t0[];
extern char rv_epilogue_t1[];

static uint32_t encode_ld(uint32_t rd, uint32_t rs1, uint32_t imm12) {
  return 0x00003003U | (rd << 7) | (rs1 << 15) | ((imm12 & 0xFFFU) << 20);
}

static uint32_t encode_sd(uint32_t rs2, uint32_t rs1, uint32_t imm12) {
  return 0x00003023U | ((imm12 & 0x1FU) << 7) | (rs1 << 15) | (rs2 << 20) |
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

static void buf_put_dec(uint64_t v) {
  char tmp[24];
  int i = 0;
  do {
    tmp[i++] = (char)('0' + (v % 10));
    v /= 10;
  } while (v);
  while (i > 0) buf_putc(tmp[--i]);
}

static void buf_put_hex64(uint64_t v) {
  static const char hex[] = "0123456789abcdef";
  for (int shift = 60; shift >= 0; shift -= 4) {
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
  volatile uint64_t *rv_out = (volatile uint64_t *)OUT_ADDR;

  for (uint64_t c = 0; c < rv64_case_count; c++) {
    const struct CaseDesc *desc = rv64_cases[c];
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
    *pre = encode_ld(tmp, anchor, 256U);

    uint8_t *code_dst = (uint8_t *)CODE_BASE;
    memcpy(code_dst, desc->code, (size_t)desc->nbytes);

    volatile uint32_t *stub = (volatile uint32_t *)(CODE_BASE + desc->nbytes);
    stub[0] = encode_sd(tmp, anchor, (tmp - 1U) * 8U);
    stub[1] = encode_ld(tmp, anchor, 248U);
    stub[2] = encode_jr(tmp);

    rv_out[31] = (uint64_t)(use_t1 ? (void *)rv_epilogue_t1 : (void *)rv_epilogue_t0);
    rv_out[32] = desc->regs[tmp - 1U];

    rv_enter(desc->regs, use_t1);

    buf_puts("case ");
    buf_put_dec(c);
    for (int r = 0; r < 31; r++) {
      buf_putc(' ');
      buf_put_hex64(rv_out[r]);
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
