/* Runs the cases of scripts/a64/ExecGen.lean under qemu-aarch64 (or an AArch64 host).

   Each case in the generated assembly saves C's callee-saved registers and stack pointer, loads
   the case's starting general-purpose registers, stack pointer, and NZCV flags, runs the case's
   exact encoded machine bytes, stores all 31 general-purpose registers, sp, and NZCV into
   `a64_out`, and restores C's state. Before each case the scratch region at SCRATCH is filled with
   the same byte pattern the Lean model starts from. After each case the program prints x0..x30,
   sp, NZCV, and the scratch region in the format the model's dump uses. */
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>

#define SCRATCH 0x10000000UL
#define SCRATCH_SIZE 4096

extern void (*a64_cases[])(void);
extern uint64_t a64_case_count;
uint64_t a64_out[33];
uint64_t a64_saved_sp;

int main(void) {
  unsigned char *scratch = mmap((void *)SCRATCH, SCRATCH_SIZE, PROT_READ | PROT_WRITE,
                                MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
  if (scratch != (unsigned char *)SCRATCH) { perror("mmap"); return 1; }
  static char hex[SCRATCH_SIZE * 2 + 1];
  static const char digits[] = "0123456789abcdef";
  for (uint64_t c = 0; c < a64_case_count; c++) {
    for (int i = 0; i < SCRATCH_SIZE; i++) scratch[i] = (unsigned char)((i * 37 + 11) % 256);
    a64_cases[c]();
    printf("case %lu", (unsigned long)c);
    for (int r = 0; r < 32; r++) printf(" %016lx", (unsigned long)a64_out[r]);
    uint64_t nzcv = a64_out[32];
    printf(" %d%d%d%d ",
           (int)((nzcv >> 31) & 1),
           (int)((nzcv >> 30) & 1),
           (int)((nzcv >> 29) & 1),
           (int)((nzcv >> 28) & 1));
    for (int i = 0; i < SCRATCH_SIZE; i++) {
      unsigned char b = scratch[i];
      hex[2 * i] = digits[b >> 4];
      hex[2 * i + 1] = digits[b & 0xf];
    }
    hex[SCRATCH_SIZE * 2] = '\n';
    fwrite(hex, 1, sizeof(hex), stdout);
  }
  return 0;
}
