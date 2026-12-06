/* Runs the cases of scripts/x64/exec_test.py on the processor this program runs on.

   Each case is a function in the generated assembly that saves the host's registers, loads the
   case's registers, runs the case's bytes, stores every register and the flags in `x64_out`, and
   returns. Before each case the scratch region is filled with the same pattern the Lean model
   starts from. After each case the program prints the registers, the flags and the scratch
   region in the format the model's dump uses. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

#define SCRATCH 0x10000000UL
#define SCRATCH_SIZE 4096

extern void (*x64_cases[])(void);
extern uint64_t x64_case_count;
uint64_t x64_out[17];
uint64_t x64_saved_rsp;

int main(void) {
  unsigned char *scratch = mmap((void *)SCRATCH, SCRATCH_SIZE, PROT_READ | PROT_WRITE,
                                MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
  if (scratch != (unsigned char *)SCRATCH) { perror("mmap"); return 1; }
  for (uint64_t c = 0; c < x64_case_count; c++) {
    for (int i = 0; i < SCRATCH_SIZE; i++) scratch[i] = (unsigned char)((i * 37 + 11) % 256);
    x64_cases[c]();
    printf("case %lu", (unsigned long)c);
    for (int r = 0; r < 16; r++) printf(" %016lx", (unsigned long)x64_out[r]);
    uint64_t flags = x64_out[16];
    printf(" %d%d%d%d ", (int)((flags >> 6) & 1), (int)(flags & 1), (int)((flags >> 7) & 1),
           (int)((flags >> 11) & 1));
    for (int i = 0; i < SCRATCH_SIZE; i++) printf("%02x", scratch[i]);
    printf("\n");
  }
  return 0;
}
