/* The C side of scripts/test-examples.sh. `harness NAME` reads one call of the example function
   NAME per line of standard input, as decimal numbers separated by spaces, calls the function
   compiled by Millipede through the C calling convention, and prints its result in decimal. An
   array parameter takes the rest of the line as its first elements and zeros after them, and is
   passed as a pointer. The functions are named by their symbols, which are the Lean names of the
   `mp def`s. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t kind_of(uint64_t c) __asm__("Millipede.Examples.kindOf");
extern uint64_t capped(uint64_t n) __asm__("Millipede.Examples.capped");
extern uint64_t checksum(const uint64_t *a) __asm__("Millipede.Examples.checksum");
extern uint64_t isqrt(uint64_t x) __asm__("Millipede.Examples.isqrt");
extern uint64_t count_above(const uint8_t *buf, uint8_t t)
    __asm__("Millipede.Examples.countAbove");

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: harness NAME < calls\n");
    return 2;
  }
  const char *name = argv[1];
  char line[4096];
  while (fgets(line, sizeof line, stdin)) {
    uint64_t nums[65] = {0};
    int count = 0, used;
    for (char *p = line; count < 65 && sscanf(p, "%" SCNu64 "%n", &nums[count], &used) == 1;
         p += used)
      count++;
    if (count == 0) continue;
    uint64_t words[16];
    uint8_t bytes[64];
    for (int i = 0; i < 16; i++) words[i] = nums[i];
    for (int i = 0; i < 64; i++) bytes[i] = (uint8_t)nums[i + 1];
    uint64_t r;
    if (!strcmp(name, "kindOf")) r = kind_of(nums[0]);
    else if (!strcmp(name, "capped")) r = capped(nums[0]);
    else if (!strcmp(name, "checksum")) r = checksum(words);
    else if (!strcmp(name, "isqrt")) r = isqrt(nums[0]);
    else if (!strcmp(name, "countAbove")) r = count_above(bytes, (uint8_t)nums[0]);
    else {
      fprintf(stderr, "harness: unknown function %s\n", name);
      return 2;
    }
    printf("%llu\n", (unsigned long long)r);
  }
  return 0;
}
