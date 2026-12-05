/* The C functions that the program pC of Tests/CInterop.lean calls. */

/* Twice the first argument plus the second, plus rsp modulo 16 after the return address is
   popped, which the C ABI makes 0, so a caller whose call is misaligned gets a wrong sum. c_add is
   a leaf, so rsp at the asm is rsp at entry. SEED swaps the parameters, which the program's exit
   status must show. */
#ifdef SEED
unsigned long c_add(unsigned long b, unsigned long a)
#else
unsigned long c_add(unsigned long a, unsigned long b)
#endif
{
  unsigned long sp;
  __asm__("lea 8(%%rsp), %0" : "=r"(sp));
  return 2 * a + b + sp % 16;
}

/* Two words, which the System V ABI returns in rax and rdx. */
struct pair { unsigned long lo, hi; };

struct pair c_pair(unsigned long a) { struct pair p = { a + a, a }; return p; }

unsigned long c_count(const unsigned char *s, unsigned long n, unsigned long c) {
  unsigned long k = 0;
  for (unsigned long i = 0; i < n; i++) k += s[i] == c;
  return k;
}
