/* The C functions that the program pC of Tests/CExtern.lean calls. */
unsigned long c_add(unsigned long a, unsigned long b) { return a + b; }

/* Two words, which the System V ABI returns in rax and rdx. */
struct pair { unsigned long lo, hi; };

struct pair c_pair(unsigned long a) { struct pair p = { a + a, a }; return p; }

unsigned long c_count(const unsigned char *s, unsigned long n, unsigned long c) {
  unsigned long k = 0;
  for (unsigned long i = 0; i < n; i++) k += s[i] == c;
  return k;
}
