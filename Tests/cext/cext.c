/* The C functions that the program pC of Tests/CExtern.lean calls. */
unsigned long c_add(unsigned long a, unsigned long b) { return a + b; }

unsigned long c_count(const unsigned char *s, unsigned long n, unsigned long c) {
  unsigned long k = 0;
  for (unsigned long i = 0; i < n; i++) k += s[i] == c;
  return k;
}
