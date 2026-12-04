/* The C function that the program pRef of Tests/RefExport.lean calls. It calls the module's
   exports bump, which takes a `&mut UInt64`, peek, which takes a `&Pair`, sum2, which takes a
   slice of words and its length, with the addresses of its own locals, triple, which returns three
   words through a result pointer, and second, which takes the address of a copy of a pair. It
   returns the bumped word plus what peek and sum2 read, the last word of triple's result and what
   second reads: 15 + 16 + (3 + 2 * 4) + 3 + 7 = 52 for x = 10. */
struct pair { unsigned long a, b; };
struct tri { unsigned long a, b, c; };

void mpc_Millipede_Tests_RefExport_bump(unsigned long *x);
unsigned long mpc_Millipede_Tests_RefExport_peek(const struct pair *p);
unsigned long mpc_Millipede_Tests_RefExport_sum2(const unsigned long *s, unsigned long len);
struct tri mpc_Millipede_Tests_RefExport_triple(unsigned long x);
unsigned long mpc_Millipede_Tests_RefExport_second(struct pair *copy);

unsigned long c_refs(unsigned long x) {
  unsigned long v = x;
  mpc_Millipede_Tests_RefExport_bump(&v);
  struct pair p = { v, 0 };
  unsigned long a[2] = { 3, 4 };
  struct tri t = mpc_Millipede_Tests_RefExport_triple(3);
  struct pair q = { 1, 7 };
  return v + mpc_Millipede_Tests_RefExport_peek(&p) + mpc_Millipede_Tests_RefExport_sum2(a, 2) +
    t.c + mpc_Millipede_Tests_RefExport_second(&q);
}
