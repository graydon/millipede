/* The C function that the program pRef of Tests/RefExport.lean calls. It calls the module's
   exports bump, which takes a `&mut UInt64`, peek, which takes a `&Pair`, and sum2, which takes a
   slice of four words and its length, with the addresses of its own locals, and returns the bumped
   word plus what peek and sum2 read: 15 + 16 + (3 + 2 * 4) = 42 for x = 10. */
struct pair { unsigned long a, b; };

void mpc_Millipede_Tests_RefExport_bump(unsigned long *x);
unsigned long mpc_Millipede_Tests_RefExport_peek(const struct pair *p);
unsigned long mpc_Millipede_Tests_RefExport_sum2(const unsigned long *s, unsigned long len);

unsigned long c_refs(unsigned long x) {
  unsigned long v = x;
  mpc_Millipede_Tests_RefExport_bump(&v);
  struct pair p = { v, 0 };
  unsigned long a[4] = { 3, 4, 0, 0 };
  return v + mpc_Millipede_Tests_RefExport_peek(&p) + mpc_Millipede_Tests_RefExport_sum2(a, 2);
}
