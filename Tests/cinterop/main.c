/* A C program that calls the exports of modules A and lib of Tests/CInterop.lean through their C
   names: mix takes a word and gives 3 x + 7, sum2 takes a slice as its address and length and gives
   its first element plus twice its second, and bump adds 5 to the word its `&mut` parameter refers
   to. It exits with 22 + 11 + 15 = 48. SEED passes the slice's length before its address, which the
   exit status must show. */
unsigned long mpc_Millipede_Tests_Sep_A_mix(unsigned long x);
#ifdef SEED
unsigned long mpc_Millipede_Tests_Sep_A_sum2(unsigned long len, const unsigned long *s);
#define SUM2(s, n) mpc_Millipede_Tests_Sep_A_sum2(n, s)
#else
unsigned long mpc_Millipede_Tests_Sep_A_sum2(const unsigned long *s, unsigned long len);
#define SUM2(s, n) mpc_Millipede_Tests_Sep_A_sum2(s, n)
#endif
void mpc_Millipede_Tests_RefExport_bump(unsigned long *x);

int main(void) {
  unsigned long a[4] = { 3, 4, 100, 100 };
  unsigned long v = 10;
  mpc_Millipede_Tests_RefExport_bump(&v);
  return (int)(mpc_Millipede_Tests_Sep_A_mix(5) + SUM2(a, 2) + v);
}
