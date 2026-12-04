/* The C function that the program of Tests/Gen/Main.lean calls. It calls the instances `addN` at 3
   and `twiceN` at 2 of the generic functions of Tests/Gen/Lib.lean by their C names, in which the
   `$` of an instance's name is an underscore, and returns 13 + 14 = 27 for x = 10. */
unsigned long mpc_Millipede_Tests_Gen_Lib_addN_3(unsigned long x);
unsigned long mpc_Millipede_Tests_Gen_Lib_twiceN_2(unsigned long x);

unsigned long c_gen(unsigned long x) {
  return mpc_Millipede_Tests_Gen_Lib_addN_3(x) + mpc_Millipede_Tests_Gen_Lib_twiceN_2(x);
}
