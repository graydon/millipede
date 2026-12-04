/* The C function that the program pFp of Tests/FramePtr.lean calls at the end of its chain of
   calls. It walks the frame-pointer chain from its own frame: each record is the caller's rbp
   followed by the return address, a caller's record lies above its callee's, and the chain ends
   at the zero that main saved, which the kernel left in rbp. With every frame linked the walk
   finds four records, its own, fpLeaf's, fpMid's and main's, and it returns x + 4. Otherwise it
   ends the process with status 100 plus the records found. */
unsigned long fp_probe(unsigned long x) {
  unsigned long *fp = __builtin_frame_address(0);
  unsigned long n = 0;
  while (fp && n < 64) {
    unsigned long *up = (unsigned long *)fp[0];
    if (up && up <= fp) break;
    n++;
    fp = up;
  }
  if (n != 4) {
    long code = 100 + n;
    __asm__ volatile("syscall" : : "a"(231), "D"(code) : "rcx", "r11", "memory");
    __builtin_unreachable();
  }
  return x + n;
}
