/* exit_answer for the ELF test, compiled by gcc and linked by Millipede's linker before the
   sample object start.o, whose _start calls it. It exits with value + two, which is 42. */
long value = 40;
static const long two = 2;

void exit_answer(void) {
  long code = value + *(volatile const long *)&two;
  __asm__ volatile("syscall" : : "a"(60L), "D"(code));
  __builtin_unreachable();
}
