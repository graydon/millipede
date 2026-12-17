# Open claims of the object writer, linker and loader

The object writer, linker and loader have zero open claims.

- `Millipede.X64.RuntimeCall.Statement` is discharged by `Millipede.X64.runtimeCall_holds` in
  `Millipede/Target/X64/WindowsProofs.lean`, using only the three standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`): called under the System V convention at its
  entry with the `RuntimeCall.Entered` preconditions (its code patched for its placement in
  executable memory and its calls reaching the thunks of kernel32's functions), the runtime's
  function of a system call (`__mp_read`, `__mp_write` or `__mp_exit`) runs on `X64.windowsStep`
  to the event of that system call and then either ends the process or returns to its caller with
  the result in `rax` when it fits 32 bits, `rsp` 8 higher and `rbp`, `rbx` and `r12` to `r15` as
  they were. Its test evidence includes `Millipede/Tests/Pe.lean` and the end-to-end programs.
