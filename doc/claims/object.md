# Open claims of the object writer, linker and loader

The object writer, linker and loader have one open claim, about the runtime that every program
built for x86-64 Windows carries.

- `Millipede.X64.RuntimeCall.Statement`: called under the System V convention at its entry, with
  its code patched for its placement in executable memory and its calls reaching the thunks of
  kernel32's functions, the runtime's function of a system call (`__mp_read`, `__mp_write` or
  `__mp_exit`) runs on the Windows model to the event of that system call and then either ends
  the process or returns to its caller with the result in `rax` when it fits 32 bits, `rsp` 8
  higher and `rbp`, `rbx` and `r12` to `r15` as they were. Blocked by a proof that runs the
  runtime's instructions on `X64.windowsStep`, which no one has written. Its evidence is
  `Millipede/Tests/Pe.lean`, which runs `__mp_write` from one entry state to its return, and the
  end-to-end programs, which run on the model and under wine with the events of their source.
