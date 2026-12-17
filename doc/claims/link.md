# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes, and each is proved for x86-64, AArch64 and RISC-V 64 Linux.

- `Millipede.Link.Headline.Statement`: for every program whose modules a target compiles one at
  a time with `Millipede.Driver.compileUnit` and links with `Millipede.Link.linkUnits`, the
  machine's run from the loaded executable never gets stuck, keeps the source reactor's trace
  prefixes, and stays within the declared stack and step bounds. Proved for x86-64, AArch64 and
  RISC-V 64 Linux by `Millipede.Link.Compose.x64_headline`, `a64_headline` and `rv64_headline`;
  stays a statement because it is parameterised over targets.
- `Millipede.Link.Pending.CCall.Statement`: a C entry that the target's table makes from a
  function's symbol and signature realises Core's extern call of that function at that signature,
  up to bytes above a narrow result. Proved for x86-64, AArch64 and RISC-V 64 by
  `Millipede.Link.Compose.x64_ccall`, `a64_ccall` and `rv64_ccall`; evaluated by
  `Millipede.Tests.CCallRealises`.
- `Millipede.Link.Headline.CStatement`: the headline for programs that call C functions linked as
  objects or given at fixed addresses through `Linker.LinkOptions.cSymbols`. Proved for x86-64,
  AArch64 and RISC-V 64 Linux by `Millipede.Link.Compose.x64_cheadline`, `a64_cheadline` and
  `rv64_cheadline` via `Compose.link_cheadline`.

The stack and step bounds of a program that calls C trust the bounds declared with `mp extern c`,
which a module's theorems do not yet discharge against its C imports.
