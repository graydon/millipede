# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. `Millipede.Link.Compose.x64_headline` proves the headline theorem for x86-64 Linux from
`Millipede.Link.PassClaims`, which bundles `Millipede.Lower.Statement`,
`Millipede.Inline.Statement` and the last three claims below.

- `Millipede.Link.Headline.Statement`: for every program whose modules a target compiles one at
  a time with `Millipede.Driver.compileUnit`, as `Millipede.Link.Separate` says, and whose units
  it links with `Millipede.Link.linkUnits`, the machine's run from the loaded executable never
  gets stuck, has the source reactor's trace prefixes and keeps the stack and step bounds. It
  assumes of the source only `Millipede.Link.SourceObligations`: each function of each module
  realises its spec against the specs of the functions its body calls, each an import or an
  earlier function of its module, and `init` and `step` keep an invariant of the root. Of the
  loader it assumes that the stack lies above the first page and below `2^47`.
  `Millipede.Link.SourceObligations.safe` proves from these, by the fold over modules of
  `Millipede.Link.Sources`, that the source reactor never gets stuck. Blocked by the claims
  below, from which `Millipede.Link.Compose.x64_headline` proves it for x86-64 Linux.
- `Millipede.Link.Pending.Cost.Statement`: the code of a function, which realises its symbol's
  canonical meaning when the symbols its code calls realise theirs within their declared costs,
  does so within the instructions its own declaration bounds a call by, when that bound is a
  number. The declaration is `Millipede.Core.Fn.costBound` of the function after the inliner,
  with each callee's declared cost in place of its name, and the build checks that the code is
  no longer than the cost model allows for one pass over the body. Blocked by a proof that the
  selected code of each Core construct takes at most the model's instructions, which no claim of
  the passes states. The step bound is checked on `countdown`, `bumper` and `multi` by the runs
  of the machine model in `Millipede/Tests/E2EPrograms.lean`.
- `Millipede.Link.Pending.Typed.Statement`: the source meaning of each exported function gives
  only results a call can write as its outcome, as `Millipede.Link.MeaningRepresentable` says:
  final values whose encodings are as long as the spans of their parameters, a result that
  encodes, at the hidden buffer's size when it goes through one, and `()` for a result that takes
  no word. Blocked by a proof that evaluation keeps the types the checks give a body, so that a
  checked function given values of its parameter types gives back values of its result type and
  slices of their lengths.
- `Millipede.Link.Pending.Built.Statement`: for every run the headline is about on x86-64 Linux,
  the build and the loader give what `Millipede.Link.ProgramBuilt` lists. For each module, in link
  order, each function compiled as `Millipede.Link.FnBuild` says: lowered and compiled from the
  inliner's output, its patched bytes placed at its symbol's address, its calls made at their
  callees' signatures, calling no C function, its data block aligned in its frame, its stack and
  cost those of its declaration, and each import a function of an earlier module. For the
  reactor, its code assembled and patched at the entry, and the stacks and costs of `init` and
  `step` within the stack region and the program's bounds. Blocked by four proofs. The first
  places the bytes: the patched bytes of each function lie in the loaded memory where
  `Millipede.Linker.link_relocation` and `Millipede.Loader.load_executableBytes` put them. The
  second reads the stages of `Millipede.Driver.compileUnit` and `Millipede.Link.linkUnits` for
  each function and each declaration. The third shows that the inliner's output passes the checks
  and that the meaning of a function's symbol is its body's in the environment of the whole
  program, which needs the symbols of the program's functions to be distinct. The fourth rules
  out a call of C, which `Millipede.Lower.Statement` needs the canonical environment to answer,
  and the agreement of each system call with the model, which `Millipede.Lower.SyscallAgrees`
  states and no check enforces. `Millipede/Tests/NonVacuous.lean` checks the data of the
  reactor's code on `countdown`, `bumper` and `multi`, and the premises of
  `Millipede.Link.core_realises`, which `Millipede.Link.FnBuild` supplies, at a call of
  `countdown_step`.
