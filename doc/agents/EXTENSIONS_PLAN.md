# Plan for the extensions round

This plan joins three sources: the six mechanisms at the end of `LANGUAGE_EXTENSIONS.md`, the
shortlist at the end of `PROOF_SHAPED_TYPES.md`, and the work that `NEXT.md` lists. Each item
names its agent, the files it owns and what it depends on. The triage records why an item is
built, deferred or cut, judged by whether it serves large programs such as network servers,
codecs, cryptography, emulators, language implementations, version control and kernels, rather
than toy ones.

## Triage

Four of the six mechanisms are built: type indices, proposition fields, effect sets and tokens, and
place aliases at their first two levels. Trace contracts are built except extern contracts and the
trace invariant of `mp program`.

Built in this round, in rough order of value at scale:

- Generic containers (`Vec`, `Ring`, `SortedVec`, `Map`), because every program without a heap
  needs them, and they need two enablers first: generic structures (a `Vec T n` whose fields
  depend on `T` and `n`) and generic functions calling generic functions. Without the second, no
  generic library can grow past one layer, which is a hard limit on large programs.
- Write cursors with sticky failure, because every server and codec writes output buffers.
- Byte-order fields, flag sets, bitfield layouts and `mp table`, because protocols, file systems,
  emulators and kernels are full of them and bit arithmetic is where proof automation is weakest.
- Extern contracts and a trace invariant for `mp program`, with a monitor library, because no
  server is verifiable end to end without them. This replaces session types: a local protocol is
  a trace automaton the monitor checks, which is what a single participant needs.
- Relation-preserving places, with monotone counters, budgets, write-once cells, frozen fields and
  transition fields, because cross-step facts are what a long-running server's invariant is
  mostly made of.
- Failure atomicity and event budgets, because each is small and each removes a whole class of
  proof or attack.
- A label checker aimed first at constant-time code with a two-point lattice, because cryptography
  libraries need it and the checker is cheap. Its noninterference theorem is stated as an open
  claim, not proved in this round.

Deferred or cut:

- Generators are deferred. Index loops over containers with accessors cover iteration, and the
  proof of a generator is the hardest item of either document. They come back if the container
  examples show iteration is a real burden.
- Derived serialisation of Core's own layout is cut. Real formats are not Millipede's in-memory
  layout, with its padding and eight-byte `usize`, and byte-order fields, bitfields and cursors
  are what format code uses. A format-description language can grow from bitfield layouts later.
- Multiparty session types, with global types and projection, are cut in favour of the monitor.
  S1 later built the two-party case on monitors: a global monitor projected to each end, with a
  coupling theorem.
- Index-linked lists, scoped acquisition and a bit-level cursor for compression are candidates for
  the last phase, if capacity remains. Range types, fixed point and register blocks are left out.

## Results for the owner

Each line gives the lead's verdict and what the agent judged, briefly.

The round closed on 2026-12-14 with every agent merged and its worktree removed. The library is
79,561 lines, under the budget of 100,000, and examples and tests are outside it. A clean build
takes about 590 seconds, over the five-minute budget, for the two reasons E5's line names. Two
guard files, `scripts/lib/meta-files.txt` and `scripts/lib/lakefile-roots.pl`, are no longer read
by any script, and whether to delete them is the owner's call.

- OF, CP, BX, BX2, SR, LICM and Unroll, the Lin optimiser passes: keep. Seven passes run over
  `Lin` in `Backend/Pipeline/`, five checked by validators with soundness proofs and two proved
  directly: target-width constant folding, constant-bound unrolling (`maxTripCount = 16`,
  `maxTotalGrowth = 1024`), copy propagation with allocator move hints, dead-store elimination,
  loop-invariant code motion, and either `fuseIndexPass` on x86-64 and AArch64 or loop strength
  reduction on RISC-V. `kindOf` and `capped` halved their runtime under unrolling, and `Licm*`
  and `Unroll*` were compressed to 3,055 code lines elaborating in 16 s total.
- SL2, public slice lengths over Core: keep, at 175 lines fewer. Every slice has a public length
  over Core via `TypeSound.fn_typed`, so `Blake2s`, `Hkdf` and `Wg*` now take slices directly.
- PM and AutoInline, private by default and intra-module inlining: keep. Unadorned `mp def`
  defaults to private, `mp.privateByDefault` is gone, two-layer lint forbids blanket
  `public section` in modules declaring `mp def`, and small concrete private functions up to 32
  Core nodes inline within their module without leaking bodies into `.olean` interfaces.
- RV64 C-ABI, 32-bit sign extension: keep. `Flat.Stmt.call` and `Lin.Instr.call` carry `cCall`,
  lowering sign-extends 32-bit scalar C arguments and returns on RISC-V, and `test-abi.sh` passes
  all 78 cases with 1,653 checks and 14 of 14 seeded bugs caught.
- Gaps A and Gaps B, language gaps from the idiom cleanup: keep. Constant folding before Core,
  checked operations on constants, `Nat` scalar conversions, `Char` constants, `&⟨…⟩` places,
  slicing static array fields, `Data.Fits` on `Result` and pairs with `mp_split_admits`,
  slice-loop symbolic cost and atomic field lending all work and are covered by `MetaGapsA*`,
  `MetaEnumRecord` and `MetaAtomic`.
- Gzip, end-to-end RFC 1951 and 1952 proofs: proved. `Deflate.{tables,fixedBlock,storedBlock,
  packBlock,finishStream}`, `GzipTool.gzip_encodes` (`GzipTraceOk`), `Huffman.{search_correct,
  decode_correct}`, `Inflate.*` and `InflateProof.inflate_runSliding_*` are all proved against
  `Deflate.Spec` with the standard three axioms, while `Gzip.readMember` remains proved safe.
- Move Examples, project directories: keep. All 116 example modules live in 11 project
  subdirectories under `Millipede/Examples/`, with `generated.txt`, `lakefile.toml`,
  `scripts/test-multimodule.sh` and docs updated.
- Cycle-time speedups and janitorial passes: keep. Parallelizing `scripts/` and replacing
  quadratic `Link.cApart` symbol lookup with `Link.linkUnitsFast` cut `gate.sh` from about 17 min
  to 3.5–4.5 min, taking standalone `wg.lean` from 175.3 s to 9.7 s and `test-examples.sh` from
  242.9 s to 56.4 s. Proof and warning janitors cleared all compiler warnings, removed dead
  `St.switch` and sped up `Lower*`, `Meta/`, `Backend/`, `Lib/` and `Examples/` elaboration by
  23%–61% while keeping `library` at 91,078 lines.

- F7, event budgets: keep. It is proved down to the machine in about 540 lines and reports real
  bounds on existing code, such as 84 writes per step for `httpStep`. Its weak point is that
  extern classes must agree across modules, and nothing checks that yet.
- F8, labels and constant time: keep. ChaCha20 and a constant-time comparison check with no
  annotations inside the bodies. Labels live in a table of `FnDecl`, not in `MTy`. Without label
  polymorphism, helpers are written twice, which is the first thing a large program would miss.
  Noninterference is the open claim `Core.Noninterference.Statement`, and it needs a checker over
  Core before it can be proved.
- F6, failure atomicity: keep. It is proved, and a caller's invariant proof sees only the `ok`
  path. It does not cover slices, generic functions or effectful functions, and real servers will
  want atomic slices.
- F4, extern contracts, trace invariant and monitors: keep. The line server's conformance to its
  protocol is proved down to the machine, with extern contracts as hypotheses on the oracle and
  listed in the ledger. `grind` does not run monitors, so contracts state the shape of each step's
  events and a short proof by hand runs the monitor.
- N2, the C headline: proved for x86-64, and the link checks C addresses. The statement as first
  written was false in three ways, and each was fixed rather than weakened.
- F1, generic structures and nested generic calls: keep, since the containers need them. The
  instance set is closed at the link from the lists each unit records. A type argument may not
  hold a `usize`, which is sound but forbids nesting containers counted by `usize`. No theorem
  yet joins a caller's placeholder symbol to the renamed symbol the instance is compiled under,
  so generic instances are not covered by the headline.
- F3, byte-order fields, bitfields, flag sets and `mp table`: keep. Contracts read field numbers
  and never bits, and the CRC proof is a fold over the table's specification. Ones'-complement
  sums still need tactic boilerplate and take about 35 seconds to elaborate. `Table E T` was left
  out.
- F5, relation-preserving places: keep. Freshness, terminal states and frozen configuration hold
  across steps with no invariant. The first wall in a real server is that no `keeps` is published
  for effectful or generic functions. `&perm` slices were not built.
- N3, C calls on AArch64 and RISC-V with the hidden result pointer: done, in the shared selection
  proof. A call of an imported Millipede function at a hidden-result signature still uses the word
  convention on those targets.
- Every agent hit one friction: a test module cannot import a module of `Lib` or `Examples`,
  because the two are built with different precompilation settings.
- N1, the cost claim: proved, so the headlines for x86-64, AArch64 and RISC-V rest on no open
  claim of the passes. Word loops now charge cost, and declared costs come from code length. The
  bound multiplies along call chains, so the three-module `multi` example declares 8,388,608 steps
  and runs 128. A program with a call depth of ten would get a meaningless bound, so N5 makes the
  bound additive across calls.
- G5, tests that import programs: fixed by a test library that is not precompiled. The cause was
  two copies of the compiler's native code in one process.
- F2, write cursors and sticky writers: keep. Field serialisers compose by list concatenation.
  It found and fixed an exponential blow-up in proofs of chains of slice writes, which affected
  read cursors too. Runs of more than about 32 writes must still be split into helpers for
  `grind`.
- G1, the C headline for AArch64 and RISC-V: proved. A Millipede function exported to C with a
  hidden result still deviates from AAPCS64 on AArch64, which passes the pointer in `x8`. Fixing it
  reshapes the realisation statements in `Link`, so it waits until nobody else is editing there.
- G4, generic instances under the headline: the composition is proved, for modules that define
  only generic functions or none. The cost of an instance needs no claim, since N5: the compile
  checks the declaration from the instance's code against its generic declaration, which
  estimates that bound from the body.
- C1, `Vec`, `Ring` and `SortedVec`: keep. A reactor's invariant becomes list membership, and the
  timer example's preservation proof is one line. Loops remain the hard part. Each needs a bound,
  a break, an invariant written by hand, and proof cases that vcgen numbers by position, so the
  names shift when a body changes. Generators would hide the bound and the break but not the
  invariant, so the evidence does not call for them. Stable names for proof obligations, with
  invariants written at the loop, are the next need at scale, and V1 builds them.
- G2, `keeps` and `atomic` for effectful and generic functions: keep. The connection table now
  serves real I/O, and its facts across steps hold over any number of steps whatever the world
  answers. Atomic exclusive slices work for the callee, but a caller cannot yet lend a cut slice
  to an atomic callee, because `grind` fails over dependent vector lengths. Deriving `Data.Inj` and
  `Data.Fits` lets callers read structure results of effectful calls, which helps every server.
- C2, `Map` and `Links`: keep. An LRU cache server proves its invariant from the models alone,
  and it compiles, links and runs. Most of the effort was friction rather than mathematics.
  Comparisons at `usize` are opaque to `omega`, call safety reads only a callee's precondition or
  ghost fields, and case names shift. The `atomic` clauses of `Map.insert` and `Map.remove` are
  not proved by the automation.
- The inliner never substitutes a callee with a slice parameter, a non-tail `return` or a second
  level of nesting, and leaves a call without saying so. A sticky writer's `put` is therefore a call
  per byte. I1 passes slices through and warns when an `inline` function can never be substituted.
  It substitutes callees with exclusive slice parameters, at 1,478 lines against a budget of 800,
  most of them proof. Nested inlining is not done.
- N5, additive cost bounds: done. A declared bound is the callee's own cost plus the declared
  bounds of its calls, so it grows with depth, not with the product of depths. The false claim
  about the cost of generic instances became a check in the compile. The estimates for generic
  leaf instances are 100 to 1,600 times loose, which is safe as a bound against denial of service
  but too loose to compare designs by.
- N4, cleanups: 663 lines removed. The x86-64 reactor proof and selection statement now use the
  generic interfaces.
- G3, labels II: keep, with one change to make. Label variables let the crypto helpers be written
  once, and a second check over Core is proved to give noninterference (`LabelSound.Statement`),
  which the headline carries to the machine's traces. Proving it found a leak the first check
  missed: a secret slice's length shifts where an extern's answer lands. A slice's length now has
  its contents' label, so AEAD releases its lengths with `declassify`, and a function that
  releases is trusted rather than checked. Real protocols treat lengths as public, so that
  should become the default, or every large crypto function drops out of the proof. Constant time
  has no theorem.
- V1, loop invariants at the loop and named goals: keep. The invariant is written beside the loop
  with the programmer's names, and vcgen's goals are named `loop_step.i`, `loop_exit.i`,
  `pre.<callee>` and so on, so an edit ahead of a loop leaves its proof valid, and the ported
  proofs got shorter. Each step's proof is still hand work, and a loop that can stop early states
  its invariant over the whole range. A default tactic for each kind of goal is the next step.
- H4, AAPCS64's hidden result pointer: done, in 112 lines. AArch64 passes the pointer in `x8`
  for calls in both directions and between Millipede functions, the ABI harness runs all 62 cases
  on every target, and the headlines stay proved. A Bool kind on each function made it small.
- H3, sizes in proofs: keep. `usize` is now a name for `Nat`, so `omega` reads every comparison
  of sizes and the workarounds are gone. `mp def` adds `x < 2 ^ 32` to the precondition for each
  size passed by value, which the bridge to Core needs at every width. A structure that holds a
  size still bounds it in a ghost field. Removing both needs an invariant that every value of a
  run fits its type, carried through `Exp.sound`.
- H2, views lent to generic instances: keep, in about 50 lines of elaborator. Generic serialisers
  now compose, lending writers and slices of arrays to each other, and the headline needed
  nothing new. Without interfaces, serialising a `T` can only mean copying `T`s, and sticky writers
  take bytes only, so a DEFLATE-style library next needs interfaces or generic `inline` functions.
- H5, cost in the sizes of the arguments: half done. Each function's code has a proved step
  bound linear in its arguments' sizes, crc32's `32768 + 32768·len` against its static `2^31`,
  and a caller charges a callee that cost at the bounds its arguments have at the call. A reactor
  that checksums 64-byte records now declares 4.3 billion steps instead of 17.2 billion; most of
  what remains is the CRC table's construction. The per-element coefficient is large because each
  step is bounded by twice the whole selected code, and the `cost` clause of the source is still
  separate from the driver's declaration.
- E3, the LRU cache refines an LRU model: proved, in 314 lines. The server's answers to any
  sequence of requests are those of a list model of capacity 16 that evicts the least recently
  used key. Each operation's proof is 5 to 15 lines over lists, because C2's contracts already
  spoke of the containers' models. Recency was invisible to callers until the contracts said which
  slot moves, so a library's contracts should state effects on slots from the start.
- V2, goals named by their branches: keep, in about 200 lines. vcgen's goals are named by the
  arms and branches their path takes, such as `post.find_err.else.popFront_ok`, so a proof survives
  an edit to another arm, and the cache, `Map` and `Links` proofs no longer say `vcN`. The proofs
  did not get shorter, since hypotheses are still found by type, and naming the hypothesis of each
  branch's condition is the next step.
- V3, hypotheses named after the source: keep, at 23 lines fewer with the proofs it simplified.
  A branch's condition, a callee's postcondition and a precondition are named `h_then`, `h_find`
  or `h_pre` in each goal, which removed every cascade of `try have … := ‹…›` in the cache, map
  and list proofs and makes them read as the code does. The names only rename, so `simp` and
  `grind` see the goals they saw. Finding a condition as the hypothesis just before its label is a
  heuristic that held in every proof here. Loop values and match binders are still anonymous, so
  the AEAD's long `rename_i` lists stay positional; naming them after their `let` is next.
- L1, public lengths of slices: keep. A slice parameter's length is public whatever its elements'
  label, and noninterference is proved in the standard form, where runs agree on the shapes of
  secret values. AEAD's four functions are now checked over Core, with two one-line release
  helpers left trusted, and the join that G3 needed for externs is gone. A slice of a secret local
  array stays secret, because the proof over Core sees no types.
- H1, atomic callees lent a cut slice: keep, in 22 lines. Two general `grind` rules let a caller
  lend `buf[a...<b]` to an atomic callee and see the buffer unchanged on failure. AEAD's `open`
  decrypts into the caller's slice, and a record layer, `openRecord`, has its failure guarantee
  proved with no proof written. Structure fields still cannot be cut.
- F9, callee contracts in relations and stepping monitors: keep, at 128 lines fewer. The facts a
  callee's contract and admission give now carry to a later call, so the key-value server's step
  calls `act` twice, and `monitor_step` lets `grind` run protocol monitors, which replaced about
  210 lines of hand proof with a few attributes. Preconditions across joins and loops in a `keeps`
  proof are still lost, which any server that loops over its input will meet.
- E1, LZ4 functional correctness: proved. The block decoder computes a list-level specification
  of the format, or fails exactly when the input is not a block, and decoding what the encoder
  writes gives back its input. Contracts that name list functions composed without reading bodies;
  the proofs are long, with anonymous contexts that V3's names now address. The frame and CRC-32
  are not proved: the table-driven CRC needs about 300 lines of linearity over GF(2).
- E2, the AEAD against RFC 8439: proved. `aeadSeal` writes exactly the RFC's sealed message, and
  `aeadOpen` gives the plaintext exactly when the RFC's open does, or fails for a stated size
  reason; what `aeadSeal` writes opens to its plaintext. Once the loops carried invariants in the
  specification's terms, each step was a short lemma. The cost was plumbing: chains of windows and
  slices with length-dependent types that `simp_all` loops on, limb bounds fed to `omega` by hand,
  and about 750 lines of facts. A Noise or TLS stack needs X25519 and HKDF contracts in this style
  and a tactic that normalises slice chains.
- S1, two-party protocols from one definition: keep, in 212 lines. A global monitor `kvGlobal`
  projects to the server's and the client's monitors, both programs are proved to conform, and
  `Monitor.project_coupled` shows that two conforming parties agree on the bytes exchanged when
  one party speaks at a time, no data follows an end of stream, and each direction is delivered in
  order. The real client and server run together over pipes. Coupling with stream ends included is
  false for the key-value protocol, since a server may close while a client still sends, so the
  theorem covers bytes only. This is the useful core of multiparty session types for two parties;
  more parties and choice by a third are not attempted.
- F10, callee facts across joins and loops: keep, in 229 lines. The key-value server's step now
  loops over `act` four times, and its spec, `keeps` and monitor prove automatically. Clauses
  that name `events` inside a loop are dropped from `keeps` because `grind` took over 15 minutes
  on them, which is a heuristic; monitor clauses in loops must stay small. A `usize` struct
  returned by a pure callee is still not known to fit at a later effectful call.
- D1, DEFLATE and gzip: built and proved safe, with 80 library lines for a bit cursor. `gunzip`
  and a fixed-Huffman `gzip` interoperate with the system `gzip` in both directions on a corpus up
  to 1.9 MB and on gzip's own multi-member output, and refuse 40 corrupted copies; a seeded link
  shows the test reaches the trailer check. `inflate` has a precondition only on the room in its
  window, so it is safe on every input. Elaboration time and effectful loops shaped the code, not
  DEFLATE: a literal loop of 65,536 iterations does not elaborate, a 14-field record took three
  minutes, so state is split into small records and bounds come from `min` and tables. Decoding is
  about 6 times slower than gzip and the compressor's output 1.5 times larger. No functional
  correctness is proved; E1's LZ4 equivalent took about 1,100 lines.
- E4, the key-value server against a model: proved. Every prefix of the compiled server's trace
  writes the greeting followed by the model's responses to the frames it has read, in order, with
  LRU eviction and hash collisions stated as the code behaves. It took four layers: a model in
  plain Lean, an abstraction per data structure with contracts strengthened in the model's terms, a
  second monitor whose state is the model and the bytes owed, so each contract states one step,
  and one induction from a run of that monitor to the stream. The step functions stayed automatic
  given two `grind` patterns; the parser and the abstractions were proved by hand, about 1,030
  example lines. A B-tree or a log would each need its own refinement, and several connections or
  crash states are outside what the trace model expresses.
- C3, WireGuard's primitives: BLAKE2s, HMAC and HKDF over it, and X25519, built in constant-time
  mode and matching Python's `hashlib`, OpenSSL and the RFC vectors; SHA-256 was not reached and
  WireGuard does not need it. BLAKE2s's compression and every field operation of X25519 (multiply,
  carry, add, subtract, multiply by 121665) are proved against pure specifications of RFC 7693 and
  RFC 7748; the loops over blocks, the inversion and the ladder are tested, not proved. Labels cost
  nothing: BLAKE2s is generic over its label, so one copy serves public and secret data, and the
  only releases are the public key and WireGuard's all-zero check. Loops with literal bounds of 255
  overflow the kernel's depth in `denote_eq`, so the ladder takes its bound as a parameter, and the
  field module takes about three minutes. The code runs 10 to 20 times slower than OpenSSL.
- X1, bulk I/O, files and sockets: keep, in 453 lines. A byte slice crosses into a system call or
  a C function as an address and a length, the event carries the bytes, and an exclusive slice
  holds what the call wrote; the Linux model's buffer slots are checked against each signature by
  a proved check. `Lib.Sys` declares read, write, close, socket, connect, sendto, bind and exit,
  `Lib.Io` buffered input and output over caller-owned 4 KiB arrays, and `Lib.Args` the command
  line through /proc. x86-64 system calls of four to six arguments were refused until now, since
  r10 was scratch. A `cat`, a UDP echo server with a proved monitor, and a checksum tool of ten
  modules run and match references; ten modules needed no fixes, and an edit rebuilds one module
  in seconds. Bulk externs carry no contracts, since a contract's result must be a word, and a
  monitor over the bytes sent made the automation run past ten minutes.
- E5, elaboration speed: keep, at 57 lines. The sealed check no longer waits for the background
  kernel checks of the whole file, each callee's admission is proved once rather than at every
  call, and a failed `grind` no longer prints megabytes of diagnostics. WireA builds four times
  faster, the AEAD and key-value modules 20 to 35 per cent faster, and a clean build drops from
  about 670 to 590 seconds, still over the five-minute budget. Two things now set it: E1's proof
  of `decodeBlock`, about 250 seconds in one module, and the whole-library plugin that every
  example waits for, about 245 seconds in. Both are named and measured, not fixed.
- W1, WireGuard against boringtun: keep as an example, at 9 lines of library. `wg` plays the
  initiator of Noise IKpsk2 over UDP against boringtun 0.6. Its handshake is accepted, 20 transport
  packets echo and decrypt, and it rejects 23 bad datagrams injected by the harness: tampered
  responses, replayed counters and forged echoes. Two seeded faults each fail the run. The
  modules are checked in constant-time mode with almost no hand proof, and a monitor over
  `sendto` and `recvfrom`, proved for every prefix of the trace, says the initiation comes first
  and once and that transport counters strictly increase, so no nonce repeats under a key.
  Four things fall short. The monitor sees a response's type byte, not its validity, and keys sit
  as public bytes in the root, since one label per variable would make the datagrams secret too.
  The key schedule is tested, not proved against Noise. Each step had to be split by hand into
  small functions before `grind` would finish, after the first try ran past 20 minutes. Cookies,
  rekeying, timers, a replay window, many peers and the responder role are not built. A
  production daemon would need labels per field and timers in the reactor's state first. It is
  about ten times slower than boringtun, mostly in X25519 and process start.
- L2, the LZ4 codec reshaped (after the round): keep. A function per part of a sequence, each with
  a step of a pure machine as its contract, took the decoder from about 230 to 33 seconds, and the
  codec's longest chain from 235 to 113. The encoder is now proved to succeed within liblz4's
  bound and to write only blocks the format allows, checked by `parse_format` against a serialiser
  that reads as the format's document. The lessons are in STYLE's item 12.
- O1, a wide multiply (after the round): keep, at 128 library lines. `mulHi` is proved through
  every layer and target, and X25519 in five 51-bit limbs runs 5.2 times slower than OpenSSL,
  where it ran 10.2. The AEAD is about 44 times slower than OpenSSL without SIMD, in ChaCha20 and
  a per-byte writer rather than in Poly1305.
- W2, wg as a long-lived endpoint (after the round): keep. `wg IFNAME CONFIG` reads a `wg
  setconf` file, polls a socket and a device with WireGuard's timers, keeps a replay window per
  session, rekeys, and forwards 64,000 packets each way through boringtun across 64 sessions. The
  monitor says counters strictly increase within each session, and a seeded window that accepts
  everything fails the run. It makes about 2.2 system calls a packet and spends 20 to 50 times
  boringtun's CPU. The TUN path has never run here, since there is no `/dev/net/tun`.
- O2, the AEAD's speed (after the round): keep. It went from 9 to 43 MB/s, 8.8 times slower than
  scalar OpenSSL. Multiplying or dividing by a power of two on x86-64 became a shift or a mask
  (1.4 times), ChaCha20's state became sixteen fields instead of an array (2.9 times on the
  block), and encryption writes a key-stream word's four bytes in place instead of calling a
  writer per byte. The contracts and the equality with RFC 8439 are unchanged. What remains is
  code generation: 417 of `doubleRoundStep`'s 705 instructions are moves.
- LIT, byte-string literals (after the round): keep, at 62 library lines. `"text"`, `#b"…"`,
  `#x"…"` and `&"…"` expand to the `#v[…]` of their bytes, and the swept modules' stored
  statements did not change.
- B1, build time (after the round): keep. Programs load a library of only the elaborator's modules,
  linked once, so examples start about 100 s earlier. The clean build is still over five
  minutes, and its longest chain now runs through the WireGuard modules.
- CG1, x86-64 code generation (after the round): keep. Selection computes in the destination
  register, drops dead stores and turns a power of two into a shift, and lowering turns an array
  element at a literal index into a fixed offset. That makes an array state as fast as a flat
  structure. ChaCha20's double round fell from 703 instructions to 407, against 305 from
  `gcc -O1`. Inlining and scalar replacement of records are proposed but not built.
- INT, signed and 32-bit integers (after the round): keep. `Int64` and `UInt32` are Core scalars
  stored as bit patterns, and lowering erases the type into signed compares, division, remainder
  and arithmetic shift on each target, tested against gcc's C ABI. The system calls gained `Int64`
  externs, so an error reads `r < 0`. `Int32`, signed intervals and the remaining conversions went
  to INT2.
- W3, WireGuard for real use (after the round): keep. `wg` runs as initiator and responder for up
  to 16 peers, routes by `AllowedIPs` with a lookup proved against a longest-prefix
  specification, follows a roaming peer, and answers boringtun's cookie replies under load. It
  interoperates with boringtun in each of these cases. The TUN path has still never run here. Its
  text parser was written as index arithmetic over ASCII codes, which the owner judged to read as
  assembly, so WI is rewriting it with cursors, `Result` and named constants.
- WR, the responder on a real TUN device (after the round): keep. The owner's run of
  `tun-test.sh` passed as initiator and against the kernel's WireGuard, and failed as responder,
  because the harness's first initiation was lost and wg dropped the pings sent before a session.
  wg now holds the latest packet no session can carry and sends it when one can.
  The owner's second run passed every case: initiator, responder, and the kernel's WireGuard, at 56
  bytes and at the MTU of 1420.
- G1, gzip against RFC 1951 and 1952 (after the round): keep, unfinished. Both formats are
  specifications checked against zlib's streams, a stream of fixed and stored blocks is proved to
  decode to its tokens, and the bit writer, `putSymbol` and `putCopy` are proved to append exactly
  the specification's bits. The stored and fixed block loops, `packBlock` and a theorem over the
  reactor's output remain, and the decoder side is not started.
- The idiom cleanup (after the round): keep. Four agents rewrote the WireGuard configuration parser,
  the crypto primitives, LZ4 and the servers in the language's own forms, which STYLE item 13 now
  asks for. In the parser, which went from index pairs to cursors and `Result`, the inequalities in
  contracts and invariants fell from 69 to 2. Elsewhere they did not move, because they are writer
  room, values or offsets, not index bookkeeping. Bare numerals fell by about half in each group.
  The rewrites found these gaps in the language, which decide what it needs next:
  - `match` on a scalar was refused everywhere, though REFERENCE documented it, because the typed
    terms had no switch. MS now elaborates it to a chain of `if`s, which the existing proofs cover,
    so `St.switch` is dead code.
  - A named constant in a contract was an atom to `omega`, so each proof that read one had to
    unfold it. NC's `mp def` now stores contracts with each numeric `abbrev` replaced by its value,
    and `mp_vcgen` does the same in goals, so names cost nothing in proofs. A `def` keeps its name.
  - An enum field in a record that is lent onward breaks the generated `safe` proofs, and the
    agreement of callees runs `cases` on it once per callee, which took one LZ4 function from a few
    seconds to 33. Both agents fell back to numbered constants.
  - `for x in s` over a slice is costed at the largest size a slice can have, so parsers loop to
    their buffer's size instead.
  - `atomic` fails when a function lends one field of its parameter to an atomic callee, and takes
    no cursor parameter.
  - A checked operation on a same-module constant in a body, such as `flushEvery - 1`, is refused,
    a `Nat` constant cannot be converted with `.toUInt64`, and a character literal outside a body
    is a `Char`, so `abbrev tag : UInt64 := '#'` fails.
  - The elaborator does not fold arithmetic on constants, so `keyLen - 1` is computed at run time.
  - A slice of a secret array has a secret length, which the label check refuses for a slice
    parameter, so the crypto helpers keep (array, count) pairs.
- P3, an LZ4 codec with a CRC-32 frame: the decoder is proved safe on every input, automatically,
  with a declared cost linear in its input, and the encoder and both reactors are proved. They
  interoperate with liblz4 in both directions, and the round trip is tested, not proved. Cursors,
  sticky writers, byte-order fields and `mp table` composed well. Generic functions fought: a
  linear cost forced the decoder into one flat loop, and an instance cannot be lent a slice, a
  writer or a cursor. Reactor steps must call externs in their own top-level loops. The modules
  elaborate in about 115, 50 and 40 seconds and run 7 to 20 times slower than liblz4. DEFLATE needs
  a bit cursor, Huffman tables, and generic views of slices first.
- P2, ChaCha20-Poly1305: built across three modules in constant-time mode, it matches OpenSSL and
  the vectors of RFC 8439. The block function and one Poly1305 block are proved against the RFC,
  but the loops and the construction are not. Labels, byte-order fields, writers and calls of
  constant-time helpers in other modules composed with no annotations inside bodies apart from
  `declassify`, and `atomic` proved `open` with no proof written. Two features fought. Without
  label polymorphism, `LE4.get` is copied for secrets and encryption is written twice, and since
  `atomic` refuses slices, `open` writes into a fixed array of 16 KiB. Proofs over limbs need
  every product bound stated by hand, and the two larger modules take 63 and 85 seconds to
  elaborate. A TLS record layer needs atomic slices and record framing, and a Noise handshake adds
  X25519 and HKDF over SHA-256. The checker is per function and compositional, so it would hold
  for ten thousand lines, but duplication for labels would grow with the library.
- P1, a key-value server: the codec, the LRU store and the server are proved, and the program's
  trace conforms to its protocol's monitor whatever the client sends. It matches a Python
  reference on a corpus with malformed and split requests. Cursors, byte-order fields, writers,
  `Map` with `Links`, `atomic`, `Mono` and the frozen guard composed with almost no proof: the
  store, the codec and the atomic handler are automatic. Guards fought effectful calls. A
  caller's `keeps` reads only its callees' `keeps`, so a step cannot call `act` twice, and each
  step is one byte of I/O. The monitor proof is by hand, about 60 lines and 150 of lemmas, since
  `grind` does not run monitors and a join of branches stops the automation. The modules
  elaborate in about 60 to 70 seconds each. A networked server needs sockets as externs, a table
  of connections, and reads and writes of many bytes per event. A 50,000-line database would hold
  in its codecs and stores, but each action on a guarded root would need its own step.

## Phases

Phase 1 runs twelve agents at once, each in its own worktree:

| agent | deliverable | owns |
|---|---|---|
| F1 | generic structures; generic functions that call generic functions | `Meta/Generic.lean`, `Meta/Derive.lean`, `Driver.withInstances` |
| F2 | write cursors with sticky failure | `Meta/Slice*.lean`, a new `Meta/Writer.lean` |
| F3 | byte-order fields, flag sets, bitfield layouts, `mp table` | new `Meta/Layout.lean`, `Lib/Bytes.lean`, `Lib/Flags.lean` |
| F4 | extern contracts, `mp program` trace invariant, monitor library | `Meta/Effect.lean`, `Meta/Trace.lean`, `Meta/Program.lean`, `Meta/Foreign.lean` |
| F5 | relation-preserving places and their instances | new `Meta/Relation.lean`, `Lib/Mono.lean` |
| F6 | failure atomicity | new `Meta/Atomic.lean` |
| F7 | event budgets | a new `Compile/Events.lean`, `Core/Cost.lean`, `FnDecl` |
| F8 | label checker for constant time and information flow | new `Meta/Label.lean` |
| N1 | the cost claim | `Compile/Lower*.lean`, `Driver.bounds`, `Link/CostSteps.lean` |
| N2 | `Headline.CStatement`, then unresolved C symbols | `Link/CTable.lean`, `Link/Compose.lean`, then the linker in `Object/` |
| N3 | C calls for AArch64 and RISC-V, and the hidden result pointer | `Target/A64`, `Target/RV64`, `doc/claims/abi.md` |
| N4 | the cleanups of `NEXT.md` | `Link/Stub.lean`, `Backend/SelCount.lean` |

Phase 2 starts when F1 merges: C1 builds `Vec`, `Ring` and `SortedVec`, and C2 builds `Map` and,
if it fits, `Links`. Beside them, five agents take the gaps the first reports named. G1 proves the
C headline for AArch64 and RISC-V and fixes hidden-result calls of imported functions. G2 extends
`keeps` and `atomic` to effectful and generic functions. G3 adds label polymorphism, a label checker
over Core and the noninterference proof. G4 brings generic instances under the headline. G5 lets
tests import `Lib` and `Examples`.

Phase 3 writes three programs that use the round's features together and judge them: a small
message broker or key-value server, a constant-time cipher, and a compressor with a CRC. Then the
reference manual gains the new features, a second agent reads it cold, and `NEXT.md` and the
extension documents are brought up to date.

Phase 4 takes the gaps that more than one report named. H1 lets a caller lend a cut slice to an
`atomic` callee. H2 lends slices, writers and cursors to generic instances. H3 removes the
friction of `usize` in contracts and in the bridge to Core. H4 makes hidden results on AArch64
follow AAPCS64. H5 makes the declared cost that the headline uses the `cost` clause of the source,
linear in the lengths of the inputs. V1 writes loop invariants at the loop and names the goals of
vcgen by their origin.

Phase 5 proves the functional correctness of the programs, at the owner's request, beyond the
safety and data movement proved so far. E1 proves LZ4's decoder against a specification of the
block format and the round trip of the codec. E2 proves the AEAD equal to RFC 8439's definition,
loops included. E3 proves the LRU cache refines an abstract LRU model, eviction included. V2 names
vcgen's goals by their path through branches, so proofs survive edits to other arms. L1 makes a
slice's length public, so the AEAD functions are checked rather than trusted.

Phase 6 runs overnight, at the owner's request, and takes the examples toward running systems
that are tested against other implementations. X1 adds the plumbing: system calls and C calls for
files and sockets that move whole buffers, and programs of many modules. D1 writes DEFLATE and a
gzip tool that `gzip` itself reads and writes. C3 writes BLAKE2s, HKDF, X25519 and SHA-256 in
constant time against their specifications. S1 derives a client's and a server's monitors from one
protocol and proves a client. E5 makes the slowest modules elaborate faster. W1, once X1 and C3
land, writes the handshake and transport of WireGuard over UDP and tests it against boringtun's
library. F10 carries facts across joins and loops in relation proofs, and V3 names the hypotheses
of vcgen's goals.

Every agent writes a non-trivial example of its feature and a short evaluation of whether the
feature earns its place in a large program, which the owner reviews.

## Rules for the agents of this round

Each agent works in its own git worktree on its own branch, and the lead merges branches into
`main`. The rules of `WORKING.md` hold, with a budget of 100,000 lines and a build cycle of five
minutes, and the following rules add to them.

- Start by copying the build: `cp -a /workspaces/millipede/.lake ./.lake && rm -f
  .lake/leanq-host.*`, after which `lake build Millipede` takes seconds. Build only your own
  modules while you work.
- Never write in `/workspaces/millipede` itself, and never merge into `main`. Commit green states
  on your branch with a plain `git commit --no-gpg-sign`, often. A hook audits each commit for
  whole-program code and can take a few minutes; when it refuses, read its reason and fix the
  code. A shell command whose text mentions skipping hooks or the hooks path is blocked, so edit
  such text with the Edit tool.
- Other agents edit the elaborator at the same time. Put new logic in new files, and keep edits
  to the shared files `Meta/Check.lean`, `Meta/Translate.lean`, `Meta/Command.lean`,
  `Meta/Registry.lean`, `Meta/Ir.lean`, `Meta/Statements.lean` and `Compile/Driver.lean` small and
  additive: a new constructor, a new field with a default, a call into your file.
- Before reporting, merge the current `main` into your branch (`git merge main`), rebuild every
  target with `lake build Millipede Millipede.Tests MillipedeLib Millipede.Examples
  Millipede.Tests.Programs MillipedeMulti`, and run `scripts/quick.sh`, your tests, and `scripts/test-multimodule.sh` and `scripts/test-examples.sh`
  when you touched the elaborator or the driver.
- Write a non-trivial example of your feature, a piece of a realistic larger program such as a
  protocol handler, a codec or a table of a server, under `Millipede/Examples/` or
  `Millipede/Lib/`, and a test under `Millipede/Tests/`, each registered in its root file. Give the
  example two modules where the feature crosses a module boundary.
- Record the decisions you take in the matching file under `doc/decisions/`, stated as what holds
  now, and a rule that later work must obey in `doc/decisions.md`. Replace the status lines of your
  entries in `LANGUAGE_EXTENSIONS.md` or `PROOF_SHAPED_TYPES.md`. Prose follows `STYLE.md`.
- Decide questions yourself; do not ask the owner. If a design turns out wrong or not worth
  building, stop, commit what is useful, and say so in the report.
- The report names what is built and proved, each open claim by its exact name, what turned out
  false, the files touched, the net change of `scripts/loc.sh`'s library count, and the branch and
  its last commit. It ends with an evaluation of at most 150 words: what the feature made easier
  in the example, what stayed hard, whether it would hold up in a program of fifty thousand lines,
  and whether it is worth keeping.
