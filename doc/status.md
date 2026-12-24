# Status

The headline theorem, `Millipede.Link.Headline.Statement`, says that the executable a target
builds from a program behaves as the program does: the machine never gets stuck, its traces of
extern calls are the source's, and it keeps the declared bounds on stack and instructions. It is
proved for x86-64, AArch64 and RISC-V 64 Linux, arm64 macOS and x86-64 Windows by
`Millipede.Link.Compose.x64_headline`, `a64_headline`, `rv64_headline`, `a64_macos_headline` and
`x64_windows_headline`, and its form for programs that call C, `Millipede.Link.Headline.CStatement`,
by `x64_cheadline`, `a64_cheadline`, `rv64_cheadline` and `a64_macos_cheadline`. None of them rests
on an open claim, and the x86-64 theorems rest on Lean's three standard axioms alone, while the
AArch64 and RISC-V 64 theorems also rest on the axioms `bv_decide` adds for their encoding lemmas.
The library has no open claims; `Millipede.X64.runtimeCall_holds` proves
`Millipede.X64.RuntimeCall.Statement`. `doc/PROOFS.md` describes the proofs, and `doc/claims/`
lists the claims.

## What works end to end

The compiler works one module at a time. `Millipede.Driver.compileUnit` compiles one module against
the declarations of the functions it imports, and `Millipede.Link.linkUnits` links the units,
reading only their objects and interfaces, after `Driver.withInstances` compiles each instance of a
generic function once in the unit of its module. The compiler builds for five targets, x86-64,
AArch64 and RISC-V 64 Linux, arm64 macOS and x86-64 Windows, with Millipede's own selector,
assembler, object writers and linker, and needs no external toolchain for Millipede's own code.

`scripts/test-e2e.sh` links four Core programs, one of three modules, with Millipede's linker
and with `gcc -nostdlib`, runs them on the host and compares their exit status and output with the
source's. `scripts/test-a64.sh` and `scripts/test-rv64.sh` run the same programs under qemu, and
`scripts/test-pe.sh` runs the Windows executables under wine. `scripts/test-macho.sh` checks the
macOS files with the LLVM tools, since no macOS machine runs here. `scripts/test-abi.sh` runs
compiled code against C compiled by gcc or clang in both directions on the three Linux targets,
76 cases on x86-64 and 78 on AArch64 and RISC-V 64, including `Int64`, `Int32` and `UInt32`
arguments and results, and results through a hidden pointer, which AArch64 passes in `x8` as
AAPCS64 does.

Besides `UInt64`, `UInt8`, `Bool` and sizes, a program may use the signed `Int64` and `Int32` and
the unsigned `UInt32`. Core holds each as a number in a word, signed integers as two's-complement
bit patterns, and lowering gives signed types signed division, remainder, right shift and
comparison, which every target selects and every proof of the compiler covers. The system calls of
`Lib/Sys.lean` have forms that answer an `Int64`, so an error reads as a negative number, and
`Lib/Io.lean`, `Lib/Args.lean` and some examples use them. `Lib/Parser.lean` provides pure byte
parsers and formats over `List UInt8`, and `Lib/Codec.lean` implements executable `Reader`,
`{ℓ : Secrecy}`-polymorphic `Writer`, constant-time equality, and `StickyWriter` combinators
proved against those specifications and tested by `Millipede/Tests/LibCodec.lean`. A byte string may be written as a
literal, `"text"`, `#b"…"` or `#x"…"`, which the elaborator expands to the array literal of its
bytes before anything else sees it, so no proof depends on literals.

`scripts/test-examples.sh` and `scripts/test-multimodule.sh` compile the example programs, link
them with `mp build`, which writes a ledger beside each executable and refuses a program with an
unproved theorem unless told otherwise, and run them. The programs are the following:

- `upper`, `http`, `capUpper` and `lineServer`, small reactors over standard input;
- `kv`, a key-value server over a binary protocol built from nine units, whose trace conforms to
  its protocol's monitor by `Millipede.Examples.Kv.kv_conforms` and writes the responses of a model
  of the store to the requests it reads by `kv_serves`, and `kvClient`, a load generator whose
  protocol is projected from the same global protocol as the server's, so that the two agree on
  the bytes they exchange by `kv_session`;
- `lruDemo`, which runs the LRU cache of `Examples/Lru/LruCache.lean` on a fixed sequence of
  requests, and the LRU cache server of `Examples/Lru/LruServer.lean`, which is compiled but not
  run and whose answers refine a list model by `Millipede.Examples.Lru.lru_refines`;
- `crcRecords`, which checksums records with a CRC-32 whose cost is linear in its input;
- `lz4c` and `lz4d`, an LZ4 codec in a frame with a CRC-32, whose decoder is proved safe on every
  input and whose block decoder computes a specification of the format, so that decoding what the
  encoder writes gives back its input;
- `gzip` and `gunzip`, a DEFLATE compressor proved end to end against RFC 1951 and RFC 1952 and a
  decompressor of every block type proved safe on every input;
- the ChaCha20-Poly1305 AEAD of `Examples/Crypto/Aead.lean`, written in constant-time mode, whose
  four functions pass the label check over Core with two one-line release helpers trusted, called
  from a C harness, and whose `aeadSeal` and `aeadOpen` are proved equal to RFC 8439's;
- BLAKE2s, HMAC and HKDF over it, and X25519, in constant-time mode, whose compression function
  and field operations are proved against RFC 7693 and RFC 7748, called from a C harness;
- `wg`, a WireGuard endpoint for up to 16 peers, as initiator and as responder, a tunnel endpoint on
  a TUN interface or an inherited descriptor that reads a `wg setconf` file, listens on its
  `ListenPort`, routes IPv4 and IPv6 packets by `AllowedIPs`, follows a roaming peer, rekeys,
  resends initiations and sends keepalives on timers, and exits when its device is closed, written
  in constant-time mode from the primitives above, whose steps are proved to conform to a monitor in
  which a session starts only after the handshake message it answers or that answers it, a
  responder's only after its first transport message arrives, and the counters of each session
  strictly increase below the protocol's limit, whose routing lookup is proved against a pure
  specification of the longest prefix, and whose window of counters received is proved to refuse
  a counter once it has been marked;
- `generic`, `stack` and `codec`, programs of generic functions, of which `generic` is linked for
  every target without the check of its theorems, and its runs under qemu are compared with its
  run on x86-64.

Most of these run against other implementations. When liblz4 is installed, as it is here, `lz4c` and
`lz4d` exchange blocks with that reference library in both directions, and corrupted frames must
make `lz4d` exit with a status rather than a signal. `gzip` and `gunzip` exchange files with the
system's `gzip` in both directions, including its multi-member output, and corrupted files must
make `gunzip` fail. The AEAD matches OpenSSL's libcrypto on generated inputs and the vectors of
RFC 8439, X25519 matches OpenSSL and BLAKE2s Python's `hashlib`, and the CRC-32 of `crcRecords`
and of the LZ4 frame matches zlib's. `wg` carries thousands of packets each way through its
device with boringtun 0.6 in a Rust harness, across rekeys, with packets out of order, duplicated,
older than its window, forged or from outside `AllowedIPs`, which it must refuse, with a lost
initiation and keepalives, as responder to boringtun's initiation on its `ListenPort`, following
boringtun to a new port, and with two boringtun peers of nested IPv4 and IPv6 networks, to which it
must route by the longest prefix, and against boringtun under load, which answers its initiations
with cookie replies until one carries the cookie's MAC, and it must exit with 0 when the other end
of its device closes; `scripts/examples/wg/tun-test.sh` pings through a real TUN
interface where the capability to make one is granted, which it is not here. The other reactors
are compared with the Python reference
`scripts/examples/reference.py`, the corpus of `kv` holds malformed and split requests, and `kv`
and `kvClient` run against each other over pipes.

## Size and build time

`scripts/loc.sh` counts lines of Lean code without blanks or comments. The compiler, which has a
budget of 150,000 lines with its proofs, holds 95,507, of which `Compile` has 26,027, `Target`
18,561, `Backend` 15,257, `Meta` 13,371, `Object` 8,181, `Link` 6,554, `Core` 4,720 and
`Translate` 2,706. The standard library (`Millipede/Lib/`, 25,182 lines), the examples (48,556 lines)
and the tests (15,292 lines) are counted apart.

A clean build of the library and the examples takes about ten minutes on the development
machine's 72 cores while other builds share them, and the tests take about one minute more, so a
clean build exceeds the budget of five minutes for a build cycle. The compiler is linked into two
shared objects. A module of a program waits for `MillipedeElab`, the modules that the elaborator
runs or cites, and not for the rest of the compiler, so programs start about 135 seconds into a
clean build while the proofs about the compiler build beside them. The longest chain of programs'
modules runs through `Lib/Bytes`, ChaCha20, Poly1305, the AEAD and the WireGuard modules, and
`scripts/build-profile.sh` prints the times of a build and its critical path.

## Speed

`scripts/bench.sh` compiles eight functions of the examples and the same functions in C with
`gcc -O1`, and times both on the same arguments. In one run on the development machine,
Millipede's code took 1.00 times gcc's time for the FNV hash, 1.08 for the CRC-32 and 1.39 for
ChaCha20's double round. The five functions of `Examples/Small/Basic.lean` took 1.13 to 3.64 times
gcc's time, and three of them miss the goal of twice gcc's time. The double round is 407
instructions against gcc's 305.

`aeadSeal` of ChaCha20-Poly1305 seals 16 KiB at 43 MB/s on x86-64, against 380 MB/s for OpenSSL
without SIMD and 1200 MB/s with it, and under callgrind half of the instructions it executes are
the double rounds'. With packets of 1400 bytes, `wg` uses about 47 µs of CPU for each packet,
system calls included, and 85% of the instructions it executes are the AEAD's.

## Gaps

The step bound is a bound against denial of service rather than a count. A function's declared
cost adds its callees' costs along a chain of calls and multiplies only where a loop calls a
function, but each step of Lin is bounded by twice the whole selected code, so the CRC-32 is
charged 16,384 instructions for each byte. A cost in the sizes of a function's arguments reaches
one level of calls, and the instances of generic functions declare 100 to 1,600 times their
code's cost. The `cost` clause of `mp def` is checked apart from the declaration the driver
computes, which is the one the headline uses.

The headline covers a C function as one step of the machine, so it says nothing of the C code's own
instructions, and a program whose C functions do not declare their cost and stack has no bounds.
It covers programs whose modules each define only generic functions or none. A program's
`SourceObligations` are not yet assembled from what `mp def` proves, so `kv_conforms` and the
other theorems about traces take them as a hypothesis, together with the contracts of the
program's externs as assumptions about the oracle. The event budgets assume one classification of
externs for the whole program, which nothing checks across modules.

The label check over Core has a proved guarantee for each function, but no theorem joins them for
a program, a function that releases a secret is trusted, and constant time has no theorem. A slice
of a secret local array has a secret length over Core, since the check there sees no types.
A `keeps` proof carries the relation and the callees' postconditions across a join, and around a
loop only the relation and the loop's `invariant` clause, so a precondition inside a loop without a
clause must follow from the relation. The reader and sticky-writer combinators of `Lib/Codec.lean`
are not checked under `mp.constantTime true`, so constant-time callers cannot call them directly.

Of the examples, the LZ4 frame and its CRC-32 are tested rather than proved, gzip reading is
proved safe while its specification proof is open, the loops over blocks of BLAKE2s, HKDF and
the X25519 ladder are tested rather than proved, and the LRU theorem is about the step's normal
form, since that server makes no extern call. The key-value server reads and writes one byte per
extern call, and the coupling of `kv` and `kvClient` covers the bytes exchanged but not the ends of
the streams.

## Checks

`scripts/gate.sh` builds the library, its executables, the examples and the tests, runs every
`scripts/test-*.sh`, runs the audit and records the line counts of `scripts/loc.sh`. It runs
`test-elab-time` alone, runs the remaining read-only test scripts and `scripts/audit.sh` in
parallel, and runs `test-multimodule` alone afterward because that script edits and rebuilds
example modules. On a warm cache on the development machine's 72 cores, the gate completes in about
four minutes, and `scripts/test-examples.sh` runs in about 70 seconds.

`scripts/audit.sh` fails on
`sorry`, `admit`, `axiom`, `native_decide` and on `bv_decide` outside a target's encoding lemmas,
on a claim missing from `doc/claims`, and on a change of the axioms that
`Millipede/Tests/Axioms.lean` records for the theorems the headline rests on.
