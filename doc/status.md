# Status

The headline theorem, `Millipede.Link.Headline.Statement`, says that the executable a target
builds from a program behaves as the program does: the machine never gets stuck, its traces of
extern calls match the source's, and it keeps the declared bounds on stack and instructions. It is
proved for all six targets: x86-64, AArch64, RISC-V 64, and RISC-V 32 Linux, arm64 macOS, and
x86-64 Windows by `Millipede.Link.Compose.x64_headline`, `a64_headline`, `rv64_headline`,
`rv32_headline`, `a64_macos_headline`, and `x64_windows_headline`. Its form for programs that call
C is proved for all six targets by `x64_cheadline`, `a64_cheadline`, `rv64_cheadline`,
`rv32_cheadline`, `a64_macos_cheadline`, and `x64_windows_cheadline`. Every one of these twelve
theorems rests on Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`)
alone, with no `bv_decide` axioms and no open claims in the library. `doc/PROOFS.md` describes the
proofs, and `doc/claims/` records the claim status by area.

## What works end to end

The compiler works one module at a time. `Millipede.Driver.compileUnit` compiles one module against
the declarations of the functions it imports, and `Millipede.Link.linkUnits` links the units,
reading only their objects and interfaces, after `Driver.withInstances` compiles each instance of a
generic function once in the unit of its module. The compiler targets x86-64, AArch64, RISC-V 64,
and RISC-V 32 Linux, arm64 macOS, and x86-64 Windows with Millipede's own selector, pipeline
optimiser, assembler, object writers, and verified linker, and needs no external toolchain for
Millipede's own code.

The target and ABI suites verify the generated executables across all six targets:

- `scripts/test-e2e.sh` links multi-module Core programs with Millipede's linker and with
  `gcc -nostdlib`, runs them on the host, and compares their exit status and output with the
  source semantics.
- `scripts/test-a64.sh`, `scripts/test-rv64.sh`, and `scripts/test-rv32.sh` run the same programs
  under qemu, and `scripts/test-x64-exec.sh`, `scripts/test-a64-exec.sh`,
  `scripts/test-rv64-exec.sh`, and `scripts/test-rv32-exec.sh` run differential ISA fuzz suites
  against hardware and qemu.
- `scripts/test-pe.sh` runs Windows executables under wine, and `scripts/test-macho.sh` checks
  arm64 macOS objects and executables with the LLVM tools.
- `scripts/test-abi.sh` runs compiled code against C compiled by gcc or clang in both directions on
  the Linux targets, covering integer widths, stack arguments, and hidden result pointers.

The surface language supports `UInt64`, `UInt32`, `UInt8`, `Int64`, `Int32`, `Bool`, `usize`,
byte-string literals (`"text"`, `#b"…"`, `#x"…"`), dual mutable borrows
`let (x, y) := &mut (a[i], a[j])`, struct-field slicing, `try?`, `mp codec`, per-field `Secret`
labels, and Core constant-time checking (`Core/Leakage.lean`, `Compile/CtSound.lean`).

`Millipede/Lib/` provides arenas (`Bump`, `Pool`), containers (`Map`, `Ring`, `SortedVec`,
`Links`), pure parsers (`Parser.lean`), `{ℓ : Secrecy}`-polymorphic codecs (`Codec.lean`),
CRC-32 (`Crc32.lean`), RFC 3629 UTF-8 (`Utf8.lean`), safe relative paths (`Path.lean`), Linux
system calls and reactor helpers (`Sys.lean`, `Io.lean`, `Args.lean`), and constant-time
cryptography under `Lib/Crypto/` (ChaCha20-Poly1305, BLAKE2s, HMAC, HKDF, X25519, SHA-256,
SHA-512, SHA-3/SHAKE, AES-256-CTR, Ed25519, ML-KEM-768, and ML-DSA-44/65/87 verification), all
proved against pure RFC or FIPS specifications.

`scripts/test-examples.sh` and `scripts/test-multimodule.sh` compile the example programs, link
them with `mp build`, which writes a ledger beside each executable, and run them against
references. The live examples are the following:

- `Ssh` (`sshServer` and `sshClient`), an SSH-2.0 client and server over TCP using hybrid
  `mlkem768x25519-sha256` key exchange, `ssh-ed25519` authentication, `chacha20-poly1305`
  transport encryption, jailed SFTP v3, and interactive PTY and shell forwarding, proved over
  `Headline.Holds` in `Examples/Ssh/Theorems.lean` for pre-auth filesystem confinement, KEX
  downgrade resistance, AEAD nonce monotonicity, path-jail confinement, handle-table ownership,
  key zeroization, session-bound authentication, and two-party coupling;
- `Wg` (`wg`), a WireGuard endpoint for up to 16 peers over TUN and UDP with IPv4 and IPv6
  `AllowedIPs` routing, cookie load-shedding, replay protection, roaming, timers, and rekeying in
  constant-time mode, proved against `Noise_IKpsk2` pure specs (`noise_ikpsk2_roundtrip`) and
  lifted to `Headline.Holds` (`wg_conforms`, `wg_conforms_send4_bound`, `wg_routes_conforms`,
  `wg_session_coupled`), and tested against boringtun in a Rust harness;
- `Gzip` (`gzip` and `gunzip`), a DEFLATE and gzip compressor and multi-member decompressor
  proved end to end against RFC 1951 and RFC 1952 by `gzip_encodes` and `gunzip_decodes`, and
  tested in both directions against the system `gzip`;
- `Lz4` (`lz4c` and `lz4d`), an LZ4 block and frame codec with CRC-32 proved end to end by
  `pack_unpack_frame_runtime`, `lz4c_encodes`, and `lz4d_decodes`, and tested in both directions
  against `liblz4`;
- `Features/` (`generic`, `stack`, `codec`, `reader`, `wire`, and `multi`), small multi-module
  and multi-target feature demonstrations.

## Size and build time

`scripts/loc.sh` counts lines of Lean code without blanks or comments. The compiler, which has a
budget of 150,000 lines with its proofs, holds 136,476 lines: `Compile` 46,288, `Target` 26,240,
`Backend` 18,402, `Meta` 16,609, `Object` 9,141, `Link` 8,110, `Core` 7,073, and `Translate`
4,480. The standard library (`Millipede/Lib/`, 40,834 lines), the examples (60,838 lines), and the
tests (17,852 lines) are counted apart.

The compiler is linked into shared objects so program modules wait for `MillipedeElab` rather than
compiler proofs, and `mp def` proofs elaborate asynchronously. `scripts/build-profile.sh` reports
build times and the critical path.

## Speed

`scripts/bench.sh` compiles six kernels from `Millipede/Lib/` (`crc32`, `ctEqBytes`,
`doubleRoundStep`, `chachaBlock`, `Sha256.compress`, and `Blake2s.hashInto`) and compares their
runtime and instruction counts with C versions compiled by `gcc -O1`. `crc32` runs at roughly
`1.10×` `gcc -O1`, while hash loops such as `sha256` and `blake2s` remain a target for register
allocation and loop optimisation in `Backend/`.

## Gaps

- The step bound is a denial-of-service bound rather than a tight instruction count. Each Lin step
  is bounded by twice the target's longest selected instruction pattern (`maxInstrLen`), a callee
  called inside a loop is charged per tick of the whole function, and `mp def`'s `cost` clause is
  still checked apart from `Core.Decl.sizeCost`.
- `linkUnits` accepts fixed-address C symbols, while `mp build` has no surface syntax to pass them.
- Constant-time leakage noninterference is proved over Core (`Compile/CtSound.lean`), while
  carrying leakage-trace preservation through `lower` and the backend to machine code is still in
  progress.
- `Lib/Codec.lean` reader and sticky-writer combinators are not checked under `mp.constantTime true`,
  and generic effectful functions do not yet publish `keeps`.
- Algebraic proofs of cryptographic group laws and hardness properties (Ed25519 group law and
  sign-verify completeness, X25519 Diffie–Hellman commutativity, ML-KEM bounded-noise
  decapsulation, and Poly1305 universal-hash collision bounds) remain deferred in
  `doc/agents/NEXT.md`.

## Checks

`scripts/gate.sh` builds the library, executables, examples, and tests, runs all 29 check scripts
and `scripts/audit.sh`, and records `scripts/loc.sh`. `scripts/audit.sh` fails on `sorry`,
`admit`, `axiom`, `native_decide`, or `bv_decide`, on any open claim missing from `doc/claims/`,
and on any change to the axioms checked in `Millipede/Tests/Axioms.lean`.
