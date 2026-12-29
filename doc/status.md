# Status

The headline theorem, `Millipede.Link.Headline.Statement`, says that the executable a target
builds from a program behaves as the program does. The machine never gets stuck, its traces of
extern calls match the source's, and it keeps the declared bounds on stack and instructions.

Six targets prove the headline theorem: x86-64, AArch64, RISC-V 64, and RISC-V 32 Linux, arm64
macOS, and x86-64 Windows. Their theorems are `Millipede.Link.Compose.x64_headline`,
`a64_headline`, `rv64_headline`, `rv32_headline`, `a64_macos_headline`, and
`x64_windows_headline`. All six targets also prove the C-calling form, via `x64_cheadline`,
`a64_cheadline`, `rv64_cheadline`, `rv32_cheadline`, `a64_macos_cheadline`, and
`x64_windows_cheadline`.

All twelve headline and C-headline theorems depend only on Lean's three standard axioms,
`propext`, `Classical.choice`, and `Quot.sound`. The repository contains zero `bv_decide` uses
and zero open claims. `doc/PROOFS.md` describes the proofs, and `doc/claims/` records the claim
status by area.

## End-to-end compilation

The compiler works one module at a time. `Millipede.Driver.compileUnit` compiles one module
against the declarations of the functions it imports, and `Millipede.Link.linkUnits` links the
units from their objects and interfaces alone. Before linking, `Driver.withInstances` compiles
each generic function instance once in the unit of its defining module. All six targets use
Millipede's own selector, pipeline optimiser, assembler, object writers, and verified linker, so
Millipede code needs no external toolchain.

The target and ABI suites verify generated executables across all six targets.

- `scripts/test-e2e.sh` links multi-module Core programs with Millipede's linker and with
  `gcc -nostdlib`, runs them on the host, and compares their exit status and output with the
  source semantics.
- `scripts/test-a64.sh`, `scripts/test-rv64.sh`, and `scripts/test-rv32.sh` run the same programs
  under qemu.
- `scripts/test-x64-exec.sh`, `scripts/test-a64-exec.sh`, `scripts/test-rv64-exec.sh`, and
  `scripts/test-rv32-exec.sh` run differential ISA fuzz suites against hardware and qemu.
- `scripts/test-pe.sh` runs Windows executables under wine, and `scripts/test-macho.sh` checks
  arm64 macOS objects and executables with the LLVM tools.
- `scripts/test-abi.sh` runs compiled code against C compiled by gcc or clang in both directions
  on the Linux targets, checking integer widths, stack arguments, and hidden result pointers.

The surface language supports `UInt64`, `UInt32`, `UInt8`, `Int64`, `Int32`, `Bool`, and `usize`.
It also supports byte-string literals, dual mutable borrows `let (x, y) := &mut (a[i], a[j])`,
struct-field slicing, `try?`, `mp codec`, per-field `Secret` labels, and Core constant-time
checking.

`Millipede/Lib/` provides arenas, fixed-size containers, pure parsers, secrecy-polymorphic codecs,
CRC-32, RFC 3629 UTF-8, safe relative paths, and Linux system-call and reactor helpers.
`Millipede/Lib/Crypto/` adds constant-time ChaCha20-Poly1305, BLAKE2s, HMAC, HKDF, X25519,
SHA-256, SHA-512, SHA-3 and SHAKE, AES-256-CTR, Ed25519, ML-KEM-768, and ML-DSA-44/65/87
verification, all proved against pure RFC or FIPS specifications.

## Example programs

`scripts/test-examples.sh` and `scripts/test-multimodule.sh` compile the example programs, link
them with `mp build`, write a ledger beside each executable, and run them against references. The
live examples are the following.

- `Ssh` provides `sshServer` and `sshClient`, an SSH-2.0 client and server over TCP with hybrid
  `mlkem768x25519-sha256` key exchange, `ssh-ed25519` authentication, `chacha20-poly1305`
  transport encryption, jailed SFTP v3, and interactive PTY and shell forwarding.
  `Examples/Ssh/Theorems.lean` lifts pre-auth filesystem confinement, KEX downgrade resistance,
  AEAD nonce monotonicity, path-jail confinement, handle-table ownership, key zeroization,
  session-bound authentication, and two-party coupling onto `Headline.Holds`.
- `Wg` provides `wg`, a constant-time WireGuard endpoint for up to 16 peers over TUN and UDP with
  IPv4 and IPv6 `AllowedIPs` routing, cookie load-shedding, replay protection, roaming, timers,
  and rekeying. Its theorems prove `Noise_IKpsk2` pure-spec refinement via
  `noise_ikpsk2_roundtrip` and lift protocol conformance, routing, and two-peer coupling onto
  `Headline.Holds` via `wg_conforms`, `wg_conforms_send4_bound`, `wg_routes_conforms`, and
  `wg_session_coupled`, while a Rust harness tests `wg` against boringtun.
- `Gzip` provides `gzip` and `gunzip`, a DEFLATE and gzip compressor and multi-member
  decompressor. Both are proved end to end against RFC 1951 and RFC 1952 by `gzip_encodes` and
  `gunzip_decodes`, and tested in both directions against the system `gzip`.
- `Lz4` provides `lz4c` and `lz4d`, an LZ4 block and frame codec with CRC-32. Both are proved end
  to end by `pack_unpack_frame_runtime`, `lz4c_encodes`, and `lz4d_decodes`, and tested in both
  directions against `liblz4`.
- `Features/` holds small multi-module and multi-target demonstrations covering generics, stack
  bounds, codecs, readers, wire writers, and separate compilation.

## Size and build time

`scripts/loc.sh` counts lines of Lean code without blanks or comments. The compiler holds 136,476
lines against its 150,000-line budget: `Compile` has 46,288, `Target` 26,240, `Backend` 18,402,
`Meta` 16,609, `Object` 9,141, `Link` 8,110, `Core` 7,073, and `Translate` 4,480. The standard
library holds 40,834 lines, the examples hold 60,838 lines, and the tests hold 17,852 lines.

The compiler links into shared objects so program modules wait for `MillipedeElab` instead of
compiler proofs, and `mp def` proofs elaborate asynchronously. `scripts/build-profile.sh` reports
build times and the critical path.

## Speed

`scripts/bench.sh` compiles six kernels from `Millipede/Lib/`, namely `crc32`, `ctEqBytes`,
`doubleRoundStep`, `chachaBlock`, `Sha256.compress`, and `Blake2s.hashInto`, and compares their
runtime and instruction counts with C versions compiled by `gcc -O1`. `crc32` runs at roughly
`1.10×` `gcc -O1`, while hash loops such as `sha256` and `blake2s` remain a focus for register
allocation and loop optimisation in `Backend/`.

## Open gaps

The following gaps remain open.

- The step bound is a denial-of-service bound instead of a tight instruction count. Each Lin step
  is bounded by twice the target's longest selected instruction pattern, a callee called inside a
  loop is charged per tick of the whole function, and `mp def`'s `cost` clause is checked apart
  from `Core.Decl.sizeCost`.
- `linkUnits` accepts fixed-address C symbols, while `mp build` has no surface syntax to pass
  them.
- Constant-time leakage noninterference is proved over Core in `Compile/CtSound.lean`, while
  carrying leakage-trace preservation through `lower` and the backend to machine code is still in
  progress.
- `Lib/Codec.lean` reader and sticky-writer combinators are not checked under
  `mp.constantTime true`, and generic effectful functions do not yet publish `keeps`.
- Algebraic proofs of cryptographic group laws and hardness properties remain deferred in
  `doc/agents/NEXT.md`.

## Checks

`scripts/gate.sh` runs the build, all 27 `scripts/test-*.sh` scripts, and `scripts/audit.sh`, 29
checks in all, and records line counts with `scripts/loc.sh`. `scripts/audit.sh` fails on
`sorry`, `admit`, `axiom`, `native_decide`, and `bv_decide` outside target encoding files, on any
open claim missing from `doc/claims/`, and on any change to the axioms pinned in
`Millipede/Tests/Axioms.lean`. `Millipede/Tests/Axioms.lean` currently pins ten of the twelve
headline and C-headline theorems, while `a64_macos_headline` and `a64_macos_cheadline` remain to
be added there.
