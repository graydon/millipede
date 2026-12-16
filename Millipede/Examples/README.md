# The example programs

This directory holds the programs and libraries written in Millipede, one Lean module per file. A
program is a reactor, which keeps its state in one value called the root, builds it with `init` and
calls `step` on it again and again. Each function's contract is its `requires` and `ensures`
clauses, which `mp def` proves together with the function's safety. A monitor is an automaton over
the events of a program's trace, its calls to the world, and the headline theorem is the compiler's
correctness theorem, which carries facts about the source reactor to the machine's run of the
compiled program. `doc/REFERENCE.md` defines these terms in full.

Every module that defines a Millipede function ends with `mp unit`, which compiles it alone
against the interfaces of the modules it imports, so a program of several modules is linked from
units compiled one at a time. The specifications and many of the proofs are modules of plain Lean.
`Millipede/Examples.lean` imports the programs, so `lake build Millipede.Examples` builds and checks
all but fourteen modules, which the tests that use them build: `Seeded`, `CrcRecords`, and the
`Generic`, `Stack`, `MultiCite` and `MultiIdx` modules of the library `MillipedeMulti` in
`lakefile.toml`.

The files form eleven groups. Each section says what the group does, gives the role of each module
in a table, names the theorems that state what is proved, and names the scripts that run it.
`scripts/test-generated.sh` compares the statements that `mp def` and `mp prove` generate in every
module that holds them with the stored copy in `scripts/meta/generated.txt`, and
`scripts/test-examples.sh` checks that the compiled code of every module holds no body. Beyond those
two checks, a module that no script names is tested by its build, which runs its proofs and its
`#guard_msgs` tests.

## Small programs

These modules are each a small program or a check of one feature in one module.

| file | role |
|---|---|
| `Small/Basic.lean` | five small functions, four with contracts, called from C by `harness.c` and timed by `scripts/bench.sh` |
| `Small/Upper.lean` | `upper`, which copies its input in upper case, and the externs that `Http` uses too |
| `Small/CapUpper.lean` | `capUpper`, the same through capability tokens |
| `Small/Http.lean` | `http`, a minimal HTTP responder |
| `Small/Cat.lean` | `cat`, which copies a block of 4096 bytes at a time |
| `Small/Bounds.lean` | a call of a C function that returns a structure through a hidden pointer, on three targets |
| `Small/Tokens.lean` | a linear token in a reactor's root |
| `Small/Seeded.lean` | `kindOf`, `upperOf` and `verdict` with a bug each, under the right functions' names |

`scripts/test-examples.sh` runs `Basic`'s functions on the corpora `kindOf`, `capped`, `checksum`,
`isqrt` and `countAbove`, runs `upper`, `capUpper` and `http` on `scripts/examples/upper` and
`scripts/examples/http`, and copies a file of 3 MiB through `cat`. It links `Small/Seeded.lean`'s object in
place of the right functions and requires that the runs then fail. `scripts/lib/scan-seeds.sh`,
which `scripts/test-scan-seeds.sh` runs, plants a module that imports `Small/Tokens.lean` and erases its
linear instance, which the scan must report.

## Features across modules

These modules each exercise one feature of the language across module boundaries, so a caller sees
its callees only through their declarations. The table groups them by name.

| file | role |
|---|---|
| `Features/MultiA.lean`, `Features/MultiB.lean`, `Features/MultiMain.lean` | `multi`, a program of three modules, with an `inline` helper and one seen by its declaration |
| `Features/MultiImporter.lean` | what an importer sees of an imported function: its declaration, and no body |
| `Features/MultiSame.lean` | what a function sees of another function of its own module |
| `Features/MultiCiteA.lean`, `Features/MultiCiteH.lean`, `Features/MultiCiteB.lean` | a proof may cite another module's function only through its contract theorems |
| `Features/MultiIdxA.lean`, `Features/MultiIdxB.lean`, `Features/MultiIdxC.lean` | type indices, units and linear tokens across modules |
| `Features/GenericA.lean`, `Features/GenericB.lean`, `Features/GenericC.lean` | `generic`, whose generic functions are compiled once per instance in their own unit |
| `Features/StackA.lean`, `Features/StackB.lean`, `Features/StackC.lean` | `stack`, a generic stack whose instances call further instances |
| `Features/CodecA.lean`, `Features/CodecB.lean` | `codec`, generic functions over writers and cursors at a structure and at bytes |
| `Features/CursorA.lean`, `Features/CursorB.lean` | parsers over a cursor whose window only narrows |
| `Features/WireA.lean`, `Features/WireB.lean` | serialisers of DNS-style responses through writers, and `be16`, which the key-value server's protocol uses |

The functions' contracts are proved, and `Features/MultiSame.lean`, `Features/MultiImporter.lean`, `Features/MultiCiteB.lean`,
`Features/MultiIdxB.lean` and `Features/MultiIdxC.lean` check with `#guard_msgs` that the elaborator refuses what a
module may not do or see. `Millipede/Tests/Programs/GenericHeadline.lean` decides the
premises of the headline theorem for `generic`, `stack` and `codec`.

`scripts/test-multimodule.sh` builds and links `multi`, `generic`, `stack` and `codec`, checks that
an edit of a body rebuilds no importer, and builds the `MultiCite` and `MultiIdx` modules.
`scripts/test-link.sh` checks that a link of `multi` without its C object is refused and names the
missing C function. `scripts/test-examples.sh` runs the
cursor parsers and the serialisers from C on the corpora `cursor` and `wire`, and links `generic`
for each of the five targets.

## Cryptographic primitives

These modules compute ChaCha20, Poly1305 and their AEAD, BLAKE2s with HMAC and WireGuard's key
derivation, and X25519, all in constant-time mode. Three modules state RFC 8439, RFC 7693 and RFC 7748
as plain Lean over natural numbers, and the code is proved or tested against them. The modules
are these.

| file | role |
|---|---|
| `Crypto/Rfc8439.lean` | ChaCha20, Poly1305 and the AEAD as RFC 8439 specifies them |
| `Crypto/CtA.lean` | constant-time masks, selection and comparison, and the ChaCha20 block function |
| `Crypto/CtB.lean` | toy message tags checked with `CtA`'s functions through their declarations, and a send of a key that the label check refuses |
| `Crypto/AeadFacts.lean` | facts about RFC 8439 in the shapes that the loops of `Poly1305` and `Aead` need |
| `Crypto/Poly1305.lean` | Poly1305 in limbs of 26 bits |
| `Crypto/Aead.lean` | ChaCha20-Poly1305 sealing and opening |
| `Crypto/AeadProof.lean` | a sealed message opens to its plaintext |
| `Crypto/Record.lean` | a record layer that opens sealed records in place into a receive buffer |
| `Crypto/Rfc7693.lean` | BLAKE2s as RFC 7693 specifies it |
| `Crypto/Blake2s.lean` | BLAKE2s, generic over a label of secrecy |
| `Crypto/Hkdf.lean` | HMAC-BLAKE2s and WireGuard's key derivation |
| `Crypto/Rfc7748.lean` | X25519 as RFC 7748 specifies it |
| `Crypto/Field25519.lean` | arithmetic modulo `2^255 - 19` in five limbs of 51 bits |
| `Crypto/X25519.lean` | the Montgomery ladder of X25519 |

The contracts state the RFCs' functions. That of `chachaBlock` in `Crypto/CtA.lean` is the block
function, that of `polyBlock` in `Crypto/Poly1305.lean` is one block of Poly1305 modulo `2^130 - 5` by the
lemma `mulStep`, and that of `compress` in `Crypto/Blake2s.lean` is RFC 7693's compression function.
`aeadSeal` and `aeadOpen` state the RFC's sealed message and opening, from `aeadSeal_eq` and
`aeadOpen_eq` of `Crypto/AeadFacts.lean`, and `aeadSeal_opens` in `Crypto/AeadProof.lean` says that the bytes
`aeadSeal` writes open to the plaintext it was given.

The field operations of `Crypto/Field25519.lean` state their bounds and their result modulo the prime,
from `limb_product` and `mulCols`. HMAC, the key derivation, the inversion, the conversions from
and to bytes, and the ladder are tested and not proved.

`scripts/test-examples.sh` runs the corpora `aead`, `record`, `blake2s`, `hkdf` and `x25519` through
`scripts/examples/harness.c` against `scripts/examples/reference.py`, which computes them with
Python's hashlib and OpenSSL. `Millipede/Tests/Programs/Aead.lean`, `Blake2s.lean` and `X25519.lean`
check the three specifications against the RFCs' test vectors.

## WireGuard

`wg IFNAME CONFIG` is a WireGuard endpoint for up to 16 peers over UDP. It reads a configuration in
the format of `wg setconf`, opens a TUN interface or an inherited descriptor, runs the handshake in
both roles, seals and opens transport messages, routes packets by each peer's `AllowedIPs`, and
keeps the timers of the WireGuard paper. Its cryptography is that of `Crypto/Aead.lean`, `Crypto/Blake2s.lean`,
`Crypto/Hkdf.lean` and `Crypto/X25519.lean`.

The modules of the program are these, from the configuration up to the reactor.

| file | role |
|---|---|
| `Wg/WgText.lean` | spans of the configuration's text, and the values read from them: base64 keys, numbers, addresses |
| `Wg/WgConfig.lean` | the parser of the configuration file |
| `Wg/WgRoute.lean` | the routing table of every peer's networks, with a lookup by longest prefix |
| `Wg/WgNoise.lean` | the Noise IKpsk2 handshake as its initiator, over the primitives |
| `Wg/WgHandshake.lean` | the initiation written and the response checked, for the initiator |
| `Wg/WgResponder.lean` | the initiation taken and the response written, for the responder |
| `Wg/WgCookie.lean` | cookie replies, XChaCha20-Poly1305 and the two MACs of a message |
| `Wg/WgTransport.lean` | transport messages sealed and opened |
| `Wg/WgReplay.lean` | the sliding window that accepts each counter at most once |
| `Wg/WgProto.lean` | the monitor `protocol` over the program's events, and its per-peer view `peerMon` |
| `Wg/WgIo.lean` | the root and the reads of the command line, the configuration, the clock and random bytes |
| `Wg/WgSetup.lean` | the socket and the device opened, and the configuration loaded |
| `Wg/WgSend.lean` | what a peer sends: transport messages, initiations and the line that starts a session |
| `Wg/WgRecv.lean` | what a peer does with a datagram it receives |
| `Wg/WgTimers.lean` | a peer's timers: retries, rekeys and keepalives |
| `Wg/WgTable.lean` | the table of peers, and the dispatch of a datagram or a timer to one of them |
| `Wg/Wg.lean` | the reactor `wg`, its `init` and its `step` |

`wg_conforms` in `Wg/Wg.lean` carries the contracts of `wgInit` and `wgStep` to every prefix of the
compiled program's trace. The trace is accepted by the monitor `protocol` of `Wg/WgProto.lean`, which
starts a session only after the handshake messages that allow it, and lets the counters of one
session's transport messages only increase from 0 and stay below `rejectAfterMessages`, so no nonce
repeats under a session's keys. The contracts of `Wg/WgReplay.lean` say that a counter is accepted at
most once, which `keeps_after_move` supports, and the contract of `lookup` in `Wg/WgRoute.lean` says
that it gives the peer of the longest matching prefix, from `lookup_of_scanned` and
`Longest.unique`. The responder's handshake and the cookies are tested and not proved.

`scripts/test-examples.sh` runs `wg` against boringtun in the Rust harness of `scripts/examples/wg`
when cargo is installed, with three seeded links from `scripts/examples/wg/seeded.c` that must fail.
It also runs the corpora `cookie` and `noise` through the C harness `scripts/examples/harness.c`,
and requires that the seeded functions of `scripts/examples/seeded-wg.c` make them fail.
`scripts/examples/wg/tun-test.sh` runs `wg` on real TUN interfaces under sudo and is not part of the
gate.

## IPv4, UDP and CRC-32

`Net/Ipv4.lean` and `Net/Udp.lean` are a piece of a network stack, and `Net/Udp.lean` also holds the CRC-32 of
IEEE 802.3 that the LZ4 frame, gzip and `sums` use. Two small programs run over them, as the
table shows.

| file | role |
|---|---|
| `Net/Ipv4.lean` | the IPv4 header laid out as on the wire, its acceptance test and its checksum |
| `Net/Udp.lean` | the UDP header, its pseudo-header sum, and `crc32` over a table computed at elaboration |
| `Net/UdpEcho.lean` | `udpEcho PORT`, which sends each datagram back to its sender |
| `Net/CrcRecords.lean` | `crcRecords`, which writes the CRC-32 of each record of 64 bytes |

The contract of `Ipv4.plain` states the acceptance test over the header's fields, and that of
`crc32` states its result as a fold of the byte-at-a-time `crcUpdate`. The contract of `echoOnce`
in `Net/UdpEcho.lean` says that each step moves the monitor `echoProtocol` from waiting back to waiting,
or to closed when it exits.

`scripts/test-examples.sh` drives `udpEcho` with `scripts/examples/udpecho.py` over the loopback
interface, and runs `crcRecords` on the inputs of `scripts/examples/crcRecords`.
`Millipede/Tests/Programs/Network.lean` checks the CRC-32's check value, and `CostCalls.lean` and
`CostSized.lean` check the declared costs of `crc32` and of `recordCrc`, which calls it.

## LZ4

`lz4c` compresses standard input into a frame of LZ4 blocks, and `lz4d` decompresses it, each
holding one block of up to 65536 bytes in its root. The block codec is proved against a
specification of the block format, in these modules.

| file | role |
|---|---|
| `Lz4/Lz4Spec.lean` | the block format as plain Lean: sequences, their bytes, and what a block decompresses to |
| `Lz4/Lz4SpecFacts.lean` | facts of the specification that the proofs of the decoder and the encoder use |
| `Lz4/Lz4DecodeProof.lean` | the decoder as a machine over the parts of a sequence |
| `Lz4/Lz4Decode.lean` | the block decoder `decodeBlock` |
| `Lz4/Lz4EncodeProof.lean` | the facts behind the encoder's loop invariant and size bound |
| `Lz4/Lz4Encode.lean` | the greedy block encoder `encodeBlock` |
| `Lz4/Lz4RoundTrip.lean` | the round trip of the two |
| `Lz4/Lz4Frame.lean` | the frame's header, blocks and CRC-32 trailer |
| `Lz4/Lz4.lean` | the reactors `lz4c` and `lz4d` |

The contract of `decodeBlock` says that it computes exactly `Spec.decompress`, for every input. The
contract of `encodeBlock` says that an output with the room of `Spec.compressBound` is enough and
that the block it writes is well formed and decodes to the input. `encode_decode` in
`Lz4/Lz4RoundTrip.lean` joins them: a block that `encodeBlock` wrote decompresses to its input.

`scripts/test-examples.sh` sends each file of the corpus that `scripts/examples/lz4ref.py` writes
through `lz4c` and then `lz4d`, compares frames with liblz4 when it is installed, and checks that
corrupted frames end `lz4d` with a status and never a signal. `Millipede/Tests/Programs/Lz4.lean`
checks the decoder's precondition.

## gzip and DEFLATE

`gunzip` decompresses a gzip file from standard input, and `gzip` compresses standard input into a
gzip file of one member, with fixed Huffman codes. The compressor finds matches with `matchLength` of
`Lz4/Lz4Encode.lean`, and `gunzip` checks and `gzip` writes the CRC-32 of `Net/Udp.lean`. The modules are
these.

| file | role |
|---|---|
| `Gzip/Huffman.lean` | canonical Huffman codes, decoded with a table of nine bits |
| `Gzip/Inflate.lean` | the DEFLATE decoder `inflate`, one part of a stream per call |
| `Gzip/Deflate.lean` | the compressor `packBlock`, one DEFLATE block at a time |
| `Gzip/Gzip.lean` | the gzip container: `readMember`, trailers and the window |
| `Gzip/GzipTool.lean` | the reactors `gunzip` and `gzip` |
| `Gzip/DeflateSpec.lean` | RFC 1951 as plain Lean: decoding a stream of bits, and writing blocks |
| `Gzip/GzipSpec.lean` | RFC 1952 as plain Lean: a member's header, body, CRC-32 and length |
| `Gzip/DeflateEncodeProof.lean` | fixed and stored blocks a compressor writes decode to their tokens |
| `Gzip/DeflateWriteProof.lean` | the bit writer's contracts as bits appended to the stream |
| `Gzip/GzipEncodeProof.lean` | CRC-32 equivalence, RFC 1952 member decoding and the gzip trace invariant |

The decoder and the reader are proved safe on every input. The precondition of `inflate` bounds
only the room in the window and says nothing of the bytes, and `readMember` has none. On the
writing side, `Spec.inflate_stream` proves that a stream of fixed and stored blocks whose tokens
are valid decodes by the specification to what the tokens expand to, and the contracts of
`putSymbol` and `putCopy` that they write the specification's bits of a literal and of a copy.
`fixedBlock`, `storedBlock`, `packBlock`, and `finishStream` meet the block-stream specification,
`crc32_of_crcFold` equates `Udp.crcFold` to `Spec.crc32`, and `gzip_encodes` proves that every
emitted stream of the `gzip` reactor decodes by `Spec.gunzip` to standard input and satisfies
`Spec.MemberWellFormed`. No theorem yet joins `inflate` or `readMember` to the specification.

`scripts/test-examples.sh` sends each file that `scripts/examples/gzipcorpus.py` writes through the
system's gzip and these programs in both directions, and checks that corrupted files make `gunzip`
exit with 1 or 2. A seeded `verdict` of `Small/Seeded.lean` that accepts every trailer must be caught.
`Millipede/Tests/Programs/Deflate.lean` checks the preconditions and the tables against RFC 1951.

## Checksums

`sums` reads a file a block at a time and writes its CRC-32, Adler-32, 64-bit FNV-1a hash and
length in hexadecimal. It is linked from ten modules, four of them from `Millipede/Lib`, `Net/Ipv4.lean`,
`Net/Udp.lean`, and these four.

| file | role |
|---|---|
| `Sums/SumAdler.lean` | Adler-32 over a slice |
| `Sums/SumFnv.lean` | FNV-1a over a slice |
| `Sums/SumHex.lean` | a word written in hexadecimal to a buffered output |
| `Sums/Sums.lean` | the reactor `sums` |

Their functions have no `ensures` clause, so what is proved of them is their safety.
`scripts/test-examples.sh` runs `sums` on the inputs of `scripts/examples/sums` and on a file of
3 MiB against `reference.py`.

## Small servers

Five pairs of modules build small servers, each pair placing a library in one module and its user,
which sees the library through its declarations, in the other.

| file | role |
|---|---|
| `Servers/LineProto.lean` | the protocol of a line server as a monitor, and the externs it reaches the world through |
| `Servers/LineServer.lean` | `lineServer`, which answers each line with its length |
| `Servers/Sessions.lean` | a table of eight sessions with atomic `insert`, `update` and `remove` |
| `Servers/SessionServer.lean` | a request handler over the table, itself atomic |
| `Servers/ConnA.lean` | one connection of a server, whose state is a guarded field shaped like TCP's |
| `Servers/ConnB.lean` | a server that keeps a table of eight connections |
| `Servers/TimerA.lean` | a scheduler of a ready `Ring` and a `SortedVec` of timers |
| `Servers/TimerB.lean` | the reactors `timer` and `timerRun` over the scheduler |
| `Servers/MeterLog.lean` | a log writer whose `logRecord` declares a budget of four events |
| `Servers/Meter.lean` | `meter`, which counts bytes by kind and logs them within a budget per step |

`lineServer_conforms` in `Servers/LineServer.lean` says that the protocol accepts every prefix of the
compiled program's trace, and `protocol_run_writes` of `Servers/LineProto.lean` lets a caller read the
monitor's run from the contract of `writeCount` alone.

The other pairs prove invariants of a table or a root. `handle_keeps` in `Servers/SessionServer.lean` says
that every request keeps the table's invariant, and `timer_preserves` in `Servers/TimerB.lean` that every
piece of work names a valid connection. `closed_stays`, `id_fresh` and `config_frozen` in
`Servers/ConnB.lean` read three facts from the step's relation across any number of steps.

`meterStep` declares at most 16 log events a step, which `Link.Headline.events_within` carries to
the machine, and `Servers/Meter.lean` checks that a loop over `logRecord` that exceeds its budget is
refused.

`scripts/test-examples.sh` runs `lineServer` on the inputs of `scripts/examples/lineServer`, and
`scripts/test-multimodule.sh` builds the timer modules and runs `timerRun`. The others are tested by
their builds.

## The LRU cache

`Lru.Cache` caches word values under word keys in 16 slots, built from the `Map` and `Links`
containers of `Millipede/Lib`. Two programs of their own run it, and it is the store of the
key-value server of the next section. The modules are these.

| file | role |
|---|---|
| `Lru/LruModel.lean` | the model of an LRU cache of 16 entries over lists |
| `Lru/LruCache.lean` | the cache, its invariant `Cache.Inv`, `Cache.lookup` and `Cache.put` |
| `Lru/LruRefine.lean` | the cache refines the model |
| `Lru/LruServer.lean` | the program `lru`, which serves batches of requests from the cache |
| `Lru/LruDemo.lean` | the program `lruDemo`, a fixed run that exits with 120 |

`Cache.put_refines`, `Cache.lookup_refines` and `Cache.clear_refines` in `Lru/LruRefine.lean` say that
each operation on a cache that meets `Cache.Inv` gives the cache whose view is what the model's
operation gives. `lru_establishes` and `lru_preserves` in `Lru/LruServer.lean` prove the program's
invariant, and `lru_refines` says that the outboxes of a run hold what an empty model answers to the
requests in order.

`scripts/test-multimodule.sh` builds `Lru/LruCache.lean`, `Lru/LruDemo.lean` and `Lru/LruServer.lean` and runs
`lruDemo`, and `Millipede/Tests/Programs/MapLinks.lean` cites `lru_establishes` and
`lru_preserves`.

## The key-value server

`kv` serves a binary protocol of framed requests over standard input and output, with a store of
16 entries evicted least recently used, and `kvClient` drives it with eleven requests and checks
each response. The server is proved to conform to its protocol and to answer as a model does, in
these modules.

| file | role |
|---|---|
| `Kv/KvModel.lean` | the model of the server over lists: the store, `Spec.serve` and the frames of a stream |
| `Kv/KvProto.lean` | the codec of requests and responses, and the global protocol `kvGlobal` with its two projections |
| `Kv/KvStore.lean` | the store over the LRU cache of `Lru/LruCache.lean`, refining the model |
| `Kv/KvWire.lean` | the monitor `Spec.wire` of the server's bytes as the model's responses |
| `Kv/KvServer.lean` | the reactor `kv` |
| `Kv/KvServes.lean` | the theorem that `kv` answers as the model does |
| `Kv/KvClient.lean` | the reactor `kvClient` |
| `Kv/KvSession.lean` | the server and the client together |

`kv_conforms` in `Kv/KvServer.lean` and `kvClient_conforms` in `Kv/KvClient.lean` say that every prefix of
each compiled program's trace is accepted by that party's projection of `kvGlobal`. `kv_serves` in
`Kv/KvServes.lean` says that the bytes `kv` writes are the model's answers to the requests it reads,
through `wire_stream` of `Kv/KvWire.lean`. `kv_session` in `Kv/KvSession.lean` joins the two parties, so
when the channel delivers each direction's bytes in order, the bytes they send merge into a
transcript that `kvGlobal` accepts, by `kv_coupled`, `kvGlobal_oneSpeaker` and `kvGlobal_endsFinal`.
`basic_answers` and `lru_answers` of `Kv/KvModel.lean` check the model on two cases of the corpus.

`scripts/test-examples.sh` runs `kv` on the inputs of `scripts/examples/kv` against
`reference.py`, and runs `kvClient` against `kv` through `scripts/examples/kvpair.py`.
`Millipede/Tests/Programs/Kv.lean` and `KvSession.lean` test the monitors.

## A layout by project

The modules could move into a directory per project, as the table below gives them. Each file keeps
its name, so the module `Millipede.Examples.M` of a directory `D` becomes `Millipede.Examples.D.M`,
and every namespace stays as it is, so no declaration, symbol or test of a program's output changes.
A name such as `Lz4/Lz4Decode.lean` repeats its directory, which keeps every file name unique and the
rewrite of references unambiguous.

| current file | new path | new module |
|---|---|---|
| `Wg.lean` | `Wg/Wg.lean` | `Millipede.Examples.Wg.Wg` |
| `WgConfig.lean` | `Wg/WgConfig.lean` | `Millipede.Examples.Wg.WgConfig` |
| `WgCookie.lean` | `Wg/WgCookie.lean` | `Millipede.Examples.Wg.WgCookie` |
| `WgHandshake.lean` | `Wg/WgHandshake.lean` | `Millipede.Examples.Wg.WgHandshake` |
| `WgIo.lean` | `Wg/WgIo.lean` | `Millipede.Examples.Wg.WgIo` |
| `WgNoise.lean` | `Wg/WgNoise.lean` | `Millipede.Examples.Wg.WgNoise` |
| `WgProto.lean` | `Wg/WgProto.lean` | `Millipede.Examples.Wg.WgProto` |
| `WgRecv.lean` | `Wg/WgRecv.lean` | `Millipede.Examples.Wg.WgRecv` |
| `WgReplay.lean` | `Wg/WgReplay.lean` | `Millipede.Examples.Wg.WgReplay` |
| `WgResponder.lean` | `Wg/WgResponder.lean` | `Millipede.Examples.Wg.WgResponder` |
| `WgRoute.lean` | `Wg/WgRoute.lean` | `Millipede.Examples.Wg.WgRoute` |
| `WgSend.lean` | `Wg/WgSend.lean` | `Millipede.Examples.Wg.WgSend` |
| `WgSetup.lean` | `Wg/WgSetup.lean` | `Millipede.Examples.Wg.WgSetup` |
| `WgTable.lean` | `Wg/WgTable.lean` | `Millipede.Examples.Wg.WgTable` |
| `WgText.lean` | `Wg/WgText.lean` | `Millipede.Examples.Wg.WgText` |
| `WgTimers.lean` | `Wg/WgTimers.lean` | `Millipede.Examples.Wg.WgTimers` |
| `WgTransport.lean` | `Wg/WgTransport.lean` | `Millipede.Examples.Wg.WgTransport` |
| `Rfc8439.lean` | `Crypto/Rfc8439.lean` | `Millipede.Examples.Crypto.Rfc8439` |
| `CtA.lean` | `Crypto/CtA.lean` | `Millipede.Examples.Crypto.CtA` |
| `CtB.lean` | `Crypto/CtB.lean` | `Millipede.Examples.Crypto.CtB` |
| `AeadFacts.lean` | `Crypto/AeadFacts.lean` | `Millipede.Examples.Crypto.AeadFacts` |
| `Poly1305.lean` | `Crypto/Poly1305.lean` | `Millipede.Examples.Crypto.Poly1305` |
| `Aead.lean` | `Crypto/Aead.lean` | `Millipede.Examples.Crypto.Aead` |
| `AeadProof.lean` | `Crypto/AeadProof.lean` | `Millipede.Examples.Crypto.AeadProof` |
| `Record.lean` | `Crypto/Record.lean` | `Millipede.Examples.Crypto.Record` |
| `Rfc7693.lean` | `Crypto/Rfc7693.lean` | `Millipede.Examples.Crypto.Rfc7693` |
| `Blake2s.lean` | `Crypto/Blake2s.lean` | `Millipede.Examples.Crypto.Blake2s` |
| `Hkdf.lean` | `Crypto/Hkdf.lean` | `Millipede.Examples.Crypto.Hkdf` |
| `Rfc7748.lean` | `Crypto/Rfc7748.lean` | `Millipede.Examples.Crypto.Rfc7748` |
| `Field25519.lean` | `Crypto/Field25519.lean` | `Millipede.Examples.Crypto.Field25519` |
| `X25519.lean` | `Crypto/X25519.lean` | `Millipede.Examples.Crypto.X25519` |
| `Lz4Spec.lean` | `Lz4/Lz4Spec.lean` | `Millipede.Examples.Lz4.Lz4Spec` |
| `Lz4SpecFacts.lean` | `Lz4/Lz4SpecFacts.lean` | `Millipede.Examples.Lz4.Lz4SpecFacts` |
| `Lz4DecodeProof.lean` | `Lz4/Lz4DecodeProof.lean` | `Millipede.Examples.Lz4.Lz4DecodeProof` |
| `Lz4Decode.lean` | `Lz4/Lz4Decode.lean` | `Millipede.Examples.Lz4.Lz4Decode` |
| `Lz4EncodeProof.lean` | `Lz4/Lz4EncodeProof.lean` | `Millipede.Examples.Lz4.Lz4EncodeProof` |
| `Lz4Encode.lean` | `Lz4/Lz4Encode.lean` | `Millipede.Examples.Lz4.Lz4Encode` |
| `Lz4RoundTrip.lean` | `Lz4/Lz4RoundTrip.lean` | `Millipede.Examples.Lz4.Lz4RoundTrip` |
| `Lz4Frame.lean` | `Lz4/Lz4Frame.lean` | `Millipede.Examples.Lz4.Lz4Frame` |
| `Lz4.lean` | `Lz4/Lz4.lean` | `Millipede.Examples.Lz4.Lz4` |
| `Huffman.lean` | `Gzip/Huffman.lean` | `Millipede.Examples.Gzip.Huffman` |
| `Inflate.lean` | `Gzip/Inflate.lean` | `Millipede.Examples.Gzip.Inflate` |
| `Deflate.lean` | `Gzip/Deflate.lean` | `Millipede.Examples.Gzip.Deflate` |
| `Gzip.lean` | `Gzip/Gzip.lean` | `Millipede.Examples.Gzip.Gzip` |
| `GzipTool.lean` | `Gzip/GzipTool.lean` | `Millipede.Examples.Gzip.GzipTool` |
| `DeflateSpec.lean` | `Gzip/DeflateSpec.lean` | `Millipede.Examples.Gzip.DeflateSpec` |
| `GzipSpec.lean` | `Gzip/GzipSpec.lean` | `Millipede.Examples.Gzip.GzipSpec` |
| `DeflateEncodeProof.lean` | `Gzip/DeflateEncodeProof.lean` | `Millipede.Examples.Gzip.DeflateEncodeProof` |
| `DeflateWriteProof.lean` | `Gzip/DeflateWriteProof.lean` | `Millipede.Examples.Gzip.DeflateWriteProof` |
| `GzipEncodeProof.lean` | `Gzip/GzipEncodeProof.lean` | `Millipede.Examples.Gzip.GzipEncodeProof` |
| `KvModel.lean` | `Kv/KvModel.lean` | `Millipede.Examples.Kv.KvModel` |
| `KvProto.lean` | `Kv/KvProto.lean` | `Millipede.Examples.Kv.KvProto` |
| `KvStore.lean` | `Kv/KvStore.lean` | `Millipede.Examples.Kv.KvStore` |
| `KvWire.lean` | `Kv/KvWire.lean` | `Millipede.Examples.Kv.KvWire` |
| `KvServer.lean` | `Kv/KvServer.lean` | `Millipede.Examples.Kv.KvServer` |
| `KvServes.lean` | `Kv/KvServes.lean` | `Millipede.Examples.Kv.KvServes` |
| `KvClient.lean` | `Kv/KvClient.lean` | `Millipede.Examples.Kv.KvClient` |
| `KvSession.lean` | `Kv/KvSession.lean` | `Millipede.Examples.Kv.KvSession` |
| `LruModel.lean` | `Lru/LruModel.lean` | `Millipede.Examples.Lru.LruModel` |
| `LruCache.lean` | `Lru/LruCache.lean` | `Millipede.Examples.Lru.LruCache` |
| `LruRefine.lean` | `Lru/LruRefine.lean` | `Millipede.Examples.Lru.LruRefine` |
| `LruServer.lean` | `Lru/LruServer.lean` | `Millipede.Examples.Lru.LruServer` |
| `LruDemo.lean` | `Lru/LruDemo.lean` | `Millipede.Examples.Lru.LruDemo` |
| `Ipv4.lean` | `Net/Ipv4.lean` | `Millipede.Examples.Net.Ipv4` |
| `Udp.lean` | `Net/Udp.lean` | `Millipede.Examples.Net.Udp` |
| `UdpEcho.lean` | `Net/UdpEcho.lean` | `Millipede.Examples.Net.UdpEcho` |
| `CrcRecords.lean` | `Net/CrcRecords.lean` | `Millipede.Examples.Net.CrcRecords` |
| `Sums.lean` | `Sums/Sums.lean` | `Millipede.Examples.Sums.Sums` |
| `SumAdler.lean` | `Sums/SumAdler.lean` | `Millipede.Examples.Sums.SumAdler` |
| `SumFnv.lean` | `Sums/SumFnv.lean` | `Millipede.Examples.Sums.SumFnv` |
| `SumHex.lean` | `Sums/SumHex.lean` | `Millipede.Examples.Sums.SumHex` |
| `LineProto.lean` | `Servers/LineProto.lean` | `Millipede.Examples.Servers.LineProto` |
| `LineServer.lean` | `Servers/LineServer.lean` | `Millipede.Examples.Servers.LineServer` |
| `Sessions.lean` | `Servers/Sessions.lean` | `Millipede.Examples.Servers.Sessions` |
| `SessionServer.lean` | `Servers/SessionServer.lean` | `Millipede.Examples.Servers.SessionServer` |
| `ConnA.lean` | `Servers/ConnA.lean` | `Millipede.Examples.Servers.ConnA` |
| `ConnB.lean` | `Servers/ConnB.lean` | `Millipede.Examples.Servers.ConnB` |
| `TimerA.lean` | `Servers/TimerA.lean` | `Millipede.Examples.Servers.TimerA` |
| `TimerB.lean` | `Servers/TimerB.lean` | `Millipede.Examples.Servers.TimerB` |
| `Meter.lean` | `Servers/Meter.lean` | `Millipede.Examples.Servers.Meter` |
| `MeterLog.lean` | `Servers/MeterLog.lean` | `Millipede.Examples.Servers.MeterLog` |
| `Basic.lean` | `Small/Basic.lean` | `Millipede.Examples.Small.Basic` |
| `Bounds.lean` | `Small/Bounds.lean` | `Millipede.Examples.Small.Bounds` |
| `Tokens.lean` | `Small/Tokens.lean` | `Millipede.Examples.Small.Tokens` |
| `Seeded.lean` | `Small/Seeded.lean` | `Millipede.Examples.Small.Seeded` |
| `Cat.lean` | `Small/Cat.lean` | `Millipede.Examples.Small.Cat` |
| `Upper.lean` | `Small/Upper.lean` | `Millipede.Examples.Small.Upper` |
| `CapUpper.lean` | `Small/CapUpper.lean` | `Millipede.Examples.Small.CapUpper` |
| `Http.lean` | `Small/Http.lean` | `Millipede.Examples.Small.Http` |
| `MultiA.lean` | `Features/MultiA.lean` | `Millipede.Examples.Features.MultiA` |
| `MultiB.lean` | `Features/MultiB.lean` | `Millipede.Examples.Features.MultiB` |
| `MultiMain.lean` | `Features/MultiMain.lean` | `Millipede.Examples.Features.MultiMain` |
| `MultiImporter.lean` | `Features/MultiImporter.lean` | `Millipede.Examples.Features.MultiImporter` |
| `MultiSame.lean` | `Features/MultiSame.lean` | `Millipede.Examples.Features.MultiSame` |
| `MultiCiteA.lean` | `Features/MultiCiteA.lean` | `Millipede.Examples.Features.MultiCiteA` |
| `MultiCiteB.lean` | `Features/MultiCiteB.lean` | `Millipede.Examples.Features.MultiCiteB` |
| `MultiCiteH.lean` | `Features/MultiCiteH.lean` | `Millipede.Examples.Features.MultiCiteH` |
| `MultiIdxA.lean` | `Features/MultiIdxA.lean` | `Millipede.Examples.Features.MultiIdxA` |
| `MultiIdxB.lean` | `Features/MultiIdxB.lean` | `Millipede.Examples.Features.MultiIdxB` |
| `MultiIdxC.lean` | `Features/MultiIdxC.lean` | `Millipede.Examples.Features.MultiIdxC` |
| `GenericA.lean` | `Features/GenericA.lean` | `Millipede.Examples.Features.GenericA` |
| `GenericB.lean` | `Features/GenericB.lean` | `Millipede.Examples.Features.GenericB` |
| `GenericC.lean` | `Features/GenericC.lean` | `Millipede.Examples.Features.GenericC` |
| `StackA.lean` | `Features/StackA.lean` | `Millipede.Examples.Features.StackA` |
| `StackB.lean` | `Features/StackB.lean` | `Millipede.Examples.Features.StackB` |
| `StackC.lean` | `Features/StackC.lean` | `Millipede.Examples.Features.StackC` |
| `CodecA.lean` | `Features/CodecA.lean` | `Millipede.Examples.Features.CodecA` |
| `CodecB.lean` | `Features/CodecB.lean` | `Millipede.Examples.Features.CodecB` |
| `CursorA.lean` | `Features/CursorA.lean` | `Millipede.Examples.Features.CursorA` |
| `CursorB.lean` | `Features/CursorB.lean` | `Millipede.Examples.Features.CursorB` |
| `WireA.lean` | `Features/WireA.lean` | `Millipede.Examples.Features.WireA` |
| `WireB.lean` | `Features/WireB.lean` | `Millipede.Examples.Features.WireB` |

### References to a module

A module is named by its path or its module name in more places than its importers, so `git mv` and
a rewrite of the `import` lines are not enough. The references fall into these kinds.

- The imports, `public import` and `import all` included, in the examples, in
  `Millipede/Examples.lean`, in the tests of `Millipede/Tests` and in Lean text that the scripts
  write with `printf` or a here-document.
- The roots of the library `MillipedeMulti` in `lakefile.toml`, which name sixteen modules.
- The `units [...]` list of each `mp program`, which names the modules a program links, in 18
  examples and in `doc/REFERENCE.md`.
- `mp emit` and `lake build` in `scripts/test-examples.sh`, `scripts/test-multimodule.sh`,
  `scripts/test-link.sh`, `scripts/bench.sh` and `scripts/test-elab-time.sh`, and the `.interface`
  constant that `mp unit` names after its module, which `MultiImporter.lean`,
  `Millipede/Tests/Programs/CostCalls.lean` and `CostSized.lean` read.
- In `scripts/test-multimodule.sh`, the loops that build `Millipede.Examples.$module` from a list of
  bare names, the variable `olean` that holds the directory of the `Multi` and `Generic` oleans, the
  regular expressions that read Lake's `Built` lines, and the name literals passed to `findUnit?`.
- The shell glob `Millipede/Examples/*.lean` in `scripts/test-examples.sh`, which checks every
  example's `.ir` file and would match nothing after the move.
- Paths of the form `Millipede/Examples/M.lean` and `Examples/M.lean` in module docs, comments of
  the C and Python files in `scripts/examples`, and the documents of `doc`.
- `scripts/meta/generated.txt`, whose private names `_private.Millipede.Examples.M.0...` and hashes
  hold the module's name, so it is stored again with `scripts/test-generated.sh --update` rather
  than rewritten.

The namespaces need no change. A program's name, such as `Millipede.Examples.Lz4.lz4c`, and the C
symbols that `harness.c` and `objcopy` name are declarations, and an `open` names a namespace, so the
rewrite leaves them alone. The difficulty is that `Millipede.Examples.Lz4`, `.Wg`, `.Udp`, `.Cat`
and others are both a module and a namespace, so a blind substitution of module names breaks every
`open` and every program name, and the rewrite has to tell the two apart by context.

### The move script

`scripts/examples/move-by-project.sh` performs the move of the table. It moves each file with
`git mv`, then rewrites module names in the contexts listed above and wherever they stand in
backticks or double quotes, and paths wherever they start with `Examples/`. A word of its table
that ends in `*`, such as `Wg*`, takes every module with that prefix, so modules added to a project
later move with it. It leaves the top-level `README.md` and `NEWS.md`, this file and
`scripts/meta/generated.txt` alone.

`scripts/test-multimodule.sh` and `scripts/lib/scan-seeds.sh` are guard files, which
`scripts/lib/commit-guard.sh` lets only the Edit and Write tools change. The script rewrites copies
of them and prints the patch of their changes, which a person or an agent then makes with those
tools.

In a clone of the repository at the commit that added this file, the script moved 107 modules,
rewrote 167 files and wrote the patch of two guard files. No reference to an old module name then
remained outside a namespace, an `open` or a declaration, and `lake build` of `Millipede.Examples`,
`MillipedeMulti`, `Seeded` and `CrcRecords` passed. The tests in `Millipede/Tests/Programs` and the
scripts were not run on the moved tree.
