# The example programs

These notes cover the choices in the larger examples under `Millipede/Examples/`: what each proves,
what is only tested, and the shapes the automation forced. `doc/status.md` lists which other
implementations each is tested against.

## LZ4

- The decoder is one loop over the input bytes with a state number, because a generic function's
  declared cost multiplies nested loop limits and only a flat loop gives a cost linear in the input.
  A match's copy is the one nested loop, of 19 or 255 bytes per input byte. It is generic in the
  input size `n` and output size `m`, and writes the whole array `&mut (Arr UInt8 m)`.
- The decoder's state numbers the parts of a sequence with the `UInt64` constants of
  `Decoder.Part`, not an enum. With an enum and a `match` in `stepByte`, the facts of
  `Lz4DecodeProof.lean` took 7 seconds rather than 25, but `stepByte`'s generated `safe` and
  `contract` bridges case on the enum field of `Vars` once for each of the six callees, about 14
  seconds each, so `stepByte` took 33 seconds.
- The format's numbers are named `abbrev`s at the top of `Lz4Spec.lean`, from the document:
  `nibbleMax` (`RUN_MASK`), `minMatch` (`MINMATCH`), `lastLiterals`, `matchLimit` (`MFLIMIT`),
  `extMore`, `offsetLimit` and `blockMax`. The definitions of `Spec` keep numerals, which the
  proofs' arithmetic reads; a body's use of a name is replaced by its number, so a proof of code
  that uses one is unchanged, and a contract that names one is proved with the name unfolded.
- The decoder tests before each write that the writer has room and that the offset reaches back no
  further than what it has written, so an overlapping match copies the byte just written, and
  `decodeBlock.safe` covers every input.
- `Lz4Spec.lean` states the block format over lists, and `Lz4SpecFacts.lean` holds the facts of
  it that both directions read. `decodeBlock.spec` in `Lz4Decode.lean` says the decoder computes
  exactly `Spec.decompress`, through a byte machine `Decoder.step` of `Lz4DecodeProof.lean` that
  the loop invariant `Decoder.Tracks` ties to the variables. Each part of a sequence, from the
  token to the extension of a match length, is its own `mp def` whose contract is that part of
  `Decoder.step`, and `stepByte` dispatches a byte to them, so the loop's proof sees one call and
  `Decoder.Tracks.next` carries the invariant over it. The decoder elaborates in about 35 seconds and its
  facts in 20, where `Lz4Block`, which held both directions, took about 230.
- A function that a non-generic caller passes a structure with `usize` fields needs a precondition
  bounding those fields by `sizeMax`, or the call is not admitted; the parts of the decoder require
  `v.pos ≤ sizeMax ∧ v.off ≤ sizeMax` for that reason, and the invariant's `Good.offFits` supplies
  it.
- The encoder is not generic: its input is at most 65536 bytes and its table 4096 entries, and its
  nested loops would make a generic cost quadratic. It writes through a sticky writer and tests
  once. `encodeBlock.spec` in `Lz4Encode.lean` says two things: an output of at least
  `Spec.compressBound` of the input, liblz4's `n + n / 255 + 16`, always gets a block, and a block
  it writes satisfies `Spec.Encodes`: it parses to sequences that keep `Spec.WellFormed`, the
  format document's rules for the end of a block, and that decode to the input. The greedy encoder
  needs only `n + n / 255 + 2` bytes; the bound is liblz4's so that callers can size buffers as
  liblz4 documents.
- Each part of the encoder appends what `Spec.format` writes for it, as `Enc.Appends` of
  `Lz4EncodeProof.lean` states, and also says that a writer with room for the bytes keeps its
  flag. `Lib.Writer.stickyPut` says the same of one byte and that the end stays, which the
  encoder's proof of completeness needed. The loop invariant `Enc.Progress` is a structure read by
  field, and `Progress.extend` and `Progress.close` carry it over a sequence and over the last
  literals.
- `Spec.WellFormed` states the rule of the last five bytes against the output's length, `min 5`,
  so an output of under five bytes is all literals, which the document leaves implicit.
  `Spec.parse (Spec.format seqs) = some seqs` holds for every well-formed run,
  `Spec.parse_format`.
- `Lz4RoundTrip.lean` proves `encode_decode` from the two postconditions alone. The frame format and
  the reactors are tested, not proved.
- `x &&& 0xFFFFFFFF` is written `x % 4294967296`, because the interval analysis bounds a remainder
  and not a mask.

## DEFLATE and gzip

- `Lib/BitCursor.lean` reads bits least significant first into a 64-bit `BitBuf` with a sticky flag,
  so a decoder checks once a part. `BitOut` keeps fewer than eight bits between calls, a ghost
  field.
- A Huffman code keeps a canonical code's counts and symbols, as zlib's `puff` does, and a table of
  512 entries for the first nine bits, filled by calling the slow decoder on each value, so the fast
  path agrees with the slow one by construction.
- `inflate` does one part a call, a block header, a run of stored bytes, or one literal or copy, and
  the caller's loop refills input and moves the window, so every function has a bounded body. Its
  state is split into `Block`, `Codes` and `BitBuf`.
- The gzip reader stops a step while fewer than 1024 bytes remain and input has not ended, since a
  dynamic header is about 570 bytes. The window is 98304 bytes: 32768 of history and 65536 of new
  output, which one call of the CRC-32 covers. One bit cursor reads header, stream and trailer, so
  multi-member files decode with no bytes pushed back.
- The compressor writes fixed-Huffman blocks of at most 65535 bytes from a hash table of 16384
  heads, falls back to a stored block, and reuses `Lz4.read4` and `Lz4.matchLength`. Its output is
  about half again the size of `gzip -6`'s, and `gzip -dc` reads it.
- The seeded link of `scripts/test-examples.sh` replaces `verdict` with one that accepts every
  trailer, so some corrupted files must then pass.
- The gzip encoder is proved end to end against `Deflate.Spec` and RFC 1952 in `GzipEncodeProof.lean`
  and `GzipTool.lean`. `Deflate.packBlock`, `Deflate.fixedBlock`, `Deflate.storedBlock`, and
  `Deflate.finishStream` meet the block-stream specification, `crc32_of_crcFold` equates `Udp.crcFold`
  to `Deflate.Spec.crc32`, and `gzip_encodes` proves `GzipTraceOk` over the reactor's emitted
  bytes. The decoder `inflate` and reader `readMember` are proved memory-safe, and their
  specification proofs against `Deflate.Spec` remain open.
- `GzipRoot` carries a `done` field so `gzip_encodes` separates terminated streams reaching `exit`
  from running prefixes.
- `gzipStep` splits non-empty block compression in `gzipBlock` from stream finalization in
  `gzipFinish` so the two paths keep separate proof obligations and elaborate fast.

## ChaCha20-Poly1305

- `Aead.lean` seals and opens as RFC 8439 section 2.8 specifies, in constant-time mode, and
  `Rfc8439.lean` is the specification over lists of numbers. Every length is at most `maxLen`,
  16384, the largest TLS plaintext, which keeps sums and the block counter in range; a longer input
  gives `err`.
- `aeadOpen` is atomic and decrypts into the front of the caller's slice; a failed tag or a short
  `out` returns before the first write. For inputs of the right sizes its contract gives `ok
  n` exactly when the specification's opening succeeds, with the plaintext in `out`; `err` also
  covers a long input, a short `out` and a tag that is not 16 bytes. `AeadProof.lean` proves the
  round trip for a 32-byte key and 12-byte nonce and joins it to `aeadSeal`'s contract.
- The key and nonce are arrays of `LE4`, so byte order is in their types, entering the specification
  through `fieldBytes`. The tags are compared by or-ing the exclusive or of their words and
  releasing only `ctIsZero`, which matches a byte comparison only for 32-bit words, `tags_match`.
- `chachaBlock` is proved against the specification. During the double rounds the state is a
  structure of 16 word fields, `State`, rather than an array, and a quarter round is an inline
  function on four words that gives a structure of four, `Quarter`. The backend keeps neither in
  registers, but a field is a fixed offset, where an array's element is an index computed and
  bounds-checked at every use; this took the block from 24.5 to 70 MB/s. The contract of a step
  states it on the fields' list, `State.words`, and the specification's `doubleRound`. A
  structure nested in `State` made terms the kernel could not check in time, so the fields are
  flat.
- Encryption and decryption combine a block of the key stream with the input a word at a time:
  each word gives four bytes, written at their index of the output, and the bytes after the last
  whole block are combined one at a time. `XorAt` in `AeadFacts.lean` says which bytes of the
  output are encrypted so far, so a loop's invariant is one `XorAt` and the step is `xorAt_word`
  or `xorAt_byte`. A writer, or a helper that takes the output as an exclusive slice, costs a
  call and a cursor's bounds per byte, and its reborrows give each step a pair of equations a
  `rw` cannot use, because the slice's length is in a type.
- Poly1305's `wordAt` reads a word with one `LE4` read when its four bytes are in the message,
  and falls back to the byte-wise `wordPad` at the end.
- Poly1305 keeps five 26-bit limbs; between blocks the second limb may reach `2^27`, and
  `polyFinish` carries in full before subtracting the prime in constant time. `polyBlock` is proved
  to multiply modulo `2^130 - 5`. `polyPadded` implements the padding of section 2.8, not the
  general MAC of section 2.5.
- `release` and `tagHolds` release one byte and one bit; they are the construction's trusted
  functions, so the rest is checked over Core. The specification computes each key-stream block
  once, so `decide +kernel` checks the RFC's vectors in `Tests/Programs/Aead.lean`.
- `Record.lean` is a record layer in a second module: `openRecord` lends the free end of its receive
  buffer, cut at its count, to `aeadOpen`, and `openRecord.atomic` is proved, so a short, long or
  forged record leaves buffer and count unchanged. It takes buffer and count as two parameters,
  because a structure field cannot be cut.
- `aeadSeal` of 16 KiB runs at 43 MB/s on x86-64 (it ran at 9.0 before O2), against 380 MB/s for
  OpenSSL without SIMD and 1200 MB/s with it. The key stream alone runs at 70 MB/s and Poly1305
  at 370 MB/s. Under callgrind the double rounds take half the time, the encryption of a block
  13%, `polyBlock` 11% and `wordAt` 9%; what remains is the backend's, `compiler.md`.

## WireGuard's primitives

- BLAKE2s holds 32-bit words in `UInt64` and is generic over a label, so one hash serves a public
  transcript and a secret key. `round` masks each schedule entry to four bits, so an index's bound
  is a fact of the mask. A message is at most 65536 bytes. `hashInto` takes an array of up to 128
  bytes followed by a slice, and keys are 32-byte arrays, because a secret computed inside the hash
  cannot be passed as a slice.
- `compress` is proved to compute RFC 7693's compression function; the block loop, padding and byte
  loading are tested against `hashlib` and the RFC's vector.
- An X25519 field element is five limbs of 51 bits. `feMul` takes each product of two limbs in two
  words, `mulHi` for its bits from 53 up and the low word for the rest, with the second limb
  shifted left by 11 bits for both, so that a column sums five of each in a word and its high sum
  moves to the next column times 4. Limbs below `2^53` multiply this way, so sums and differences
  of reduced elements multiply without a carry first. `feCarry`, `feMul`, `feMulA24`, `feAdd` and
  `feSub` are proved modulo the prime; inversion, encoding and the ladder are tested against
  OpenSSL and RFC 7748, not proved. `ladder` takes its bit count as a parameter, because a constant
  bound of 255 ran the kernel out of depth.
- `releaseKey` and `isZero` are the only releases, each a small function, since a function that
  declassifies is trusted rather than checked.
- The crypto modules name their sizes, masks, rotations, initialisation vectors and clamps as
  documented `abbrev`s. A named constant in a body is replaced by its value in the normal form, so
  the proofs and the code are as they were. One in a contract or an invariant stays a name, which
  `omega` does not unfold, so each proof that bounds by it lists it for `simp`: `round` needed
  `roundCount`. The contracts that other modules cite, such as `aeadSeal`'s `pt.len + 16`, keep
  their numerals.

## WireGuard against boringtun (W1, W2, W3)

- `wg IFNAME CONFIG` of `Examples/Wg.lean` is a WireGuard endpoint for up to 16 peers, a tunnel
  endpoint that runs until it is killed or its device is closed. `CONFIG` is in the format of
  `wg setconf`, and a `wg-quick` file loads too, its extra keys ignored. The device is the TUN
  interface `IFNAME`, made with `/dev/net/tun` and `TUNSETIFF`, or an inherited descriptor that the
  key `MillipedeDeviceFd` names; past opening it the code is the same. It reads one IPv4 or IPv6
  packet per `read` and writes one per `write`, in buffers of 2048 bytes. The datagrams travel over
  IPv4 only: an IPv6 `Endpoint` is refused as a malformed line. As initiator `wg` takes a cookie
  reply to its latest initiation and gives the initiations of the next 120 seconds the second MAC
  under its cookie, which boringtun under load demands; as responder it neither checks the second
  MAC nor sends a cookie reply, so it has no defence of its own under load; the UAPI socket,
  reloading the configuration, dropping privileges, `recvmmsg` and `sendmmsg`, and other targets
  than x86-64 are not built.
- `wg` initiates to every peer with an `Endpoint` as it starts, and answers initiations from any
  configured peer, found by the static key the initiation opens to, after its first MAC holds and
  when its timestamp is later than that peer's last. The address an initiation comes from becomes
  the peer's endpoint, and so does the address of any transport message that holds (roaming). A
  session `wg` answered for waits in the peer's slot `next` and becomes current only when its first
  transport message arrives, so the responder sends nothing in it before. When the two sides'
  initiations cross, `wg` answers the peer's and stops resending its own but still takes its
  response, as boringtun does. An incoming transport message is found by the receiver index of a
  current, previous or waiting session of some peer, and the packet it carries is written to the
  device only when the routing table gives its source to that peer.
- The routing table of `WgRoute.lean` is the `AllowedIPs` of every peer, IPv4 and IPv6, 64 entries
  of masked 128-bit keys. `lookup` is proved against a pure specification: it gives the peer of the
  first entry that holds the key with the longest prefix, or `noPeer` when none does. Masks and
  addresses are tested against boringtun through the harness, not proved.
- The modules are `WgProto` (the monitor, pure), `WgText` and `WgConfig` (the parser of the file),
  `WgRoute` (the routing table), `WgReplay` (the window of counters received), `WgNoise`,
  `WgHandshake`, `WgResponder`, `WgCookie`, `WgTransport`, `WgIo` (the root's records, the clock,
  randomness and errors), `WgSend` (what one peer sends), `WgRecv` (what one peer does with a
  datagram), `WgTimers` (one peer's timers), `WgTable` (finding the peer and running one peer's
  function on the table), `WgSetup` (the command line, the file, the descriptors) and `Wg` (the
  reactor). All but `WgProto` are checked in constant-time mode, and they are x86-64 only, because
  the primitives they call are.
- The parser of `WgText` and `WgConfig` reads the file as a slice, and each line, key and value
  through a cursor over it, so its contracts name no positions. A value parser returns `Result`,
  and one that writes its caller's place on success, such as `parseKey`, `parseEndpoint`,
  `setSection` and the setters of `[Interface]`, is atomic. `setPeer` is not, because the
  automation does not prove `atomic` of a function that lends a field of its parameter to an
  atomic callee, so `setPeerValue` copies the peer and is atomic in its place. `parseNets` adds
  each network as it reads it, since a malformed line ends the parse. `isBlank` compares with `||`
  because a `match` on a scalar has no typed term, and `Opts.part` is a word rather than an enum
  because the automation does not prove `safe` of a function that lends a record holding an enum
  field. The loops of `parseNum`, `parseIp` and `readGroups` index the slice up to `textSize`,
  because a loop over a slice's elements is costed at `sizeMax` iterations. `parseConf` gives
  `err (.badLine n)` or `err .missingKey`.
- The root is an interface record (descriptors, private and public key, the number of peers, limits,
  the clock, the count of datagrams received, the routing table), a table of 16 peer records
  (configuration, handshake, current, previous and waiting session, timers, the monitor's mirror
  `mon`, and the last initiation's timestamp), the latest datagram and its source, the buffers and
  the input. A function that works on one peer takes a copy of it and the table function writes the
  copy back, because a reference to an element of an array is passed only as a call's sole
  reference. A peer record is about 6.8 KB, most of it the windows of its three sessions, so the
  copy in and out moves about 14 KB for each datagram or packet; the proof of each table function
  took seconds, where the cost of proof had been the worry.
- The limits are the WireGuard paper's: a new handshake after `2^60` messages or 120 seconds, no
  message after `2^64 - 2^13 - 1` or 180 seconds, an initiation resent after 5 seconds and up to
  255 random milliseconds with a new ephemeral key and index, given up after 90 seconds, and a
  keepalive 10 seconds after a packet received with nothing sent. The configuration's
  `Millipede*` keys lower them for tests.
- Each `wgStep` makes one `poll` over the socket and the device, with the time to the next timer
  of any peer, exits with 0 when `poll` reports the device closed (`POLLERR`, `POLLHUP` or
  `POLLNVAL`), reads the clock, and drains up to 32 datagrams and 32 packets from the
  non-blocking descriptors, one system call each. `recvmmsg` and `sendmmsg` are not used: the
  monitor reads the count and first byte of one datagram from each event that receives, and the
  slot of one peer from each that sends, so a batch needs a monitor that reads several.
- With 1400-byte packets, 8000 each way in batches of 16 (`wg-harness --bench`), `wg` made 2.2
  system calls a packet under `strace`: a `recvfrom` or `read` and a `sendto` or `write` for each,
  and for each step a `poll`, a `clock_gettime`, and the `recvfrom` and `read` that end the drains
  with `EAGAIN`. It used 47 us of CPU a packet, system calls included, where boringtun's
  `encapsulate` and `decapsulate` alone take 3 to 4 us, with a load average of 25 on 72 cores.
  Under callgrind 85% of the instructions are the AEAD's, half of them the ChaCha20 double rounds,
  6% are `takeFor` and `sendFor` copying a peer record of about 6.8 KB in and out of the table,
  and 4% `openData` releasing the packet a byte at a time.
- The monitor `protocol` of `WgProto.lean` keeps a state per peer slot and the count and first byte
  of the datagrams received. A datagram goes out through the C function `mp_send`, whose last
  slice is the `sockaddr_in` followed by the peer's slot, so the monitor knows which peer it is for;
  a session starts at the line `session PP R N` written to standard output, `PP` the slot and `R`
  `i` or `r`. A session as initiator starts only after an initiation sent to that peer and a
  datagram of a response's type received after it, once for each initiation; a session as
  responder only after a response sent to that peer, which follows an initiation received, and a
  datagram of a transport message's type received after it, once for each response; the counters
  of one session's transport messages strictly increase from 0 and stay below
  `rejectAfterMessages`. Each peer's functions are proved against `peerMon`, the monitor of that
  peer alone with the datagrams received fixed, and `run_lift` lifts such a run to `protocol`, which
  `view_lift` of `WgTable.lean` states for one slot of the table.
  180 seconds are checked in the code, not in the monitor, which sees no clock. That the responder
  sends nothing in a session before its first transport message is a consequence of the session
  being current only then, which the monitor states as "a responder's session starts only after a
  transport message's type is received".
- The monitor reads "a response" as "a datagram whose first byte is 2", not as a response whose
  checks hold, because the trace cannot see whether `consume` held, and likewise for
  initiations and transport messages. Each writer of a message whose first byte the monitor reads
  writes that byte again just before the write (`sendKind`, `logSession`, `writeDev`), because the
  function that made the message has no contract on its output.
- The cookie and handshake crypto (`WgCookie`, `WgResponder`, `WgHandshake`, `WgNoise`) is tested
  against boringtun and against reference.py, not proved.
- The window of `WgReplay.lean` keeps one byte per counter for the last 2048 counters, not one bit
  as RFC 6479 does, which the automation proves without bit arithmetic. `fresh` is true exactly
  when the counter is not `Blocked`, and `mark` blocks the counter and keeps every counter blocked
  that was, so a counter is accepted at most once in a session.
- Each session's key is not expanded once and kept, because ChaCha20 has no key schedule to keep:
  the per-packet cost of the key is reading 32 bytes into 8 words, and a secret array cannot live
  in the root, which is public, so the words are read again for each packet.
- Elaboration time decided the shapes of the peer's functions, which were one module, `WgPeer.lean`,
  of about two and a half minutes, before the responder split them into `WgSend`, `WgRecv` and
  `WgTimers`. A literal on the left of a wrapping operation, as `180000 -% a`, made one small
  function take two minutes of elaboration and kernel checking, where `(now -% b) +% a ≥ 180000`
  takes a second. A loop over the 2048 slots of a window inside a structure took 80 seconds, where a
  call of `clearFrom` takes one. `netOnce`, which joined three calls with contracts over the whole
  peer, ran in the automation's `simp` for more than three minutes before it was stopped, and the
  same code split so that each function joins at most two (`onDatagram`, `resend`, `startWanted`)
  takes seconds each. A pure callee given the whole peer, eight `Bool` fields, left `safe` unproved,
  because `grind` split on each field's encoding and reached its limit on splits; `wakeIn` takes the
  handshake and the timers instead. A loop that writes one field of a structure parameter loses the
  other fields unless its invariant states them, so `takeEph` copies the key through an array
  parameter, and the monitor's bookkeeping of a send is stated over the session and `mon` alone
  (`sendCounted`, `sendInitiation`).
- The safety check of a call to a pure function asks that each `Bool` of its arguments be 0 or 1,
  and `grind` splits on each; with the interface's routing table, 64 `Bool`s, and a peer's ten, it
  ran out of splits, so `wakeIn` takes the clock and one limit rather than the interface, `start`
  clears the peer in its own body, and `forNext` takes the three sessions, not the peer. A call
  whose argument was a peer record rebuilt from a field update (`{ peer with next := s }`) did not
  get its callee's postcondition from `grind` in a function of four branches; `receiveTransport`
  makes the waiting session current after `takeTransport` returns, on a peer that is a variable. A
  contract that quantifies over the datagrams received, `∀ c, …`, is not instantiated by `grind`
  unless a term of the instance is already in the goal, so `sendOn`, `initiateOn` and `peerTimers`
  restate their callees' runs at `ctxOf iface rx` before `view_lift` lifts them. A pure function
  given the table of peers, 160 `Bool`s, fails the same way, and a lemma that each `Bool`'s code is
  at most 1 could not be given to `grind`, whose patterns refuse an `if`; so the table's peers are
  found, woken and set up in the bodies of `takeDatagram`, `wake` and `start`, which are not pure,
  and only functions with effects are given the table. A condition that indexes an array after a
  call, joined by `&&`, gave `grind` a term it did not finish; the same test as an early return
  joined by `||` (`receiveTransport`) took seconds.
- A variable has one label, so a structure with one secret field is secret throughout. The root
  therefore keeps the keys as bytes; the handshake's functions take them as `Secret` arguments, and
  derived keys reach the root through `storeKey`, a release. The releases are `storeKey`,
  `openEmpty` (the response's empty AEAD, whose AAD is a hash of the secret chain), X25519's
  `publicKey`/`isZero`/`releaseKey`, and `openData`, which releases the packet it opens. Releasing
  functions are trusted, not checked, which is the weak point of the design.
- A slice is taken only of an array variable or a reference's array, so the functions lend root
  fields through small wrappers (`sendOut`, `receive`, `sealPacket`, `openPacket`, `consumeResp`).
- Elaboration was dominated by loops over bytes and by `.toUInt8` truncations; `lowByte`, a proved
  `x % 256`, and straight-line code fixed both.

## The key-value server

- The store is the LRU cache over the key's FNV-1a hash, with sixteen slots of a 16-byte key and a
  32-byte value. A slot keeps its key and a read compares it, so a collision never returns another
  key's value. A deletion writes a tombstone length. `handle` is atomic.
- The server reads and writes one byte per extern call, so a request spans steps and is assembled in
  the root; each step is four actions. `cfg` is frozen after `init`, and the request count is a
  `Mono` counter.
- The monitor has the phases owed, idle, reading and closed, a function `phaseOf` of the root. The
  server greets first, so the monitor starts owing a response. The automation proves `act`, `kvStep`
  and `kvInit` with no lemma about the monitor's moves.
- `KvModel.lean` refines the store into 16 entries keyed by hash; two keys with one hash share an
  entry, as they share a slot, so the refinement assumes nothing about collisions. `handle` states
  the model only under the limits 16 and 32 that `init` sets. `parse` and `parseFrame` are proved by
  hand, since `grind` does not follow a loop's prefix of a slice, and `greet` by hand.
- The wire is a second monitor, `Spec.wire` of `KvWire.lean`, whose state is the model, the place in
  the request stream and the bytes owed, so each contract states one step. `kv_serves` of
  `KvServes.lean` says the bytes written, followed by those owed, are the greeting and the model's
  responses to the frames read. The monitor starts from the root's request count, which `setup` does
  not reset, so `kv_serves` quantifies over it.
- `KvClient.lean` conforms to the client's projection of the global protocol, checks each response
  against `respond`, and exits with 1 on a mismatch. `scripts/examples/kvpair.py` relays bytes
  between client and server, and a byte it flips must make the client exit with 1.

## The LRU cache

- `LruModel.lean` is a list of entries from least to most recently used, over natural numbers, so
  contracts and model meet without conversions. `Cache.view` reads the slots in order, and the
  contracts of `lookup` and `put` carry `Cache.Placed`, which speaks only of slots, so the cache
  does not import the model. `lruStep` states the model, `Served r r' 4`, because a step's contract
  is all a later proof sees.
- The program has no externs, so its trace says nothing; `lru_refines` is stated over a fold of the
  step, `serveBatches`. The server writes 0 for a miss and for a put, so a cached 0 is
  indistinguishable from a miss, in the theorem as in the program.
