# Example programs

These notes cover design and proof-shaping choices in the live example programs under
`Millipede/Examples/` and the cryptographic primitives they share in `Millipede/Lib/Crypto/`.
`doc/status.md` lists which external implementations each program is tested against.

## LZ4

The LZ4 codec spans `Lz4Spec.lean`, `Lz4SpecFacts.lean`, `Lz4Decode.lean`, `Lz4Encode.lean`,
`Lz4Frame.lean`, `Lz4RoundTrip.lean`, and `Lz4.lean`.

- The decoder is one flat loop over the input bytes with a state number, because a generic
  function's declared cost multiplies nested loop limits and only a flat loop yields a linear
  cost. A match copy is the one nested loop, up to 19 or 255 bytes per input byte. The decoder is
  generic in input size `n` and output size `m` and writes `&mut (Arr UInt8 m)`.
- The decoder numbers sequence parts with `UInt64` constants from `Decoder.Part` instead of an
  enum, so `stepByte`'s generated `safe` and `contract` bridges avoid casing on an enum field at
  every callee.
- Format numbers are named `abbrev`s at the top of `Lz4Spec.lean`: `nibbleMax`, `minMatch`,
  `lastLiterals`, `matchLimit`, `extMore`, `offsetLimit`, and `blockMax`.
- Before each write, the decoder checks that the writer has room and that the match offset does
  not reach past what it has written, so overlapping matches copy newly written bytes and
  `decodeBlock.safe` covers every input.
- `decodeBlock.spec` proves the decoder computes `Spec.decompress` through the byte machine
  `Decoder.step` in `Lz4DecodeProof.lean`, tied to loop variables by `Decoder.Tracks`. Each
  sequence part is its own `mp def` whose contract states one step of `Decoder.step`, and
  `stepByte` dispatches to them.
- The encoder accepts inputs up to 65536 bytes with a 4096-entry hash table, writes through a
  sticky writer, and tests once. `encodeBlock.spec` proves that an output of at least
  `Spec.compressBound`, which is `n + n / 255 + 16`, always succeeds and satisfies `Spec.Encodes`,
  parsing to `Spec.WellFormed` sequences that decode back to the input.
- Each encoder helper appends what `Spec.format` writes while preserving the sticky writer's flag
  and end bound, as `Enc.Appends` states. The loop invariant `Enc.Progress` is a structure read
  by field, carried by `Progress.extend` and `Progress.close`.
- `Spec.WellFormed` states the last-five-bytes rule against `min 5` of output length, and
  `Spec.parse_format` proves `Spec.parse (Spec.format seqs) = some seqs`.
- `Lz4Frame.lean`, `Lz4RoundTrip.lean`, and `Lz4.lean` verify the frame codec and compiled CLI
  reactors over `Headline.Holds`. They prove `pack_unpack_frame_runtime`, `lz4c_encodes`, and
  `lz4d_decodes` using `Lz4.frameChunkCodec`, `Lz4Root.model`, `Lib/Crc32.lean`, `StdioEvent`,
  and `Reactor.prefixInvariant`.
- Masking with `0xFFFFFFFF` is written `x % 4294967296`, because the interval analysis bounds a
  remainder instead of a bitmask.

## DEFLATE and gzip

The gzip tools span `DeflateSpec.lean`, `Deflate.lean`, `Huffman.lean`, `Inflate.lean`,
`Gzip.lean`, and `GzipTool.lean`.

- `Lib/BitReader.lean` reads bits least significant first into a 64-bit `BitBuf` with a sticky
  flag so a decoder checks once per part. `BitOut` keeps fewer than eight bits between calls in a
  ghost field.
- A Huffman code keeps a canonical code's counts and symbols, as zlib's `puff` does, and fills a
  512-entry nine-bit table by calling the slow decoder on each entry so both paths agree by
  construction.
- `inflate` handles one part per call, either a block header, a stored run, or one literal or
  copy, while the caller's loop refills input and shifts the window. Its state splits into
  `Block`, `Codes`, and `BitBuf`.
- The gzip reader pauses a step when fewer than 1024 bytes remain and input has not ended, since a
  dynamic header is about 570 bytes. Its 98304-byte window holds 32768 bytes of history and 65536
  bytes of new output checked by one `Lib/Crc32.lean` call. One bit reader handles header,
  stream, and trailer so multi-member files decode without pushing bytes back.
- The compressor emits fixed-Huffman blocks up to 65535 bytes from a 16384-head hash table, falls
  back to stored blocks, and reuses `Lz4.read4` and `Lz4.matchLength`.
- Both `gzip` and `gunzip` are proved end to end against `Deflate.Spec` and RFC 1952 over
  `Headline.Holds` in `GzipEncodeProof.lean`, `GzipDecodeProof.lean`, and `GzipTool.lean`. The
  theorems `gzip_encodes` and `gunzip_decodes` use `GzipRoot.model`, `GunzipRoot.model`,
  `Gzip.headerCodec`, `Gzip.trailerCodec`, `StdioEvent`, and `Reactor.prefixInvariant`.
- `GzipRoot` carries a `done` field so `gzip_encodes` separates terminated streams from running
  prefixes, and `gzipStep` splits `gzipBlock` from `gzipFinish` so the two paths elaborate fast.
- On the decoding side, `Examples/Gzip/Huffman.lean` proves `Deflate.fromLengths`,
  `Deflate.Huffman.search_correct`, and `Deflate.Huffman.decode_correct`.
  `Examples/Gzip/InflateProof.lean` proves `Deflate.inflate_runSliding_correct`,
  `Deflate.inflate_runSliding_some_iff`, and `Deflate.inflate_runSliding_none_iff`.

## Cryptographic primitives

Shared cryptographic primitives live in `Millipede/Lib/Crypto/` and compile in constant-time mode.

- `Aead.lean` implements RFC 8439 section 2.8 ChaCha20-Poly1305 and proves it against
  `Rfc8439.lean` for lengths up to `maxLen`, 16384 bytes. `aeadOpen` is atomic and returns before
  any write on a bad tag or short output. `AeadProof.lean` proves round-trip completeness via
  `aeadSeal_opens` and the exact failure converse via `aeadOpen_some_iff`, which leaves `out`
  unchanged on tag mismatch.
- `chachaBlock` holds its state in a flat 16-word `State` structure and writes quarter rounds as
  an inline function returning a 4-word `Quarter`, avoiding array bounds checks and nested record
  terms that slow the kernel.
- Key-stream XOR processes one 32-bit word at a time, with `XorAt` in `AeadFacts.lean` stating
  the encrypted prefix so loop steps close by `xorAt_word` or `xorAt_byte`.
- Poly1305 keeps five 26-bit limbs, carries in full in `polyFinish`, and proves `polyBlock`
  multiplies modulo `2^130 - 5`.
- `Blake2s.lean` and `Hkdf.lean` are generic over a secrecy label so one implementation serves
  both public transcripts and secret keys, proved against `Rfc7693.lean`.
- `Field25519.lean` and `X25519.lean` represent field elements in five 51-bit limbs and prove
  `x25519`, `publicKey`, and `isZero` against `Rfc7748.lean`. `Ed25519.lean`, `Sha256.lean`,
  `Sha512.lean`, `Sha3.lean`, `Aes.lean`, `MlKem.lean`, `MlKemSpec.lean`, and `MlDsa.lean` are
  proved against pure RFC or FIPS specifications, while algebraic group laws and X25519
  Diffie–Hellman commutativity remain deferred in `doc/agents/NEXT.md`.

## WireGuard

`wg IFNAME CONFIG` in `Examples/Wg/Wg.lean` is a constant-time WireGuard endpoint for up to 16
peers over a TUN device or inherited descriptor and IPv4 UDP.

- `wg` parses `wg setconf` and `wg-quick` files, routes IPv4 and IPv6 packets by `AllowedIPs`,
  follows roaming peers, manages timers and rekeying, and performs responder cookie load-shedding.
- `WgRoute.lean` holds up to 64 masked 128-bit CIDR entries and proves `lookup` longest-prefix
  matching alongside `addRoute`, `dstKey`, and `srcKey` address and prefix specifications.
- `WgReplay.lean` stores one byte per counter across 2048 counters so `fresh`, `mark`, and
  `clearFrom` prove without bit arithmetic, and `mark` runs only after AEAD authentication.
- `WgCookie.lean` proves `hchacha20`, `xaeadSeal` and `xaeadOpen` via `xaeadOpen_xaeadSeal`,
  cookie keys, and `mac1Ok` and `mac2Ok` using constant-time `Codec.ctEqMask`.
- `WgNoise.lean`, `WgHandshake.lean`, and `WgResponder.lean` refine `Noise_IKpsk2` against pure
  specifications via `noise_ikpsk2_roundtrip`, parameterised on X25519 Diffie–Hellman
  commutativity, and prove strict TAI64N timestamp ordering via `stampAfterSpec`.
- `WgProto.lean`, `Wg.lean`, and `WgCoupling.lean` model the endpoint over `WgRoot.model`,
  `Wg.msgCodec`, and `WgEvent` via `Reactor.prefixInvariant`. They prove `wg_conforms`,
  `wg_conforms_send4_bound`, `wg_routes_conforms`, `wg_stamp_monotonic`,
  `wg_invalid_datagram_nonmutation`, `wg_table_exhaustion_fails_closed`, and `wg_session_coupled`.
  Private and session keys use per-field `Secret` labels and explicit zeroization on expiry,
  rekey, and exit.
- `WgText.lean` and `WgConfig.lean` parse slices through cursors with `atomic` setters returning
  `Result`. `WgTable.lean` copies one peer out and back to satisfy single-element array
  borrowing, and peer helpers take narrow sub-records so `grind` avoids splitting over unrelated
  `Bool` fields.

## SSH and SFTP

`Examples/Ssh/` implements an SSH-2.0 server in `SshServer.lean` and client in `SshClient.lean`.

- Both endpoints support hybrid `mlkem768x25519-sha256` key exchange, `ssh-ed25519`
  authentication, `chacha20-poly1305` transport encryption, `strict-kex` prefix-truncation
  protection, jailed SFTP v3, and interactive PTY and shell forwarding.
- Both roots split into sub-structures of fewer than 18 fields each, with per-field `Secret` key
  custody, explicit key zeroization, `mp.constantTime true`, and explicit key loading, using
  `--test-keys` only for test opt-in.
- `Base64.lean`, `Keys.lean`, `Transport.lean`, `KexAuth.lean`, `Channel.lean`, and `Sftp.lean`
  prove round-trip and canonical `WireCodec` specifications, and `Sftp.lean` proves
  `jailedPath_confined` and `getdents64` record parsing.
- `Examples/Ssh/Theorems.lean` lifts `SshServerModel`, `SshClientModel`, and `SshEvent` via
  `Reactor.prefixInvariant` onto `Headline.Holds`. Its theorems prove pre-auth filesystem
  confinement via `sshServer_preAuth_step_no_fs`, KEX downgrade resistance and canonical parsing
  via `ssh_kex_no_downgrade_and_canonical`, AEAD nonce monotonicity via
  `ssh_aead_nonce_monotone_and_active`, SFTP path-jail and handle-table soundness via
  `sshServer_sftp_path_jailed` and `sshServer_handle_table_sound`, key custody and zeroization
  via `ssh_secret_custody_and_ct` and `ssh_zeroization_preserves_inv`, session-bound
  authentication and key agreement via `ssh_auth_session_bound_and_host_pinned` and
  `ssh_kex_session_id_and_keys_agree`, and two-party coupling via `ssh_session_coupled`.
