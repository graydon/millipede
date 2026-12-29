# The example programs

These notes cover design and proof-shaping choices in the live example programs under
`Millipede/Examples/` and the cryptographic primitives they share in `Millipede/Lib/Crypto/`.
`doc/status.md` lists which external implementations each program is tested against.

## LZ4

- The decoder is one loop over the input bytes with a state number, because a generic function's
  declared cost multiplies nested loop limits and only a flat loop gives a cost linear in the
  input. A match's copy is the one nested loop, of 19 or 255 bytes per input byte. It is generic
  in the input size `n` and output size `m`, and writes the whole array `&mut (Arr UInt8 m)`.
- The decoder's state numbers the parts of a sequence with the `UInt64` constants of
  `Decoder.Part` instead of an enum so the generated `safe` and `contract` bridges of `stepByte`
  avoid casing on an enum field across every callee.
- The format's numbers are named `abbrev`s at the top of `Lz4Spec.lean`: `nibbleMax`, `minMatch`,
  `lastLiterals`, `matchLimit`, `extMore`, `offsetLimit`, and `blockMax`.
- The decoder tests before each write that the writer has room and that the offset reaches back no
  further than what it has written, so an overlapping match copies the byte just written, and
  `decodeBlock.safe` covers every input.
- `Lz4Spec.lean` states the block format over lists, and `Lz4SpecFacts.lean` holds the facts of
  it that both directions read. `decodeBlock.spec` in `Lz4Decode.lean` says the decoder computes
  `Spec.decompress` through a byte machine `Decoder.step` of `Lz4DecodeProof.lean` that the loop
  invariant `Decoder.Tracks` ties to the variables. Each part of a sequence is its own `mp def`
  whose contract is that part of `Decoder.step`, and `stepByte` dispatches a byte to them.
- The encoder handles inputs up to 65536 bytes with a 4096-entry hash table, writes through a
  sticky writer, and tests once. `encodeBlock.spec` in `Lz4Encode.lean` says an output of at least
  `Spec.compressBound` (`n + n / 255 + 16`) always succeeds and satisfies `Spec.Encodes`, parsing
  to `Spec.WellFormed` sequences that decode back to the input.
- Each part of the encoder appends what `Spec.format` writes for it (`Enc.Appends` in
  `Lz4EncodeProof.lean`) while preserving the sticky writer's flag and end bound. The loop
  invariant `Enc.Progress` is a structure read by field, carried by `Progress.extend` and
  `Progress.close`.
- `Spec.WellFormed` states the rule of the last five bytes against `min 5` of the output length,
  and `Spec.parse_format` proves `Spec.parse (Spec.format seqs) = some seqs`.
- `Lz4Frame.lean`, `Lz4RoundTrip.lean`, and `Lz4.lean` verify both the frame codec
  (`Lz4.frameChunkCodec`, `pack_unpack_frame_runtime`, CRC-32 via `Lib/Crc32.lean`) and the
  compiled CLI reactors (`Lz4Root.model`, `lz4c_encodes`, `lz4d_decodes`) over `Headline.Holds`
  using `StdioEvent` and `Reactor.prefixInvariant`.
- `x &&& 0xFFFFFFFF` is written `x % 4294967296`, because the interval analysis bounds a remainder
  rather than a bitmask.

## DEFLATE and gzip

- `Lib/BitReader.lean` reads bits least significant first into a 64-bit `BitBuf` with a sticky
  flag so a decoder checks once per part. `BitOut` keeps fewer than eight bits between calls in a
  ghost field.
- A Huffman code keeps a canonical code's counts and symbols, as zlib's `puff` does, and a table
  of 512 entries for the first nine bits filled by calling the slow decoder on each value, so the
  fast path agrees with the slow one by construction.
- `inflate` does one part per call (a block header, a run of stored bytes, or one literal or
  copy), and the caller's loop refills input and moves the window, keeping every body bounded. Its
  state is split into `Block`, `Codes`, and `BitBuf`.
- The gzip reader stops a step while fewer than 1024 bytes remain and input has not ended, since a
  dynamic header is about 570 bytes. The window is 98304 bytes: 32768 of history and 65536 of new
  output covered by one `Lib/Crc32.lean` call. One bit reader reads header, stream, and trailer so
  multi-member files decode without pushing bytes back.
- The compressor writes fixed-Huffman blocks of at most 65535 bytes from a hash table of 16384
  heads, falls back to a stored block, and reuses `Lz4.read4` and `Lz4.matchLength`.
- Both `gzip` and `gunzip` are proved end to end against `Deflate.Spec` and RFC 1952 over
  `Headline.Holds` in `GzipEncodeProof.lean`, `GzipDecodeProof.lean`, and `GzipTool.lean`
  (`gzip_encodes`, `gunzip_decodes`), using `GzipRoot.model`, `GunzipRoot.model`,
  `Gzip.headerCodec`, `Gzip.trailerCodec`, `StdioEvent`, and `Reactor.prefixInvariant`.
- `GzipRoot` carries a `done` field so `gzip_encodes` separates terminated streams reaching `exit`
  from running prefixes, and `gzipStep` splits non-empty block compression in `gzipBlock` from
  stream finalization in `gzipFinish` so the two paths elaborate quickly.
- On the decoding side, `Examples/Gzip/Huffman.lean` proves `Deflate.fromLengths`,
  `Deflate.Huffman.search_correct`, and `Deflate.Huffman.decode_correct`, and
  `Examples/Gzip/InflateProof.lean` proves `Deflate.inflate_runSliding_correct`,
  `Deflate.inflate_runSliding_some_iff`, and `Deflate.inflate_runSliding_none_iff`.

## Shared cryptographic primitives (`Millipede/Lib/Crypto/`)

- `Aead.lean` seals and opens as RFC 8439 section 2.8 specifies in constant-time mode, proved
  against `Rfc8439.lean`. Lengths are bounded by `maxLen` (16384), keeping sums and the block
  counter in range. `aeadOpen` is atomic, decrypts into the front of the caller's slice, and
  returns before any write on a bad tag or short output. `AeadProof.lean` proves both round-trip
  completeness (`aeadSeal_opens`) and the exact failure converse (`aeadOpen_some_iff` with
  `out' = out` on tag mismatch).
- During `chachaBlock` double rounds, the state is a flat 16-word `State` structure and a quarter
  round is an inline function on four words (`Quarter`), avoiding array bounds checks and nested
  record terms that slow the kernel.
- Encryption and decryption combine a block of key stream a word at a time, with `XorAt` in
  `AeadFacts.lean` stating which bytes are encrypted so far so loop steps close by `xorAt_word` or
  `xorAt_byte`.
- Poly1305 uses five 26-bit limbs, carries in full in `polyFinish`, and proves `polyBlock`
  multiplies modulo `2^130 - 5`.
- `Blake2s.lean` and `Hkdf.lean` are generic over a secrecy label so one implementation serves
  both public transcripts and secret keys, proved against `Rfc7693.lean`.
- `Field25519.lean` and `X25519.lean` represent field elements in five 51-bit limbs and prove
  `x25519`, `publicKey`, and `isZero` against `Rfc7748.lean`. `Ed25519.lean`, `Sha256.lean`,
  `Sha512.lean`, `Sha3.lean`, `Aes.lean`, `MlKem.lean`/`MlKemSpec.lean` (FIPS 203), and
  `MlDsa.lean` (FIPS 204 verify) are likewise proved against pure specifications; algebraic group
  laws and X25519 Diffie–Hellman commutativity remain deferred in `doc/agents/NEXT.md`.

## WireGuard

- `wg IFNAME CONFIG` of `Examples/Wg/Wg.lean` is a WireGuard endpoint for up to 16 peers over a TUN
  interface (or inherited descriptor) and IPv4 UDP, supporting `wg setconf` and `wg-quick`
  configurations, IPv4 and IPv6 `AllowedIPs` routing, roaming, timers, rekeying, and responder
  cookie load-shedding under constant-time checking.
- `WgRoute.lean` holds up to 64 masked 128-bit CIDR entries and proves `lookup` longest-prefix
  matching together with `addRoute`, `dstKey`, and `srcKey` address/prefix specifications.
- `WgReplay.lean` keeps one byte per counter over the last 2048 counters so `fresh`, `mark`, and
  `clearFrom` prove cleanly without bit arithmetic; `mark` runs only after AEAD authentication.
- `WgCookie.lean` proves `hchacha20`, `xaeadSeal`/`xaeadOpen` (`xaeadOpen_xaeadSeal`), cookie
  keys, and `mac1Ok`/`mac2Ok` using constant-time equality (`Codec.ctEqMask`).
- `WgNoise.lean`, `WgHandshake.lean`, and `WgResponder.lean` refine `Noise_IKpsk2` against pure
  specifications (`noise_ikpsk2_roundtrip`, parameterized on X25519 Diffie–Hellman commutativity)
  and prove strict TAI64N timestamp ordering (`stampAfterSpec`).
- `WgProto.lean`, `Wg.lean`, and `WgCoupling.lean` model the protocol over `WgRoot.model`,
  `Wg.msgCodec`, and `WgEvent` (`IpAddr`/`CidrPrefix`) via `Reactor.prefixInvariant`, proving
  `wg_conforms`, `wg_conforms_send4_bound`, `wg_routes_conforms`, `wg_stamp_monotonic`,
  `wg_invalid_datagram_nonmutation`, `wg_table_exhaustion_fails_closed`, and two-peer UDP coupling
  `wg_session_coupled`. Private and session keys use per-field `Secret` labels and explicit
  zeroization on expiry, rekey, and exit.
- The configuration parser (`WgText.lean`, `WgConfig.lean`) reads slices through cursors and uses
  `atomic` setters returning `Result`. Peer table helpers (`WgTable.lean`) copy one peer out and
  back to satisfy single-element array borrowing, and peer functions pass narrow sub-records so
  `grind` avoids splitting across unrelated `Bool` fields.

## SSH and SFTP

- `Examples/Ssh/` implements an SSH-2.0 server (`SshServer.lean`) and client (`SshClient.lean`)
  using hybrid `mlkem768x25519-sha256` key exchange, `ssh-ed25519` authentication,
  `chacha20-poly1305` transport encryption, `strict-kex` prefix-truncation protection, jailed
  SFTP v3 (`Sftp.lean`), and interactive PTY and shell forwarding (`Session.lean`, `Channel.lean`).
- Both roots are decomposed into sub-structures (`< 18` fields each) with per-field `Secret` key
  custody, explicit key zeroization, `mp.constantTime true`, and explicit key loading (with
  `--test-keys` opt-in for tests).
- Wire formats (`Base64.lean`, `Keys.lean`, `Transport.lean`, `KexAuth.lean`, `Channel.lean`,
  `Sftp.lean`) are proved round-trip and canonical against `WireCodec` specifications, and
  `Sftp.lean` proves `jailedPath_confined` and `getdents64` record parsing.
- `Examples/Ssh/Theorems.lean` lifts `SshServerModel`, `SshClientModel`, and `SshEvent` via
  `Reactor.prefixInvariant` onto `Headline.Holds` traces, proving pre-auth filesystem confinement
  across all filesystem externs (`sshServer_preAuth_step_no_fs`), KEX downgrade resistance and
  canonical parsing (`ssh_kex_no_downgrade_and_canonical`), AEAD nonce monotonicity
  (`ssh_aead_nonce_monotone_and_active`), SFTP path-jail and handle-table soundness
  (`sshServer_sftp_path_jailed`, `sshServer_handle_table_sound`), key custody and zeroization
  (`ssh_secret_custody_and_ct`, `ssh_zeroization_preserves_inv`), session-bound authentication and
  key agreement (`ssh_auth_session_bound_and_host_pinned`, `ssh_kex_session_id_and_keys_agree`),
  and two-party coupling (`ssh_session_coupled`).
