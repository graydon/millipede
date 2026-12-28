# Abstraction Boundaries Proposal (`Track 1.0-Boundaries`)

**Scope:** `Millipede/Examples/{Ssh,Wg,Gzip,Lz4}/`, `Millipede/Lib/`, and compiler proof barriers  
**Status:** Design proposal for owner review (pre-implementation).

> **Design principle (Level 1 + Level 2 abstraction):**
> 1. **Level 1 (layout abstraction):** project fixed arrays, `(buf, len)` pairs, and split sub-structs into `List UInt8` / `Nat` / `Option` via `FooRoot.model`.
> 2. **Level 2 (semantic / domain abstraction):** wherever bytes represent structured objects, lift further via `WireCodec` / path / IP parsers into typed domain values (`SshMsg`, `RelPath`, `AccessMode`, `IpAddr`, `CidrPrefix`, `WgWireMsg`, internal `List Token` in `Gzip`/`Lz4`) — and apply the same algebraic barrier principle inside compiler proofs (`Section 5`) — so top-level theorems avoid raw byte lists and index arithmetic whenever plausible.

---

## 1. Per-Subsystem Inventory of Missing or Leaky Boundaries

### 1.1 `Millipede/Examples/Ssh/`
- **Monolithic concrete state (`SshServer.lean:73` `ServerRoot`, `SshClient.lean:74` `ClientRoot`):**
  - `ServerRoot` bundles 56 fields in one struct: protocol state (`cfg`, `closed`, `failed`, `phase`, `transport`, `auth`, `chan`, `handles`, `handleSlot`, `remoteEof`, `localEof`), OS descriptors (`handleFds`, `outFd`, `listenFd`, `ptyOpen`, `ptyMasterFd`, `childPid`), crypto key material (`cipher`, `encKeyBytes`, `decKeyBytes`, `sessionId`, `hostSk`, `hostPk`, `expectedUserPk`), and 20+ scratch/staging arrays (`io`, `bufA`, `bufB`, `bufC`, `sftpBuf`, `sftpOutBuf`, `cmdBuf`, `keyScratchA/B/Bin/Priv`, `vcBuf`/`vsBuf`/`icBuf`/`isBuf`, `ekBuf`/`ctBuf`/`qcBuf`/`qsBuf`, `kexOutBuf`, `trPub`, `signDataBuf`, `randBuf`, `ptsNameBuf`, `shellOutBuf`, `shellInBuf`).
  - `ServerRoot.Inv` (`SshServer.lean:198`) and `ClientRoot.Inv` (`SshClient.lean:181`) are raw conjunctions over concrete `ServerRoot`/`ClientRoot` fields rather than invariants on a projected abstract model. Changing any scratch buffer size or layout forces edits across step contracts.
- **No `Headline.Holds` trace theorem:** `sshServer` (`SshServer.lean:2201`) and `sshClient` (`SshClient.lean:1754`) only attach `invariant ServerRoot.Inv` / `invariant ClientRoot.Inv`; neither exports a `Headline.Holds` prefix-trace theorem.
- **Raw syscall-level trace assertions:** `trace_always_no_open_of_syscall` (`SshServer.lean:67`), `serverSendPkt` (`SshServer.lean:232`), and `serverRecvPkt` (`SshServer.lean:240`) reason over `Trace.Always (Trace.Calls (.syscall 1))` and `e.call.name ≠ .cfn "mp_open"` directly instead of typed `NetEvent`/`FsEvent`/`AuthEvent` predicates.
- **Unbundled wire codecs:** `Transport.lean:499` (`canonical_packetWireSpec`), `Channel.lean:518` (`decodeChannelRequest_encode`), `Sftp.lean:1632` (`decodeSftp_canonical`), `KexAuth.lean:649` (`canonical_kexInitP`), and `Keys.lean:1204` (`canonical_openSshEnvelope`) each prove `Parser.Canonical`, round-trip, and uniqueness/no-trailing lemmas ad-hoc instead of instantiating a shared `WireCodec T` bundle.

### 1.2 `Millipede/Examples/Wg/`
- **Partial state projection only:** `WgTable.lean:33` (`view iface rx peers : Phase`) and `WgIo.lean:261` (`Mon.phase`, `ctxOf`) project only the handshake/counter monitor `Phase`, while `WgRoot` (`WgIo.lean:245`, containing `iface`, `peers`, `peerKeys`, `rx`, `bufs`, `input`) has no unified `WgRoot.model`. Consequently, `WgTable.lean:105` (`PeerStateEq`) manually enumerates `p'.cur = p.cur ∧ p'.prev = p.prev ∧ p'.next = p.next ∧ p'.mon = p.mon ∧ p'.marks.stamp = p.marks.stamp`.
- **Raw byte-offset & magic-number leakage in trace specs:**
  - `WgProto.lean:87-109` defines raw extractors directly on `Event`: `byteAt e k`, `kindOf e := ((e.call.bytesIn.take 16).headD 0).toNat`, `counterOf e := decodeLE ((e.call.bytesIn.take 16).drop 8)`, `tagOf e`, `lastOf e`, `startsSession e := e.call.bytesIn.headD 0 == 115`, `peerOfLine e := (byteAt e 8 - 48) * 10 + (byteAt e 9 - 48)`.
  - `WgTable.lean:62` (`TunEvent`) and `Wg.lean:1180` (`wg_routes_conforms`) distinguish TUN writes from `"session ..."` log lines using `e.call.name = .syscall 1 ∧ (e.call.bytesIn.headD 0).toNat < 112` and raw IP offset `addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length`.
- **Unbundled message codecs:** `WgHandshake.lean:102` (`initMsgSpec`), `WgProto.lean:257` (`decodeLE_header_u64`), and `WgIo.lean:281` (`le32At`) encode/decode fixed-layout WireGuard messages (148-byte initiation, 92-byte response, 64-byte cookie, type-4 transport header) without a `WireCodec WgMsg` boundary.

### 1.3 `Millipede/Examples/Gzip/`
- **Concrete buffer state in trace invariant:** `GunzipRoot` (`GzipTool.lean:39`) and `GzipRoot` (`GzipTool.lean:1803`) mix stream progress (`crc`, `size`, `done`, `g.phase`) with 64–96 KiB scratch arrays (`inbuf`, `win`, `outbuf`, `raw`, `packed`, `hashes`). `GunzipStateOk` (`GzipTool.lean:567`) passes `r.g.snap r.inbuf r.win r.crc r.size` directly to `GunzipRunning`, and helper contracts like `stepOut` (`GzipTool.lean:602`) carry explicit frame equations (`r'.g.phase = r.g.phase ∧ ... ∧ r'.inbuf = r.inbuf`) and `WindowMatches hist r.g.pos.outPos.toNat r.win`.
- **Duplicated stdio externs and ad-hoc trace predicate:** `GzipTool.lean:55-58` declares `mp_getbyte`, `mp_putbyte`, `mp_flush`, `syscall 60 exit` locally and uses a file-local `PureEvents` predicate (`GzipTool.lean:66`, `515`).

### 1.4 `Millipede/Examples/Lz4/`
- **Missing trace invariant and `Headline.Holds` bridge:** `lz4c` (`Lz4.lean:109`) and `lz4d` (`Lz4.lean:155`) use `invariant fun _ => True` with no `trace (...)` predicate and no `Headline.Holds` theorem—even though `Lz4RoundTrip.lean:287-443` already proves `FrameChain` / `UnpackChain` and `pack_unpack_frame_runtime` over raw `Arr UInt8 packedMax`.
- **Duplicated stdio externs & unbundled frame codec:** `Lz4.lean:71-74` duplicates the exact same `mp_getbyte`/`mp_putbyte`/`mp_flush`/`exit` externs as `GzipTool.lean`. `Lz4Frame.lean:58,149-189` proves `decodeLE_le32`, `headerBytes_length`, `trailerBytes_length` manually instead of using a `WireCodec Lz4FrameChunk`.

### 1.5 `Millipede/Lib/`
- **`Parser.Canonical` is unbundled:** `Parser.lean:905` defines `Canonical p fmt` and `Codec.lean:3449` adds `reader_canonical` / `reader_canonical_unique`, but there is no `WireCodec T` structure bundling `(parse, encode, WellFormed, canonical, roundTrip)` with derived `unique` / `no_trailing` / `within` lemmas.
- **No shared stdio/stream event abstraction:** `BufIo.lean` (`RxState`, `TxState`, `BufReader`, `BufWriter`), `Io.lean` (`Input`, `Output`, `writeAll`), and `Sys.lean` expose raw syscall/C-fn events (`Trace.Calls (.syscall 1)`, `mp_getbyte`, etc.) without a typed `IoEvent` projection or reusable `Headline.Holds` trace-refinement wrapper.

---

## 2. Concrete Proposed Boundary Definitions

### 2.1 `Millipede/Lib/` (Shared Foundations)

1. **`WireCodec T` (`Millipede/Lib/Codec.lean`):**
   ```lean
   public structure WireCodec (T : Type) where
     WellFormed : T → Prop
     encode : Parser.Format T
     parse : Parser.Parser T
     canonical : Parser.Canonical parse encode
     roundTrip : ∀ v tail, WellFormed v → parse (encode v ++ tail) = some (v, tail)
   ```
   - **Bundled derived lemmas (proved once on `WireCodec T`):**
     - `WireCodec.unique`: `c.parse b₁ = some (v, []) → c.parse b₂ = some (v, []) → b₁ = b₂` (via `Parser.canonical_unique c.canonical`).
     - `WireCodec.no_trailing`: `c.parse b = some (v, []) → c.parse (b ++ extra) = some (v, []) → extra = []`.
     - `WireCodec.roundTrip_nil`: `c.WellFormed v → c.parse (c.encode v) = some (v, [])`.
     - `WireCodec.within_eq`: `Parser.within frame c.parse = some v → frame = c.encode v`.

2. **Typed `IoEvent` & Reusable `Headline.Holds` Bridge (`Millipede/Lib/Sys.lean` / `Io.lean`):**
   - **Shared `StdioExterns` + `StdioEvent`:**
     ```lean
     public inductive StdioEvent where
       | readByte (fd : UInt64) (res : Option UInt8) -- `none` = EOF
       | writeByte (fd : UInt64) (b : UInt8)
       | flush (fd : UInt64)
       | exit (status : UInt64)
     ```
     With `StdioEvent.ofEvent : Event → Option StdioEvent` and `StdioEvent.inputBytes / outputBytes : List Event → List UInt8` (replacing `PureEvents` in `GzipTool.lean` and missing trace specs in `Lz4.lean`).
   - **Reusable `Headline.Holds` bridge helper (`Reactor.prefixInvariant`):**
     Factor the 12-line boilerplate repeated in `wg_conforms` (`Wg.lean:1138`), `gunzip_decodes` (`GzipTool.lean:1777`), and `gzip_encodes` (`GzipTool.lean:2203`) into a single parameterized lemma taking `(obligations, contracts, meets, starts, holds, hTraceInv)` and discharging `∀ trace, machine.PrefixTraces start trace → Spec trace`.

---

### 2.2 `Millipede/Examples/Ssh/`

1. **State View (`ServerRoot.model : ServerRoot → SshServerModel`, `ClientRoot.model : ClientRoot → SshClientModel`):**
   - **Projected fields in `SshServerModel`:**
     - `phase : SessionPhase`, `closed : Bool`, `failed : Bool`
     - `transportState : TransportState`, `cipherActive : Bool`, `seqSend : UInt64`, `seqRecv : UInt64`
     - `authPhase : UserAuthPhase`, `authAttempts : Nat`, `maxAttempts : Nat`
     - `chanPhase : Nat`, `remoteEof : Bool`, `localEof : Bool`, `ptyOpen : Bool`
     - `openHandles : Nat` (or abstract `Fin 16 → Option HandleModel`), `rootPath : List UInt8`
   - **Invariants moved onto `SshServerModel.Inv`:** All phase-coupling invariants currently in `ServerRoot.Inv` (`SshServer.lean:198-216`: `UserAuthWf`, `Sftp.Channel.Wf`, `phase = .init → transportState = .init ∧ ¬cipherActive`, `phase.rank ≥ .authenticated → authPhase = .succeeded ∧ cipherActive`, `ptyOpen → phase = .shellActive`). Concrete buffer bounds (`vcLen ≤ 64`, `icLen ≤ 300`, `ptyCmdLen ≤ 256`) stay on a thin `ServerRoot.BufWf` predicate.

2. **Wire-Format `WireCodec` Instances:**
   - `Ssh.transportPacketCodec : WireCodec TransportPacketSpec` (wrapping `packetWireSpec` / `encodePacketSpec` from `Transport.lean:499`).
   - `Ssh.kexInitCodec : WireCodec KexInitSpec` (wrapping `kexInitP` / `encodeKexInitSpec` from `KexAuth.lean:597`).
   - `Ssh.channelReqCodec : WireCodec ChannelReqPacket` (wrapping `channelRequestP` / `encodeChannelRequest` from `Channel.lean:443`).
   - `Ssh.sftpCodec : WireCodec SftpPacket` (wrapping `decodeSftp` / `encodeSftp` from `Sftp.lean:1632`).
   - `Ssh.openSshEnvelopeCodec : WireCodec OpenSshEnvelope` (wrapping `openSshEnvelopeP` / `encodeOpenSshEnvelope` from `Keys.lean:1158`).

3. **Effect / Trace Refinement (`SshEvent`):**
   ```lean
   public inductive SshEvent where
     | netSend (msg : SshWireMsg)        -- lifted via Ssh WireCodec (Level 2)
     | netRecv (msg : Option SshWireMsg) -- none = malformed/unparsed wire frame
     | fsOpenBeneath (dirFd : UInt64) (path : RelPath) (mode : AccessMode)
     | fsRead (fd : UInt64) (bytes : List UInt8)
     | fsWrite (fd : UInt64) (bytes : List UInt8)
     | ptySpawn (cmd : List UInt8)
     | other (e : Event)
   ```
   `SshEvent.ofEvent : Event → SshEvent` replaces raw `.syscall 1` / `.cfn "mp_open"` checks in `SshServer.lean:67,232,240`, enabling a clean `sshServer_conforms` theorem via `Headline.Holds` (e.g., no `fsOpenBeneath` or `ptySpawn` before `SessionPhase.authenticated`, and every `fsOpenBeneath` targets a validated `RelPath` under `rootPath`).

---

### 2.3 `Millipede/Examples/Wg/`

1. **State View (`WgRoot.model : WgRoot → WgModel`):**
   - **Projected fields in `WgModel`:**
     - `phase : Phase` (subsuming `view iface rx peers` from `WgTable.lean:33`)
     - `routes : Routes` (from `iface.routes`)
     - `peerSessions : Fin 16 → Option SessionModel` (`valid`, `index`, `sendNext`, `stamp`)
   - **Invariants moved onto `WgModel.Inv`:** `AllInv` (`Session.Covers`), `AllStampMono` (`WgTable.lean:82`), and route-table well-formedness. `PeerStateEq` (`WgTable.lean:105`) simplifies to `r'.model.peerSessions = r.model.peerSessions`.

2. **Wire-Format `WireCodec` Instances:**
   - `Wg.msgCodec : WireCodec WgWireMsg` covering the 4 WireGuard packet types:
     - `initiation` (type `1`, 148 bytes, `WgHandshake.lean:102`)
     - `response` (type `2`, 92 bytes)
     - `cookieReply` (type `3`, 64 bytes, `WgCookie.lean`)
     - `transportData` (type `4`, 16-byte header + ciphertext, `WgProto.lean:257`)

3. **Effect / Trace Refinement (`WgEvent`):**
   ```lean
   public inductive WgEvent where
     | netSend (peerSlot : Nat) (msg : WgWireMsg)
     | netRecv (kind : Option WgMsgKind)
     | tunWrite (src dst : IpAddr) (payload : List UInt8) -- Level-2 parsed IPv4/IPv6 packet
     | sessionLog (peer : Nat) (role : Nat)                -- fdWrite starting with "session" (115)
     | poll
   ```
   `WgEvent.ofEvent : Event → Option WgEvent` eliminates `byteAt`, `kindOf`, `counterOf`, `startsSession`, and `(e.call.bytesIn.headD 0).toNat < 112` from `WgProto.lean:87-109` and `WgTable.lean:62`.

---

### 2.4 `Millipede/Examples/Gzip/` & `Millipede/Examples/Lz4/`

1. **State Views:**
   - **`GunzipRoot.model : GunzipRoot → GunzipModel` (`GzipTool.lean:39`):**
     Projects `{ phase : Nat, unreadIn : List UInt8, windowHist : List UInt8, crc : UInt64, size : UInt64 }` (hiding `inbuf : Arr UInt8 65536`, `win : Arr UInt8 98304`, `outbuf : Arr UInt8 65536`). `GunzipStateOk` (`GzipTool.lean:567`) becomes a predicate on `(r.model, trace)` instead of `(r.g.snap, r.inbuf, r.win, r.crc, r.size, trace)`.
   - **`GzipRoot.model : GzipRoot → GzipModel` (`GzipTool.lean:1803`):**
     Projects `{ pendingBits : List Bool, crc : UInt64, size : UInt64, done : Bool }` (hiding `raw`, `packed`, `hashes`).
   - **`Lz4Root.model : Lz4Root → Lz4Model` (`Lz4.lean:54`):**
     Projects `{ crc : UInt64, emittedBlocks : List (List UInt8) }` (or ghost-free `crc : UInt64` paired with `StdioEvent.outputBytes trace`).

2. **Wire-Format `WireCodec` Instances:**
   - `Gzip.headerCodec : WireCodec GzHeader` and `Gzip.trailerCodec : WireCodec GzTrailer` (`Gzip.lean:51,76`, `GzipSpec.lean`).
   - `Lz4.frameChunkCodec : WireCodec Lz4FrameChunk` (`header` / `block (len, payload)` / `trailer crc`, wrapping `Lz4Frame.lean:58-189`).

3. **Effect / Trace Refinement:**
   - Both `GzipTool.lean` and `Lz4.lean` use `Millipede.Lib.StdioEvent` (`readByte`, `writeByte`, `flush`, `exit`) and `Reactor.prefixInvariant` to prove `Headline.Holds`-backed `gunzip_decodes`, `gzip_encodes`, `lz4c_encodes`, and `lz4d_decodes`.

---

## 3. Before / After Theorem Signature Examples

### Example 1: `Wg` — `wg_routes_conforms` (`Millipede/Examples/Wg/Wg.lean:1180`)
- **Before (leaky raw syscall + magic byte + raw offset):**
  ```lean
  public theorem wg_routes_conforms ... :
      ∀ trace, machine.PrefixTraces start trace →
        ∀ e ∈ trace, e.call.name = .syscall 1 → (e.call.bytesIn.headD 0).toNat < 112 →
          ∃ routes : Routes, ∃ k, ∃ i : Fin routes.toList.length,
            addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some k ∧
            Longest routes.toList k i ∧ (routes.toList.get i).peer < 16
  ```
- **After (typed `WgEvent` + `WgModel`):**
  ```lean
  public theorem wg_routes_conforms ... :
      ∀ trace, machine.PrefixTraces start trace →
        ∀ pkt, WgEvent.tunWrite pkt ∈ trace.filterMap WgEvent.ofEvent →
          ∃ routes : Routes, ∃ k i,
            IpPacket.srcKey pkt = some k ∧ Longest routes.toList k i ∧ routes[i].peer < 16
  ```
  *Why more resilient:* Renumbering syscalls, changing log line prefixes from `"session"` (`115`), or changing IPv4/IPv6 header offset helpers only touches `WgEvent.ofEvent` and `IpPacket.srcKey`, leaving the theorem and all downstream proofs untouched.

### Example 2: `Ssh` — `Sftp` packet non-malleability & server trace safety (`Sftp.lean:1632`, `SshServer.lean:2201`)
- **Before (unbundled `Parser.Canonical` + no `Headline.Holds` trace theorem):**
  ```lean
  -- Sftp.lean:1632 (must manually re-derive unique / no_trailing / within per protocol)
  public theorem decodeSftp_canonical {b : List UInt8} {pkt : SftpPacket}
      (h : decodeSftp b = some pkt) : b = encodeSftp pkt
  -- SshServer.lean:2201 (only concrete state invariant, no trace theorem)
  mp program sshServer ... (root : ServerRoot) init serverInit step serverStep invariant ServerRoot.Inv
  ```
- **After (`WireCodec SftpPacket` + `SshServerModel` + `SshEvent` trace theorem):**
  ```lean
  public def sftpCodec : WireCodec SftpPacket := ...
  -- Unique / no_trailing / roundTrip_nil come for free from `sftpCodec`.

  public theorem sshServer_auth_before_sftp ... :
      ∀ trace, machine.PrefixTraces start trace →
        SshEvent.AuthBeforeSftp (trace.filterMap SshEvent.ofEvent)
  ```
  *Why shorter & resilient:* Adding a scratch buffer to `ServerRoot` only requires updating `ServerRoot.model` (one definition), not `ServerRoot.Inv` or `sshServer_auth_before_sftp`.

### Example 3: `Gzip` / `Lz4` — `stepOut` frame & `lz4d_decodes` (`GzipTool.lean:602`, `Lz4.lean:155`)
- **Before (`GzipTool.lean:602`):**
  ```lean
  private mp def stepOut (r : &mut GunzipRoot) (lo : UInt64)
      ensures ... →
        r'.g.phase = r.g.phase ∧ r'.g.head = r.g.head ∧ r'.g.z = r.g.z ∧
        r'.g.want = r.g.want ∧ r'.inbuf = r.inbuf ∧
        (∀ hist, WindowMatches hist r.g.pos.outPos.toNat r.win → ...)
  ```
- **After (`GunzipRoot.model`):**
  ```lean
  private mp def stepOut (r : &mut GunzipRoot) (lo : UInt64)
      ensures ... →
        r'.model = { r.model with
          windowHist := r.model.windowHist ++ r.model.pendingOut lo,
          crc := ..., size := ... }
  ```
  And in `Lz4.lean`, `lz4c_encodes` / `lz4d_decodes` gain `Headline.Holds` trace theorems over `StdioEvent` mirroring `GzipTool.lean:1777,2203` with ~15 lines via `Reactor.prefixInvariant`.

---

## 4. Payoff & Effort Estimate

| Module / Area | Proposed Boundary | Effort | Payoff | Recommended Priority |
|---|---|---|---|---|
| `Millipede/Lib/Codec.lean` | `WireCodec T` + derived `unique`/`no_trailing`/`within` | **Low** (~80 LOC) | **High** — unifies `Ssh`, `Wg`, `Gzip`, `Lz4` codecs | **1 (First)** |
| `Millipede/Lib/Io.lean` | `StdioEvent` + `Reactor.prefixInvariant` (`Headline.Holds` helper) | **Low** (~100 LOC) | **High** — deduplicates `GzipTool`/`Lz4` and enables `Lz4` & `Ssh` trace theorems | **2** |
| `Millipede/Examples/Lz4/` | `Lz4.frameChunkCodec` + `Lz4Root.model` + `lz4c_encodes`/`lz4d_decodes` | **Low–Med** (~180 LOC) | **High** — closes missing `Headline.Holds` trace gap in `Lz4` | **3** |
| `Millipede/Examples/Wg/` | `WgRoot.model` + `Wg.msgCodec` + `WgEvent` | **Medium** (~250 LOC) | **High** — eliminates magic byte `< 112` & raw `Event` offsets | **4** |
| `Millipede/Examples/Gzip/` | `GunzipRoot.model` / `GzipRoot.model` + `List Token` stage + `StdioEvent` migration | **Medium** (~250 LOC) | **Medium** — removes buffer frame-condition boilerplate in `GzipTool.lean` | **5** |
| `Millipede/Examples/Ssh/` | `ServerRoot.model`/`ClientRoot.model` + 5 `WireCodec`s + `SshEvent` + `Headline.Holds` | **High** (~500 LOC) | **Very High** — decouples 56-field `ServerRoot` and adds end-to-end `Headline.Holds` security theorems | **6 (Phased)** |

---

## 5. Compiler Proof Abstraction Barriers (`Compile/`, `Backend/`, `Object/`, `Target/`, `Link/`)

The same lack of abstraction shows up inside compiler proofs, where simulation and encoding proofs often manipulate raw list slices, flat byte arrays, and index arithmetic directly instead of going through algebraic views:

1. **`Core` & `Compile/LowerSim*` (Store & Frame Views):** Isolate cell-index arithmetic, slice-window offsets, and stack-slot frame layout behind algebraic store/frame separation lemmas (`Store.sliceView`, `Frame.disjointSlot`) so `LowerSim*` proofs reason about logical bindings and disjoint regions rather than raw `List Val` / stack-offset arithmetic.
2. **`Backend/` (`RegAlloc`, `Pipeline/*`, `SelStep`):** Factor liveness, register-file state, and frame-memory updates behind an abstract `RegState` / `MemView` algebra (read-after-write, disjoint-slot commutation) instead of unfolding concrete list/map updates in every optimization and selection proof.
3. **`Object/` & `Link/` (`ELF`/`MachO`/`PE`, `Loader`):** Lift relocatable sections, symbol tables, and relocation patching behind abstract `ImageLayout` / `RelocView` lemmas (already started with `Obj.WordWidth` symmetry) rather than repeating little-endian byte-slicing proofs per format.
4. **`Meta/` (`Frame.lean` + `Proofs.lean`):** Replace concrete field-by-field `N^2` preservation reasoning with abstract `Lens` + `Independent` footprint laws (`Track 1.0-FrameRule`).
