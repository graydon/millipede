# Work list

This file is the coordinator's live runbook and execution queue, kept so work can resume after an
interruption. Compiler, cost, proof-automation, and language backlog items live in
`doc/agents/NEXT.md`; detailed verification theorem specs, TCB boundaries, dependency layers, and Section 4 bug details for
the active roadmap live in `doc/plans/theorem_shopping_list.md`; deferred designs live in
`doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`; standing rules, optimiser constraints,
and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `bb7d2dd5` (`main`, `gate: green` 29/29, `test-rv32: green`, `test-rv32-exec: green`), `compiler` is `136,476` LOC
(`<= 150,000`, `lean-fmt` formatted), `stdlib` is `40,834` LOC, `examples` is `60,838` LOC, and
`tests` is `17,852` LOC. All 6 verified targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`,
`riscv32-linux`, `arm64-macos`, `x86_64-windows`) have 3-axiom headline and `CHeadline` theorems.

Current baseline on `main`: 6-target compiler + `Backend/Pipeline/` optimiser (`FrameMem`,
`Rotate`, `Peephole`) + shared `Target/RV/` core; `Lib/Parser`, `{ℓ : Secrecy}` `Lib/Codec`,
`mp codec`, `try?` sugar, `mp_auto_loops`, and struct-field slicing; ELF 32/64-bit `Obj.WordWidth`
symmetry and width-parameterized codecs; `F4.1`/`F4.2` canonical parser non-malleability and
`Map.toAssoc`; per-field `Secret` labels in `Meta` + Core `LabelCheck`/`LabelSound`/`CtSound`
(`LabelTree`); 8 promoted native Linux `mp extern syscall`s (`Track 1C-Part1`); tighter generic
cost bounds (`Driver.declareGeneric`); and SSH Stages 1–4 (TCP, jailed SFTP v3, PTY & shell
forwarding).

## In flight & next
- **Active workstreams:**
  - **SSH Stage 4 (`d20e2cb9` -> `4a05e519`):** landed on `main` (interactive PTY & shell
    forwarding across `Lib/Sys.lean`, `Session.lean`, `SshServer.lean`, `SshClient.lean`, minimal
    `scripts/examples/sys.c`, `scripts/examples/ssh/run.sh`; `doc/plans/ssh.md` retired;
    `gate: green` 28/28)
  - **Track Hygiene-CtSound (`033680dd` -> `c9fab97d`):** landed on `main` (`CtSound.lean` proofs
    factored to `<= 107` lines; `gate: green` 28/28)
  - **Track 1C-Part2 (`36a43ea2` -> `70aedeea`):** landed on `main` (`F5` — 7 pure-slice syscalls
    promoted to `mp extern syscall`, `sys.c` hardened with `copy_cstr` + `mp_open_beneath`,
    `SysShimSpec` + FD `e.call.args`; `gate: green` 28/28)
  - **Track 2W Pass W1 (`ff8e04ed` -> `e9e86fc3`):** landed on `main` (`WgCookie`, `WgRoute`, `Secret`
    keys + zeroization, cookie load-shedding, `WgProto`/`wg_conforms_send4_bound`; `gate: green`
    28/28)
  - **Track 2W Pass W2 (`3e292f55` -> `8769a73b`):** landed on `main` (`C1` `Noise_IKpsk2`
    pure-spec refinement `noise_ikpsk2_roundtrip`, `C2`/`C3` `Headline.Holds` trace lifts, `C5`
    two-peer UDP coupling `wg_session_coupled`, `F1` invalid-datagram non-mutation & table
    exhaustion fail-closed; `gate: green` 28/28)
  - **Track 1B-Delete (`c7ba3637` -> `021b2a66`):** landed on `main` (`Examples/Crypto/*` moved
    to `Lib/Crypto/` with `Field25519` dedup, `Examples/{Lru,Kv,Net,Servers,Sums,Small,Crypto}/`
    deleted, `Examples.lean`/`Tests/`/`scripts/` updated; `-14,672` lines; `gate: green` 28/28)
  - **Track 1.0-LibBoundaries (`69794326` -> `f5065c3b`):** landed on `main` (`WireCodec T` in
    `Lib/Codec.lean`, `StdioEvent` + `Reactor.prefixInvariant` in `Lib/Io.lean`, tests in
    `Tests/LibCodec.lean`; `gate: green` 28/28)
  - **Track 2S Pass S1 (`c147343f` -> `e01bee6c`):** landed on `main` (`ServerRoot`/`ClientRoot`
    sub-structing `< 18` fields each, Section 4 #1–#6 fixes, queued SSH hygiene,
    `A1`/`A3`/`A4`/`B1`/`B2`/`B3`/`D1`/`D2`/`D3`/`F1` lifted to `Headline.Holds` in
    `Examples/Ssh/Theorems.lean`, `--test-keys` in `test-examples.sh`; `gate: green` 28/28)
  - **Track 2S Pass S2 (`e98243f5` -> `855d21a6`):** landed on `main` (SSH Level-1/Level-2
    abstraction boundaries `SshServerModel`/`SshClientModel`, 5 `WireCodec`s, `SshEvent` +
    `Reactor.prefixInvariant`, `A2` `ssh_auth_session_bound_and_host_pinned`/
    `ssh_kex_session_id_and_keys_agree`, `A5` `ssh_session_coupled`/`ssh_sftp_encoders_refine`,
    all 7 `scripts/examples/ssh/run.sh` E2E checks pass; `gate: green` 28/28)
  - **Track Hygiene-Ssh (`d7661e54` -> `55fb7152`):** landed on `main` (split
    `Examples/Ssh/Sftp.lean` `decodeSftpBody_canonical` into 8 `<= 120`-line helpers, replaced raw
    channel bounds & key-derivation bytes in `Examples/Ssh/Theorems.lean`; `gate: green` 28/28)
  - **Track 2S-Prep (`f818d0af` -> `58e629c2`):** landed on `main` (`E5.1`, `A3.4`, `A3.1`, `B3`,
    `B2`, `D2`, `A4`, `A2` across `AeadProof.lean` & `Examples/Ssh/*`; `gate: green` 28/28)
  - **Track 1B-Crc32 (`3b7ff7f4` -> `0d13db3a`):** landed on `main` (`Lib/Crc32.lean` extracted;
    `Gzip/`, `Lz4/`, `Tests/Programs/{CostSized,Network}.lean`, and `scripts/test-examples.sh`
    migrated; `gate: green` 28/28)
  - **Track 1D-Followup (`92967f7a` -> `08947d40`):** landed on `main` (`LabelTree` in `Core`/
    `Meta`, Core `LabelCheck` + `LabelSound` + `CtSound` per-field `Secret` check, `info.perField`
    bypass removed; `gate: green` 28/28)
  - **Track NEXT-CostBounds (`3554f312` -> `910e6c8c`):** landed on `main` (`SelKit.maxInstrLen`
    step bounds, `Link.steps_le_machineBound`, `crc32` cost `2^30 -> 2^27`; `gate: green` 28/28)
  - **Track NEXT-CostSized (`50de197a` -> `e9e86fc3`):** landed on `main` (`Core/CostSized{,Proofs}`
    + `Tests/Programs/CostSized`, `generated.txt` +44 lines; `gate: green` 28/28)
  - **Track NEXT-CrossModuleExternCheck (`83cca854` -> `ffd1227f`):** landed on `main`
    (`Meta/{Events,Program}`, `Link/{Program,Steps}`, `Tests/{LinkChecks,Programs/CrossExtern*}`;
    `gate: green` 28/28)
  - **Track Refactor-ObjectProofs (`13c0e8eb` -> `e17813f4`):** landed on `main` (`-115` LOC
    in `Millipede/Object/`; `gate: green` 28/28)
  - **Track Perf-CheckSealedAndGrind (`14d1be0c` -> `c9fab97d`):** landed on `main`
    (`grind (abstractProof := true)` + `ShareCommon` + `checkSealed` local cache/fast path;
    `Line` `-41%`, `Ifs` `-37%`; `gate: green` 28/28)
  - **Track Perf-KeepsFromSpec (`1ea0ea8c` -> `70aedeea`):** landed on `main` (Wave 2 #3 — derive
    `keeps` from `spec` when `Guarded.rel` is in `f.Post`; `SshServer.olean.private` `-29.2%` /
    `-88.7 MiB`; `gate: green` 28/28, `test-elab-time` `26s`)
  - **Track Perf-AsyncMpDef (`500bd9ec` -> `88084899`):** landed on `main` (Wave 3 #6 — fork `mp def`
    proofs asynchronously via `Command.wrapAsyncAsSnapshot`; `gate: green` 28/28, `test-elab-time`
    `28s`)
  - **Track Refactor-TargetProofs (`cb930022` -> `7d6bbeac`):** landed on `main` (`-239` LOC in
    `Target/{X64,A64}/`; `gate: green` 28/28)
  - **Track Refactor-RVProofs (`e0a26a12` -> `ffd1227f`):** landed on `main` (`-439` LOC in
    `Target/RV*`; `gate: green` 28/28)
  - **Track NEXT-CT-Lower-V2 (`cg-run --mem 32G --cpus 48-59`):** extend Core leakage-trace noninterference
    through `lower` to `Flat` (`Backend/FlatLeakage.lean`, `Compile/LowerCt*.lean`,
    `Tests/LowerCt.lean`) with hard **`<= 3,000` LOC** budget, `LabelTree`-aligned, reusing
    `LowerSim*` + relational `PairStep` abstractions (original `ec30a898` held out at `15,895`
    LOC to protect the `150k` compiler ceiling; checkpoint `717599fb` compiles cleanly and needs
    compaction to `<= 3,000` LOC) — running
  - **Track 1.0-BackendAbstractions (`881654ca` -> `600e1d18`):** landed on `main` (shared
    `mapInstrLabels` + `Memory` view algebra in `Backend/LinStep.lean`, `step_renamed` in
    `Pipeline/Pad.lean`, deduplicated `DeadStore`/`FrameMem`/`SelMem`/`SelFixed`/`SelMoves`/
    `Unroll*`/`LicmSound`/`SelCall`; `gate: green` 28/28)
  - **Track 1.0-CompileAbstractions (`c0dec1a9` -> `1adc7340`):** landed on `main`
    (`WidePairPost`/`WideBinArgs`/`operand_eval_congr`/`execPure` across `LowerSimWide*`/
    `LowerSimValueProofs`/`LowerSimChecked`, `LockMode.join_*` in `LabelSoundLock`, `-419`
    compiler LOC; `gate: green` 28/28)
  - **Track NEXT-ExpSoundFits (`15240022` -> `ffd1227f`):** landed on `main` (`ValFits`/`StoreFits`
    through `Typed.Exp.sound`, `Exp.agrees_fits`, `Tests/TranslateFits`; `gate: green` 28/28)
  - **Track Refactor-BackendProofs (`829383f9` -> `78f51ae7`):** landed on `main` (`-382` LOC in
    `Backend/Pipeline/`; `gate: green` 28/28)
  - **Track Refactor-CompileProofs (`6c0c9a3c` -> `dd0b2bd8`):** landed on `main` (`-217` LOC in
    `Compile/LowerSim*`; `gate: green` 28/28)
  - **Track Refactor-LinkProofs (`68483949` -> `4a05e519`):** landed on `main` (`-249` LOC
    across 11 `Millipede/Link/` files; `gate: green` 28/28)
  - **Track Perf-UnitAndEqLemmas (`7738aad8` -> `70aedeea`):** landed on `main` (O(N) `UnitBridge` +
    trim unused `.eq_1`/`.eq_def`; `Wg.lean` `17m5s -> 13m8s`; `gate: green` 28/28)
  - **Track NEXT-GenericCostBounds (`444ec9f8` -> `4a05e519`):** landed on `main` (`145x–384x`
    tighter generic bounds in `Compile/Driver.lean`, `Tests/Programs/CostCalls.lean`;
    `gate: green` 28/28)
  - **Track Perf-TranslateAndLoop (`01a1c70b` -> `c9fab97d`):** landed on `main` (`ctorRecord`/
    `fieldOf` caching, read-only `FieldGet`, `init256` WHNF halved; `gate: green` 28/28)
  - **Track Perf-OpaqueSetters (`254f53e3` -> `88084899`):** landed on `main` (Wave 2 #5a — opaque
    `T.set_<f>` + `dsimproc setterProj` + `paramsHaveSetters`; `SshServer` `~24m -> ~12m`,
    `.olean.private` `300M -> 97M` / `3.1×` smaller, `SshClient` `188M -> 76M`; `gate: green` 28/28)
  - **Track Refactor-FrontCompileProofs (`56200de6` -> `4a05e519`):** landed on `main` (`-324` LOC
    across 11 `Millipede/Compile/` files; `gate: green` 28/28)
  - **Track Refactor-BackendCoreProofs (`028a1804` -> `c9fab97d`):** landed on `main` (`-265` LOC
    across 12 `Millipede/Backend/` files; `gate: green` 28/28)
  - **Track Refactor-CoreProofs (`a9d0e1f8` -> `c9fab97d`):** landed on `main` (`-203` LOC
    across 5 `Millipede/Core/` files; `gate: green` 28/28)
  - **Track NEXT-CT-Core (`12b67acb` -> `58e629c2`):** landed on `main` (`Core/Leakage.lean`,
    `Compile/CtSound.lean`, `Tests/CtSound.lean`; `gate: green` 28/28)
  - **Track Lib-MlKemSpec (`ccd21365` -> `010f76ce`):** landed on `main` (`0` compiler LOC, `MlKemSpec.lean` + `MlKem.lean` FIPS 203 pure specs & refinement proofs for `mlKem{KeyGen,Encaps,Decaps}Internal`, `ek` modulus check, FO implicit rejection, 32× lower `ctKem` cost, 0 warnings; `gate: green` 29/29)
  - **Track Lib-MlDsaVerifySpec (`e2f5b1ed` -> `5305de19`):** landed on `main` (pure FIPS 204
    verification specs & refinement for `mlDsaVerify` / `mlDsaVerify{44,65,87}` in
    `Lib/Crypto/MlDsa.lean`; Section 4 #9; `gate: green` 28/28)
  - **Track Hygiene-MetaAndLock (`ca8a9321` -> `b65e35f4`):** landed on `main` (`elabMpDef` and
    `letIn_lock` split into `<= 120`-line helpers, shared `structSetterName`/`parseSetterName?`;
    `gate: green` 28/28)
  - **Track 1.0-Tactics (`a7d55696` -> `f5065c3b`):** landed on `main` (`Meta/ProofLemmas.lean`
    `@[mp_*]`, `Meta/ProofTactics.lean`, `Lib/Proof.lean`, `Tests/ProofTactics.lean`, LZ4 `-84`
    LOC; `gate: green` 28/28)
  - **Track 1.0-Boundaries (`fb5cc495`):** completed design proposal (`doc/plans/abstraction_boundaries.md`
    at `673df0db`, updated with Level-2 semantic abstraction + compiler proof barriers at `cd4f7c57`)
  - **Track 1.0-MetaProgram (`8e8f5f09` -> `f5065c3b`):** landed on `main` (Stage D1 —
    `Link/ProgramBridge.lean` extracted, `Meta/Program.lean` `-473` LOC, `buildProgramBridge`
    decomposed; `gate: green` 28/28)
  - **Track 1.0-FrameRule (`1810e4f5` + `65e4c248` -> `f5065c3b`):** landed on `main`
    (`Meta/Frame.lean` `Lens`/`Independent` $O(1)$ frame theorems + `dsimproc [simp] setterProj` +
    `Tests/MetaFrame.lean`; `@[grind =]` setter lemmas retained in `Derive.lean` for post-`if`-split
    equalities inside `grind`; `gate: green` 28/28)
  - **Track 1.0-WgBoundaries (`cac7cb4d` -> `9588b938`):** landed on `main` (`WgRoot.model`,
    `Wg.msgCodec`, Level-2 `WgEvent` (`IpAddr`/`CidrPrefix`), `Reactor.prefixInvariant`, plus
    queued iter 10 `Wg` hygiene cleanups across `Millipede/Examples/Wg/*.lean`; `gate: green`
    28/28)
  - **Track 1.0-Lz4GzipBoundaries (`c9cd40c4` -> `e09232b8`):** landed on `main`
    (`Lz4.frameChunkCodec`, `Lz4Root.model`, `lz4c_encodes`/`lz4d_decodes`, `GunzipRoot.model`/
    `GzipRoot.model`, `Gzip.{header,trailer}Codec`, `StdioEvent` + `Reactor.prefixInvariant`;
    `gate: green` 28/28)
  - **Track 1.0-MetaUnify (`928c30eb` -> `e7d60969`):** landed on `main` (Stage D2 — unified
    pure/effectful WP/Hoare contract and proof plumbing across `Meta/{Statements,Proofs,Keeps,Effect}.lean`,
    `-56` net LOC; `gate: green` 28/28)
  - **Track 1.0-MetaCheckDedup (`46f07cca` -> `5afc553c`):** landed on `main` (Stage D3 —
    deduplicated `Meta/{Check,Label}.lean`, `-159` `Meta/` LOC, `Meta 17,320`; `gate: green` 28/28)
  - **Track Hygiene-MlDsa (`6a393d63` -> `6ee86611`):** landed on `main` (`mlDsaVerify{44,65,87}`
    param constants/proofs factored, `mlDsaVerifyHash`/`hintBitCheck` deduped, 6 `mp prove` blocks
    split `<= 120` lines in `Lib/Crypto/MlDsa.lean`; `gate: green` 28/28)
  - **Track 1.0-TargetOsAbstractions (`57ef42c3` -> `bb328a33`):** landed on `main` (shared
    `macos_fn_*`/`callServiceStub_*`/`windows_stepN_add`/`transfer_epilogue` helpers, all decls
    `<= 120` lines across `Target/A64/MacosProofs` & `Target/X64/Windows*`; `gate: green` 28/28)
  - **Track 1.0-ObjectAbstractions (`ad94881a` -> `3fe2d169`):** landed on `main` (`RelocatableLayout`/
    `elfLayout` in `ElfReadProofs.lean`, instantiated in `Dwarf.lean`, tightened `MachOLoadProofs`
    & `LinkProofs`, `-617` `Object` & `compiler` LOC, `Object 9,587`; `gate: green` 28/28)
  - **Track 1.0-TranslateAbstractions (`3164f0b3` -> `fc96856e`):** landed on `main` (unified
    `binK_some_signed`, `*_fits` over `fits : Bool`, `SoundAt` + `CalleesAgreeFits`/`CtxFits` in
    `Translate/{Sound,SoundScalar,Term}.lean`, `-397` `Translate` LOC, `Translate 3,990`;
    `gate: green` 28/28)
  - **Track 1.0-CoreLinkAbstractions (`ba6ad773` -> `bb328a33`):** landed on `main`
    (`StatePreserved`, `Exp.CheckedRun.earlyExit`, `ProgramCode.canonical_eq_of_noC`,
    `FnBuild.realisesWithin_of_core` in `Core/{CostSizedProofs,Interval,Sem}` & `Link/{Realise,Placed}`,
    `-254` `Core`+`Link` LOC, `Core 6,791`, `Link 8,110`; `gate: green` 28/28)
  - **Track 1.0-BackendSelAbstractions (`d2dec793` -> `07206aba`):** landed on `main` (factored
    `SelCall`, `AllocCheck`, `SelStep`, `SelFixed`, `FixedAsmRuns`, `SelTarget`, `-458` `Backend`
    LOC, `Backend 18,050`; `gate: green` 28/28)
  - **Track Hygiene-Lz4GzipAndProgram (`46a8ffd8` -> `4f12edb2`):** landed on `main` (shared
    `NoExit`/`PureEvents`/`ExitEventsStatus`/stdio triples in `Lib/Io.lean`, factored `Lz4.lean`
    `readArr_*`/`decompressBlock` + magic constants in `Lz4`/`Gzip`, split `Meta/Program.lean`
    `proveValAdmitsSurj`, `-209` lines; `gate: green` 28/28)
  - **Track 1.0-CompileBorrowTypeAbstractions (`ac1534f9` -> `96efbda3`):** landed on `main`
    (`ExpSound`/`ArmsSound`, `Ghost.covered_iff`/`linked_iff`/`post_exit_mono`, `loop_iterate_keeps`
    across `Compile/{BorrowSound*,TypeSound*}.lean`, all decls `<= 97` lines, `-500` `Compile` &
    `compiler` LOC, `Compile 46,957`; `gate: green` 28/28)
  - **Track 1.0-CompileInlineCCallAbstractions (`dada5397` -> `7fc69b13`):** landed on `main`
    (`CallSetup`, `CCallSetup`, `eval_embed_*`, `cAgree_*` across `Compile/{InlineCall,InlineFrame,InlineProofs,CCallProof}.lean`,
    0 decls `> 120` lines, `-438` `Compile` & `compiler` LOC, `Compile 47,457`; `gate: green` 28/28)
  - **Track Hygiene-IoAndSsh (`50b19353` -> `13227701`):** landed on `main` (named `sysReadNr`/
    `sysWriteNr`/`sysExitNr` in `Lib/Io.lean`, named SSH/SFTP constants in `Examples/Ssh/`,
    deduped `ClientRoot.Inv`/`ServerRoot.Inv` via `r.model.Inv ∧ r.BufWf`, `-28` LOC; `gate: green` 28/28)
  - **Track 1.0-WindowsCHeadline (`3cd240c8` -> `4c03fa39`):** landed on `main` (`X64.x64_windows_cheadline : X64.windowsCStatement`, closing all 6 `CHeadline` targets, 3 standard axioms `[propext, Classical.choice, Quot.sound]`, `+171` compiler LOC; `gate: green` 28/28)
  - **Track 1.0-BackendCodegenAndBench (`9d520aac` -> `d56913b6`):** landed on `main` (`+352` compiler LOC, `<= 90` lines/decl; repaired `scripts/bench.sh` on 6 `Lib/` kernels, `chachaBlock` `-36.7%`, `ctEqBytes` `-14.5%`, `crc32` `-11.1%` / `1.10x` `gcc -O1`; `gate: green` 29/29)
  - **Track 1.0-IsaDifferentialFuzz (`a40f7f3c` -> `010f76ce`):** landed on `main` (`+3` compiler LOC; fixed real x86-64 `rotl32CL`/`rotl32I` `k = 0` upper-32-bit zero-extension bug in `Target/X64/Sem.lean`, fixed `test-rv64-exec.sh --seed-bug`, added `test-rv32-exec.sh`, 1,950 fuzz cases across 4 Linux ISAs; `gate: green` 29/29)
  - **Track 1.0-WarningsAndVisCleanup (`ebc9e562` -> `010f76ce`):** landed on `main` (`-19` LOC, 38 warnings -> 0 across `MillipedeLib`, `NewRefOk.{covered,pairs}` demoted to `private` in `BorrowSoundBorrow.lean`; `gate: green` 29/29)
  - **Track 1.0-CostSizedExcl (`8586c8e7` -> `d56913b6`):** landed on `main` (`+282` compiler LOC, `<= 110` lines/decl; preserves `Core.Exp.sized` across `&mut` calls/arithmetic/per-field writes, `BufIo.compactSlice` `2^41 -> 2048 + 512·len`, `generated.txt` `+242/-0`; `gate: green` 29/29)
  - **Track 1.0-CompileLabelAbstractions (`174eb893` -> `d56913b6`):** landed on `main` (`-669` compiler LOC across `LabelCheck`/`LabelSoundLock`/`LabelSoundFn`, max decl `94` lines; `gate: green` 29/29)
  - **Track 1.0-MacosProofsAbstractions (`ffd7dff8` -> `d56913b6`):** landed on `main` (`-1,033` compiler LOC in `Target/A64/MacosProofs.lean`, max decl `98` lines; `gate: green` 29/29)
  - **Track 1.0-WindowsProofsAbstractions (`baebe89c` -> `01a38b9f`):** landed on `main` (`-1,067` compiler LOC across `Target/X64/Windows*.lean`, max decl `114` lines, `test-pe` + Wine green; `gate: green` 29/29)
  - **Track 1.0-ObjectDwarfAbstractions (`22c3900b` -> `01a38b9f`):** landed on `main` (`-446` compiler LOC across `Object/Dwarf.lean` + `ElfReadProofs.lean`, max decl `79`/`95` lines, removed `Classical.choice` from `encodeDebugInfo_drop_typeOffset`; `gate: green` 29/29)
  - **Track 1.0-MetaProgramSplit (`c5d3cea5` -> `01a38b9f`):** landed on `main` (`-465` compiler LOC; `Meta/Program.lean` `1,856 -> 452` lines with `ProgramSurj` + `ProgramObligations`, max decl `63` lines, `test-generated` 0-diff; `gate: green` 29/29)
  - **Track 1.0-MetaTranslateAndProofs (`1f24d8aa` -> `8f472e7d`):** landed on `main` (`-353` compiler LOC across `Meta/Translate.lean` + `Proofs.lean`, max decl `66` lines including split `viewCallee`, `test-generated` 0-diff; `gate: green` 29/29)
  - **Track Hygiene-Iter13 (`cg-run --mem 32G --cpus 24-35`):** 6h audit iter 13 cleanups (`Lib/Crypto/MlKem{,Spec}.lean`, `MlDsa.decompose_u64`, `scripts/{a64,rv64,x64}` fuzz generators, 3 dead private theorems) — running
  - **Track 1.0-TranslateSoundAbstractions (`cg-run --mem 32G --cpus 0-11`):** `Translate/Sound.lean` (`3,499` lines) + `SoundScalar.lean` proof abstraction & compaction (budget `<= -500` compiler LOC) — running
  - **Track 1.0-StdlibUtf8AndPath (`bf1713ca` -> `bb7d2dd5`):** landed on `main` (`0` compiler LOC, verified `Lib/Utf8.lean` RFC 3629 + `Lib/Path.lean` `SafeRelPath` + `Tests/Programs/LibUtf8Path.lean`, `generated.txt` `+88/-0`, 0 warnings; `gate: green` 29/29)
  - **Track 1.0-CodegenAllocAndLoopOpt (`cg-run --mem 32G --cpus 12-23`):** diagnose & close `~7x` `sha256`/`blake2s` runtime gap vs `gcc -O1` in `Backend/Alloc.lean` & `Backend/Pipeline/` — running
  - **Track 1.0-SshMlKemRefinement (`cg-run --mem 32G --cpus 36-47`):** lift FIPS 203 `MlKemSpec` into SSH hybrid KEX (`Examples/Ssh/Crypto.lean` + `Theorems.lean`) — running
  - **Track 1.0-Borrow2Surface (`ed20e493` -> `f788b77f`):** landed on `main` (`+589` compiler LOC, `Exp.borrow2` surface syntax + `Tests/MetaBorrow2.lean` + `Translate/Sound.lean` iter 12 split, `generated.txt` updated; `gate: green` 28/28)
  - **Track NEXT-SecretArraySliceLen (`0fc43414` -> `70aedeea`):** landed on `main` (fixed public
    array length tracking across whole writes & lending calls in `Compile/Label{Check,Sound*}`,
    `Tests/MetaLabels`; `gate: green` 28/28)
  - **Track Hygiene-UnitBridge (`1b04141f` -> `9382a9e8`):** landed on `main` (`Meta/Unit.lean`
    `publishUnitBridge` split into 10 focused `<= 120`-line helpers; `gate: green` 28/28)
  - **Track Hygiene-LabelAndSys (`5ebea552` -> `774edb28`):** landed on `main`
    (`LabelSound{Lock,Fn}.lean`, `Tests/MetaLabels.lean`, `Lib/Sys.lean` factored & named;
    `LabelCheck.lean` dedup deferred; `gate: green` 28/28)
  - **Post-Land Hygiene Cleanup (`00822598` -> `084e17ac`):** landed on `main` (`gate: green` 28/28)
- **Standing crons:**
  - **Hourly watchdog & parallelism (`0 * * * *`):** checks for stuck/spinning `lean` processes
    (`> 45m`), duplicate `lake` trees, RAM headroom (`< 110 GiB`), and keeps 3–4 disjoint
    workstreams active when `< 90 GiB` is used.
  - **6-hour code-hygiene audit (`0 */6 * * *`):** Last audit at `a6d1c013` (2026-12-29T02:03Z,
    iter 13 covering `d8427dc0..a6d1c013` via `fe1a4010`): `Compile/{TypeSound*,BorrowSound*}`,
    `Translate/{Sound,Term}`, `Target/X64/{Windows*,Sem,SelOkBin}`, `Meta/{Check,Ir}`, `Lib/Io`,
    `Lib/Crypto/X25519`, `Examples/Ssh/{KexAuth,Theorems}`, and all modified scripts are **clean**
    (`lean-code.pl`: 0 findings). Actionable findings:
    (1) `Meta/Translate.lean` `def viewCallee` (141L) folded into active `Track 1.0-MetaTranslateAndProofs`
    (already split to 66L);
    (2) queued for `Track Hygiene-Iter13` on next free slice: `Lib/Crypto/MlKem{,Spec}.lean`
    dead/duplicated tactic branches & FIPS 203 named constants (`kpke{KeyGen,Encrypt,Decrypt}`,
    `copySlice`/`ctEq32`), splitting `scripts/{a64,rv64,x64}` fuzz generators, deleting 3 dead
    private theorems (`BorrowSoundCall.mem_live_push`, `BorrowSoundPlace.allPointBelow_of_heldElems`,
    `Sftp.parseOneDirent64_len_lt`), `MlDsa.lean` `decompose_u64` (127L), and (after `SshMlKemRefinement`)
    remaining `Examples/Ssh/` constants (`0x0D`/`0x1A`/`0x5a`/ASCII) + `Transport.lean` `mp prove` splits.
  - **12-hour modularity audit (`0 */12 * * *`):** Last scheduled audit at `f68ec89e` (2026-12-28T22:17Z,
    covering `6ee86611..f68ec89e`): **CLEAN**. `test-modularity.sh`, `test-ref-guard.sh`,
    `test-scan-seeds.sh` (10 seeds), `test-meta-audit.sh` (573 modules audited, 0 findings; 13+4
    seeded refusals ok), `precommit-modularity.sh 6ee86611 f68ec89e`, and independent `research`
    diff review (`9a2114f9`, verifying `Meta/`, `Link/`, `Core/`, `Target/`, `Compile/`,
    `Backend/`, `Object/`, `Translate/`, `Lib/`, `Examples/`, `lakefile.toml`, and `scripts/`)
    all pass. `scripts/test-multimodule.sh` edit in `91b00e4a` only pinned `LC_ALL=C sort` so
    symbol order is independent of container locale (`C.UTF-8` vs `en_US.UTF-8`). `core.hooksPath`
    is `scripts/githooks`; container has no external `/home/dev/.millipede-guard.pin`. Minor
    visibility nit (`BorrowSoundBorrow.lean:288,306` `NewRefOk.{covered,pairs}` can be `private`)
    noted for next hygiene pass.
- **Queued consolidated roadmap (self-contained, bottom-up, batched to avoid throwaway work):**
  - *Reference:* Subagents executing Tracks 1A–1D, 2W, and 2S MUST consult
    `doc/plans/theorem_shopping_list.md` for full theorem sketches, TCB boundaries, required
    infrastructure, dependency layers, and Section 4 bug details (notably items `A1`–`A5`,
    `B1`–`B3`, `C1`–`C5`, `D1`–`D3`, `E5` part 1, `F1`, `F4.1`/`F4.2`, `F5`, and Section 4
    #1–#9).
  0. **Track 1D-Followup (after `01b26648` hygiene cleanup lands) — Core per-field `LabelCheck` + `LabelSound`:**
     - Generalize `Compile/LabelCheck.lean` (`Cell` / `fnOk`) and `Compile/LabelSound*.lean` to
       check per-field `Secret` struct labels in Core (removing the `info.perField` bypass at
       `Compile/LabelCheck.lean:535`) so `LabelSound.statement` covers reactor functions with
       `Secret` struct fields (`D1`).
  1. **Track 1B (after SSH Stage 4 lands) — Examples pruning & `Lib/Crypto` consolidation:**
     - Move CRC-32 (`Examples/Net/Udp.lean`) → `Millipede/Lib/Crc32.lean` (updating `Gzip/` &
       `Lz4/`).
     - Move `Examples/Crypto/*` (`Aead`/`AeadFacts`/`AeadProof`/`Poly1305`/`CtA`/`Rfc8439`,
       `Blake2s`/`Hkdf`/`Rfc7693`, `X25519`/`Rfc7748`) → `Millipede/Lib/Crypto/`, deduplicate
       `Examples/Crypto/Field25519.lean` vs `Lib/Crypto/Field25519.lean`, add `aeadOpen_some_iff`
       + `out' = out` on tag mismatch (`E5` part 1), and delete redundant `CtB.lean` &
       `Record.lean`.
     - Delete `Millipede/Examples/{Lru,Kv,Net,Servers,Sums,Small,Crypto}/` and update
       `Millipede/Examples.lean`, `Millipede/Tests/` (preserving compiler/cost/program tests via
       clean fixtures), and `scripts/` with zero weakened guards.
  2. **Track 1C (after SSH Stage 4 lands) — `F5` Syscall-shim hardening & TCB reduction:**
     - Fix `scripts/examples/sys.c` (`AT_FDCWD` symlink-escape hole in `mp_open` → `openat2`
       with `RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS` or `O_NOFOLLOW` from `rootFd`; add
       embedded-NUL guards in `mp_open`/`mp_lstat_path`/`mp_mkdirat`/`mp_unlinkat`/`mp_renameat`;
       factor `copy_cstr` & named errno/stat constants from 6h hygiene audit `c225c73d`).
     - Promote clean pure-slice Linux syscalls (`getrandom`, `listen`, `accept`, `lseek`,
       `pread64`, `pwrite64`, `mkdirat`, `unlinkat`, `renameat`, `getdents64`) to verified
       `mp extern syscall`s across `Target/{X64,A64,RV64}/Syscall.lean` + `Lib/Sys.lean` where
       clean; expose `e.call.args` on `tryPread`/`tryPwrite`/`tryFstatSize`/`tryGetdents64` for
       FD tracking; add `SysShimSpec` + differential checks for remaining `sys.c` shims.
  3. **Track 2W (after Layer 1) — WireGuard combined verification passes (`Millipede/Examples/Wg/`):**
     - *Pass W1 (bugs + trace security + hygiene):* Fix Section 4 #8 gaps (`WgCookie.lean` proofs
       for `hchacha20`, `xaeadSeal`/`xaeadOpen`, `cookieKey`/`makeCookie`/`sealCookie`/`openCookie`,
       `mac1Ok`/`mac2Ok`; replace non-CT `sameAt` with `Codec.ctEqMask`; wire responder cookie
       load-shedding; remove `storeKey` public release using `Secret` fields from Track 1D;
       prove `WgRoute` `addRoute`/`dstKey`/`srcKey` RFC CIDR/header bit-level specs). Lift into
       `WgProto` + `Headline.Holds` trace theorems:
       - `C2`: Inbound/outbound CryptoKey `AllowedIPs` routing down to TUN `fdWrite`/`mp_send`.
       - `C3`: Transport anti-replay (counter marked strictly after `openMsg`, no counter causes
         two TUN writes) + `stampAfter` TAI64N strict monotonicity on accepted type-1 init.
       - `C4`: Cookie anti-amplification UDP bound (`≤ 64/148` cookie reply, `0` sends/`0` DH on
         bad `mac1`).
       - `C5` (expiry) & `D2`: `clock_gettime` 180s `rejectAfterTime` enforcement + key
         zeroization on expiry/rekey/exit.
       - `D1` & `D3`: `LabelSound` zero-key-leakage + no plaintext TUN packet on UDP +
         `mp.constantTime` / minimal-declassification audit.
       - `F1`: Invalid datagrams leave all peer `cur`/`prev`/`window`/`mon` state untouched and
         exhausted peer/route tables fail closed.
     - *Pass W2 (handshake & coupling):* `C1` (`Noise_IKpsk2` pure-spec refinement for
       `WgHandshake`/`WgResponder`, parameterized on X25519 DH commutativity) + `C5` (two-peer
       compiled `wg` coupling over reordering UDP).
  4. **Track 2S (after Layer 1) — SSH & SFTP combined verification passes (`Millipede/Examples/Ssh/`):**
     - *Pass S1 (bugs + hygiene + trace security):* Fix all Section 4 #1–#6 gaps (`SshServer`
       `mp program` `trace` clause covering all 7 FS externs; remove/gate silent
       `serverInitDefaultKeys` `0x31`/`0x42` fallback behind `keysLoaded`; call
       `serverSftpCloseAllHandles` on all error paths + track `canRead`/`canWrite` in
       `HandleTable`; `strict-kex` + `first_kex_packet_follows` + check `"ssh-userauth"` service
       name + expose `NegotiatedKex` from `sessionNegotiateKex`; OpenSSH-standard
       `chacha20-poly1305@openssh.com` dual-key length encryption + BE `seq` + non-zero padding;
       move `hostSk`/`userSk`/`encKeyBytes`/`decKeyBytes` to `Secret` fields + add zeroization
       postconditions & scrub `trBuf`/`dk`/`xSkS`/`rawK`; enable `set_option mp.constantTime
       true`; apply `6b4aa975` stale-comment/dead-code cleanup and `c225c73d` 6h hygiene
       refactor). Prove over `Headline.Holds`:
       - `A1`: Pre-auth confinement of all 7 FS externs across `serverStep`/`sshServer`.
       - `A3`: `strict-kex` Terrapin prefix-truncation impossibility + no algorithm downgrade +
         canonical parser non-malleability (`Transport`, `Keys`, `KexAuth`, `Sftp` via `F4.1`).
       - `A4`: Trace-level AEAD nonce uniqueness & monotonic `seq < sshSeqMax`, no plaintext
         fallback after `NEWKEYS`, and bounded rekeying.
       - `B1`: Syscall-trace path-jail confinement (`rootFd` + `openat2` / `O_NOFOLLOW` relative
         paths only).
       - `B2`: `FdTracker` handle/FD ownership, injectivity, mode discipline, no use-after-close,
         and zero leaked FDs on exit.
       - `B3`: `getdents64` pure spec + `FXP_NAME` refinement (no stale stack byte leak).
       - `D1`, `D2`, `D3`, `F1`: `LabelSound` zero-key-leakage + no-plaintext-after-`NEWKEYS`,
         zeroization, `mp.constantTime`/declassify audit, bounded pre-auth crypto & handle
         exhaustion non-interference.
     - *Pass S2 (auth & two-party coupling):* `A2` (session-bound Ed25519 host/user-auth
       refinement against pure `Ed25519`/`Sha256`/`MlKem` specs, parameterized on X25519 DH
       commutativity) + `A5` (full `sshGlobalFull` two-party coupling `sshServer ↔ sshClient` +
       `SshServer`/`SshClient` SFTP encoder refinement).
- **Deferred / Postponed / Skipped:**
  - **Nebula (`slackhq/nebula`):** postponed for a subsequent week (see `doc/plans/nebula_evaluation.md`).
  - **Theme E (`E1`–`E4` algebraic crypto proofs: Ed25519 group law, ML-KEM-768/ML-DSA full math,
    X25519 DH commutativity):** deferred unless requested later (`A2`/`C1` refine against pure
    specs and parameterize on DH commutativity).
  - **SIMD (`doc/plans/simd.md`):** remains deferred per `DECISIONS.md` item 39.
  - **Skipped:** `F2` (`Lz4` CLI trace theorems), `F3` (`Kv` linearizability), `F4.3` (`LruServer`
    trace lift), and `Lz4` trace obligations (Section 4 #10).

### Compiler & elaborator performance roadmap (owner-approved, #1–#6)

- **Wave 1 (all 3 landed on main):**
  - **#1 + #2 (`Track Perf-CheckSealedAndGrind`, `14d1be0c` -> `c9fab97d`):** landed (`Line` `-41%`, `Ifs` `-37%`).
  - **#4a (`Track Perf-TranslateAndLoop`, `01a1c70b` -> `c9fab97d`):** landed (`bench` `15.8s -> 11.2s`, `init256` WHNF halved).
  - **#4b (`Track Perf-UnitAndEqLemmas`, `7738aad8` -> `70aedeea`):** landed (`Wg.lean` `17m5s -> 13m8s`).
- **Wave 2 (landed on main):**
  - **#3 (`Track Perf-KeepsFromSpec`, `1ea0ea8c` -> `70aedeea`):** landed (`SshServer.olean.private` `-29.2%` / `-88.7 MiB`).
  - **#5a (`Track Perf-OpaqueSetters`, `254f53e3` -> `88084899`):** landed (`SshServer` `~24m -> ~12m`, `.olean.private` `300M -> 97M`, `SshClient` `188M -> 76M`; example-side `ServerRoot` sub-structing folded into `Track 2S Pass S1`).
- **Wave 3 (landed on main):**
  - **#6 (`Track Perf-AsyncMpDef`, `500bd9ec` -> `88084899`):** landed (`Command.wrapAsyncAsSnapshot`, `test-elab-time` `28s`, `gate: green` 28/28).

## Resource and memory cap

The devcontainer runs under `agents-work.slice`, nested inside the unmounted outer `agents.slice`
(`120 GiB` hard cap, `0` swap) on a 72-core / `188 GiB` host, leaving `68 GiB` untouched so the
host never pages. Heavy builds, tests, and language servers run inside leaf cgroups under
`/run/agent-cgroup/agents` via `scripts/agent/cg-run`:

- Pool `/run/agent-cgroup/agents` enforces `memory.max = 108 GiB`, `memory.swap.max = 0`, and
  `memory.oom.group = 0`, keeping `12 GiB` inside `agents.slice` for container shells and editor
  services while letting an aggregate OOM kill only the largest leaf task.
- Each leaf cgroup sets `memory.swap.max = 0`, `memory.oom.group = 1`, and `pids.max = 4096`, and
  reaps all descendants atomically with `cgroup.kill` on exit or signal.
- Run worker tracks with `scripts/agent/cg-run --name <track> --mem 32G --cpus <slice> -- ...`,
  using disjoint 10–12 core `taskset` slices so 4–5 tracks keep the machine busy while sharing the
  `108 GiB` pool.
- `scripts/gate.sh` (`72G`), `scripts/quick.sh` (`32G`), and `scripts/agent/leanq` (`12G`) wrap
  themselves automatically, and `scripts/agent/install-shims.sh` installs `~/.local/bin/{lake,lean}`
  shims so direct invocations stay bounded too. Inspect live usage with `scripts/agent/cg-run --status`.

## How a merge is done

From a clean merge worktree, `git merge --no-ff --no-edit --no-gpg-sign <branches>`, verify
`! git grep -nE '^(<<<<<<<|=======|>>>>>>>)' -- . ':!scripts/test-*'`, run `scripts/gate.sh`
and `lake build MillipedeLib MillipedeMulti`, fast-forward `main`, sync warm `.lake`, and refresh
`Millipede/Examples/Small/Basic.setup.json`.
