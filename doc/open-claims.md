# Open claims

This file lists what is stated but not proved, what the compiler refuses, what is not built, what
the automation cannot do, and the redundancy kept on purpose.

## Open statements

An open statement is a `def X.Statement : Prop` with no proof, listed on a line of the form
`- \`X.Statement\` — file — what blocks it`. `scripts/check/audit.sh` accepts such a definition only when
a theorem proves it or when it is listed here.
- `LibOpt.optimize_cost.Statement` — Millipede/Opt/Lib.lean — that the library optimiser never raises
  a member's static step bound (`FLib.cost`) at any bounds of the imports. Each pass is proved to keep
  a run's steps (`Pass.StepsOk`, `LibOpt.body_steps`); the static bound `Exp.cost` needs the same
  per-pass lemmas, starting with the static form of `Exp.subst_steps`.
- `ModulesSound.Statement` — Millipede/Link/Headline.lean — that modules compiled alone by
  `Mod.build` link to bytes sound for the root program: `modules_sound_words` (Millipede/Link/ModBuild.lean)
  proves it when every exported function is word-only (`LinkWords`: no reference view, at most six
  parameters, a canonical result returned in words, and no reference view of an interface
  definition). For a reference export whose result comes back in words, whose `&mut` referents
  and result have canonical types, which takes no shared reference and whose signature passes no
  slice and no owned parameter by address (`RefDef.wholeConv`), `srcPreDomRef`
  (Millipede/Link/SrcDomRef.lean) puts a C caller's entry in the export's domain, but no link proof
  uses it yet: the export contract (`ImpSrcC`) still needs the chosen answer related to the Core
  result, importers need `OpenHooksR` from the link, and the build proofs (`Mod.front_ok_words`)
  still read the split of a module without reference exports. A shared reference parameter needs
  `Part.dom_of_ends` to give `SharedApart`, the run property that no store hits a shared range,
  which no pass lemma carries yet. A reference export's function is its self call's code with the
  exit stores (`refExportKey`, Millipede/Top/RefExtras.lean), which `exportRunRef_split` describes
  when its stores can run (`PadExitOk`); nothing records that a padded referent's type is
  `Ty.Built`, so `PadExitOk` and the field `padOk` of `RefStatic` stay premises. A module that calls
  its own export with exit stores gets a second function of the export's name and is refused. The
  stores of an export by value whose result goes through the result pointer are appended to its
  function after the split (`ModSrc.padExits`), so no theorem describes that code yet
  (`Flat.padExitVal` proves what it does).
- `RefViewsAgree.Statement` — Millipede/Link/RefLink.lean — that the front accepts only modules
  whose reference views agree with their added functions (`ModSrc.ViewsAgree`: the table finds
  `d.toFnDef` by the name of each view `d`). The front cannot compare a function with a view's
  `toFnDef` because Core terms have no decidable equality, so the agreement must come from how
  `#mp_mod_srcs` builds a module's functions from its views.
- `BuildConvs.Statement` — Millipede/Link/BuildConvs.lean — that every export of a module built
  by `Mod.build` meets the contract of the convention its signature records: slices lending the
  cells their length word counts, owned parameters outside frame slots passed as the addresses of
  caller copies, and results through the result pointer, which Tests/RefExport.lean exercises from
  C and across modules. It needs the export run over `ExportConv` for by-value code and for
  `refRootCode` with slice extents, and `ParamDenotes` (Millipede/Link/SrcPre.lean) to read a
  slice's length from the following parameter's word, as `SigConv.ranges` does.
- `Mod.buildL` (Millipede/Top/ModFrontL.lean) refuses a call with reference arguments by signature
  that passes a view of part of an array, so module C of `Tests.Sep.C` is still compiled by
  `Mod.buildI` in Tests/ModSrcL.lean. Its facts (`BuildLFacts`, Millipede/Link/BuildLFacts.lean) do
  not yet discharge `BuildIFacts` (Millipede/Link/BuildIFactsHyp.lean), which needs three changes to
  fit the build: an import's empty callee has the interface's declared result type `x.res`, the
  unit's functions are the resolved table with the own members renamed to their symbols (`Mod.nameL`),
  and a member with a reference view is compiled by `Mod.addRefMember`, not `addFnSig`.
- `LowerCallRefSig.Statement` — Millipede/Compile/LowerCallRefSig.lean — that a call with
  reference arguments by signature simulates the Core call when the run hooks its callee with a hook
  that meets `RefSigHookSound`. `Exp.HookOkR` takes the claim as a conjunct at each such call, so
  `lowerM_sound` covers these calls only through it. The proof needs the caller's half of
  `callRefHook` (`callRef_pass`, `callRef_backM`, `callRef_word_cont`,
  Millipede/Compile/LowerCallRef.lean), which reads the callee's body for its word parameters and for
  the hand-back of its slice parameters, restated over the convention's word parameters and the
  contract's final values (`RModes.FinalAt`).
- `importConvHook.Statement` — Millipede/Link/BuildConvs.lean — that the hook of a reference import
  answers at every call site, including views of some of a slice's cells: `importRefHook` proves
  it only at call sites with whole views (`RefHookSoundW`) and for kinds without slices or copies
  (`RModes.paramKinds`), and it needs the same `ParamDenotes` change.
- `A64.abiOps_laws.Statement` — Millipede/Target/A64/SelBProof.lean — the call and return laws of the arm64 module selector. The result moves' laws are proved (`A64.CSel.resLaws`, Millipede/Target/A64/SelBAbi.lean). The law `run_call` is blocked in the shared layer: it asks that the state at `bl` be at a direct call (`isa.callAt t = some ag`), but arm64's `isa` has no `callTarget`, because `Isa.Laws.call_sp` (Millipede/Target/Isa.lean) requires a direct call to move the stack pointer and `bl` does not, and `RunBefore.of_keep` derives `NoCall` from an unchanged stack pointer. The runs of the entry and of the return tail also wait.
- `A64.cCostModel` — Millipede/Target/A64/SelB.lean — not calibrated: scripts/agent/kappa.lean calibrates the whole-program backends' models, and its weights are the larger of `X64.costModel`'s and `A64.costModel`'s. Only its atom weight is set for arm64, to cover `main`'s entry, which saves the preserved registers its code changes.
- `A64.abiOps_ownLaws.Statement` — Millipede/Target/A64/SelBProof.lean — the laws of calls into and returns from the running module on arm64; waits for the arm64 instance of `X64.abiOps_ownLaws`.
- `ModuleExport.Statement` — Millipede/Link/Headline.lean — that every public function of a module
  compiled by `Mod.build` meets its Core function's contract in every link where the module's
  imports meet their interface definitions' contracts. A compile gives `Part.Compiled`
  (`Part.compiled_of_compile`), but the export contract is proved only at an `ExportSite`, which
  needs the exporting module's split. The statement covers word exports only: a library part is
  compiled only when its functions take only words (`Part.Compiled.words`), which the export run
  over `ExportConv` needs, and an importer hooks only calls by value, so
  `ImpLink.Ok` asks the word convention (`ExportConv.Words`).
- `ModulesSoundC.Statement` — Millipede/Link/HeadlineC.lean — that modules compiled alone by
  `Mod.build` and written by `Mod.objectC` give an object whose processes run as the root program
  under `SysLink` and `CAbi`: blocked on `ModulesSound.Statement`, on a call of an import from a
  module selected on a C platform (the import case of the open step, `orc_imp` in
  Millipede/Link/Lent/OpenDrive.lean, and CallSym's `callSymAt` hold only on the platform `{}`), and
  on `rsp` alignment at a C call below an outside caller: `CArm.align`
  (Millipede/Link/C/OpenRunC.lean) asks the bottom function to return (`BotParity`), which
  `Mod.alignOkMod` gives only for a function that makes a call.
- `ModuleC.Statement` — Millipede/Link/HeadlineC.lean — `ModulesSoundC.Statement` for one module
  that holds the root program, imports nothing and declares C functions. `moduleC_of`
  (Millipede/Link/C/ModuleCProof.lean) proves it from `ModCSel.Statement` and `ModCSrc.Statement`,
  which are open.
- `ModCSel.Statement` — Millipede/Link/C/ModuleCProof.lean — that the build and the object of a root
  module without imports give a view of its passes cut down to the functions the entry reaches, a
  selection of that view on `Mod.cPlatMod` whose renamed objects, with the C names `Out.cObjs` adds,
  `Obj.concat` writes, and the facts `RootCSel`. `build_okC` gives the compile's facts `ModRunC` on
  `Mod.x64TgtC`. Still missing: the selection of the view with the module's live sets on
  `cPlatMod` (`Part.viewSelect` and `Part.budget` hold only for `x64Tgt`), its transfer to the
  cut-down view (`x64_select_keepOnly` and `x64_budget_keepOnly` hold only on the platform `{}`),
  `ObjectsOf` of the kept objects (`Run.objectsKept` for one module on `x64TgtC`), and the facts
  that read the front: the entry's potential, the root program's stack bound and entry data, the
  `CFnsOf` relation from `cCallsOkFns`, and that the renaming fixes each C function's symbol, which
  `Mod.cNameOk` gives.
- `ModCSrc.Statement` — Millipede/Link/C/ModuleCProof.lean — that the cut-down view of a root module
  without imports runs as its root program (`RootCSrc`): the states that the runs of `CStep` reach
  meet `CReachLaws`, and each run collapses onto the root program's events as `CEnv.Statement`
  gives for a whole program. The module path relates its view to the source only through the open
  run of `entryRuns` (Millipede/Link/LinkModules.lean), over `Part.Compiled` on `x64Tgt` and Lin's
  step without `CStep`'s C calls.
- `ExportLowered.Statement` — Millipede/Link/SrcOpenLower.lean — that a function the driver lowers
  from the optimised program and a module exports has the facts `ExportCode` of an added function,
  so that its export can be named by `ExportFn.lowered`: the driver's checks on the optimised
  program and the table lowering's hoisted bodies are not yet read off for functions it does not add.
- `BuildOneAccepts.Statement` — Millipede/Top/Behaviour.lean — that `Mod.buildOne` accepts `hello`
  and `exit42`: the kernel has not been run on the module build, whose front and register
  allocation are larger than what `decide +kernel` finished for the earlier compiler. Checked by
  `#guard` in Tests/BuildSoundUses.lean.
- `BuildOneChecks.Statement` — Millipede/Top/ModuleBounds.lean — that every program `Mod.buildOne`
  builds passes the borrow checker and is lawful: the module front's checks are not yet read off
  through `Mod.build`'s result. Tested by the refusals of Tests/Top.lean.
- `ModulePath.Statement` — Millipede/Top/ModuleBounds.lean — that a bound on the steps the source
  takes in each reactor step carries to the instructions of the bytes `Mod.buildOne` builds, which
  would give the HTTP server's per-step instruction bound from `httpd.stepBound`: `Mod.buildOne_sound`
  carries only the static cost `p.stepCost`, and the path bound needs the backend's bound by the
  optimised program's steps restated for the module build.
- `ModuleStack.Statement` — Millipede/Top/ModuleBounds.lean — that the machine's stack stays within
  the stack size that the image built by `Mod.buildOne` asks for: the module link's stack bound
  (`Mod.stackOf_eq`) is not yet related to the image's `PT_GNU_STACK` size in a theorem. Tested
  under qemu by scripts/check/bound-check.sh.
- `Httpd.Amplify.Statement` — Examples/Httpd/Amplify.lean — that the server takes at most 10,000
  steps per byte moved and 10,000 per extern call under `X64.costModel`, counting its own steps and the
  kernel's declared cost of each call. `Program.amplification_of_potential` reduces it to a bound
  on each reactor step with a potential on the root, and `findEnd`, `decAt`, `parseReqLine`,
  `routeAt`, `InBuf.compact` and `InBuf.fill` have contracts by the bytes they examine or move
  (Examples/Httpd/FindCost.lean, ReqCost.lean, FillCost.lean). Open: the contract of `classify`,
  the bound on each step from the root, and a tighter bound on `parseHeaders`, which charges 13,317
  steps per byte of the header block (Examples/Httpd/HeadersCost.lean), so these contracts support
  about 15,000 steps per byte where 10,000 are needed. Most of the charge is the extra run of its
  loop that each of a line's seven searches pays, because a loop's cost counts its last test of the
  condition as a whole iteration. Four runs stay within both bounds, checked after every step by
  `#guard` in Tests/HttpdAmplify.lean.
- That compiled programs meet the two hypotheses of `X64.abi_align` (Millipede/Target/X64/AbiAlign.lean),
  that every called function that makes a call or a call of a C function contains `ret` and that the
  bottom activation has the parity `X64.BotParity` gives (`main` without `ret`, a function entered
  from outside with `ret`), is proved for a module compiled on its own (`Comp.X64.Part.calleesReturn`,
  `Comp.X64.Part.mainParity`) but not for a program compiled as a whole, because `RegAlloc.Lock`
  relates the allocated program to its source by its runs only, so `rsp` alignment at its calls and
  C calls holds only through those hypotheses.
- `link_sound_source` and `linkModules` do not cover modules compiled independently of one
  another with a call from one module into another. A driver split of one program compiled module
  by module, calls between modules included, is not covered by a theorem. `Comp.X64.link_sound_source` (Millipede/Link/LinkModules.lean)
  is `linkModules` for a driver split and assumes that the source program calls each added
  function with that function's body (`Program.Coh`), which no Bool check decides because `Exp` has
  no decidable equality, and that each import resolves to an earlier module's export compiled from
  the Core function that the importer's added function of its name holds (`SrcLink`). With no added
  functions, `link_sound_source_nil` drops the first premise by `Program.coh_nil`, but `SrcLink`
  then holds only for modules without imports. Covering independently compiled modules needs a
  lemma that derives `SrcLink` from the checks of `Mod.driverSplit`. `ExportSite.Ok` takes each
  export's Core function to be an added function itself, so an export that the Core passes
  optimised is not covered, although `Comp.X64.compile_exportRefines` (Millipede/Link/SrcRefine.lean)
  proves that it refines its source function; covering it needs the facts that `ExportSite.Ok.get`
  feeds, such as `exportWords` in `ExportSite.Ok.entryPin`, for a function of the optimised
  program that the driver lowers rather than adds.
- `Comp.X64.srcPreDom` — Millipede/Link/SrcAnswer.lean — asks `FnTable.Coh` of the added functions through `ExportOpen`, which no Bool check decides, because a Core call site holds its callee's `requires` as a proposition, so `Exp` has no decidable equality.
- `Comp.X64.ExportSite.Src` — Millipede/Link/SrcLink.lean — its field `canon` asks that the export's return type be canonical (`Data.Canonical`), which `ExportSrc.retsDet_of_canonical` turns into the return value fixing the returned words. `#mp_mod_srcs` proves the module sources' functions built (`p.modSrcs_built : Mod.Built p.modSrcs`, Millipede/Top/ModPlan.lean), and `Mod.Built.canon` gives `canon` of an export whose result type has no padding, which `Mod.split_firstPadded` gives of an export that returns words. The field is filled from `LinkWords.exports` (Millipede/Link/ModBuild.lean), which still takes `Data.Canonical` as a premise; deriving it needs `modules_sound_words` to take `Mod.Built` and read the padding from the split.
- `Exp.bu` and `Exp.buO` (Millipede/Opt/Rewrite.lean) are two traversals, the first equal to the
  second with no imports (`Exp.buO_nil`). The table optimiser and its proofs unfold `Exp.bu` by its
  equations, so `Exp.bu` stays, and its laws are derived from those of `Exp.buO`.
- The open-call test of an export's domain (`Part.not_dom_of_stuck`, Millipede/Link/ModuleReturns.lean)
  waits for a runner of the open semantics over live blocks.

## Still refused by the compiler (open)

The compiler refuses each of the following with an error that names it, so the soundness theorems
are not affected.
- A call that needs more than six argument words, counting its parameters and the hidden result
  pointer of a result larger than two words, is refused, because the backend passes no word on the
  stack. The convention of a type (`Ty.wordAt`, Millipede/Core/Iface.lean) and the x64 contract
  (`Comp.X64.Pre`, Millipede/Link/X64Abi.lean) already follow the C rule, in which word 7 and up lie
  in order above the return address. In the C layout the caller keeps those words in an outgoing
  area at the bottom of its own frame, so the callee's activation stays right below the caller's
  (`Sel.AbiOps.Laws.run_call`, `run_tail`) and the stack bound charges only the larger caller frame.
  The frame relation fixes the bottom of every frame, though, because the save word of preserved
  location `x` is frame word `x` and slot `x` is frame word `x - c` (`Sel.Conv`, `X64.slotMem`), and
  a caller that keeps values across calls uses those save words. So the outgoing area first needs a
  layout with the slots from `rsp` up and the save words above them, which every frame lemma of
  Millipede/Target/Sel*.lean and the x64 laws read. On that layout the caller reserves its first
  slots as the area and fills them with moves, the call passes those slots as its stack words, and
  the callee loads `[rbp + 16 + 8i]` into each stack parameter's location at entry. A call of a C
  function (`X64.cCallBlock`, Millipede/Link/CCallSim.lean) may instead lower `rsp` around the call,
  and its trusted ABI (`CFn.Returns`, which keeps Millipede's memory from the return address up)
  must then let the C function write its stack words.
- `Mod.build` refuses an export whose code would follow another convention than its types give
  (`ModSrc.exportConvOk`, Millipede/Top/ModFront.lean). The lowering reads a callee's convention
  off its body (`Exp.wordParam`, `Exp.wordRet`, Millipede/Compile/Lower.lean), so the refused
  exports are those whose body addresses a one-word parameter among the first `FR - REXT`, whose
  result of at most two words in frame slots or of no bytes is not computed into slots
  (`Exp.Conf`), or whose result of at most two words is computed into slots but is not of a
  slot type. The callee-side fix stores an addressed word parameter into its own block at entry,
  loads a slot-type result from memory into its result words, and returns any other result
  through the result pointer; it changes the callee code of `lowerM`'s `callB` arm and its
  simulation `call_sim` (Millipede/Compile/LowerCalls.lean), the frame bounds of
  Millipede/Compile/LowerStack.lean and the root entry of Millipede/Link/SrcRoot.lean.
- A borrow of two places, the Core term `Exp.borrowMut2` (Millipede/Core/Exp.lean), is refused by
  `Exp.memOk` unless its place is two elements `p[i], p[j]` of a contiguous array or a view, because
  the lowering takes the two addresses from that place's address code.
- A module compiled on its own refuses a function whose stack, with each import counted at the
  stack its signature records, exceeds `Mod.maxStack`, 2^47 bytes (Millipede/Object/Module.lean),
  because an export's contract answers only from a placement of its blocks, which exists only for a
  stack that fits below the top of the address space.
- A reference to a pair of elements is refused when it is used other than through its fields.
- A module that calls an import with a reference view compiles the call as a reference call of the
  code the exporter compiles in place (`Mod.driverSplitRef` with `ModSrc.importRefs`,
  Tests/RefExport.lean), but no proof covers such a module: `modules_sound_words` takes `LinkWords`,
  which excludes reference imports. A single hooked call of such an import is proved
  (`callRefHookW`, Millipede/Link/SrcConvHook.lean), but the open run's hook check
  `Exp.OpenHooks` (Millipede/Link/SrcOpenLower.lean) still requires every reference callee to run
  as code.
- The end of a reference export's run gives its contract's Core answer (`RefEnd.answersC`,
  Millipede/Link/SrcAnswerRef.lean) only for a result that comes back in words, and it takes the
  outcome's kept ranges as a hypothesis (`LentKeep`) that no lemma yet derives from the convention's
  `SigConv.lent` over the C argument words. `RefExportAdded` (Millipede/Link/SrcOpenRefProg.lean)
  is not derived from a module source, because nothing checks that each reference view's function
  `RefDef.toFnDef` is the module's function of its name, and `FnDef` has no decidable equality.
- `Mod.build` (Millipede/Top/ModFront.lean) refuses an export that may leave bytes Core does not
  fix in its caller's memory (`ModSrc.firstPadded`): a `&mut` referent or a result through memory
  whose padding the exit stores cannot zero, or a copied by-value parameter of a padded type that
  the body writes, because the export contract gives one outcome per call. Of the server's modules
  that `#mp_mod_srcs` writes (Tests/ModSrcs.lean), the first eight build (Tests/ModBuildRun.lean);
  `Headers` is refused because two copies of its functions take a seventh argument word, which the
  six-register convention does not pass, and `Server` and `Main` import from it.
- A module split refuses an export, a function that another module calls, that returns its result
  in words and whose result type has padding, such as a struct of a byte and a word, or whose
  result type the function table does not give (`Mod.split`, Millipede/Top/Modules.lean), because
  the padding bytes of a result may differ between stack placements and an export's contract needs
  returned words that are its encoding. `Mod.split_firstPadded` states that a successful split has
  neither among its exports (`Mod.exportNames`). An export whose result goes through a hidden
  result pointer may have padding, which the lowering builds in the callee's frame with byte stores
  and copies out by whole words, so the padding holds stale stack bytes that differ between stack
  placements (scripts/check/padding-check.sh); the link theorem covers only exports that return words, so it does not
  speak of these bytes. A result type without
  padding is `Data.Canonical`, so its value fixes its words, when it is built (`Ty.Built`,
  Millipede/Core/Data.lean). `mp def` proves the types of each function built (`f.built`,
  Millipede/Core/Built.lean) and warns of a type with a hand-written `Data` instance, which need
  not be built because the universe of `Data` instances is open (Tests/BuiltTypes.lean). The reference views of a module (`ModSrc.refs`) carry no
  proof that their `&mut` referent types are built, because they are not tied to the functions of
  the table (`RefViewsAgree.Statement`), so `PadExitOk` stays a premise of the exit stores.
- A program compiled module by module refuses an export whose optimised definition has a larger
  Core stack charge than its source or keeps in words a parameter or result that its source does
  not (`Mod.checkExportStack`), and an export whose recorded stack does not hold its source's block
  (`Mod.checkExportFrame`, both Millipede/Top/Modules.lean), because a module that imports the
  function assumes its source definition. The frame check runs only in the in-process split of the
  tests (`Tests.splitCompile`), because a unit that `mpc --module` compiles does not carry the
  source definitions.
- A `&mut` borrow body or reference callee is refused when it does not hand back its references
  in place, which only Core terms written by hand can do.
- A `&mut` argument through a `Slots` cell is refused when the cell is not reached by certified
  fields and is written back after another `&mut` argument on the same root.
- A slice view is refused when it is used whole other than by passing it on.
- A place with a selector under a slice or a pair is refused, which only hand-written Core has.
- An extern call that writes is refused unless its output is exactly one mutable slice or, for a C
  function, exactly one `&mut UInt64` parameter that receives the second result word.
- `compile` refuses a call of a C function (`mp extern c`), because Millipede's linker resolves
  no symbol outside the program; `Compile.objectC`, which `mpc --object` runs, compiles the program to an object for
  the system linker on x64 Linux, whose run is proved sound under an assumption about what the
  system linker and the loader do. Arm64 and RV64 refuse C calls, and so does a module compiled for Millipede's linker;
  `Mod.build` compiles a module that declares C functions on x64 Linux for the system linker, with
  `Mod.objectC` writing the modules as one object, whose run is not yet proved. A C function that returns two
  words declares its second word as a `&mut UInt64` parameter, and the result type
  `(UInt64 × UInt64)` is refused because Core binds one result word. The x64 selector accepts such
  a call only when the address of the second word's place is in a preserved register and the call
  has no output slice, and an event does not record the second word, so a trace shows a two-word
  call's first word only. A constant buffer of
  2^64 bytes or more passed to a C function is refused, because its length must fit a word.
- On arm64, a frame and data block of 2^20 words or more, data more than 4 GiB from the code, a
  constant `write` buffer of 2^32 bytes or more and calls of C functions are refused, and C may
  not call an arm64 module's exports. On x64 the frame limit is 2^24 slots.

Other refusals follow from the design or a resource limit: terms the borrow checker rejects,
building blocks without a certificate, forms outside the language, the limits of the 64-bit
targets and of the cost model, externs other than `write`, `read` and `exit`, and brands for
each arena value.

## Not built

Each of the following is described in the design or a plan and does not exist in the code.

An import's interface contract gives the hook of a call by signature (`ImpIface.sigHook`,
Millipede/Link/ImpSigHook.lean) only for an interface without `&mut` outputs whose parameters are
words or references, with at most six argument words and a result in words. A result through
memory needs an aligned result address, which `SigHookSound` does not promise, so that case is
proved as `SigHookSoundAligned` and waits for `SigHookSound` to carry the alignment.

Debug information is partial. Only x64 keeps a frame-pointer chain, since arm64 code writes no
`x29` record. A function's line table places its statements only when its selected code has a
cost tick for each node of its Core term, so a function that a Core pass rewrote, such as one
inlined into or a generic instance whose term differs from its source, gets one row, at its first
instruction. Type entries describe structures, arrays, integers and references, while an enum is a
structure without members and a parameter after one that is not a single word has no location.
A program that Millipede's linker links gets its debug information in a separate debug file,
which the debugger must be told to load, because the executable has no section headers.

A function declared `inline` is not inlined into a module that imports it: `Mod.front` keeps
every import from the inliner, and no annotation lets an import opt in.
No compiled export meets the general convention `ImpSrcC` with a `&mut` parameter or a result in
memory, because the meaning of a module's export reports the bytes at entry for every address, so
a callee's writes to the ranges its caller lends never reach the caller. The word-only contract
is a special case (`ImpSrc.toConv`).
The module front does not refuse an export whose parameters cannot cross a module boundary, which
the field `ImpSrcC.fit` (`ExportSrc.ParamsFit`) of that contract asks. It should refuse every
exported function with a parameter `&T` or `&mut T` whose type has `T.data.shape = .slots _ _`, and
the compile check should give `ownSlots`, that `body.wordParam j` holds of every owned parameter
`j`, as the entry of a reference function already needs (`RefRootEntry.ownWords`).
An export's signature marks as read every argument word that a lent range depends on, live at
entry or not (`SigConv.lendsAt`), so a caller of an export with reference parameters must pass
those words in their registers. The module compile does not yet keep them live at the callee's
entry, which `ImpShape.reads` asks of an import, so `Part.impShape_exp` covers word-only exports.

The test of the call count seeds the bug in `Blocks.push`, not in a mutant
Lin step.

A callee that returns through a hidden result pointer computes the result in its own memory and
copies it through the pointer when it returns, where the plan has it compute the result straight
into the caller's destination.

arm64 Linux is compiled module by module only, by the selector of Millipede/Target/A64/SelB.lean,
whose call laws are the open `A64.abiOps_*` statements above. The RV64, Windows and macOS
selectors are out of the default build and gate, in the library `MillipedeOther`, which
`scripts/check-all.sh` builds and which may fail to build, and they have no module target. Bringing a
target back means moving it to the standard convention as x64 is, with its laws restated over a
`prep` that may refuse, its mutant and differential stages green under the recalibrated cost
model, and its module compilation where x64 has one, and then moving its modules, tests and
stages from `MillipedeOther` and the `other` stages of scripts/check/run-tests.sh back into
`Millipede`, `Tests` and the gate.

- `MpDef.LSafe.Statement` — Millipede/Core/Iface.lean — that `f.lexp` meets its obligations under every
  callee environment that meets the callees' postconditions. `mp def` proves it as `f.lsafe` for a function
  without calls (from `f.Safe`) and otherwise by `mp_safe` with each callee's postcondition as a hypothesis,
  which covers `quad` of Tests/IfaceGen.lean, whose `y * 4` needs its callee's bound. A function whose
  obligations that attempt does not prove gets no `f.lsafe`.
- `IfaceDecl` of an `mp def` — Millipede/Meta/Elab/IfaceGen.lean — a generic function, and a caller of a
  function without inferred bounds, gets `none` as its cost and stack bounds; a contract about events gets
  the default postcondition `True`; a bound is written only for a function without references. The
  inferred bounds are not yet proved to bound the compiled code (that is the link's `ExportIfaceOk`).
- `BuildI.Compiled.Statement` — Millipede/Link/BuildIStub.lean — that a module build which sees its
  imports only through their interfaces outputs a compiled `Part`. `Mod.buildIW_compiled`
  (Millipede/Top/ModFrontI.lean) proves it for `Mod.buildIW`, which refuses a module with C functions or
  a library module with an export that takes a reference. The interface link reads `Part.CompiledI`
  instead, which admits reference exports; its proof for the body-free build waits for that build.
- `BuildISim.Statement` — Millipede/Link/IfaceImp.lean — that each module without C functions that a
  body-free build accepts gives a compiled part (`BuiltPartI`, `Part.CompiledI`) with `ModuleSimI`: at
  every meaning of its imports that meets their postconditions and only appends events, with machine
  imports that meet the interfaces and have the shapes of the recorded signatures, references included
  (`ImpsShaped`, Millipede/Link/ImpShapeI.lean), a module without the entry function meets its contracts
  wherever a link places it (`ModulePlaced`), each export whose body runs within its declared charge and stack meets its
  interface within them at the module's meaning, and the root module runs every program whose events,
  step bounds and stack bound (`LibRootI.stackBound`) cover the root's, where the root charges each
  import its declared charge and stack. It needs the body-free build over the general lowering
  (`lowerCallSig_sound` gives the call step) and `MpDef.LSafe.Statement`. The stack bytes it counts for a function
  called by signature (`Exp.callStack`: frame, an own block of at most two words per parameter, the
  return address and the body's own data, and the calls inside) are a conservative reading of the
  compiled layout that the proof of the build must confirm. The machine proof of a module that calls an
  import taking a reference needs siblings of the word-only `ImpShape` facts (`ownsNone`,
  `sharesNone`). Modules that call C functions are left out until C interop compiles them to the same
  target.
- `ImpSigHook.Statement` — Millipede/Link/ExportRealize.lean — that imports meeting their interfaces
  (`ImpsIface`) give hooks that realize their meanings before register allocation. `ImpIface.sigHook`
  (Millipede/Link/ImpSigHook.lean) proves it for one import without `&mut` outputs or slices, returning
  in words, with at most six words; results through memory need `SigHookSound` to say the result
  address is aligned.
- `OwnRealizes.Statement` — Millipede/Link/ExportRealize.lean — that each own member's compiled function,
  called by signature, realizes its member's meaning within its body's steps (`SigFnRealizes`). It follows
  from `OwnStep.Statement` by `ownRealizes_of_step`.
- `OwnStep.Statement` — Millipede/Link/OwnRealize.lean — that a member's compiled function realizes its
  member when the functions of the members after it do. `fnSigWord_sim` and `fnSigMem_sim`
  (Millipede/Link/OwnRealizeMem.lean) prove the callee's side for a result in slots and in memory. An own
  call is reasoned about as an import call, so the step goes through `OwnUnit.Statement` and
  `OwnCompose.Statement`. `SigFnRealizes` must also assume well-formed arguments, because `OwnSafe` gives
  safety only at a well-formed environment.
- `OwnUnit.Statement` — Millipede/Link/OwnUnit.lean — that a member's function realizes its member in the
  open run whose map of imports holds the module's imports and a hook for each later member. Blocked on
  the lift of the open Flat run to the Lin call with that map (`ImpsMatch`, `Lin.orel_run`), which
  `unresolved_orun_linked` and `resolveOwn_ostep` (Millipede/Link/OwnImps.lean) prepare.
- `OwnCompose.Statement` — Millipede/Link/OwnUnit.lean — that the units compose in library order at the
  machine, each member's machine function meeting its contract once the later members' do, which gives
  each member's `Imp` and every export's contract. Blocked on the machine step for one function
  (`ExportMachine.Statement`) and on a machine contract for members that are not exported.
- `ExportMachine.Statement` — Millipede/Link/ExportRealize.lean — that an export's function realizing its
  member before register allocation gives the machine export that meets the interface (`ExportRealizes`),
  through register allocation, selection and the object. `exportRealizes_of` composes the three statements
  for a build described by `BuildIFacts` (Millipede/Link/BuildIFactsHyp.lean, a hypothesis until the build
  lowers the library itself), and takes the safety of every member's body (`OwnSafe`), as `ModuleSimI` does.
  `exportRealizes_words` (Millipede/Link/ExportMachine.lean) proves it for an export whose parameters and
  result are words and whose interface has no `&mut` parameter, from facts that `BuildIFacts` lacks: the
  module's checks (`Part.Compiled`), imports that stand for their signatures (`ImpShape`), the export's
  pinned entry and argument words and a canonical result; its stack comes from `BuildIStackFacts`. It
  concludes the export's shape (`ImpShapeI`) at the module's own `P.k`: `ExportRealizes` asks it at every
  `k`, which no export that reads an argument meets, because `ImpShapeI.entryLive` puts each live entry
  location between `k` and `k + c`. Its one consumer reads it at the importer's `k`, which is `P.k` under
  equal options. The statement needs the import shape as a premise, because
  register allocation moves a call's words only for an import that reads them where its signature pins
  them. Three conventions stay open. A parameter passed as a copy has kind `.ref true`, which
  `IfaceAnswers.writes` reads as a `&mut` output, so an `IfaceConv.ofValue` interface with such a
  parameter has no realization. A result through memory needs `SigRetAt` to say that the returned word is
  the result address, which `addFnSig` returns. `&mut` parameters and slices need a function that writes
  the final values back in place, and `addFnSig` has no such convention, so it emits no exit stores.
- `RootOpenRuns.Statement` — Millipede/Link/RootRunI.lean — that the open run of the entry function of a
  root module built by the body-free build, before register allocation, runs the root's events within
  `LibRootI.stepCost` and calls each import on its precondition, with imports that realize their
  interfaces' meanings as hooks and extend the events. `rootRunsNamed` derives the root clause of
  `ModuleSimI` from it, `ImpSigHook.Statement`, `BuildIFacts` and `BuildIStackFacts`. It needs facts of
  the build that describe the entry function (the lowered `init` and `step` over the members'
  signatures), and a Lin-level bridge from a member's code realizing its meaning (`OwnRealizes`) to the
  hook that the lowering's simulation of an own call reads. `rootRunsNamed` also takes, as
  `RootPartFacts`, two facts that `ModuleSimI`'s premises do not give: the word shape `ImpShape` of each
  import (a module that imports a function taking a reference needs `ImpShapeI` siblings of the entry's
  start), and that each machine import extends the events on every call that meets its precondition,
  which `ImpIface` states only for calls that meet the interface. `RootRuns` itself omits two premises
  that its proof needs: that the entry symbol names the module's entry function (`LinkFacts.entryName`
  gives it, and without it the machine may start at another function), and that every member meets its
  obligations (`OwnSafe`), which the export clause has and the root's calls of members need.
- `BuildIStackFacts` — Millipede/Link/StackI.lean — the two facts of the body-free build's shape that
  its stack bounds read: the function a call of each member reaches, and that each own member's and
  the entry function's bound before the passes is within its count with each callee at its own bound.
  From them `BuildIStackFacts.export_stack_le` and `root_openBound_le` prove the stack parts of
  `ModuleSimI`. They wait for the build's shape, and the members' fact does not hold of `addFnSig`
  as it is: its own block holds the result (`fnFrameSig.data` adds `r.size`), which `Exp.callStack`
  leaves out, so a member with a large result uses more stack than its count; a function of no
  parameters that returns two words already uses eight bytes more.
Calls by signature: `Exp.call` and `Exp.callRef` over an `FMem` of the environment `fnSigs` have a
meaning, a safety condition and a cost. The lowered code of a call by signature is charged the stack
that a `StackEnv` gives its callee (`lowerM_callBytes`, Millipede/Compile/LowerStack.lean, through
`Exp.ownStackBytesSig`), but no stack theorem of a module or program uses that bound yet. A cost environment (`CostEnv`) gives each callee a `CallCost`, a ceiling and a bound at
the arguments: `Exp.cost` charges a call the ceiling and `Exp.exec` the smaller of the two, so
`Exp.call_costWithinI` charges a call its callee's bound at its arguments. `IfaceDecl.callCost` reads
the bound from `IfaceDecl.cost` and the ceiling from `IfaceDecl.ceil`, both of which `mp def` fills.
`mp def f` emits `f.lexp`, which calls by signature, next
to `f.exp`, but only `f.close_eq` and `f.lexp_named` are stated of it. An importer's view of a function without its body is an `IfaceDecl` (Millipede/Core/Iface.lean), whose convention `SigConv.ofTypes` reads from the types alone. `Mod.buildI` (Millipede/Top/ModFrontI.lean) compiles a module from its `IfaceDecl`s, but it lowers a closed form of the module in which each import is a stub built from its interface, a body that returns a fixed value of the result type, so the source must give a value of each import's result type (`ImpStub`), and the stubs are lowered and dropped with the split's module of imports. It runs no Core pass. The lowering of a call still
reads the callee's closed body for the layout of its parameters and result, and a program over a
library (`LibProgram`, Millipede/Core/LibProgram.lean) compiles through its closed program, so its
stack and step bounds are the closed program's. The lowering (`lowerM`, `lowerMA`, `lowerTA`,
Millipede/Compile/Lower.lean, SlotBind.lean, LowerTab.lean) is defined over `Exp fnSigs` and lowers
each `.call` as a call of the callee's symbol by its convention (`callSigCode`), with the target of
each member from a table `targets`. A `.call` never computes its result into slots (`Exp.Conf`). A
`callRef` by signature passes each argument in one word as the callee's convention says, a reference
argument as the address of its place, and the callee writes the `&mut` referents in place; the
contract of its hook is `RefSigHookSound` (Millipede/Compile/LowerCallRefSig.lean), and its
simulation is the open `LowerCallRefSig.Statement` below. The memory refinement of the lowering (`lowerM_sound`,
Millipede/Compile/LowerSound.lean) holds at every `fnSigs`, for a call by signature whose open run
hooks its callee with a hook that realizes the callee's meaning within its charge
(`lowerCallSig_sound`, Millipede/Compile/LowerSigSim.lean). `addFnSig`
(Millipede/Compile/LowerSig.lean) makes a function of the module that is entered and returns by
its convention whatever its body chooses; the run of its entry spill is proved
(`paramEntry_reaches`, Millipede/Compile/LowerSigEntry.lean), but the body's simulation hypotheses
are not yet derived from the caller's argument words, so no theorem says the function meets its
signature's contract. `resolveOwn` sends a call of a function of the module to the compiled
function of its name, and the resolved table steps as the table in which each such callee is the
compiled function (`resolveOwn_step`, Millipede/Compile/ResolveOwn.lean); no module compile uses
either yet. Table coherence has two predicates, `Exp.Coh` over closed terms and `Exp.CohS`
(Millipede/Core/CohSig.lean) over `Exp fnSigs`, because Top/ and Link/ proofs unfold `Exp.Coh`;
they merge when those proofs move to `Exp.CohS`. Over libraries these gaps remain:
- no stack measure of a library exists, so inlining a call by signature has no stack theorem; it admits only bodies
  that `inlFits` accepts;
- a `callRef` by signature is not inlined;
- `fold`, `dce`, `strength` and `shortc`, the analyser (Millipede/Analysis/) and the flow checks (Millipede/Flow/)
  are defined at `fnSigs = []` only, so they do not run on a body that calls by signature;
- `FLib.cost` of an inlined library is not proved pointwise at most the original's, which needs `Exp.cost` monotone
  in its cost environment; each inlined body is proved to take no more steps (`inlineBody_steps`);
- `BodyMap` and `Exp.mapCalls` rewrite the bodies that `callB` carries and go with it.

Surface and tooling:
- On arm64, programs of the differential suite, `addClamp` and `mEnumArr` among them, select
  under the standard convention to more instructions per reactor step than `A64.costModel` charges, with
  the Core passes off or on, so `compile` refuses them, until the cost model is calibrated again
  (`scripts/agent/kappa.lean`).
- Three sources of sizes are not checked against `Word.max`: a size variable of a generic
  definition, which becomes a literal, the length of an array type `Arr T n`, and the symbolic
  bound of a loop over sizes. Literals, the checked primitives, conversions and `for` counters with
  a numeral bound are checked (Tests/Usize.lean).
- `f.SafeGoal` assumes well-formed arguments (`hwf : Env.wf env`, stated when `simp` turns it
  into a bound by `Word.max`) and states the obligations with `Exp.safeWf`. `mp def` proves
  `f.wfOk : f.exp.WfOk` by `simp`, citing each callee's `wfOk`, and `mp program` derives `p.safe`
  by `Program.safe_of_invWf` from `init.wfOk` and `step.wfOk`. In a definition generic over sizes,
  `f.wfOk` assumes the comparisons of sizes that `simp` and `omega` cannot show for every size,
  such as `n ≤ Word.max + 1` for a loop that runs `n` times, and a caller proves them at its
  instance. A function gets no `wfOk` when a callee has none, and then a program that reaches it
  gets no `p.safe`; the analyser's partial
  certification is skipped for a term that calls a function, because `Exp.safe_of_relax` is
  stated for `Exp.safe` only (Millipede/Meta/Elab.lean, Millipede/Meta/Program.lean).
- A program with an `invariant` is proved safe for one width only when its invariant goals hold
  without the width, because `p.inv_init` and `p.inv_step` are stated without a hypothesis about
  `Word.max`. So a `step` with `requires Word.max = 2^64 - 1` gets `p.safe64` only in a program
  without an invariant (Millipede/Meta/Program.lean, Tests/Widths.lean).
- A module unit of `#mp_emit_modules` does not record the widths of its program, so `mpc --module`
  does not refuse a program proved safe for 64-bit sizes alone, and neither does `Mod.build`, since
  no module target has 32-bit sizes (Millipede/Top/Modules.lean, Millipede/Object/Module.lean).
- `a == b` on two enum variables runs the `match` on `a` before one test of `b`. One comparison of
  the two tags needs a charge that depends on the tags, because Flat's ticks are fixed when the
  program is compiled and must equal Core's steps. A value of 2 bytes, such as `Cls` in
  Examples/Httpd, is not kept in frame slots, because Flat loads and stores only 1 or 8 bytes.
- The kernel's check of a function's normal-form equation grows as the size of the body times its
  depth, and takes about 20 s at eighty jumping statements (Tests/LongBodies.lean has 32). A
  generic definition's `wf` is still decided by the first checker for each instance.
- The commands `#mp_asm` and `#mp_bytes` do not exist.
- The `Usage` record of the design is not built: `Exp.exec` returns a value, a world and steps; frame depth is the static `Exp.stack`.
- `inline` definitions with block parameters are not built, because no client needed one.
- Contracts about events: `p.reach` is not derived for an effectful `init` whose contract is not about events.
- `mp format`'s step from the text to the description and `T.toVal` is trusted. A reader of one
  field does not read a union's tag or an element of a repetition. The step bounds of
  `mp format steps` count steps under `CostModel.ones` and hold only when each byte string and
  repetition has as many cells as its bound.
- A program not made by `mp program` or `mp_entry%` has no library of named functions, so it is
  lowered and optimised with each callee's body at every call site. Inside a generic definition, a
  call whose argument is neither a natural number nor closed has no key for that argument in its
  site's name, and when two instances then share a name `mp program` builds no library, so the
  frontend lowers every call of that program at its site (Tests/LibClash.lean). After `inline` without a following
  `fold`, a program in which `fold` would change an inlined body's call sites is lowered at each.
- A generic function is lowered only at the instances the program reaches, so a client that reaches
  a new instance recompiles the module that defines the function. A module that imports an instance holds the
  instance's body as its interface definition, so an edit of that body recompiles the clients as
  well as the defining module until calls lower by signature (Tests/GenModules.lean). The link of modules leaves out the
  functions that the entry does not reach, but it keeps the constant buffers of every function of a
  module, so a program linked from modules holds buffers it never reads.
- There is no label polymorphism: a function whose signature declares labels may be called only with
  arguments at most those labels, and one that declares none is checked again through its body in
  its own module and cited at the policy's top label, `f.flowsTop`, from another module.
  `f.flowsTop` exists only when every parameter's label type is an enumeration or a pair of them. A
  call of a function checked under another policy or under none, such as `Slice.reverse`, checks the
  callee's body again, so its caller imports the callee's module with `import all`
  (Examples/Httpd/Decimal.lean). An `if` statement that hands back a structure raises each of its
  fields by the label of its condition.
- The HTTP server in Examples/Httpd/ has no refinement theorem. `classify` and the router have no
  contract about their result, and the responder and the buffer operations have contracts about
  bounds only. The machine of Millipede/Format/Serve.lean does not describe the server, because it
  reads the whole input before it answers and writes each response in one call.
- Whether an endorsement's reason and cited theorem justify trusting its results is not checked,
  only that they are given, that the theorem mentions the endorser or a function it calls.
- Constant time is a statement about the source: nothing relates the steps of `Exp.exec` to the
  instructions or memory accesses of the compiled code, the refusal of secret indices and divisors
  has no theorem, and `mp flow program` has no constant-time mode.
- Images pad their headers and each text and read-only segment to a page in the file, because the
  loader models need page-aligned file offsets and segment addresses.
- Only constructors of 64 bytes or more with one large argument in memory, or a fill with a
  literal whose element divides 8 bytes, are written by loops; a literal atom, a second large
  argument and other copies are one store per word.
- In `do` blocks, `return` inside a loop needs a result type that is not linear and has a
  default, two or more large variables written in a joined statement are copied, and Lean's
  `for … invariant`, `while`, `repeat`, `try` and `←` are refused.
- Capability classes are sets of extern symbols and tokens cannot be split, generic definitions
  get no `f.noCalls`, and no handle has a transition to a sum of states.

Optimisation:
- Constant propagation and check elimination by the analyser are not built, because the analyser
  needs `e.LoopsOk`, which `compile` cannot decide.
- Common-subexpression elimination is not built, because no opportunity was measured.
- Inlining does not apply to callees that write or borrow a value parameter, nor to a call whose
  reference arguments are other than one `&mut` reference to a value that is not a view.
- `r11` holds no location, because qemu does not destroy it at `syscall`, so no test could catch
  a location kept in it.

Modules and brands:
- `main` gets no zeros when it starts with a conditional jump or is called, so `Live.entryIn`
  fails for such a `main` that reads a slot before writing it. `Live.entryIn` allows `main` the
  same argument locations as every other function, although nothing passes `main` arguments.
- The analyser and the stack, cost and footprint figures exist only for closed definitions.
- `compile` decides `Program.wf` of code over an implementation variable per instance.
- An implementation variable that unification does not find must be named at the call, as in
  `f (A := impl) …`.
- `mp prove` of a generic program's invariant goals is not supported, so its invariant comes from
  the contracts of `init` and `step`.
- Interfaces state no relations of cost or size between operations, and there is no syntax for
  the footprint of each arena.
- `#mp_report` lists a generic client's interface operations, not the functions behind them.
- Keys are branded by the type of their arena, not by the arena value, so two arenas of one type
  share a key type.
- A generic function over an implementation variable has no `f.wf`, so a closed caller of it in
  another module is checked by evaluating the implementation's operations, which reads their bodies
  (Tests/Generic.lean and Tests/Differential/GenericFuncs.lean import the arenas with `import all`).
- The cost proofs of Examples/Httpd/ read the bodies of the functions they bound, so they import
  those functions' modules with `import all` and an edit of a body there rebuilds them. A bound by
  the static cost also reads the bodies of the callees, except those of Examples/Httpd/Bytes.lean,
  whose costs under `X64.costModel` Bytes.lean states as numbers. Examples/Httpd/ServeCost.lean therefore
  imports the modules of the responder, the router, the decimal writer, the output buffer and the
  request line with `import all` for the static cost of `serveDec`.
- The static cost of a parser generated by `mp format` reads the bodies of the library's parsers,
  so a module that bounds the cost of a generated parser imports `Millipede.Format` modules with
  `import all` (Tests/FormatGen.lean, Tests/FormatKV.lean).
<!-- doc-check: off -->
- The exported value of a sealed type, such as the `Inhabited` instances of `Cap`, `Pool.Key` and
  the log of Tests/Log.lean and the body of `Cap.mint`, uses the type's private constructor, and so
  does the code that `deriving Data` adds, so each sets `backward.privateInPublic` locally.
<!-- doc-check: on -->

Contracts and quantities:
- `f.safe` and `f.spec` are two proofs, where obligations.md asks for one `vcgen` run.
- `exactTo` and `cmp` across scales are not built, the casts `KiB n` and `q.val` are not listed by
  `#mp_report`, a unit cannot have a scale given by a size parameter, and the only carrier is `U64`.
- The listing of wrapping operators covers indices and slice bounds only, not loop bounds, conversions
  of quantities, or flows through fields and arguments, and `scripts/check/audit.sh` does not check it.

Values that stay in memory, which is sound and costs only code size:
- A field smaller than a word, which shares a word with other fields, keeps its variable in
  memory, and so does a `case` with a renumbered rest, which only hand-written splits use.
- Only owned one-word scalars and references of one address are passed as words. Owned parameters
  of several words, references passed as two addresses, and parameters beyond the first
  `FR - REXT` or past the six argument words are kept in memory.
- The accumulator of a loop body with carried variables goes through memory, and the body's value
  goes to slots after the loop variables' and is moved one word at a time.
- The binders of borrow continuations and of a reference call's result stay in memory.

The module front reads each function of a library once only in part, and the following walks
still enter a callee's body at every call site, so they take time exponential in the depth of a
call chain such as the doubling family of Tests/LowerTab.lean. A module with imports that runs the
Core passes optimises and lowers its program as a whole, because the passes that keep the bodies of
imports (`Exp.buO`) have no table form, and the root module of the doubling family that imports
`e0` takes more than 240 s of CPU time with every pass. When the front adds a module's imports, and
for a library module its own functions, to the lowered program (`Mod.withRefExtras`), it runs
`Exp.memOk` on each body and lowers each body over a table of the added functions alone. A library
module that holds `e24, …, e0` and the root module that imports `e24` from it therefore take 204 s
of CPU time together without the passes. Both walks read the bodies of imports, which the front pulls
into a module, so they disappear when the front stops reading import bodies.

## Automation limits

Each of the following is provable but not proved automatically.
- Under a contract about events, the automatic attempt finds a loop's invariant only when the
  contract is `events = t` with `t` naming the loop's bound (Tests/EnsuresEvents.lean, `putEach`),
  and `mp_auto` reports a wrong invariant as the goal `False` rather than at the invariant.
  `mp_auto` on obligations fails on a caller of a function with a contract about events, because
  `grind` rejects that contract's `post` (Millipede/Meta/Auto.lean).
- The analyser reads only `requires` on word parameters, not bounds on fields of reference
  parameters or a callee's `ensures`. It does not handle `Slots` cells, `put` and `take`, or a
  callee's `requires`, widens bytes twice, loses growth through an inner loop, and relates by one
  comparison.
- Automatic loop invariants are only the postcondition and then `True` for a contract, and
  `requires`, `ensures` and both for obligations. Other invariants are written by hand, and
  loops are matched to invariants by position.
- `Exp.LoopsOk`, a hypothesis of the analyser, is proved for each definition by `rfl`, not decided.
- With `mp.autoSafe false` the analyser does not run.
- `inBase_def` does not fire on a variable of type `Q u`, so specifications state it as `UInt64`.
- In a proof by hand, the goals of `vcgen` have anonymous hypotheses, which the messages of the
  automatic attempts name.
- A contract's predicates are unfolded only when they are defined in the current file or tagged
  `@[mp_auto]`.
- When `p.safe` was not generated, `example : p.Safe := p.safe` fails with Lean's own message
  "Invalid field `safe`", and only the info of `mp program` above it names what is missing.
- There is no `#mp_explain` of a goal, and an `mp def` cannot take a string, so a function that
  chooses among messages chooses at each extern call.
- The automatic attempt at a function's obligations can find a proof that unfolds a loop over a large
  array, which the kernel does not check within `mp.autoSafe.kernelHeartbeats`; the obligations are
  then left for `mp prove` (Tests/Overflow.lean, `fillOff`). The attempt's own cost grows with the
  variables in scope, and a long function can exceed `mp.autoSafe.maxHeartbeats`, which the message
  names (Tests/AutoHints.lean). A function that chains many calls of callees with contracts is proved
  by `mp_auto_calls` after plain `mp_auto` fails (Tests/AutoScale.lean).

## Redundancy kept

The following duplication is kept on purpose, except the first item, which is to be merged.
- `A64.MacLib.Fixed` in Millipede/Target/A64/MacLib.lean duplicates `Load.Fixed` of
  Millipede/Object/LoadExt.lean, which the macOS proofs do not use yet.
- `Mod.driverSplitRefL` in Millipede/Top/ModTab.lean repeats the body of `Mod.driverSplitRef` after
  the lowering, because Millipede/Link/ModBuild.lean unfolds `Mod.driverSplitRef`. It merges into
  `Mod.driverSplitRef` once those proofs read the front through `Mod.driverSplitRefL_eq`.
- `Flat.LoopG` in LowerLoop.lean is generic although it has one instance, because the generic
  statements are shorter.
- The soundness of a whole program with C calls, `Comp.X64.ccallSound` with `cDrive`, `cRun`,
  `cEnv` and their statements in Millipede/Link/CDriveProof.lean, CCallSound.lean and CEnv.lean,
  and all of Millipede/Link/CReach.lean, has no user in the library or the tests, because only the
  whole-program compiler cited it, and neither have `Comp.X64.link_sound` and `entrySound_whole` of
  Millipede/Link/X64Link.lean, which state a whole program's link. Deleting them, which leaves the
  parts that Millipede/Link/C/ uses, waits for the owner's confirmation.
- `Comp.X64.drive` in Millipede/Link/CDriveProof.lean repeats the backend's driver behind
  `Sel.select_lower_sound` for x64 and a step relation. The backend's driver runs Lin's step,
  which is a function, and serves every ISA, so it cannot be derived from `drive`, and a driver
  general in both would edit the shared Millipede/Target/SelSim.lean.
- Each ISA proves for itself the laws of its operations, branches, calls and entry sequence, and
  everything else of selection, the call and return cases among it, is shared in Millipede/Target/.
- `scripts/check/differential.sh` and `scripts/check/differential-a64.sh` share only `scripts/check/difflib.sh`.
- `IfaceOp.declare` in `Meta/Iface.lean` defines an interface operation's `req` from the
  structure's `_req` field, beside the one `mp def` defines from its `requires` clause.
- The key-value server keeps its own machine, trace, simulation and read loop in
  Tests/KVSpec.lean, Tests/KVRefine.lean and Tests/FormatKVSrv.lean, which repeat those of
  Millipede/Format/Serve.lean, because its machine is stated over the abstract store.
- In Millipede/Link, `rc_match_with` (OpenRun.lean) restates `rc_match_of` with a property of the
  machine steps carried along, `hookStacks_le_core` (EntryOwnStack.lean) repeats the
  hook-stack step of `viewPre_needsOpen_le` (SrcStack.lean), and `Part.passesForever` (SrcLock.lean) and
  `PassBoundary.chain` each walk the pass chain. They are to be merged.
- The files of a module that calls C functions restate lemmas on the platform `Compile.cPlat` and
  any live sets: `X64.extPkgP`, `extPkgP_stepOwn`, `flex_memP`, `reach_win_ofP` and `extShape_ofP`
  (Millipede/Target/X64/AbiExtC.lean) generalise `extPkg`, `extPkg_stepOwn`, `flex_mem`,
  `reach_win_of` and `extShape_of` from the platform `{}`; `flexL_same`, `flexL_set`, `flexL_clock`,
  `cStep_flexL` and `depth_cCallL` (Millipede/Link/C/OpenRunC.lean) generalise CDriveProof's
  `flex_same`, `flex_set`, `flex_clock`, `cStep_flex` and `depth_cCall_le` from the live sets
  `RegAlloc.Live.of` and `main` at the bottom; and `main_beginC` (Millipede/Link/C/EntryC.lean)
  repeats EntryRun's `main_begin` on `cPlat`. The old ones go when OpenRun and CDriveProof are
  restated on the general ones, which the streams editing those files do.
- `Sel.AbiOps.Laws.run_botRet_own` and `Comp.X64.ext_begin_own` (Millipede/Link/OpenRun.lean)
  repeat `Laws.run_botRet` (Millipede/Target/SelAbi.lean) and `ext_begin`
  (Millipede/Target/X64/AbiExt.lean) with a conjunct that the run stays in the program's own code;
  they merge once those theorems carry the conjunct, which rebuilds the whole library.
- The per-pass stack lemmas of Millipede/Link/SrcStack.lean (`needsOpen_le_of_shrinks` and the
  `*_shrinks` lemmas) repeat the per-function steps of the whole-program stack lemmas in
  Millipede/RegAlloc (`stackBytes_le_of`, `Passed.stackBytes_le`, `stackBytes_le`), which stay
  separate because restating those as corollaries rebuilds the whole library and its other targets.
- `Mod.linkChecks` — Millipede/Object/Module.lean — refuses an import whose recorded declaration (`Mod.Decl`, a Lean name and hash) differs from the one its exporting module was built from, and trusts that equal names and hashes mean one interface. The hash covers the function's type, `requires` and `ensures` and the body only of an `inline` function (`declRefOf`, Millipede/Meta/Emit.lean; Tests/DeclHash.lean), so the check no longer ties an importer's object to the exporter's body: an importer built before a body edit that keeps the contract links with the rebuilt exporter, while `LinkSrc` and the `FnDef.Refines` proofs of the link still state the importer's calls by the exporter's body until calls are stated by contract. `Mod.build` records the declarations of its module's source (`ModSrc.decls`, which `#mp_mod_srcs` fills), while `#mp_emit_modules` records none, so the comparison accepts every link of its units.
