# Open claims

This file lists what is stated but not proved, what the compiler refuses, what is not built, what
the automation cannot do, and the redundancy kept on purpose.

## Open statements

An open statement is a `def X.Statement : Prop` with no proof, listed on a line of the form
`- \`X.Statement\` — file — what blocks it`. `scripts/check/audit.sh` accepts such a definition only when
a theorem proves it or when it is listed here.
- `Mod.build` — Millipede/Top/ModFrontL.lean — no theorem derives, for a module that `Mod.build`
  compiles, the per-part facts that `modulesI_sound` takes (`BuildISim.Statement`, open in the two
  pieces `MemberExport` and `RootPart` below), including the
  stack bound of each part. They are to be proved over calls by signature, taking the meaning, safety and
  charge of each inlined import (`InlTable.Means`, `InlTable.Safe`, `InlTable.Charged`) from the body
  its interface carries.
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
  stack. An export of more than six such words is refused when its module is compiled
  (`Mod.exportWordsOk`, Millipede/Top/ModFrontL.lean), so no call across a module boundary passes one. The convention of a type (`Ty.wordAt`, Millipede/Core/Iface.lean) and the x64 contract
  (`Comp.X64.Pre`, Millipede/Link/X64Abi.lean) already follow the C rule, in which word 7 and up lie
  in order above the return address. In the C layout the caller keeps those words in an outgoing
  area at the bottom of its own frame, so the callee's activation stays right below the caller's
  (`Sel.AbiOps.Laws.run_call`, `run_tail`) and the stack bound charges only the larger caller frame.
  The x64 frame already has that shape: its slots take the frame's lowest words from `rsp` up and
  the save words lie above them (`Sel.Conv.slotB`, `Sel.Conv.saveB`, `X64.saveBase`). What remains
  is that the caller reserves its first slots as the area and fills them with moves, the call
  passes those slots as its stack words, and the callee loads `[rbp + 16 + 8i]` into each stack parameter's location at entry. A call of a C
  function (`X64.cCallBlock`, Millipede/Link/CCallSim.lean) may instead lower `rsp` around the call,
  and its trusted ABI (`CFn.Returns`, which keeps Millipede's memory from the return address up)
  must then let the C function write its stack words. A function has at most nine parameters,
  because its parameters pass through the fixed slots from `REXT` to `FR` (`Mod.addMember`,
  Millipede/Top/ModFrontL.lean). scripts/check/abi-check.sh calls exports of seven to nine words
  from C as soon as their module compiles.
- A borrow of two places, the Core term `Exp.borrowMut2` (Millipede/Core/Exp.lean), is refused by
  `Exp.memOk` unless its place is two elements `p[i], p[j]` of a contiguous array or a view, because
  the lowering takes the two addresses from that place's address code.
- A module compiled on its own refuses a function whose stack, with each import counted at the
  stack its signature records, exceeds `Mod.maxStack`, 2^47 bytes (Millipede/Object/Module.lean),
  because an export's contract answers only from a placement of its blocks, which exists only for a
  stack that fits below the top of the address space.
- A reference to a pair of elements is refused when it is used other than through its fields.
- A `&mut` borrow body or reference callee is refused when it does not hand back its references
  in place, which only Core terms written by hand can do.
- A `&mut` argument through a `Slots` cell is refused when the cell is not reached by certified
  fields and is written back after another `&mut` argument on the same root.
- A slice view is refused when it is used whole other than by passing it on.
- A place with a selector under a slice or a pair is refused, which only hand-written Core has.
- An extern call that writes is refused unless its output is exactly one mutable slice or, for a C
  function, exactly one `&mut UInt64` parameter that receives the second result word.
- Millipede's linker refuses a module that calls a C function (`mp extern c`), because it resolves
  no symbol outside the program; `Mod.object` writes the module for the system linker instead. A
  build unit (`ModUnit.of`) refuses a module that declares C functions, because the unit file does
  not record their declarations. A C call is a Core extern event lowered to a System V `call` of its
  own (`X64.cCallBlock`), not a call of an import by signature through `callSigCode`, because an
  extern's buffer parameters are slices of byte arrays of any length, which no `FSig` states; making
  a C function an import needs an `mp extern c` that declares an interface with such a parameter. A
  C function that returns two
  words declares its second word as a `&mut UInt64` parameter, and the result type
  `(UInt64 × UInt64)` is refused because Core binds one result word. The x64 selector accepts such
  a call only when the address of the second word's place is in a preserved register and the call
  has no output slice, and an event does not record the second word, so a trace shows a two-word
  call's first word only. A constant buffer of
  2^64 bytes or more passed to a C function is refused, because its length must fit a word.
- `MpDef.LSafe.Statement` — Millipede/Core/Iface.lean — that `f.lexp` meets its obligations under every
  callee environment that meets the callees' postconditions. `mp def` proves it as `f.lsafe` for a function
  without calls (from `f.Safe`) and otherwise by `mp_safe` with each callee's postcondition as a hypothesis,
  which covers `quad` of Tests/IfaceGen.lean, whose `y * 4` needs its callee's bound. A function whose
  obligations that attempt does not prove gets no `f.lsafe`.
- `IfaceDecl` of an `mp def` — Millipede/Meta/Elab/IfaceGen.lean — a generic function, and a caller of a
  function without inferred bounds, gets `none` as its cost and stack bounds; a contract about events gets
  the default postcondition `True`; a bound is written only for a function without references. The
  inferred bounds are not yet proved to bound the compiled code (that is the link's `ExportIfaceOk`).
- `BuildISim.Statement` — Millipede/Link/IfaceImp.lean — that every part of a module that the build
  accepts gives a compiled part with `ModuleSimI`; `buildISim_of_pieces` proves it for `Mod.buildPart`
  from the two open pieces below.
- `MemberExport.Statement` — Millipede/Link/BuildISim.lean — that the compiled part of an own member
  realizes the member's meaning within its declared charge and stack (`ExportRealizes`).
  `memberExport_of_lin` (Millipede/Link/BuildISim/Iface.lean) proves it from `MemberLin.Statement`.
- `RModes.KeepsFull` of an export — Millipede/Link/Iface.lean — that each `&mut` final value of an
  export keeps full the cells its value had full, which the hook of a call with references takes. The
  export side must carry it in `IfaceAnswers.writes`, proved from the Core function's meaning; no
  theorem gives it yet.
- `MemberLin.Statement` — Millipede/Link/BuildISim/Sim.lean — that the open Lin call of a member's
  function realizes the member within its body's steps (`LinRealizes`). `memberLin_of_pieces`
  (Millipede/Link/BuildISim/Member.lean) proves it from the two open pieces below, carrying the call
  through the four passes with `Part.allocCall` and `Part.apartPre`.
- `MemberPre.Statement` — Millipede/Link/BuildISim/Member.lean — that the member's function realizes
  the member in the view before the passes, from a frame that its entry map relates to the caller's.
  `memberPre_of_flat` (same file) proves it from `MemberFlat.Statement`, lifting the body's open Flat
  run to the open Lin call with `OpenEndsAt.oreturns` in the view `Part.viewTab` and carrying the call
  to the view before the passes with `SameOwn` (Millipede/Link/BuildISim/ViewSwap.lean).
- `MemberFlat.Statement` — Millipede/Link/BuildISim/Member.lean — that the member's function in
  `Part.viewTab` is a compiled Flat statement followed by `ret`, calls its imports as the Flat
  callees name them, and that the open Flat run of that statement realizes the member
  (`MemberRunsAt`). `memberFlat_of_pieces` proves it from the two pieces below. The view is
  `Part.viewTab`, not the view before the passes, because `Lin.Compiled` needs every hoisted callee,
  imports included, to agree with the view, and the view's import stubs have no code.
- `MemberCode.Statement` — Millipede/Link/BuildISim/Member.lean — that function `j` of
  `Part.viewTab` is `memberStmt` (the code `Mod.addFn` compiles) followed by `ret`, for the own
  functions the front compiled (optimised or source), and that its calls of imports call
  `Part.calleeImps`. Blocked on two facts about the table: that `Mod.tableL` of a member part is
  the imports' callees followed by the one member's function (unfolding `addMembers` over
  `memberPart`'s `FMem.all`, `addFnT` with distinct import names), and that every callee the
  member's `lowerMA` code hoists is an import's callee (body `.skip`, data 0), so hoisting adds no
  function; no lemma gives the second, which is an induction over `lowerMA`.
- `MemberRun.Statement` — Millipede/Link/BuildISim/Member.lean — that the open Flat run of
  `memberStmt` under `Part.calleeImps` realizes the member within the source body's steps.
  `memberRun_of_pieces` (Link/BuildISim/MemberRun.lean) proves it from `MemberFrame.Statement`,
  which is proved, and `MemberEnds.Statement`, which is open because the proved
  `memberEnds_of_pieces` (Link/BuildISim/MemberRunEnds.lean) gives only `MemberEndsH.Statement`,
  which also assumes that the imports' meanings halt and `ImportsInline`; neither premise is in
  `ImpsAt`, so both must come from the link's facts about the exporters. Its `∀ own'` is too
  strong: the entry holds only of the module that the front compiled (`MemberBuiltAt`), so
  `MemberRun.Statement` and `MemberEnds.Statement` must take `MemberBuiltAt` for that `own'`, and
  `MemberCode.Statement` must give it.
- `MemberEnds.Statement` — Millipede/Link/BuildISim/MemberRun.lean — that the open Flat run of
  `memberStmt` from `memberArgFrame` reaches `MemberEnd`. It follows from `MemberEndsH.Statement`
  once the imports' meanings are known to halt and `ImportsInline` holds, neither of which `ImpsAt`
  states.
- `MemberEndsH.Statement` — Millipede/Link/BuildISim/MemberRunEnds.lean — `MemberEnds.Statement`
  with those two premises and `MemberI.ConvFits` of each export; `memberEnds_of_pieces` proves it
  from `MemberEntry.Statement`, `MemberExit.Statement`, `CalleeHooks.Statement` and
  `MemberOpt.Statement`.
- `MemberI.ConvFits` — Millipede/Link/BuildISim/MemberRunEnds.lean — a premise of
  `MemberExit.Statement` and `MemberEndsH.Statement`: each export's interface splits the Core
  result as its reference shape says (`IfaceConv.ofValue` or `IfaceConv.ofRef`). `MemberI.conv`
  holds an arbitrary split and `Mod.memberOk` compares only the convention and the emptiness of the
  outputs, so without it the member's answer is unprovable (an interface may promise any result).
  The elaborator emits only `ofValue`/`ofRef`; making it structural (a field of `MemberI` in
  Top/ModSrcI.lean, or `IfaceConv` computed from the declaration and the modes) discharges it. The
  same gap sits under `CalleeHooks.Statement` for imports (`Part.importSigHook` takes `ofValue`).
  with those two premises and `MemberBuiltAt`; `memberEnds_of_pieces` proves it from
  `MemberEntry.Statement`, `MemberExit.Statement`, `CalleeHooks.Statement` and
  `MemberOpt.Statement`.
- `MemberBuiltAt` — Millipede/Link/BuildISim/MemberRunEnds.lean — the facts the build checked of
  the compiled member (`memOk`, `certified`, the slot bound, the function's data and convention)
  plus `wf`, which `Mod.addMember` (Top/ModFrontL.lean) does not check yet: the lowering's `Restr`
  and `Frozen` follow from `Exp.restr_of_wf` and `Exp.frozen_of_wf`, so the front needs
  `unless B.body.wf` next to its `memOk && certified` check. `MemberCode.Statement` should conclude
  `MemberBuiltAt` for the `own'` it picks.
- `MemberEntry.Statement` — Millipede/Link/BuildISim/MemberRunEnds.lean — that the prologue of
  `CallKey.code` and `paramEntry` reach the lowering's hypotheses `MHyp` from `memberArgFrame`.
  `params_mhyp` (Link/BuildISim/MemberEntry.lean) proves the entry moves' part from `ParamsAt` and
  `ParamsBodyOk`. Left: the prologue (`.block BP`, the store and `shiftDown` of `sretBody`) up to
  `Arrived`; `ParamsAt` from `IfaceEntry` (`ArgsDenote` to `ArgsHold` over `rootFill`, the copies
  as `Part.lentBlocks` at `MemberBuiltAt.conv`, `Blocks.Sep` from the reach's guard); `ParamsBodyOk`
  from `MemberBuiltAt` and `fnKey`'s tail mode; `safeArgs` from `OwnSafe` or
  `ModSrcI.optimize_safe`; and the members with a reference shape, whose `&mut` parameters the tail
  mode hands back in place, which `params_mhyp` does not cover.
- `MemberExit.Statement` — Millipede/Link/BuildISim/MemberRunEnds.lean — that from the body's
  postcondition the exit code and the pending return reach `MemberEnd` with `IfaceAnswers`. For a
  result in words the code side is proved (`fnKey_rest_words`, MemberExit.lean); left there: the
  part's member key is `fnKey` at `SigConv.ofTypes` (`memberRef` is `none`, via `memberAt_of_mem`
  and `memberOk` of the part's member), the part's writable lent ranges (`P.conv j`, C order) lie in
  the interface's (`refRanges`, parameter order; every range of `ofTypes` is writable), the
  destination is covered by the running block (`MHyp.dn`, `room`, `base`) and the clock starts at
  zero. A result through memory needs `MemberAt` to pin the saved hidden pointer at frame offset
  `d - 8` to `rp`, and `&mut` outputs need each `&mut` parameter's place pinned to its argument
  word; both are `MemberEntry.Statement`'s to prove.
- `CalleeHooks.Statement` — Millipede/Link/BuildISim/MemberRun.lean — that the body's calls meet
  `Exp.HookOk` under `Part.calleeImps`. `Part.importSigHook` (MemberRunHooks.lean) proves it for one
  by-value import call. It still needs every `fnRen` target of a member part to be an import
  index, the interface side conditions (kinds from the types, `Fits`, a result, six words) from the
  declaration checks, and, for a call by reference, `KeepsFull` of the import's meaning and the
  call's modes equal to the interface's, which nothing states today.
- `ImportsInline` — Millipede/Link/BuildISim/MemberRun.lean — a premise of `MemberOpt.Statement`,
  which is proved (`memberOpt_holds`): each import's inline body has the import's meaning and fits
  its declared charge. No link fact supplies it yet.
- `MemberPlace.Statement` — Millipede/Link/BuildISim/Member.lean — that in the allocated view some
  placement of the member's blocks meets the guard `OApartSafeWhile` and a guarded run writes no
  shared byte (`SharedApart`), that before the passes the run lends bytes of its blocks at each call
  of an import (`CallsLend`) under the guard with no ranges, and that two guarded placements give
  the caller the same outcome (`endOf`). The lending needs the body simulation of
  `MemberRun.Statement` (the lowered code passes addresses inside its blocks); `Part.apartPre` and
  `Part.allocCall` carry it through the passes. The last clause does not follow from `IfaceAnswers`:
  it fixes neither the bytes of a copy passed by address nor padding that `RetAt`/`OutsDenote` do
  not read, while `endOf` reports every byte of the writable lent ranges. `endOf` cannot report
  fewer bytes, because `ModuleAbi` equates the machine's memory after the call with the outcome's
  bytes and a `Meaning` is a function, so the clause needs that the compiled run's writes to lent
  ranges do not depend on the placement, from the body's simulation.
- `refSigHook` — Millipede/Link/BuildISim/Hook.lean — takes `RModes.KeepsFull` of the import's
  meaning and leaves out slice parameters, and both are fixed in the caller's contract
  `RefSigHookSound` (Millipede/Compile/LowerCallRefSig.lean). Its entry gives a slice argument's whole
  referent but not that the value is a view of the cells its length word counts (`ViewOK`), which
  the interface's entry asks and the export needs, since it reads only those cells.
  `lowerCallRefSig_sound` can prove the view for a range `p[lo..lo+len]` passed after `len`, and
  `RArgs.lensOk` would refuse a whole `Slots` place passed by signature. `RModes.FinalAt` asks every
  `&mut` final value to keep its full cells, which the meaning does not give for a struct with a
  `Slots` field, where the callee may empty a cell. The write-back reads that fact only of a slice
  (`Place.backOk_of_keep`), where it follows from the views of the argument and of the final value
  at one length, so `FinalAt` should ask it of slices only.
- `RootPart.Statement` — Millipede/Link/BuildISim.lean — that the compiled part of a module's root runs
  every program whose events, step bounds and stack bound (`LibRootI.stackBound`) cover the root's,
  with each import charged its declared charge and stack. `rootPart_of_pieces`
  (Millipede/Link/BuildISim/Root.lean) proves it from the two open pieces below, through
  `PassBoundary.chain`, `EntryCtx.sound` and `PartBuilt.rootStack`. `buildISim_of_pieces` derives
  `BuildISim.Statement` for `Mod.buildPart` from it and `MemberExport.Statement`; modules that call C
  functions are left out until C interop compiles them to the same target.
- `RootPre.Statement` — Millipede/Link/BuildISim/Root.lean — that the open run of the root part's
  entry function before the passes, under the imports `Part.impsPre`, runs the root's reactor within
  `LibRootI.stepCost` per step (`ORuns`). It needs the body simulation that `MemberPre.Statement`
  needs, applied to the lowered `init` and `step` (`Mod.mainL`), and the reactor loop's boundary
  marks.
- `RootPlace.Statement` — Millipede/Link/BuildISim/Root.lean — that the root's open run before the
  passes, under the guard `OApartSafeWhile` with no ranges, lends bytes of its blocks at each call of
  an import (`CallsLend`). It needs the body simulation of `RootPre.Statement` to show that the
  lowered `init` and `step` pass addresses within the run's blocks. The passes carry the guard back
  (`Part.apartPre`) and the lending forward (`PassBoundary.chain`).
- `Part.dom_of_ends` — Millipede/Link/ModuleReturns.lean — puts an entry in an export's domain only when
  its imports are lent no byte. An export's answer says that each call of an import it makes lends bytes
  of its live or lent blocks (`CallsLend`), which the machine needs to run the call, so a source proof of
  an export whose imports take references must show that its compiled calls pass addresses of live
  variables or lent ranges.
Calls by signature: `Exp.call` and `Exp.callRef` over an `FMem` of the environment `fnSigs` have a
meaning, a safety condition and a cost. The lowered code of a call by signature is charged the stack
that a `StackEnv` gives its callee through `Exp.ownStackBytesSig`, but no stack theorem of the lowered code
uses that bound yet. A cost environment (`CostEnv`) gives each callee a `CallCost`, a ceiling and a bound at
the arguments: `Exp.cost` charges a call the ceiling and `Exp.exec` the smaller of the two. `IfaceDecl.callCost` reads
the bound from `IfaceDecl.cost` and the ceiling from `IfaceDecl.ceil`, both of which `mp def` fills.
`mp def f` emits `f.lexp`, which calls by signature, next
to `f.exp`, but only `f.close_eq` and `f.lexp_named` are stated of it. An importer's view of a function without its body is an `IfaceDecl` (Millipede/Core/Iface.lean), whose convention `SigConv.ofTypes` reads from the types alone. The lowering of a call still
reads the callee's closed body for the layout of its parameters and result, and a program over a
library (`LibProgram`, Millipede/Core/LibProgram.lean) compiles through its closed program, so its
stack and step bounds are the closed program's. The lowering (`lowerM`, `lowerMA`,
Millipede/Compile/Lower.lean, SlotBind.lean) is defined over `Exp fnSigs` and lowers
each `.call` as a call of the callee's symbol by its convention (`callSigCode`), with the target of
each member from a table `targets`. A `.call` never computes its result into slots (`Exp.Conf`). A
`callRef` by signature passes each argument in one word as the callee's convention says, a reference
argument as the address of its place, and a slice as the address of its first cell after its
owned length parameter's word, of which the callee reads or writes as many cells as the length word
says; a view passed by signature must have its own length atom as that argument (`RArgs.lensOk`).
The callee writes the `&mut` referents in place and keeps every full cell of a `&mut` slice full;
the contract of its hook is `RefSigHookSound` (Millipede/Compile/LowerCallRefSig.lean). The memory
refinement of the lowering (`lowerM_sound`, Millipede/Compile/LowerSound.lean) holds at every
`fnSigs`, for a call by signature, with or without reference arguments, whose open run hooks its
callee with a hook that realizes the callee's meaning within its charge (`lowerCallSig_sound`,
Millipede/Compile/LowerSigSim.lean, and `lowerCallRefSig_sound`). `Mod.addFn`
(Millipede/Top/ModFrontL.lean) makes a function of the module that is entered and returns by
its convention whatever its body chooses, but the body's simulation hypotheses
are not yet derived from the caller's argument words, so no theorem says the function meets its
signature's contract. Table coherence has two predicates, `Exp.Coh` over closed terms and `Exp.CohS`
(Millipede/Core/CohSig.lean) over `Exp fnSigs`, because Top/ and Link/ proofs unfold `Exp.Coh`;
they merge when those proofs move to `Exp.CohS`. Over libraries these gaps remain:
- no stack measure of a library exists, so inlining a call by signature has no stack theorem; it admits only bodies
  that `inlFits` accepts;
- a `callRef` by signature is not inlined;
- `fold`, `dce`, `strength` and `shortc`, the analyser (Millipede/Analysis/) and the flow checks (Millipede/Flow/)
  are defined at `fnSigs = []` only, so they do not run on a body that calls by signature;
- an inline body is inlined one level deep: the calls inside an inlined body stay calls;
- `BodyMap` and `Exp.mapCalls` rewrite the bodies that `callB` carries and go with it.

Surface and tooling:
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
  bounds only. The machine of Examples/Format/Serve.lean does not describe the server, because it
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
- The analyser and the stack and cost figures exist only for closed definitions.
- `compile` decides `Program.wf` of code over an implementation variable per instance.
- An implementation variable that unification does not find must be named at the call, as in
  `f (A := impl) …`.
- `mp prove` of a generic program's invariant goals is not supported, so its invariant comes from
  the contracts of `init` and `step`.
- Interfaces state no relations of cost or size between operations, and there is no syntax for
  the footprint of each arena.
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
- `exactTo` and `cmp` across scales are not built, a unit cannot have a scale given by a size parameter, and the only carrier is `U64`.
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
call chain such as the doubling family of attic/Tests/LowerTab.lean. A module with imports that runs the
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
- `Flat.LoopG` in LowerLoop.lean is generic although it has one instance, because the generic
  statements are shorter.
- Each ISA proves for itself the laws of its operations, branches, calls and entry sequence, and
  everything else of selection, the call and return cases among it, is shared in Millipede/Target/.
- `IfaceOp.declare` in `Meta/Iface.lean` defines an interface operation's `req` from the
  structure's `_req` field, beside the one `mp def` defines from its `requires` clause.
- The key-value server keeps its own machine, trace, simulation and read loop in
  Tests/KVSpec.lean, Tests/KVRefine.lean and Tests/FormatKVSrv.lean, which repeat those of
  Examples/Format/Serve.lean, because its machine is stated over the abstract store.
- `Comp.X64.ext_begin_own` (Millipede/Link/OpenRun.lean) repeats `ext_begin`
  (Millipede/Target/X64/AbiExt.lean) with a conjunct that the run stays in the program's own code;
  they merge once `ext_begin` carries the conjunct, which rebuilds the whole library.
- `Mod.linkChecks` — Millipede/Object/Module.lean — refuses an import whose recorded declaration (`Mod.Decl`, a Lean name and hash) differs from the one its exporting module was built from, and trusts that equal names and hashes mean one interface. The hash covers the function's type, `requires` and `ensures` and the body only of an `inline` function (`ifaceDeclOf`, Millipede/Meta/Elab/IfaceGen.lean). `Mod.build` records the declarations of its module's source (`ModSrcI.decls`, which `#mp_emit_mod` fills).

## Moved out of the build

The module compiler is `Mod.build` (Millipede/Top/ModFrontL.lean), which compiles a module from its
own library and its imports' interfaces. The compiler that read its imports' bodies, its proofs, the
C object path and their tests and scripts are in attic/, which no library or script builds. The
theorems below left the build with them, each with what replaces it.
- `Mod.buildAll_sound`, `ModUnit.buildAll_sound`, `Mod.buildOne_sound`, `Mod.buildOne_sound_lib`
  (Top/BuildSound.lean), `modules_sound_words` (Link/ModBuild.lean), `link_sound_entry`,
  `LinkFacts.sound`, `link_sound_image`, `linkModules`, `link_sound_source` (Link/LinkCompiled.lean,
  LinkFacts.lean, LinkImage.lean, LinkModules.lean) and the open statements `ModulesSound.Statement`
  and `ModuleExport.Statement`: replaced by `modulesI_sound` (Link/LinkComposeI.lean), which rests on
  `BuildISim.Statement`. Until it is proved no theorem says that bytes `Mod.build` compiles are sound.
- The bytes theorems of the examples and tests, `hello_buildOne_sound`, `revProg_sound`,
  `reqsPool_sound`, `reqsBump_sound`, `poolTally_sound`, `gProg_sound`, `kvsrv_sound` and
  `brackets_sound`: the same. `hello_behaviour`, `revProg_behaviour`, `revProg_rounds`,
  `kvsrv_behaviour`, `kvsrv_bytes_refine`, `echo_behaviour` and `ptsrv_behaviour` now take bytes sound
  for the program as their hypothesis.
- `BuildOneAccepts.Statement`, `BuildOneChecks.Statement`, `ModulePath.Statement` and
  `ModuleStack.Statement` (Top/Behaviour.lean, Top/ModuleBounds.lean): stated of the bytes of the old
  `Mod.buildOne`; their analogues over `Mod.build` are not stated.
- `hello_events`, `hello_behaviour`, `revProg_events`, `revProg_rounds` and `revProg_behaviour`
  (Top/Behaviour.lean, deleted): the traces of `hello` and `revchunks` for every
  oracle, stated of the program whose calls carry their callees' bodies; the same traces of the
  library program `revProg.libProg` are not stated.
- `padExit`, `PadExit.Statement`, `PadCanon.zero` and `lowerRefEntry.Statement`
  (Compile/LowerPadCanon.lean, LowerRefEntry.lean, RefEntryStatement.lean and Core/PadCanon.lean,
  deleted): they ran `refExportCode`, the export code of a function with reference parameters that
  `Mod.build` does not emit. `Mod.build` puts the same `padStores` at an export's exit, and that
  they leave each lent range holding its value's encoding is not stated.
- `Flat.lowerSim`, `Flat.lowerProg_accIn` and `MemHyp.of_checks` (Compile/LowerProg.lean,
  LowerOf.lean, deleted): the reactor simulation of `lowerProg`, the lowering of a closed program.
  Each function's lowering is still related to its meaning by `Flat.lowerM_sound`.
- `Flat.hoistTab_eq`, `Program.wfT_eq` and `Compile.lowerAtT_eq` (Compile/LowerTabProof.lean,
  WfTab.lean, LowerTabFold.lean, FoldMemo.lean and Top/Compile.lean), the table form of the closed
  pipeline, and `LibProgram.closed_run`, `LibProgram.closed_safe`, `FLib.table_coh` and
  `Compile.Lib.coh` (Core/LibProgram.lean, CloseCoh.lean), which compiled a library program through
  its closed program.
- Source-level facts that no part of the compiler or its proofs used: `Program.stepSteps_le_stepCost`,
  `Program.stackBound_eq_some`, `Program.footprint` and `Exp.footprint`, `Exp.CostWithin` with
  `Exp.call_costWithin`, `Exp.stackBytesSig`, `Exp.readChk_safe` and `RArgs.writeBack_idx`.
- `Asm.wordAsm` (Compile/AssembleWord.lean, deleted), the assembler of fixed-width instruction words
  for the arm64 and RV64 ports in attic/.
- The differential suite (Tests/Differential, its mutants and `scripts/check/differential.sh`,
  `bound-check.sh`, `opt-compare.sh`, now in attic/) and Tests/Hoist, LibClash and ModuleEntryZero:
  they compiled programs whose calls carry their callees' bodies. Compiled functions are no longer
  compared with independent references under qemu, and the proved instruction and stack bounds are
  no longer compared with runs.
- Tests/Scale and `scripts/check/scale-check.sh` (in attic/): the program of 12,000 functions called
  them by body; the backend's time in the number of functions is untested until the program is rebuilt
  over library members called by signature.
- The lowering of calls that carry their callees' bodies and every proof over it: the body-call cases
  of the memory refinement (Compile/LowerCalls, LowerCallRef, LowerCallRefHook), the stack bound of the
  lowered code (`Lin.lower_linearize_stackOwn`, Compile/LowerStack, LinearizeLower, LowerFinal,
  LowerStatement, LowerSigEntry), and the open-run, stack and per-part build layer of Link/ (Src*,
  StackI, BuildLStack, BuildLFacts, BuildLIFacts, BuildIFactsHyp, OptCost, ExportRealize, OwnRealize,
  ModulePlacedI, RootRunI, Statements and their neighbours) with the statements `BuildLStack.Statement`,
  `ExportLowered.Statement`, `ImpSigHook.Statement`, `OwnRealizes.Statement`, `ExportMachine.Statement`,
  `RootOpenRuns.Statement` and `ImpsLendLive`. The checker refuses such a call (`Exp.memOk`), so the
  lowering emits nothing for it; `Mod.build` never meets one.
- `ModulesSoundC.Statement`, `ModuleC.Statement`, `ModCSel.Statement`, `ModCSrc.Statement`, the C call
  proofs of Link/C/ and Link/CCall*.lean, CEnv, CReach and CDriveProof, and `Mod.objectCDbg_code`. The
  soundness of `Mod.buildPart` (`Mod.buildPart_run` and the facts built on it) covers parts without C
  functions. A part with C functions compiles on `Mod.x64TgtC`, and its soundness needs the trusted
  C-ABI premise that each C call is answered by the environment's event and returns as the System V
  ABI says, stated nowhere yet; the next step states it as one `Statement` over `ImpIface` built from
  the declaration's cost and stack.
- Millipede/Object/ keeps only what `modulesI_sound`, the library and the tests use. Its DWARF writer
  (`Mod.linkDbg`, `Mod.linkDbg_image`) is in attic/Millipede/Object/ (DebugDwarf, DebugObj,
  DebugImage), so a module build writes no debug information until the writer is wired into the
  module path.
  The proofs that the link's pruning of unreached functions preserves selection and the budget
  (`Mod.x64_select_keepOnly`, `Mod.x64_budget_keepOnly`, `Lin.Renum.lockAfter`, `Lin.Renum.lockBack`)
  are deleted. The ELF relocatable reader model
  and the ELF laws `Elf.write_ok`, `Elf.load_wxorx` and `Elf.parse_disjoint` are deleted;
  scripts/targets/elfrel-check.sh reads the written objects with system tools.
- `ModUnit.build_eq` and `ModUnit.buildAll_eq` are restated over `Mod.build`; the stub form
  (`Mod.buildI`, `Mod.frontI`, `BuildI.Compiled.Statement`) has no replacement, as `Mod.build` is its
  successor.

Tests and checks disabled with it, each because the code it exercises is gone: the C object tests
(Tests/CExtern, RefExport's C program, which scripts/check/cinterop-check.sh replaces, FramePtr, Debug, Contract/Probe, Contract/PadProbe,
GenModules, ModBuildRun and scripts/check/cext-check, refexport-check, fp-check, debug-check,
contract-check, padding-check, genmod-check, modbuild-check), the tests of the body-reading front and
its proofs (Tests/ModFront, ModulePadded, DeclHash, ModSrcs, Build, BuildSound, BuildSoundUses), and
the module objects of `#mp_emit_modules` (scripts/check/modules.sh, modules-check, a64-modules).
