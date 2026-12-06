# Readable Lean: a worked before and after (version 3)

This note shows one pass of the readability standard (memory `owner-readability-standard.md`)
over two places: the x64 calling contract `Millipede/Link/X64Abi.lean`, and the theorem
`extArgs_runs` of `Millipede/Compile/LowerExt.lean` with its two call sites. Every "before" is
the code on main at feace4f5. Every statement keeps its content, and `lake build Millipede`
passes. Excerpts only; the files on branch `readable-v3` hold the rest.

## Why bundles

A bundle is a structure that holds the things that travel together, such as the cost model, the
oracle and the span of one run, and every declaration that needs them takes the bundle as one
explicit argument. Each signature is then self-contained: a reader sees on the theorem itself
every value it is about, with no `variable` lines to look up above it. Nothing is left for Lean
to infer from a later hypothesis, so a call site never needs `(costModel := costModel)` and a
reader never has to work out where an implicit argument comes from. The bundles are also the
words the code uses, because `extArgs` returns the same `ExtArgsOut` that the theorem talks
about. Version 2 did the same with sections and `variable`s; the owner found this version reads
far better.

Bundles should be used any time there are more than 3 or 4 parameters to a
function or theorem: put them in a bundle and pass the bundle. They require a
bit more legwork to pack and unpack arguments from when used in proofs, since
some tactics do not look into the fields of a bundle, but giving them a reusable
structure, a documentation field and smaller/simpler signatures in all functions
that use them is worth this cost.


## 1. The bundles of `extArgs_runs`

The theorem takes five arguments: the run's setting, the caller's frame, the call, and two facts.

Before:

```lean
theorem extArgs_runs {Γ : List Ty} {ρ : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env Γ} {h : Heap} (hl : Lay bp n Γ ρ S W) (hnL : L.lo ≤ bp ∧ bp + n ≤ L.hi)
    (hnU : bp + n ≤ UInt64.size) (hab : Above L.lo S) {ps : List ExtParam} (args : EArgs Γ ps) :
    ∀ (x : Nat) (f : Frame), RX < x → x + args.wordCount ≤ FR → f BP = UInt64.ofNat bp →
      MEnvRel h bp env ρ S → FEnvRel f env ρ S → args.MOk ρ S env →
      ∃ f', Runs κ ω L (extArgs args ρ x).1 f h f' h ∧
        (∀ y, y < x → y ≠ RA → y ≠ RX → f' y = f y) ∧
        extWords f' (extArgs args ρ x).2 = args.words env ∧
        extBytes h f' (extArgs args ρ x).2 = args.bytesIn env ∧
        extCaps f' (extArgs args ρ x).2 = args.outCaps env ∧
        ExtAccIn L f' (extArgs args ρ x).2 ∧
        ∀ o c, extOutArg (extArgs args ρ x).2 = some (o, c) →
          ∃ A, args.outAddr S env = some A ∧ o.eval f' = UInt64.ofNat A
```

After:

```lean
/-- How one run of compiled code is judged: the cost model that prices each step, the oracle that
answers extern calls, and the memory range the code may touch. This is data, fixed for a whole
run. -/
structure RunSetting where
  /-- the cost model that prices each step of the Flat code -/
  costModel : CostModel
  /-- the oracle that answers extern calls -/
  oracle : Oracle
  /-- the addresses the run may read and write -/
  span : Span

/-- What the argument code of one extern call starts from. This is data, the inputs of one call
site. -/
structure ArgCall (shape : FrameShape) where
  /-- the kinds of the extern's parameters: word, input buffer, output buffer or mutable slice -/
  params : List ExtParam
  /-- the call's arguments, one for each parameter -/
  args : EArgs shape.varTypes params
  /-- the values of the calling function's variables -/
  env : Env shape.varTypes
  /-- the memory, which the argument code reads but does not change -/
  heap : Heap
  /-- the frame slots when the argument code starts -/
  frame : Frame
  /-- the first of the consecutive slots that receive the argument words -/
  firstSlot : Nat

/-- What `extArgs` produces for the arguments of one extern call. This is data, the lowering's
output. -/
structure ExtArgsOut where
  /-- the code that loads the argument words into their slots -/
  code : Stmt
  /-- the call record: one entry per argument, which the extern call reads -/
  record : List ExtArg

/-- The frame of the function that makes the call: the six values that say where its variables
live. This is data, with no proof among the fields. The lowering computes `locations` and
`frameBytes` from the variable types `varTypes` while it lowers the function. The other three
fields describe one run and appear only in proofs. Only the proofs of this file take the record;
the lowering's own functions take the fields one by one. -/
structure FrameShape where
  /-- the types of the function's variables, innermost first -/
  varTypes : List Ty
  /-- how each variable is stored: at an offset in the frame, by reference, or in frame slots -/
  locations : List Loc
  /-- what is known of each variable in this run, such as the address of its value; used only in
  proofs -/
  slotInfo : List SI
  /-- which variables the code may write; used only in proofs -/
  writable : List Bool
  /-- the address of the frame in memory in this run; used only in proofs -/
  frameBase : Nat
  /-- the size of the frame in bytes -/
  frameBytes : Nat

/-- The calling function's frame lies in memory as the layout invariant says, inside `span` and
below `2^64`. This is proof-only evidence: each field is a fact that the memory refinement's
invariant provides at every statement of the function. -/
structure FrameLayout (span : Span) (shape : FrameShape) : Prop where
  /-- the variables' slots and storage obey the layout invariant `Lay` -/
  lay : Lay shape.frameBase shape.frameBytes shape.varTypes shape.locations shape.slotInfo
    shape.writable
  /-- the frame starts inside the span -/
  startInSpan : span.lo ≤ shape.frameBase
  /-- the frame ends inside the span -/
  endInSpan : shape.frameBase + shape.frameBytes ≤ span.hi
  /-- the frame's addresses do not wrap around `2^64` -/
  noWrap : shape.frameBase + shape.frameBytes ≤ UInt64.size
  /-- every variable's storage starts at or above the span's start -/
  above : Above span.lo shape.slotInfo

/-- The state just before the argument code of `call` runs is one it can run from: the argument
slots lie between the scratch slots and the variables' slots, the frame base is in its slot, the
variables' values are represented, and every slice is one the lowering handles. This is
proof-only evidence: each field is a fact that the call site establishes. -/
structure ExtArgsEntry (shape : FrameShape) (call : ArgCall shape) : Prop where
  /-- the argument slots start above the scratch slot `RX` -/
  afterScratch : RX < call.firstSlot
  /-- the argument words fit below `FR`, where the slot-resident variables start -/
  fits : call.firstSlot + call.args.wordCount ≤ FR
  /-- slot `BP` holds the frame base -/
  basePtr : call.frame BP = UInt64.ofNat shape.frameBase
  /-- memory represents the values of the variables that live in memory -/
  heapRep : MEnvRel call.heap shape.frameBase call.env shape.locations shape.slotInfo
  /-- the frame slots represent the values of the slot-resident variables -/
  frameRep : FEnvRel call.frame call.env shape.locations shape.slotInfo
  /-- every slice argument is one the lowering handles -/
  argsOk : call.args.MOk shape.locations shape.slotInfo call.env

/-- The argument code `out.code` of `call` has run to the frame `frame'` and built the call record
`out.record` that the extern call will read, and the record describes the Core call. This is
proof-only evidence. -/
structure ExtArgsExit (run : RunSetting) (shape : FrameShape) (call : ArgCall shape)
    (out : ExtArgsOut) (frame' : Frame) : Prop where
  /-- the code runs from `call.frame` to `frame'`, leaves memory as it was and keeps the slots
  from `FR` on -/
  runs : Runs run.costModel run.oracle run.span out.code call.frame call.heap frame' call.heap
  /-- below the first argument slot, only the scratch slots `RA` and `RX` change -/
  keepsBelow : ∀ y, y < call.firstSlot → y ≠ RA → y ≠ RX → frame' y = call.frame y
  /-- the record's words are the Core call's words -/
  words : extWords frame' out.record = call.args.words call.env
  /-- the bytes that the record's input buffers point at are the Core call's input bytes -/
  bytesIn : extBytes call.heap frame' out.record = call.args.bytesIn call.env
  /-- the record's output capacities are the Core call's -/
  outCaps : extCaps frame' out.record = call.args.outCaps call.env
  /-- the record's memory buffers lie in the span -/
  inSpan : ExtAccIn run.span frame' out.record
  /-- the record's output buffer in memory, if any, is at the first mutable slice's address -/
  outAddr : ∀ addrOp capOp, extOutArg out.record = some (addrOp, capOp) →
    ∃ addr, call.args.outAddr shape.slotInfo call.env = some addr ∧
      addrOp.eval frame' = UInt64.ofNat addr

/-- Running the argument code of an extern call leaves the heap unchanged and builds exactly the
call record that the source call describes. … -/
theorem extArgs_runs (run : RunSetting) (shape : FrameShape) (call : ArgCall shape)
    (layout : FrameLayout run.span shape) (entry : ExtArgsEntry shape call) :
    let out : ExtArgsOut := extArgs call.args shape.locations call.firstSlot
    ∃ frame' : Frame, ExtArgsExit run shape call out frame'
```

`FrameShape` is data; the other three are Prop bundles of facts, and their fields hold exactly the
old hypotheses and conclusions, now read through `call`, `shape` and `out` instead of loose names.

## 2. A function returns a named record

`extArgs` in `Millipede/Compile/Lower.lean` returned `Stmt × List ExtArg`, and its callers read
`.1` and `.2`. It now returns `ExtArgsOut`, and the lowering's callers in Lower.lean,
SlotBind.lean and LowerTab.lean read `out.code` and `out.record`:

```lean
  | _, _, .ext sig args, tm, ρ, _, d =>
    let out := extArgs args ρ REXT
    .seq (.tick (.ext args.depth args.slices)) (.seq out.code
      (match tm with
       | .word k => .seq (.ext sig.sym sig.noreturn k out.record) .skip
       | _ => .seq (.ext sig.sym sig.noreturn RX out.record) (.store …)))
```

`scripts/image-hashes.sh` on feace4f5 and on this branch prints the same hashes for all 599
generated images, so the compiled output is unchanged.

## 3. Call sites build their bundles once

Before, at main feace4f5:

```lean
  obtain ⟨f₁, hr₁, hlt, hws, hbs, hcs, hacc, -⟩ := extArgs_runs (κ := κ) (ω := ω) H.lay (L := L)
    (by omega) (by omega) H.above args REXT f (by decide) (by simp only [REXT, FR] at hwc ⊢; omega)
    H.bpOk H.envRel H.sl.rel hM
```

After, in `msound_extMut`:

```lean
  -- the setting of this run
  let run : RunSetting := { costModel, oracle, span }
  -- the calling function's frame and where it lies in memory
  let shape : FrameShape := ⟨Γ, ρ, S, W, bp, n⟩
  have layout : FrameLayout run.span shape :=
    { lay := H.lay, above := H.above, startInSpan := H.lo
      endInSpan := show bp + n ≤ span.hi by omega
      noWrap := show bp + n ≤ UInt64.size by omega }
  -- the argument code starts from the frame `f` and writes its words from slot `REXT`
  let call : ArgCall shape :=
    { params := sig.params, args, env, heap := h, frame := f, firstSlot := REXT }
  have entry : ExtArgsEntry shape call :=
    { afterScratch := show RX < REXT by decide
      fits := show REXT + args.wordCount ≤ FR by simp only [REXT, FR] at hwc ⊢; omega
      basePtr := H.bpOk, heapRep := H.envRel, frameRep := H.sl.rel, argsOk := argsOk }
  -- run the argument code; it leaves the frame `argFrame` and builds the record
  obtain ⟨argFrame, argsRan⟩ := extArgs_runs run shape call layout entry
```

The data bundles are `let`s, so Lean knows that `call.firstSlot` is `REXT`. Three tools do not
look through a `let`: `omega`, `decide` and `simp`. A `show` before an arithmetic field states it
in the caller's own variables, and the facts read from `argsRan` are used with `rw` or `exact`,
which compare up to unfolding.

## 4. The x64 contract

The four values that describe one call became a data record, and three small definitions name
the entry `rsp`, the owned bytes and the stack bytes of that call:

Before:

```lean
structure Pre (sg : Sig) (m : UInt64) (args : List UInt64) (s : MState Regs) : Prop where
  …
  apart : ∀ a, sg.Scratch (s.regs.gpr .rsp) a → ¬ sg.Owned (sg.baseOf s.regs) args a

def Spec (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) (F : Meaning) : Prop :=
  ∀ (ω : Oracle) (args : List UInt64) (s : MState Regs), Ctx s.mem → Pre sg m args s →
    let o := F ω (sg.baseOf s.regs) args s.mem.bytes s.world
    ∃ n s' c, msem.run ω (s, 0) n = some (s', c) ∧
      c ≤ sg.cost ω (sg.baseOf s.regs) args s.mem.bytes s.world ∧ …
```

After:

```lean
/-- One call of a function as its caller makes it: the callee's signature and code address, the
argument words and the machine state at entry. This is data, the inputs of one call site. -/
structure OneCall where
  /-- the signature of the callee -/
  sig : Sig
  /-- the address of the callee's code -/
  codeAddr : UInt64
  /-- the argument words of the call -/
  args : List UInt64
  /-- the machine state at the call's entry, with `rsp` at the return address -/
  atCall : MState Regs

/-- Address `addr` is one of the bytes the callee owns in this call. -/
def OneCall.Owned (call : OneCall) (addr : UInt64) : Prop :=
  call.sig.Owned (call.sig.baseOf call.atCall.regs) call.args addr

/-- The machine state at entry is a proper entry of the call: the program counter is at the
callee's code, the arguments are in their registers, and the owned and stack bytes are accessible
and apart from each other and from the return address. This is proof-only evidence: every field is
a fact about the state, and the caller must establish all of them before the call. -/
structure Pre (call : OneCall) : Prop where
  /-- the program counter is at the callee's code -/
  pc : call.atCall.regs.rip = call.codeAddr
  /-- `rsp` is 8 more than a multiple of 16, as the call instruction leaves it -/
  align : call.sp.toNat % 16 = 8
  /-- there are as many argument words as the signature says -/
  argCount : call.args.length = call.sig.args
  /-- argument word `i` is in its register -/
  argsInRegs : ∀ i (h : i < call.args.length), call.atCall.regs.gpr (argReg i) = call.args[i]
  /-- the return address is readable at `[rsp]` -/
  retReadable : ∃ ra, call.atCall.mem.readWord call.sp 8 = some ra
  /-- the owned and the stack bytes are readable and writable -/
  accessible : ∀ a, call.Owned a ∨ call.Scratch a →
    call.atCall.mem.readable a = true ∧ call.atCall.mem.writable a = true
  /-- the stack bytes are not owned -/
  stackNotOwned : ∀ a, call.Scratch a → ¬ call.Owned a
  /-- the 8 bytes of the return address are not owned -/
  retNotOwned : ∀ i, i < 8 → ¬ call.Owned (call.sp + UInt64.ofNat i)
  /-- the 8 bytes of the return address are not stack the callee may use -/
  retNotScratch : ∀ i, i < 8 → ¬ call.Scratch (call.sp + UInt64.ofNat i)
  /-- the program has not halted -/
  running : call.atCall.world.halted = false

/-- State `atReturn` is the return of the call with outcome `outcome`: it is at the return
address with `rsp` popped, the callee-saved registers and the bytes the callee neither owns nor
may use for stack are as at entry, and the results, the owned bytes and the world are the
outcome's. This is proof-only evidence: every field is a fact the callee guarantees to its
caller. -/
structure Post (call : OneCall) (atReturn : MState Regs) (outcome : Outcome) : Prop where
  /-- the program counter is the return address that was at `[rsp]` at entry -/
  pc : call.atCall.mem.readWord call.sp 8 = some atReturn.regs.rip
  /-- the return popped the return address -/
  spPopped : atReturn.regs.gpr .rsp = call.sp + 8
  /-- the callee-saved registers hold their entry values -/
  saved : ∀ r ∈ savedRegs, atReturn.regs.gpr r = call.atCall.regs.gpr r
  /-- the outcome has as many result words as the signature says -/
  retCount : outcome.rets.length = call.sig.rets
  /-- result word `i` is in its register -/
  retsInRegs : ∀ i (h : i < outcome.rets.length), atReturn.regs.gpr (resReg i) = outcome.rets[i]
  /-- the call only stored bytes: page size and permissions are unchanged, and so is every byte
  that was not writable -/
  frame : Memory.Frame call.atCall.mem atReturn.mem
  /-- the owned bytes are the outcome's -/
  ownedBytes : ∀ a, call.Owned a → atReturn.mem.bytes a = outcome.bytes a
  /-- every byte that is neither owned nor stack is unchanged -/
  otherBytes : ∀ a, ¬ call.Owned a → ¬ call.Scratch a → atReturn.mem.bytes a = call.atCall.mem.bytes a
  /-- the world is the outcome's -/
  world : atReturn.world = outcome.world

/-- The machine, started at the call's entry, takes `steps` steps to `atReturn`, having executed
`instrs` instructions, at most `bound`. On the way it never uses more than the signature's stack
bytes, and it stops at the return with `outcome` or, when the outcome's world has halted, at a
halted state with that world. This is proof-only evidence. The existential in `Spec` and `Meets`
gives `steps`, `atReturn` and `instrs`. -/
structure CallRun (oracle : Oracle) (call : OneCall) (outcome : Outcome) (bound : Nat)
    (steps : Nat) (atReturn : MState Regs) (instrs : Nat) : Prop where
  /-- the machine runs from the entry to `atReturn`, having executed `instrs` instructions -/
  run : msem.run oracle (call.atCall, 0) steps = some (atReturn, instrs)
  /-- those instructions are within the bound -/
  withinBound : instrs ≤ bound
  /-- every state on the way has `rsp` at most `sig.stack` bytes below its entry value -/
  stackWithin : ∀ i, i < steps → ∃ mid, msem.run oracle (call.atCall, 0) i = some mid ∧
    (call.sp - mid.1.regs.gpr .rsp).toNat ≤ call.sig.stack
  /-- the end is the return with the outcome, or a halt with the outcome's world -/
  returns : if outcome.world.halted then atReturn.world = outcome.world
    else Post call atReturn outcome

/-- The code at `codeAddr` meets signature `sig` with meaning `meaning` in memories that satisfy
`imageOk`. From every entry state the machine runs without getting stuck, within the stack and
the instructions the signature gives for that entry, to the return with the meaning's outcome. -/
def Spec (imageOk : Memory → Prop) (sig : Sig) (codeAddr : UInt64) (meaning : Meaning) : Prop :=
  ∀ (oracle : Oracle) (args : List UInt64) (atCall : MState Regs),
    let call : OneCall := { sig, codeAddr, args, atCall }
    imageOk atCall.mem → Pre call →
    let base := sig.baseOf atCall.regs
    let outcome := meaning oracle base args atCall.mem.bytes atCall.world
    let bound := sig.cost oracle base args atCall.mem.bytes atCall.world
    ∃ steps atReturn instrs, CallRun oracle call outcome bound steps atReturn instrs
```

`answerOf` returned `Outcome × Nat` and now returns the record `Answer` with fields `outcome`
and `clock`. A `let call` inside `Spec` and `Meets` is introduced by `intro` like any binder, so
`Meets.spec` says `intro oracle args atCall call inImage pre`.

## 5. Inside the proof of `extArgs_runs`

The induction runs over the call's arguments while the first slot and the frame change, so the
proof takes the call apart first:

```lean
  obtain ⟨params, args, env, heap, frame, firstSlot⟩ := call
  induction args generalizing frame firstSlot with
```

A field of `entry` then reads a variable through the record, as in
`{ …, firstSlot := firstSlot }.firstSlot`, and `omega` takes that for a new number. Local facts
are therefore restated with a type ascription, which also tells the reader what each one says:

```lean
    have afterScratch : RX < firstSlot := entry.afterScratch
    -- the rest changes no slot below its first, except the scratch slots
    have restKeeps : ∀ y, y < firstSlot + 2 → y ≠ RA → y ≠ RX → frame' y = frameMid y :=
      restExit.keepsBelow
```

## Checklist for the next file

- [ ] The module doc opens with what the file is for and why the rest of the proof needs it, then
      says what it is, and has a theorem map: the headline theorems, which lemma feeds which, and
      where the headline theorems are used.
- [ ] Every theorem's doc states its claim first, in plain words that stand alone; how the proof
      goes comes after.
- [ ] Every structure's doc says whether it is data, proof-only evidence (a Prop bundle), or a mix,
      and which fields are which. Every field has a one-line doc.
- [ ] No one-letter or Greek binder for a domain object; loop indices and type-level generic
      arguments may stay short. Cryptic field names get role names, with every use updated.
- [ ] Prefer bundles to sections. Things that travel together become a structure passed
      explicitly, so each signature is self-contained. A `section` with `variable`s is only for
      vocabulary that truly every declaration in a file shares, which is rare.
- [ ] Data bundles are records the code itself takes or returns, as `extArgs` returns
      `ExtArgsOut`; a bundle used only in theorem statements breaks unification.
- [ ] Fact bundles: more than 3 or 4 hypotheses become Prop structures grouped by meaning. A
      conclusion of more than 2 or 3 conjuncts becomes a named structure; existentials stay
      outside it.
- [ ] A function that returns a tuple returns a named record instead; no `.1` or `.2`.
- [ ] No implicit argument that appears only in the conclusion, so no call site needs
      `(x := x)`. If one does, the value belongs in a bundle the caller passes.
- [ ] Project constants and abbreviations that docs lean on (`RX`, `FR`, `BP`, `REXT`, `SI`) get a
      descriptive name or at least a doc line that hover shows. Real architectural names stay as
      the assembler spells them (`rsp`, `rdi`, `x30`, `ra`, `rip`): renaming those would invent
      vocabulary a compiler writer already knows.
- [ ] A subterm repeated in a statement is named with `let`.
- [ ] A local `let`, `have` or `obtain` gets a type ascription when its type is short and says what
      the thing is (`let code : Stmt := …`, `have afterScratch : RX < firstSlot := …`); leave it off
      when the type is a long expression that a name and a comment explain better.
- [ ] Tactics that do not see through a bundle (`omega`, `decide`, often `simp`): when a fact is about
      a field of a bundle built in place, state it in plain variables first with `show … by …` or an
      ascribed `have`, then use it. One comment per proof says why, not one per use.
- [ ] Call sites build each bundle once, as a commented `let` or `have` before the call, and then
      read like `extArgs_runs run shape call layout entry`. Results are kept whole and read by
      field (`argsRan.words`).
- [ ] Proofs: a doc paragraph on the idea and its dependencies, a comment per case and per block
      of a few tactics, local hypotheses named for what they say, and a type ascription on a
      local `have`, `let` or `obtain` where the type is short and informative.
- [ ] Content identical: bundles hold exactly the old hypotheses and arguments. When the code
      changes shape, as `extArgs` did, `scripts/image-hashes.sh` before and after prints the same
      hashes.
- [ ] Build the module and its dependants, then `scripts/quick.sh`.
