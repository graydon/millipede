module

public import Millipede.Target.A64.SelLaws
public import Millipede.Target.A64.SelPatternsIdx
public import Millipede.Backend.SelCompose

/-!
# AArch64 selection is correct

`select_correct` proves `A64.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed at an address aligned to four bytes in executable memory, realise its Lin meaning
on the AArch64 model, within the stack `target.stackNeed` gives, provided the symbols its calls
name realise theirs. It is `Backend.select_correct` for `target`, from `laws` and `patterns`, which
gather the proofs of each piece of the selector on the model.
-/

namespace Millipede.A64

open Millipede.Backend.SelTarget (BinDoneSite StraightBin)

/-- A `StraightBin` witness unpacks into the three postconditions expected by
`SelTarget.Patterns`. -/
private theorem StraightBin.toPost {site : target.PatSite} {code : List Instr} {value : BitVec 64}
    (next : MachState) (ev : StraightBin site code value next) :
    target.Straight code site.state next ∧
      target.spotValue next site.dst = some value ∧
      target.PatDone site.ctx site.pc site.base site.dst site.state next :=
  ⟨ev.run, ev.valueHeld, ev.patDone⟩

/-- A `StoreOut` witness unpacks into the store postconditions expected by `SelTarget.Patterns`. -/
private theorem StoreOut.toPost {code : List Instr} {state : MachState} {mem : Memory}
    (next : MachState) (out : StoreOut code state mem next) :
    target.Straight code state next ∧
      target.mem next = mem ∧
      (∀ a, target.undef next a = false) ∧
      ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch :=
  ⟨out.ran, out.memEq, out.defined, out.regWrites⟩

/-- A `RetOut` witness unpacks into the return postconditions expected by
`SelTarget.Patterns.ret_step`. -/
private theorem RetOut.toPost {env : MachEnv} {state : MachState} {retAddr sp : BitVec 64}
    (next : MachState) (out : RetOut env state retAddr sp next) :
    target.step env state = some next ∧
      target.pc next = retAddr ∧
      target.regs next target.sp = some (sp + BitVec.ofNat target.wordBits target.retBytes) ∧
      (∀ r, r ≠ target.sp → target.regs next r = target.regs state r) ∧
      target.mem next = target.mem state ∧
      target.undef next = target.undef state ∧
      target.world next = target.world state ∧ target.exitStatus next = none :=
  ⟨out.stepped, out.pc, out.sp, out.regs, out.mem, out.undef, out.world, out.running⟩

/-- A `CallOut` witness unpacks into the call postconditions expected by
`SelTarget.Patterns.call_step`. -/
private theorem CallOut.toPost {code : PlacedCode} {state : MachState} {site : CallSite code}
    {sp : BitVec 64} (next : MachState) (out : CallOut code state site sp next) :
    target.step code.env state = some next ∧
      target.pc next = BitVec.ofNat target.wordBits site.callee ∧
      target.regs next target.sp = some (sp - BitVec.ofNat target.wordBits target.retBytes) ∧
      target.retAt next (Backend.SelTarget.codeAddr code.placement code.asm (site.pc + 1)) ∧
      (∀ hiddenResult r,
        r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ target.keptRegs →
          target.regs next r = target.regs state r) ∧
      (∀ a,
        Backend.inRange (sp.toNat - target.retBytes) target.retBytes a = false →
          (target.mem next).bytes a = (target.mem state).bytes a) ∧
      (target.mem next).regions = (target.mem state).regions ∧
      (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = none :=
  ⟨out.stepped, out.pc, out.sp, out.retAt, out.regs, out.bytes, out.regions, out.defined, out.world,
    out.running⟩

/-- A `TrapPostOut` witness unpacks into the post-trap postconditions expected by
`SelTarget.Patterns.trap_step`. -/
private theorem TrapPostOut.toPost {state : MachState} {outcome : CallOutcome 64}
    {next final : MachState} (post : TrapPostOut state outcome next final) :
    target.Straight target.kit.trapPost next final ∧
      target.regs final target.kit.resultScratch = outcome.results.head? ∧
      (∀ r,
        r ∉ target.kit.saveOrder →
          r ∉ target.kit.conv.scratch → target.regs final r = target.regs state r) ∧
      (∀ r, (target.regs state r).isSome → (target.regs final r).isSome) ∧
      target.mem final = outcome.mem ∧
      (∀ a, target.undef final a = false) ∧
      target.world final = outcome.world ∧ target.exitStatus final = none :=
  ⟨post.ran, post.result, post.regsKept, post.defRegs, post.mem, post.defined, post.world,
    post.running⟩

/-- Frame-address, load, and store pattern fields of `target.Patterns`. This is proof-only
evidence. -/
private structure MemPatterns : Prop where
  /-- frame-address selection runs straight and holds the address -/
  frameAddr_runs :
    ∀ (ctx : SelCtx) pc base state dst total code,
      target.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) =
              some (BitVec.ofNat target.wordBits (base.toNat + total)) ∧
            target.PatDone ctx pc base (ctx.spot dst) state next
  /-- load selection runs straight and holds the loaded word -/
  load_runs :
    ∀ (ctx : SelCtx) pc base state dst width addr offset code a value,
      target.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame addr →
        target.srcValue state (ctx.src addr) = some a →
        loadWord target.wordBits (target.mem state) width.bytes (effectiveAddr a offset) =
          some value →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some value ∧
            target.PatDone ctx pc base (ctx.spot dst) state next
  /-- store selection runs straight and updates memory -/
  store_runs :
    ∀ (ctx : SelCtx) base state width addr offset src code a value mem,
      target.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.OperandOk ctx.frame addr →
        target.OperandOk ctx.frame src →
        target.srcValue state (ctx.src addr) = some a →
        target.srcValue state (ctx.src src) = some value →
        storeWord (target.mem state) width.bytes (effectiveAddr a offset) value = some mem →
        ∃ next,
          target.Straight code state next ∧
            target.mem next = mem ∧
            (∀ a, target.undef next a = false) ∧
            ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch
  /-- indexed load selection runs straight and holds the loaded word -/
  loadIdx_runs :
    ∀ (ctx : SelCtx) pc base state dst width b i scale offset code x y value,
      target.kit.loadIdx ctx (ctx.spot dst) width (ctx.src b) (ctx.src i) scale offset = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame b →
        target.OperandOk ctx.frame i →
        target.srcValue state (ctx.src b) = some x →
        target.srcValue state (ctx.src i) = some y →
        loadWord target.wordBits (target.mem state) width.bytes (Lin.indexedAddr x y scale offset) =
          some value →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some value ∧
            target.PatDone ctx pc base (ctx.spot dst) state next
  /-- indexed store selection runs straight and updates memory -/
  storeIdx_runs :
    ∀ (ctx : SelCtx) base state width b i scale offset src code x y value mem,
      target.kit.storeIdx ctx width (ctx.src b) (ctx.src i) scale offset (ctx.src src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.OperandOk ctx.frame b →
        target.OperandOk ctx.frame i →
        target.OperandOk ctx.frame src →
        target.srcValue state (ctx.src b) = some x →
        target.srcValue state (ctx.src i) = some y →
        target.srcValue state (ctx.src src) = some value →
        storeWord (target.mem state) width.bytes (Lin.indexedAddr x y scale offset) value =
          some mem →
        ∃ next,
          target.Straight code state next ∧
            target.mem next = mem ∧
            (∀ a, target.undef next a = false) ∧
            ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch

/-- Frame-address, load, and store selection patterns run on the AArch64 model as `MemPatterns`
requires. -/
private theorem memPatterns : MemPatterns where
  frameAddr_runs ctx pc base state dst _total _code selected body dstOk :=
    Exists.imp StraightBin.toPost
      (frameAddr_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩)
        ⟨selected, body, ⟨dst, rfl, dstOk⟩⟩)
  load_runs ctx pc base state dst width addr offset code addrVal value selected body dstOk addrOk
    addrHeld
    loaded :=
    Exists.imp StraightBin.toPost
      (load_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) (s :=
        ⟨⟨width, offset⟩, addr, code, addrVal, value⟩)
        ⟨selected, body, ⟨dst, rfl, dstOk⟩, addrOk, addrHeld, loaded⟩)
  store_runs ctx base state width addr offset src code addrVal value mem selected body addrOk srcOk
    addrHeld srcHeld
    stored :=
    Exists.imp StoreOut.toPost
      (store_runs (s :=
        ⟨ctx, ⟨base, ctx.frame.stackBytes, state⟩, ⟨width, offset⟩, addr, src, code, addrVal, value,
          mem⟩)
        ⟨selected, body, rfl, addrOk, srcOk, addrHeld, srcHeld, stored⟩)
  loadIdx_runs ctx pc base state dst width baseOp idxOp scale offset code baseVal idxVal value
    selected body dstOk baseOk idxOk baseHeld idxHeld
    loaded :=
    Exists.imp StraightBin.toPost
      (loadIdx_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) (inputs :=
        ⟨baseOp, idxOp, baseVal, idxVal⟩) (s := ⟨⟨width, offset⟩, scale, code, value⟩)
        ⟨selected, body, ⟨dst, rfl, dstOk⟩, ⟨baseOk, idxOk, baseHeld, idxHeld⟩, loaded⟩)
  storeIdx_runs ctx base state width baseOp idxOp scale offset src code baseVal idxVal value mem
    selected body baseOk idxOk srcOk baseHeld idxHeld srcHeld
    stored :=
    Exists.imp StoreOut.toPost
      (storeIdx_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (inputs :=
        ⟨baseOp, idxOp, baseVal, idxVal⟩) (s := ⟨⟨width, offset⟩, scale, src, code, value, mem⟩)
        ⟨selected, body, ⟨baseOk, idxOk, baseHeld, idxHeld⟩, srcOk, srcHeld, stored⟩)

/-- Return, direct call, and syscall step fields of `target.Patterns`. This is proof-only
evidence. -/
private structure DirectSteps : Prop where
  /-- return step matches `SelTarget.Patterns.ret_step` -/
  ret_step :
    ∀ env placement instrs asm state idx retAddr (sp : BitVec target.wordBits),
      target.Placed env placement instrs asm (target.mem state) →
        instrs[idx]? = some target.kit.ret →
        target.pc state = Backend.SelTarget.codeAddr placement asm idx target.wordBits →
        target.exitStatus state = none →
        target.retAt state retAddr →
        target.regs state target.sp = some sp →
        ∃ next,
          target.step env state = some next ∧
            target.pc next = retAddr ∧
            target.regs next target.sp = some (sp + BitVec.ofNat target.wordBits target.retBytes) ∧
            (∀ r, r ≠ target.sp → target.regs next r = target.regs state r) ∧
            target.mem next = target.mem state ∧
            target.undef next = target.undef state ∧
            target.world next = target.world state ∧ target.exitStatus next = none
  /-- direct call step matches `SelTarget.Patterns.call_step` -/
  call_step :
    ∀ env placement instrs asm state idx sym callee (sp : BitVec target.wordBits),
      target.Placed env placement instrs asm (target.mem state) →
        instrs[idx]? = some (target.kit.call sym) →
        target.pc state = Backend.SelTarget.codeAddr placement asm idx target.wordBits →
        target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        target.cCall env callee = none →
        target.regs state target.sp = some sp →
        sp.toNat % 16 = 0 →
        target.retBytes ≤ sp.toNat →
        (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
        (∀ a, target.undef state a = false) →
        ∃ next,
          target.step env state = some next ∧
            target.pc next = BitVec.ofNat target.wordBits callee ∧
            target.regs next target.sp = some (sp - BitVec.ofNat target.wordBits target.retBytes) ∧
            target.retAt next (Backend.SelTarget.codeAddr placement asm (idx + 1) target.wordBits) ∧
            (∀ hiddenResult r,
              r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ target.keptRegs →
                target.regs next r = target.regs state r) ∧
            (∀ a,
              Backend.inRange (sp.toNat - target.retBytes) target.retBytes a = false →
                (target.mem next).bytes a = (target.mem state).bytes a) ∧
            (target.mem next).regions = (target.mem state).regions ∧
            (∀ a, target.undef next a = false) ∧
            target.world next = target.world state ∧ target.exitStatus next = none
  /-- system call trap step matches `SelTarget.Patterns.trap_step` -/
  trap_step :
    ∀ env placement instrs asm state idx vals outcome,
      target.Placed env placement instrs asm (target.mem state) →
        instrs[idx]? = some target.kit.trap →
        target.pc state = Backend.SelTarget.codeAddr placement asm idx target.wordBits →
        target.exitStatus state = none →
        target.trapReady state vals →
        (∀ a, target.undef state a = false) →
        (target.syscalls env).perform (target.oracle env) (target.world state) (target.mem state)
            vals =
          some outcome →
        ∃ next,
          target.step env state = some next ∧
            target.regs next target.sp = target.regs state target.sp ∧
            target.world next = outcome.world ∧
            (linuxSyscallExits (vals.headD 0).toNat = true → (target.exitStatus next).isSome) ∧
            (linuxSyscallExits (vals.headD 0).toNat = false →
              target.exitStatus next = none ∧
                target.pc next =
                  Backend.SelTarget.codeAddr placement asm (idx + 1) target.wordBits ∧
                ∃ final,
                  target.Straight target.kit.trapPost next final ∧
                    target.regs final target.kit.resultScratch = outcome.results.head? ∧
                    (∀ r,
                      r ∉ target.kit.saveOrder →
                        r ∉ target.kit.conv.scratch → target.regs final r = target.regs state r) ∧
                    (∀ r, (target.regs state r).isSome → (target.regs final r).isSome) ∧
                    target.mem final = outcome.mem ∧
                    (∀ a, target.undef final a = false) ∧
                    target.world final = outcome.world ∧ target.exitStatus final = none)

/-- Regular and hidden-result C-call step fields of `target.Patterns`. This is proof-only
evidence. -/
private structure CCallSteps : Prop where
  /-- regular C-call step matches `SelTarget.Patterns.ccall_step` -/
  ccall_step :
    ∀ env placement instrs asm state idx sym callee (sp : BitVec target.wordBits) meaning args
      linMem hidden outcome,
      target.Placed env placement instrs asm (target.mem state) →
        instrs[idx]? = some (target.kit.call sym) →
        target.pc state = Backend.SelTarget.codeAddr placement asm idx target.wordBits →
        target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        target.cCall env callee = some meaning →
        (target.kit.conv.hiddenArgs.isSome → target.cHiddenAt env callee = false) →
        target.regs state target.sp = some sp →
        sp.toNat % 16 = 0 →
        target.retBytes ≤ sp.toNat →
        (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
        (∀ a, target.undef state a = false) →
        (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
        target.ArgsAt false state sp args →
        Backend.MemView linMem (target.mem state)
          (fun a => hidden a || Backend.inRange (sp.toNat - target.retBytes) target.retBytes a) →
        meaning (target.world state) args linMem = some outcome →
        ∃ next,
          target.step env state = some next ∧
            target.ExitOk state (sp - BitVec.ofNat target.wordBits target.retBytes)
              (Backend.SelTarget.codeAddr placement asm (idx + 1) target.wordBits) target.retBytes
              hidden outcome next
  /-- hidden-result C-call step matches `SelTarget.Patterns.hccall_step` -/
  hccall_step :
    ∀ env placement instrs asm state idx sym callee (sp : BitVec target.wordBits) meaning args
      linMem hidden outcome,
      target.kit.conv.hiddenArgs.isSome →
        target.Placed env placement instrs asm (target.mem state) →
        instrs[idx]? = some (target.kit.call sym) →
        target.pc state = Backend.SelTarget.codeAddr placement asm idx target.wordBits →
        target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        target.cCall env callee = some meaning →
        target.cHiddenAt env callee = true →
        target.regs state target.sp = some sp →
        sp.toNat % 16 = 0 →
        target.retBytes ≤ sp.toNat →
        (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
        (∀ a, target.undef state a = false) →
        (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
        target.ArgsAt true state sp args →
        Backend.MemView linMem (target.mem state)
          (fun a => hidden a || Backend.inRange (sp.toNat - target.retBytes) target.retBytes a) →
        meaning (target.world state) args linMem = some outcome →
        ∃ next,
          target.step env state = some next ∧
            target.ExitOk state (sp - BitVec.ofNat target.wordBits target.retBytes)
              (Backend.SelTarget.codeAddr placement asm (idx + 1) target.wordBits) target.retBytes
              hidden { outcome with results := [] } next

/-- Single-step return, direct call, and syscall rules hold on the AArch64 model. -/
private theorem directSteps : DirectSteps where
  ret_step env placement instrs asm _state _idx _retAddr _sp placed atPc pcOk running retOk spOk :=
    Exists.imp RetOut.toPost
      (ret_step (code := ⟨env, placement, instrs, asm⟩) ⟨placed, running, pcOk⟩ ⟨atPc, retOk, spOk⟩)
  call_step env placement instrs asm _state idx sym callee _sp placed atPc pcOk running symOk noC
    spOk _aligned _room _writable
    _defined :=
    Exists.imp CallOut.toPost
      (call_step (code := ⟨env, placement, instrs, asm⟩) (site := ⟨idx, sym, callee, atPc, symOk⟩)
        ⟨placed, running, pcOk⟩ ⟨noC, spOk⟩)
  trap_step env placement instrs asm _state _idx _vals _outcome placed atPc pcOk running ready
    _defined
    performed :=
    let ⟨next, out⟩ :=
      trap_step (code := ⟨env, placement, instrs, asm⟩)
        ⟨⟨placed, running, pcOk⟩, atPc, ready, performed⟩
    ⟨next, out.stepped, out.spKept, out.world, out.exits, fun noExit =>
      let ⟨runOk, pcNext, final, post⟩ := out.continues noExit
      ⟨runOk, pcNext, final, post.toPost⟩⟩

/-- Regular and hidden-result C-call step rules hold on the AArch64 model. -/
private theorem ccallSteps : CCallSteps where
  ccall_step env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome
    placed atPc pcOk running symOk cAt notHidden spOk aligned _room _writable _defined _kept argsAt
    view
    hmeaning :=
    ccall_step_for false (c :=
      ⟨⟨env, placement, instrs, asm⟩, state, sp, meaning, args, linMem, hidden, outcome⟩) (site :=
      ⟨idx, sym, callee, atPc, symOk⟩)
      ⟨⟨placed, running, pcOk⟩, cAt, notHidden rfl, spOk, aligned, argsAt, view, hmeaning⟩
  hccall_step env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome
    _hiddenSome placed atPc pcOk running symOk cAt isHidden spOk aligned _room _writable _defined
    _kept argsAt view
    hmeaning :=
    ccall_step_for true (c :=
      ⟨⟨env, placement, instrs, asm⟩, state, sp, meaning, args, linMem, hidden, outcome⟩) (site :=
      ⟨idx, sym, callee, atPc, symOk⟩)
      ⟨⟨placed, running, pcOk⟩, cAt, isHidden, spOk, aligned, argsAt, view, hmeaning⟩

/-- Each piece of AArch64 selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels := moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y inBody dstOk lhsOk rhsOk xHeld yHeld _ _ _ :=
    (bin_runs ⟨ctx, pc, base, ctx.spot dst, state⟩ ⟨lhs, rhs, x, y⟩ op
        ⟨inBody, ⟨dst, rfl, dstOk⟩, ⟨lhsOk, rhsOk, xHeld, yHeld⟩⟩).toBinRuns
  bin_labels ctx pc dst op lhs rhs _instr mem _label isLabel :=
    bin_labels ⟨ctx, pc, dst, op, lhs, rhs⟩ mem isLabel
  frameAddr_runs := memPatterns.frameAddr_runs
  load_runs := memPatterns.load_runs
  store_runs := memPatterns.store_runs
  loadIdx_runs := memPatterns.loadIdx_runs
  storeIdx_runs := memPatterns.storeIdx_runs
  idx_noLabels := idx_noLabels
  jnz_runs ctx base state _loc label _value body _locOk held :=
    let ⟨out, ev⟩ := jnz_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (label := label) body held
    ⟨out.pre, out.branch, out.holds, out.next, ev.codeEq, ev.branchCtl, ev.ran, ev.holdsEq,
      ev.writes⟩
  jcmp_runs ctx base state cmp lhs rhs label x y body lhsOk rhsOk xHeld yHeld :=
    let ⟨out, ev⟩ :=
      jcmp_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (inputs := ⟨lhs, rhs, x, y⟩) cmp label
        body ⟨lhsOk, rhsOk, xHeld, yHeld⟩
    ⟨out.pre, out.branch, out.holds, out.next, ev.codeEq, ev.branchCtl, ev.ran, ev.holdsEq,
      ev.writes⟩
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step := directSteps.ret_step
  call_step := directSteps.call_step
  ccall_step := ccallSteps.ccall_step
  hccall_step := ccallSteps.hccall_step
  setup_runs := setup_runs
  trap_step := directSteps.trap_step

/-- AArch64 selection is correct: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  Backend.select_correct target laws patterns

end Millipede.A64
