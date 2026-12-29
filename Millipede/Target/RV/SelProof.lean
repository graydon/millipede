module

public import Millipede.Target.RV.SelLaws
public import Millipede.Target.RV.SelPatternsEnter
public import Millipede.Backend.SelCompose

/-!
# Shared RISC-V selection correctness

This module assembles `SelTarget.Patterns` and `SelTarget.SelectCorrect` once for any RISC-V
`LawsSpec`, bridging the structured pattern lemmas in `SelPatternsBody`, `SelPatternsFrame`,
`SelPatternsEnter`, and `SelLaws` into `Backend.select_correct`.

## Theorem map

- `directSteps_of` adapts `ret_step`, `call_step`, and `trap_step` from `SelLaws` into
  `DirectSteps`.
- `ccallSteps_of` adapts `ccall_step_aux` from `SelLaws` into `CCallSteps`.
- `patternsOf` builds `spec.target.Patterns` using `BinDoneSite.toBinRuns`, the site-level
  pattern theorems, `directSteps_of`, and `ccallSteps_of`.
- `select_correct_of` packages `laws` and `patterns` into `spec.target.TargetProof` and applies
  `Backend.select_correct` to derive `spec.target.SelectCorrect`.
-/

namespace Millipede.RV

open Millipede.Backend (Placement AsmOut inRange MemView)
open Millipede.Backend.SelTarget (PatSite BinInputs BinDoneSite TargetProof codeAddr)

/-- `StraightBin` unpacks into the conjunction required by `frameAddr_runs` and `load_runs`. -/
private theorem straightBin_post {spec : TargetSpec} {site : spec.target.PatSite}
    {code : List (Instr spec.W)} {val : BitVec spec.xlen} {next : MachState spec.xlen}
    (sb : spec.target.StraightBin site code val next) :
    spec.target.Straight code site.state next ∧
      spec.target.spotValue next site.dst = some val ∧
      spec.target.PatDone site.ctx site.pc site.base site.dst site.state next :=
  ⟨sb.run, sb.valueHeld, sb.patDone⟩

/-- Direct control-flow and system-call step obligations extracted from `SelTarget.Patterns` for a
RISC-V `TargetSpec`. This is proof-only evidence. -/
private structure DirectSteps (spec : TargetSpec) : Prop where
  /-- returning via `ret` jumps to the return address and preserves all other state -/
  ret_step :
    ∀ env placement instrs asm state pc retAddr (sp : BitVec spec.target.wordBits),
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[pc]? = some spec.target.kit.ret →
        spec.target.pc state = codeAddr placement asm pc spec.target.wordBits →
        spec.target.exitStatus state = none →
        spec.target.retAt state retAddr →
        spec.target.regs state spec.target.sp = some sp →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.pc next = retAddr ∧
            spec.target.regs next spec.target.sp =
              some (sp + BitVec.ofNat spec.target.wordBits spec.target.retBytes) ∧
            (∀ r, r ≠ spec.target.sp → spec.target.regs next r = spec.target.regs state r) ∧
            spec.target.mem next = spec.target.mem state ∧
            spec.target.undef next = spec.target.undef state ∧
            spec.target.world next = spec.target.world state ∧ spec.target.exitStatus next = none
  /-- calling a non-C symbol jumps to the callee with the return address in `ra` -/
  call_step :
    ∀ env placement instrs asm state pc sym callee (sp : BitVec spec.target.wordBits),
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[pc]? = some (spec.target.kit.call sym) →
        spec.target.pc state = codeAddr placement asm pc spec.target.wordBits →
        spec.target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        spec.target.cCall env callee = none →
        spec.target.regs state spec.target.sp = some sp →
        sp.toNat % 16 = 0 →
        spec.target.retBytes ≤ sp.toNat →
        (spec.target.mem state).writable (sp.toNat - spec.target.retBytes) spec.target.retBytes =
          true →
        (∀ a, spec.target.undef state a = false) →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.pc next = BitVec.ofNat spec.target.wordBits callee ∧
            spec.target.regs next spec.target.sp =
              some (sp - BitVec.ofNat spec.target.wordBits spec.target.retBytes) ∧
            spec.target.retAt next (codeAddr placement asm (pc + 1) spec.target.wordBits) ∧
            (∀ hiddenResult r,
              r ∈ spec.target.kit.conv.argRegs hiddenResult ∨ r ∈ spec.target.keptRegs →
                spec.target.regs next r = spec.target.regs state r) ∧
            (∀ a,
              inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a = false →
                (spec.target.mem next).bytes a = (spec.target.mem state).bytes a) ∧
            (spec.target.mem next).regions = (spec.target.mem state).regions ∧
            (∀ a, spec.target.undef next a = false) ∧
            spec.target.world next = spec.target.world state ∧ spec.target.exitStatus next = none
  /-- executing `ecall` performs the Linux system call and runs `trapPost` when non-exiting -/
  trap_step :
    ∀ env placement instrs asm state pc vals outcome,
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[pc]? = some spec.target.kit.trap →
        spec.target.pc state = codeAddr placement asm pc spec.target.wordBits →
        spec.target.exitStatus state = none →
        spec.target.trapReady state vals →
        (∀ a, spec.target.undef state a = false) →
        (spec.target.syscalls env).perform (spec.target.oracle env) (spec.target.world state)
            (spec.target.mem state) vals =
          some outcome →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.regs next spec.target.sp = spec.target.regs state spec.target.sp ∧
            spec.target.world next = outcome.world ∧
            (linuxSyscallExits (vals.headD 0).toNat = true → (spec.target.exitStatus next).isSome) ∧
            (linuxSyscallExits (vals.headD 0).toNat = false →
              spec.target.exitStatus next = none ∧
                spec.target.pc next = codeAddr placement asm (pc + 1) spec.target.wordBits ∧
                ∃ final,
                  spec.target.Straight spec.target.kit.trapPost next final ∧
                    spec.target.regs final spec.target.kit.resultScratch = outcome.results.head? ∧
                    (∀ r,
                      r ∉ spec.target.kit.saveOrder →
                        r ∉ spec.target.kit.conv.scratch →
                        spec.target.regs final r = spec.target.regs state r) ∧
                    (∀ r, (spec.target.regs state r).isSome → (spec.target.regs final r).isSome) ∧
                    spec.target.mem final = outcome.mem ∧
                    (∀ a, spec.target.undef final a = false) ∧
                    spec.target.world final = outcome.world ∧ spec.target.exitStatus final = none)

/-- Foreign C-ABI call step obligations extracted from `SelTarget.Patterns` for a RISC-V
`TargetSpec`. This is proof-only evidence. -/
private structure CCallSteps (spec : TargetSpec) : Prop where
  /-- calling a direct-result C entry steps according to `ExitOk` -/
  ccall_step :
    ∀ env placement instrs asm state pc sym callee (sp : BitVec spec.target.wordBits) meaning args
      linMem hidden outcome,
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[pc]? = some (spec.target.kit.call sym) →
        spec.target.pc state = codeAddr placement asm pc spec.target.wordBits →
        spec.target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        spec.target.cCall env callee = some meaning →
        (spec.target.kit.conv.hiddenArgs.isSome → spec.target.cHiddenAt env callee = false) →
        spec.target.regs state spec.target.sp = some sp →
        sp.toNat % 16 = 0 →
        spec.target.retBytes ≤ sp.toNat →
        (spec.target.mem state).writable (sp.toNat - spec.target.retBytes) spec.target.retBytes =
          true →
        (∀ a, spec.target.undef state a = false) →
        (∀ r ∈ spec.target.keptRegs, (spec.target.regs state r).isSome) →
        spec.target.ArgsAt false state sp args →
        MemView linMem (spec.target.mem state)
          (fun a => hidden a || inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a) →
        meaning (spec.target.world state) args linMem = some outcome →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.ExitOk state (sp - BitVec.ofNat spec.target.wordBits spec.target.retBytes)
              (codeAddr placement asm (pc + 1) spec.target.wordBits) spec.target.retBytes hidden
              outcome next
  /-- calling a hidden-result C entry steps according to `ExitOk` with empty register results -/
  hccall_step :
    ∀ env placement instrs asm state pc sym callee (sp : BitVec spec.target.wordBits) meaning args
      linMem hidden outcome,
      spec.target.kit.conv.hiddenArgs.isSome →
        spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[pc]? = some (spec.target.kit.call sym) →
        spec.target.pc state = codeAddr placement asm pc spec.target.wordBits →
        spec.target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        spec.target.cCall env callee = some meaning →
        spec.target.cHiddenAt env callee = true →
        spec.target.regs state spec.target.sp = some sp →
        sp.toNat % 16 = 0 →
        spec.target.retBytes ≤ sp.toNat →
        (spec.target.mem state).writable (sp.toNat - spec.target.retBytes) spec.target.retBytes =
          true →
        (∀ a, spec.target.undef state a = false) →
        (∀ r ∈ spec.target.keptRegs, (spec.target.regs state r).isSome) →
        spec.target.ArgsAt true state sp args →
        MemView linMem (spec.target.mem state)
          (fun a => hidden a || inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a) →
        meaning (spec.target.world state) args linMem = some outcome →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.ExitOk state (sp - BitVec.ofNat spec.target.wordBits spec.target.retBytes)
              (codeAddr placement asm (pc + 1) spec.target.wordBits) spec.target.retBytes hidden
              { outcome with results := [] } next

/-- `SelLaws`'s return, non-C call, and system-call theorems discharge `DirectSteps`. -/
private theorem directSteps_of {spec : TargetSpec} (ls : LawsSpec spec) : DirectSteps spec where
  ret_step env placement instrs asm state pc _retAddr _sp placed hget hpc hrun hret hsp :=
    Exists.imp (fun _ => RetStepOut.toPost)
      (ret_step ls (site := ⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .ret⟩)
        ⟨placed, hget, hpc, hrun, hret, hsp⟩)
  call_step env placement instrs asm state pc sym callee sp placed hget hpc hrun hsym hc hsp
    _aligned _room _writable
    _undef :=
    Exists.imp (fun _ => CallStepOut.toPost)
      (call_step ls (ct :=
        ⟨⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .call sym⟩, sym, callee, sp⟩)
        ⟨placed, hget, hpc, hrun, hsym, hc, hsp⟩)
  trap_step env placement instrs asm state pc _vals _outcome placed hget hpc hrun hready _undef
    hperform :=
    Exists.imp
      (fun _ out =>
        ⟨out.stepped, out.sp, out.world, out.exits, fun hne =>
          let ⟨final, cont⟩ := out.continues hne
          ⟨cont.nextRunning, cont.nextPc, final, cont.toPost⟩⟩)
      (trap_step ls (site := ⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .ecall⟩)
        ⟨placed, hget, hpc, hrun, hready, hperform⟩)

/-- `SelLaws.ccall_step_aux` discharges both direct-result and hidden-result C-ABI call
obligations in `CCallSteps`. -/
private theorem ccallSteps_of {spec : TargetSpec} (ls : LawsSpec spec) : CCallSteps spec where
  ccall_step env placement instrs asm state pc sym callee sp meaning args linMem hidden outcome
    placed hget hpc hrun hsym hc hnot hsp aligned _room _writable _undef _kept argsAt view
    hmeaning :=
    ccall_step_aux ls (d :=
      ⟨⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .call sym⟩, sym, callee, sp, false, meaning,
        args, linMem, hidden, outcome⟩)
      ⟨placed, hget, hpc, hrun, hsym, hc, hnot rfl, hsp, aligned, argsAt, view, hmeaning⟩
  hccall_step env placement instrs asm state pc sym callee sp meaning args linMem hidden outcome
    _hasHidden placed hget hpc hrun hsym hc isHidden hsp aligned _room _writable _undef _kept argsAt
    view
    hmeaning :=
    ccall_step_aux ls (d :=
      ⟨⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .call sym⟩, sym, callee, sp, true, meaning,
        args, linMem, hidden, outcome⟩)
      ⟨placed, hget, hpc, hrun, hsym, hc, isHidden, hsp, aligned, argsAt, view, hmeaning⟩

/-- Each piece of RISC-V selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patternsOf {spec : TargetSpec} (ls : LawsSpec spec) (hrol32 : Rol32Runs spec)
    (hrol32NoLabel : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) :
    spec.target.Patterns :=
  let direct := directSteps_of ls
  let ccalls := ccallSteps_of ls
  { moveTo_runs := moveTo_runs spec
    moveTo_noLabels := moveTo_noLabels spec
    bin_runs :=
      fun ctx pc base state dst op lhs rhs x y body dstOk lhsOk rhsOk hx hy _kept _needs _defMem =>
      (bin_runs_site hrol32 ⟨ctx, pc, base, ctx.spot dst, state⟩ ⟨op, dst, ⟨lhs, rhs, x, y⟩⟩
          ⟨rfl, body, dstOk, ⟨lhsOk, rhsOk, hx, hy⟩⟩).toBinRuns
    bin_labels := bin_labels spec hrol32NoLabel
    frameAddr_runs := fun ctx pc base state dst total _code hcode body dstOk => by
      cases hcode
      exact
        Exists.imp (fun _ => straightBin_post)
          (frameAddr_runs_site ⟨ctx, pc, base, ctx.spot dst, state⟩ total ⟨rfl, body, dstOk⟩)
    load_runs :=
      fun ctx pc base state dst width addr offset code addrVal val hcode body dstOk addrOk ha
        loaded =>
      Exists.imp (fun _ => straightBin_post)
        (load_runs_site ⟨ctx, pc, base, ctx.spot dst, state⟩
          ⟨dst, width, addr, offset, code, addrVal, val⟩
          ⟨rfl, hcode, body, dstOk, addrOk, ha, loaded⟩)
    store_runs :=
      fun ctx base state width addr offset src code addrVal val mem hcode body addrOk srcOk ha hv
        stored =>
      Exists.imp (fun _ => StorePatOut.toPost)
        (store_runs_site ⟨ctx, 0, base, .reg .a0, state⟩
          ⟨width, addr, offset, src, code, addrVal, val, mem⟩
          ⟨hcode, body, addrOk, srcOk, ha, hv, stored⟩)
    loadIdx_runs :=
      fun _ctx _pc _base _state _dst _width _baseLoc _idx _scale _off _code _baseVal _idxVal _val
        h =>
      nomatch h
    storeIdx_runs :=
      fun _ctx _base _state _width _baseLoc _idx _scale _off _src _code _baseVal _idxVal _val _mem
        h =>
      nomatch h
    idx_noLabels := fun _ctx =>
      ⟨fun _dst _width _baseLoc _idx _scale _off _code h => (nomatch h),
        fun _width _baseLoc _idx _scale _off _src _code h => (nomatch h)⟩
    jnz_runs := fun ctx base state loc label _body _locOk _defined holds =>
      let ⟨res, out⟩ := jnz_runs_site ⟨ctx, 0, base, ctx.spot loc, state⟩ label holds
      ⟨res.pre, res.branch, res.holds, res.next, out.codeEq, out.branchCtl, out.straight, out.evals,
        out.writes⟩
    jcmp_runs := fun ctx base state cmp lhs rhs label x y _body lhsOk rhsOk hx hy =>
      let ⟨res, out⟩ :=
        jcmp_runs_site ⟨ctx, 0, base, .reg .a0, state⟩ cmp label (inputs := ⟨lhs, rhs, x, y⟩)
          ⟨lhsOk, rhsOk, hx, hy⟩
      ⟨res.pre, res.branch, res.holds, res.next, out.codeEq, out.branchCtl, out.straight, out.evals,
        out.writes⟩
    pieces_noLabels := pieces_noLabels spec
    enter_runs := enter_runs spec
    leave_runs := leave_runs spec
    ret_step := direct.ret_step
    call_step := direct.call_step
    ccall_step := ccalls.ccall_step
    hccall_step := ccalls.hccall_step
    setup_runs := setup_runs spec
    trap_step := direct.trap_step }

/-- The patched bytes of a selected and assembled Lin function on RISC-V realise its Lin meaning
whenever the symbols it calls realise theirs. -/
public theorem select_correct_of {spec : TargetSpec} (ls : LawsSpec spec)
    (pat : spec.target.Patterns) : spec.target.SelectCorrect :=
  let pf : spec.target.TargetProof := ⟨laws ls, pat⟩
  Backend.select_correct spec.target pf.laws pf.patterns

end Millipede.RV
