module

public import Millipede.Link
public import Millipede.Compile.LowerSim
public import Millipede.Core
public import Millipede.Target.X64.RoundTrip
public import Millipede.Target.X64.AsmRuns
public import Millipede.Target.RV64.ReactorRun

/-!
# Axioms of the headline's theorems

Each theorem the headline theorem rests on depends only on `propext`, `Quot.sound` and
`Classical.choice`, the axioms of Lean's standard library. `#guard_msgs` fails the build when the
list changes, so a `sorry` or a new axiom anywhere beneath one of these theorems shows up here, as
`sorryAx` or the axiom's name. `scripts/audit.sh` builds this file.
-/

/-- info: 'Millipede.Sim.ForwardSim.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Sim.ForwardSim.comp

/-- info: 'Millipede.Sim.ForwardSim.BoundedBy.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Sim.ForwardSim.BoundedBy.comp

/-- info: 'Millipede.Sim.ForwardSim.prefixTraces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Sim.ForwardSim.prefixTraces_iff

/-- info: 'Millipede.Sim.ForwardSim.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Sim.ForwardSim.safe

/-- info: 'Millipede.Sim.ForwardSim.BoundedBy.costRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Sim.ForwardSim.BoundedBy.costRun

/-- info: 'Millipede.Link.Compose.link_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.link_run

/-- info: 'Millipede.Link.Compose.link_cheadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.link_cheadline

/-- info: 'Millipede.Link.Compose.x64_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.x64_headline

/-- info: 'Millipede.Link.Compose.x64_cheadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.x64_cheadline

/-- info: 'Millipede.Link.Compose.a64_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.a64_headline

/-- info: 'Millipede.Link.Compose.a64_cheadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.a64_cheadline

/-- info: 'Millipede.Lower.Sim.cCallMeaning_realises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lower.Sim.cCallMeaning_realises

/-- info: 'Millipede.Link.Compose.x64_ccall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.x64_ccall

/-- info: 'Millipede.Link.Compose.a64_ccall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.a64_ccall

/-- info: 'Millipede.Link.Compose.rv64_ccall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.rv64_ccall

/-- info: 'Millipede.Link.Compose.rv32_ccall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.rv32_ccall

/-- info: 'Millipede.Lower.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lower.statement

/-- info: 'Millipede.Backend.runFn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.runFn_sound

/-- info: 'Millipede.Backend.AllocCheck.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.AllocCheck.sound

/-- info: 'Millipede.Backend.AllocCheck.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.AllocCheck.run_sim

/-- info: 'Millipede.Backend.BranchCheck.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.BranchCheck.sound

/-- info: 'Millipede.Backend.BranchCheck.runs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.BranchCheck.runs_iff

/-- info: 'Millipede.Backend.dropDeadStoresFn_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.dropDeadStoresFn_runs

/-- info: 'Millipede.Backend.propagateCopies_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.propagateCopies_keeps

/-- info: 'Millipede.Backend.fuseIndexFn_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.fuseIndexFn_runs

/-- info: 'Millipede.Backend.padded_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.padded_keeps

/-- info: 'Millipede.Backend.Strength.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.Strength.check_sound

/-- info: 'Millipede.Backend.Peephole.rewriteCode_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.Peephole.rewriteCode_keeps

/-- info: 'Millipede.Backend.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.run_ok

/-- info: 'Millipede.Linearize.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Linearize.correct

/-- info: 'Millipede.Link.Compose.rv64_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.rv64_headline

/-- info: 'Millipede.Link.Compose.rv64_cheadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.rv64_cheadline

/-- info: 'Millipede.RV64.link_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.RV64.link_facts

/-- info: 'Millipede.Link.Compose.rv32_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.rv32_headline

/-- info: 'Millipede.Link.Compose.rv32_cheadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.rv32_cheadline

/-- info: 'Millipede.RV32.link_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.RV32.link_facts

/-- info: 'Millipede.X64.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.X64.decode_encode

/-- info: 'Millipede.X64.assemble_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms Millipede.X64.assemble_holds

/-- info: 'Millipede.Link.LinkTarget.semantics_deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.LinkTarget.semantics_deterministic

/-- info: 'Millipede.X64.link_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.X64.link_facts

/-- info: 'Millipede.Link.Compose.link_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.link_headline

/-- info: 'Millipede.Link.flat_realises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.flat_realises

/-- info: 'Millipede.Core.Exp.eval_steps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Core.Exp.eval_steps_le

/-- info: 'Millipede.Core.Fn.steps_le_sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Core.Fn.steps_le_sized

/-- info: 'Millipede.Link.FnBuild.coreWithinSized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.FnBuild.coreWithinSized

/-- info: 'Millipede.Core.Exp.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Core.Exp.check_sound

/-- info: 'Millipede.Core.Fn.safe_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Core.Fn.safe_of_check

/-- info: 'Millipede.Core.Fn.realizes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Core.Fn.realizes_of

/-- info: 'Millipede.X64.assembledRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.X64.assembledRuns

/-- info: 'Millipede.Link.core_realises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.core_realises

/-- info: 'Millipede.Sim.ForwardSim.KeepsAlong.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Sim.ForwardSim.KeepsAlong.holds

/-- info: 'Millipede.Link.decodeArgs_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.decodeArgs_of_represents

/-- info: 'Millipede.Link.reactorSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.reactorSim

/-- info: 'Millipede.Link.reactorCode_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.reactorCode_holds

/-- info: 'Millipede.Link.realise_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.realise_steps

/-- info: 'Millipede.Link.canonical_realises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.canonical_realises

/-- info: 'Millipede.Link.core_realises_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.core_realises_within

/-- info: 'Millipede.Lin.Fn.runs_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lin.Fn.runs_bounded

/-- info: 'Millipede.Lin.tickSpan_ranked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lin.tickSpan_ranked

/-- info: 'Millipede.Lin.callBound_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lin.callBound_bounded

/-- info: 'Millipede.Link.realisesCore_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.realisesCore_canonical

/-- info: 'Millipede.Link.stepN_events' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.stepN_events

/-- info: 'Millipede.X64.prologue_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.X64.prologue_state

/-- info: 'Millipede.Backend.select_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.select_correct

/-- info: 'Millipede.Backend.select_correct_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.select_correct_within

/-- info: 'Millipede.X64.select_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.X64.select_correct

/-- info: 'Millipede.Core.Exp.eval_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Core.Exp.eval_count_le

/-- info: 'Millipede.Link.Headline.events_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Headline.events_within

/-- info: 'Millipede.Backend.LicmSound.checkStep_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.LicmSound.checkStep_keeps

/-- info: 'Millipede.Backend.LicmSound.checkStep_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.LicmSound.checkStep_ranked

/-- info: 'Millipede.Backend.Licm.licmFn_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.Licm.licmFn_keeps

/-- info: 'Millipede.Backend.Licm.licmFn_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.Licm.licmFn_ranked

/-- info: 'Millipede.Backend.Unroll.checkUnroll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Backend.Unroll.checkUnroll_sound

/-- info: 'Millipede.Link.Compose.x64_windows_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.x64_windows_headline

/-- info: 'Millipede.Link.Compose.x64_windows_cheadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.x64_windows_cheadline

/-- info: 'Millipede.Link.Compose.a64_macos_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.a64_macos_headline

/-- info: 'Millipede.Link.Compose.a64_macos_cheadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.a64_macos_cheadline
