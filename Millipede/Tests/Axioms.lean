module

public import Millipede.Link

/-!
# Axioms of the headline's theorems

Each theorem the headline theorem rests on depends only on `propext`, `Quot.sound` and
`Classical.choice`, the axioms of Lean's standard library. `#guard_msgs` fails the build when
the list changes, so a `sorry` or a new axiom anywhere beneath one of these theorems shows up
here, as `sorryAx` or the axiom's name. `scripts/audit.sh` builds this file.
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

/-- info: 'Millipede.Link.Compose.headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.headline

/-- info: 'Millipede.Link.Compose.x64_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.Compose.x64_headline

/-- info: 'Millipede.Link.realise_modules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Link.realise_modules
