module

public import Tests.Top
public import Millipede.Top.SoundA64
meta import Tests.Top
meta import Millipede.Top.SoundA64
import all Millipede.Top.Examples

@[expose] public section

/-!
# Differential tests for the whole compiler on arm64

The checks of Tests/Top.lean on arm64 Linux, with its ELF loader model, machine model, cost model
and frame model.
-/

namespace Millipede.Tests.Top

open Millipede Millipede.Tests.Core Millipede.Tests.Lower Millipede.Tests.Lin

-- The same on arm64, with its ELF loader model, machine model, cost model and frame model.
#guard programs.all fun (_, p) => agreesOn arm64Linux oracle0 p 20000
#guard programs.all fun (_, p) => agreesOn arm64Linux histOracle p 20000

#guard !agreesOn { arm64Linux with costModel := costModel0 } oracle0 Examples.sum 20000

#guard (runCompiledOn arm64Linux oracle0 Examples.exit42 1000).map (·.1) = some [⟨"exit", [42], [], 0, []⟩]
#guard (runCompiledOn arm64Linux oracle0 Examples.sum 20000).map (·.1) = some [⟨"exit", [45], [], 0, []⟩]
#guard (runCompiledOn arm64Linux histOracle Examples.ticks 20000).map (fun r => r.1.length) = some 5

#guard agreesOn arm64Linux oracle0 narrowProg 20000

example : CompileSound.Statement compile arm64Linux := compile_sound_arm64

-- The arm64 ledger names the arm64 theorem and the arm64 models.
#guard ((ledger "sum" "" Examples.sum 8192 "" arm64Linux).splitOn "Millipede.compile_sound_arm64 (no hypotheses)").length == 2
#guard ((ledger "sum" "" Examples.sum 8192 "" arm64Linux).splitOn "Millipede.A64.linux").length == 3
#guard ((ledger "sum" "" Examples.sum 8192 "" arm64Linux).splitOn "X64").length == 1

end Millipede.Tests.Top
