module

public import Millipede.Meta.EmitUnit
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# A module that exports functions of six and seven argument words

A call between modules passes at most six argument words in registers, so the module compile
refuses this module, whose export `wide` takes seven. Tests/ModuleExportWide.lean checks the
refusal, and that the module without `wide` compiles.
-/

namespace Millipede.Tests.Sep.Wide

set_option mp.autoSafe false

/-- The sum of its seven parameters. -/
mp def wide (a b c d e f g : UInt64) : UInt64 := a +% b +% c +% d +% e +% f +% g

/-- The sum of its six parameters. -/
mp def narrow (a b c d e f : UInt64) : UInt64 := a +% b +% c +% d +% e +% f
