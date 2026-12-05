module

public import Tests.BuildSound
public import Millipede.Top.Requests
public import Millipede.Top.Tally
public import Tests.Tutorial
public import Tests.Generic
public import Tests.MachineEcho
public import Tests.FormatPtSrv
public import Tests.KVRefine
meta import Tests.BuildSound
meta import Millipede.Top.Requests
meta import Millipede.Top.Tally
meta import Tests.Tutorial
meta import Tests.Generic
meta import Tests.MachineEcho
meta import Tests.FormatPtSrv
meta import Tests.KVRefine

@[expose] public section

/-!
# The per-program corollaries apply

Each program whose soundness corollary is stated over its bytes built as one module by
`Mod.buildOne` does build, so the hypothesis of the corollary is met.
-/

namespace Millipede.Tests.BuildSoundUses

open Millipede Millipede.Examples

-- Each program builds as one module, so the hypotheses of the corollaries are met.
#guard (Mod.buildOne {} hello x64Linux).toBool
#guard (Mod.buildOne {} exit42 x64Linux).toBool
#guard (Mod.buildOne {} revProg x64Linux).toBool
#guard (Mod.buildOne {} ReqsPool.prog x64Linux).toBool
#guard (Mod.buildOne {} ReqsBump.prog x64Linux).toBool
#guard (Mod.buildOne {} PoolTally.prog x64Linux).toBool
#guard (Mod.buildOne {} Tutorial.brackets x64Linux).toBool
#guard (Mod.buildOne {} Generic.gProg x64Linux).toBool
#guard (Mod.buildOne {} MachineEcho.echo x64Linux).toBool
#guard (Mod.buildOne {} PtSrv.ptsrv x64Linux).toBool
#guard (Mod.buildOne {} FormatKV.kvsrv x64Linux).toBool

end Millipede.Tests.BuildSoundUses
