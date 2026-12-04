import Millipede.Top.Examples
import Millipede.Meta.EmitMods

/-! The build unit of the chunk reverser `revProg` of Millipede/Top/Examples.lean, which
`scripts/measure/bench.sh` compiles for x64 Linux. -/

set_option mp.emit.oneModule true in
#mp_emit_mods Millipede.Examples.revProg ".lake/bench/revchunks-units"
