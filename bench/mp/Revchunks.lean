import Examples.Top.Examples
import Millipede.Meta.EmitUnit

/-! The build unit of the chunk reverser `revProg` of Examples/Top/Examples.lean, which
`scripts/measure/bench.sh` compiles for x64 Linux. -/

#mp_emit_unit Millipede.Examples.revProg ".lake/bench/revchunks-units"
