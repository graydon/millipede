import Tests.FormatKVSrv
import Millipede.Meta.EmitUnit

/-! The build unit of the key-value server of Tests/FormatKVSrv.lean, which
`scripts/measure/bench.sh` compiles for x64 Linux. -/


-- the program as one build unit, which `mpc --build` compiles for x64 Linux
#mp_emit_unit Millipede.Tests.FormatKV.kvsrv ".lake/bench/kvsrv-units"
