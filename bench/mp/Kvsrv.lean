import Tests.FormatKVSrv
import Millipede.Meta.EmitMods
import Millipede.Meta.Emit

/-! The build unit and the unit file of the key-value server of Tests/FormatKVSrv.lean, which
`scripts/measure/bench.sh` compiles for x64 Linux and for the other targets. -/

#mp_emit Millipede.Tests.FormatKV.kvsrv ".lake/bench/kvsrv.mpu"

-- the program as one build unit, which `mpc --build` compiles for x64 Linux
set_option mp.emit.oneModule true in
#mp_emit_mods Millipede.Tests.FormatKV.kvsrv ".lake/bench/kvsrv-units"
