import Tests.FormatKVSrv
import Millipede.Meta.Emit

/-! The unit file of the key-value server of Tests/FormatKVSrv.lean, which `scripts/measure/bench.sh` compiles for each target. -/

#mp_emit Millipede.Tests.FormatKV.kvsrv ".lake/bench/kvsrv.mpu"
