import Millipede
import Examples.Top.Examples
/-! Writes the executable files of the programs of `Examples.registry`, each built as one module for
x64 and arm64 Linux, to the directory that the environment variable `MP_IMAGES` names,
`.lake/images` by default. `scripts/check/units.sh` runs this file. -/
#eval show IO Unit from do
  Millipede.Examples.writeImages ((← IO.getEnv "MP_IMAGES").getD ".lake/images")
