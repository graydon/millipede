import Millipede

/-! Writes the unit files of the programs of `Examples.registry` to the directory that the
environment variable `MP_UNITS` names, `.lake/units` by default, where `mpc NAME` reads them.
`scripts/check/units.sh` runs this file. -/

#eval show IO Unit from do
  Millipede.Examples.writeUnits ((← IO.getEnv "MP_UNITS").getD ".lake/units")
