module

public import Millipede.Opt.Config

@[expose] public section

/-!
# The driver's optimisation switches

`mpc` reads the Core passes to run from the environment variable `MP_OPT`.
-/

namespace Millipede

/-- The optimisation switches of a driver run, read from the environment variable `MP_OPT`, which
is `all`, `none`, `name,…` or `-name,…`. When it is absent every pass is on, and an unknown pass
name is an error. -/
def Opt.Config.fromEnv : IO Opt.Config := do
  match ← IO.getEnv "MP_OPT" with
  | .none => return Opt.Config.all
  | .some s => match Opt.Config.parse s with
    | .ok o => return o
    | .error e => throw (IO.userError e)

end Millipede
