import Millipede.Top.Driver

/-!
# `mpc`, the Millipede compiler backend

`lake exe mpc [--no-regalloc] [--no-membase] [--no-idops] [--no-copies] [--no-jumps] [--no-branches] [--target T] [--no-opt | --no-opt-<pass> …] <unit> -o <file>`
reads a unit file, which `#mp_emit` writes for a program with a proof of its safety, and compiles
it for the target `T` with the backend. It writes the ELF file, made executable, and the assumption
ledger `<file>.ledger.txt` next to it. The target is `x64-linux` by default or `arm64-linux`, the
environment variable `MP_TARGET` gives the default, and any other name is refused. `<unit>` is a
path to a unit file or the name of one in the unit directory, which is `.lake/units` unless the
environment variable `MP_UNITS` names another, and `lake exe mpc --list` lists the units there.
`scripts/units.sh` writes the units of the programs of `Examples.registry` to `.lake/units`.

A unit holds the programs that the frontend lowered for the configuration of Core passes it was
made with and for its fallbacks, which are the shorter prefixes of those passes. `MP_OPT`,
`--no-opt` and `--no-opt-<pass>` choose the configuration whose program is compiled, and a
configuration the unit holds no program for is refused. `--no-regalloc` turns the validated
register allocation off, and `--no-membase`, `--no-idops`, `--no-copies`, `--no-jumps` and
`--no-branches` each turn off one backend improvement (`Compile.Options`). `compileWith_sound` covers every setting.
-/

open Millipede

/-- The directory of units that a bare name refers to. -/
def unitDir : IO System.FilePath := do
  return (← IO.getEnv "MP_UNITS").getD ".lake/units"

/-- The help text. -/
def usage : String :=
  "usage: mpc [--no-regalloc] [--no-membase] [--no-idops] [--no-copies] [--no-jumps] [--no-branches] [--target T] [--no-opt | --no-opt-<pass> ...] <unit> -o <file>\n       mpc --list\n" ++
    "<unit>: a unit file written by #mp_emit, or the name of one in .lake/units (or $MP_UNITS)\n" ++
    "passes: " ++ ", ".intercalate Opt.names ++ "\n" ++
    "targets: " ++ ", ".intercalate (targets.map (·.name)) ++
    " (default x64-linux, or the environment variable MP_TARGET; any other name is refused)"

/-- The unit file that the argument `u` names: `u` itself when it is a file, and otherwise the
file `u.mpu` of the unit directory. -/
def unitPath (u : String) : IO System.FilePath := do
  if ← System.FilePath.pathExists u then return u
  return (← unitDir) / (u ++ ".mpu")

/-- Compile the unit that `u` names to `out` and write the ledger next to it. -/
def build (target : Option String) (u out : String) (o : Compile.Options := {}) :
    IO UInt32 := do
  let env ← IO.getEnv "MP_TARGET"
  match Target.ofOption (target <|> env) with
  | .error err => IO.eprintln s!"mpc: {err}\n{usage}"; return 2
  | .ok t =>
  let path ← unitPath u
  unless ← path.pathExists do
    IO.eprintln s!"mpc: no unit file {path} (scripts/units.sh writes the units of the registry)\n{usage}"
    return 2
  match ← CompUnit.readFile path with
  | .error err =>
    IO.eprintln s!"mpc: {path}: {err}"
    return 1
  | .ok cu =>
    match ← cu.emit id out t o with
    | .error err =>
      IO.eprintln s!"mpc: {err}"
      return 1
    | .ok size =>
      IO.println s!"mpc: wrote {out} ({size} bytes, {t.name}) and {out}.ledger.txt (safety: {cu.safeThm})"
      return 0

/-- Apply the optimisation flags `--no-opt` and `--no-opt-<pass>` to `o`, and return the other
arguments. -/
def optFlags (o : Opt.Config) : List String → Except String (Opt.Config × List String)
  | [] => .ok (o, [])
  | a :: as =>
    if a == "--no-opt" then optFlags Opt.Config.none as
    else if a.startsWith "--no-opt-" then
      let n := (a.drop 9).toString
      if Opt.names.contains n then optFlags (o.off n) as
      else .error s!"unknown optimisation pass '{n}' (known: {", ".intercalate Opt.names})"
    else (optFlags o as).map fun (o', r) => (o', a :: r)

/-- Lists the units of the unit directory, one line each with the name and the description. -/
def list : IO UInt32 := do
  let dir ← unitDir
  unless ← dir.pathExists do
    IO.eprintln s!"mpc: no unit directory {dir} (scripts/units.sh writes the units of the registry)"
    return 2
  let files := ((← dir.readDir).map (·.path)).filter (·.extension == some "mpu")
  for f in files.qsort (·.toString < ·.toString) do
    match ← CompUnit.readFile f with
    | .ok cu => IO.println s!"{f.fileStem.getD cu.name}\t{cu.desc}"
    | .error err => IO.eprintln s!"mpc: {f}: {err}"
  return 0

def main (args0 : List String) : IO UInt32 := do
  let (opt, args) ← match optFlags (← Opt.Config.fromEnv) args0 with
    | .ok r => pure r
    | .error e => IO.eprintln s!"mpc: {e}"; return 2
  -- `--no-regalloc`, anywhere among the arguments, compiles with register allocation off, and
  -- `--no-membase` with every data access computing its full address (`Options.memBase`),
  -- `--no-idops` with the identity operations selected as operations (`Options.idOps`), and
  -- `--no-copies` with no location shared by values that copies make equal (`Options.copies`),
  -- `--no-jumps` with every jump selected as a jump (`Options.jumps`), and `--no-branches` with
  -- every condition computed into a slot and tested (`Options.branches`).
  let flags := ["--no-regalloc", "--no-membase", "--no-idops", "--no-copies", "--no-jumps",
    "--no-branches"]
  let o : Compile.Options := { regalloc := !args.contains "--no-regalloc",
                               memBase := !args.contains "--no-membase",
                               idOps := !args.contains "--no-idops",
                               copies := !args.contains "--no-copies",
                               jumps := !args.contains "--no-jumps",
                               branches := !args.contains "--no-branches", opt }
  let build := fun t n out => build t n out o
  match args.filter (fun a => !flags.contains a) with
  | ["--list"] => list
  | [name, "-o", out] => build none name out
  | ["-o", out, name] => build none name out
  | ["--target", t, name, "-o", out] => build (some t) name out
  | ["--target", t, "-o", out, name] => build (some t) name out
  | _ =>
    IO.eprintln usage
    return 2
