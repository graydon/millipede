module

public import Millipede.Top.Modules
public import Millipede.Top.BuildOne
public import Millipede.Top.ModUnit

@[expose] public section

/-!
# `mpc`, the Millipede compiler backend

`lake exe mpc --build UNIT… -o FILE` compiles the build units that `ModUnit.writeAll` writes,
in the order given, each with `Mod.build`'s backend against the signatures of the units before it,
and links them with Millipede's linker into the executable `FILE`. A single argument that names a
directory stands for the units its `modules.txt` lists. The ledger, written next to `FILE`, names
the program's theorems. The Core passes are those the units were written with.

The target is `x64-linux` by default, the environment variable `MP_TARGET` names another, and any
other target is refused. Calls follow the standard C calling convention. `--no-idops`,
`--no-copies`, `--no-jumps` and `--no-branches` each turn off one backend improvement
(`Compile.Options`).
-/

open Millipede

/-- The help text. -/
def usage : String :=
  "usage: mpc [--no-idops] [--no-copies] [--no-jumps] [--no-branches] [--target T] --build <unit>... -o <file>\n" ++
    "targets: " ++ ", ".intercalate (targets.map (·.name)) ++
    " (default x64-linux, or the environment variable MP_TARGET; any other name is refused)"

/-- The target named by the option `target` or by `MP_TARGET`. -/
def targetName (target : Option String) : IO (Option String) := do
  return target <|> (← IO.getEnv "MP_TARGET")

/-- Reads a file with the reader `rd`, or the refusal naming the file. -/
def readWith {α : Type} (rd : List UInt8 → Except String α) (path : System.FilePath) :
    IO (Except String α) := do
  unless ← path.pathExists do return .error s!"{path}: no such file"
  return (rd (← IO.FS.readBinFile path).data.toList).mapError (s!"{path}: " ++ ·)

/-- The build unit files that the arguments `args` name: the files `modules.txt` lists when the one
argument is a directory, and the arguments themselves otherwise. -/
def unitFiles (args : List String) : IO (List System.FilePath) := do
  match args with
  | [d] =>
    if ← System.FilePath.isDir d then
      let names := (← IO.FS.readFile (System.FilePath.mk d / "modules.txt")).splitOn "\n"
      let kept : List String := names.filter (· ≠ "")
      return kept.map fun (n : String) => (System.FilePath.mk d) / n
    else return [d]
  | _ => return args.map System.FilePath.mk

/-- Compiles the build units `args` in order and links them to `out`, with the ledger next to it. -/
def buildUnits (target : Option String) (args : List String) (out : String) (o : Compile.Options) :
    IO UInt32 := do
  match Target.ofOption (← targetName target) with
  | .error err => IO.eprintln s!"mpc: {err}\n{usage}"; return 2
  | .ok t =>
  unless t.name == x64Linux.name do
    IO.eprintln s!"mpc: no module backend for {t.name}"; return 1
  let mut us : Array ModUnit := #[]
  for f in ← unitFiles args do
    match ← readWith ModUnitFile.read f with
    | .error err => IO.eprintln s!"mpc: {err}"; return 1
    | .ok u => us := us.push u
  match ModUnit.buildAll o us.toList with
  | .error err => IO.eprintln s!"mpc: {err}"; return 1
  | .ok outs =>
  match ModUnit.link o us.toList outs with
  | .error err => IO.eprintln s!"mpc: {err}"; return 1
  | .ok bs =>
    IO.FS.writeBinFile out ⟨bs.toArray⟩
    IO.setAccessRights out
      { user := { read := true, write := true, execution := true },
        group := { read := true, execution := true },
        other := { read := true, execution := true } }
    IO.FS.writeFile (out ++ ".ledger.txt") (ModUnit.ledger us.toList outs "executable" bs.length)
    IO.println s!"mpc: built {us.size} modules into {out} ({bs.length} bytes, {t.name}) and {out}.ledger.txt"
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

def main (args0 : List String) : IO UInt32 := do
  let (opt, args) ← match optFlags (← Opt.Config.fromEnv) args0 with
    | .ok r => pure r
    | .error e => IO.eprintln s!"mpc: {e}"; return 2
  -- `--no-idops`, anywhere among the arguments, compiles with the identity operations selected as
  -- operations (`Options.idOps`), `--no-copies` with no location shared by values that copies make
  -- equal (`Options.copies`), `--no-jumps` with every jump selected as a jump (`Options.jumps`),
  -- and `--no-branches` with every condition computed into a slot and tested (`Options.branches`).
  let flags := ["--no-idops", "--no-copies", "--no-jumps", "--no-branches"]
  let o : Compile.Options := { idOps := !args.contains "--no-idops",
                               copies := !args.contains "--no-copies",
                               jumps := !args.contains "--no-jumps",
                               branches := !args.contains "--no-branches",
                               opt }
  match args.filter (fun a => !flags.contains a) with
  | "--build" :: rest | "--target" :: _ :: "--build" :: rest =>
    let t := match args.filter (fun a => !flags.contains a) with
      | "--target" :: t :: _ => some t
      | _ => none
    match rest.reverse with
    | out :: "-o" :: us@(_ :: _) => buildUnits t us.reverse out o
    | _ => IO.eprintln usage; return 2
  | _ =>
    IO.eprintln usage
    return 2
