module

public import Millipede.Top.Modules
public import Millipede.Top.BuildOne
public import Millipede.Top.ModUnit

@[expose] public section

/-!
# `mpc`, the Millipede compiler backend

`lake exe mpc [--no-idops] [--no-copies] [--no-jumps] [--no-branches] [--target T] [--no-opt | --no-opt-<pass> …] <unit> -o <file>`
reads a unit file, which `#mp_emit` writes for a program with a proof of its safety, and compiles
it for the target `T` with the backend. It writes the executable file and the assumption
ledger `<file>.ledger.txt` next to it. The only target is `x64-linux`, the environment variable
`MP_TARGET` gives the default, and any other name is refused. `<unit>` is a
path to a unit file or the name of one in the unit directory, which is `.lake/units` unless the
environment variable `MP_UNITS` names another, and `lake exe mpc --list` lists the units there.
`scripts/check/units.sh` writes the units of the programs of `Examples.registry` to `.lake/units`.

A unit holds the programs that the frontend lowered for the configuration of Core passes it was
made with and for its fallbacks, which are the shorter prefixes of those passes. `MP_OPT`,
`--no-opt` and `--no-opt-<pass>` choose the configuration whose program is compiled, and a
configuration the unit holds no program for is refused. Calls follow the standard C calling
convention. `--no-idops`, `--no-copies`, `--no-jumps` and `--no-branches` each turn off one backend improvement (`Compile.Options`). `compileWith_sound` covers every setting.

`lake exe mpc --module UNIT --sigs DIR -o OBJ` compiles one module unit, which `#mp_emit_modules`
writes, to the module object file `OBJ`, and writes the signatures of its functions to the
signature file next to `OBJ` with the extension `sig`. It reads the signatures of the functions
the module calls from the files `DEP.sig` in `DIR`, one for each unit it calls into, where an
instance's unit `M/N` has its file in the subdirectory `M`. `lake exe mpc --imports UNIT --sigs DIR` writes to the standard output the
signatures that the unit imports, which are all that its compile reads of other modules. `lake exe mpc --link OBJ… -o FILE` links module objects into the ELF file
`FILE` and writes the ledger next to it. It refuses objects compiled for another target or with
other options, and an object compiled against a signature that the module defining the function
no longer exports. The target and the backend options act as for a unit, and the Core passes do
not run on modules.

`lake exe mpc --one UNIT -o FILE` compiles a unit as one module that imports nothing, takes its first
candidate that the module compile accepts, links the module alone and writes the ledger of the
link next to `FILE`; the Core passes run in the frontend, as for `mpc UNIT -o FILE`.

`lake exe mpc --object UNIT -o OBJ` compiles a unit whose program calls C functions to a
relocatable x64 Linux object `OBJ`, whose undefined symbols are those C functions, and writes the
ledger next to it. The system linker links the object with the C code, and no theorem covers what
it makes. The driver prints the object's entry symbol and its stack bound, or says that the object
relies on the system linker's default stack when a C function declares no stack.

`lake exe mpc --build UNIT… -o FILE` compiles the build units that `#mp_emit_mods` writes, in the
order given, each with `Mod.build`'s backend against the signatures of the units before it, and links
them with Millipede's linker into the executable `FILE`. When the units declare C functions it
writes instead a relocatable object for the system linker with `Mod.objectC` and prints its entry
symbol and stack bound. A single argument that names a directory stands for the units its
`modules.txt` lists. The ledger, written next to `FILE`, names the program's theorems. The Core
passes are those the units were written with, and the backend options act as for a unit.
-/

open Millipede

/-- The directory of units that a bare name refers to. -/
def unitDir : IO System.FilePath := do
  return (← IO.getEnv "MP_UNITS").getD ".lake/units"

/-- The help text. -/
def usage : String :=
  "usage: mpc [--no-idops] [--no-copies] [--no-jumps] [--no-branches] [--target T] [--no-opt | --no-opt-<pass> ...] <unit> -o <file>\n       mpc --list\n       mpc [--target T] --module <unit> --sigs <dir> -o <obj>\n       mpc [--target T] --link <obj>... -o <file>\n       mpc --imports <unit> --sigs <dir>\n       mpc --object <unit> -o <obj>\n       mpc [--target T] --one <unit> -o <file>\n       mpc [--target T] --build <unit>... -o <file>\n" ++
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
    IO.eprintln s!"mpc: no unit file {path} (scripts/check/units.sh writes the units of the registry)\n{usage}"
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

/-- Compiles the unit that `u` names for x64 Linux to an object for the system linker at `out`,
with its ledger next to it. -/
def buildObject (u out : String) (o : Compile.Options := {}) : IO UInt32 := do
  let path ← unitPath u
  unless ← path.pathExists do
    IO.eprintln s!"mpc: no unit file {path} (scripts/check/units.sh writes the units of the registry)\n{usage}"
    return 2
  match ← CompUnit.readFile path with
  | .error err => IO.eprintln s!"mpc: {path}: {err}"; return 1
  | .ok cu =>
    match ← cu.emitObject id out o with
    | .error err => IO.eprintln s!"mpc: {err}"; return 1
    | .ok obj =>
      IO.println s!"mpc: wrote {out} ({obj.bytes.size} bytes, x64-linux object, entry {obj.entry}) and {out}.ledger.txt"
      IO.println s!"mpc: stack {objStackText cu.cExts obj.stack}"
      return 0

/-- Compiles the unit `u` names as one module that imports nothing, linked alone, to `out` with its
ledger next to it. The program is the first candidate of the unit's section for the target that
the module compile accepts, the candidates being those that `UnitOf.codeFor` gives. -/
def buildOneModule (target : Option String) (u out : String) (o : Compile.Options := {}) :
    IO UInt32 := do
  let env ← IO.getEnv "MP_TARGET"
  match Target.ofOption (target <|> env) with
  | .error err => IO.eprintln s!"mpc: {err}\n{usage}"; return 2
  | .ok t =>
  let path ← unitPath u
  unless ← path.pathExists do
    IO.eprintln s!"mpc: no unit file {path} (scripts/check/units.sh writes the units of the registry)\n{usage}"
    return 2
  match ← CompUnit.readFile path with
  | .error err => IO.eprintln s!"mpc: {path}: {err}"; return 1
  | .ok cu =>
    if t.wordBits ∉ cu.widths then IO.eprintln s!"mpc: {cu.widthMsg t}"; return 1
    match cu.sec? t.name with
    | none => IO.eprintln s!"mpc: the unit {cu.name} holds no program for the target {t.name}"; return 1
    | some s =>
    let cands := (cu.codeFor s o).cands
    let r := cands.foldl (fun (acc : Except String _) c => match acc with
      | .ok r => .ok r
      | .error _ => c.2.bind fun l => (Mod.buildLowered o t l).map fun (bs, outs) => (c.1, bs, outs))
      (.error s!"the unit {cu.name} holds no program optimised by {o.opt.describe}")
    match r with
    | .error err => IO.eprintln s!"mpc: {err}"; return 1
    | .ok (_, bs, outs) =>
      IO.FS.writeBinFile out ⟨bs.toArray⟩
      IO.setAccessRights out
        { user := { read := true, write := true, execution := true },
          group := { read := true, execution := true },
          other := { read := true, execution := true } }
      IO.FS.writeFile (out ++ ".ledger.txt") (Mod.ledger outs t bs.length)
      IO.println s!"mpc: wrote {out} ({bs.length} bytes, {t.name}, one module) and {out}.ledger.txt (safety: {cu.safeThm})"
      return 0

/-- The target named by the option `target` or by `MP_TARGET`. -/
def targetName (target : Option String) : IO (Option String) := do
  return target <|> (← IO.getEnv "MP_TARGET")

/-- Compiles module `s` for the target named `tn` with the signatures `sigs`. -/
def compileMod (tn : Option String) (o : Compile.Options) (s : Mod.Src) (sigs : String → Option Mod.Sig) :
    Except String Mod.Out :=
  match Target.ofOption tn with
  | .error e => .error e
  | .ok t => match Mod.Tgt.of? t (Mod.options o) with
    | some T => Mod.compile T (Mod.options o) s sigs
    | none => .error s!"no module backend for {t.name}"

/-- Links the modules `ms` for the target named `tn`, giving the file's bytes and its ledger. -/
def linkMods (tn : Option String) (o : Compile.Options) (ms : List Mod.Out) :
    Except String (List UInt8 × String × String) :=
  match Target.ofOption tn with
  | .error e => .error e
  | .ok t => match Mod.Tgt.of? t (Mod.options o) with
    | some T => (Mod.link T ms).map fun bs => (bs, Mod.ledger ms t bs.length, t.name)
    | none => .error s!"no module backend for {t.name}"

/-- Reads a file with the reader `rd`, or the refusal naming the file. -/
def readWith {α : Type} (rd : List UInt8 → Except String α) (path : System.FilePath) :
    IO (Except String α) := do
  unless ← path.pathExists do return .error s!"{path}: no such file"
  return (rd (← IO.FS.readBinFile path).data.toList).mapError (s!"{path}: " ++ ·)

/-- The module unit `u` and the signatures of the modules it imports from, read from the signature
files in `sigs`. -/
def readUnit (u sigs : String) : IO (Except String (Mod.Src × Std.HashMap String Mod.Sig)) := do
  match ← readWith ModuleFile.read u with
  | .error err => return .error err
  | .ok s =>
  let mut tbl : Std.HashMap String Mod.Sig := {}
  for d in s.deps do
    match ← readWith ModuleFile.readSigs (System.FilePath.mk sigs / (d ++ ".sig")) with
    | .error err => return .error err
    | .ok ss => tbl := ss.foldl (fun h sg => h.insert sg.name sg) tbl
  return .ok (s, tbl)

/-- Writes to the standard output the signature file of the signatures that the module unit `u`
imports, which are what its compile reads of other modules, so that a script can tell whether the
module must be compiled again. -/
def printImports (u sigs : String) : IO UInt32 := do
  match ← readUnit u sigs with
  | .error err => IO.eprintln s!"mpc: {err}"; return 1
  | .ok (s, tbl) =>
    match s.imports.mapM (tbl[·]?) with
    | none => IO.eprintln s!"mpc: {u}: a signature it imports is missing"; return 1
    | some ss =>
      (← IO.getStdout).write ⟨(ModuleFile.writeSigs ss).toArray⟩
      return 0

/-- Compiles the module unit `u` against the signature files in `sigs` to the object `out`. -/
def buildModule (target : Option String) (u sigs out : String) (o : Compile.Options) : IO UInt32 := do
  let tn ← targetName target
  match ← readUnit u sigs with
  | .error err => IO.eprintln s!"mpc: {err}"; return 1
  | .ok (s, tbl) =>
  match compileMod tn o s (tbl[·]?) with
  | .error err => IO.eprintln s!"mpc: {err}"; return 1
  | .ok m =>
    IO.FS.writeBinFile out ⟨(ModuleFile.writeOut m).toArray⟩
    IO.FS.writeBinFile ((System.FilePath.mk out).withExtension "sig")
      ⟨(ModuleFile.writeSigs m.exports).toArray⟩
    IO.println s!"mpc: compiled module {s.name} ({m.exports.length} functions) to {out}"
    return 0

/-- Links the module objects `objs` into the ELF file `out`, with its ledger. -/
def linkModules (target : Option String) (objs : List String) (out : String) (o : Compile.Options) :
    IO UInt32 := do
  let tn ← targetName target
  let mut ms : Array Mod.Out := #[]
  for f in objs do
    match ← readWith ModuleFile.readOut f with
    | .error err => IO.eprintln s!"mpc: {err}"; return 1
    | .ok m => ms := ms.push m
  match linkMods tn o ms.toList with
  | .error err => IO.eprintln s!"mpc: {err}"; return 1
  | .ok (bs, ledger, tname) =>
    IO.FS.writeBinFile out ⟨bs.toArray⟩
    IO.setAccessRights out
      { user := { read := true, write := true, execution := true },
        group := { read := true, execution := true },
        other := { read := true, execution := true } }
    IO.FS.writeFile (out ++ ".ledger.txt") ledger
    IO.println s!"mpc: linked {ms.size} modules to {out} ({bs.length} bytes, {tname})"
    return 0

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
  | .ok (.image bs) =>
    IO.FS.writeBinFile out ⟨bs.toArray⟩
    IO.setAccessRights out
      { user := { read := true, write := true, execution := true },
        group := { read := true, execution := true },
        other := { read := true, execution := true } }
    IO.FS.writeFile (out ++ ".ledger.txt") (ModUnit.ledger us.toList outs "executable" bs.length)
    IO.println s!"mpc: built {us.size} modules into {out} ({bs.length} bytes, {t.name}) and {out}.ledger.txt"
    return 0
  | .ok (.object obj) =>
    IO.FS.writeBinFile out obj.bytes
    IO.FS.writeFile (out ++ ".ledger.txt")
      (ModUnit.ledger us.toList outs s!"object, entry {obj.entry}" obj.bytes.size)
    IO.println s!"mpc: built {us.size} modules into {out} ({obj.bytes.size} bytes, x64-linux object, entry {obj.entry}) and {out}.ledger.txt"
    IO.println s!"mpc: stack {objStackText (us.toList.flatMap (·.cImports)).eraseDups obj.stack}"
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
    IO.eprintln s!"mpc: no unit directory {dir} (scripts/check/units.sh writes the units of the registry)"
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
  let build := fun t n out => build t n out o
  match args.filter (fun a => !flags.contains a) with
  | ["--list"] => list
  | ["--module", u, "--sigs", d, "-o", out] => buildModule none u d out o
  | ["--imports", u, "--sigs", d] => printImports u d
  | ["--object", u, "-o", out] => buildObject u out o
  | ["--one", u, "-o", out] => buildOneModule none u out o
  | ["--target", t, "--one", u, "-o", out] => buildOneModule (some t) u out o
  | ["--target", t, "--module", u, "--sigs", d, "-o", out] => buildModule (some t) u d out o
  | "--build" :: rest | "--target" :: _ :: "--build" :: rest =>
    let t := match args.filter (fun a => !flags.contains a) with
      | "--target" :: t :: _ => some t
      | _ => none
    match rest.reverse with
    | out :: "-o" :: us@(_ :: _) => buildUnits t us.reverse out o
    | _ => IO.eprintln usage; return 2
  | "--link" :: rest | "--target" :: _ :: "--link" :: rest =>
    let t := match args.filter (fun a => !flags.contains a) with
      | "--target" :: t :: _ => some t
      | _ => none
    match rest.reverse with
    | out :: "-o" :: objs => linkModules t objs.reverse out o
    | _ => IO.eprintln usage; return 2
  | [name, "-o", out] => build none name out
  | ["-o", out, name] => build none name out
  | ["--target", t, name, "-o", out] => build (some t) name out
  | ["--target", t, "-o", out, name] => build (some t) name out
  | _ =>
    IO.eprintln usage
    return 2
