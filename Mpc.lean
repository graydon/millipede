module

public import Millipede.Top.Modules
public import Millipede.Top.BuildOne
public import Millipede.Top.ModUnit

@[expose] public section

/-!
# `mpc`, the Millipede compiler backend

`lake exe mpc [--target T] --build UNIT… -o FILE` compiles the build units that `#mp_emit_mods`
writes, in the order given, each with `Mod.build`'s backend against the signatures of the units
before it, and links them with Millipede's linker into the executable `FILE`. When the units
declare C functions it writes instead a relocatable object for the system linker with
`Mod.objectC` and prints its entry symbol and stack bound. A single argument that names a directory
stands for the units its `modules.txt` lists. The ledger, written next to `FILE`, names the
program's theorems. The Core passes are those the units were written with.

`lake exe mpc --module UNIT --sigs DIR -o OBJ` compiles one module unit, which `#mp_emit_modules`
writes, to the module object file `OBJ`, and writes the signatures of its functions to the
signature file next to `OBJ` with the extension `sig`. It reads the signatures of the functions
the module calls from the files `DEP.sig` in `DIR`, one for each unit it calls into, where an
instance's unit `M/N` has its file in the subdirectory `M`. `lake exe mpc --imports UNIT --sigs DIR`
writes to the standard output the signatures that the unit imports, which are all that its compile
reads of other modules. `lake exe mpc --link OBJ… -o FILE` links module objects into the ELF file
`FILE` and writes the ledger next to it. It refuses objects compiled for another target or with
other options, and an object compiled against a signature that the module defining the function
no longer exports.

The target is `x64-linux` by default, the environment variable `MP_TARGET` names another, and an
unknown name is refused. Calls follow the standard C calling convention. `--no-idops`,
`--no-copies`, `--no-jumps` and `--no-branches` each turn off one backend improvement
(`Compile.Options`).
-/

open Millipede

/-- The help text. -/
def usage : String :=
  "usage: mpc [--no-idops] [--no-copies] [--no-jumps] [--no-branches] [--target T] --build <unit>... -o <file>\n       mpc [--target T] --module <unit> --sigs <dir> -o <obj>\n       mpc [--target T] --link <obj>... -o <file>\n       mpc --imports <unit> --sigs <dir>\n" ++
    "targets: " ++ ", ".intercalate (targets.map (·.name)) ++
    " (default x64-linux, or the environment variable MP_TARGET; any other name is refused)"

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
  | ["--module", u, "--sigs", d, "-o", out] => buildModule none u d out o
  | ["--imports", u, "--sigs", d] => printImports u d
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
  | _ =>
    IO.eprintln usage
    return 2
