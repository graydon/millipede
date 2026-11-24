module

public import Tests.SplitSeed
public import Millipede.Top.Examples
public import Millipede.Object.ElfRel.Objects
meta import Tests.SplitSeed
meta import Millipede.Top.Examples
meta import Millipede.Object.ElfRel.Objects

@[expose] public section

/-!
# Files for scripts/split-check.sh

`emit dir` writes, for registered programs, both targets and several splits, the files that the
script runs and links. For program `P` on machine `A` (`x64` or `a64`) and split `S` it writes
the whole program's executable `P-A.whole`, made by `compileWith`, and for the split:

* `P-A-S.mp`, the executable that Millipede's linker makes from the split objects;
* `P-A-S.K.o` for each object `K`, written by `Compile.objects`, and `P-A-S.K.globals`, the
  names that object must export, which are the entry and the names other objects refer to;
* `P-A-S.entry`, the entry symbol, which a system linker must be given, and `P-A-S.same` when
  the split is contiguous, whose executable must then be the whole program's byte for byte.

With `--seeds` it writes the files once per seeded bug of `Tests/SplitSeed.lean` into `dir/SEED/`,
with the bug applied to the objects before they are linked and written, and the `.globals` and
`.whole` files of the program without the bug.
-/

namespace Millipede.Tests.Split.Emit

open Millipede

/-- The programs the script runs, by name. -/
def programs : List String := ["hello", "sum", "ticks", "readcount", "revchunks", "pooltally"]

/-- The splits, with the name of each. -/
def splits : List (String × Split) :=
  [("c2", ⟨2, 1, true⟩), ("c3", ⟨3, 2, true⟩), ("s2", ⟨2, 3, false⟩), ("s3", ⟨3, 4, false⟩),
   ("s3b", ⟨3, 7, false⟩)]

/-- The names object `k` of `objs` must export. -/
def exports (entry : String) (objs : List Obj) (k : Nat) : List String :=
  let refs := (objs.zipIdx.filter (·.2 != k)).flatMap (·.1.externs)
  match objs[k]? with
  | some o => (o.symbols.map (·.name)).filter fun n => n == entry || refs.contains n
  | none => []

def writeExe (path : System.FilePath) (b : ByteArray) : IO Unit := do
  IO.FS.writeBinFile path b
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }

/-- Writes the files of program `name` on target `t` into `dir`, with the seeded bug `bug` when
`seeded`. -/
def emitProg (dir : System.FilePath) (seeded : Bool) (bug : List Obj → List Obj) (name : String)
    (t : Target) (a : String) : IO UInt32 := do
  let some e := Examples.registry.find? (·.name == name)
    | IO.println s!"split-emit: no program {name}"; return 1
  let some m := Compile.relMach t | return 1
  match compileWith {} e.prog t with
  | .error err => IO.println s!"split-emit {name}-{a}: {err}"; return 1
  | .ok whole => writeExe (dir / s!"{name}-{a}.whole") whole
  let mut bad : UInt32 := 0
  for (tag, sp) in splits do
    let base := s!"{name}-{a}-{tag}"
    match Compile.splitLink e.prog t {} sp.n sp.grp with
    | .error err => IO.println s!"split-emit {base}: {err}"; bad := bad + 1
    | .ok (objs0, cfg) =>
      let objs := bug objs0
      IO.FS.writeFile (dir / s!"{base}.entry") (cfg.entry ++ "\n")
      if sp.contig then IO.FS.writeFile (dir / s!"{base}.same") ""
      for k in List.range objs0.length do
        IO.FS.writeFile (dir / s!"{base}.{k}.globals")
          (String.join ((exports cfg.entry objs0 k).map (· ++ "\n")))
      -- the files of `Compile.objects` are the written objects of `splitLink`
      if !seeded then
        match Compile.objects e.prog t {} (some (sp.n, sp.grp)) with
        | .ok files =>
          unless files.map (·.2.data.toList) == objs.map fun o => (ElfRel.write m o).toOption.getD [] do
            IO.println s!"split-emit {base}: Compile.objects differs from the written objects"
            bad := bad + 1
        | .error err => IO.println s!"split-emit {base}: {err}"; bad := bad + 1
      for (o, k) in objs.zipIdx do
        match ElfRel.writeByteArray m o with
        | .ok b => IO.FS.writeBinFile (dir / s!"{base}.{k}.o") b
        | .error err => IO.println s!"split-emit {base}.{k}: {err}"; bad := bad + 1
      match (Link.link cfg objs).bind t.fmt.write with
      | .ok bs => writeExe (dir / s!"{base}.mp") ⟨bs.toArray⟩
      | .error err => IO.println s!"split-emit {base}: link: {err}"
  return bad

/-- Writes every program's files into `dir` with the seeded bug `bug`. -/
def emitAll (dir : System.FilePath) (seeded : Bool) (bug : List Obj → List Obj) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut bad : UInt32 := 0
  for name in programs do
    for (t, a) in [(x64Linux, "x64"), (arm64Linux, "a64")] do
      bad := bad + (← emitProg dir seeded bug name t a)
  return bad

def emit (args : List String) : IO UInt32 := do
  match args with
  | [dir] => emitAll dir false id
  | [dir, "--seeds"] =>
    let mut bad : UInt32 := 0
    for s in seeds do
      bad := bad + (← emitAll (System.FilePath.mk dir / s.name) true s.objs)
    return bad
  | _ => IO.println "usage: emit DIR [--seeds]"; return 2

end Millipede.Tests.Split.Emit
