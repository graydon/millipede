module

public import Tests.SplitSeed
public import Tests.Link
public import Millipede.Top.Examples
public import Millipede.Object.ElfRel.Laws
meta import Tests.SplitSeed
meta import Tests.Link
meta import Millipede.Top.Examples
meta import Millipede.Object.ElfRel.Laws

@[expose] public section

/-!
# Tests for programs split over several objects

Registered programs are compiled for both targets whole and split over two and three objects in
several ways, contiguous and scattered, and the split objects are linked by Millipede's linker.
For each split the suite checks the following:

* the symbol scheme, by `visible`: each object exports exactly the names other objects refer to,
  and the entry function;
* that a contiguous split gives exactly the bytes of the whole program's executable, and a
  scattered one an image with the same segments, whose read-only and read-write segments are the
  whole program's;
* that the image run in the machine model of its target halts with the events of the whole
  program's image, on a fixed input;
* that the objects written as ELF relocatable files and read back link to the same image.

The negative tests give each refusal its message: a global symbol defined twice, a symbol no object
defines, two definitions of the data region, a name defined in two objects of a split, a split
into no objects and a function in no object. The two seeded bugs of `Tests/SplitSeed.lean`, a
cross-object relocation pointed at the wrong symbol and every symbol made global, are each caught
by these checks.
-/

namespace Millipede.Tests.Split

open Millipede

/-- The registered program named `n`. -/
def prog (n : String) : Program :=
  ((Examples.registry.find? (·.name == n)).map (·.prog)).getD Examples.hello

/-- The objects of a split with their linker settings, or of the whole program with `none`. -/
def objsOf (t : Target) (p : Program) : Option Split → Except String (List Obj × Link.Config)
  | none => (Compile.objLink p t).map fun (o, c) => ([o], c)
  | some sp => Compile.splitLink p t {} sp.n sp.grp

/-- The image of the objects, after an optional seeded bug. -/
def imageOf (t : Target) (p : Program) (sp : Option Split) (bug : List Obj → List Obj := id) :
    Option Image := do
  let (objs, cfg) ← (objsOf t p sp).toOption
  (Link.link cfg (bug objs)).toOption

/-- The input that `read` returns, in pieces of at most the capacity. -/
def input : List UInt8 := "split over objects\n".toList.map (·.toNat.toUInt8)

/-- The oracle of a run on `input`. -/
def ω : Oracle :=
  ⟨fun hist c =>
    if c.sym = "read" then
      let used := (hist.filter (·.sym = "read")).foldl (fun a e => a + (e.bytesOut.headD []).length) 0
      let bs := (input.drop used).take (c.outCaps.headD 0)
      ⟨UInt64.ofNat bs.length, [bs]⟩
    else if c.sym = "write" then ⟨UInt64.ofNat (c.bytesIn.headD []).length, []⟩
    else ⟨0, []⟩⟩

/-- The events of an image run in the model of its target until it halts, within `fuel` steps. -/
def events (t : Target) (img : Image) (fuel : Nat) : Option (List Event) :=
  if t.name = x64Linux.name then
    match (Asm.msem X64.isa X64.linux).run ω (img.init X64.linux, 0) fuel with
    | some s => if s.1.world.halted then some s.1.world.events else none
    | none => none
  else
    match (Asm.msem A64.isa A64.linux).run ω (img.init A64.linux, 0) fuel with
    | some s => if s.1.world.halted then some s.1.world.events else none
    | none => none

/-- The splits the suite checks. -/
def splits : List Split :=
  [⟨2, 1, true⟩, ⟨3, 2, true⟩, ⟨2, 3, false⟩, ⟨3, 4, false⟩, ⟨3, 5, false⟩]

/-- The programs and the fuel within which they halt. -/
def progs : List (String × Nat) :=
  [("hello", 2000), ("sum", 20000), ("ticks", 40000), ("readcount", 40000), ("revchunks", 200000)]

def targets : List Target := [x64Linux, arm64Linux]

/-- Reading back the written objects and linking them gives the same image. -/
def readBack (t : Target) (objs : List Obj) (cfg : Link.Config) : Bool :=
  match Compile.relMach t with
  | none => false
  | some m =>
    match objs.mapM (ElfRel.write m), Link.link cfg objs with
    | .ok files, .ok img => match files.mapM (ElfRel.read m) with
      | some objs' => match Link.link cfg objs' with
        | .ok img' => img' == img
        | .error _ => false
      | none => false
    | _, _ => false

/-- The checks of one split: the symbol scheme, the bytes against the whole program, the model
run and the read-back. With a seeded bug the objects are changed before they are linked. -/
def check (t : Target) (name : String) (fuel : Nat) (sp : Split)
    (bug : List Obj → List Obj := id) : Bool :=
  let p := prog name
  match objsOf t p (some sp), imageOf t p none, compileWith {} p t with
  | .ok (objs, cfg), some whole, .ok wholeBytes =>
    let objs := bug objs
    match Link.link cfg objs with
    | .ok img =>
      visible cfg.entry objs &&
      (!sp.contig || ((t.fmt.write img).toOption.map (·.toArray) == some wholeBytes.data)) &&
      img.segments.map (fun s => (s.vaddr, s.memSize, s.perm)) ==
        whole.segments.map (fun s => (s.vaddr, s.memSize, s.perm)) &&
      img.segments.drop 1 == whole.segments.drop 1 &&
      (events t img fuel).isSome && events t img fuel == events t whole fuel &&
      readBack t objs cfg
    | .error _ => false
  | _, _, _ => false

/-- Every program, target and split passes `check`. -/
def allPass (bug : List Obj → List Obj := id) : List (String × String × Nat) :=
  targets.flatMap fun t => progs.flatMap fun (name, fuel) => (splits.filter fun sp =>
    !check t name fuel sp bug).map fun sp => (t.name, name, sp.seed)

#guard allPass == []

-- The splits are not all the same: the scattered ones move functions.
#guard (imageOf x64Linux (prog "revchunks") (some ⟨2, 3, false⟩)).map (·.segments.head?) !=
  (imageOf x64Linux (prog "revchunks") none).map (·.segments.head?)

-- Each seeded bug is caught on `revchunks` by some target and split.
#guard seeds.all fun s => targets.any fun t => splits.any fun sp =>
  !check t "revchunks" 200000 sp s.objs

/-! ## Refusals -/

/-- The error message of a link, or the empty string if it is accepted. -/
def linkErr (cfg : Link.Config) (objs : List Obj) : String :=
  match Link.link cfg objs with
  | .ok _ => ""
  | .error e => e

/-- The objects and settings of `revchunks` split in two, for x64. -/
def rc2 : List Obj × Link.Config :=
  (objsOf x64Linux (prog "revchunks") (some ⟨2, 3, false⟩)).toOption.getD ([], default)

#guard rc2.1.length == 2
-- The data region is defined by the last object and referenced, undefined, by the other.
#guard rc2.1.map (fun o => defines o Sel.memSym) == [false, true]
#guard rc2.1.map (fun o => o.externs.contains Sel.memSym) == [true, false]
-- Two copies of the objects define every global symbol twice.
#guard linkErr rc2.2 (rc2.1 ++ rc2.1) == "link: duplicate global symbol"
-- Without the object that defines it, the data region is undefined.
#guard linkErr rc2.2 (rc2.1.take 1) == "link: unresolved symbol or malformed relocation"

/-- A program with no functions and a data region named `mp_mem`. -/
def memProg : Asm.Prog X64.arch := { funs := [], data := [], main := 0, bss := [(Sel.memSym, 16)] }

/-- An object that defines only a data region named `mp_mem`, global. -/
def memObj : Obj := ((Asm.assembleObj X64.asm [Sel.memSym] memProg).toOption).getD default

-- A second definition of the data region is refused.
#guard linkErr rc2.2 (rc2.1 ++ [memObj]) == "link: duplicate global symbol"

/-- The selected x64 program of `hello`. -/
def helloAsm : Asm.Prog X64.arch :=
  match Compile.selOf (x64Backend {}) (prog "hello") with
  | .ok (A, _) => A
  | .error _ => { funs := [], data := [], main := 0 }

/-- The error message of a split, or the empty string if it is accepted. -/
def splitErr (A : Asm.Prog X64.arch) (n : Nat) (grp : Nat → Nat) : String :=
  match Asm.assembleSplit X64.asm A n grp with
  | .ok _ => ""
  | .error e => e

#guard splitErr helloAsm 2 (fun _ => 0) == ""
#guard splitErr helloAsm 0 (fun _ => 0) == "assemble: no objects, or a function in no object"
#guard splitErr helloAsm 2 (fun _ => 2) == "assemble: no objects, or a function in no object"
-- A function named like the data region is a name defined by two objects.
#guard splitErr { helloAsm with funs := helloAsm.funs.map ({ · with name := Sel.memSym }) }
  2 (fun _ => 0) == "assemble: a name defined by two objects"
-- In one object the same names are a duplicate symbol.
#guard (match Asm.assemble X64.asm { helloAsm with
    funs := helloAsm.funs.map ({ · with name := Sel.memSym }) } with
  | .ok _ => "" | .error e => e) == "assemble: duplicate symbol"

/-! ## The whole program's object -/

-- The object of a whole program has one global symbol, its entry function, and no undefined
-- name, so linking it alone is linking the whole program.
#guard targets.all fun t => match objsOf t (prog "revchunks") none with
  | .ok ([o], cfg) => (o.symbols.filter (·.global)).map (·.name) == [cfg.entry] && o.externs == []
  | _ => false

end Millipede.Tests.Split
