module

public import Millipede.Top.Split
public import Tests.Rand
meta import Millipede.Top.Split
meta import Tests.Rand

@[expose] public section

/-!
# Splits from a seed, and seeded linker bugs

`Split` names a way to split a program's functions over objects: `n` objects, and either the
functions in order cut into runs, which keeps each object's functions contiguous, or each function
put in a pseudo-random object. `Split.grp` gives the object of each function, and `Split.parse`
reads the form `n:seed` for the scattered split and `n:cseed` for the contiguous one, which the
test drivers take from the environment variable `MP_SPLIT`.

`visible objs` checks the symbol scheme of a split: each object's global symbols are exactly the
names it defines that another object's relocations refer to, together with the entry function.
The two seeded bugs `wrongsym` and `leak` break the objects of a split in the ways a linker or an
assembler could: `wrongsym` points the first relocation against another object's symbol at a
different global symbol, and `leak` makes every symbol global. The test suites must catch both.
-/

namespace Millipede.Tests.Split

open Millipede

/-- A split into `n` objects from `seed`, contiguous runs or scattered. -/
structure Split where
  n : Nat
  seed : Nat
  contig : Bool
deriving Repr

/-- The pseudo-random words of a seed. -/
def words (seed : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let (s, w) := splitmix (UInt64.ofNat seed)
    w.toNat :: words s.toNat k

/-- The object of function `i`. A contiguous split cuts the functions into runs of one to three
functions, the last run taking the rest; a scattered split puts each function in an object chosen
by the seed. -/
def Split.grp (sp : Split) (i : Nat) : Nat :=
  if sp.contig then
    let cuts := (words sp.seed (sp.n - 1)).map (1 + · % 3)
    let ends := cuts.foldl (fun acc c => acc ++ [acc.getLast?.getD 0 + c]) []
    (ends.filter (· ≤ i)).length
  else
    (splitmix (UInt64.ofNat (sp.seed * 1000003 + i))).2.toNat % sp.n

/-- Reads `n:seed` or `n:cseed`. -/
def Split.parse (s : String) : Option Split :=
  match s.splitOn ":" with
  | [n, sd] =>
    let contig := sd.startsWith "c"
    let sd := if contig then (sd.drop 1).toString else sd
    match n.toNat?, sd.toNat? with
    | some n, some seed => if 0 < n then some ⟨n, seed, contig⟩ else none
    | _, _ => none
  | _ => none

/-- The split that `MP_SPLIT` names, if it is set. -/
def Split.fromEnv : IO (Option Split) := do
  match ← IO.getEnv "MP_SPLIT" with
  | none => return none
  | some s => match Split.parse s with
    | some sp => return some sp
    | none => throw (IO.userError s!"MP_SPLIT: cannot read '{s}' (n:seed or n:cseed)")

/-- The compiler with options `o` and split `sp`. -/
def compileSp (o : Compile.Options) (sp : Split) (p : Program) (t : Target) :
    Except String ByteArray :=
  compileSplit o sp.n sp.grp p t

/-- Whether `o` defines a symbol named `x`. -/
def defines (o : Obj) (x : String) : Bool := o.symbols.any (·.name == x)

/-- The symbol scheme of a split: every object's global symbols are exactly the names it defines
that another object refers to, together with the entry symbol, and every other symbol is local. -/
def visible (entry : String) (objs : List Obj) : Bool :=
  let refs := objs.flatMap Obj.externs
  objs.all fun o => o.symbols.all fun s =>
    s.global == (s.name == entry || refs.contains s.name)

/-- A seeded bug of the linker or the assembler, as a change to the objects of a split. -/
structure Seed where
  name : String
  objs : List Obj → List Obj

/-- The global symbols of the objects other than object `j`. -/
def otherGlobals (objs : List Obj) (j : Nat) : List String :=
  ((objs.zipIdx.filter (·.2 != j)).map (·.1)).flatMap fun o =>
    (o.symbols.filter (·.global)).map (·.name)

/-- The relocations of `o` against a name another object defines point at another global name of
the other objects, in the first object that has such a relocation. -/
def retarget (objs : List Obj) : Nat → List Obj → List Obj
  | _, [] => []
  | j, o :: os =>
    let gs := otherGlobals objs j
    match o.relocs.find? (fun r => !defines o r.sym && gs.contains r.sym) with
    | some r =>
      match gs.find? (· != r.sym) with
      | some g =>
        { o with relocs := o.relocs.map fun r' => if r' == r then { r' with sym := g } else r' } :: os
      | none => o :: retarget objs (j + 1) os
    | none => o :: retarget objs (j + 1) os

def seeds : List Seed :=
  [ { name := "wrongsym", objs := fun objs => retarget objs 0 objs },
    { name := "leak", objs := fun objs =>
        objs.map fun o => { o with symbols := o.symbols.map ({ · with global := true }) } } ]

end Millipede.Tests.Split
