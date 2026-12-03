module

public import Tests.Sep.Modular
public import Millipede.Link.ModuleReturns
meta import Tests.Sep.Modular
meta import Millipede.Link.ModuleReturns

@[expose] public section

/-!
# Tests for the end of an export's open call

The suite compiles module A of Tests/Sep/C.lean for x64 Linux and takes its function `sum2`, which
reads two words through its reference parameter and stores their sum at offset 16 from its region
base. The function is exported, and its open call reads at entry only the first and the third
argument word, which hold the parameter's pointer and the region base. The open call runs with the
program's data region, here 4096 bytes at the region base. From the pointer at the region base, and
from a pointer 256 bytes into the region such as a caller's lent local, the open run reaches `ret`.
From a pointer 64 bytes below the region it gets stuck at the first load, so
`Part.not_dom_of_stuck` applies and that entry lies outside the export's domain. The runs from
pointers in the region show that the runner reports an end when there is one, and so tells a stuck
run from one that ends.
-/

namespace Millipede.Tests.ModuleReturns

open Millipede Millipede.Comp.X64 Millipede.Tests.Sep.Modular

/-- The module A of Tests/Sep/C.lean. -/
def srcA : Mod.Src :=
  match Compile.lowerAt Sep.C.prog with
  | .ok l => match Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l (Mod.coreDefs Sep.C.prog) with
    | .ok srcs => (srcs.find? (·.name == "Millipede.Tests.Sep.A")).getD default
    | .error _ => default
  | .error _ => default

/-- The x64 target under the default options. -/
def target : Mod.Tgt := Mod.x64Tgt {}

/-- The compiled module A, which imports nothing, as a `Part` whose functions take three argument
words, and the number of `sum2` among its functions. -/
def partA : Option Part := do
  let ps ← (Mod.passes target {} (fun _ => none) 0 (Mod.argWordsAt srcA.words 0) srcA.lin).toOption
  let out ← (Mod.compile target {} srcA fun _ => none).toOption
  pure { o := {}, s := srcA, out, passes := ps, sel := [], ar := fun _ => 3, cg := fun _ => 0 }

/-- The number of `sum2` among the module's functions. -/
def sum2At : Nat := (srcA.fns.findIdx? (·.name == "Millipede.Tests.Sep.A.sum2")).getD 0

/-- The region base of the test entries, which is also the program's data region's address. -/
def base : UInt64 := 0x10000

/-- The size of the program's data region in the test runs. -/
def regionSize : Nat := 4096

/-- A frame with the argument words `vs` in their pinned locations, and zeros elsewhere. -/
def frameOf (k : Nat) (vs : List UInt64) : Flat.Frame := fun x =>
  ((List.range vs.length).find? fun i => k + Compile.x64Args.getD i 0 == x).elim 0 (vs.getD · 0)

/-- How an open run ends within its fuel: at `ret` with nothing suspended or halted, stuck at a
position, or still running. -/
inductive End where
  | ends
  | stuck (pc : Nat)
  | running
deriving DecidableEq, Repr

/-- Runs the open semantics of `V` without imports from `s` for at most `fuel` steps. -/
def runEnd (V : Lin.Prog) (oracle : Oracle) : Nat → Lin.State → End
  | 0, _ => .running
  | n + 1, s =>
    if s.world.halted || (s.stack.isEmpty &&
        (V.funs[s.fn]?.bind fun fn => fn.code[s.pc]?) == some .ret) then .ends
    else match ostep Millipede.X64.costModel base V ([] : List Imp) oracle s with
      | some s' => runEnd V oracle n s'
      | none => .stuck s.pc

/-- The oracle of the test runs, which `sum2` never consults. -/
def oracle : Oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩

/-- How the open call of `sum2` with argument words `vs` ends. -/
def endOf (vs : List UInt64) : Option End := partA.map fun P =>
  runEnd (P.viewM regionSize) oracle 100 (linEntry (P.base + sum2At) (frameOf P.k vs) (fun _ => 0) World.init)

-- `sum2` is exported, and its open call reads the first and the third argument word at entry.
/-- info: some (true, [8, 10], 8) -/
#guard_msgs in
#eval partA.map fun P => match P.passes.p[sum2At]? with
  | some fn => (P.exported sum2At fn, RegAlloc.liveAt P.passes.lv (P.base + sum2At) 0,
      P.k + Compile.x64Args.getD 0 0)
  | none => (false, [], 0)

-- The two words that `sum2` reads lie in the data region from the first two pointers and not from
-- the third.
#guard [base, base + 256].all (fun a => Lin.inDataN base regionSize a 16) &&
  !Lin.inDataN base regionSize (base - 64) 16

-- From a pointer at the region base the open call ends.
#guard endOf [base, 0, base] == some .ends

-- From a pointer inside the region, away from its base, the open call ends too.
#guard endOf [base + 256, 0, base] == some .ends

-- From a pointer below the region it gets stuck at the first load.
#guard endOf [base - 64, 0, base] == some (.stuck 6)

end Millipede.Tests.ModuleReturns
