module

public import Millipede.Meta.Emit
public import Millipede.Link.LinkShape
public import Tests.Sep.Modular
meta import Millipede.Meta.Emit
meta import Millipede.Link.LinkShape
meta import Tests.Sep.Modular

@[expose] public section

/-!
# A call of a word function across modules, and the evidence the link theorems take

Module `Millipede.Tests.Sep.Cross.A` exports `f`, a function of one word, and the program's step
in module `Millipede.Tests.Sep.Cross` calls it, with the inliner kept off `f` so that the call stays
a call between modules. The program splits into the two modules, each compiles, and the modules
link into an image that the ELF writer writes.

The rest of the file evaluates, on each compiled module, the data behind the fields of
`Part.Compiled`, which every link theorem takes as a hypothesis. A module's `Part` is rebuilt from
its compile: the passes are those that `Mod.compile` runs, the selection is that of
`Part.Selected`, and the argument words of function `j` are its words past the fixed ones. The
check `liveOk` decides the field `live` of that part, and `arOk` decides the field `ar`.
-/

namespace Millipede.Tests.Sep.Cross.A

/-- A word mixed with a constant, the function the program calls from another module. -/
mp def f (x : UInt64) : UInt64 := x *% 3 +% 1

end Millipede.Tests.Sep.Cross.A

namespace Millipede.Tests.Sep.Cross

open Millipede Millipede.Tests.Sep

/-- The root starts at 0. -/
mp def xInit : UInt64 := 0

/-- Mixes the root with `A.f`, a call into the other module. -/
mp def xStep (r : &mut UInt64) : Unit := do
  r := A.f r

mp program prog (root : UInt64) init xInit step xStep

/-- The default options with every function that another module calls kept from the inliner. -/
def opts : Compile.Options :=
  { opt := { noInline := Opt.noInlineOf prog Modular.modOfName "top" fun _ => false } }

/-- The program's modules. -/
def srcs : Except String (List Mod.Src) := Mod.driverSplit opts Modular.modOfName "top" [] prog x64Linux

/-- The compiled modules. -/
def outs : Except String (List Mod.Out) := do Mod.compileAll (Mod.x64Tgt opts) opts (← srcs)

-- The split, the compile, the link and the write succeed. The split gives three modules, `A`, the
-- step's module, which imports `f` from `A`, and the entry function's module `top`.
/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval [srcs.toBool, outs.toBool, (do Mod.linkImage (Mod.x64Tgt opts) (← outs)).toBool,
  (do Mod.link (Mod.x64Tgt opts) (← outs)).toBool,
  (outs.map fun os => os.map (·.name) == ["Millipede.Tests.Sep.Cross.A", "Millipede.Tests.Sep.Cross", "top"] &&
    os.any (·.imports.any (·.name == "Millipede.Tests.Sep.Cross.A.f"))).toOption == some true]

open Millipede.Comp.X64 Millipede.Mod

/-- The part of compiled module `s` with output `out`: the passes `Mod.compile` ran, the selection
of those passes, `ar j` the argument words of function `j` past the fixed ones, and no constant. -/
def partOf (s : Mod.Src) (out : Mod.Out) : Except String Part := do
  let ps ← Mod.passes (x64Tgt opts) opts (out.imports.toArray[·]?) out.imports.length
    (argWordsAt s.words out.imports.length) s.lin
  let sel ← (ps.p.zipIdx out.imports.length).mapM fun x =>
    Sel.selFn (selOf (x64Tgt opts) out ps) (viewP out ps) x.2 x.1
  pure { o := opts, s, out, passes := ps, sel, ar := fun j => s.words.getD j 0 - Flat.FR,
         cg := fun _ => 0 }

/-- The parts of the compiled modules. -/
def parts : Except String (List Part) := do
  let ss ← srcs
  let os ← outs
  (ss.zip os).mapM fun (s, out) => partOf s out

/-- The pinned location of argument word `i` of a part. -/
def pin (P : Part) (i : Nat) : Nat := P.k + Compile.x64Args.getD i 0

/-- The field `live` of `Part.Compiled`, decided: every location live at the entry of each own
function `j` is the pinned location of an argument word below `P.ar j`. Functions past the last
have no live sets, so the field holds of them. -/
def liveOk (P : Part) : Bool :=
  (List.range P.passes.p.length).all fun j =>
    (RegAlloc.liveAt P.passes.lv (P.base + j) 0).all fun x =>
      (List.range (P.ar j)).any fun i => x == pin P i

/-- The field `ar` of `Part.Compiled`, decided: each exported function has one to six argument
words. -/
def arOk (P : Part) : Bool :=
  P.passes.p.zipIdx.all fun (fn, j) => !P.exported j fn || (0 < P.ar j && P.ar j ≤ 6)

/-- Each function of a part: its name, whether it is exported, `ar`, the locations live at its
entry and the pinned locations of its argument words. -/
def rows (P : Part) : List (String × Bool × Nat × List Nat × List Nat) :=
  P.passes.p.zipIdx.map fun (fn, j) =>
    (fn.name, P.exported j fn, P.ar j, RegAlloc.liveAt P.passes.lv (P.base + j) 0,
      (List.range (P.ar j)).map (pin P))

-- Each function's row and the checks `liveOk` and `arOk` of each module. `f` and `xStep` are
-- exported with one argument word, whose pinned location, `rdi`'s, is the only location live at
-- their entry, and the entry function `mp_main` has none and is not exported. Both fields hold of
-- every module.
/-- info: Except.ok [("Millipede.Tests.Sep.Cross.A", [("Millipede.Tests.Sep.Cross.A.f", true, 1, [9], [9])], true, true),
 ("Millipede.Tests.Sep.Cross", [("Millipede.Tests.Sep.Cross.xStep", true, 1, [9], [9])], true, true),
 ("top", [("mp_main", false, 0, [], [])], true, true)] -/
#guard_msgs in
#eval parts.map fun ps => ps.map fun P => (P.s.name, rows P, liveOk P, arOk P)

-- The checks have teeth: with no argument words `liveOk` fails on `f`'s module, and with seven
-- `arOk` fails on it.
#guard (parts.map fun ps => ps.map fun P =>
  (liveOk { P with ar := fun _ => 0 }, arOk { P with ar := fun _ => 7 })) ==
  .ok [(false, false), (false, false), (true, true)]

end Millipede.Tests.Sep.Cross
