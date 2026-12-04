module

public import Tests.Hoist
public import Tests.Differential.Main
meta import Tests.Hoist
meta import Tests.Differential.Main
-- `mp program gProg` walks the bodies of the functions it calls.
import all Tests.Differential.ShareFuncs
import all Tests.Differential.GenericFuncs

@[expose] public section

/-!
# Tests of the table lowering

`Flat.lowerTab T p` lowers each named function of the table `T` once per key of its call sites,
and `Flat.lowerTab_eq` proves it equal to `hoist` of `lower` when the program's call sites agree
with the table. This suite checks four things.

The doubling family `e0, …, e24`, in which `e(i+1)` calls `e i` twice, reaches its callee 2^24
times. Lowered inline and hoisted it would take hours, and its frontend and backend together run
here within a minute, because `mp program` gives the program a library of its 26 named functions.
Built as one module over the same library by `Mod.buildLib`, it also builds within a minute.

For every program of the registry and every function of the differential suite, the table path
gives the same table program as the inline path. A registry program made by `mp program` uses the
table of its library, and the others use the table of the first call site of each name.

A table whose function of a name differs from a call site's body breaks the equality. The
hand-built program `clashProg` calls two bodies under one name, so it has no proof of
`Program.Coh` for the table of its first body, and the table path then lowers it wrongly. A
program made by `mp program` whose generic callee has two instances under one name gets no library
and is lowered at each call site, which Tests/LibClash.lean checks.

With the Core passes on, the frontend applies each pass to every function of the table once and
lowers the optimised program from the table of optimised bodies. The doubling family compiles with
every pass and every fallback candidate within a minute. The frontend's candidates equal the
inline path's on the registry and on `wProg`, whose wrapper `wWrap` is inlined so that `wBig` is
called inside an inlined body, and the optimised `wProg` stays in a table. Right after `inline`,
`wProg` calls `wBig` with its body after `inline` at one site and with that body folded at the
inlined ones, and the table path, which lowers one body per name, then gives a wrong program. The
frontend therefore waits for `fold` before it lowers through a table, and the equality catches a
frontend that does not.

A callee with reference parameters is lowered once, because the calling convention of a
reference parameter follows from the callee alone. `sPassShr` of the differential suite passes
`passShr` a slice of an array at one site and a slice parameter at another, and the table holds one
function for `passShr`, which stands for the inline program by the check of Tests/Hoist.lean. A
lowering whose callee depends on the kind of each argument gives two functions there.
-/

namespace Millipede.Tests.LowerTab

open Millipede Millipede.Tests.Differential Millipede.Tests.Hoist

/-! ## The doubling family at depth 24 -/

mp def e0 (x : UInt64) : UInt64 := x +% 1
mp def e1 (x : UInt64) : UInt64 := e0 x +% e0 (x +% 3)
mp def e2 (x : UInt64) : UInt64 := e1 x +% e1 (x +% 3)
mp def e3 (x : UInt64) : UInt64 := e2 x +% e2 (x +% 3)
mp def e4 (x : UInt64) : UInt64 := e3 x +% e3 (x +% 3)
mp def e5 (x : UInt64) : UInt64 := e4 x +% e4 (x +% 3)
mp def e6 (x : UInt64) : UInt64 := e5 x +% e5 (x +% 3)
mp def e7 (x : UInt64) : UInt64 := e6 x +% e6 (x +% 3)
mp def e8 (x : UInt64) : UInt64 := e7 x +% e7 (x +% 3)
mp def e9 (x : UInt64) : UInt64 := e8 x +% e8 (x +% 3)
mp def e10 (x : UInt64) : UInt64 := e9 x +% e9 (x +% 3)
mp def e11 (x : UInt64) : UInt64 := e10 x +% e10 (x +% 3)
mp def e12 (x : UInt64) : UInt64 := e11 x +% e11 (x +% 3)
mp def e13 (x : UInt64) : UInt64 := e12 x +% e12 (x +% 3)
mp def e14 (x : UInt64) : UInt64 := e13 x +% e13 (x +% 3)
mp def e15 (x : UInt64) : UInt64 := e14 x +% e14 (x +% 3)
mp def e16 (x : UInt64) : UInt64 := e15 x +% e15 (x +% 3)
mp def e17 (x : UInt64) : UInt64 := e16 x +% e16 (x +% 3)
mp def e18 (x : UInt64) : UInt64 := e17 x +% e17 (x +% 3)
mp def e19 (x : UInt64) : UInt64 := e18 x +% e18 (x +% 3)
mp def e20 (x : UInt64) : UInt64 := e19 x +% e19 (x +% 3)
mp def e21 (x : UInt64) : UInt64 := e20 x +% e20 (x +% 3)
mp def e22 (x : UInt64) : UInt64 := e21 x +% e21 (x +% 3)
mp def e23 (x : UInt64) : UInt64 := e22 x +% e22 (x +% 3)
mp def e24 (x : UInt64) : UInt64 := e23 x +% e23 (x +% 3)

mp def eInit : UInt64 := 0
mp def eStep (s : &mut UInt64) : Unit := do
  s := e24 s

mp program eProg (root : UInt64) init eInit step eStep

/-- The driver's entry of `eProg`, which carries its library. -/
def eEntry : Entry := mp_entry% "dbl24" "" eProg

-- the library holds `eStep` and `e24, …, e0`
#guard eProg.compLib.T.length = 26
#guard eEntry.lib.isSome

/-- The options without Core passes, which the table path serves. -/
def noOpt : Compile.Options := { opt := Opt.Config.none }

/-- The CPU time in milliseconds that the running thread has used, read from `/proc` in ticks of
10 ms, so that a loaded machine does not lengthen a measurement. -/
def cpuMs : IO Nat := do
  let st ← IO.FS.readFile "/proc/thread-self/stat"
  -- the fields after the parenthesised name; `utime` and `stime` are the 12th and 13th of them
  let rest := (st.splitOn ") ").getLast!.splitOn " "
  let tick (i : Nat) := (rest[i]!).toNat!
  return (tick 11 + tick 12) * 10

/-- Fails unless `act` uses less than `bound` milliseconds of CPU time. -/
def withinCpu (what : String) (bound : Nat) (act : IO Unit) : IO Unit := do
  let t0 ← cpuMs
  act
  let dt := (← cpuMs) - t0
  unless dt < bound do throw (IO.userError s!"{what} took {dt} ms of CPU time")

-- A run that burns more CPU time than its bound is refused.
#eval show IO Unit from do
  let r ← (withinCpu "a busy loop" 50 do
    let mut x : UInt64 := 1
    for i in [0:200000000] do x := x * 6364136223846793005 + i.toUInt64
    if x == 0 then IO.println "") |>.toBaseIO
  match r with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "the CPU-time guard did not fire")

-- The frontend makes the unit and the backend compiles it within a minute of CPU time.
#eval withinCpu "depth 24" 60000 do
  let u := (eEntry.unitOf noOpt [x64Linux]).force
  let size := (UnitFile.write u).length
  match u.compile id noOpt x64Linux with
  | .error e => throw (IO.userError e)
  | .ok (img, _) =>
    unless size < 20000 do throw (IO.userError s!"the unit has {size} bytes")
    unless img.size > 0 do throw (IO.userError "empty image")

-- With every pass and every fallback candidate, the unit is made and compiled within a minute,
-- and the optimised program stays in a table.
#eval withinCpu "depth 24 with the passes" 60000 do
  let u := (eEntry.unitOf {} [x64Linux]).force
  let _ := (UnitFile.write u).length
  match u.compile id {} x64Linux with
  | .error e => throw (IO.userError e)
  | .ok (img, c) =>
    unless c.on == Opt.Config.all.on do throw (IO.userError "a fallback candidate was compiled")
    unless img.size > 0 do throw (IO.userError "empty image")

/-- Fails unless `eProg` builds as one module under options `o`, over the table of its library,
within `bound` milliseconds of CPU time, into a nonempty file of fewer than `size` bytes. The options
the build reads depend on the time read before it, so the compiler cannot move the build, which is
a pure computation, before that read. -/
def buildsWithin (what : String) (o : Compile.Options) (size : Nat) (bound : Nat := 60000) : IO Unit := do
  let t0 ← cpuMs
  let o := if t0 == 0 then { o with fallback := !o.fallback } else o
  match Mod.buildLib o eProg.compLib x64Linux with
  | .error e => throw (IO.userError e)
  | .ok img =>
    unless 0 < img.size && img.size < size do throw (IO.userError s!"the file has {img.size} bytes")
  let dt := (← cpuMs) - t0
  unless dt < bound do throw (IO.userError s!"{what} took {dt} ms of CPU time")

-- A build that takes longer than its bound is refused.
#eval show IO Unit from do
  match ← (buildsWithin "a build within a millisecond" {} 20000 1).toBaseIO with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "the CPU-time guard of the build did not fire")

-- The module path builds the doubling family within a minute of CPU time, without the Core passes
-- and with every pass.
#eval buildsWithin "module depth 24" noOpt 20000
#eval buildsWithin "module depth 24 with the passes" {} 20000

/-- The root module of a program over its library `l`, which holds the first `k` functions of the
library's table and imports function `k` from another module. -/
def rootImporting {p : Program} (l : Compile.Lib p) (k : Nat) : ModSrc :=
  Mod.Plan.src p l { name := "main", own := List.range k, exports := [], imports := [k], isRoot := true }

/-- The module that holds the functions of the library `l` from position `k` on and exports
function `k`. -/
def libExporting {p : Program} (l : Compile.Lib p) (k : Nat) : ModSrc :=
  Mod.Plan.src p l
    { name := "lib", own := (List.range (l.T.length - k)).map (k + ·), exports := [k], imports := [],
      isRoot := false }

/-- Fails unless the module of the functions of `eProg`'s library from position `k` on and the root
module that imports function `k` from there build under options `o` within `bound` milliseconds of
CPU time. As in `buildsWithin`, the options depend on the time read before the builds. -/
def importBuildsWithin (what : String) (o : Compile.Options) (k : Nat) (bound : Nat := 60000) :
    IO Unit := do
  let t0 ← cpuMs
  let o := if t0 == 0 then { o with fallback := !o.fallback } else o
  let libOut ← IO.ofExcept (Mod.build o (libExporting eProg.compLib k) (fun _ => none))
  let rootOut ← IO.ofExcept (Mod.build o (rootImporting eProg.compLib k) (Mod.sigsOf [libOut]))
  unless rootOut.imports.length == 1 do throw (IO.userError "the root module does not import one function")
  let dt := (← cpuMs) - t0
  unless dt < bound do throw (IO.userError s!"{what} took {dt} ms of CPU time")

-- The root module that holds `eStep` and `e24, …, e1` and imports `e0` builds within ten seconds
-- without the Core passes, because the check that it passes no reference to an import reads each
-- function of the library once. Walking every call path instead takes about 40 s.
#eval importBuildsWithin "root module of depth 24 with an import" noOpt 25 10000

/-- Fails unless the checks of the functions from position `k` of `eProg`'s library as a module's
added functions, the names that function `k` as an import calls with reference arguments, and the C
functions of the root module that holds the first `k` functions take less than `bound`
milliseconds of CPU time over the library's table. The position depends on the time read before
the checks, so the compiler cannot move them before that read. -/
def tabChecksWithin (what : String) (k : Nat) (bound : Nat) : IO Unit := do
  let t0 ← cpuMs
  let l := eProg.compLib
  let k := if t0 == 0 then k + 1 else k
  let extras := l.T.drop k
  unless Mod.checkExtrasT l.T extras matches .ok () do throw (IO.userError "the checks refuse the chain")
  unless (Mod.byValueCalleesT l.T (extras.take 1) []).isEmpty do
    throw (IO.userError "the chain calls a function with reference arguments")
  let root : Mod.Plan :=
    { name := "main", own := List.range k, exports := [], imports := [k], isRoot := true }
  unless (Mod.Plan.cImports l root).isEmpty do
    throw (IO.userError "the chain calls a C function")
  let dt := (← cpuMs) - t0
  unless dt < bound do throw (IO.userError s!"{what} took {dt} ms of CPU time")

-- The checks of `e24, …, e0` as the added functions of a library module, the names that the import
-- `e24` calls with reference arguments and the C functions of the root module read each function
-- of the library once, and take a fraction of a second. Walking every call path instead takes
-- minutes.
#eval tabChecksWithin "the checks of depth 24 over the table" 1 2000

/-- Whether the optimiser's state is a program in a table. -/
def isTab {costModel : CostModel} {frameModel : FrameModel} : Opt.OptSt costModel frameModel → Bool
  | .tab _ _ => true
  | _ => false

/-- The optimiser on the closed program of a library, through the library's table. -/
def optLib (o : Opt.Config) {p : Program} (l : Compile.Lib p) : Opt.OptSt x64Linux.costModel x64Linux.frameModel :=
  o.optimizeT x64Linux.costModel x64Linux.frameModel l.lp.closed l.T l.coh l.T_distinct

#guard isTab (optLib Opt.Config.all eProg.compLib)

/-- `inline` alone, the last candidate before the source. -/
def inlOnly : Opt.Config := { on := ["inline"] }

/-- Whether the optimiser's state is a program after `inline` that is lowered through a table. -/
def inlTab {costModel : CostModel} {frameModel : FrameModel} : Opt.OptSt costModel frameModel → Bool
  | .inl ip => ip.tab0.isSome
  | _ => false

-- after `inline` alone the doubling family is lowered through the table of the inlined bodies,
-- since `fold` changes none of them, and it compiles within a minute
#guard inlTab (optLib inlOnly eProg.compLib)
#eval withinCpu "depth 24 with inline alone" 60000 do
  let o : Compile.Options := { opt := inlOnly }
  let u := (eEntry.unitOf o [x64Linux]).force
  match u.compile id o x64Linux with
  | .error e => throw (IO.userError e)
  | .ok (img, _) =>
    unless img.size > 0 do throw (IO.userError "empty image")

-- The module path reads the program after `inline` alone from the table of inlined bodies too.
#eval buildsWithin "module depth 24 with inline alone" { opt := inlOnly } 20000

/-! ## The table path against the inline path -/

/-- The table of the first call site of each name that `e` reaches, after the functions `T`. -/
def collectE (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FnTable
  | _, _, .let_ e₁ e₂ => collectE (collectE T e₁) e₂
  | _, _, .ite _ e₁ e₂ => collectE (collectE T e₁) e₂
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    if (T.get? name).isSome then T else collectE (T ++ [⟨name, ps, r, body⟩]) body
  | _, _, .match_ _ eE eO => collectE (collectE T eE) eO
  | _, _, .extMut _ _ k => collectE T k
  | _, _, .assign _ _ k => collectE T k
  | _, _, .case _ _ eP eQ => collectE (collectE T eP) eQ
  | _, _, .put _ _ _ k => collectE T k
  | _, _, .take (dflt := _) _ _ k => collectE T k
  | _, _, .borrowShr _ body k => collectE (collectE T body) k
  | _, _, .borrowMut _ body k => collectE (collectE T body) k
  | _, _, .callRefB (ps := ps) (os := os) (r := r) name _ body _ k =>
    collectE (if (T.get? name).isSome then T
      else collectE (T ++ [⟨name, ps, .pair r (.tup os), body⟩]) body) k
  | _, _, .loop _ _ _ c body k => collectE (collectE (collectE T c) body) k
  | _, _, _ => T

/-- The table of the first call site of each name of `p`, without the names in `drop`. -/
def collectP (p : Program) (drop : List String := []) : FnTable :=
  (collectE (collectE [] p.init) p.step).filter fun f => !drop.contains f.name

/-- The table path and the inline path give the same table program. -/
def sameTab (T : FnTable) (p : Program) : Bool :=
  Flat.lowerTab T p == (Flat.lower p).map Flat.hoist

/-- The name of the generic definition `gTri`, whose instances `gTri$4` and `gTri$9` the call
sites name. -/
def gTriName : String := (``gTri).toString

#guard Examples.registry.all fun e =>
  sameTab (match e.lib with | some l => l.T | none => collectP e.prog) e.prog
#guard allFuncs.all fun f => sameTab (collectP f.program) f.program
/-- The frontend's candidates for options `o` and target `t` are the inline path's. -/
def sameFront (e : Entry) (o : Compile.Options) (t : Target) : Bool :=
  (e.front o t).cands.map (fun c => (c.1.on, c.2.get)) ==
    (Compile.front o e.prog t).cands.map (fun c => (c.1.on, c.2.get))

#guard Examples.registry.all fun e => sameFront e {} x64Linux

-- the instances `reqspool` and `reqsbump` of a generic `mp program` get their libraries at the entry
#guard ["reqspool", "reqsbump"].all fun n => (Examples.registry.find? (·.name == n)).any (·.lib.isSome)

-- `revchunks` of the registry is an `mp program` and uses its own library
#guard (Examples.registry.find? (·.name == "revchunks")).any (·.lib.isSome)

/-! ## Call sites that disagree with the table -/

/-- Two bodies that differ. -/
def b1 : Exp [] [Ty.u64] Ty.u64 := .prim .add (.cons (.var .here) (.cons (.lit (t := Ty.u64) 1) .nil))
def b2 : Exp [] [Ty.u64] Ty.u64 := .prim .add (.cons (.var .here) (.cons (.lit (t := Ty.u64) 2) .nil))

/-- A step that calls `b1` and then `b2`, both under the name `g`. -/
def clashProg : Program :=
  ⟨Ty.u64, eInit.exp, .let_ (.callB "g" b1 (.cons (.var .here) .nil))
    (.callB "g" b2 (.cons (.var .here) .nil))⟩

/-- The table of the first call site, which holds `b1` under `g`. -/
def clashT : FnTable := [⟨"g", [Ty.u64], Ty.u64, b1⟩]

-- the table path would run `b1` twice
#guard !sameTab clashT clashProg
-- the table without `g` lowers both calls at their sites
#guard sameTab [] clashProg

/-- The call sites of `clashProg` do not agree with `clashT`, so the frontend cannot be given the
table. -/
theorem clash_not_coh : ¬ clashProg.Coh clashT := by
  intro ⟨_, _, h⟩
  have h2 : (⟨"g", [Ty.u64], Ty.u64, b1⟩ : FnDef) = ⟨"g", [Ty.u64], Ty.u64, b2⟩ := h.2
  injection h2 with _ _ _ hb
  have := congrArg (fun b => Flat.lowerM b .none ⟨[], 0, 0⟩) hb
  revert this; decide

mp def gInit : UInt64 := 0
mp def gStep (s : &mut UInt64) : Unit := do
  s := shTop s s

-- the call sites of the two instances of `gTri` carry their instances, so both are in the table
#guard_msgs (info) in
mp program gProg (root : UInt64) init gInit step gStep

#guard ((gProg.compLib.T.map (·.name)).filter (siteBase · == gTriName)).mergeSort =
  [gTriName ++ "$4", gTriName ++ "$9"]
#guard gProg.compLib.T.length = 7
#guard sameTab gProg.compLib.T gProg

/-- A call site's name without its instance, a seeded bug of the elaborator's site names. -/
def dropInst : TermMap := fun e => match e with
  | .callB n b a => .callB (siteBase n) b a
  | .callRefB n req b a k => .callRefB (siteBase n) req b a k
  | e => e

/-- `gProg` with the instances dropped from every site name. -/
def gDropped : Program := ⟨gProg.State, gProg.init.bu dropInst, gProg.step.bu dropInst⟩

-- without the instances, the table of first call sites holds one body of `gTri`, which the table
-- path would run at both instances
#guard ((collectP gDropped).filter (·.name == gTriName)).length = 1
#guard !sameTab (collectP gDropped) gDropped

/-! ## Inlined bodies with call sites -/

-- `wBig` has more nodes than `Opt.INL_NODES` and more slots than its call's arguments and result,
-- so `inline` keeps its calls
mp def wBig (x : UInt64) : UInt64 :=
  let a := if (3 : UInt64) < 4 then x +% 1 else x +% 2
  let b := a *% 3; let c := b / 8
  let d0 := c +% a
  let d1 := d0 *% b
  let d2 := d1 ^^^ x
  let d3 := d2 +% a
  let d4 := d3 *% b
  let d5 := d4 ^^^ x
  let d6 := d5 +% a
  let d7 := d6 *% b
  let d8 := d7 ^^^ x
  let d9 := d8 +% a
  let d10 := d9 *% b
  let d11 := d10 ^^^ x
  let d12 := d11 +% a
  let d13 := d12 *% b
  let d14 := d13 ^^^ x
  let d15 := d14 +% a
  let d16 := d15 *% b
  let d17 := d16 ^^^ x
  let d18 := d17 +% a
  let d19 := d18 *% b
  let d20 := d19 ^^^ x
  let d21 := d20 +% a
  let d22 := d21 *% b
  let d23 := d22 ^^^ x
  let d24 := d23 +% a
  let d25 := d24 *% b
  let d26 := d25 ^^^ x
  let d27 := d26 +% a
  let d28 := d27 *% b
  let d29 := d28 ^^^ x
  let d30 := d29 +% a
  let d31 := d30 *% b
  let d32 := d31 ^^^ x
  let d33 := d32 +% a
  let d34 := d33 *% b
  let d35 := d34 ^^^ x
  let d36 := d35 +% a
  let d37 := d36 *% b
  let d38 := d37 ^^^ x
  let d39 := d38 +% a
  let d40 := d39 *% b
  let d41 := d40 ^^^ x
  let d42 := d41 +% a
  let d43 := d42 *% b
  let d44 := d43 ^^^ x
  let d45 := d44 +% a
  let d46 := d45 *% b
  let d47 := d46 ^^^ x
  let d48 := d47 +% a
  let d49 := d48 *% b
  let d50 := d49 ^^^ x
  let d51 := d50 +% a
  let d52 := d51 *% b
  let d53 := d52 ^^^ x
  let d54 := d53 +% a
  let d55 := d54 *% b
  let d56 := d55 ^^^ x
  let d57 := d56 +% a
  let d58 := d57 *% b
  let d59 := d58 ^^^ x
  let d60 := d59 +% a
  let d61 := d60 *% b
  let d62 := d61 ^^^ x
  let d63 := d62 +% a
  let d64 := d63 *% b
  let d65 := d64 ^^^ x
  let d66 := d65 +% a
  let d67 := d66 *% b
  let d68 := d67 ^^^ x
  let d69 := d68 +% a
  let d70 := d69 *% b
  let d71 := d70 ^^^ x
  let d72 := d71 +% a
  let d73 := d72 *% b
  let d74 := d73 ^^^ x
  let d75 := d74 +% a
  let d76 := d75 *% b
  let d77 := d76 ^^^ x
  let d78 := d77 +% a
  let d79 := d78 *% b
  let d80 := d79 ^^^ x
  let d81 := d80 +% a
  let d82 := d81 *% b
  let d83 := d82 ^^^ x
  let d84 := d83 +% a
  let d85 := d84 *% b
  let d86 := d85 ^^^ x
  let d87 := d86 +% a
  let d88 := d87 *% b
  let d89 := d88 ^^^ x
  let d90 := d89 +% a
  let d91 := d90 *% b
  let d92 := d91 ^^^ x
  let d93 := d92 +% a
  let d94 := d93 *% b
  let d95 := d94 ^^^ x
  let d96 := d95 +% a
  let d97 := d96 *% b
  let d98 := d97 ^^^ x
  let d99 := d98 +% a
  let d100 := d99 *% b
  let d101 := d100 ^^^ x
  let d102 := d101 +% a
  let d103 := d102 *% b
  let d104 := d103 ^^^ x
  let d105 := d104 +% a
  let d106 := d105 *% b
  let d107 := d106 ^^^ x
  let d108 := d107 +% a
  let d109 := d108 *% b
  let d110 := d109 ^^^ x
  let d111 := d110 +% a
  let d112 := d111 *% b
  let d113 := d112 ^^^ x
  let d114 := d113 +% a
  let d115 := d114 *% b
  let d116 := d115 ^^^ x
  let d117 := d116 +% a
  let d118 := d117 *% b
  let d119 := d118 ^^^ x
  let d120 := d119 +% a
  let d121 := d120 *% b
  let d122 := d121 ^^^ x
  let d123 := d122 +% a
  let d124 := d123 *% b
  let d125 := d124 ^^^ x
  let d126 := d125 +% a
  let d127 := d126 *% b
  let d128 := d127 ^^^ x
  let d129 := d128 +% a
  let d130 := d129 *% b
  let d131 := d130 ^^^ x
  let d132 := d131 +% a
  let d133 := d132 *% b
  let d134 := d133 ^^^ x
  let d135 := d134 +% a
  let d136 := d135 *% b
  let d137 := d136 ^^^ x
  let d138 := d137 +% a
  let d139 := d138 *% b
  let d140 := d139 ^^^ x
  d140 +% a +% b
mp def wWrap (x : UInt64) : UInt64 := wBig x
mp def wUse (x : UInt64) : UInt64 := wWrap x +% wWrap (x +% 2)
mp def wCst (x : UInt64) : UInt64 := let k : UInt64 := 16; let d := x % k; d +% wWrap 5
mp def wInit : UInt64 := 0
mp def wStep (s : &mut UInt64) : Unit := do
  s := wUse s +% wCst s +% wBig s

mp program wProg (root : UInt64) init wInit step wStep

/-- The driver's entry of `wProg`. -/
def wEntry : Entry := mp_entry% "wprog" "" wProg

#guard sameFront wEntry {} x64Linux
#guard sameFront wEntry { opt := { on := ["inline"] } } x64Linux
#guard sameFront wEntry { opt := { on := ["inline", "dce"] } } x64Linux

/-- The optimised `wProg`. -/
def wOpt : Program := Opt.Config.all.optimize x64Linux.costModel x64Linux.frameModel wProg

#guard isTab (optLib Opt.Config.all wProg.compLib)
-- `inline` replaced the calls of `wWrap`, so the optimised program calls `wBig` directly
#guard !(collectP wOpt).any (·.name == (``wWrap).toString)

/-- `wProg` after `inline` alone. -/
def wInl : Program := (Opt.inlinePass []).apply x64Linux.costModel x64Linux.frameModel wProg

-- the optimised program is in the table of its call sites, and the program after `inline` alone
-- is not, since two of its call sites carry different bodies of `wBig`
#guard sameTab (collectP wOpt) wOpt
#guard !sameTab (collectP wInl) wInl

/-! ## A callee lowered once whatever its callers pass -/

/-- The program of `sPassShr`, which reaches `passShr` with a slice of an array and with a slice
parameter passed on whole. -/
def passProg : Program := ((allFuncs.find? (·.name == "sPassShr")).map (·.program)).getD clashProg

/-- The callee name of `passShr`. -/
def passName : String := (``passShr).toString

#guard match Flat.lowerTab (collectP passProg) passProg, Flat.lower passProg with
  | .ok tp, .ok fp =>
    -- the two call sites of `passShr` share one function
    (tp.funs.filter (calleeName ·.name == passName)).length == 1 && standsFor tp fp
  | _, _ => false

end Millipede.Tests.LowerTab
