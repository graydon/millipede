import Tests.Hoist
import Tests.Differential.Main

/-!
# Tests of the table lowering

`Flat.lowerTab T p` lowers each named function of the table `T` once per key of its call sites,
and `Flat.lowerTab_eq` proves it equal to `hoist` of `lower` when the program's call sites agree
with the table. This suite checks four things.

The doubling family `e0, …, e24`, in which `e(i+1)` calls `e i` twice, reaches its callee 2^24
times. Lowered inline and hoisted it would take hours, and its frontend and backend together run
here within a minute, because `mp program` gives the program a table of its 26 named functions.

For every program of the registry and every function of the differential suite, the table path
gives the same table program as the inline path. A registry program made by `mp program` uses its
own table, and the others use the table of the first call site of each name.

A table whose function of a name differs from a call site's body breaks the equality. The
hand-built program `clashProg` calls two bodies under one name, so it has no proof of
`Program.Coh` for the table of its first body, and the table path then lowers it wrongly. A
program made by `mp program` whose generic callee has two instances under one name leaves that
callee out of its table, says so, and lowers it at each call site.

With the Core passes on, the frontend applies each pass to every function of the table once and
lowers the optimised program from the table of optimised bodies. The doubling family compiles with
every pass and every fallback candidate within a minute. The frontend's candidates equal the
inline path's on the registry and on `wProg`, whose wrapper `wWrap` is inlined so that `wBig` is
called inside an inlined body, and the optimised `wProg` stays in a table. Right after `inline`,
`wProg` calls `wBig` with its body after `inline` at one site and with that body folded at the
inlined ones, and the table path, which lowers one body per name, then gives a wrong program. The
frontend therefore waits for `fold` before it lowers through a table, and the equality catches a
frontend that does not.

A memo that keys a callee by its name alone shares a function between call sites whose
arguments differ in kind. `sPassShr` of the differential suite passes `passShr` a slice of an
array at one site and a slice parameter at another, which gives two functions. The seeded bug
redirects every call to the first function of its callee name, as such a memo would, and fails
the check of Tests/Hoist.lean that the table stands for the inline program.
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

/-- The driver's entry of `eProg`, which carries its table. -/
def eEntry : Entry := mp_entry% "dbl24" "" eProg

-- the table holds `eStep` and `e24, …, e0`
#guard eProg.fnTable.length = 26
#guard eEntry.tab.isSome

/-- The options without Core passes, which the table path serves. -/
def noOpt : Compile.Options := { opt := Opt.Config.none }

-- The frontend makes the unit and the backend compiles it within a minute.
#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let u := (eEntry.unitOf noOpt [x64Linux]).force
  let size := (UnitFile.write u).length
  match u.compile id noOpt x64Linux with
  | .error e => throw (IO.userError e)
  | .ok (img, _) =>
    let dt := (← IO.monoMsNow) - t0
    unless dt < 60000 do throw (IO.userError s!"depth 24 took {dt} ms")
    unless size < 20000 do throw (IO.userError s!"the unit has {size} bytes")
    unless img.size > 0 do throw (IO.userError "empty image")

-- With every pass and every fallback candidate, the unit is made and compiled within a minute,
-- and the optimised program stays in a table.
#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let u := (eEntry.unitOf {} [x64Linux]).force
  let _ := (UnitFile.write u).length
  match u.compile id {} x64Linux with
  | .error e => throw (IO.userError e)
  | .ok (img, c) =>
    let dt := (← IO.monoMsNow) - t0
    unless dt < 60000 do throw (IO.userError s!"depth 24 with the passes took {dt} ms")
    unless c.on == Opt.Config.all.on do throw (IO.userError "a fallback candidate was compiled")
    unless img.size > 0 do throw (IO.userError "empty image")

/-- Whether the optimiser's state is a program in a table. -/
def isTab {κ : CostModel} {φ : FrameModel} : Opt.OptSt κ φ → Bool
  | .tab _ _ => true
  | _ => false

#guard isTab (Opt.Config.all.optimizeT x64Linux.κ x64Linux.φ eProg eProg.fnTable eProg.coh)

/-- `inline` alone, the last candidate before the source. -/
def inlOnly : Opt.Config := { on := ["inline"] }

/-- Whether the optimiser's state is a program after `inline` that is lowered through a table. -/
def inlTab {κ : CostModel} {φ : FrameModel} : Opt.OptSt κ φ → Bool
  | .inl ip => ip.tab0.isSome
  | _ => false

-- after `inline` alone the doubling family is lowered through the table of the inlined bodies,
-- since `fold` changes none of them, and it compiles within a minute
#guard inlTab (inlOnly.optimizeT x64Linux.κ x64Linux.φ eProg eProg.fnTable eProg.coh)
#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let o : Compile.Options := { opt := inlOnly }
  let u := (eEntry.unitOf o [x64Linux]).force
  match u.compile id o x64Linux with
  | .error e => throw (IO.userError e)
  | .ok (img, _) =>
    let dt := (← IO.monoMsNow) - t0
    unless dt < 60000 do throw (IO.userError s!"depth 24 with inline alone took {dt} ms")
    unless img.size > 0 do throw (IO.userError "empty image")

/-! ## The table path against the inline path -/

/-- The table of the first call site of each name that `e` reaches, after the functions `T`. -/
def collectE (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → FnTable
  | _, _, .let_ e₁ e₂ => collectE (collectE T e₁) e₂
  | _, _, .ite _ e₁ e₂ => collectE (collectE T e₁) e₂
  | _, _, .call (ps := ps) (r := r) name body _ =>
    if (T.get? name).isSome then T else collectE (T ++ [⟨name, ps, r, body⟩]) body
  | _, _, .match_ _ eE eO => collectE (collectE T eE) eO
  | _, _, .extMut _ _ k => collectE T k
  | _, _, .assign _ _ k => collectE T k
  | _, _, .case _ _ eP eQ => collectE (collectE T eP) eQ
  | _, _, .put _ _ _ k => collectE T k
  | _, _, .take (dflt := _) _ _ k => collectE T k
  | _, _, .borrowShr _ body k => collectE (collectE T body) k
  | _, _, .borrowMut _ body k => collectE (collectE T body) k
  | _, _, .callRef (ps := ps) (os := os) (r := r) name _ body _ k =>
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

/-- The callee name of the two instances of `gTri`, which share it. -/
def gTriName : String := (``gTri).toString

#guard Examples.registry.all fun e =>
  sameTab (match e.tab with | some tb => tb.T | none => collectP e.prog) e.prog
#guard allFuncs.all fun f => sameTab (collectP f.program [gTriName]) f.program
/-- The frontend's candidates for options `o` and target `t` are the inline path's. -/
def sameFront (e : Entry) (o : Compile.Options) (t : Target) : Bool :=
  (e.front o t).cands.map (fun c => (c.1.on, c.2.get)) ==
    (Compile.front o e.prog t).cands.map (fun c => (c.1.on, c.2.get))

#guard Examples.registry.all fun e => sameFront e {} x64Linux && sameFront e {} arm64Linux

-- the instances `reqspool` and `reqsbump` of a generic `mp program` get their tables at the entry
#guard ["reqspool", "reqsbump"].all fun n => (Examples.registry.find? (·.name == n)).any (·.tab.isSome)

-- `revchunks` of the registry is an `mp program` and uses its own table
#guard (Examples.registry.find? (·.name == "revchunks")).any (·.tab.isSome)

/-! ## Call sites that disagree with the table -/

/-- Two bodies that differ. -/
def b1 : Exp [Ty.u64] Ty.u64 := .prim .add (.cons (.var .here) (.cons (.lit (t := Ty.u64) 1) .nil))
def b2 : Exp [Ty.u64] Ty.u64 := .prim .add (.cons (.var .here) (.cons (.lit (t := Ty.u64) 2) .nil))

/-- A step that calls `b1` and then `b2`, both under the name `g`. -/
def clashProg : Program :=
  ⟨Ty.u64, eInit.exp, .let_ (.call "g" b1 (.cons (.var .here) .nil))
    (.call "g" b2 (.cons (.var .here) .nil))⟩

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
  have := congrArg (fun b => Flat.lowerM b .none [] 0 0) hb
  revert this; decide

mp def gInit : UInt64 := 0
mp def gStep (s : &mut UInt64) : Unit := do
  s := shTop s s

-- `gTri` has two instances under one name, so `mp program` leaves it out of the table
/--
info: the functions [Millipede.Tests.Differential.gTri] are generic definitions whose instances share a call site's name, so the frontend lowers them at each call site
-/
#guard_msgs (info) in
mp program gProg (root : UInt64) init gInit step gStep

#guard !(gProg.fnTable.any (·.name == gTriName))
#guard gProg.fnTable.length = 5
#guard sameTab gProg.fnTable gProg

/-! ## Inlined bodies with call sites -/

mp def wBig (x : UInt64) : UInt64 :=
  let a := if (3 : UInt64) < 4 then x +% 1 else x +% 2
  let b := a *% 3; let c := b / 8; c +% a +% b
mp def wWrap (x : UInt64) : UInt64 := wBig x
mp def wUse (x : UInt64) : UInt64 := wWrap x +% wWrap (x +% 2)
mp def wCst (x : UInt64) : UInt64 := let k : UInt64 := 16; let d := x % k; d +% wWrap 5
mp def wInit : UInt64 := 0
mp def wStep (s : &mut UInt64) : Unit := do
  s := wUse s +% wCst s +% wBig s

mp program wProg (root : UInt64) init wInit step wStep

/-- The driver's entry of `wProg`. -/
def wEntry : Entry := mp_entry% "wprog" "" wProg

#guard sameFront wEntry {} x64Linux && sameFront wEntry {} arm64Linux
#guard sameFront wEntry { opt := { on := ["inline"] } } x64Linux
#guard sameFront wEntry { opt := { on := ["inline", "dce"] } } x64Linux

/-- The optimised `wProg`. -/
def wOpt : Program := Opt.Config.all.optimize x64Linux.κ x64Linux.φ wProg

#guard isTab (Opt.Config.all.optimizeT x64Linux.κ x64Linux.φ wProg wProg.fnTable wProg.coh)
-- `inline` replaced the calls of `wWrap`, so the optimised program calls `wBig` directly
#guard !(collectP wOpt).any (·.name == (``wWrap).toString)

/-- `wProg` after `inline` alone. -/
def wInl : Program := Opt.inlinePass.apply x64Linux.κ x64Linux.φ wProg

-- the optimised program is in the table of its call sites, and the program after `inline` alone
-- is not, since two of its call sites carry different bodies of `wBig`
#guard sameTab (collectP wOpt) wOpt
#guard !sameTab (collectP wInl) wInl

/-! ## A memo key that ignores the call site -/

/-- The statement with every call to function `g` redirected to function `f g`. -/
def mapCalls (f : Nat → Nat) : Flat.Tab.Stmt → Flat.Tab.Stmt
  | .seq a b => .seq (mapCalls f a) (mapCalls f b)
  | .ite c a b => .ite c (mapCalls f a) (mapCalls f b)
  | .while a c b => .while (mapCalls f a) c (mapCalls f b)
  | .call g args d => .call (f g) args d
  | s => s

/-- The table program with every call redirected to the first function of its callee name, which
is what a memo keyed by the callee's name alone gives. -/
def mergeByName (tp : Flat.Tab.Prog) : Flat.Tab.Prog :=
  let names := tp.funs.map fun fn => calleeName fn.name
  let first (g : Nat) : Nat := (names.findIdx? (· == names.getD g "")).getD g
  { tp with funs := tp.funs.map fun fn => { fn with body := mapCalls first fn.body },
            main := mapCalls first tp.main }

/-- The program of `sPassShr`, which reaches `passShr` with a slice of an array and with a slice
parameter passed on whole. -/
def passProg : Program := ((allFuncs.find? (·.name == "sPassShr")).map (·.program)).getD clashProg

/-- The callee name of `passShr`. -/
def passName : String := (``passShr).toString

#guard match Flat.lowerTab (collectP passProg) passProg, Flat.lower passProg with
  | .ok tp, .ok fp =>
    -- the two call sites of `passShr` give two functions
    (tp.funs.filter (calleeName ·.name == passName)).length == 2 &&
    standsFor tp fp && !standsFor (mergeByName tp) fp
  | _, _ => false

end Millipede.Tests.LowerTab
