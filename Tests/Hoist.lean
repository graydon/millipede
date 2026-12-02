module

public import Tests.Differential.ShareFuncs
public import Millipede.Top.Driver
meta import Tests.Differential.ShareFuncs
meta import Millipede.Top.Driver

@[expose] public section

/-!
# Tests of the table form of Flat

`Flat.hoist` turns a Flat program, which carries a callee's code at every call site, into a table
with one function per distinct callee. This suite checks it on three kinds of program. For the
family `dbl0, …, dbl12`, in which `dbl(i+1)` calls `dbl i` twice, the Flat program grows with the
call tree, as `2^12` copies of `dbl0`, while the table has one function per definition and the
unit file grows by a few hundred bytes per level. For the harness of `shTop`, which calls two
instances of `gTri`, the call sites carry the names `gTri$4` and `gTri$9` and the table keeps one
function for each. For every program of the registry, the table has distinct names and puts
callees first.

`unhoist` rebuilds a Flat program from a table by inlining every call, so `unhoist (hoist fp)` must
be `fp` with each call's name replaced by its function's name. Two seeded bugs show that this
check has teeth: hoisting that shares functions by the callee name without its instance and by
frame only, and a table whose calls name the function before the right one, both fail it.
-/

namespace Millipede.Tests.Hoist

open Millipede Millipede.Tests.Differential

set_option mp.autoSafe false

mp def dbl0 (x : UInt64) : UInt64 := x +% 1
mp def dbl1 (x : UInt64) : UInt64 := dbl0 x +% dbl0 (x +% 3)
mp def dbl2 (x : UInt64) : UInt64 := dbl1 x +% dbl1 (x +% 3)
mp def dbl3 (x : UInt64) : UInt64 := dbl2 x +% dbl2 (x +% 3)
mp def dbl4 (x : UInt64) : UInt64 := dbl3 x +% dbl3 (x +% 3)
mp def dbl5 (x : UInt64) : UInt64 := dbl4 x +% dbl4 (x +% 3)
mp def dbl6 (x : UInt64) : UInt64 := dbl5 x +% dbl5 (x +% 3)
mp def dbl7 (x : UInt64) : UInt64 := dbl6 x +% dbl6 (x +% 3)
mp def dbl8 (x : UInt64) : UInt64 := dbl7 x +% dbl7 (x +% 3)
mp def dbl9 (x : UInt64) : UInt64 := dbl8 x +% dbl8 (x +% 3)
mp def dbl10 (x : UInt64) : UInt64 := dbl9 x +% dbl9 (x +% 3)
mp def dbl11 (x : UInt64) : UInt64 := dbl10 x +% dbl10 (x +% 3)
mp def dbl12 (x : UInt64) : UInt64 := dbl11 x +% dbl11 (x +% 3)

mp def dblInit : UInt64 := 0

/-- A reactor whose root is a word and whose step is `e`. -/
def dblProg (e : Exp [] [Ty.u64] Ty.u64) : Program := ⟨Ty.u64, dblInit.exp, e⟩

/-- The Flat program of `p`, or `skip` when `lower` refuses it. -/
def flatOf (p : Program) : Flat.Prog :=
  match Flat.lower p with
  | .ok fp => fp
  | .error _ => ⟨.skip, 0⟩

/-- The number of nodes of a Flat statement, counting the callees' bodies at every call. -/
def flatSize : Flat.Stmt → Nat
  | .seq a b | .ite _ a b | .while a _ b => flatSize a + flatSize b + 1
  | .call _ _ _ b _ _ _ _ => flatSize b + 1
  | _ => 1

/-- The unit of `p` for x64 without Core passes, so that it has one candidate. -/
def unitOf (p : Program) : CompUnit :=
  { name := "dbl", desc := "", safeThm := "", widths := [32, 64], narrow := "", externs := p.externs, cExts := p.cExts, memBytes := p.memBytes,
    opt := Opt.Config.none,
    secs := [{ target := x64Linux.name, stack := 0, cost0 := 0, cost1 := 0,
               code := (Compile.front { opt := Opt.Config.none } p x64Linux).force }] }

/-- The size of the unit file of `p`. -/
def unitSize (p : Program) : Nat := (UnitFile.write (unitOf p)).length

/-! ## The doubling family -/

/-- The Flat program of the step `dbl12`, which calls `dbl11` twice. -/
def fp12 : Flat.Prog := flatOf (dblProg dbl12.exp)

-- the Flat program holds 2^12 copies of `dbl0`, the table one function per definition
#guard flatSize fp12.main > 100000
#guard (Flat.hoist fp12).funs.length = 12
#guard (Flat.hoist fp12).funs.map (·.name) = (List.range 12).map fun i => s!"Millipede.Tests.Hoist.dbl{i}"
-- the unit file grows by a few hundred bytes per level, not with the call tree
#guard unitSize (dblProg dbl12.exp) < 8000
#guard unitSize (dblProg dbl12.exp) < unitSize (dblProg dbl8.exp) + 2000

/-! ## Inlining the table back -/

/-- The Flat statement that `s` stands for, with every call inlined from the functions `fs` and
named after the function it calls. A call is inlined `fuel` levels deep. -/
def unhoistS (fs : List Flat.Tab.Fn) : Nat → Flat.Tab.Stmt → Flat.Stmt
  | _, .skip => .skip
  | n, .seq a b => .seq (unhoistS fs n a) (unhoistS fs n b)
  | _, .mov x a => .mov x a
  | _, .bin op x a b => .bin op x a b
  | _, .load w x a off => .load w x a off
  | _, .store w a off b => .store w a off b
  | _, .base x => .base x
  | _, .block x => .block x
  | n, .ite c a b => .ite c (unhoistS fs n a) (unhoistS fs n b)
  | n, .while a c b => .while (unhoistS fs n a) c (unhoistS fs n b)
  | 0, .call _ args d => .call "" 0 0 .skip [] args d 0
  | n + 1, .call g args d => match fs[g]? with
    | some f => .call f.name f.frame f.mem (unhoistS fs n f.body) f.ret args d f.data
    | none => .call "" 0 0 .skip [] args d 0
  | _, .ext sym nr x args c => .ext sym nr x args c
  | _, .tick t => .tick t

/-- The Flat program that a table stands for. -/
def unhoist (tp : Flat.Tab.Prog) : Flat.Prog := ⟨unhoistS tp.funs (tp.funs.length + 1) tp.main, tp.frame⟩

/-- The statement with every call named by `f` of its name. -/
def renameCalls (f : String → String) : Flat.Stmt → Flat.Stmt
  | .seq a b => .seq (renameCalls f a) (renameCalls f b)
  | .ite c a b => .ite c (renameCalls f a) (renameCalls f b)
  | .while a c b => .while (renameCalls f a) c (renameCalls f b)
  | .call n fr mem b ret args d data => .call (f n) fr mem (renameCalls f b) ret args d data
  | s => s

/-- The table `tp` stands for the Flat program `fp`, up to the names of functions. -/
def standsFor (tp : Flat.Tab.Prog) (fp : Flat.Prog) : Bool :=
  let u := unhoist tp
  u.frame == fp.frame && renameCalls calleeName u.main == renameCalls calleeName fp.main

/-- The program of the harness of `shTop`. -/
def shTopProg : Program := harnessProgram (wordHarness "shTop" 2 shTop.exp)

/-- The Flat programs of the registry, the harness of `shTop` and `dbl8`. -/
def flats : List Flat.Prog :=
  (Examples.registry.map fun e => flatOf e.prog) ++ [flatOf shTopProg, flatOf (dblProg dbl8.exp)]

#guard flats.all fun fp => standsFor (Flat.hoist fp) fp
-- the two instances of `gTri` are two functions, named by their instances
#guard ((Flat.hoist (flatOf shTopProg)).funs.map (·.name)).filter (calleeName · == (``gTri).toString) =
  [(``gTri).toString ++ "$4", (``gTri).toString ++ "$9"]
-- the names of every table are distinct
#guard flats.all fun fp => let ns := (Flat.hoist fp).funs.map (·.name); ns.eraseDups.length = ns.length

/-- The callees of a table statement. -/
def tabCalls : Flat.Tab.Stmt → List Nat
  | .seq a b | .ite _ a b | .while a _ b => tabCalls a ++ tabCalls b
  | .call g _ _ => [g]
  | _ => []

-- A function's memory need covers each callee's, since a callee's region lies inside its caller's,
-- and a callee with memory parameters needs memory.
#guard flats.all fun fp => let fs := (Flat.hoist fp).funs
  fs.all fun f => (tabCalls f.body).all fun g => (fs[g]?.map (·.mem)).getD 0 ≤ f.mem
#guard ((Flat.hoist (flatOf shTopProg)).funs.map (·.mem)).any (· > 0)
-- every table puts callees before callers
#guard flats.all fun fp =>
  let tp := Flat.hoist fp
  let below : Nat → Flat.Tab.Stmt → Bool := fun n s =>
    (Lin.linT s 0).all fun | .call g _ _ => g < n | _ => true
  (tp.funs.zipIdx.all fun (f, i) => below i f.body) && below tp.funs.length tp.main

/-! ## Seeded bugs -/

/-- `Flat.Tab.hoistS` with a function shared when `same` holds of it and an earlier one. -/
def hoistWith (same : Flat.Tab.Fn → Flat.Tab.Fn → Bool) :
    Flat.Stmt → List Flat.Tab.Fn → Flat.Tab.Stmt × List Flat.Tab.Fn
  | .skip, fs => (.skip, fs)
  | .seq a b, fs =>
    let ra := hoistWith same a fs
    let rb := hoistWith same b ra.2
    (.seq ra.1 rb.1, rb.2)
  | .mov x a, fs => (.mov x a, fs)
  | .bin op x a b, fs => (.bin op x a b, fs)
  | .load w x a off, fs => (.load w x a off, fs)
  | .store w a off b, fs => (.store w a off b, fs)
  | .base x, fs => (.base x, fs)
  | .block x, fs => (.block x, fs)
  | .ite c t e, fs =>
    let rt := hoistWith same t fs
    let re := hoistWith same e rt.2
    (.ite c rt.1 re.1, re.2)
  | .while pre c body, fs =>
    let rp := hoistWith same pre fs
    let rb := hoistWith same body rp.2
    (.while rp.1 c rb.1, rb.2)
  | .call name fr mem body ret args d data, fs =>
    let rb := hoistWith same body fs
    let fn : Flat.Tab.Fn := ⟨name, fr, mem, rb.1, ret, args.length, data⟩
    match rb.2.findIdx? (same · fn) with
    | some g => (.call g args d, rb.2)
    | none => (.call rb.2.length args d, rb.2 ++ [fn])
  | .ext sym nr x args c, fs => (.ext sym nr x args c, fs)
  | .tick t, fs => (.tick t, fs)

/-- The table made by `hoistWith same`. -/
def hoistBy (same : Flat.Tab.Fn → Flat.Tab.Fn → Bool) (fp : Flat.Prog) : Flat.Tab.Prog :=
  let r := hoistWith same fp.main []
  ⟨r.2, r.1, fp.frame⟩

/-- The statement with every call to function `g > 0` redirected to function `g - 1`. -/
def redirect : Flat.Tab.Stmt → Flat.Tab.Stmt
  | .seq a b => .seq (redirect a) (redirect b)
  | .ite c a b => .ite c (redirect a) (redirect b)
  | .while a c b => .while (redirect a) c (redirect b)
  | .call g args d => .call (g - 1) args d
  | s => s

-- the check accepts `hoistWith` with the full equality, which is `hoist` up to names
#guard standsFor (hoistBy (· == ·) (flatOf shTopProg)) (flatOf shTopProg)
-- sharing by the callee name without its instance and by frame merges the two instances of `gTri`
#guard !standsFor (hoistBy (fun f g => calleeName f.name == calleeName g.name && f.frame == g.frame)
  (flatOf shTopProg)) (flatOf shTopProg)
-- a call that names the function before the right one
#guard !standsFor (let tp := Flat.hoist (flatOf shTopProg); { tp with main := redirect tp.main })
  (flatOf shTopProg)

end Millipede.Tests.Hoist
