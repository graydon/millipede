module

public import Tests.Differential.GenericFuncs
meta import Tests.Differential.GenericFuncs

@[expose] public section

/-!
# Differential tests of a helper called from many sites

`shH` is called from `shM1` twice, from `shM2` once and from `shTop` once, and `shM1` is called
from `shM2` twice and from `shTop` once, so the helper is reached along eight call paths. The
linearized program has one function for each of `shH`, `shM1`, `shM2`, the two instances of
`gTri` and the harness's function for `shTop`, which the guards below check. The instances
`gTri (n := 4)` and `gTri (n := 9)` differ only in the loop bound, and their call sites carry the
names `gTri$4` and `gTri$9`, so the table holds one function for each, and a compiler that shared
functions by callee name would run one of them twice. The mutant `lin-share-name` of `Mutants.lean` does that, and the
harness of `shTop` must fail under it.
-/

namespace Millipede.Tests.Differential

open Millipede

set_option mp.autoSafe false

mp def shH (x : UInt64) : UInt64 := x *% 3 +% 1
mp def shM1 (x : UInt64) : UInt64 := shH x +% shH (x +% 7)
mp def shM2 (x y : UInt64) : UInt64 := shM1 x +% shH y +% shM1 (y +% x)
mp def shTop (x y : UInt64) : UInt64 :=
  shM2 x y +% shM1 y +% shH x +% gTri (n := 4) x y +% gTri (n := 9) y x

/-- The reference of `shH`. -/
def refShH (x : Nat) : Nat := W (x * 3 + 1)
/-- The reference of `shM1`. -/
def refShM1 (x : Nat) : Nat := W (refShH x + refShH (W (x + 7)))

/-- The reference of `shTop`. -/
def refShTop (l : List UInt64) : UInt64 :=
  let (x, y) := toNat2 l
  let m2 := W (W (refShM1 x + refShH y) + refShM1 (W (y + x)))
  UInt64.ofNat (W (W (W (W (m2 + refShM1 y) + refShH x) + (refTri 4 ([x, y].map UInt64.ofNat)).toNat)
    + (refTri 9 ([y, x].map UInt64.ofNat)).toNat))

/-- The functions that share callees. -/
def shareFuncs : List TestFn :=
  [tfm2 "shTop" shTop.exp (fun a => (shTop a[0]! a[1]!).run) refShTop]

/-- The names of the Lin functions of the harness of `shTop`, in index order. -/
def shTopFns : List String :=
  let p := harnessProgram (wordHarness "shTop" 2 shTop.exp)
  match Flat.lower p with
  | .ok fp => (Lin.linearize fp p.memBytes).funs.map (·.name)
  | .error _ => []

/-- The number of Lin functions with callee name `n` in the harness of `shTop`. -/
def shTopCount (n : String) : Nat := (shTopFns.filter (calleeName · == n)).length

-- one function per distinct callee: the helpers once each, `gTri` once per instance
#guard shTopCount (``shH).toString = 1 ∧ shTopCount (``shM1).toString = 1 ∧
  shTopCount (``shM2).toString = 1 ∧ shTopCount "shTop" = 1 ∧
  shTopCount (``gTri).toString = 2
-- the harness's own helpers are shared too, so no callee name occurs more often than `gTri`
#guard shTopFns.all fun n => shTopCount (calleeName n) ≤ 2
-- the functions have distinct names
#guard shTopFns.eraseDups.length = shTopFns.length

#guard [(0, 0), (1, 2), (5, 3), (7, 11), (100, 9), (2 ^ 63, 3), (0xdeadbeef, 0x1234)].all
  fun (x, y) => shareFuncs.all fun f =>
    f.fn [UInt64.ofNat x, UInt64.ofNat y] == f.ref [UInt64.ofNat x, UInt64.ofNat y]

end Millipede.Tests.Differential
