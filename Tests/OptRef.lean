module

public import Millipede
public import Millipede.Meta.EmitMod
public import Millipede.Top.BuildOne
meta import Millipede
meta import Millipede.Meta.EmitMod
meta import Millipede.Top.BuildOne

@[expose] public section

/-!
# Tests for inlining calls with one `&mut` argument

`inline` replaces a call whose arguments are one `&mut` place and owned atoms by a mutable borrow of
the place, whose body is the callee's body with its parameters substituted. The step of the program
below is a call of the step function, which borrows the root, and the step function's body calls
`bump`. After the passes the step has no call with references and two borrows, and the program
compiles on x64 and arm64 with the passes on and no fallback, so the borrow's body and its tail
constructor lower. A call whose owned argument is the root of the borrowed place stays a call.
-/

namespace Millipede.Tests.OptRef

open Millipede Opt

/-- The calls with references of a term, without entering callee bodies. -/
def callRefs : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => callRefs e₁ + callRefs e₂
  | _, _, .ite _ e₁ e₂ => callRefs e₁ + callRefs e₂
  | _, _, .match_ _ e₁ e₂ => callRefs e₁ + callRefs e₂
  | _, _, .case _ _ e₁ e₂ => callRefs e₁ + callRefs e₂
  | _, _, .extMut _ _ k => callRefs k
  | _, _, .assign _ _ k => callRefs k
  | _, _, .put _ _ _ k => callRefs k
  | _, _, .take (dflt := _) _ _ k => callRefs k
  | _, _, .borrowShr _ b k => callRefs b + callRefs k
  | _, _, .borrowMut _ b k => callRefs b + callRefs k
  | _, _, .callRefB _ _ _ _ k => 1 + callRefs k
  | _, _, .loop _ _ _ c b k => callRefs c + callRefs b + callRefs k
  | _, _, _ => 0

/-- The mutable borrows of a term, without entering callee bodies. -/
def borrows : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => borrows e₁ + borrows e₂
  | _, _, .ite _ e₁ e₂ => borrows e₁ + borrows e₂
  | _, _, .match_ _ e₁ e₂ => borrows e₁ + borrows e₂
  | _, _, .case _ _ e₁ e₂ => borrows e₁ + borrows e₂
  | _, _, .extMut _ _ k => borrows k
  | _, _, .assign _ _ k => borrows k
  | _, _, .put _ _ _ k => borrows k
  | _, _, .take (dflt := _) _ _ k => borrows k
  | _, _, .borrowShr _ b k => borrows b + borrows k
  | _, _, .borrowMut _ b k => 1 + borrows b + borrows k
  | _, _, .callRefB _ _ _ _ k => borrows k
  | _, _, .loop _ _ _ c b k => borrows c + borrows b + borrows k
  | _, _, _ => 0

mp extern noreturn "exit" rExit (code : UInt64) : UInt64

mp def bump (p : &mut UInt64) (x : UInt64) : Unit := do
  p := p +% x

mp def rInit : UInt64 := 0

mp def rStep (r : &mut UInt64) : Unit := do
  bump (&mut r) 3
  if r == 30 then
    let _x := rExit 0
    ()
  else ()

mp program refProg (root : UInt64) init rInit step rStep

#guard callRefs refProg.step == 1 && borrows refProg.step == 0
#guard callRefs (Opt.Config.all.optimize X64.costModel X64.frameModel refProg).step == 0
#guard borrows (Opt.Config.all.optimize X64.costModel X64.frameModel refProg).step == 2

#guard (Mod.buildSrc { opt := Opt.Config.all, fallback := false } (mp_lib_src% refProg)).toBool

/-! ## An owned argument that is the root of the borrowed place -/

mp def addTo (p : &mut UInt64) (x : UInt64) : Unit := do
  p := p +% x

mp def dStep (r : &mut UInt64) : Unit := do
  addTo (&mut r) r

mp program dProg (root : UInt64) init rInit step dStep

-- `addTo (&mut r) r` reads `r` as an owned argument, which a borrow of `r` would make
-- unreadable, so the call is kept, and the program compiles with no fallback.
#guard callRefs dStep.exp == 1 && callRefs ((inlinePass []).run dStep.exp) == 1
#guard (Mod.buildSrc { opt := Opt.Config.all, fallback := false } (mp_lib_src% dProg)).toBool

end Millipede.Tests.OptRef
