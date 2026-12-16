module

public import Millipede.Meta.Program
public import Millipede.Meta
public import Millipede.Examples.Features.MultiPrivA
meta import Millipede.Examples.Features.MultiPrivA

set_option experimental.vcgen true

section
open Millipede
/-!
# Tests of the names a body resolves

A body names a function, an extern or a built-in such as `min` as Lean resolves the name, so a
name that `open` brings into scope, or renames, is understood, and a declaration of the user's own
shadows a built-in of the same name. `quadruple` calls `double` of an opened namespace and
`octuple` calls it as `twice`, the name an `open … renaming` gives it. `putTwice` calls the extern
`put` of an opened namespace, which has no Lean constant of its own name, so it is found through
its signature `put.sig`. `least` is the built-in `min` renamed, and `useOwnMin` calls the function
`MetaNames.min`, whose result differs from the built-in's on the same arguments. A parameter
shadows every constant, so a body that calls one is refused.

Comparing the callee's spelling with `min` in place of the constant it resolves to makes
`countTo5`, `useOwnMin` and `countTo3` fail, and looking up a name that resolves to no constant
in the enclosing namespaces alone refuses `putTwice`.
-/


namespace MetaNames

namespace Lib

mp def double (x : UInt64) : UInt64 := x +% x

mp extern c "mp_names_put" put (b : UInt64) : UInt64

end Lib

section
open Lib

mp def quadruple (x : UInt64) : UInt64 := double (double x)

example : quadruple 3 = some 12 := by with_unfolding_all decide

end

section
open Lib

mp def putTwice (b : UInt64) : Unit := do
  let _ := put b
  let _ := put b

end

section
open Lib renaming double → twice

mp def octuple (x : UInt64) : UInt64 := twice (quadruple x)

example : octuple 3 = some 24 := by with_unfolding_all decide

end

section
open Min renaming min → least

mp def countTo5 (n : UInt64) : UInt64 := do
  let mut c := 0
  for _ in 0...<least n 5 do
    c := c +% 1
  c

example : countTo5 9 = some 5 := by with_unfolding_all decide

/-- error: `least` is a variable, which shadows every function of its name and is not called -/
#guard_msgs in
mp def shadowed (least : UInt64) : UInt64 := least least 5

end

-- a function of the user's that is named `min` and is not the built-in
mp def min (a b : UInt64) : UInt64 := a +% b

mp def useOwnMin (x : UInt64) : UInt64 := min x 5

example : useOwnMin 9 = some 14 := by with_unfolding_all decide

mp def countTo3 (n : UInt64) : UInt64 := do
  let mut c := 0
  for _ in 0...<Min.min n 3 do
    c := c +% 1
  c

example : countTo3 9 = some 3 := by with_unfolding_all decide

end MetaNames
end

/-! ### MetaPrivate -/

/-!
# Tests of private functions

A private function's names are private to the module, its record is kept from the module's public
part, and its unit's interface leaves it out. A caller in the same module cites its contract as it
would an import's, as `quarter` cites `half`'s. A public `inline` function publishes its body, so
one that calls a private function is refused, and so is a public function whose contract names a
private one, which the module's public part would hold. `MultiPrivA` and `MultiPrivB` test what an
importer sees, and `scripts/test-multimodule.sh` the object, the link and the rebuilds.

Dropping the refusal of a public `inline` function, or of a public contract that names a private
function, makes the `#guard_msgs` of `halfInline` or `namesPrivate` fail.
-/


namespace MetaPrivate

private mp def half (x : UInt64) ensures result ≤ x : UInt64 := x >>> 1

-- a caller in the same module, whose proof cites `half`'s contract
public mp def quarter (x : UInt64) ensures result ≤ x : UInt64 := half (half x)

-- a private function proved by `mp prove`, which finds it by the name the module sees
set_option mp.autoProve false in
private mp def same (x : UInt64) requires x ≤ 7 ensures result ≤ 7 : UInt64 := x

mp prove same by
  intro x
  vcgen [same, same.Pre, same.Post]
  all_goals simp_all [same.Pre, same.Post]

#check (same.spec : ∀ _, _)

/--
error: `halfInline` is public and marked `inline`, so importers substitute its body, but the body calls `MetaPrivate.half`, which is private to this module; make `halfInline` private, or `MetaPrivate.half` public
-/
#guard_msgs in
public mp def inline halfInline (x : UInt64) : UInt64 := half x

-- a private `inline` function may call one
private mp def inline halfAgain (x : UInt64) : UInt64 := half x

/--
error: `namesPrivate` is public, but its postcondition names `MetaPrivate.half`, which is private to this module; make `namesPrivate` private, or `MetaPrivate.half` public
-/
#guard_msgs in
public mp def namesPrivate (x : UInt64) ensures half.Post = half.Post : UInt64 := half x

-- a private function's contract may name one
private mp def namesPrivateToo (x : UInt64) ensures half.Post = half.Post : UInt64 := half x

end MetaPrivate

/-! ### MetaAutoInline -/

/-!
# Elaborator tests of automatic inlining

Small private functions of a module are auto-inlined into callers of the same module without an
`inline` mark, while large private functions and public functions without an `inline` mark keep
their calls and publish no body in the module's interface. `useAll` calls `tinyAdd`,
`defaultSmall`, `bigPrivate`, `pubHelper`, and `twice` from `MultiPrivA`: `#mp_inlined`
checks that only `tinyAdd` and `defaultSmall` disappear after inlining, and the interface checks
after `mp unit` confirm that no private function or unannotated public body is exposed.

Dropping the auto-inlining of small private functions leaves `tinyAdd` and `defaultSmall` in the
calls of `useAll` after inlining and makes `#guard_msgs` fail; omitting the size limit or the
privacy check removes `bigPrivate` or `pubHelper` from them.
-/


namespace MetaAutoInline

private mp def tinyAdd (x : UInt64) : UInt64 := x +% 1

mp def defaultSmall (x : UInt64) : UInt64 := x +% 2

mp def bigPrivate (x : UInt64) : UInt64 := do
  let a := x +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  let a := a +% 1
  a +% 1

public mp def pubHelper (x : UInt64) : UInt64 := x +% 3

public mp def useAll (x : UInt64) requires x < 1000 : UInt64 := do
  let a := tinyAdd x
  let b := defaultSmall x
  let c := bigPrivate x
  let d := pubHelper x
  let e := Millipede.Examples.MultiPriv.twice x
  a +% b +% c +% d +% e

/--
info: _private.Millipede.Tests.MetaAutoInline.0.MetaNames.Lib.double: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaNames.quadruple: [_private.Millipede.Tests.MetaAutoInline.0.MetaNames.Lib.double,
 _private.Millipede.Tests.MetaAutoInline.0.MetaNames.Lib.double] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaNames.putTwice: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaNames.octuple: [_private.Millipede.Tests.MetaAutoInline.0.MetaNames.quadruple,
 _private.Millipede.Tests.MetaAutoInline.0.MetaNames.Lib.double] before inlining, [_private.Millipede.Tests.MetaAutoInline.0.MetaNames.Lib.double,
 _private.Millipede.Tests.MetaAutoInline.0.MetaNames.Lib.double] after
_private.Millipede.Tests.MetaAutoInline.0.MetaNames.countTo5: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaNames.min: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaNames.useOwnMin: [_private.Millipede.Tests.MetaAutoInline.0.MetaNames.min] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaNames.countTo3: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.half: [] before inlining, [] after
MetaPrivate.quarter: [_private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.half,
 _private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.half] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.same: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.halfAgain: [_private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.half] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.namesPrivateToo: [_private.Millipede.Tests.MetaAutoInline.0.MetaPrivate.half] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.tinyAdd: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.defaultSmall: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.bigPrivate: [] before inlining, [] after
MetaAutoInline.pubHelper: [] before inlining, [] after
MetaAutoInline.useAll: [_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.tinyAdd,
 _private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.defaultSmall,
 _private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.bigPrivate,
 MetaAutoInline.pubHelper,
 Millipede.Examples.MultiPriv.twice] before inlining, [_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.bigPrivate,
 MetaAutoInline.pubHelper,
 Millipede.Examples.MultiPriv.twice] after
-/
#guard_msgs in
#mp_inlined

end MetaAutoInline

mp unit

#guard (Millipede.Tests.MetaAutoInline.interface.exports.map (·.name)) ==
  ["MetaPrivate.quarter", "MetaAutoInline.pubHelper", "MetaAutoInline.useAll"]
#guard Millipede.Tests.MetaAutoInline.interface.exports.all (·.inlineBody.isNone)
#guard (Millipede.Examples.Features.MultiPrivA.interface.exports.map (·.name)) ==
  ["Millipede.Examples.MultiPriv.twice", "Millipede.Examples.MultiPriv.countDigits"]
#guard Millipede.Examples.Features.MultiPrivA.interface.exports.all (·.inlineBody.isNone)
