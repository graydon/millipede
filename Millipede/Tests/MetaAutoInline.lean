module

public import Millipede.Meta
public import Millipede.Examples.MultiPrivA
meta import Millipede.Examples.MultiPrivA

/-!
# Elaborator tests of automatic inlining

Small private functions of a module are auto-inlined into callers of the same module without an
`inline` mark, while large private functions and public functions without an `inline` mark keep
their calls and publish no body in the module's interface. `useAll` calls `tinyAdd`,
`defaultSmall`, `bigPrivate`, `pubHelper`, and `inSection` from `MultiPrivA`: `#mp_inlined`
checks that only `tinyAdd` and `defaultSmall` disappear after inlining, and the interface checks
after `mp unit` confirm that no private function or unannotated public body is exposed.

Dropping the auto-inlining of small private functions leaves `tinyAdd` and `defaultSmall` in the
calls of `useAll` after inlining and makes `#guard_msgs` fail; omitting the size limit or the
privacy check removes `bigPrivate` or `pubHelper` from them.
-/

set_option experimental.vcgen true
set_option mp.privateByDefault true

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

public mp def useAll (x : UInt64) : UInt64 := do
  let a := tinyAdd x
  let b := defaultSmall x
  let c := bigPrivate x
  let d := pubHelper x
  let e := Millipede.Examples.MultiPriv.inSection x
  a +% b +% c +% d +% e

/--
info: _private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.tinyAdd: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.defaultSmall: [] before inlining, [] after
_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.bigPrivate: [] before inlining, [] after
MetaAutoInline.pubHelper: [] before inlining, [] after
MetaAutoInline.useAll: [_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.tinyAdd,
 _private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.defaultSmall,
 _private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.bigPrivate,
 MetaAutoInline.pubHelper,
 Millipede.Examples.MultiPriv.inSection] before inlining, [_private.Millipede.Tests.MetaAutoInline.0.MetaAutoInline.bigPrivate,
 MetaAutoInline.pubHelper,
 Millipede.Examples.MultiPriv.inSection] after
-/
#guard_msgs in
#mp_inlined

end MetaAutoInline

mp unit

#guard (Millipede.Tests.MetaAutoInline.interface.exports.map (·.name)) ==
  ["MetaAutoInline.pubHelper", "MetaAutoInline.useAll"]
#guard Millipede.Tests.MetaAutoInline.interface.exports.all (·.inlineBody.isNone)
#guard (Millipede.Examples.MultiPrivA.interface.exports.map (·.name)) ==
  ["Millipede.Examples.MultiPriv.twice", "Millipede.Examples.MultiPriv.inSection",
    "Millipede.Examples.MultiPriv.countDigits"]
#guard Millipede.Examples.MultiPrivA.interface.exports.all (·.inlineBody.isNone)
