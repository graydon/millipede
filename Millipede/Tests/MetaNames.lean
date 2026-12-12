module

public import Millipede.Meta.Program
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

set_option experimental.vcgen true

@[expose] public section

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
