module

public import Millipede.Lib.Writer
open Millipede

/-!
# Tests of inlining a callee that takes a slice

`putThree` writes three bytes through a sticky writer, whose `put` the elaborator writes as a call
of `Millipede.Lib.Writer.stickyPut`, a function marked `inline` whose first parameter is the
writer's exclusive slice. `#mp_inlined` inlines the module's functions against the declarations
of their imports, as `mp unit` does, and shows that the inlined `putThree` calls nothing, so that a
program writing through a sticky writer neither calls `stickyPut` per byte nor needs the object of
`Lib.Writer`.

Each function marked `inline` below is one the inliner refuses, and its definition warns with the
reason: a shared slice parameter, a slice parameter after a reference, and a `return` before the
end of the body. Deleting the warning from `Meta/Command.lean` makes each `#guard_msgs` fail, and
so does deleting the test of order from `Inline.paramsRefusal`.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Programs.Inline

public mp def putThree (out : &mut [UInt8]) (a b c : UInt8) : Result Unit usize := do
  let mut w := out.stickyWriter
  w.put a
  w.put b
  w.put c
  w.finish

-- before inlining `putThree` calls `stickyPut` three times, and after it calls nothing
/--
info: Millipede.Tests.Programs.Inline.putThree: [Millipede.Lib.Writer.stickyPut,
 Millipede.Lib.Writer.stickyPut,
 Millipede.Lib.Writer.stickyPut] before inlining, [] after
-/
#guard_msgs in
#mp_inlined

/--
warning: `sumShared` is marked `inline`, but the inliner never substitutes a call of it, because a parameter is a shared slice, so every call of it stays a call
-/
#guard_msgs in
mp def inline sumShared (s : &[UInt8]) : usize := s.len

/--
warning: `afterRef` is marked `inline`, but the inliner never substitutes a call of it, because a slice parameter comes after a reference or slice parameter, so every call of it stays a call
-/
#guard_msgs in
mp def inline afterRef (n : &mut usize) (s : &mut [UInt8]) : Unit := do
  n := s.len

/--
warning: `early` is marked `inline`, but the inliner never substitutes a call of it, because it returns from somewhere other than the end of its body, so every call of it stays a call
-/
#guard_msgs in
mp def inline early (x : UInt64) : UInt64 := do
  if x == 0 then
    return 1
  return x

end Millipede.Tests.Programs.Inline
