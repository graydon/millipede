module

public import Millipede.Meta

/-!
# The write of a sticky writer

`put` of a sticky writer writes one byte when its window has room and clears its flag otherwise,
and `w.put b` of a sticky writer `w` is a call of `stickyPut` here, so a module that writes
through a sticky writer imports this one. A call reads `stickyPut` through its contract, which
says that when the flag holds afterwards it held before and the byte was appended, so a run of
writes composes by list concatenation and its proof has no branch per write. `stickyPut` is
`inline`, so its body is public, and the inliner substitutes it at each call, passing the
writer's slice through, so the compiled caller calls nothing per byte and a program that writes
through a sticky writer does not link this module's object.
-/

set_option experimental.vcgen true

namespace Millipede.Lib.Writer

mp def inline stickyPut (w : &mut Writer UInt8) (ok : &mut Bool) (b : UInt8)
    ensures ok' → ok ∧ w'.written = w.written ++ [b] : Unit := do
  if w.len == 0 then
    ok := false
  else
    w.put b

end Millipede.Lib.Writer

mp unit
