module

public import Millipede.Meta

/-!
# The write of a sticky writer

`put` of a sticky writer writes one byte when its window has room and clears its flag otherwise,
and `w.put b` of a sticky writer `w` is a call of `stickyPut` here, so a module that writes
through a sticky writer imports this one. A call reads `stickyPut` through its contract, which
says that when the flag holds afterwards it held before and the byte was appended, so a run of
writes composes by list concatenation and its proof has no branch per write. The contract also
says that a write with room keeps the flag and moves the position by one, and that the end
stays, so a caller can show that a run of writes with room for all of them succeeds. `stickyPut` is
`inline`, so its body is public, and the inliner substitutes it at each call, passing the
writer's slice through, so the compiled caller calls nothing per byte and a program that writes
through a sticky writer does not link this module's object.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Writer

variable {ℓ : Secrecy}

public mp def inline stickyPut (w : &mut Writer (Labeled ℓ UInt8)) (ok : &mut Bool)
    (b : Labeled ℓ UInt8)
    ensures (ok' → ok ∧ w'.written = w.written ++ [b]) ∧
      (ok → w.pos < w.end → ok' ∧ w'.pos = w.pos + 1) ∧ w'.end = w.end : Unit := do
  if w.len == 0 then
    ok := false
  else
    w.put b

end Millipede.Lib.Writer

mp unit
