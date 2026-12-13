module

public import Millipede.Meta
open Millipede

set_option experimental.vcgen true

@[expose] public section

namespace MetaWriter

mp def putTwo (w : &mut Writer UInt8) (a b : UInt8) requires w.pos + 2 ≤ w.end
    ensures w'.written = w.written ++ [a, b] : Unit := do
  w.put a
  w.put b

#check (putTwo.denote_eq : putTwo.DenoteEq)
#check (putTwo.safe : putTwo.SafeGoal)
#check (putTwo.contract : putTwo.Contract)

end MetaWriter
