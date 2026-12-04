module

public import Tests.Sep.A
meta import Tests.Sep.A

@[expose] public section

/-!
# The reference export `sum2` and the scope of the domain proof

`A.sum2` takes a shared reference to an array of four words and is exported by a module without
the entry function. The call below gives its reference view through `Exp.refCalls`, and the checks
show the three facts that keep it outside the facts that the domain proof of a reference export
takes. Its signature passes the array as a slice, with its length as the next word, while the
domain proof reads each reference as lending its whole referent. Its parameter is shared, while
the domain proof takes no shared reference. Its signature is not word-only, while a compiled part
of a module without the entry function records only word-only signatures.
-/

namespace Millipede.Tests.Sep.RefExportScope

open Millipede Millipede.Tests.Sep

set_option mp.autoSafe false in
/-- A call of `A.sum2` on a slice of the caller's array. -/
mp def callSum2 (s : &[UInt64; 4]) requires 2 ≤ s.len.toNat : UInt64 := A.sum2 (&s)

/-- The reference callees of `callSum2`. -/
def callees : List RefDef := callSum2.exp.refCalls

#guard callees.length = 1
#guard callees.all fun d => (d.name.splitOn "sum2").length = 2
-- Core lists the parameters last first: the slice's length word, then the slice, which the
-- signature passes read-only, so its convention is not the whole-referent one
#guard callees.all fun d => d.conv.kinds = [.word, .slice false]
#guard callees.all fun d => d.modes.paramKinds = [.word, .ref false]
-- the slice is a shared reference
#guard callees.all fun d => d.modes.kinds = [.own, .shr]
-- the signature is not word-only
#guard callees.all fun d => !d.conv.kinds.all (· == .word)
-- the result is one word, returned in a register
#guard callees.all fun d => Flat.refWordRet d.ret

end Millipede.Tests.Sep.RefExportScope
