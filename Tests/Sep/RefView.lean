module

public import Millipede.Lib.ByteBuf
public import Millipede.Compile.RefDef
meta import Millipede.Lib.ByteBuf
meta import Millipede.Compile.RefDef

@[expose] public section

/-!
# The view of a function with a `&mut` parameter

`step` calls the library's `ByteBuf.readFrom`, which takes a 520-byte buffer by `&mut` and returns
a word. The call site, seen through `Exp.refCalls`, gives the callee as a `RefDef` whose declared
result is that word, and the callee's frame holds the word and two parameter addresses rather than
the buffer. The same callee seen as a table function (`RefDef.toFnDef`) has the pair of the word and
the buffer as its result, which is the value-semantic account of the in-place update and is not
what the callee returns.
-/

namespace Millipede.Tests.Sep.RefView

open Millipede Millipede.Flat Millipede.Lib

set_option mp.autoSafe false in
/-- A read into a buffer of 512 bytes through the library's `readFrom`. -/
mp def step (b : &mut ByteBuf 512) : UInt64 := ByteBuf.readFrom (&mut b) 0

/-- The reference callees of `step`. -/
def callees : List RefDef := step.exp.refCalls

#guard callees.length = 1
#guard callees.all fun d => (d.name.splitOn "ByteBuf.readFrom").length = 2
-- the declared result is one word, returned in a register
#guard callees.all fun d => d.ret.size = 8 && refWordRet d.ret
-- the buffer is a `&mut` parameter and the word an owned one
#guard callees.all fun d => d.modes.kinds.count .mut = 1 && d.modes.kinds.count .own = 1
-- the value-semantic result holds the buffer as well, and a by-value view would return it through
-- a result pointer
#guard callees.all fun d => 520 < d.toFnDef.ret.size && !d.body.wordRet
-- the callee's frame holds two parameter addresses and the word, not the buffer
#guard callees.all fun d => d.frame.paramBytes + d.ret.size = 24
#guard callees.all fun d => d.frame.data < 520

end Millipede.Tests.Sep.RefView
