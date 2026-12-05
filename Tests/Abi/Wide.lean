module

public import Millipede.Meta.EmitUnit
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# The functions of more than six argument words in the calling-convention check

The System V AMD64 convention passes the first six argument words in registers and the rest on
the stack. scripts/check/abi-check.sh calls these exports of seven, eight and nine words from C.
-/

namespace Millipede.Tests.Abi.Wide

open Millipede

set_option mp.autoSafe false

/-- A function of seven words, weighted so that a swap shows. -/
mp def w7 (a b c d e f g : UInt64) : UInt64 :=
  a +% b *% 2 +% c *% 3 +% d *% 4 +% e *% 5 +% f *% 6 +% g *% 7

/-- A function of eight words, weighted so that a swap shows. -/
mp def w8 (a b c d e f g h : UInt64) : UInt64 :=
  a +% b *% 2 +% c *% 3 +% d *% 4 +% e *% 5 +% f *% 6 +% g *% 7 +% h *% 8

/-- A function of nine words, weighted so that a swap shows. -/
mp def w9 (a b c d e f g h i : UInt64) : UInt64 :=
  a +% b *% 2 +% c *% 3 +% d *% 4 +% e *% 5 +% f *% 6 +% g *% 7 +% h *% 8 +% i *% 9

end Millipede.Tests.Abi.Wide
