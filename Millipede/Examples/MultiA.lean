module

public import Millipede.Meta

/-!
# A module of helpers for a program of three modules

`MultiA` is the first of three modules that make up the program `multi`, which is compiled one
module at a time and linked. It declares the C functions the program reads and writes bytes with,
which `scripts/examples/sys.c` implements, and two helpers on ASCII digits with contracts.
`isDigit` is marked `inline`, so the interface of this module publishes its body and a caller's
compile may substitute it, and `digitOf` is not, so a caller sees only its declaration.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Multi

mp extern c "mp_readbyte" readByte (fd : UInt64) : UInt64
mp extern c "mp_writebyte" writeByte (fd : UInt64) (b : UInt64) : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

mp def inline isDigit (c : UInt64) : Bool :=
  48 ≤ c && c ≤ 57

mp def digitOf (c : UInt64) : UInt64 :=
  -- the marked line, which scripts/test-multimodule.sh edits to check that importers stay as
  -- they were when a body changes and its declaration does not
  if 48 ≤ c && c ≤ 57 then c -% 48 else 0 -- MULTI-A-BODY

end Millipede.Examples.Multi

mp unit
