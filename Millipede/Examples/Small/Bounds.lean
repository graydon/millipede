module

public import Millipede.Meta

/-!
# Calling a C function that returns a structure through a hidden pointer

`spread` asks the C function `mp_bounds` for the least, the greatest and the sum of a range of
words and returns the greatest less the least, plus the sum's low byte. The three words of the
result do not fit the result registers of any of the targets, so each C convention returns them
through a hidden pointer into the caller's frame: x86-64 passes the pointer as the first argument
and gives it back in `rax`, AAPCS64 passes it in `x8`, and the RISC-V convention passes it as the
first argument, and neither of the last two gives it back. The module lists the three Linux
targets in `set_option mp.targets`, so `mp unit` compiles `spread` for each, and each call follows
its target's convention. `scripts/test-abi.sh` runs calls of this shape against gcc-compiled C.
-/

set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux"

namespace Millipede.Examples

/-- The bounds of a range of words: its least and greatest words and their sum. This is data. -/
public structure Bounds where
  /-- the least word -/
  least : UInt64
  /-- the greatest word -/
  greatest : UInt64
  /-- the sum of the words, wrapping -/
  sum : UInt64
  deriving Data

mp extern c "mp_bounds" bounds (lo : UInt64) (hi : UInt64) stack 64 cost 256 : Bounds

mp def spread (lo : UInt64) (hi : UInt64) : UInt64 :=
  let b := bounds lo hi
  (b.greatest -% b.least) +% (b.sum % 256)

end Millipede.Examples

mp unit
