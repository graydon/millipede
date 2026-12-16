module

public import Millipede.Examples.Small.Upper

/-!
# A reactor whose step alone may write

`capUpper` behaves as `upper` does: it copies its input to its output in upper case, counts the
newlines, and exits with their number at the end of the input. Its externs declare their classes,
`stdio.in`, `stdio.out` and `proc`, so a function calls one only when it holds a capability token
of that class. `mp program` grants `capStep` the tokens `stdio` and `proc` that it takes, and
grants `capInit` none, so `capInit` cannot read, write or exit. `capStep` derives a `stdio.out`
token from its `stdio` token with `Cap.narrow` and lends it to `put`, which can then write and do
nothing else. The tokens are erased before Core, so `capInit` and `capStep` have the reactor's
signature `(&mut CapRoot) → Unit` and compile to the same code as `upper`'s.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

/-- The root of `capUpper`. This is data. -/
public structure CapRoot where
  /-- the number of newlines read -/
  lines : UInt64
  deriving Data

mp extern c "mp_readbyte" capRead (fd : UInt64) effects [stdio.in] stack 32 cost 64 : UInt64
mp extern c "mp_writebyte" capWrite (fd : UInt64) (b : UInt64) effects [stdio.out] stack 32
  cost 64 : UInt64
mp extern syscall 60 capExit (status : UInt64) effects [proc] : UInt64

mp def capUpperOf (c : UInt64) : UInt64 :=
  if 'a' ≤ c && c ≤ 'z' then c - caseGap else c

public mp def capInit (r : &mut CapRoot) : Unit := do
  r.lines := 0

mp def put (out : &Cap "stdio.out") (b : UInt64) effects [stdio.out] : Unit := do
  let _ := capWrite stdoutFd b

public mp def capStep (r : &mut CapRoot) (io : &Cap "stdio") (proc : &Cap "proc") effects [stdio, proc] :
    Unit := do
  let c := capRead stdinFd
  if c ≥ endOfInput then
    let _ := capExit (r.lines % statusRange)
  else
    if c == '\n' then r.lines := r.lines +% 1
    let out : Cap "stdio.out" := Cap.narrow io
    put (&out) (capUpperOf c)
    let ⟨_⟩ := out

mp program capUpper (root : CapRoot) init capInit step capStep invariant fun _ => True

end Millipede.Examples

mp unit
