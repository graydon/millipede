module

public import Millipede.Examples.Features.MultiA

/-!
# A module that calls the helpers of another

`MultiB` is the second module of the program `multi`. It sees the functions of `MultiA` only
through their declarations and contracts: `pushDigit` calls `digitOf`, whose body is not
visible here, and `isDigit`, whose body `MultiA`'s interface publishes for inlining.
`writeNumber` writes a number below 1000 as three decimal digits and a newline, and its trace
contract says that it makes four calls, each a write, which `multiStep` in `MultiMain` reads
through the contract alone.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Multi

public mp def pushDigit (acc : UInt64) (c : UInt64) : UInt64 :=
  if isDigit c then acc *% 10 +% digitOf c else acc

public mp def writeNumber (n : UInt64)
    ensures events.length = 4 ∧ Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events :
    Unit := do
  let _ := writeByte 1 (48 +% (n / 100) % 10)
  let _ := writeByte 1 (48 +% (n / 10) % 10)
  let _ := writeByte 1 (48 +% n % 10)
  let _ := writeByte 1 10

end Millipede.Examples.Multi

mp unit
