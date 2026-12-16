module

public import Millipede.Meta

/-!
# A linear token in a reactor's root

`tokens` is a reactor whose root holds a linear token. Each step takes the token out of the root
with `replace`, which puts a fresh token in its place in the same statement, and `spend` uses up
the old one by taking it apart. A token cannot be dropped or copied, so the program spends each
token exactly once, and the module's compile runs the Core linearity check over the same code.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

/-- A token, which only its holder may spend, once. This is data. -/
public structure Token where
  /-- the token's number -/
  serial : UInt64
  deriving Linear, Data

/-- The root of `tokens`: the token held, the serial of the next one, and the sum of the serials
spent. This is data, and linear because a token is. -/
public structure TokRoot where
  /-- the token not spent yet -/
  tok : Token
  /-- the serial of the next token -/
  next : UInt64
  /-- the sum of the serials of the tokens spent -/
  spent : UInt64
  deriving Data

mp def spend (t : Token) : UInt64 := do
  let ⟨serial⟩ := t
  serial

public mp def tokInit (r : &mut TokRoot) : Unit := do
  let old := replace r.tok ⟨1⟩
  r.next := 2
  r.spent := spend old

public mp def tokStep (r : &mut TokRoot) : Unit := do
  let old := replace r.tok ⟨r.next⟩
  r.next := r.next +% 1
  r.spent := r.spent +% spend old

mp program tokens (root : TokRoot) init tokInit step tokStep invariant fun _ => True

end Millipede.Examples

mp unit
