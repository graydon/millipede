module

public import Millipede.Meta.Data

/-!
# Capability tokens

A capability token `Cap c` is a program's authority to call the externs of the class `c`, a
string of names separated by dots such as `"stdio.out"`. A class covers each class whose name it
begins, so `"stdio"` covers `"stdio.out"`. An extern declared with `effects [stdio.out]` may be
called only by a function that takes a token whose class covers `stdio.out` as a parameter of type
`Cap c` or `&Cap c`. No Millipede body builds a token: `mp program` grants the tokens that its
`init` and `step` take, and `Cap.narrow t` derives a token of a class that the class of `t`
covers. A token is linear, so each one a function holds by value is passed on, or dropped with
`let ⟨_⟩ := t`, exactly once.

A token holds no data, and the elaborator erases tokens before the Core term and the normal form
are built, so a token costs nothing at run time and a signature's calling convention does not
depend on the tokens it takes. `Millipede/Meta/Capability.lean` holds the checks and the erasure.
-/

namespace Millipede

/-- A capability token of the class `cls`, which only `mp program` grants and `Cap.narrow`
derives. This is a token with no data, which the elaborator erases before Core. -/
public structure Cap (cls : String) where
  /-- nothing, which a token's holder drops with `let ⟨_⟩ := t` -/
  tok : Unit

/-- A token is linear: it is passed on or dropped exactly once. -/
public instance Cap.instLinear {cls : String} : Linear (Cap cls) :=
  ⟨⟩

/-- The token of class `narrower` that a body derives from the token `t` it borrows. `mp def`
recognises a call of this function and checks that the class of `t` covers `narrower`. -/
@[expose]
public def Cap.narrow {cls narrower : String} (_t : Cap cls) : Cap narrower :=
  ⟨()⟩

end Millipede
