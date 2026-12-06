module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of a whole function

A lowered function's run enters its frame, stores the parameters that live in the data block,
runs its body and returns. The statement says that when the body simulates, the function
realises its Core meaning. A proof builds the `Run` of the call: the targets of the reference and
slice parameters are cells at the addresses the caller passed, which `callView` shows hold their
values, and `Inv` holds after the entry code. At the end, `Finish` gives the result words or the
returned value, and `Inv` gives the final values of the targets, the regions and the bytes
outside the spans, which is `Lower.Represents` once the data block's region is removed. The
soundness of the body's run, which `ExpSim` assumes, comes from `Borrow.NoAlias.Statement`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A lowered function realises its Core function when its body simulates and the borrow checker
is sound, under the premises of `Lower.Statement`. -/
def Fn.Statement : Prop :=
  Borrow.NoAlias.Statement → ∀ (width : Width) (core : Core.Ctx) (flat : Flat.Ctx width.bits) (f : Core.Fn)
    (flatFn : Flat.Fn) (dataAddr : Nat) (free : Nat → Bool),
    ExpSim width f.body →
    lowerFn width f = .ok flatFn →
    Premises width core flat f flatFn dataAddr free →
    Realises width free f.sig (f.meaning core) (Runs width flat flatFn dataAddr)

end Millipede.Lower.Sim
