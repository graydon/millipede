module

public import Millipede.Target.RV64.SelPatterns
public import Millipede.Target.RV.SelPatternsBody

/-!
# RISC-V 64 patterns of the body on the machine

Instantiates `Millipede.RV.SelPatternsBody` with `RV64.spec`.
-/

namespace Millipede.RV64

private theorem rol32_runs {state : MachState} {dst lhs rhs : Reg} {x y : BitVec 64}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notZero : dst ≠ .zero)
    (notSp : dst ≠ .sp) (rhsNotT5 : rhs ≠ .t5) (lhsNotT4 : lhs ≠ .t4) (rhsNotT4 : rhs ≠ .t4) :
    ∃ next,
      Runs (spec.rol32Code dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
        next.get dst = some (Flat.BinOp.eval .rol32 x y) :=
  RV.rol32_runs_64 spec rfl hx hy notZero notSp rhsNotT5 lhsNotT4 rhsNotT4

public theorem bin_runs : RV.BinRuns spec :=
  RV.bin_runs spec rol32_runs

public theorem frameAddr_runs : RV.FrameAddrRuns spec :=
  RV.frameAddr_runs spec

public theorem load_runs : RV.LoadRuns spec :=
  RV.load_runs spec

public theorem store_runs : RV.StoreRuns spec :=
  RV.store_runs spec

public theorem jnz_runs : RV.JnzRuns spec :=
  RV.jnz_runs spec

public theorem jcmp_runs : RV.JcmpRuns spec :=
  RV.jcmp_runs spec

end Millipede.RV64
