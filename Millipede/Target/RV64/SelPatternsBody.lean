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

public theorem bin_runs :
    ∀ (ctx : SelCtx) pc base state dst op lhs rhs x y,
      target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame lhs →
        target.OperandOk ctx.frame rhs →
        target.srcValue state (ctx.src lhs) = some x →
        target.srcValue state (ctx.src rhs) = some y →
        target.KeptHeld ctx pc (ctx.spot dst) state →
        (target.kit.frameConv.needsSaves (.bin dst op lhs rhs) = true →
          ctx.frame.saveSlots = target.kit.saveOrder.length) →
        ∃ steps next,
          steps ≤ (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length ∧
            target.CodeStepsIn (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
              base.toNat base.toNat steps 0 state
              (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length next ∧
            target.regs next target.sp = some base ∧
            target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
            target.PatDone ctx pc base (ctx.spot dst) state next :=
  RV.bin_runs spec rol32_runs

public theorem frameAddr_runs :
    ∀ (ctx : SelCtx) pc base state dst total code,
      target.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some (BitVec.ofNat 64 (base.toNat + total)) ∧
            target.PatDone ctx pc base (ctx.spot dst) state next :=
  RV.frameAddr_runs spec

public theorem load_runs :
    ∀ (ctx : SelCtx) pc base state dst width addr offset code a value,
      target.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame addr →
        target.srcValue state (ctx.src addr) = some a →
        loadWord 64 (target.mem state) width.bytes (effectiveAddr a offset) = some value →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some value ∧
            target.PatDone ctx pc base (ctx.spot dst) state next :=
  RV.load_runs spec

public theorem store_runs :
    ∀ (ctx : SelCtx) base state width addr offset src code a value mem,
      target.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.OperandOk ctx.frame addr →
        target.OperandOk ctx.frame src →
        target.srcValue state (ctx.src addr) = some a →
        target.srcValue state (ctx.src src) = some value →
        storeWord (target.mem state) width.bytes (effectiveAddr a offset) value = some mem →
        ∃ next,
          target.Straight code state next ∧
            target.mem next = mem ∧
            (∀ a, target.undef next a = false) ∧
            ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch :=
  RV.store_runs spec

public theorem jnz_runs :
    ∀ (ctx : SelCtx) base state loc l value,
      target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame loc →
        target.spotValue state (ctx.spot loc) = some value →
        ∃ pre branch holds next,
          target.kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧
            target.ctl branch = .branch holds l ∧
            target.Straight pre state next ∧
            holds next = some (value != 0) ∧
            ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch :=
  RV.jnz_runs spec

public theorem jcmp_runs :
    ∀ (ctx : SelCtx) base state cmp lhs rhs l x y,
      target.InBody base ctx.frame.stackBytes state →
        target.OperandOk ctx.frame lhs →
        target.OperandOk ctx.frame rhs →
        target.srcValue state (ctx.src lhs) = some x →
        target.srcValue state (ctx.src rhs) = some y →
        ∃ pre branch holds next,
          target.kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l = pre ++ [branch] ∧
            target.ctl branch = .branch holds l ∧
            target.Straight pre state next ∧
            holds next = some (cmp.eval x y) ∧
            ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch :=
  RV.jcmp_runs spec

end Millipede.RV64
