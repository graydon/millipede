module

public import Millipede.Target.RV32.SelPatternsBody
public import Millipede.Target.RV.SelPatternsFrame

/-!
# RISC-V 32 system call setup and labels on the machine
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src)

public theorem setup_runs :
    ∀ (ctx : SelCtx) base state (args : List (Lin.Operand (Loc Reg))) code vals,
      ctx.frame.wordBytes = target.wordBytes →
        target.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        (∀ arg ∈ args, target.OperandOk ctx.frame arg) →
        (args.map ctx.src).mapM (target.srcValue state) = some vals →
        ∃ next,
          target.Straight code state next ∧
            target.trapReady next vals ∧
            ∃ regs,
              target.Writes regs [] state next ∧
                ∀ r ∈ regs, r ∈ target.kit.saveOrder ∨ r ∈ target.kit.conv.scratch :=
  RV.setup_runs spec

public theorem bin_labels :
    ∀ (ctx : SelCtx) pc dst op lhs rhs,
      ∀ instr ∈ target.kit.bin ctx pc dst op lhs rhs,
        ∀ l, target.ctl instr = .label l → l = ctx.freshBase + pc :=
  RV.bin_labels spec (fun _ _ _ => by simp [spec, rol32Code])

public theorem pieces_noLabels :
    ∀ (ctx : SelCtx),
      (∀ dst total code, target.kit.frameAddr ctx dst total = .ok code → target.NoLabels code) ∧
        (∀ dst width addr offset code,
          target.kit.load ctx dst width addr offset = .ok code → target.NoLabels code) ∧
        (∀ width addr offset src code,
          target.kit.store ctx width addr offset src = .ok code → target.NoLabels code) ∧
        (∀ src l, target.NoLabels (target.kit.jnz src l)) ∧
        (∀ cmp lhs rhs l, target.NoLabels (target.kit.jcmp cmp lhs rhs l)) ∧
        (∀ args code, target.kit.syscallSetup ctx args = .ok code → target.NoLabels code) ∧
        target.NoLabels target.kit.trapPost ∧
        (∀ frame, target.NoLabels (target.kit.enter frame)) ∧
        (∀ frame, target.NoLabels (target.kit.leave frame)) :=
  RV.pieces_noLabels spec

end Millipede.RV32
