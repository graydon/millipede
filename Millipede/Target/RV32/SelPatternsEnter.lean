module

public import Millipede.Target.RV32.SelPatternsFrame
public import Millipede.Target.RV.SelPatternsEnter

/-!
# RISC-V 32's prologue head and epilogue on the machine
-/

namespace Millipede.RV32

open Millipede.Backend (inRange)

public abbrev spIn_of := @RV.spIn_of _ _ spec
public abbrev moveSp_runs := @RV.moveSp_runs _ _ spec

public theorem enter_runs :
    ∀ (frame : Frame) state (top : Nat) (retAddr : BitVec 32),
      frame.wordBytes = target.wordBytes →
        target.regs state target.sp = some (BitVec.ofNat 32 (top - target.retBytes)) →
        target.retAt state retAddr →
        top < 2 ^ 32 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (target.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, target.undef state a = false) →
        (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) state next ∧
            target.regs next target.sp = some (BitVec.ofNat 32 (top - frame.stackBytes)) ∧
            (target.regs next target.fp).isSome ∧
            (∀ r,
              r ≠ target.sp →
                r ≠ target.fp →
                r ∉ target.kit.conv.scratch → target.regs next r = target.regs state r) ∧
            (∀ r, (target.regs state r).isSome → (target.regs next r).isSome) ∧
            (∀ a,
              inRange (top - frame.stackBytes + frame.bodyBytes)
                    (frame.stackBytes - frame.bodyBytes) a =
                  false →
                (target.mem next).bytes a = (target.mem state).bytes a) ∧
            (target.mem next).regions = (target.mem state).regions ∧
            (∀ a, target.undef next a = false) ∧
            target.world next = target.world state ∧
            target.exitStatus next = target.exitStatus state :=
  RV.enter_runs spec

public theorem leave_runs :
    ∀ (frame : Frame) entry headed state (top : Nat) (retAddr : BitVec 32),
      frame.wordBytes = target.wordBytes →
        target.regs entry target.sp = some (BitVec.ofNat 32 (top - target.retBytes)) →
        top < 2 ^ 32 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (target.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, target.undef entry a = false) →
        (∀ r ∈ target.keptRegs, (target.regs entry r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
        target.retAt entry retAddr →
        target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) entry headed →
        target.regs state target.sp = some (BitVec.ofNat 32 (top - frame.stackBytes)) →
        (∀ a,
          inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
                a =
              true →
            (target.mem state).bytes a = (target.mem headed).bytes a) →
        (target.mem state).regions = (target.mem entry).regions →
        (∀ a, target.undef state a = false) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (target.kit.leave frame) state next ∧
            target.regs next target.sp = some (BitVec.ofNat 32 (top - target.retBytes)) ∧
            target.retAt next retAddr ∧
            (∀ r ∈ target.fp :: frame.savedRegs, target.regs next r = target.regs entry r) ∧
            (∀ r,
              r ≠ target.sp →
                r ∉ target.fp :: frame.savedRegs →
                r ∉ target.kit.conv.scratch →
                r ∉ target.kit.conv.reserved → target.regs next r = target.regs state r) ∧
            target.mem next = target.mem state ∧
            (∀ a, target.undef next a = false) ∧
            target.world next = target.world state ∧
            target.exitStatus next = target.exitStatus state :=
  RV.leave_runs spec

end Millipede.RV32
