module

public import Millipede.Target.A64.Select
meta import Millipede.Target.A64.Select

/-!
# The system-call pattern on the AArch64 model

The pattern of a system call saves only the registers of the save order that are live after it,
because the model is stuck on a store of a register that holds no value. `earlierSyscall` rebuilds
the pattern that saved every register of the save order, and the guards run it and the current
pattern on the model, up to the trap, for `exit` with the word in `x0`. From an entry where only
`x0` and `sp` hold values, the earlier pattern is stuck at the store of `x1` and the current one
reaches the trap. From an entry where every register of the save order holds a value, the earlier
pattern reaches it too.

Making `Backend.SelKit.syscallKept` keep the whole save order makes the current pattern the
earlier one, and the second guard fails. The last guard runs a load at an offset beyond the scaled
field of `ldr`.
-/

@[expose] public section

namespace Millipede.Tests.A64Syscall

open Millipede.Lin (Loc)
open Millipede.A64

/-- A function that ends the process with the word it is called with in `x0`. -/
def quit : Lin.Fn (Loc Reg) :=
  { name := "quit", params := [.reg .x0], results := 0, dataBytes := 0, stackSlots := 0,
    code := [.syscall [.imm 60, .loc (.reg .x0)] (.reg .x0), .ret []] }

/-- The selection context of `quit`. -/
def ctx : SelCtx := kit.ctxOf quit

/-- The pattern of the system call that saved every register of the save order before the call
and loaded each back after it. -/
def earlierSyscall (args : List Src) (dst : Spot) : Except String (List Instr) := do
  let setup ← kit.syscallSetup ctx args
  return kit.saveOrder.flatMap (fun r => moveTo (.slot (kit.saveOffset ctx r)) (.loc (.reg r))) ++
    setup ++ [kit.trap] ++ kit.trapPost ++
    kit.saveOrder.flatMap (fun r => moveTo (.reg r) (.loc (.slot (kit.saveOffset ctx r)))) ++
    moveTo dst (.loc (.reg kit.resultScratch))

/-- The system call of `quit` as `selectInstr` sees it. -/
def args : List Src := [.imm 60, .loc (.reg .x0)]

/-- The state after running instructions on the model up to the first trap, or `none` when one of
them is stuck. -/
def runToTrap (state : MachState) : List Instr → Option MachState
  | [] => some state
  | .svc :: _ => some state
  | instr :: rest => (execBasic state state.pc instr).bind (runToTrap · rest)

/-- An entry with `sp` at a multiple of 16 inside a writable stack, the registers of `defined`
holding values and every other register none. -/
def entry (defined : List Reg) : MachState :=
  { regs := fun r => if r = .sp then some 0x8000 else if r ∈ defined then some 3 else none,
    pc := 0, flags := Flags.undefined, world := [],
    mem := { bytes := fun _ => 0, regions := [{ base := 0x7000, size := 0x2000, writable := true }] } }

/-- Whether code reaches the trap from an entry. -/
def reachesTrap (code : Except String (List Instr)) (state : MachState) : Bool :=
  match code with
  | .ok instrs => (runToTrap state instrs).isSome
  | .error _ => false

#guard !reachesTrap (earlierSyscall args (.reg .x0)) (entry [.x0])
#guard reachesTrap (kit.selectSyscall ctx 0 args (.reg .x0)) (entry [.x0])
#guard reachesTrap (earlierSyscall args (.reg .x0)) (entry saveOrder)

/-! ## A load at an offset beyond the scaled field

A load whose address is in a spill slot brings the address into `x16`, and an offset the scaled
field of `ldr` cannot hold is built in `x17` and added to it. Building the offset in `x16` as well
overwrote the address, and the guard below, which loads the word at `0x7100 + 40000` through an
address in the frame word at `sp + 8`, then fails. -/

/-- A state whose frame word at `sp + 8` holds `0x7100`, with the byte `7` at `0x7100 + 40000`. -/
def farEntry : MachState :=
  { entry [] with
    mem := { bytes := fun a => if a = 0x8008 then 0x00 else if a = 0x8009 then 0x71
               else if a = 0x7100 + 40000 then 7 else 0,
             regions := [{ base := 0x7000, size := 0x20000, writable := true }] } }

#guard (runToTrap farEntry (selectLoad (.reg .x0) .w8 (.loc (.slot 8)) 40000)).bind
  (·.regs .x0) == some 7

end Millipede.Tests.A64Syscall
