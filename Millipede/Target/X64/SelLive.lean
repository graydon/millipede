module

public import Millipede.Backend.Liveness
public import Millipede.Backend.X64Regs

/-!
# Liveness for selection

A pattern that borrows a register, such as `rax` and `rdx` for a division, gives it back only
when its value is still needed, because the machine model is stuck on reading a register whose
value is undefined, such as a caller-saved register after a call. Selection therefore computes
which locations are live after each instruction, with the liveness of `Millipede.Backend`, and
checks the result instead of trusting it.

`liveInfo` gives the locations live before each instruction, and `LiveInfo.check` refuses a
function when the result is not closed under the flow of the code, when a location other than a
parameter is live at entry, or when a register that a call destroys is live after the call
without being one of its results. On a function that passes the check, every location live at an
instruction holds a value the function computed, so the selected code never reads an undefined
register.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)
open Millipede.Backend (usesOf defsOf successors)

/-- The number that liveness uses for a location: the register's encoding number, and 16 plus
the slot number for a spill slot. Distinct locations get distinct numbers. -/
def locIndex : Loc Reg → Nat
  | .reg r => r.num
  | .stack n => 16 + n

/-- An operand with its location numbered. -/
def operandIndex : Lin.Operand (Loc Reg) → Lin.Operand Nat
  | .loc l => .loc (locIndex l)
  | .imm value => .imm value

/-- An instruction with its locations numbered. -/
def instrIndex : Lin.Instr (Loc Reg) → Lin.Instr Nat
  | .mov dst src => .mov (locIndex dst) (operandIndex src)
  | .bin dst op lhs rhs => .bin (locIndex dst) op (operandIndex lhs) (operandIndex rhs)
  | .frameAddr dst offset => .frameAddr (locIndex dst) offset
  | .load dst width addr offset => .load (locIndex dst) width (operandIndex addr) offset
  | .store width addr offset src => .store width (operandIndex addr) offset (operandIndex src)
  | .call sym args dsts => .call sym (args.map operandIndex) (dsts.map locIndex)
  | .syscall args dst => .syscall (args.map operandIndex) (locIndex dst)
  | .label l => .label l
  | .jmp l => .jmp l
  | .jnz cond l => .jnz (operandIndex cond) l
  | .jcmp cmp lhs rhs l => .jcmp cmp (operandIndex lhs) (operandIndex rhs) l
  | .ret vals => .ret (vals.map operandIndex)
  | .tick n => .tick n

/-- The liveness of one function. This is data: the numbered code and the numbered locations
live before each of its instructions. -/
structure LiveInfo where
  /-- the code with its locations numbered -/
  code : List (Lin.Instr Nat)
  /-- the locations live before each instruction, by index -/
  before : List (List Nat)

/-- The liveness of a Lin function after register allocation. -/
def liveInfo (fn : Lin.Fn (Loc Reg)) : LiveInfo :=
  let code := fn.code.map instrIndex
  { code, before := Backend.liveness code }

/-- The locations live before the instruction at `pc`. -/
def LiveInfo.liveBefore (info : LiveInfo) (pc : Nat) : List Nat :=
  info.before.getD pc []

/-- The locations live after the instruction `instr` at `pc`: those live before one of its
successors. -/
def LiveInfo.liveAfter (info : LiveInfo) (pc : Nat) (instr : Lin.Instr Nat) : List Nat :=
  (successors info.code pc instr).flatMap info.liveBefore

/-- Whether a register is live after the instruction at `pc`. -/
def LiveInfo.regLiveAfter (info : LiveInfo) (pc : Nat) (r : Reg) : Bool :=
  match info.code[pc]? with
  | some instr => (info.liveAfter pc instr).contains r.num
  | none => false

/-- The first fault of the liveness of the instruction `instr` at `pc`, if any: a location it
reads that is not live before it, a location live after it that it does not write and that is not
live before it, or a register a call destroys that is live after the call and not one of its
results. -/
def LiveInfo.faultAt (info : LiveInfo) (pc : Nat) (instr : Lin.Instr Nat) : Option String :=
  let before := info.liveBefore pc
  let after := info.liveAfter pc instr
  if (usesOf instr).any (!before.contains ·) then
    some s!"liveness misses a location instruction {pc} reads"
  else if after.any (fun l => !(defsOf instr).contains l && !before.contains l) then
    some s!"liveness is not closed at instruction {pc}"
  else match instr with
    | .call sym _ dsts =>
      if after.any (fun l => (Backend.x64Regs.callerSaved.map Reg.num).contains l &&
          !dsts.contains l) then
        some s!"a register that the call of {sym} at instruction {pc} destroys is live after it"
      else none
    | _ => none

/-- Check the liveness of a function: closed under the flow of the code, nothing but parameters
live at entry, and no register a call destroys live after the call unless the call writes it. -/
def LiveInfo.check (info : LiveInfo) (params : List (Loc Reg)) : Option String :=
  let entry := info.liveBefore 0
  if entry.any (!(params.map locIndex).contains ·) then
    some "a location other than a parameter is live at entry"
  else (info.code.zipIdx.filterMap fun (instr, pc) => info.faultAt pc instr).head?

end Millipede.X64
