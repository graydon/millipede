module

public import Millipede.Backend.Liveness

/-!
# Liveness for selection

A pattern that borrows a register gives it back only when its value is still needed, because a
machine model is stuck on reading an undefined register, such as a caller-saved register after a
call. Selection numbers the locations of a function, computes their liveness with `liveness`, and
checks the result with `LiveInfo.check`, so on a function that passes, every location live at an
instruction holds a value the function computed.
-/

namespace Millipede.Backend

open Millipede.Lin (Loc)
variable {R : Type}

/-- The number that liveness uses for a location: the register's number below `regCount`, and
`regCount` plus the slot number for a spill slot. Distinct locations get distinct numbers when
the register numbers are distinct and below `regCount`. -/
@[expose]
public def locIndex (regNum : R → Nat) (regCount : Nat) : Loc R → Nat
  | .reg r => regNum r
  | .stack n => regCount + n

/-- An operand with its location numbered. -/
@[expose]
public def operandIndex (index : Loc R → Nat) : Lin.Operand (Loc R) → Lin.Operand Nat
  | .loc l => .loc (index l)
  | .imm value => .imm value

/-- An instruction with its locations numbered. -/
@[expose]
public def instrIndex (index : Loc R → Nat) : Lin.Instr (Loc R) → Lin.Instr Nat
  | .mov dst src => .mov (index dst) (operandIndex index src)
  | .bin dst op lhs rhs => .bin (index dst) op (operandIndex index lhs) (operandIndex index rhs)
  | .frameAddr dst offset => .frameAddr (index dst) offset
  | .load dst width addr offset => .load (index dst) width (operandIndex index addr) offset
  | .store width addr offset src =>
    .store width (operandIndex index addr) offset (operandIndex index src)
  | .loadIdx dst width base idx scale offset =>
    .loadIdx (index dst) width (operandIndex index base) (operandIndex index idx) scale offset
  | .storeIdx width base idx scale offset src =>
    .storeIdx width (operandIndex index base) (operandIndex index idx) scale offset
      (operandIndex index src)
  | .call sym args dsts cCall => .call sym (args.map (operandIndex index)) (dsts.map index) cCall
  | .syscall args dst => .syscall (args.map (operandIndex index)) (index dst)
  | .label l => .label l
  | .jmp l => .jmp l
  | .jnz cond l => .jnz (operandIndex index cond) l
  | .jcmp cmp lhs rhs l => .jcmp cmp (operandIndex index lhs) (operandIndex index rhs) l
  | .ret vals => .ret (vals.map (operandIndex index))
  | .tick n => .tick n

/-- The liveness of one function. This is data: the numbered code and the numbered locations
live before each of its instructions. -/
public structure LiveInfo where
  /-- the code with its locations numbered -/
  code : List (Lin.Instr Nat)
  /-- the locations live before each instruction, by index -/
  before : List (List Nat)

/-- The liveness of a function whose locations `index` numbers. -/
@[expose]
public def LiveInfo.ofFn (index : Loc R → Nat) (fn : Lin.Fn (Loc R)) : LiveInfo :=
  let code := fn.code.map (instrIndex index)
  { code, before := liveness code }

/-- The locations live before the instruction at `pc`. -/
@[expose]
public def LiveInfo.liveBefore (info : LiveInfo) (pc : Nat) : List Nat :=
  info.before.getD pc []

/-- The locations live after the instruction `instr` at `pc`: those live before one of its
successors. -/
@[expose]
public def LiveInfo.liveAfter (info : LiveInfo) (pc : Nat) (instr : Lin.Instr Nat) : List Nat :=
  (successors info.code pc instr).flatMap info.liveBefore

/-- Whether the location numbered `n` is live after the instruction at `pc`. -/
@[expose]
public def LiveInfo.liveAfterAt (info : LiveInfo) (pc n : Nat) : Bool :=
  match info.code[pc]? with
  | some instr => (info.liveAfter pc instr).contains n
  | none => false

/-- The first fault of the liveness of the instruction `instr` at `pc`, if any: a location it
reads that is not live before it, a location live after it that it does not write and that is not
live before it, or a location numbered in `clobbered`, which a call destroys, that is live after
the call and not one of its results. -/
@[expose]
public def LiveInfo.faultAt (info : LiveInfo) (clobbered : List Nat) (pc : Nat)
    (instr : Lin.Instr Nat) : Option String :=
  let before := info.liveBefore pc
  let after := info.liveAfter pc instr
  if (usesOf instr).any (!before.contains ·) then
    some s!"liveness misses a location instruction {pc} reads"
  else
    if after.any (fun l => !(defsOf instr).contains l && !before.contains l) then
      some s!"liveness is not closed at instruction {pc}"
    else
      match instr with
      | .call sym _ dsts _ =>
        if after.any (fun l => clobbered.contains l && !dsts.contains l) then
          some s!"a register that the call of {sym} at instruction {pc} destroys is live after it"
        else none
      | _ => none

/-- Check the liveness of a function: closed under the flow of the code, nothing but the
parameters `params` live at entry, and no location of `clobbered` live after a call unless the
call writes it. -/
@[expose]
public def LiveInfo.check (info : LiveInfo) (clobbered params : List Nat) : Option String :=
  let entry := info.liveBefore 0
  if entry.any (!params.contains ·) then some "a location other than a parameter is live at entry"
  else (info.code.zipIdx.filterMap fun (instr, pc) => info.faultAt clobbered pc instr).head?

end Millipede.Backend
