module

public import Millipede.Compile.Asm
public import Millipede.Target.Abi
public import Millipede.Target.CallArgs
public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# The operations a selector builds its code from

`Ops` names the operations an ISA's selected code for the frame-local Lin instructions is made
of, and `CallOps` names the pieces its call and return code is made of. The builders here put
these pieces together into the blocks of a call and of a return, so a selector that selects
these blocks is the selector the shared proofs of calls and returns speak about.

A call block saves the caller's location registers that the call must keep into the callee's
frame, stores the memory arguments while the caller's registers still hold its values, loads the
preserved register arguments, runs the parallel move of the caller-saved register arguments that
sit in caller-saved registers, loads the other caller-saved ones and transfers control to the
callee. A return block puts the returned words into the result registers, restores the caller's
location registers from the running frame, frees the frame and returns, and the caller's code
after the call moves each returned word to its location.
-/

namespace Millipede.Sel

open Flat (Operand BinOp)

/-- The operations that an ISA's selected code for frame-local instructions is made of. -/
structure Ops (A : Asm.Arch) where
  Reg : Type
  deq : DecidableEq Reg := by infer_instance
  get : A.isa.Regs → Reg → UInt64
  r0 : Reg
  r1 : Reg
  /-- An instruction without references, as an Asm instruction. -/
  op : A.isa.Instr → A.SInstr
  /-- Puts an operand into a given register. -/
  ld : Reg → Operand → List A.isa.Instr
  /-- Puts an operand into some register, and returns the code and the register. -/
  src : Reg → Operand → List A.isa.Instr × Reg
  /-- Puts a register into a location. -/
  st : Nat → Reg → List A.isa.Instr
  /-- Puts `n op m` into `binRes op d`. -/
  bin : BinOp → Reg → Reg → Reg → List A.isa.Instr
  binRes : BinOp → Reg → Reg
  /-- The registers besides the destination that `bin op` may destroy, such as a division's. -/
  binKill : BinOp → List Reg := fun _ => []
  /-- The register of register location `x`. -/
  preg : Nat → Reg
  /-- The address code of a `load` or `store` of the data address `o + off`, and its length
  once resolved. -/
  memX : Operand → UInt64 → List A.SInstr
  memXLen : Operand → UInt64 → Nat
  /-- The machine address that the accesses after `memX o off` reach in a register file. -/
  ea : A.isa.Regs → Operand → UInt64 → UInt64
  /-- Load from and store to the address that `memX o off` set up, at a width, into or from a
  register. -/
  ldW : Flat.Width → Reg → Operand → UInt64 → List A.isa.Instr
  stW : Flat.Width → Reg → Operand → UInt64 → List A.isa.Instr
  /-- An immediate form of `bin`, which puts `n op w` into `binRes op d`, where the ISA has one. -/
  binI : BinOp → Reg → Reg → UInt64 → Option (List A.isa.Instr)
  /-- An immediate form of `stW`, which stores `v` to the address `memX o off` set up, where the
  ISA has one. -/
  stI : Flat.Width → UInt64 → Operand → UInt64 → Option (List A.isa.Instr)
  /-- The registers `ld` may load and `st` may store, and the operand registers of `bin`. -/
  ldOk : Reg → Prop
  stOk : Reg → Prop
  binOk : Reg → Reg → Prop
  /-- An invariant of the states the code runs through. -/
  Ok : MState A.isa.Regs → Prop
  /-- The Linux system calls: the numbers and the registers of the number, the arguments and
  the result. -/
  nums : LinuxNums
  nrR : Reg
  argR : Nat → Reg
  res : Reg
  /-- The code of a system call, one symbolic instruction: the system-call instruction where the
  program enters the system itself, or a call of a routine that calls library code. -/
  trapSI : A.SInstr
  /-- The machine steps from `trapSI` to the instruction after it, at most, and to a halted state
  when the call is `exit`. -/
  sysSteps : Nat := 1
  exitSteps : Nat := 1
  /-- The bytes below `sp` that the system-call code may move `sp` into, such as a routine's
  frame. -/
  sysWin : Nat := 0
  /-- The oracles whose answers the system-call code reports as the system-call model does. -/
  oracleOk : Oracle → Prop := fun _ => True
  /-- The lengths of a `write` or `read` that the system-call code passes on whole. -/
  lenOk : Nat → Prop := fun _ => True
  /-- `mv d s` copies register `s` into `d`. -/
  mv : Reg → Reg → List A.isa.Instr
  /-- Puts the address of a symbol into a register, with the code's length once resolved. -/
  symA : Reg → String → List A.SInstr
  symLen : Nat
  /-- The code of `read(fd, slot x, 1)` between the descriptor and the trap, which clears the
  slot and sets up its address, the length and the number, and the code after the trap, which
  puts the call's value into `rdRes`. -/
  rdPre : Nat → List A.isa.Instr
  rdFix : Nat → List A.isa.Instr
  rdRes : Reg
  /-- The registers the system-call code overwrites besides the number, the arguments and the
  result, such as those x64's `syscall` writes. -/
  sysKill : List Reg := []

variable {A : Asm.Arch}

namespace Ops

instance (O : Ops A) : DecidableEq O.Reg := O.deq

/-- The place of operand `o` with `k` register locations: its register for a register location. -/
abbrev place (O : Ops A) (k : Nat) : Operand → Place O.Reg := Sel.place O.preg k

/-- The code of one move into a register: a copy from a register, or a load of an operand. -/
def emit (O : Ops A) : Place O.Reg × Place O.Reg → List A.isa.Instr
  | (.inl d, .inl r) => O.mv d r
  | (.inl d, .inr o) => O.ld d o
  | (.inr _, _) => []

end Ops

/-- The pieces of an ISA's call and return code over the operations `O`. A callee frame of `W`
words is addressed before the call, and the running frame's words after it. -/
structure CallOps (A : Asm.Arch) (O : Ops A) where
  /-- Sets up the addressing of a callee frame of `W` words. -/
  pre : Nat → List A.isa.Instr
  /-- Stores register `r` into word `x` of a callee frame of `W` words, after `pre W`. -/
  stC : Nat → Nat → O.Reg → List A.isa.Instr
  /-- Loads word `x` of a callee frame of `W` words into register `r`, after `pre W`. -/
  ldC : Nat → Nat → O.Reg → List A.isa.Instr
  /-- Loads word `x` of the running frame into register `r`. -/
  ldF : Nat → O.Reg → List A.isa.Instr
  /-- Puts the operand of a memory argument into some register. -/
  srcA : Operand → List A.isa.Instr × O.Reg
  /-- The transfer to function `g`. -/
  xfer : Nat → A.SInstr
  /-- Whether a function keeps its return address in a register instead of in its frame. -/
  leaf : Lin.Fn → Bool := fun _ => false
  /-- The entry sequence of a frame of `W` words, which saves the return address in the frame
  unless the flag says the function keeps it in a register. -/
  entry : Bool → Nat → List A.SInstr
  /-- Frees the running frame of `W` words and returns, through the return address saved in the
  frame or, when the flag holds, through the one kept in a register. -/
  tail : Bool → Nat → List A.isa.Instr
  /-- The register of returned word `i`, for `i < maxRet`. -/
  resR : Nat → O.Reg
  maxRet : Nat
  /-- The temporary of the parallel move of the caller-saved register arguments. -/
  tmpA : O.Reg
  /-- The temporary of the parallel moves of the returned words. -/
  tmpR : O.Reg
  /-- Sets up the addressing of the result stores into the locations from `d` on. -/
  resPre : Nat → List A.isa.Instr
  /-- Stores register `r` into the running frame's slot of location `x`, after `resPre d`. -/
  stR : Nat → Nat → O.Reg → List A.isa.Instr
  /-- The callee frame of `W` words at stack word `j'` is addressable, in region `lo`. -/
  CBase : Nat → Nat → Nat → A.isa.Regs → Prop
  /-- The registers `CBase` reads besides the stack pointer. -/
  cbRegs : List O.Reg
  /-- The machine is at the entry of a callee whose frame of `W` words will be at word `j'`, and
  the return address is `ra`. -/
  RaAt : Nat → Nat → Nat → MState A.isa.Regs → UInt64 → Prop
  /-- The result stores into the locations from `d` on of the frame at word `j` are
  addressable. -/
  RBase : Nat → Nat → Nat → A.isa.Regs → Prop

/-- The pieces of the caller's moves of the returned words into their locations after a call,
which every calling convention builds the same way. -/
structure ResOps (A : Asm.Arch) (O : Ops A) where
  /-- The register of returned word `i`, for `i < maxRet`. -/
  resR : Nat → O.Reg
  maxRet : Nat
  /-- The temporary of the parallel moves of the returned words. -/
  tmpR : O.Reg
  /-- Sets up the addressing of the result stores into the locations from `d` on. -/
  resPre : Nat → List A.isa.Instr
  /-- Stores register `r` into the running frame's slot of location `x`, after `resPre d`. -/
  stR : Nat → Nat → O.Reg → List A.isa.Instr
  /-- The result stores into the locations from `d` on of the frame at word `j` are
  addressable. -/
  RBase : Nat → Nat → Nat → A.isa.Regs → Prop

/-- The fuel of the result moves, which bounds their number: `n` moves and one more for each
cycle, of which there are at most `n / 2`. -/
def CallOps.resFuel (n : Nat) : Nat := n + n / 2

namespace ResOps

variable {O : Ops A} (RO : ResOps A O) (k c : Nat)

/-- The code of one move after a call into the locations from `d` on: a copy into a register, or
the store of a register into a slot. -/
def emitW (d : Nat) : Place O.Reg × Place O.Reg → List A.isa.Instr
  | (.inl r, .inl r') => O.mv r r'
  | (.inr (.slot x), .inl r) => RO.stR d x r
  | _ => []

/-- The caller's moves of the `n` returned words into the locations from `d` on, sequentialised
through `tmpR`. -/
def retW (d n : Nat) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl RO.tmpR) (CallOps.resFuel n) (Sel.resMoves RO.resR (O.place (k + c)) d 0 n)).map
    fun l => RO.resPre d ++ l.flatMap (RO.emitW d)

end ResOps

namespace CallOps

variable {O : Ops A} (CO : CallOps A O) (k c : Nat)

/-- The result-move pieces of `CO`. -/
def res : ResOps A O :=
  { resR := CO.resR, maxRet := CO.maxRet, tmpR := CO.tmpR, resPre := CO.resPre, stR := CO.stR,
    RBase := CO.RBase }

/-- Saves the `n` location registers from `x` on that `keep` names into the words from `x` on of
a callee frame of `W` words. -/
def saves (W : Nat) (keep : Nat → Bool) : Nat → Nat → List A.isa.Instr
  | _, 0 => []
  | x, n + 1 => (if keep x then CO.stC W x (O.preg x) else []) ++ saves W keep (x + 1) n

/-- Stores operand `o` into the callee frame word of location `x`, a slot of the callee. -/
def argMem (W x : Nat) (o : Operand) : List A.isa.Instr :=
  (CO.srcA o).1 ++ CO.stC W (x - c) (CO.srcA o).2

/-- Loads operand `o` into the register of location `x`. The preserved registers of the
locations below `n` are already overwritten by then, so an operand in one of them is read back
from its save word in the callee frame. -/
def argReg (W n x : Nat) : Operand → List A.isa.Instr
  | .slot y =>
    if y < k then
      if y < n then CO.ldC W y (O.preg x)
      else if y = x then [] else O.mv (O.preg x) (O.preg y)
    else if y < k + c then O.mv (O.preg x) (O.preg y)
    else CO.ldF (y - c) (O.preg x)
  | .imm w => O.ld (O.preg x) (.imm w)

/-- The memory arguments from location `x` on, each only when `ent` names its location. -/
def argMems (W : Nat) (ent : Nat → Bool) : Nat → List Operand → List A.isa.Instr
  | _, [] => []
  | x, o :: os => (if ent x then CO.argMem c W x o else []) ++ argMems W ent (x + 1) os

/-- The preserved register arguments from location `x` on, each only when `ent` names it. -/
def argRegs (W : Nat) (ent : Nat → Bool) : Nat → List Operand → List A.isa.Instr
  | _, [] => []
  | x, o :: os => (if ent x then CO.argReg k c W x x o else []) ++ argRegs W ent (x + 1) os

/-- The caller-saved register arguments from location `x` on that `ent` names and that are in no
caller-saved location, after the preserved registers below `n` are overwritten. -/
def cLoads (W n : Nat) (ent : Nat → Bool) : Nat → List Operand → List A.isa.Instr
  | _, [] => []
  | x, o :: os =>
    (if ent x && !isC k c o then CO.argReg k c W n x o else []) ++ cLoads W n ent (x + 1) os

/-- The sequential moves of the caller-saved register arguments in caller-saved registers, through
`tmpA`. -/
def cSeq (G : Nat) (args : List Operand) (ent : Nat → Bool) : Option (List (O.Reg × O.Reg)) :=
  PMove.seq CO.tmpA (2 * c + 1) (Sel.cMoves O.preg CO.tmpA k c ent k (cArgs k c G args))

/-- The call sequence before the transfer to a callee of `G` slots. It sets up the addressing of
the callee's frame, saves the preserved location registers below `min k G` that `keep` names,
stores the memory arguments, loads the preserved register arguments, and then the caller-saved
ones. Of the callee's locations it writes only those that `ent` names. -/
def callOps (G : Nat) (args : List Operand) (keep ent : Nat → Bool) : List A.isa.Instr :=
  CO.pre (frameW k c G) ++ CO.saves (frameW k c G) keep 0 (min k G) ++
    CO.argMems c (frameW k c G) ent (min (k + c) G) ((padArgs G args).drop (min (k + c) G)) ++
    CO.argRegs k c (frameW k c G) ent 0 ((padArgs G args).take (min k G)) ++
    ((CO.cSeq k c G args ent).getD []).flatMap (fun p => O.mv p.1 p.2) ++
    CO.cLoads k c (frameW k c G) (min k G) ent k (cArgs k c G args)

/-- The call sequence up to and including the transfer to `g`. -/
def callIs (g G : Nat) (args : List Operand) (keep ent : Nat → Bool) : List A.SInstr :=
  (CO.callOps k c G args keep ent).map O.op ++ [CO.xfer g]

/-- Restores the `n` location registers from `x` on from the running frame's words from `x` on. -/
def restores : Nat → Nat → List A.isa.Instr
  | _, 0 => []
  | x, n + 1 => CO.ldF x (O.preg x) ++ restores (x + 1) n

/-- The moves of the returned operands into the result registers, sequentialised through `tmpR`. -/
def retLd (os : List Operand) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl CO.tmpR) (2 * os.length + 1)
    (Sel.retMoves CO.resR (O.place (k + c)) 0 os)).map (·.flatMap O.emit)

/-- The block of a call to function `g`, whose code is `gf?`, with the argument words `args`, the
results going to the locations from `d` on, the save set `keep` and the callee's entry set
`ent`. -/
def callBlock (g : Nat) (args : List Operand) (d : Nat) (keep ent : Nat → Bool) :
    Option Lin.Fn → Except String (List A.SInstr × List (String × List UInt8))
  | none => .error "select: call to a missing function"
  | some gf =>
    if args.length ≤ gf.frame then
      match (CO.cSeq k c gf.frame args ent).isSome, CO.res.retW k c d gf.ret.length with
      | true, some rw => .ok (CO.callIs k c g gf.frame args keep ent ++ rw.map O.op, [])
      | _, _ => .error "select: no sequence for a parallel move of the arguments or results"
    else .error "select: more arguments than the callee's frame"

/-- The block of `ret` in function `fn`. -/
def retBlock (fn : Lin.Fn) : Except String (List A.SInstr × List (String × List UInt8)) :=
  match CO.retLd k c fn.ret with
  | none => .error "select: no sequence for the parallel move of the returned words"
  | some rl =>
    .ok ((rl ++ CO.restores 0 (min k fn.frame) ++ CO.tail (CO.leaf fn) (frameW k c fn.frame)).map O.op, [])

end CallOps

end Millipede.Sel
