module

public import Millipede.Target.SelOps

@[expose] public section

/-!
# Extern calls proved over an ISA's operations

The five extern calls a selector accepts are Linux system calls. An ISA's block for one loads
the descriptor and the other arguments into its ABI's argument registers and the call number into
`nrR`, runs the system-call code `trapSI`, and stores the result register `res` into the
destination location. The system-call code is one symbolic instruction: the system-call
instruction on Linux, or a call of a routine of the program that calls library code, which the
machine runs for at most `sysSteps` steps. `Ops.ExtLaws` states what the proofs need beyond
`Ops.Laws`:

* The ABI has the shape of `Abi.linux`, with the number and the arguments in `nrR` and `argR`.
  From a state at `trapSI` the machine runs to the instruction after it with the call's world,
  its memory up to the bytes the convention's `scr` names, and its result in `res`, keeping `sp`
  and every location register outside the system-call registers, as `Ops.SysCall` says. On the
  way `sp` may go down by up to `sysWin` bytes, and the law may hold only for the oracles of
  `oracleOk` and the lengths of `lenOk`, which every length the selector passes satisfies. A
  register copy `mv` and a symbol's address `symA` run as stated, where `symA` is `pc`-relative
  and so runs from where the code before it ends.
* The selector's blocks and counts for the five calls are built from `ldAll`, which loads
  operands into registers in order, `symA`, the data address `memA`, and the moves `memMv`.
* For `read(fd, buf, 1)`, whose buffer is the destination slot, `rdPre` clears the slot and points
  argument 1 at it before the call, and `rdFix` makes the call's value after it, which is the byte
  read when the result is 1 and `2^64 - 1` otherwise.

From these laws, this module proves the cases of `exit`, `write` of constant bytes, `write` and
`read` of a buffer in a live block, and the one-byte `read`, once for every ISA.
-/

namespace Millipede.Sel

open Flat (Operand)

variable {A : Asm.Arch}

namespace Ops

/-- Operands loaded into registers, in order. -/
def ldAll (O : Ops A) (L : List (O.Reg × Operand)) : List A.isa.Instr :=
  L.flatMap fun q => O.ld q.1 q.2

@[simp] theorem ldAll_nil (O : Ops A) : O.ldAll [] = [] := rfl

@[simp] theorem ldAll_cons (O : Ops A) (r : O.Reg) (o : Operand) (L : List (O.Reg × Operand)) :
    O.ldAll ((r, o) :: L) = O.ld r o ++ O.ldAll L := rfl

/-- The value at a place in registers `t`: a register's, or an operand's in frame `fr`. -/
def view (O : Ops A) (fr : Flat.Frame) (t : A.isa.Regs) : Place O.Reg → UInt64
  | .inl r => O.get t r
  | .inr o => o.eval fr

/-- A move that `emit` runs: into a register that `ld` may load, and from a register or from an
operand below `F` in no register location below `k`. -/
def EmitOk (O : Ops A) (k F : Nat) (p : Place O.Reg × Place O.Reg) : Prop :=
  (∃ d, p.1 = .inl d ∧ O.ldOk d) ∧ ∀ o, p.2 = .inr o → Lin.OpsBelow [o] F ∧ ∀ y, o = .slot y → k ≤ y

/-- The moves that set up a `write` or `read` of the `l` bytes at the address in `r0`: the
address into argument 1, the descriptor `o` into argument 0, `l` into argument 2 and the number
`n`. They form one parallel move, so an operand may already sit in an argument register. -/
def memMoves (O : Ops A) (k : Nat) (n : UInt64) (o l : Operand) : List (Place O.Reg × Place O.Reg) :=
  [(.inl (O.argR 1), .inl O.r0), (.inl (O.argR 0), O.place k o), (.inl (O.argR 2), O.place k l),
    (.inl O.nrR, .inr (.imm n))]

/-- The code of the moves of `memMoves`, sequentialised through `r1`, which runs once the address
of a `write` or `read` of a Lin buffer is in `r0`. It is `none` when `PMove.seq` refuses. -/
def memMv (O : Ops A) (k : Nat) (n : UInt64) (o l : Operand) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl O.r1) 9 (O.memMoves k n o l)).map fun ms => ms.flatMap O.emit

/-- The registers an extern call's code writes besides scratch registers: the number, the three
arguments, the result and the registers the system-call code overwrites. -/
def sysRegs (O : Ops A) : List O.Reg := [O.nrR, O.argR 0, O.argR 1, O.argR 2, O.res] ++ O.sysKill

/-- The registers of the locations `x < k` outside `S` hold the same values in `t'` as in `t`. -/
def KeepsExc (O : Ops A) (k : Nat) (S : List O.Reg) (t t' : A.isa.Regs) : Prop :=
  ∀ x, x < k → O.preg x ∉ S → O.get t' (O.preg x) = O.get t (O.preg x)

/-- No operand of `L` is in a register that `ldAll L` loads before it. -/
def NoClash (O : Ops A) (k : Nat) : List (O.Reg × Operand) → Prop
  | [] => True
  | q :: L => (∀ q' ∈ L, ∀ y, q'.2 = .slot y → y < k → O.preg y ≠ q.1) ∧ O.NoClash k L

end Ops

@[simp] theorem opsBelow_imm (w : UInt64) (F : Nat) : Lin.OpsBelow [.imm w] F := by
  simp [Lin.OpsBelow]

/-- Memory `m` after a system call whose own effect on memory is `mem'`: it arises from `mem'`
by stores and differs from it only on bytes that `S` names. -/
def SysMem (S : UInt64 → Prop) (mem' m : Memory) : Prop :=
  Memory.Frame mem' m ∧ ∀ y, ¬ S y → m.bytes y = mem'.bytes y

/-- Byte `y` is one of the `w` bytes below `sp`. -/
def SpBelow (w : Nat) (sp y : UInt64) : Prop := 0 < (sp - y).toNat ∧ (sp - y).toNat ≤ w

/-- The bytes that the system-call code made with stack pointer `sp` may write besides those the
call writes: those that the convention's `scr` names and the `sysWin` bytes below `sp`. -/
def Ops.SysScr (O : Ops A) (C : Conv A) (symTab : String → Option UInt64) (lo : Nat) (sp y : UInt64) :
    Prop :=
  C.scr symTab lo sp y ∨ SpBelow O.sysWin sp y

/-- A run of `n` machine steps from `t` at clock `c` to `t'` that changes memory only by stores
and keeps the register invariant, in which every state has its `sp` at most `w` bytes below
`t`'s, every state before the end is in `E` and `t'` has `t`'s `sp`. The runs of a block are
composed from segments. This is proof-only evidence. -/
structure SegE (abi : Abi A.isa) (oracle : Oracle) (C : Conv A) (symTab : String → Option UInt64) (w : Nat)
    (E : MState A.isa.Regs → Prop) (t : MState A.isa.Regs) (c n : Nat) (t' : MState A.isa.Regs) : Prop where
  /-- the steps, each state within the window below `t`'s `sp` and each state before the end in `E` -/
  leg : LegE abi oracle (SpWin w t) E t c n t'
  /-- the end has `t`'s `sp` -/
  sp : A.isa.sp t'.regs = A.isa.sp t.regs
  /-- memory changes only by stores -/
  frame : Memory.Frame t.mem t'.mem
  /-- the register invariant is kept -/
  regOk : C.regOk symTab t.regs → C.regOk symTab t'.regs
  /-- the return-address register is kept -/
  ra : C.ra t'.regs = C.ra t.regs

/-- A segment with no state before its end at a direct call. -/
abbrev Seg (abi : Abi A.isa) (oracle : Oracle) (C : Conv A) (symTab : String → Option UInt64) (w : Nat)
    (t : MState A.isa.Regs) (c n : Nat) (t' : MState A.isa.Regs) : Prop :=
  SegE abi oracle C symTab w NoCall t c n t'

theorem spWin_congr {w : Nat} {t t' x : MState A.isa.Regs} (h : A.isa.sp t'.regs = A.isa.sp t.regs)
    (hx : SpWin w t' x) : SpWin w t x := by
  unfold SpWin at hx ⊢; rw [← h]; exact hx

theorem SegE.trans {abi : Abi A.isa} {oracle : Oracle} {C : Conv A} {symTab : String → Option UInt64}
    {w : Nat} {E : MState A.isa.Regs → Prop} {t t' t'' : MState A.isa.Regs} {c n₁ n₂ : Nat}
    (h₁ : SegE abi oracle C symTab w E t c n₁ t') (h₂ : SegE abi oracle C symTab w E t' (c + n₁) n₂ t'') :
    SegE abi oracle C symTab w E t c (n₁ + n₂) t'' :=
  ⟨h₁.leg.trans (LegE.mono (fun _ hx => spWin_congr h₁.sp hx) (fun _ h => h) h₂.leg), h₂.sp.trans h₁.sp,
    h₁.frame.trans h₂.frame, fun h => h₂.regOk (h₁.regOk h), h₂.ra.trans h₁.ra⟩

theorem SegE.mono {abi : Abi A.isa} {oracle : Oracle} {C : Conv A} {symTab : String → Option UInt64}
    {w : Nat} {E E' : MState A.isa.Regs → Prop} {t t' : MState A.isa.Regs} {c n : Nat}
    (hE : ∀ x, E x → E' x) (h : SegE abi oracle C symTab w E t c n t') :
    SegE abi oracle C symTab w E' t c n t' :=
  ⟨h.leg.mono (fun _ h => h) hE, h.sp, h.frame, h.regOk, h.ra⟩

/-- What the system-call code leaves in a state `t'` that it reached from `t`, for a call whose own
memory, world and result are `mem'`, `w'` and `v`: `pc` after the code, the call's memory up to
the bytes that `O.SysScr` names, its world and its result in `res`, `sp` unchanged and the location
registers outside the system-call registers kept. -/
structure Ops.SysAfter (O : Ops A) (C : Conv A) (symTab : String → Option UInt64) (lo : Nat)
    (t t' : MState A.isa.Regs) (mem' : Memory) (w' : World) (v : UInt64) : Prop where
  pc : A.isa.pc t'.regs = A.isa.pc t.regs + UInt64.ofNat (Asm.seqSize A [O.trapSI])
  mem : SysMem (O.SysScr C symTab lo (A.isa.sp t.regs)) mem' t'.mem
  world : t'.world = w'
  res : O.get t'.regs O.res = v
  ok : O.Ok t'
  keeps : O.KeepsExc (C.k + C.c) O.sysRegs t.regs t'.regs

/-- A state `t` at the system-call code of a block: the block began at a related state `m`, the
code before the call changed memory only by stores and kept `sp`, and `trapSI` is at `pc`, with
references resolved by `refAddr`, which agrees with the symbol map. -/
structure Ops.TrapAt (O : Ops A) (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A)
    (symTab : String → Option UInt64) (lo N : Nat) (s : Lin.State) (m : MState A.isa.Regs) (fn : Lin.Fn)
    (f : Asm.Fn A) (a : UInt64) (j : Nat) (refAddr : Asm.Ref → Option UInt64) (t : MState A.isa.Regs) :
    Prop where
  rel : MatchAt C P AP symTab lo N s m fn f a j
  frame : Memory.Frame m.mem t.mem
  sp : A.isa.sp t.regs = A.isa.sp m.regs
  code : SeqAt t.mem refAddr (A.isa.pc t.regs) [O.trapSI]
  sym : ∀ x, refAddr (.sym x) = symTab x
  ok : O.Ok t
  halted : t.world.halted = false
  regOk : C.regOk symTab t.regs

/-- What the system-call code `O.trapSI` does under a Linux-shaped system-call model whose
registers are `R`, for an oracle of `O.oracleOk`. From a state at the code, in a program that `D`
selected, whose running frame is at least `O.sysWin` bytes above the bottom of the stack region,
the machine follows the call that the model's handler makes from that state. When the call halts
the world, the machine reaches a state with that world after `exitSteps` steps. Otherwise, when
the call's length, argument 2, satisfies `O.lenOk` and the call's buffer, the bytes from
argument 1 on that argument 2 counts, lies outside the bytes that `O.SysScr` names, it reaches the
instruction after the code after at least one and at most `sysSteps` steps. It arrives there
with the call's world, the call's memory up to the bytes that `O.SysScr` names, the call's result
`v` in `res`, `sp` unchanged, every location register outside the system-call registers kept, and
the register invariant kept. Every state of either run has its `sp` at most `O.sysWin` bytes
below the starting state's. -/
def Ops.SysCall (O : Ops A) (abi : Abi A.isa) (C : Conv A) (D : Selector A) (R : LinuxRegs A.isa) :
    Prop :=
  ∀ oracle (P : Lin.Prog) (AP : Asm.Prog A) (symTab : String → Option UInt64) (lo N : Nat) (s : Lin.State)
    (m : MState A.isa.Regs) (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat)
    (refAddr : Asm.Ref → Option UInt64) (t : MState A.isa.Regs) (mem' : Memory) (w' : World) (v : UInt64)
    (cy : Nat), O.oracleOk oracle → O.sysWin ≤ 8 * j → select D P = .ok AP →
    O.TrapAt C P AP symTab lo N s m fn f a j refAddr t →
    abi.trap oracle t = some { regs := R.setRet v t.regs, mem := mem', world := w' } →
    (w'.halted = true → ∃ t', LegE abi oracle (SpWin O.sysWin t) NoCall t cy O.exitSteps t' ∧
      t'.world = w') ∧
    (w'.halted = false → O.lenOk (R.arg 2 t.regs).toNat → (∀ i < (R.arg 2 t.regs).toNat,
        ¬ O.SysScr C symTab lo (A.isa.sp t.regs) (R.arg 1 t.regs + UInt64.ofNat i)) →
      ∃ n t', 0 < n ∧ n ≤ O.sysSteps ∧ Seg abi oracle C symTab O.sysWin t cy n t' ∧
        O.SysAfter C symTab lo t t' mem' w' v)

/-- The laws an ISA's system-call code satisfies beyond `Ops.Laws`. -/
structure Ops.ExtLaws (O : Ops A) (abi : Abi A.isa) (C : Conv A) (D : Selector A)
    (cnt : Lin.Prog → Lin.Fn → Lin.Instr → Nat) : Prop where
  linux : ∃ (pb : Nat) (st : UInt64) (er : UInt64 → UInt64 → A.isa.Regs) (R : LinuxRegs A.isa),
    abi = Abi.linux pb st er O.nums R ∧
    (∀ r, R.nr r = O.get r O.nrR) ∧ (∀ i r, i < 3 → R.arg i r = O.get r (O.argR i)) ∧
    O.SysCall abi C D R
  sys_pos : 0 < O.sysSteps ∧ 0 < O.exitSteps
  /-- The lengths of the calls the selector makes satisfy `O.lenOk`: the bytes of a `write` of
  constant bytes, a buffer within a live block of a selected `write` or `read`, and one
  byte. -/
  len_write : ∀ P i pc fn x o bs b d,
    D.instr P i pc fn (.ext "write" false x [.word o, .bytes bs]) = .ok (b, d) → O.lenOk bs.length :=
    by intros; trivial
  len_mem : ∀ P i pc fn x o p l b d,
    (D.instr P i pc fn (.ext "write" false x [.word o, .mem p l]) = .ok (b, d) ∨
      D.instr P i pc fn (.ext "read" false x [.word o, .outMem p l]) = .ok (b, d)) →
    ∀ n, n ≤ 2 ^ 47 → O.lenOk n := by intros; trivial
  len_one : O.lenOk 1 := by trivial
  nums : O.nums.read ≠ O.nums.exit ∧ O.nums.read ≠ O.nums.write ∧ O.nums.write ≠ O.nums.exit
  nodup : [O.nrR, O.argR 0, O.argR 1, O.argR 2].Nodup
  /-- The temporary of the moves of `memMv` is no system-call register. -/
  r1_sys : O.r1 ∉ O.sysRegs
  /-- The register of a one-byte `read`'s value is no location's. -/
  preg_rd : ∀ x, x < (C.k + C.c) → O.preg x ≠ O.rdRes
  /-- A location in a system-call register is a caller-saved one, which every extern call
  destroys. -/
  kill_sys : ∀ x, x < (C.k + C.c) → O.preg x ∈ O.sysRegs →
    C.k ≤ x ∧ ∀ sym nr y args, C.kill (.ext sym nr y args) x = true
  ld_nr : O.ldOk O.nrR
  ld_arg : ∀ i, i < 3 → O.ldOk (O.argR i)
  st_res : O.stOk O.res
  st_rd : O.stOk O.rdRes
  straight_mv : ∀ oracle d r, O.ldOk d → ∀ i ∈ O.mv d r, StraightC C abi oracle i
  run_mv : ∀ {oracle} {t : MState A.isa.Regs} {d r}, O.ldOk d → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (O.mv d r) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs d = O.get t.regs r ∧
      ∀ r', r' ≠ d → O.get t'.regs r' = O.get t.regs r'
  straight_rdPre : ∀ oracle x, ∀ i ∈ O.rdPre x, StraightC C abi oracle i
  straight_rdFix : ∀ oracle x, ∀ i ∈ O.rdFix x, StraightC C abi oracle i
  run_rdPre : ∀ {oracle P AP symTab lo N s m fn f a j} {t : MState A.isa.Regs} {x : Nat} {mz : Memory},
    MatchAt C P AP symTab lo N s m fn f a j → D.fnOk fn = true → C.k + C.c ≤ x → x < fn.frame →
    t.mem = m.mem → A.isa.sp t.regs = A.isa.sp m.regs → t.world.halted = false → O.Ok t →
    m.mem.writeWord (wa lo (j + x - C.slotB)) 8 0 = some mz →
    ∃ t', runIs abi oracle (O.rdPre x) t = some t' ∧ t'.mem = mz ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧ O.get t'.regs O.nrR = O.nums.read ∧
      O.get t'.regs (O.argR 1) = wa lo (j + x - C.slotB) ∧ O.get t'.regs (O.argR 2) = 1 ∧
      O.get t'.regs (O.argR 0) = O.get t.regs (O.argR 0) ∧
      O.KeepsExc (C.k + C.c) O.sysRegs t.regs t'.regs
  run_rdFix : ∀ {oracle P AP symTab lo N s m fn f a j} {t : MState A.isa.Regs} {x : Nat},
    MatchAt C P AP symTab lo N s m fn f a j → D.fnOk fn = true → C.k + C.c ≤ x → x < fn.frame →
    Region t.mem lo N → A.isa.sp t.regs = A.isa.sp m.regs → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (O.rdFix x) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      O.get t'.regs O.rdRes =
        (if O.get t.regs O.res = 1 then word t.mem lo (j + x - C.slotB) else UInt64.ofNat (2 ^ 64 - 1)) ∧
      O.KeepsExc (C.k + C.c) O.sysRegs t.regs t'.regs
  sel_exit : ∀ P i pc fn x o, D.instr P i pc fn (.ext "exit" true x [.word o]) =
    .ok ((O.ldAll [(O.argR 0, o), (O.nrR, .imm O.nums.exit)]).map O.op ++
      O.trapSI :: (O.st x O.res).map O.op, [])
  cnt_exit : ∀ P fn x o, cnt P fn (.ext "exit" true x [.word o]) =
    (O.ldAll [(O.argR 0, o), (O.nrR, .imm O.nums.exit)]).length + O.exitSteps
  sel_write : ∀ P i pc fn x o bs b d,
    D.instr P i pc fn (.ext "write" false x [.word o, .bytes bs]) = .ok (b, d) →
    bs.length < 2 ^ 32 ∧ d = [(dataSym i pc, bs)] ∧
      b = (O.ld (O.argR 0) o).map O.op ++ O.symA (O.argR 1) (dataSym i pc) ++
        ((O.ldAll [(O.argR 2, .imm (UInt64.ofNat bs.length)), (O.nrR, .imm O.nums.write)]).map O.op ++
          O.trapSI :: (O.st x O.res).map O.op)
  cnt_write : ∀ P fn x o bs, cnt P fn (.ext "write" false x [.word o, .bytes bs]) =
    (O.ld (O.argR 0) o).length + O.symLen +
      ((O.ldAll [(O.argR 2, .imm (UInt64.ofNat bs.length)), (O.nrR, .imm O.nums.write)]).length +
        O.sysSteps + (O.st x O.res).length)
  sel_writeMem : ∀ P i pc fn x o p l b d,
    D.instr P i pc fn (.ext "write" false x [.word o, .mem p l]) = .ok (b, d) →
      ∃ mv, O.memMv (C.k + C.c) O.nums.write o l = some mv ∧
        b = O.memAt p 0 ++ (mv.map O.op ++ O.trapSI :: (O.st x O.res).map O.op) ∧ d = []
  sel_readMem : ∀ P i pc fn x o p l b d,
    D.instr P i pc fn (.ext "read" false x [.word o, .outMem p l]) = .ok (b, d) →
      ∃ mv, O.memMv (C.k + C.c) O.nums.read o l = some mv ∧
        b = O.memAt p 0 ++ (mv.map O.op ++ O.trapSI :: (O.st x O.res).map O.op) ∧ d = []
  cnt_writeMem : ∀ P fn x o p l mv,
    (∃ i pc b d, D.instr P i pc fn (.ext "write" false x [.word o, .mem p l]) = .ok (b, d)) →
    O.memMv (C.k + C.c) O.nums.write o l = some mv →
    cnt P fn (.ext "write" false x [.word o, .mem p l]) =
      O.memLenAt p 0 + (mv.length + O.sysSteps + (O.st x O.res).length)
  cnt_readMem : ∀ P fn x o p l mv,
    (∃ i pc b d, D.instr P i pc fn (.ext "read" false x [.word o, .outMem p l]) = .ok (b, d)) →
    O.memMv (C.k + C.c) O.nums.read o l = some mv →
    cnt P fn (.ext "read" false x [.word o, .outMem p l]) =
      O.memLenAt p 0 + (mv.length + O.sysSteps + (O.st x O.res).length)
  /-- The buffer of a one-byte `read` is its destination slot, which is never a register
  location. -/
  sel_read : ∀ P i pc fn x o b d, D.instr P i pc fn (.ext "read" false x [.word o, .out 1]) =
    .ok (b, d) → (C.k + C.c) ≤ x ∧ d = [] ∧
      b = (O.ld (O.argR 0) o ++ O.rdPre x).map O.op ++
        O.trapSI :: (O.rdFix x ++ O.st x O.rdRes).map O.op
  cnt_read : ∀ P fn x o, cnt P fn (.ext "read" false x [.word o, .out 1]) =
    (O.ld (O.argR 0) o ++ O.rdPre x).length + O.sysSteps + (O.rdFix x ++ O.st x O.rdRes).length

namespace Ops

variable {own : Bool} {O : Ops A} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {cnt : Lin.Prog → Lin.Fn → Lin.Instr → Nat} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat} {w : Nat}

theorem KeepsExc.trans {k : Nat} {t₁ t₂ t₃ : A.isa.Regs} {S : List O.Reg}
    (h₁ : O.KeepsExc k S t₁ t₂) (h₂ : O.KeepsExc k S t₂ t₃) : O.KeepsExc k S t₁ t₃ :=
  fun x hx hS => (h₂ x hx hS).trans (h₁ x hx hS)

/-- A run that changes only registers of `L`, each in `S` or no location's, keeps the location
registers outside `S`. -/
theorem KeepsExc.of_regs {k : Nat} {t t' : A.isa.Regs} {S L : List O.Reg}
    (hL : ∀ r ∈ L, r ∈ S ∨ ∀ x, x < k → O.preg x ≠ r) (h : ∀ r, r ∉ L → O.get t' r = O.get t r) :
    O.KeepsExc k S t t' := fun x hx hS => h _ fun hm => by
  rcases hL _ hm with h' | h'
  · exact hS h'
  · exact h' x hx rfl

/-- An operand that reads no register of `S` reads the same value after a run that keeps the
location registers outside `S`. -/
theorem KeepsExc.op {k : Nat} {t t' : A.isa.Regs} {S : List O.Reg} (h : O.KeepsExc k S t t')
    {o : Operand} (ho : ∀ y, o = .slot y → y < k → O.preg y ∉ S) : O.KeepsOp k o t t' :=
  fun y hy hyk => h y hyk (ho y hy hyk)

theorem KeepsOp.imm {k : Nat} {t t' : A.isa.Regs} (w : UInt64) : O.KeepsOp k (.imm w) t t' :=
  fun _ h => by cases h

theorem Laws.straight_ldAll (hO : O.Laws abi C D cnt) (oracle : Oracle) :
    ∀ (L : List (O.Reg × Operand)), (∀ q ∈ L, O.ldOk q.1) → ∀ i ∈ O.ldAll L, StraightC C abi oracle i
  | [], _ => by simp
  | (r, o) :: L, h => by
    rw [ldAll_cons]
    exact List.forall_mem_append.2 ⟨hO.straight_ld oracle r o (h _ List.mem_cons_self),
      hO.straight_ldAll oracle L fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- `ldAll` into distinct registers, from a state with a related state's memory and stack pointer
in which each operand's register holds its value, leaves each register holding its operand and
every other register unchanged, when no operand reads a register loaded before it. -/
theorem Laws.run_ldAll (hO : O.Laws abi C D cnt) {oracle : Oracle} {s : Lin.State}
    {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) :
    ∀ (L : List (O.Reg × Operand)) {t : MState A.isa.Regs},
    (∀ q ∈ L, O.ldOk q.1 ∧ Lin.OpsBelow [q.2] fn.frame) → O.NoClash (C.k + C.c) L →
    (L.map Prod.fst).Nodup →
    t.mem = m.mem → A.isa.sp t.regs = A.isa.sp m.regs → t.world.halted = false → O.Ok t →
    (∀ q ∈ L, O.KeepsOp (C.k + C.c) q.2 m.regs t.regs) →
    ∃ t', runIs abi oracle (O.ldAll L) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      (∀ q ∈ L, O.get t'.regs q.1 = q.2.eval s.frame) ∧
      ∀ r, r ∉ L.map Prod.fst → O.get t'.regs r = O.get t.regs r
  | [], t, _, _, _, _, _, _, hOk, _ => ⟨t, rfl, rfl, rfl, rfl, hOk, by simp, fun _ _ => rfl⟩
  | (r, o) :: L, t, hL, hC, hnd, hm, hsp, hh, hOk, hK => by
    obtain ⟨t₁, h1, hm1, hw1, hsp1, hOk1, hv1, hk1⟩ := hO.run_ld (oracle := oracle) hM hok
      (hL _ List.mem_cons_self).1 (hL _ List.mem_cons_self).2 hm hsp hh hOk (hK _ List.mem_cons_self)
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨t₂, h2, hm2, hw2, hsp2, hOk2, hv2, hk2⟩ := hO.run_ldAll hM hok L
      (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hC.2 hnd.2 (hm1.trans hm) (hsp1.trans hsp)
      (hw1 ▸ hh) hOk1 fun q hq y hy hyk => by
        rw [hk1 _ (hC.1 q hq y hy hyk)]; exact hK q (List.mem_cons_of_mem _ hq) y hy hyk
    refine ⟨t₂, by rw [ldAll_cons, runIs_append, h1, Option.bind_some]; exact h2,
      hm2.trans hm1, hw2.trans hw1, hsp2.trans hsp1, hOk2, fun q hq => ?_, fun r' hr' => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · rw [hk2 _ hnd.1, hv1]
      · exact hv2 q hq
    · simp only [List.map_cons, List.mem_cons, not_or] at hr'
      rw [hk2 _ hr'.2, hk1 _ hr'.1]

/-! ## Parallel moves -/

/-- A register location below `k + c` holds its location's value in a related state. -/
theorem Laws.get_preg (hO : O.Laws abi C D cnt) {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    {y : Nat} (hy : y < C.k + C.c) (hF : y < fn.frame) : O.get m.regs (O.preg y) = s.frame y := by
  have := hM.locs y hF
  rw [ite_eq_left hy, hO.reg_get _ _ hy] at this
  exact this

/-- The place of an operand holds its value, when its register still holds the related state's. -/
theorem Laws.view_place (hO : O.Laws abi C D cnt) {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    {t : A.isa.Regs} {o : Operand} (ho : Lin.OpsBelow [o] fn.frame)
    (hk : O.KeepsOp (C.k + C.c) o m.regs t) :
    O.view s.frame t (O.place (C.k + C.c) o) = o.eval s.frame := by
  cases o with
  | imm w => rfl
  | slot y =>
    simp only [place, Sel.place]
    split
    · rename_i hy
      simp only [view, Operand.eval]
      rw [hk y rfl hy, hO.get_preg hM hy (ho y (by simp))]
    · rfl

/-- The place of an operand meets `EmitOk` as a source. -/
theorem emitOk_place {k F : Nat} {o : Operand} (ho : Lin.OpsBelow [o] F) :
    ∀ o', O.place k o = .inr o' → Lin.OpsBelow [o'] F ∧ ∀ y, o' = .slot y → k ≤ y := by
  intro o' h
  cases o with
  | imm w => cases h; exact ⟨ho, fun _ h => by cases h⟩
  | slot y =>
    simp only [place, Sel.place] at h
    split at h
    · cases h
    · cases h; exact ⟨ho, fun y' h => by cases h; omega⟩

theorem ExtLaws.straight_emit (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (oracle : Oracle)
    {k F : Nat} : ∀ (l : List (Place O.Reg × Place O.Reg)), (∀ p ∈ l, O.EmitOk k F p) →
      ∀ i ∈ l.flatMap O.emit, StraightC C abi oracle i
  | [], _ => by simp
  | p :: l, h => by
    rw [List.flatMap_cons]
    obtain ⟨⟨d, hd, hdk⟩, -⟩ := h p List.mem_cons_self
    refine List.forall_mem_append.2 ⟨?_, hE.straight_emit hO oracle l fun q hq =>
      h q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨p1, p2⟩ := p
    cases hd
    cases p2 with
    | inl r => exact hE.straight_mv oracle d r hdk
    | inr o => exact hO.straight_ld oracle d o hdk

/-- Running the moves `l` one after another leaves each register as `PMove.run` does to the view
of the starting registers. -/
theorem ExtLaws.run_emit (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) :
    ∀ (l : List (Place O.Reg × Place O.Reg)) {t : MState A.isa.Regs},
    (∀ p ∈ l, O.EmitOk (C.k + C.c) fn.frame p) →
    t.mem = m.mem → A.isa.sp t.regs = A.isa.sp m.regs → t.world.halted = false → O.Ok t →
    ∃ t', runIs abi oracle (l.flatMap O.emit) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      ∀ r, O.get t'.regs r = PMove.run (O.view s.frame t.regs) l (.inl r)
  | [], t, _, _, _, _, hOk => ⟨t, rfl, rfl, rfl, rfl, hOk, fun _ => rfl⟩
  | (p1, p2) :: l, t, hl, hm, hsp, hh, hOk => by
    obtain ⟨⟨d, hd, hdk⟩, hsrc⟩ := hl _ List.mem_cons_self
    simp only at hd hsrc; subst hd
    have one : ∃ t₁, runIs abi oracle (O.emit (.inl d, p2)) t = some t₁ ∧ t₁.mem = t.mem ∧
        t₁.world = t.world ∧ A.isa.sp t₁.regs = A.isa.sp t.regs ∧ O.Ok t₁ ∧
        O.view s.frame t₁.regs = PMove.step (O.view s.frame t.regs) (.inl d) p2 := by
      have fin : ∀ (t₁ : MState A.isa.Regs) (v : UInt64), v = O.view s.frame t.regs p2 →
          O.get t₁.regs d = v → (∀ r', r' ≠ d → O.get t₁.regs r' = O.get t.regs r') →
          O.view s.frame t₁.regs = PMove.step (O.view s.frame t.regs) (.inl d) p2 := by
        intro t₁ v hv h1 h2
        funext q
        cases q with
        | inl r =>
          simp only [PMove.step, view, Sum.inl.injEq]
          split
          · subst r; rw [h1, hv]; cases p2 <;> rfl
          · exact h2 r ‹_›
        | inr o => simp [PMove.step, view]
      cases p2 with
      | inl r =>
        obtain ⟨t₁, h1, h2, h3, h4, h5, h6, h7⟩ := hE.run_mv (oracle := oracle) (r := r) hdk hh hOk
        exact ⟨t₁, h1, h2, h3, h4, h5, fin t₁ _ rfl h6 h7⟩
      | inr o =>
        obtain ⟨hob, hoy⟩ := hsrc o rfl
        obtain ⟨t₁, h1, h2, h3, h4, h5, h6, h7⟩ := hO.run_ld (oracle := oracle) hM hok hdk hob hm hsp hh hOk
          fun y hy hyk => absurd (hoy y hy) (by omega)
        exact ⟨t₁, h1, h2, h3, h4, h5, fin t₁ _ rfl h6 h7⟩
    obtain ⟨t₁, h1, hm1, hw1, hsp1, hOk1, hv1⟩ := one
    obtain ⟨t', h2, hm2, hw2, hsp2, hOk2, hv2⟩ := hE.run_emit hO hM hok l
      (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (hm1.trans hm) (hsp1.trans hsp)
      (hw1 ▸ hh) hOk1
    refine ⟨t', by rw [List.flatMap_cons, runIs_append, h1, Option.bind_some, h2],
      hm2.trans hm1, hw2.trans hw1, hsp2.trans hsp1, hOk2, fun r => ?_⟩
    rw [hv2 r, hv1]; rfl

/-- The parallel move `ms` into registers, sequentialised by `PMove.seq` through `tmp`, leaves
every register but `tmp` as `PMove.par` does to the view of the starting registers. -/
theorem ExtLaws.run_seq (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {tmp : O.Reg}
    (htmp : O.ldOk tmp) {n : Nat} {ms l : List (Place O.Reg × Place O.Reg)}
    (hs : PMove.seq (.inl tmp) n ms = some l) (hms : ∀ p ∈ ms, O.EmitOk (C.k + C.c) fn.frame p)
    (hnd : (ms.map (·.1)).Nodup) (ht : ∀ p ∈ ms, p.1 ≠ .inl tmp) {t : MState A.isa.Regs}
    (hm : t.mem = m.mem) (hsp : A.isa.sp t.regs = A.isa.sp m.regs) (hh : t.world.halted = false)
    (hOk : O.Ok t) :
    (∀ p ∈ l, O.EmitOk (C.k + C.c) fn.frame p) ∧
    ∃ t', runIs abi oracle (l.flatMap O.emit) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ O.Ok t' ∧
      ∀ r, r ≠ tmp → O.get t'.regs r = PMove.par (O.view s.frame t.regs) ms (.inl r) := by
  have hl : ∀ p ∈ l, O.EmitOk (C.k + C.c) fn.frame p := fun p hp => by
    refine ⟨?_, fun o ho => ?_⟩
    · rcases PMove.seq_dst n hs p hp with h | ⟨q, hq, he⟩
      · exact ⟨tmp, h, htmp⟩
      · exact he ▸ (hms q hq).1
    · rcases PMove.seq_src n hs p hp with h | ⟨q, hq, he⟩
      · rw [h] at ho; cases ho
      · exact (hms q hq).2 o (he.trans ho)
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := hE.run_emit hO hM hok l hl hm hsp hh hOk
  exact ⟨hl, t', h1, h2, h3, h4, h5, fun r hr => by
    rw [h6, PMove.seq_run n hnd ht hs _ _ fun e => hr (Sum.inl.inj e)]⟩

/-! ## Runs of code placed in memory -/

/-- A sequence of straight-line instructions placed at the `pc` of a state runs one machine step
per instruction, keeps the stack pointer and leaves the `pc` where the sequence ends. -/
theorem run_ops (hO : O.Laws abi C D cnt) {asm : Asm.Assembler A} (hl : asm.Laws)
    (hil : A.isa.Laws) {oracle : Oracle} {is : List A.isa.Instr} {refAddr : Asm.Ref → Option UInt64}
    {p : UInt64} {t t' : MState A.isa.Regs} (cy : Nat) (hc : SeqAt t.mem refAddr p (is.map O.op))
    (hpc : A.isa.pc t.regs = p) (hwx : t.mem.WxorX) (hs : ∀ i ∈ is, StraightC C abi oracle i)
    (h : runIs abi oracle is t = some t') :
    (M abi).run oracle (t, cy) is.length = some (t', cy + is.length) ∧ Memory.Frame t.mem t'.mem ∧
      A.isa.pc t'.regs = p + UInt64.ofNat (Asm.seqSize A (is.map O.op)) ∧
      RunAll abi oracle (fun x => A.isa.sp x.regs = A.isa.sp t.regs) (t, cy) is.length := by
  obtain ⟨ins, code, hr, he, hcd⟩ := hc
  rw [hO.resolveAt_op] at hr; cases hr
  obtain ⟨h1, h2, -, h4, h5⟩ := run_straight (abi := abi) hil cy hwx he (by rw [hpc]; exact hcd)
    (fun i hi => (hs i hi).1) h
  refine ⟨h1, h2, ?_, h5⟩
  rw [h4, hpc, (Asm.resolveAt_size hl _ _ _ _ (hO.resolveAt_op (refAddr := refAddr) is p) he).1]

/-- The run of `run_ops` has every state before its end within the operations' code. -/
theorem run_ops_pcIn (hO : O.Laws abi C D cnt) {asm : Asm.Assembler A} (hl : asm.Laws)
    (hil : A.isa.Laws) {oracle : Oracle} {is : List A.isa.Instr} {refAddr : Asm.Ref → Option UInt64}
    {p : UInt64} {t t' : MState A.isa.Regs} (cy : Nat) (hc : SeqAt t.mem refAddr p (is.map O.op))
    (hpc : A.isa.pc t.regs = p) (hwx : t.mem.WxorX) (hs : ∀ i ∈ is, StraightC C abi oracle i)
    (h : runIs abi oracle is t = some t') :
    RunBefore abi oracle (PcIn p (Asm.seqSize A (is.map O.op))) (t, cy) is.length := by
  obtain ⟨ins, code, hr, he, hcd⟩ := hc
  rw [hO.resolveAt_op] at hr; cases hr
  have := run_straight_pcIn (abi := abi) hil cy hwx he (by rw [hpc]; exact hcd) (fun i hi => (hs i hi).1) h
  rw [← (Asm.resolveAt_size hl _ _ _ _ (hO.resolveAt_op (refAddr := refAddr) is p) he).1, ← hpc]
  exact this

/-- Straight-line code whose resolved instructions are at the `pc` of a state in W^X memory runs
as a segment that ends where the code does, and each state of it before its end is at no direct
call and within the code. -/
theorem seg_straightE {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {abi : Abi A.isa}
    {C : Conv A} {symTab : String → Option UInt64} {oracle : Oracle} {b : List A.SInstr}
    {is : List A.isa.Instr} {refAddr : Asm.Ref → Option UInt64} {t t' : MState A.isa.Regs} (cy : Nat)
    (hc : SeqAt t.mem refAddr (A.isa.pc t.regs) b)
    (hr : Asm.resolveAt A refAddr (A.isa.pc t.regs) b = some is) (hwx : t.mem.WxorX)
    (hs : ∀ i ∈ is, StraightC C abi oracle i) (h : runIs abi oracle is t = some t') {w : Nat} :
    SegE abi oracle C symTab w (fun x => NoCall x ∧ PcIn (A.isa.pc t.regs) (Asm.seqSize A b) x)
        t cy is.length t' ∧
      A.isa.pc t'.regs = A.isa.pc t.regs + UInt64.ofNat (Asm.seqSize A b) := by
  obtain ⟨ins, code, hr', he, hcd⟩ := hc
  rw [hr] at hr'; cases hr'
  obtain ⟨h1, h2, -, h4, h5⟩ := run_straight (abi := abi) hil cy hwx he hcd (fun i hi => (hs i hi).1) h
  have hsz := (Asm.resolveAt_size hl _ _ _ _ hr he).1
  have hin := run_straight_pcIn (abi := abi) hil cy hwx he hcd (fun i hi => (hs i hi).1) h
  rw [hsz] at hin
  exact ⟨⟨⟨h1, RunAll.mono (fun _ h => spWin_of_eq h) h5, (RunBefore.of_keep hil h1 h5).and hin⟩,
    h5 _ (Nat.le_refl _) _ h1, h2,
    runIs_regOk hs h, runIs_ra hs h⟩, by rw [h4, hsz]⟩

/-- `seg_straightE` without the code's range. -/
theorem seg_straight {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {abi : Abi A.isa}
    {C : Conv A} {symTab : String → Option UInt64} {oracle : Oracle} {b : List A.SInstr}
    {is : List A.isa.Instr} {refAddr : Asm.Ref → Option UInt64} {t t' : MState A.isa.Regs} (cy : Nat)
    (hc : SeqAt t.mem refAddr (A.isa.pc t.regs) b)
    (hr : Asm.resolveAt A refAddr (A.isa.pc t.regs) b = some is) (hwx : t.mem.WxorX)
    (hs : ∀ i ∈ is, StraightC C abi oracle i) (h : runIs abi oracle is t = some t') {w : Nat} :
    Seg abi oracle C symTab w t cy is.length t' ∧
      A.isa.pc t'.regs = A.isa.pc t.regs + UInt64.ofNat (Asm.seqSize A b) :=
  let ⟨S, hpc⟩ := seg_straightE hl hil cy hc hr hwx hs h (w := w); ⟨S.mono fun _ h => h.1, hpc⟩

/-- One instruction placed in memory takes at least one byte. -/
theorem seqAt_one_pos {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {mem : Memory}
    {refAddr : Asm.Ref → Option UInt64} {p : UInt64} {si : A.SInstr} (h : SeqAt mem refAddr p [si]) :
    0 < Asm.seqSize A [si] := by
  obtain ⟨ins, code, hr, he, -⟩ := h
  obtain ⟨i', is', -, -, rfl⟩ := Asm.resolveAt_cons_inv hr
  obtain ⟨e, es, hei, -, rfl⟩ := Asm.encodeAll_cons_inv he
  have := (hil.encode_length i' e hei).1
  rw [← (Asm.resolveAt_size hl _ _ _ _ hr he).1]; simp; omega

/-- A run of at most one step with no state before its end at a direct call has its only such
state, its first, in the `len` bytes from its `pc` when `len` is positive. A system call whose
code is one instruction runs so. -/
theorem _root_.Millipede.Sel.RunBefore.ownOne {abi : Abi A.isa} {oracle : Oracle} {own : Bool} {t : MState A.isa.Regs}
    {cy n len : Nat} (h : RunBefore abi oracle NoCall (t, cy) n) (hn : own = true → n ≤ 1)
    (hp : 0 < len) : RunBefore abi oracle (OwnIn own (A.isa.pc t.regs) len) (t, cy) n :=
  fun k hk u hu => ⟨h k hk u hu, fun ho => by
    obtain rfl : k = 0 := by have := hn ho; omega
    cases hu; exact ⟨0, hp, by simp⟩⟩

/-- A state in the `len` bytes from `base + k` lies in the `len'` bytes from `base` when the
first range ends within the second. -/
theorem _root_.Millipede.Sel.OwnIn.widen {own : Bool} {base : UInt64} {k len len' : Nat} {x : MState A.isa.Regs}
    (h : OwnIn own (base + UInt64.ofNat k) len x) (hle : k + len ≤ len') : OwnIn own base len' x :=
  ⟨h.1, fun ho => (h.2 ho).shift.mono hle⟩

/-- A segment that runs code of the `len` bytes from `base` has its states before its end in
`OwnIn` of every wider range. -/
theorem _root_.Millipede.Sel.SegE.ownIn {abi : Abi A.isa} {oracle : Oracle} {C : Conv A} {symTab : String → Option UInt64}
    {w : Nat} {own : Bool} {base : UInt64} {len len' : Nat} {t t' : MState A.isa.Regs} {c n : Nat}
    (h : SegE abi oracle C symTab w (fun x => NoCall x ∧ PcIn base len x) t c n t') (hle : len ≤ len') :
    SegE abi oracle C symTab w (OwnIn own base len') t c n t' :=
  h.mono fun _ h => ⟨h.1, fun _ => h.2.mono hle⟩

/-- A segment of at most one step from a state at a system-call instruction that lies at offset
`k` of a block of `len'` bytes has its states before its end in `OwnIn` of the block. -/
theorem _root_.Millipede.Sel.SegE.ownSys {abi : Abi A.isa} {oracle : Oracle} {C : Conv A} {symTab : String → Option UInt64}
    {w : Nat} {own : Bool} {base : UInt64} {k len len' : Nat} {t t' : MState A.isa.Regs} {c n : Nat}
    (h : Seg abi oracle C symTab w t c n t') (hn : own = true → n ≤ 1) (hp : 0 < len)
    (hpc : A.isa.pc t.regs = base + UInt64.ofNat k) (hle : k + len ≤ len') :
    SegE abi oracle C symTab w (OwnIn own base len') t c n t' :=
  ⟨⟨h.leg.run, h.leg.all, (RunBefore.ownOne h.leg.quiet hn hp).mono fun _ hx => (hpc ▸ hx).widen hle⟩,
    h.sp, h.frame, h.regOk, h.ra⟩

/-! ## The system calls -/

/-- On Linux, where the code of a system call is one system-call instruction `i`, `SysCall`
follows from what that instruction does: it runs the handler, writes the result where `res`
reads it and falls through in one step. -/
theorem SysCall.one {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws)
    {R : LinuxRegs A.isa} {i : A.isa.Instr} (hop : O.trapSI = O.op i)
    (hres : ∀ ρ a, A.resolve ρ a (O.op i) = some i) (h1 : O.sysSteps = 1) (h1' : O.exitSteps = 1)
    (hret : ∀ v r, O.get (R.setRet v r) O.res = v) (hs : ∀ oracle, StraightC C abi oracle i)
    (hrun : ∀ oracle (t t' : MState A.isa.Regs), O.Ok t → abi.trap oracle t = some t' →
      ∃ t'', A.isa.exec (abi.trap oracle) i (ilen i) t = some t'' ∧ t''.mem = t'.mem ∧
        t''.world = t'.world ∧ O.get t''.regs O.res = O.get t'.regs O.res ∧ O.Ok t'' ∧
        O.KeepsExc (C.k + C.c) O.sysRegs t.regs t''.regs) :
    O.SysCall abi C D R := by
  intro oracle P AP symTab lo N s m fn f a j ρ t mem' w' v cy _ _ _ hT h
  obtain ⟨t'', hx, hm, hw, hv, hOk, hK⟩ := hrun oracle t _ hT.ok h
  obtain ⟨ins, code, hr, hen, hc⟩ := hT.code
  rw [hop, Asm.resolveAt_cons_some (is := []) (hres ρ _) rfl] at hr; cases hr
  obtain ⟨e, es, he, hes, rfl⟩ := Asm.encodeAll_cons_inv hen
  cases hes
  have hlen := ilen_of (A := A) he
  obtain ⟨hpc, hsp⟩ := (hs oracle).1 t t'' hx
  have hst := step_exec abi hil (c := cy) hT.halted he (by simpa using hc) (hlen ▸ hx)
  have hL : LegE abi oracle (SpWin O.sysWin t) NoCall t cy 1 t'' :=
    LegE.one hst (spWin_of_eq rfl) (spWin_of_eq hsp) fun hh => callAt_of_step hil hh hst hsp
  have hsz := (Asm.resolveAt_size hl _ _ _ _ (Asm.resolveAt_cons_some (is := []) (hres ρ (A.isa.pc t.regs)) rfl) hen).1
  have hF := (hil.exec_respects (abi.trap oracle) i _ t t'' (abi.trap_respects oracle) hx).1
  refine ⟨fun _ => ⟨t'', h1' ▸ hL, hw⟩, fun _ _ _ => ⟨1, t'', Nat.one_pos, Nat.le_of_eq h1.symm,
    ⟨hL, hsp, hF, (hs oracle).2.1 symTab t t'' hx, (hs oracle).2.2 t t'' hx⟩, ?_,
    ⟨by rw [hm]; exact Memory.Frame.refl _, fun _ _ => by rw [hm]⟩, hw, by rw [hv, hret], hOk, hK⟩⟩
  rw [hpc, hop, ← hsz, hlen]; simp

/-- The system-call code with the number of `exit` halts the world after the call. -/
theorem ExtLaws.sys_exit (hE : O.ExtLaws abi C D cnt) (hsel : select D P = .ok AP) {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    {refAddr : Asm.Ref → Option UInt64} {t : MState A.isa.Regs}
    (hT : O.TrapAt C P AP symTab lo N s m fn f a j refAddr t) (hQ : O.oracleOk oracle) (hwin : O.sysWin ≤ 8 * j)
    (hn : O.get t.regs O.nrR = O.nums.exit) (cy : Nat) :
    ∃ t', LegE abi oracle (SpWin O.sysWin t) NoCall t cy O.exitSteps t' ∧
      t'.world = (t.world.call oracle ⟨"exit", [O.get t.regs (O.argR 0)], [], []⟩ true).2 := by
  obtain ⟨pb, st, er, R, rfl, hnr, harg, hS⟩ := hE.linux
  obtain ⟨h1, -⟩ := hS oracle P AP symTab lo N s m fn f a j refAddr t t.mem
    (t.world.ask oracle ⟨"exit", [O.get t.regs (O.argR 0)], [], []⟩ true).2
    (t.world.ask oracle ⟨"exit", [O.get t.regs (O.argR 0)], [], []⟩ true).1.result cy hQ hwin hsel hT
    (by simp [Abi.trap, Abi.linux, hnr, hn, harg 0 t.regs (by omega), Ne.symm hE.nums.1,
      Memory.writeAll, fitOut])
  obtain ⟨t', h1, h2⟩ := h1 (by simp [World.ask, hT.halted])
  exact ⟨t', h1, by rw [h2, World.ask_snd]⟩

/-- The system-call code with the number of `write` writes the bytes at argument 1, as many as
argument 2 says, and leaves the call's result in `res`. -/
theorem ExtLaws.sys_write (hE : O.ExtLaws abi C D cnt) (hsel : select D P = .ok AP) {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    {refAddr : Asm.Ref → Option UInt64} {t : MState A.isa.Regs}
    (hT : O.TrapAt C P AP symTab lo N s m fn f a j refAddr t) (hQ : O.oracleOk oracle) (hwin : O.sysWin ≤ 8 * j)
    {bs : List UInt8} (hn : O.get t.regs O.nrR = O.nums.write)
    (hlen : O.lenOk (O.get t.regs (O.argR 2)).toNat)
    (hrd : t.mem.read (O.get t.regs (O.argR 1)) (O.get t.regs (O.argR 2)).toNat = some bs)
    (hbuf : ∀ i < (O.get t.regs (O.argR 2)).toNat,
      ¬ O.SysScr C symTab lo (A.isa.sp t.regs) (O.get t.regs (O.argR 1) + UInt64.ofNat i)) (cy : Nat) :
    ∃ n t', 0 < n ∧ n ≤ O.sysSteps ∧ Seg abi oracle C symTab O.sysWin t cy n t' ∧ O.SysAfter C symTab lo t t' t.mem
      (t.world.call oracle ⟨"write", [O.get t.regs (O.argR 0)], [bs], []⟩ false).2
      (t.world.call oracle ⟨"write", [O.get t.regs (O.argR 0)], [bs], []⟩ false).1 := by
  obtain ⟨pb, st, er, R, rfl, hnr, harg, hS⟩ := hE.linux
  obtain ⟨-, hS2⟩ := hS oracle P AP symTab lo N s m fn f a j refAddr t t.mem
    (t.world.ask oracle ⟨"write", [O.get t.regs (O.argR 0)], [bs], []⟩ false).2
    (t.world.ask oracle ⟨"write", [O.get t.regs (O.argR 0)], [bs], []⟩ false).1.result cy hQ hwin hsel hT
    (by simp [Abi.trap, Abi.linux, hnr, hn, harg 0 t.regs (by omega), harg 1 t.regs (by omega),
      harg 2 t.regs (by omega), hrd, hE.nums.2.2, Ne.symm hE.nums.2.1, Memory.writeAll, fitOut])
  obtain ⟨n, t', hn0, hn1, h1, h2⟩ := hS2 (by simp [World.ask, hT.halted])
    (by rw [harg 2 t.regs (by omega)]; exact hlen)
    (by rw [harg 1 t.regs (by omega), harg 2 t.regs (by omega)]; exact hbuf)
  exact ⟨n, t', hn0, hn1, h1, h2.pc, h2.mem, by rw [h2.world, World.ask_snd], by rw [h2.res, World.ask_fst_nil],
    h2.ok, h2.keeps⟩

/-- The system-call code with the number of `read` writes at most argument 2 bytes into the
buffer at argument 1 and leaves the call's result in `res`. -/
theorem ExtLaws.sys_read (hE : O.ExtLaws abi C D cnt) (hsel : select D P = .ok AP) {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    {refAddr : Asm.Ref → Option UInt64} {t : MState A.isa.Regs}
    (hT : O.TrapAt C P AP symTab lo N s m fn f a j refAddr t) (hQ : O.oracleOk oracle) (hwin : O.sysWin ≤ 8 * j)
    {m' : Memory} (hn : O.get t.regs O.nrR = O.nums.read)
    (hlen : O.lenOk (O.get t.regs (O.argR 2)).toNat)
    (hw : t.mem.write (O.get t.regs (O.argR 1)) ((fitOut [(O.get t.regs (O.argR 2)).toNat]
      (t.world.ask oracle ⟨"read", [O.get t.regs (O.argR 0)], [], [(O.get t.regs (O.argR 2)).toNat]⟩
        false).1.bytesOut).headD []) = some m')
    (hbuf : ∀ i < (O.get t.regs (O.argR 2)).toNat,
      ¬ O.SysScr C symTab lo (A.isa.sp t.regs) (O.get t.regs (O.argR 1) + UInt64.ofNat i)) (cy : Nat) :
    ∃ n t', 0 < n ∧ n ≤ O.sysSteps ∧ Seg abi oracle C symTab O.sysWin t cy n t' ∧ O.SysAfter C symTab lo t t' m'
      (t.world.ask oracle ⟨"read", [O.get t.regs (O.argR 0)], [],
        [(O.get t.regs (O.argR 2)).toNat]⟩ false).2
      (t.world.ask oracle ⟨"read", [O.get t.regs (O.argR 0)], [],
        [(O.get t.regs (O.argR 2)).toNat]⟩ false).1.result := by
  obtain ⟨pb, st, er, R, rfl, hnr, harg, hS⟩ := hE.linux
  obtain ⟨-, hS2⟩ := hS oracle P AP symTab lo N s m fn f a j refAddr t m'
    (t.world.ask oracle ⟨"read", [O.get t.regs (O.argR 0)], [], [(O.get t.regs (O.argR 2)).toNat]⟩ false).2
    (t.world.ask oracle ⟨"read", [O.get t.regs (O.argR 0)], [],
      [(O.get t.regs (O.argR 2)).toNat]⟩ false).1.result cy hQ hwin hsel hT (by
      simp only [Abi.trap, Abi.linux, hnr, hn, harg 0 t.regs (by omega), harg 1 t.regs (by omega),
        harg 2 t.regs (by omega), hE.nums.1, hE.nums.2.1, ite_false, ite_true]
      rw [fitOut_single]
      simp only [Memory.writeAll, hw, Option.bind_some, Option.map_some])
  exact hS2 (by simp [World.ask, hT.halted]) (by rw [harg 2 t.regs (by omega)]; exact hlen)
    (by rw [harg 1 t.regs (by omega), harg 2 t.regs (by omega)]; exact hbuf)

/-- A byte that a system call made from a related state may write besides its own, one that the
convention's `scr` names or one of the `w` bytes below `sp`, is below the running frame and
writable, when the running frame is at least `w` bytes above the bottom of
the stack region. -/
theorem _root_.Millipede.Sel.MatchAt.scrAt {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn}
    {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {sp y : UInt64}
    {w : Nat} (hw : w ≤ 8 * j) (hsp : sp = A.isa.sp m.regs) (h : C.scr symTab lo sp y ∨ SpBelow w sp y) :
    y.toNat < lo + 8 * j ∧ m.mem.writable y = true := by
  rw [hsp, hM.sp] at h
  rcases h with h | ⟨h1, h2⟩
  · exact hM.scr j y h
  have hroom := matchAt_room hM
  have htop := hM.region.top
  have hwa : (wa lo j).toNat = lo + 8 * j := by
    simp only [wa, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub, hwa] at h1 h2
  have hy := y.toNat_lt
  have hy' : y.toNat = lo + (8 * j - (wa lo j - y).toNat) := by
    rw [UInt64.toNat_sub, hwa]; omega
  refine ⟨by omega, ?_⟩
  · have := (hM.region.rw (8 * j - (wa lo j - y).toNat) (by omega)).2
    rwa [← hy', UInt64.ofNat_toNat] at this

/-- A buffer of stack words at or above the running frame lies outside the bytes a system call
may write besides its own. -/
theorem _root_.Millipede.Sel.MatchAt.not_scr_stack {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn}
    {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {sp : UInt64}
    {w : Nat} (hw : w ≤ 8 * j) (hsp : sp = A.isa.sp m.regs) {k n : Nat} (hjk : j ≤ k) (hk : k < N)
    (hn : n ≤ 8) :
    ∀ i < n, ¬ (C.scr symTab lo sp (wa lo k + UInt64.ofNat i) ∨ SpBelow w sp (wa lo k + UInt64.ofNat i)) := by
  intro i hi hs
  have h := (hM.scrAt hw hsp hs).1
  have := hM.region.top
  rw [wa_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- A buffer of bytes that are not writable lies outside the bytes a system call may write
besides its own. -/
theorem _root_.Millipede.Sel.MatchAt.not_scr_ro {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn}
    {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {sp y : UInt64}
    {w : Nat} (hwj : w ≤ 8 * j) (hsp : sp = A.isa.sp m.regs) (hw : m.mem.writable y = false) :
    ¬ (C.scr symTab lo sp y ∨ SpBelow w sp y) := fun hs => by
  have := (hM.scrAt hwj hsp hs).2; rw [hw] at this; cases this

/-- The bytes that a system call writes besides its own are below the running frame, so memory
after the call agrees with the call's own memory on the stack words from the running frame up. -/
theorem _root_.Millipede.Sel.MatchAt.sysMem {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A} {symTab : String → Option UInt64}
    {lo N : Nat} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
    {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {sp : UInt64} {w : Nat} (hw : w ≤ 8 * j)
    (hsp : sp = A.isa.sp m.regs) {mem' m' : Memory}
    (hS : SysMem (fun y => C.scr symTab lo sp y ∨ SpBelow w sp y) mem' m') :
    ∀ i, j ≤ i → i < N → word m' lo i = word mem' lo i := by
  have htop := hM.region.top
  refine fun i hji hi => word_congr fun k hk => hS.2 _ fun hs => ?_
  have := (hM.scrAt hw hsp hs).1
  rw [wa_add] at this; simp only [UInt64.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this; omega

/-- Straight-line code at the start of a block runs from a related state as a segment, each state
of which before its end is at no direct call and within the code. -/
theorem seg_preE {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {oracle : Oracle}
    {s : Lin.State} {m t : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) {X rest : List A.SInstr} {pre : List A.isa.Instr}
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) (X ++ rest))
    (hr : Asm.resolveAt A (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) X = some pre)
    (hs : ∀ i ∈ pre, StraightC C abi oracle i) (hrun : runIs abi oracle pre m = some t) (c : Nat) :
    SegE abi oracle C symTab w
        (fun x => NoCall x ∧ PcIn (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A X) x)
        m c pre.length t ∧
      A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A X) := by
  obtain ⟨hc, -⟩ := seqAt_append hl hcode
  rw [← hM.rip] at hc hr ⊢
  exact seg_straightE hl hil c hc hr hM.wx hs hrun

/-- `seg_preE` without the code's range. -/
theorem seg_pre {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {oracle : Oracle}
    {s : Lin.State} {m t : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) {X rest : List A.SInstr} {pre : List A.isa.Instr}
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) (X ++ rest))
    (hr : Asm.resolveAt A (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) X = some pre)
    (hs : ∀ i ∈ pre, StraightC C abi oracle i) (hrun : runIs abi oracle pre m = some t) (c : Nat) :
    Seg abi oracle C symTab w m c pre.length t ∧
      A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A X) :=
  let ⟨S, hpc⟩ := seg_preE hl hil hM hcode hr hs hrun c; ⟨S.mono fun _ h => h.1, hpc⟩

/-- After a segment from a related state, the system-call code that follows in the block is at
`pc`, so the state is at the code. -/
theorem trapAt_of {asm : Asm.Assembler A} (hl : asm.Laws) {oracle : Oracle} {s : Lin.State}
    {m t : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) {X rest : List A.SInstr} {c n : Nat}
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      (X ++ O.trapSI :: rest)) {E : MState A.isa.Regs → Prop}
    (hS : SegE abi oracle C symTab w E m c n t)
    (hpc : A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A X))
    (hOk : O.Ok t) (hh : t.world.halted = false) :
    O.TrapAt C P AP symTab lo N s m fn f a j (f.refAddr symTab a) t ∧
      SeqAt t.mem (f.refAddr symTab a) (A.isa.pc t.regs + UInt64.ofNat (Asm.seqSize A [O.trapSI])) rest := by
  obtain ⟨-, hc⟩ := seqAt_append hl hcode
  obtain ⟨hc1, hc2⟩ := seqAt_append hl (xs := [O.trapSI]) (ys := rest) hc
  rw [← hpc] at hc1 hc2
  have fr : ∀ {p : UInt64} {b : List A.SInstr}, SeqAt m.mem (f.refAddr symTab a) p b →
      SeqAt t.mem (f.refAddr symTab a) p b :=
    fun h => by
      obtain ⟨ins, code, h1, h2, h3⟩ := h; exact ⟨ins, code, h1, h2, codeAt_frame hM.wx hS.frame _ _ h3⟩
  exact ⟨⟨hM, hS.frame, hS.sp, fr hc1, fun _ => rfl, hOk, hh, hS.regOk hM.regOk⟩, fr hc2⟩

/-- Straight-line code after the system-call code runs as a segment, each state of which before
its end is at no direct call and within the code. -/
theorem seg_postE {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {oracle : Oracle}
    {s : Lin.State} {m t t' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) {c n : Nat} {E : MState A.isa.Regs → Prop}
    (hS : SegE abi oracle C symTab w E m c n t) {p : UInt64} {Y rest : List A.SInstr} {is : List A.isa.Instr}
    (hc : SeqAt t.mem (f.refAddr symTab a) p (Y ++ rest)) (hpc : A.isa.pc t.regs = p)
    (hr : Asm.resolveAt A (f.refAddr symTab a) p Y = some is)
    (hs : ∀ i ∈ is, StraightC C abi oracle i) (hrun : runIs abi oracle is t = some t') :
    SegE abi oracle C symTab w (fun x => NoCall x ∧ PcIn p (Asm.seqSize A Y) x) t (c + n) is.length t' ∧
      A.isa.pc t'.regs = p + UInt64.ofNat (Asm.seqSize A Y) := by
  obtain ⟨hc1, -⟩ := seqAt_append hl hc
  rw [← hpc] at hc1 hr ⊢
  exact seg_straightE hl hil (c + n) hc1 hr (hS.frame.wxorx hM.wx) hs hrun

/-- `seg_postE` without the code's range. -/
theorem seg_post {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {oracle : Oracle}
    {s : Lin.State} {m t t' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) {c n : Nat} {E : MState A.isa.Regs → Prop}
    (hS : SegE abi oracle C symTab w E m c n t) {p : UInt64} {Y rest : List A.SInstr} {is : List A.isa.Instr}
    (hc : SeqAt t.mem (f.refAddr symTab a) p (Y ++ rest)) (hpc : A.isa.pc t.regs = p)
    (hr : Asm.resolveAt A (f.refAddr symTab a) p Y = some is)
    (hs : ∀ i ∈ is, StraightC C abi oracle i) (hrun : runIs abi oracle is t = some t') :
    Seg abi oracle C symTab w t (c + n) is.length t' ∧
      A.isa.pc t'.regs = p + UInt64.ofNat (Asm.seqSize A Y) :=
  let ⟨S, hpc'⟩ := seg_postE hl hil hM hS hc hpc hr hs hrun; ⟨S.mono fun _ h => h.1, hpc'⟩

/-! ## The cases -/

/-- A related state stays related when memory changes by stores that keep every stack word from
the running frame's first word up. This gives the relation at a machine state with the registers
of `m` and the memory of a later state, from which a block's last store is matched. -/
theorem _root_.Millipede.Sel.MatchAt.memKeep (hM : MatchAt C P AP symTab lo N s m fn f a j) {mem' : Memory}
    (hF : Memory.Frame m.mem mem') (hR : Region mem' lo N)
    (hwd : ∀ i, j ≤ i → i < N → word mem' lo i = word m.mem lo i) :
    MatchAt C P AP symTab lo N { s with mem := s.mem, frame := s.frame } { m with mem := mem' } fn f a j := by
  have hroom := hM.room
  have hdl := C.off_data fn
  have hB := framesB_blockOk hM.frames
  rw [calleeFn_eq hM.hfn] at hB
  exact matchAt_local hM rfl rfl rfl rfl hM.world hM.run (hF.wxorx hM.wx) hF hR hM.pc hM.rip hM.sp
    (blockOk_congr hB fn.data_le_dataW hF (fun i h1 h2 => hwd i (by omega) (by omega)) (fun _ _ => rfl))
    (fun y hy => by
      have h := hM.locs y hy
      by_cases hyk : y < C.k + C.c
      · simpa [hyk] using h
      · simp only [hyk, ite_false] at h ⊢
        have := C.slot_word fn y hy (by omega)
        rw [hwd _ (by omega) (by omega)]; exact h)
    (fun x _ hx' => hwd _ (by omega) (by omega)) (fun k hk hk' => hwd k (by omega) hk')
    (fun _ _ _ => rfl) hM.regOk (fun _ => rfl)

/-- A block that sets location `x` and destroys the locations of `C.kill ins` is matched when it
is code `X` followed by `post`, which is the store of `r` into `x`, or nothing when `x` is a
register location that `X` leaves `r = preg x` in. The code `X` must run as a segment from a
related state to a state that holds the value in `r`, has the next world and Lin heap, and keeps
every location register but `x` that is preserved or that `ins` does not destroy. The machine
reaches a state related to the next Lin state up to the destroyed locations, which the clobber
check shows dead after the instruction. -/
theorem sim_setE (hO : O.Laws abi C D cnt) {asm : Asm.Assembler A} (hl : asm.Laws)
    (hil : A.isa.Laws) {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hok : D.fnOk fn = true) {b : List A.SInstr} (hblk : f.blocks[s.pc]? = some b)
    {ins : Lin.Instr} (hi : fn.code[s.pc]? = some ins) {x : Nat} (hx : x < fn.frame)
    (hdef : ∀ y, RegAlloc.Live.defs P ins y = true → y = x) (hclob : ClobOk C P)
    (hsv : x < C.k → C.saves P s.fn x = true)
    {X : List A.SInstr} {post : List A.isa.Instr} {r : O.Reg}
    (hpost : (post = O.st x r ∧ O.stOk r) ∨ (x < C.k + C.c ∧ post = [] ∧ r = O.preg x))
    (hb : b = X ++ post.map O.op)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) b)
    {E : MState A.isa.Regs → Prop}
    (hE : ∀ x, NoCall x → PcIn (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A b) x → E x)
    {t : MState A.isa.Regs} {c n : Nat} (hS : SegE abi oracle C symTab w E m c n t)
    (hpc : A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A X))
    (hR : Region t.mem lo N)
    (hK : ∀ z, z < C.k + C.c → z ≠ x → (z < C.k ∨ C.kill ins z = false) →
      O.get t.regs (O.preg z) = O.get m.regs (O.preg z))
    {v : UInt64} {h' : Flat.Heap} {w' : World}
    {fr₁ : Flat.Frame} (hfr₁ : ∀ y, y ≠ x → fr₁ y = s.frame y)
    (hM₁ : MatchAt C P AP symTab lo N { s with mem := h', frame := fr₁ } { m with mem := t.mem } fn f a j)
    (hOk : O.Ok t)
    (hw : t.world = w') (hh : w'.halted = false) (hv : O.get t.regs r = v) :
    ∃ m', (M abi).run oracle (m, c) (n + post.length) = some (m', c + (n + post.length)) ∧
      (∃ s'', (C.flex P).R { s with pc := s.pc + 1, frame := s.frame.set x v, mem := h', world := w' } s'' ∧
        MatchAt C P AP symTab lo N s'' m' fn f a j) ∧
      RunAll abi oracle (SpWin w m) (m, c) (n + post.length) ∧
      RunBefore abi oracle E (m, c) (n + post.length) := by
  have hroom := hM.room
  have hsp := hS.sp
  have hdl := C.off_data fn
  -- the post store `post` changes at most the stack word of slot `x`, above the block
  obtain ⟨t2, h2, hw2, hF2, hwd2, hreg2, hx2, hs2⟩ : ∃ t2, runIs abi oracle post t = some t2 ∧
      t2.world = t.world ∧ Memory.Frame t.mem t2.mem ∧
      (∀ i, j ≤ i → i < N → ((C.k + C.c) ≤ x → i ≠ j + x - C.slotB) →
        word t2.mem lo i = word t.mem lo i) ∧
      (∀ z, z < C.k + C.c → z ≠ x → O.get t2.regs (O.preg z) = O.get t.regs (O.preg z)) ∧
      locVal C lo t2 j x = v ∧
      ∀ i ∈ post, StraightC C abi oracle i := by
    rcases hpost with ⟨rfl, hr⟩ | ⟨hxk, rfl, rfl⟩
    · by_cases hxk : x < C.k + C.c
      · obtain ⟨t2, h2, hm2, hw2, -, hv2, hk2⟩ := hO.run_stReg (oracle := oracle) (t := t) hxk hr (hw ▸ hh) hOk
        refine ⟨t2, h2, hw2, hm2 ▸ Memory.Frame.refl _, fun i _ _ _ => by rw [hm2],
          fun z hz hzx => hk2 _ fun he => hzx (hO.preg_inj z x hz hxk he), ?_,
          hO.straight_st oracle x r hr⟩
        simp only [locVal, hxk, ite_true, hO.reg_get _ _ hxk, hv2, hv]
      · have hxs := C.slot_word fn x hx (by omega)
        have hroom := hM.room
        have := C.off_data fn
        obtain ⟨mem', hwr, -, hF, hval, hrest⟩ := writeWord_wa hR (show j + x - C.slotB < N by omega)
          (O.get t.regs r)
        obtain ⟨t2, h2, hm2, hw2, -, hk2⟩ := hO.run_st (oracle := oracle) hM hok hr (by omega) hx hsp
          (hw ▸ hh) hOk hwr
        subst hm2
        refine ⟨t2, h2, hw2, hF, fun i _ hi h => hrest i hi (h (by omega)),
          fun z hz _ => hk2 z hz, ?_, hO.straight_st oracle x r hr⟩
        simp only [locVal, hxk, ite_false, hval, hv]
    · refine ⟨t, rfl, rfl, Memory.Frame.refl _, fun _ _ _ _ => rfl, fun _ _ _ => rfl, ?_, by simp⟩
      simp only [locVal, hxk, ite_true, hO.reg_get _ _ hxk, hv]
  have hcp : SeqAt t.mem (f.refAddr symTab a) (A.isa.pc t.regs) (post.map O.op ++ []) := by
    obtain ⟨-, ⟨ins, code, h1, h2, h3⟩⟩ := seqAt_append hl (hb ▸ hcode)
    rw [List.append_nil, hpc]; exact ⟨ins, code, h1, h2, codeAt_frame hM.wx hS.frame _ _ h3⟩
  obtain ⟨S2, hpc2⟩ := seg_post hl hil hM hS hcp rfl (hO.resolveAt_op _ _) hs2 h2
  -- the states of the post store lie in the block after `X`, so they are in `E`
  have hpostE : RunBefore abi oracle E (t, c + n) post.length := by
    obtain ⟨ins, code, hr', he, hcd⟩ := (seqAt_append hl hcp).1
    rw [hO.resolveAt_op] at hr'; cases hr'
    have hsz := (Asm.resolveAt_size hl _ _ _ _ (hO.resolveAt_op (refAddr := f.refAddr symTab a) _ (A.isa.pc t.regs)) he).1
    have hbs : Asm.seqSize A X + code.length = Asm.seqSize A b := by
      rw [hb, Asm.seqSize_append]; omega
    refine (S2.leg.quiet.and (run_straight_pcIn hil (c + n) (hS.frame.wxorx hM.wx) he hcd
      (fun i hi => (hs2 i hi).1) h2)).mono fun x ⟨h1, h2⟩ => hE x h1 ?_
    rw [hpc] at h2; exact hbs ▸ h2.shift
  have S := hS.trans ⟨⟨S2.leg.run, S2.leg.all, hpostE⟩, S2.sp, S2.frame, S2.regOk, S2.ra⟩
  have hL := hM₁.locs
  refine ⟨t2, S.leg.run, ?_, S.leg.all, S.leg.quiet⟩
  -- the step is matched from the intermediate relation `hM₁` at the memory before `post`
  exact sim_leg_kill
    (s' := { s with pc := s.pc + 1, frame := s.frame.set x v, mem := h', world := w' })
    hM₁ hi hclob hblk S.sp hF2
    (by rw [hpc2, hpc, hb, Asm.seqSize_append, UInt64.ofNat_add, UInt64.add_assoc])
    (S.regOk hM.regOk) (hw2.trans hw) hh rfl rfl rfl rfl rfl
    (fun i hi hi' => hwd2 i (by omega) (by have := hM.room; have := C.off_data fn; omega) fun _ => by
      have := C.slot_word fn x hx (by omega); omega)
    (fun y hy hk => by
      by_cases hyx : y = x
      · subst hyx; simp only [Flat.Frame.set, ite_true]; exact hx2
      · have hkf : C.kill ins y = false := by
          rcases hk with h | h
          · exact h
          · exact absurd (hdef y h) hyx
        have := (hL y hy).trans (hfr₁ y hyx)
        simp only [Flat.Frame.set, hyx, ite_false, locVal]
        by_cases hyk : y < C.k + C.c
        · simp only [hyk, ite_true, hO.reg_get _ _ hyk] at this ⊢
          rw [hreg2 y hyk hyx, hK y hyk hyx (Or.inr hkf)]; exact this
        · have hys := C.slot_word fn y hy (by omega)
          simp only [hyk, ite_false] at this ⊢
          have hroom2 := hM.room
          rw [hwd2 _ (by omega) (by omega) fun hk => by have := C.slot_word fn x hx hk; omega]; exact this)
    (fun y hy _ => by
      have := hM.room
      exact hwd2 _ (by omega) (by omega) fun hk => by have := C.save_ne_slot fn y x (by omega) hk hx; omega)
    (fun i hi hiN => hwd2 i (by omega) hiN fun hk => by have := C.slot_word fn x hx hk; omega)
    (fun z hzk hs => by
      have hzK : z < C.k + C.c := by omega
      have hzx : z ≠ x := fun he => by
        subst he; rw [hsv hzk] at hs; cases hs
      rw [hO.reg_get _ _ hzK, hO.reg_get _ _ hzK, hreg2 z hzK hzx,
        hK z hzK hzx (Or.inl hzk)])
    (fun _ => S.ra)

/-- `sim_setE` for a segment with no state before its end at a direct call, whose run is quiet. -/
theorem sim_set (hO : O.Laws abi C D cnt) {asm : Asm.Assembler A} (hl : asm.Laws)
    (hil : A.isa.Laws) {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hok : D.fnOk fn = true) {b : List A.SInstr} (hblk : f.blocks[s.pc]? = some b)
    {ins : Lin.Instr} (hi : fn.code[s.pc]? = some ins) {x : Nat} (hx : x < fn.frame)
    (hdef : ∀ y, RegAlloc.Live.defs P ins y = true → y = x) (hclob : ClobOk C P)
    (hsv : x < C.k → C.saves P s.fn x = true)
    {X : List A.SInstr} {post : List A.isa.Instr} {r : O.Reg}
    (hpost : (post = O.st x r ∧ O.stOk r) ∨ (x < C.k + C.c ∧ post = [] ∧ r = O.preg x))
    (hb : b = X ++ post.map O.op)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) b)
    {t : MState A.isa.Regs} {c n : Nat} (hS : Seg abi oracle C symTab w m c n t)
    (hpc : A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A X))
    (hR : Region t.mem lo N)
    (hK : ∀ z, z < C.k + C.c → z ≠ x → (z < C.k ∨ C.kill ins z = false) →
      O.get t.regs (O.preg z) = O.get m.regs (O.preg z))
    {v : UInt64} {h' : Flat.Heap} {w' : World}
    {fr₁ : Flat.Frame} (hfr₁ : ∀ y, y ≠ x → fr₁ y = s.frame y)
    (hM₁ : MatchAt C P AP symTab lo N { s with mem := h', frame := fr₁ } { m with mem := t.mem } fn f a j)
    (hOk : O.Ok t)
    (hw : t.world = w') (hh : w'.halted = false) (hv : O.get t.regs r = v) :
    ∃ m', (M abi).run oracle (m, c) (n + post.length) = some (m', c + (n + post.length)) ∧
      (∃ s'', (C.flex P).R { s with pc := s.pc + 1, frame := s.frame.set x v, mem := h', world := w' } s'' ∧
        MatchAt C P AP symTab lo N s'' m' fn f a j) ∧
      RunAll abi oracle (SpWin w m) (m, c) (n + post.length) ∧
      Quiet abi P AP symTab oracle m c (n + post.length) := by
  obtain ⟨m', h1, h2, h3, h4⟩ := sim_setE hO hl hil hM hok hblk hi hx hdef hclob hsv hpost hb hcode
    (fun _ h _ => h) hS hpc hR hK hfr₁ hM₁ hOk hw hh hv
  exact ⟨m', h1, h2, h3, quiet_of_noCall h4⟩

/-- `sim_setE` for an instruction whose Lin step is the state it names. -/
theorem sim_setK (hO : O.Laws abi C D cnt) {asm : Asm.Assembler A} (hl : asm.Laws)
    (hil : A.isa.Laws) {oracle : Oracle} {costModel : CostModel} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hok : D.fnOk fn = true) {b : List A.SInstr} (hblk : f.blocks[s.pc]? = some b)
    {ins : Lin.Instr} (hi : fn.code[s.pc]? = some ins) {x : Nat} (hx : x < fn.frame)
    (hdef : ∀ y, RegAlloc.Live.defs P ins y = true → y = x) (hclob : ClobOk C P)
    (hsv : x < C.k → C.saves P s.fn x = true)
    {X : List A.SInstr} {post : List A.isa.Instr} {r : O.Reg}
    (hpost : (post = O.st x r ∧ O.stOk r) ∨ (x < C.k + C.c ∧ post = [] ∧ r = O.preg x))
    (hb : b = X ++ post.map O.op)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) b)
    {E : MState A.isa.Regs → Prop}
    (hE : ∀ x, NoCall x → PcIn (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A b) x → E x)
    {t : MState A.isa.Regs} {c n : Nat} (hS : SegE abi oracle C symTab w E m c n t)
    (hpc : A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A X))
    (hR : Region t.mem lo N)
    (hK : ∀ z, z < C.k + C.c → z ≠ x → (z < C.k ∨ C.kill ins z = false) →
      O.get t.regs (O.preg z) = O.get m.regs (O.preg z))
    {v : UInt64} {h' : Flat.Heap} {w' : World}
    (he : (Lin.exec costModel oracle P fn ins s).getD s =
      { s with pc := s.pc + 1, frame := s.frame.set x v, mem := h', world := w' })
    {fr₁ : Flat.Frame} (hfr₁ : ∀ y, y ≠ x → fr₁ y = s.frame y)
    (hM₁ : MatchAt C P AP symTab lo N { s with mem := h', frame := fr₁ } { m with mem := t.mem } fn f a j)
    (hOk : O.Ok t)
    (hw : t.world = w') (hh : w'.halted = false) (hv : O.get t.regs r = v) :
    ∃ m', (M abi).run oracle (m, c) (n + post.length) = some (m', c + (n + post.length)) ∧
      (∃ s'', (C.flex P).R ((Lin.exec costModel oracle P fn ins s).getD s) s'' ∧
        MatchAt C P AP symTab lo N s'' m' fn f a j) ∧
      RunAll abi oracle (SpWin w m) (m, c) (n + post.length) ∧
      RunBefore abi oracle E (m, c) (n + post.length) := by
  rw [he]
  exact sim_setE hO hl hil hM hok hblk hi hx hdef hclob hsv hpost hb hcode hE hS hpc hR hK hfr₁ hM₁ hOk hw hh hv


/-- The case `bin op x o₁ o₂`, whose code is `src r0 o₁`, `binOps op (dst x)` and `fin x`. It
destroys the locations in the registers `binKill op`, which the clobber check shows dead. -/
theorem sim_bin (hO : O.Laws abi C D cnt) {asm : Asm.Assembler A} (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P) :
    LocalOkK abi C P AP symTab lo N (cnt P) (fun i => ∃ op x a b, i = .bin op x a b) 0 (fun _ => True)
      own := by
  intro oracle costModel s m c fn f a j ins _ _ hM hi ⟨op, x, o₁, o₂, he⟩ _
  subst he
  obtain ⟨hok, hblk, hcode, hx, ho⟩ :=
    case_start hl hsel hwf hM hi (hO.sel_bin P · s.pc fn op x o₁ o₂)
  obtain ⟨t₁, h1, hm1, hw1, hsp1, hOk1, hv1, hk1⟩ := hO.run_src (oracle := oracle) hM hok hO.ld0
    (fun y hy => ho y (by simp at hy ⊢; exact Or.inl hy)) rfl rfl hM.halted (hO.ok_match hM)
    ((Keeps.refl _).op _)
  have hK1 : O.Keeps (C.k + C.c) m.regs t₁.regs := Keeps.of_others hO.ne_r0 hk1
  obtain ⟨t₃, h3, hm3, hw3, hsp3, hOk3, hv3, hk3⟩ := hO.run_binOps (oracle := oracle) hM hok op o₁
    (hO.ldOk_dst x) (fun y hy => ho y (by simp at hy ⊢; exact Or.inr hy)) hm1 hsp1
    (hw1 ▸ hM.halted) hOk1 hK1 hv1
  rw [hO.cnt_bin]
  have hpos : 0 < (O.binIs (C.k + C.c) op x o₁ o₂).length := by
    have := hO.binOps_pos op (O.dst (C.k + C.c) x) (O.src O.r0 o₁).2 o₂; simp [binIs]; omega
  refine ⟨_, hpos, Nat.le_refl _, ?_⟩
  have hbI : O.binIs (C.k + C.c) op x o₁ o₂ = ((O.src O.r0 o₁).1 ++
      O.binOps op (O.dst (C.k + C.c) x) (O.src O.r0 o₁).2 o₂) ++
      O.fin (C.k + C.c) x (O.binRes op (O.dst (C.k + C.c) x)) := rfl
  have hb : (O.binIs (C.k + C.c) op x o₁ o₂).map O.op = ((O.src O.r0 o₁).1 ++
      O.binOps op (O.dst (C.k + C.c) x) (O.src O.r0 o₁).2 o₂).map O.op ++
      (O.fin (C.k + C.c) x (O.binRes op (O.dst (C.k + C.c) x))).map O.op := by
    rw [hbI, List.map_append]
  obtain ⟨S, hpc⟩ := seg_preE hl hil hM (hb ▸ hcode) (hO.resolveAt_op _ _)
    (List.forall_mem_append.2 ⟨hO.straight_src oracle _ _ hO.ld0,
      hO.straight_binOps oracle op _ _ _ (hO.ldOk_dst x)⟩)
    (by rw [runIs_append, h1, Option.bind_some, h3]) c
  rw [hbI, List.length_append]
  -- the segment's states lie in the block, whose code begins with the segment's
  have hle : Asm.seqSize A
      (((O.src O.r0 o₁).1 ++ O.binOps op (O.dst (C.k + C.c) x) (O.src O.r0 o₁).2 o₂).map O.op) ≤
      Asm.seqSize A ((O.binIs (C.k + C.c) op x o₁ o₂).map O.op) := by
    rw [hb, Asm.seqSize_append]; omega
  have hX : ∀ y : MState A.isa.Regs, NoCall y ∧ PcIn (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A
      (((O.src O.r0 o₁).1 ++ O.binOps op (O.dst (C.k + C.c) x) (O.src O.r0 o₁).2 o₂).map O.op)) y →
      NoCall y ∧ PcIn (a + UInt64.ofNat (f.labelOff s.pc))
        (Asm.seqSize A ((O.binIs (C.k + C.c) op x o₁ o₂).map O.op)) y :=
    fun _ h => ⟨h.1, h.2.mono hle⟩
  obtain ⟨m', r1, r2, r3, r4⟩ := sim_setK hO hl hil hM hok hblk hi hx
    (fun y h => by simpa [RegAlloc.Live.defs] using h) hclob
    (hO.saves_of hM hi (by simp [RegAlloc.Live.defs]) hx (by simp))
    (by
      unfold fin
      by_cases hxk : x < C.k + C.c
      · refine Or.inr ⟨hxk, by simp [hxk], ?_⟩
        simp only [dst, hxk, ite_true]; exact hO.binRes_preg op x hxk
      · refine Or.inl ⟨by simp [hxk], ?_⟩
        have hd : O.dst (C.k + C.c) x = O.r0 := by simp [dst, hxk]
        rw [hd]; exact hO.stBin op)
    hb hcode (fun _ h1 h2 => ⟨h1, h2⟩) (S.mono hX) hpc (by rw [hm3, hm1]; exact hM.region)
    (fun z hz hzx hk => by
      rw [hk3 z hz (fun h => ?_) (fun h => ?_)]
      · exact hK1 z hz
      · unfold dst at h; split at h
        · exact hzx (hO.preg_inj z x hz ‹_› h)
        · exact hO.ne_r0 z hz h
      · obtain ⟨hkz, hkill⟩ := hO.kill_bin op z hz h
        rcases hk with h' | h'
        · omega
        · rw [hkill] at h'; cases h')
    (v := op.eval (o₁.eval s.frame) (o₂.eval s.frame)) (h' := s.mem) (w' := s.world)
    (by simp [Lin.exec]) (fun _ _ => rfl)
    (hM.memKeep (by rw [hm3, hm1]; exact Memory.Frame.refl _) (by rw [hm3, hm1]; exact hM.region)
      (fun i _ _ => by rw [hm3, hm1])) hOk3
    (by rw [hw3, hw1, hM.world]) (hM.world ▸ hM.halted) hv3
  exact ⟨m', r1, r2, r3, andOwn_of_block hM hblk r4⟩

theorem KeepsExc.of_one {k : Nat} {t t' : A.isa.Regs} {S : List O.Reg} {r : O.Reg} (hr : r ∈ S)
    (h : ∀ r', r' ≠ r → O.get t' r' = O.get t r') : O.KeepsExc k S t t' :=
  KeepsExc.of_regs (L := [r]) (by simp [hr]) fun r' h' => h r' (by simpa using h')

theorem KeepsExc.of_ldAll {k : Nat} {t t' : A.isa.Regs} {S : List O.Reg}
    {L : List (O.Reg × Operand)} (hL : ∀ q ∈ L, q.1 ∈ S)
    (h : ∀ r, r ∉ L.map Prod.fst → O.get t' r = O.get t r) : O.KeepsExc k S t t' :=
  KeepsExc.of_regs (L := L.map Prod.fst) (fun r hr => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr; exact Or.inl (hL q hq)) h

/-- A run that keeps every location register outside the system-call registers keeps every
preserved location register and every one an extern call does not destroy. -/
theorem ExtLaws.keep_kill (hE : O.ExtLaws abi C D cnt) {t t' : A.isa.Regs}
    (h : O.KeepsExc (C.k + C.c) O.sysRegs t t') {sym : String} {nr : Bool} {y : Nat}
    {args : List Flat.ExtArg} :
    ∀ z, z < C.k + C.c → (z < C.k ∨ C.kill (.ext sym nr y args) z = false) →
      O.get t' (O.preg z) = O.get t (O.preg z) := fun z hz hk => h z hz fun he => by
  obtain ⟨hkz, hkill⟩ := hE.kill_sys z hz he
  rcases hk with hk | hk
  · omega
  · rw [hkill] at hk; cases hk

/-- The register of the number and the three argument registers are distinct. -/
theorem ExtLaws.regs_ne (hE : O.ExtLaws abi C D cnt) :
    O.nrR ≠ O.argR 0 ∧ O.nrR ≠ O.argR 1 ∧ O.nrR ≠ O.argR 2 ∧ O.argR 0 ≠ O.argR 1 ∧
      O.argR 0 ≠ O.argR 2 ∧ O.argR 1 ≠ O.argR 2 := by
  have h := hE.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩

variable {asm : Asm.Assembler A}

/-- The code `X` before a system call, run as `S1`, and a system call of at most one step when
`own` is set, run as `S2`, form a segment whose states before its end lie, when `own` is set, in
the block `b` of `X`, the system-call code and what follows. -/
theorem segSys {own : Bool} {oracle : Oracle} {base : UInt64} {X Y st b : List A.SInstr}
    (hb : b = (X ++ O.trapSI :: Y) ++ st) {m t t' : MState A.isa.Regs} {c n₁ n₂ : Nat}
    (S1 : SegE abi oracle C symTab w (fun x => NoCall x ∧ PcIn base (Asm.seqSize A X) x) m c n₁ t)
    (S2 : Seg abi oracle C symTab w t (c + n₁) n₂ t') (hn : own = true → n₂ ≤ 1)
    (hp : 0 < Asm.seqSize A [O.trapSI]) (hpc : A.isa.pc t.regs = base + UInt64.ofNat (Asm.seqSize A X)) :
    SegE abi oracle C symTab w (OwnIn own base (Asm.seqSize A b)) m c (n₁ + n₂) t' :=
  have hle : Asm.seqSize A X + Asm.seqSize A [O.trapSI] ≤ Asm.seqSize A b := by
    subst hb; simp only [Asm.seqSize_append, Asm.seqSize]; omega
  (S1.ownIn (by omega)).trans (S2.ownSys hn hp hpc hle)

/-- An extern call's block `X`, the system-call code and the store of `r` into location `x` is
matched when `X` runs as a segment to a state at the code from which the call runs as
`ExtLaws.sys_write` and `ExtLaws.sys_read` say, and the state after the call holds the value in
`r` and keeps the location registers. When the segment's states before its end lie in the block
and `own` is set, the run's do too, so it runs own code. -/
theorem sim_sys (hO : O.Laws abi C D cnt) (hl : asm.Laws) (hil : A.isa.Laws) {oracle : Oracle}
    {costModel : CostModel} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true)
    {b : List A.SInstr} (hblk : f.blocks[s.pc]? = some b) {sym : String} {nr : Bool} {x : Nat}
    {args : List Flat.ExtArg} (hi : fn.code[s.pc]? = some (.ext sym nr x args))
    (hx : x < fn.frame) (hclob : ClobOk C P) {X Y : List A.SInstr} {r : O.Reg} (hr : O.stOk r)
    (hb : b = (X ++ O.trapSI :: Y) ++ (O.st x r).map O.op)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) b)
    {t : MState A.isa.Regs} {c n : Nat}
    (hS : SegE abi oracle C symTab w (OwnIn own (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A b)) m c n t)
    (hpc : A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) +
      UInt64.ofNat (Asm.seqSize A (X ++ O.trapSI :: Y)))
    (hK : O.KeepsExc (C.k + C.c) O.sysRegs m.regs t.regs) (hE : O.ExtLaws abi C D cnt)
    {v : UInt64} {h' : Flat.Heap} {w' : World}
    (hext : Flat.extRun oracle sym nr args s.frame s.mem s.world = (v, h', w'))
    {fr₁ : Flat.Frame} (hfr₁ : ∀ y, y ≠ x → fr₁ y = s.frame y)
    (hM₁ : MatchAt C P AP symTab lo N { s with mem := h', frame := fr₁ } { m with mem := t.mem } fn f a j)
    (hOk : O.Ok t) (hw : t.world = w') (hh : w'.halted = false)
    (hv : O.get t.regs r = v) :
    ∃ m', (M abi).run oracle (m, c) (n + (O.st x r).length) =
        some (m', c + (n + (O.st x r).length)) ∧
      (∃ s'', (C.flex P).R ((Lin.exec costModel oracle P fn (.ext sym nr x args) s).getD s) s'' ∧
        MatchAt C P AP symTab lo N s'' m' fn f a j) ∧
      RunAll abi oracle (SpWin w m) (m, c) (n + (O.st x r).length) ∧
      AndOwn own (Quiet abi P AP symTab oracle m c (n + (O.st x r).length))
        (OwnBefore abi P AP symTab oracle m c (n + (O.st x r).length)) :=
  let ⟨m', h1, h2, h3, h4⟩ := sim_setK hO hl hil hM hok hblk hi hx
    (fun y h => by simpa [RegAlloc.Live.defs] using h) hclob
    (hO.saves_of hM hi (by simp [RegAlloc.Live.defs]) hx (by simp))
    (Or.inl ⟨rfl, hr⟩) hb hcode (fun _ h1 h2 => ⟨h1, fun _ => h2⟩) hS hpc (region_frame hM.region hS.frame)
    (fun z hz _ hk => hE.keep_kill hK z hz hk) (by simp [Lin.exec, hext]) hfr₁ hM₁ hOk hw hh hv
  ⟨m', h1, h2, h3, andOwn_of_ownIn hM hblk h4⟩

theorem sim_exit (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf)
    (hown : own = true → O.exitSteps ≤ 1 := by intro h; cases h) :
    HaltOk abi C P AP symTab lo N (cnt P) (fun i => ∃ x o, i = .ext "exit" true x [.word o]) O.sysWin
      O.oracleOk own := by
  intro oracle costModel s m c fn f a j ins hQ hwin hM hi ⟨x, o, he⟩
  subst he
  obtain ⟨hok, hblk, hcode, -, ho, -⟩ :=
    case_start hl hsel hwf hM hi (hE.sel_exit P · s.pc fn x o)
  have hne := hE.regs_ne
  obtain ⟨t, h1, -, hw1, hsp1, hOk1, hv1, -⟩ := hO.run_ldAll (oracle := oracle) hM hok
    [(O.argR 0, o), (O.nrR, .imm O.nums.exit)]
    (by simp [hE.ld_nr, hE.ld_arg 0 (by omega), ho o]) (by simp [NoClash])
    (by simp [Ne.symm hne.1]) rfl rfl hM.halted (hO.ok_match hM) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl)
      · exact (Keeps.refl _).op _
      · exact KeepsOp.imm _)
  obtain ⟨S, hpc⟩ := seg_preE (w := O.sysWin) hl hil hM hcode (hO.resolveAt_op _ _)
    (hO.straight_ldAll oracle _ (by simp [hE.ld_nr, hE.ld_arg 0])) h1 c
  obtain ⟨hT, -⟩ := trapAt_of hl hM hcode S hpc hOk1 (hw1 ▸ hM.halted)
  obtain ⟨t', L, hw2⟩ := hE.sys_exit hsel hT hQ hwin (hv1 (O.nrR, .imm O.nums.exit) (by simp))
    (c + _)
  -- the loads and the one-instruction system call lie in the block
  have hsz := Asm.seqSize_append (A := A) ((O.ldAll [(O.argR 0, o), (O.nrR, .imm O.nums.exit)]).map O.op)
    (O.trapSI :: (O.st x O.res).map O.op)
  have hp := seqAt_one_pos hl hil hT.code
  have L₂ : LegE abi oracle (SpWin O.sysWin t) (OwnIn own (a + UInt64.ofNat (f.labelOff s.pc))
      (Asm.seqSize A ((O.ldAll [(O.argR 0, o), (O.nrR, .imm O.nums.exit)]).map O.op ++
        O.trapSI :: (O.st x O.res).map O.op))) t (c + _) O.exitSteps t' :=
    ⟨L.run, L.all, (RunBefore.ownOne L.quiet hown hp).mono fun _ hx => (hpc ▸ hx).widen (by
      simp only [Asm.seqSize] at hsz ⊢; omega)⟩
  have L' := (S.ownIn (own := own) (by omega)).leg.trans
    (LegE.mono (fun _ h => spWin_congr S.sp h) (fun _ h => h) L₂)
  rw [hE.cnt_exit]
  refine ⟨by have := hE.sys_pos.2; omega, t', L'.run,
    by simp [Lin.exec, Flat.extRun, Flat.extOutArg, Flat.extHiArg, World.call, hM.run], ?_, L'.all,
    andOwn_of_ownIn hM hblk L'.quiet⟩
  rw [hw2, hw1, hM.world, hv1 (O.argR 0, o) (by simp)]
  simp [Lin.exec, Flat.extRun, Flat.extOutArg, Flat.extHiArg, Flat.extWords, Flat.extBytes, Flat.extCaps]


theorem sys_code {X Y st : List A.SInstr} {mem : Memory} {refAddr : Asm.Ref → Option UInt64} {p : UInt64}
    (h : SeqAt mem refAddr p ((X ++ O.trapSI :: Y) ++ st)) : SeqAt mem refAddr p (X ++ O.trapSI :: (Y ++ st)) := by
  simpa using h

/-- The case `write(o, bs)` of constant bytes. Its code loads the descriptor, the bytes' address
with `symA`, the length and the number, runs the system-call code and stores the result into
location `x`. -/
theorem sim_write (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P)
    (hown : own = true → O.sysSteps ≤ 1 := by intro h; cases h) :
    LocalOkK abi C P AP symTab lo N (cnt P)
      (fun i => ∃ x o bs, i = .ext "write" false x [.word o, .bytes bs]) O.sysWin O.oracleOk own := by
  intro oracle costModel s m c fn f a j ins hQ hwin hM hi ⟨x, o, bs, he⟩ _
  subst he
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, hdata⟩ := hC.instr
  obtain ⟨hlen, rfl, rfl⟩ := hE.sel_write _ _ _ _ _ _ _ _ _ hsi
  obtain ⟨hx, ho, -⟩ := hC.wf
  have hok := hC.sel.ok
  have hne := hE.regs_ne
  obtain ⟨Dd, hDd, hread, hro⟩ := hM.loaded.2 _ (hdata _ List.mem_cons_self)
  have hb : (O.ld (O.argR 0) o).map O.op ++ O.symA (O.argR 1) (dataSym s.fn s.pc) ++
      ((O.ldAll [(O.argR 2, .imm (UInt64.ofNat bs.length)), (O.nrR, .imm O.nums.write)]).map O.op ++
        O.trapSI :: (O.st x O.res).map O.op) =
      (((O.ld (O.argR 0) o).map O.op ++ O.symA (O.argR 1) (dataSym s.fn s.pc) ++
        (O.ldAll [(O.argR 2, .imm (UInt64.ofNat bs.length)), (O.nrR, .imm O.nums.write)]).map O.op)
        ++ O.trapSI :: []) ++ (O.st x O.res).map O.op := by simp
  have hcode := sys_code (hb ▸ hC.code)
  obtain ⟨⟨isX, codeX, hrX, henX, -⟩, -⟩ := seqAt_append hl hcode
  obtain ⟨pre, rfl, hplen, hpre, hrun⟩ :=
    hO.run_sym (oracle := oracle) (refAddr := f.refAddr symTab a) (hE.ld_arg 1 (by omega)) hDd hrX
  obtain ⟨cxp, -, -, hexp, -⟩ := encodeAll_append _ _ _ henX
  obtain ⟨cx, -, -, hex, -⟩ := encodeAll_append _ _ _ hexp
  obtain ⟨t1, h1, hm1, hw1, hsp1, hOk1, hv1, hk1⟩ := hO.run_ld (oracle := oracle) hM hok
    (hE.ld_arg 0 (by omega)) (ho o (by simp)) rfl rfl hM.halted (hO.ok_match hM)
    ((Keeps.refl _).op _)
  obtain ⟨t2, h2, hm2, hw2, hsp2, hOk2, hv2, hk2⟩ := hrun cx t1 hex
    (by rw [runIs_pc (fun i h => (hO.straight_ld oracle _ o (hE.ld_arg 0 (by omega)) i h).1) hex h1, hM.rip])
    (hw1 ▸ hM.halted) hOk1
  obtain ⟨t3, h3, hm3, hw3, hsp3, hOk3, hv3, hk3⟩ := hO.run_ldAll (oracle := oracle) hM hok
    [(O.argR 2, .imm (UInt64.ofNat bs.length)), (O.nrR, .imm O.nums.write)]
    (by simp [hE.ld_nr, hE.ld_arg 2]) (by simp [NoClash]) (by simp [Ne.symm hne.2.2.1])
    (hm2.trans hm1) (hsp2.trans hsp1) (by rw [hw2, hw1]; exact hM.halted) hOk2 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl) <;> exact KeepsOp.imm _)
  have e0 : O.get t3.regs (O.argR 0) = o.eval s.frame := by
    rw [hk3 _ (by simp [hne.1.symm, hne.2.2.2.2.1]), hk2 _ hne.2.2.2.1, hv1]
  have e1 : O.get t3.regs (O.argR 1) = Dd := by
    rw [hk3 _ (by simp [hne.2.1.symm, hne.2.2.2.2.2]), hv2]
  obtain ⟨S1, hpc1⟩ := seg_preE (w := O.sysWin) hl hil hM hcode hrX
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨hO.straight_ld oracle _ o (hE.ld_arg 0 (by omega)), hpre⟩,
      hO.straight_ldAll oracle _ (by simp [hE.ld_nr, hE.ld_arg 2])⟩)
    (by rw [runIs_append, runIs_append, h1, Option.bind_some, h2, Option.bind_some, h3]) c
  obtain ⟨hT, -⟩ := trapAt_of hl hM hcode S1 hpc1 hOk3 (by rw [hw3, hw2, hw1]; exact hM.halted)
  have htm : t3.mem = m.mem := by rw [hm3, hm2, hm1]
  obtain ⟨n2, t4, hn0, hn2, S2, hA⟩ := hE.sys_write hsel hT hQ hwin (bs := bs)
    (hv3 (O.nrR, .imm O.nums.write) (by simp))
    (by rw [hv3 (O.argR 2, .imm (UInt64.ofNat bs.length)) (by simp)]
        simpa [Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega)] using
          hE.len_write _ _ _ _ _ _ _ _ _ hsi)
    (by rw [e1, hv3 (O.argR 2, .imm (UInt64.ofNat bs.length)) (by simp), htm]
        simpa [Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega)] using hread)
    (by rw [e1, hv3 (O.argR 2, .imm (UInt64.ofNat bs.length)) (by simp)]
        intro i hi
        have hl : bs.length < 2 ^ 64 := by omega
        exact hM.not_scr_ro hwin S1.sp (hro i (by simpa [Nat.mod_eq_of_lt hl] using hi))) _
  have hwd := hM.sysMem hwin S1.sp hA.mem
  have hn : cnt P fn (.ext "write" false x [.word o, .bytes bs]) =
      ((O.ld (O.argR 0) o ++ pre) ++
        O.ldAll [(O.argR 2, .imm (UInt64.ofNat bs.length)), (O.nrR, .imm O.nums.write)]).length +
        O.sysSteps + (O.st x O.res).length := by rw [hE.cnt_write]; simp [hplen]; omega
  rw [hn]
  refine ⟨_, by omega, by omega, sim_sys hO hl hil hM hok hC.blk hi hx hclob hE.st_res
    hb (hb ▸ hC.code)
    (segSys hb S1 S2 (fun ho => by have := hown ho; omega) (seqAt_one_pos hl hil hT.code) hpc1) (by rw [hA.pc, hpc1]; simp [Asm.seqSize_append,
      UInt64.add_assoc])
    (((KeepsExc.of_one (by simp [sysRegs]) hk1).trans (KeepsExc.of_one (by simp [sysRegs]) hk2)).trans
      ((KeepsExc.of_ldAll (by simp [sysRegs]) hk3).trans hA.keeps)) hE
    (v := (s.world.call oracle ⟨"write", [o.eval s.frame], [bs], []⟩ false).1) (h' := s.mem)
    (w' := (s.world.call oracle ⟨"write", [o.eval s.frame], [bs], []⟩ false).2)
    (by simp [Flat.extRun, Flat.extOutArg, Flat.extHiArg, Flat.extWords, Flat.extBytes, Flat.extCaps])
    (fun _ _ => rfl) (hM.memKeep (htm ▸ (S1.frame.trans S2.frame)) (region_frame hM.region (S1.frame.trans S2.frame))
      (fun i hji hi => by rw [hwd i hji hi, htm]))
    hA.ok (by rw [hA.world, e0, hw3, hw2, hw1, hM.world])
    (by simp [World.call, hM.run]) (by rw [hA.res, e0, hw3, hw2, hw1, hM.world])⟩

/-- The code of a `write` or `read` of a buffer in a live block up to the system-call code. It
computes the address with `memA` and then runs the parallel move of `memMoves`, which puts the
address into argument 1, the descriptor, the length and the number into their registers. -/
theorem ExtLaws.run_memArgs (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {nr : UInt64}
    {o p l : Operand} (ho : Lin.OpsBelow [o] fn.frame) (hpl : Lin.OpsBelow [p, l] fn.frame)
    {mv : List A.isa.Instr}
    (hmv : O.memMv (C.k + C.c) nr o l = some mv) {is : List A.isa.Instr}
    (hr : Asm.resolveAt A (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      (O.memAt p 0 ++ mv.map O.op) = some is)
    {code : List UInt8} (hen : Asm.encodeAll A.isa is = some code) :
    ∃ t, is.length = O.memLenAt p 0 + mv.length ∧
      (∀ i ∈ is, StraightC C abi oracle i) ∧ runIs abi oracle is m = some t ∧ t.mem = m.mem ∧
      t.world = m.world ∧ A.isa.sp t.regs = A.isa.sp m.regs ∧ O.Ok t ∧
      O.get t.regs O.nrR = nr ∧ O.get t.regs (O.argR 0) = o.eval s.frame ∧
      O.get t.regs (O.argR 1) = p.eval s.frame ∧ O.get t.regs (O.argR 2) = l.eval s.frame ∧
      O.KeepsExc (C.k + C.c) O.sysRegs m.regs t.regs := by
  have hne := hE.regs_ne
  have hl : Lin.OpsBelow [l] fn.frame := fun y hy => hpl y (by simp at hy ⊢; exact Or.inr hy)
  simp only [memMv, Option.map_eq_some_iff] at hmv
  obtain ⟨ms, hseq, rfl⟩ := hmv
  obtain ⟨pre, t, rfl, hlen, hpre, h1, hm1, hw1, hsp1, hOk1, hv1, hK1⟩ :=
    hO.run_memAt (oracle := oracle) hM hok (fun y hy => hpl y (by simp at hy ⊢; exact Or.inl hy)) hr hen
  have hr1 := hE.r1_sys
  simp only [sysRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr1
  have hms : ∀ q ∈ O.memMoves (C.k + C.c) nr o l, O.EmitOk (C.k + C.c) fn.frame q := by
    simp only [memMoves, List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · exact ⟨⟨_, rfl, hE.ld_arg 1 (by omega)⟩, fun _ h => by cases h⟩
    · exact ⟨⟨_, rfl, hE.ld_arg 0 (by omega)⟩, emitOk_place ho⟩
    · exact ⟨⟨_, rfl, hE.ld_arg 2 (by omega)⟩, emitOk_place hl⟩
    · exact ⟨⟨_, rfl, hE.ld_nr⟩, fun _ h => by cases h; exact ⟨by simp, fun _ h => by cases h⟩⟩
  obtain ⟨hl2, t2, h2, hm2, hw2, hsp2, hOk2, hv2⟩ := hE.run_seq hO hM hok hO.ld1 hseq hms
    (by simp [memMoves, hne.2.2.2.2.1, hne.2.2.2.2.2, Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2.1, Ne.symm hne.2.2.2.1])
    (by simp [memMoves, Ne.symm hr1.1, Ne.symm hr1.2.1, Ne.symm hr1.2.2.1, Ne.symm hr1.2.2.2.1])
    hm1 hsp1 (hw1 ▸ hM.halted) hOk1
  have hnd : ((O.memMoves (C.k + C.c) nr o l).map (·.1)).Nodup := by
    simp [memMoves, hne.2.2.2.2.1, hne.2.2.2.2.2, Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2.1, Ne.symm hne.2.2.2.1]
  have val : ∀ r q, (Sum.inl r, q) ∈ O.memMoves (C.k + C.c) nr o l → r ≠ O.r1 →
      O.get t2.regs r = O.view s.frame t.regs q := fun r q hq hr => by
    rw [hv2 r hr, PMove.par_of_mem hnd _ hq]
  have hK := hK1
  refine ⟨t2, by simp [hlen], List.forall_mem_append.2
    ⟨hpre, hE.straight_emit hO oracle ms hl2⟩,
    by rw [runIs_append, h1, Option.bind_some, h2], by rw [hm2, hm1], by rw [hw2, hw1],
    by rw [hsp2, hsp1], hOk2, val _ (.inr (.imm nr)) (by simp [memMoves]) (Ne.symm hr1.1),
    (val _ (O.place (C.k + C.c) o) (by simp [memMoves]) (Ne.symm hr1.2.1)).trans (hO.view_place hM ho (hK.op o)),
    (val _ (.inl O.r0) (by simp [memMoves]) (Ne.symm hr1.2.2.1)).trans (by simp [view, hv1]),
    (val _ (O.place (C.k + C.c) l) (by simp [memMoves]) (Ne.symm hr1.2.2.2.1)).trans (hO.view_place hM hl (hK.op l)),
    fun z hz hS => ?_⟩
  simp only [sysRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  rw [hv2 _ (hO.ne_r1 z hz), PMove.par_of_not _ fun q hq => by
    simp only [memMoves, List.mem_cons, Prod.mk.injEq, Sum.inl.injEq, List.not_mem_nil,
      or_false] at hq
    rcases hq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hS.2.2.1 h
    · exact hS.2.1 h
    · exact hS.2.2.2.1 h
    · exact hS.1 h]
  exact hK z hz

/-- The first part of the case of a `write` or `read` of a buffer in a live block: the code up to
the system-call code runs as a segment to a state at that code with the arguments in place. -/
theorem ExtLaws.mem_pre (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn}
    {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hok : D.fnOk fn = true) {nr : UInt64} {x : Nat} {o p l : Operand}
    (ho : Lin.OpsBelow [o] fn.frame) (hpl : Lin.OpsBelow [p, l] fn.frame)
    {mv : List A.isa.Instr}
    (hmv : O.memMv (C.k + C.c) nr o l = some mv)
    (hcode : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      (O.memAt p 0 ++ (mv.map O.op ++ O.trapSI :: (O.st x O.res).map O.op))) (c : Nat) :
    ∃ t, SegE abi oracle C symTab w
        (fun x => NoCall x ∧ PcIn (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A (O.memAt p 0 ++ mv.map O.op)) x)
        m c (O.memLenAt p 0 + mv.length) t ∧
      A.isa.pc t.regs = a + UInt64.ofNat (f.labelOff s.pc) +
        UInt64.ofNat (Asm.seqSize A (O.memAt p 0 ++ mv.map O.op)) ∧
      O.TrapAt C P AP symTab lo N s m fn f a j (f.refAddr symTab a) t ∧ t.mem = m.mem ∧ t.world = m.world ∧
      O.get t.regs O.nrR = nr ∧ O.get t.regs (O.argR 0) = o.eval s.frame ∧
      O.get t.regs (O.argR 1) = p.eval s.frame ∧ O.get t.regs (O.argR 2) = l.eval s.frame ∧
      O.KeepsExc (C.k + C.c) O.sysRegs m.regs t.regs := by
  have hc : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      ((O.memAt p 0 ++ mv.map O.op) ++ O.trapSI :: (O.st x O.res).map O.op) := by simpa using hcode
  obtain ⟨⟨is, code, hr, hen, -⟩, -⟩ := seqAt_append hl hc
  obtain ⟨t, hlen, hpre, h1, hm1, hw1, hsp1, hOk1, hn1, ha0, ha1, ha2, hK1⟩ :=
    hE.run_memArgs hO (oracle := oracle) hM hok ho hpl hmv hr hen
  obtain ⟨S, hpc⟩ := seg_preE hl hil hM hc hr hpre h1 c
  rw [hlen] at S
  exact ⟨t, S, hpc, (trapAt_of hl hM hc S hpc hOk1 (hw1 ▸ hM.halted)).1, hm1, hw1, hn1, ha0, ha1, ha2,
    hK1⟩

/-- An access that a live block allows also allows a shorter access at the same address. -/
theorem holds_shorter {b : Blocks} {ad : UInt64} {n n' : Nat} (h : b.holds ad n = true)
    (hn : n' ≤ n) : b.holds ad n' = true := by
  simp only [Blocks.holds, List.any_eq_true, Lin.inDataN, decide_eq_true_eq] at h ⊢
  obtain ⟨blk, hb, h1, h2⟩ := h
  exact ⟨blk, hb, h1, by omega⟩

/-- A buffer in a live block, which lies in the stack from the running frame up, lies outside the
bytes a system call may write besides its own. -/
theorem _root_.Millipede.Sel.MatchAt.not_scr_block (hM : MatchAt C P AP symTab lo N s m fn f a j)
    {sp : UInt64} {w : Nat} (hw : w ≤ 8 * j) (hsp : sp = A.isa.sp m.regs) {B : UInt64} {size : Nat}
    (hpl : lo + 8 * j ≤ B.toNat) (hB47 : B.toNat + size ≤ 2 ^ 47)
    {q : UInt64} {n : Nat} (hb : q.toNat + n ≤ size) :
    ∀ i < n, ¬ (C.scr symTab lo sp (B + q + UInt64.ofNat i) ∨ SpBelow w sp (B + q + UInt64.ofNat i)) := by
  -- the scratch bytes lie below the running frame
  intro i hi hs
  have h := (hM.scrAt hw hsp hs).1
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (a := B.toNat + q.toNat) (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- The case `write(o, p, l)` of a buffer in a live block. After the arguments, the call reads Lin's
bytes from the block and the result is stored into location `x`. -/
theorem sim_writeMem (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P)
    (hown : own = true → O.sysSteps ≤ 1 := by intro h; cases h) :
    LocalOkK abi C P AP symTab lo N (cnt P)
      (fun i => ∃ x o p l, i = .ext "write" false x [.word o, .mem p l]) O.sysWin O.oracleOk own := by
  intro oracle costModel s m c fn f a j ins hQ hwin hM hi ⟨x, o, p, l, he⟩ hmo
  subst he
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  have hlm := hE.len_mem _ _ _ _ _ _ _ _ _ _ (Or.inl hsi)
  obtain ⟨mv, hmv, rfl, rfl⟩ := hE.sel_writeMem _ _ _ _ _ _ _ _ _ _ hsi
  obtain ⟨hx, ho, hml, -⟩ := hC.wf
  have hh : s.blocks.holds (p.eval s.frame) (l.eval s.frame).toNat = true := by
    simp only [Lin.Instr.memOk, Lin.extMemOk, Bool.and_eq_true] at hmo; first | exact hmo.1 | exact hmo.2.1 | exact hmo
  obtain ⟨B, sz, hBR, hB47, hb, hpl⟩ := hM.access hh
  have hp : p.eval s.frame = B + (p.eval s.frame - B) := by first | simp | grind
  obtain ⟨t, S1, hpc1, hT, hm1, hw1, hn1, ha0, ha1, ha2, hK1⟩ :=
    hE.mem_pre (w := O.sysWin) hO hl hil (oracle := oracle) hM hC.sel.ok (ho o (by simp)) (hml p l (by simp)) hmv hC.code c
  obtain ⟨n2, t2, hn0, hn2, S2, hA⟩ := hE.sys_write hsel hT hQ hwin hn1
    (by rw [ha2]; exact hlm _ (by omega))
    (bs := s.mem.read (p.eval s.frame) (l.eval s.frame).toNat)
    (by rw [ha1, ha2, hm1, hp, read_data hBR (by omega) _ _ hb, ← hp]; rfl)
    (by rw [ha1, ha2, hp]; exact hM.not_scr_block hwin S1.sp hpl hB47 hb) _
  have hwd := hM.sysMem hwin S1.sp hA.mem
  rw [hE.cnt_writeMem _ _ _ _ _ _ _ ⟨_, _, _, _, hsi⟩ hmv, ← Nat.add_assoc, ← Nat.add_assoc]
  refine ⟨_, by omega, by omega, sim_sys hO hl hil hM hC.sel.ok hC.blk hi hx hclob
    hE.st_res (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (by simp) hC.code
    (segSys (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (st := (O.st x O.res).map O.op) (by simp) S1 S2
      (fun ho => by have := hown ho; omega) (seqAt_one_pos hl hil hT.code) hpc1)
    (by rw [hA.pc, hpc1]; simp [Asm.seqSize_append, UInt64.add_assoc])
    (hK1.trans hA.keeps) hE
    (v := (s.world.call oracle ⟨"write", [o.eval s.frame],
      [s.mem.read (p.eval s.frame) (l.eval s.frame).toNat], []⟩ false).1) (h' := s.mem)
    (w' := (s.world.call oracle ⟨"write", [o.eval s.frame],
      [s.mem.read (p.eval s.frame) (l.eval s.frame).toNat], []⟩ false).2)
    (by simp [Flat.extRun, Flat.extOutArg, Flat.extHiArg, Flat.extWords, Flat.extBytes, Flat.extCaps])
    (fun _ _ => rfl) (hM.memKeep (S1.frame.trans S2.frame) (region_frame hM.region (S1.frame.trans S2.frame))
      (fun i hji hi => by rw [hwd i hji hi, hm1]))
    hA.ok (by rw [hA.world, ha0, hw1, hM.world])
    (by simp [World.call, hM.run]) (by rw [hA.res, ha0, hw1, hM.world])⟩

/-- The case `read(o, p, l)` into a buffer in a live block. After the arguments, the call writes the
bytes the oracle supplies, as Lin writes the same bytes, and the result is stored into location
`x`. -/
theorem sim_readMem (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P)
    (hown : own = true → O.sysSteps ≤ 1 := by intro h; cases h) :
    LocalOkK abi C P AP symTab lo N (cnt P) (fun i =>
      ∃ x o p l, i = .ext "read" false x [.word o, .outMem p l]) O.sysWin O.oracleOk own := by
  intro oracle costModel s m c fn f a j ins hQ hwin hM hi ⟨x, o, p, l, he⟩ hmo
  subst he
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  have hlm := hE.len_mem _ _ _ _ _ _ _ _ _ _ (Or.inr hsi)
  obtain ⟨mv, hmv, rfl, rfl⟩ := hE.sel_readMem _ _ _ _ _ _ _ _ _ _ hsi
  obtain ⟨hx, ho, -, hml⟩ := hC.wf
  have hh : s.blocks.holds (p.eval s.frame) (l.eval s.frame).toNat = true := by
    simp only [Lin.Instr.memOk, Lin.extMemOk, Bool.and_eq_true] at hmo; first | exact hmo.1 | exact hmo.2.1 | exact hmo
  obtain ⟨B, sz, hBR, hB47, hb, hpl⟩ := hM.access hh
  have hpe : B + (p.eval s.frame - B) = p.eval s.frame := by first | simp | grind
  have hp : p.eval s.frame = B + (p.eval s.frame - B) := hpe.symm
  obtain ⟨t, S1, hpc1, hT, hm1, hw1, hn1, ha0, ha1, ha2, hK1⟩ :=
    hE.mem_pre (w := O.sysWin) hO hl hil (oracle := oracle) hM hC.sel.ok (ho o (by simp)) (hml p l (by simp)) hmv hC.code c
  generalize hq : s.world.ask oracle ⟨"read", [o.eval s.frame], [], [(l.eval s.frame).toNat]⟩ false = q
  generalize hbs : (fitOut [(l.eval s.frame).toNat] q.1.bytesOut).headD [] = bs
  have hbl : bs.length ≤ (l.eval s.frame).toNat := hbs ▸ fitOut_one_le _ _
  obtain ⟨mem', hwr, hR', hF, hout⟩ :=
    write_data hBR (by omega) bs (p.eval s.frame - B) (by omega)
  rw [hpe] at hR'
  obtain ⟨n2, t2, hn0, hn2, S2, hA⟩ := hE.sys_read hsel hT hQ hwin (m' := mem') hn1
    (by rw [ha2]; exact hlm _ (by omega))
    (by rw [ha0, ha1, ha2, hm1, hw1, hM.world, hq, hbs, hp]; exact hwr)
    (by rw [ha1, ha2, hp]; exact hM.not_scr_block hwin S1.sp hpl hB47 hb) _
  have hw2 := hA.world
  have hv2 := hA.res
  rw [ha0, ha2, hw1, hM.world, hq] at hw2 hv2
  -- the call's write is Lin's write into the live block
  have hM' : MatchAt C P AP symTab lo N { s with mem := Flat.Heap.writeBytes s.mem (p.eval s.frame) bs }
      { m with mem := mem' } fn f a j :=
    matchAt_store hM rfl rfl rfl hM.world hM.run (hF.wxorx hM.wx) hF hM.pc hM.rip hM.sp
      (holds_shorter hh hbl) (fun y hy => hout y (by rw [hpe]; exact hy))
      (fun y hy => by
        rw [blockOk_inRange hR' (show (p.eval s.frame - B).toNat + bs.length ≤ sz by omega)
          (by rw [hpe]; exact hy), hwrite_eq])
      (fun y hy => by
        rw [← hwrite_eq]
        exact hwrite_apart _ _ _ _ fun i hi e => hy (by
          subst e; simp only [Memory.InRange]
          rw [show ∀ a b : UInt64, a + b - a = b from fun a b => by grind, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by have := (l.eval s.frame).toNat_lt; omega)]; exact hi))
      rfl (fun _ _ => rfl) hM.regOk (fun _ => rfl)
  have hwd' := hM'.sysMem hwin S1.sp hA.mem
  rw [hE.cnt_readMem _ _ _ _ _ _ _ ⟨_, _, _, _, hsi⟩ hmv, ← Nat.add_assoc, ← Nat.add_assoc]
  refine ⟨_, by omega, by omega, sim_sys hO hl hil hM hC.sel.ok hC.blk hi hx hclob
    hE.st_res (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (by simp) hC.code
    (segSys (X := O.memAt p 0 ++ mv.map O.op) (Y := []) (st := (O.st x O.res).map O.op) (by simp) S1 S2
      (fun ho => by have := hown ho; omega) (seqAt_one_pos hl hil hT.code) hpc1)
    (by rw [hA.pc, hpc1]; simp [Asm.seqSize_append, UInt64.add_assoc])
    (hK1.trans hA.keeps) hE
    (v := q.1.result) (h' := Flat.Heap.writeBytes s.mem (p.eval s.frame) bs) (w' := q.2)
    (by simp only [Flat.extRun, Flat.extOutArg, Flat.extHiArg, Flat.extWords, Flat.extBytes, Flat.extCaps, hq,
      ← hbs])
    (fun _ _ => rfl) (hM'.memKeep hA.mem.1 (region_frame (region_frame hM.region hF) hA.mem.1) hwd')
      hA.ok hw2
    (by rw [← hq]; simp [World.ask, hM.run]) hv2⟩

/-- The case `read(o, buf, 1)` into slot `x`. Its code loads the descriptor and runs `rdPre`,
which clears the slot and loads its address, the length and the number. The call writes at most
one byte into the slot, and `rdFix` makes the call's value, which is stored into slot `x`. -/
theorem sim_read (hO : O.Laws abi C D cnt) (hE : O.ExtLaws abi C D cnt) (hl : asm.Laws)
    (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) (hclob : ClobOk C P)
    (hown : own = true → O.sysSteps ≤ 1 := by intro h; cases h) :
    LocalOkK abi C P AP symTab lo N (cnt P) (fun i => ∃ x o, i = .ext "read" false x [.word o, .out 1])
      O.sysWin O.oracleOk own := by
  intro oracle costModel s m c fn f a j ins hQ hwin hM hi ⟨x, o, he⟩ _
  subst he
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  obtain ⟨hxk, rfl, rfl⟩ := hE.sel_read _ _ _ _ _ _ _ _ hsi
  obtain ⟨hx, ho, -⟩ := hC.wf
  have hok := hC.sel.ok
  have hroom := hM.room
  have hsl0 := C.slot_word fn x hx (by omega)
  have hk : j + x - C.slotB < N := by
    have := C.off_data fn; omega
  have hb : (O.ld (O.argR 0) o ++ O.rdPre x).map O.op ++
      O.trapSI :: (O.rdFix x ++ O.st x O.rdRes).map O.op =
      ((O.ld (O.argR 0) o ++ O.rdPre x).map O.op ++ O.trapSI :: (O.rdFix x).map O.op) ++
        (O.st x O.rdRes).map O.op := by simp
  have hcode := sys_code (hb ▸ hC.code)
  obtain ⟨t1, h1, hm1, hw1, hsp1, hOk1, hv1, hk1⟩ := hO.run_ld (oracle := oracle) hM hok
    (hE.ld_arg 0 (by omega)) (ho o (by simp)) rfl rfl hM.halted (hO.ok_match hM)
    ((Keeps.refl _).op _)
  obtain ⟨mz, hwz, hRz, hFz, -, hrestz⟩ := writeWord_wa hM.region hk 0
  have hzb := writeWord_wa_bytes hM.region hk hwz
  obtain ⟨t2, h2, hm2, hw2, hsp2, hOk2, hn2, ha1, ha2, ha0, hk2⟩ := hE.run_rdPre (oracle := oracle) hM hok hxk hx hm1
    hsp1 (hw1 ▸ hM.halted) hOk1 hwz
  obtain ⟨S1, hpc1⟩ := seg_preE (w := O.sysWin) hl hil hM hcode (hO.resolveAt_op _ _)
    (List.forall_mem_append.2 ⟨hO.straight_ld oracle _ o (hE.ld_arg 0 (by omega)), hE.straight_rdPre oracle x⟩)
    (by rw [runIs_append, h1, Option.bind_some, h2]) c
  obtain ⟨hT, hcY⟩ := trapAt_of hl hM hcode S1 hpc1 hOk2 (by rw [hw2, hw1]; exact hM.halted)
  let cl : Call := ⟨"read", [o.eval s.frame], [], [1]⟩
  obtain ⟨mb, hwb⟩ := write_some ((fitOut [1] (s.world.ask oracle cl false).1.bytesOut).headD []) mz
    (wa lo (j + x - C.slotB)) (fun i hi => by
      have := fitOut_one_le 1 (s.world.ask oracle cl false).1.bytesOut
      rw [show i = 0 by omega, wa_add, Nat.add_assoc]
      exact (hRz.rw (8 * (j + x - C.slotB) + 0) (by omega)).2)
  obtain ⟨hRb, hFb, hwordb, hrestb, hlowb⟩ := byte_word hRz hk hzb (fitOut_one_le 1 _) hwb
  obtain ⟨n3, t3, hn30, hn3, S2, hA⟩ := hE.sys_read hsel hT hQ hwin (m' := mb) hn2
    (by rw [ha2]; exact hE.len_one)
    (by rw [hm2, ha1, ha2, ha0, hv1, hw2, hw1, hM.world]; exact hwb)
    (by rw [ha1, ha2]; exact hM.not_scr_stack hwin S1.sp (by omega) hk (by simp)) _
  have hw3 := hA.world
  have hv3 := hA.res
  rw [ha2, ha0, hv1, hw2, hw1, hM.world, UInt64.toNat_one] at hw3 hv3
  have hwd3 := hM.sysMem hwin S1.sp hA.mem
  have S12 := segSys (own := own) hb S1 S2 (fun ho => by have := hown ho; omega)
    (seqAt_one_pos hl hil hT.code) hpc1
  obtain ⟨t4, h4, hm4, hw4, hsp4, hOk4, hv4, hk4⟩ := hE.run_rdFix (oracle := oracle) (x := x) hM hok hxk hx
    (region_frame hM.region S12.frame) (S12.sp)
    (by rw [hw3, World.ask_snd]; simp [World.call, hM.run]) hA.ok
  have hcY' : SeqAt t3.mem (f.refAddr symTab a) (A.isa.pc t2.regs + UInt64.ofNat (Asm.seqSize A [O.trapSI]))
      ((O.rdFix x).map O.op ++ (O.st x O.rdRes).map O.op) := by
    obtain ⟨ins, code, h1, h2, h3⟩ := hcY
    exact ⟨ins, code, h1, h2, codeAt_frame (S1.frame.wxorx hM.wx) S2.frame _ _ h3⟩
  obtain ⟨S3, hpc3⟩ := seg_postE hl hil hM S12 hcY' hA.pc (hO.resolveAt_op _ _)
    (hE.straight_rdFix oracle x) h4
  have htm : t4.mem = t3.mem := hm4
  have hn : cnt P fn (.ext "read" false x [.word o, .out 1]) =
      (O.ld (O.argR 0) o ++ O.rdPre x).length + O.sysSteps + (O.rdFix x).length +
        (O.st x O.rdRes).length := by rw [hE.cnt_read, List.length_append (as := O.rdFix x)]; omega
  -- every stack word but slot `x`'s is unchanged, so the frame with slot `x` read from memory matches
  have hwdX : ∀ k, j ≤ k → k < N → k ≠ j + x - C.slotB → word t4.mem lo k = word m.mem lo k :=
    fun k hjk hk' hne => by rw [htm, hwd3 k hjk hk', hrestb k hk' hne, hrestz k hk' hne]
  have hroom := hM.room
  have hdl := C.off_data fn
  have hsl := C.slot_word fn x hx (by omega)
  have hF4 : Memory.Frame m.mem t4.mem := htm ▸ S12.frame
  have hM₁ : MatchAt C P AP symTab lo N
      { s with frame := s.frame.set x (word t4.mem lo (j + x - C.slotB)) }
      { m with mem := t4.mem } fn f a j :=
    matchAt_local hM rfl rfl rfl rfl hM.world hM.run (hF4.wxorx hM.wx) hF4
      (htm ▸ region_frame hM.region S12.frame) hM.pc hM.rip hM.sp
      (blockOk_congr (by have hB := framesB_blockOk hM.frames; rwa [calleeFn_eq hM.hfn] at hB)
        fn.data_le_dataW hF4 (fun i h1 h2 => hwdX i (by omega) (by omega) (by omega)) (fun _ _ => rfl))
      (fun y hy => by
        have h := hM.locs y hy
        by_cases hyx : y = x
        · subst hyx; simp [Flat.Frame.set, show ¬ y < C.k + C.c by omega]
        · simp only [Flat.Frame.set, hyx, ite_false]
          by_cases hyk : y < C.k + C.c
          · simpa [hyk] using h
          · simp only [hyk, ite_false] at h ⊢
            have := C.slot_word fn y hy (by omega)
            rw [hwdX _ (by omega) (by omega) (by omega)]; exact h)
      (fun y hy _ => hwdX _ (by omega) (by omega)
        (by have := C.save_ne_slot fn y x hy (by omega) hx; omega))
      (fun k hk hk' => hwdX k (by omega) hk' (by omega)) (fun _ _ _ => rfl) hM.regOk (fun _ => rfl)
  rw [hn]
  refine ⟨_, by omega, by omega, sim_sys hO hl hil hM hok hC.blk hi hx hclob hE.st_rd
    hb (hb ▸ hC.code)
    -- the loads after the system call lie in the block after the system-call code
    (S12.trans (S3.mono fun _ h => OwnIn.widen
      (k := Asm.seqSize A ((O.ld (O.argR 0) o ++ O.rdPre x).map O.op) + Asm.seqSize A [O.trapSI])
      ⟨h.1, fun _ => by rw [UInt64.ofNat_add, ← UInt64.add_assoc, ← hpc1]; exact h.2⟩
      (by rw [hb]; simp only [Asm.seqSize_append, Asm.seqSize]; omega)))
    (by rw [hpc3, hpc1]; simp [Asm.seqSize_append, Asm.seqSize, UInt64.ofNat_add, UInt64.add_assoc])
    ((KeepsExc.of_one (by simp [sysRegs]) hk1).trans (hk2.trans (hA.keeps.trans hk4))) hE
    (v := (s.world.call oracle cl false).1) (h' := s.mem) (w' := (s.world.call oracle cl false).2)
    (by simp [Flat.extRun, Flat.extOutArg, Flat.extHiArg, Flat.extWords, Flat.extBytes, Flat.extCaps, cl])
    (fun y hy => by simp [Flat.Frame.set, hy]) hM₁
    hOk4 (by rw [hw4, hw3, World.ask_snd])
    (by simp [World.call, hM.run])
    (by rw [hv4, hv3, hwd3 _ (by omega) hk, hwordb, World.call_fst _ _ _ hM.run]; simp [Call.value, cl])⟩

end Ops

end Millipede.Sel
