module

public import Millipede.Compile.Flat
public import Millipede.Target.Target

@[expose] public section

/-!
# The Lin language

Lin is Flat with its structured control replaced by labels and jumps, and with calls made between
numbered functions instead of carrying the callee's code at the call site. A program is a list of
functions `funs` with the index `main` of the entry function. A function has an explicit frame size
in word slots, a code list, and the operands `ret` whose values, read in its own frame, it returns.
Every temporary lives in a frame slot, and there are no registers.

The instructions behave as follows:

- `jmp l` and `jz c l` set the program counter to `l`, an index into the current function's code.
- `jcmp cs l` jumps to `l` unless every comparison of `cs` holds, which is how a condition used
  only by a branch is tested without its 0/1 value.
- `call f args dst` evaluates the argument words in the caller's frame, pushes an activation record
  holding the caller, the return position, the caller's frame and `dst`, and enters `f` at position
  `0` with a fresh frame that holds the arguments in slots `0, 1, …` and zeros elsewhere. `ret` pops
  the record and writes the function's `ret` operands, evaluated in the callee's frame, to the
  caller's slots `dst, dst+1, …`.
- Each activation has a block of bytes. The root's block is its start's, which in a compiled
  program is `main`'s block of `Fn.data` bytes and holds the program's root. A call places the
  callee's block of `Fn.data` bytes below the caller's at the gap the state's stack oracle gives for
  that call, fills it with the oracle's bytes and counts the call, and `ret` drops the block.
  `block x` writes the running activation's block base to slot `x`.
- `load` and `store` access the byte memory. A run may also access lent blocks, ranges that another
  program lends for the whole run, which no call or return changes. An access outside every live
  and lent block is stuck, so a Lin program that never gets stuck touches only those blocks.
- `ext` calls an extern exactly as Flat does, with the same call record, and writes the reply's
  bytes when the call has an output buffer in memory.
- `tick t` pays for one Core construct, so the clock is the sum of the `costModel`-weights of the ticks
  executed, as in Flat. Every other instruction is free, which gives the passes into and out of Lin
  a resource factor of `1`.

`step costModel P oracle s` fetches the instruction at `(s.fn, s.pc)`. A missing function, a pc
outside the code, a `ret` with an empty stack and a memory access outside the live and lent blocks are stuck,
and a state whose world has halted steps to itself.

The stack depth `State.depth frameModel P s` counts one `frameModel.frame` per activation, the
running one and every suspended one. `Prog.stackBytes frameModel P` is its static maximum over call
paths, computed function by function, and `depth_le` proves that every state reached from `P.init start`
stays within it when calls go only to functions with a smaller index, so that there is no recursion.
`Prog.Wf` is the well-formedness that `select` relies on. Every slot a function uses is below its
declared frame, jump targets are inside the code, callees have smaller indices, argument counts fit
the callee's frame, and returned words fit the caller's frame.

See doc/design/compiler.md.
-/

namespace Millipede.Lin

open Flat (Operand BinOp Width Tick ExtArg Frame Heap)

/-- A comparison `op a b`, which holds when the operation's value is not 0. A selector accepts
only `eq`, `ne`, `ult` and `ule`. -/
structure Cmp where
  op : BinOp
  a : Operand
  b : Operand
deriving DecidableEq, Repr

/-- Whether comparison `c` holds in frame `f`. -/
def Cmp.holds (f : Frame) (c : Cmp) : Bool := c.op.eval (c.a.eval f) (c.b.eval f) != 0

/-- Whether a selector compares the operands of `c` the other way round, which it does when only
the first is an immediate, so that the immediate is the instruction's operand. -/
def Cmp.swap (c : Cmp) : Bool :=
  match c.a, c.b with
  | .imm _, .slot _ => true
  | _, _ => false

/-- Lin instructions. -/
inductive Instr where
  /-- `x := a`. -/
  | mov (x : Nat) (a : Operand)
  /-- `x := op a b`. -/
  | bin (op : BinOp) (x : Nat) (a b : Operand)
  /-- `x := mem[a + off]`. -/
  | load (w : Flat.Width) (x : Nat) (a : Operand) (off : UInt64)
  /-- `mem[a + off] := b`. -/
  | store (w : Flat.Width) (a : Operand) (off : UInt64) (b : Operand)
  /-- `pc := l`. -/
  | jmp (l : Nat)
  /-- `pc := l` when `c = 0`, and otherwise falls through. -/
  | jz (c : Operand) (l : Nat)
  /-- `pc := l` unless every comparison of `cs` holds, and otherwise falls through. -/
  | jcmp (cs : List Cmp) (l : Nat)
  /-- Calls function number `f` with the argument words `args`, and its results go to
  `dst, dst+1, …`. -/
  | call (f : Nat) (args : List Operand) (dst : Nat)
  /-- Returns the current function's `ret` operands to the caller. -/
  | ret
  /-- Calls an extern, and the result word goes to slot `x`. `c` is `none` for a system call and
  `some n` for a C function that uses at most `n` bytes of stack, which only the stack bound
  reads. -/
  | ext (sym : String) (noreturn : Bool) (x : Nat) (args : List ExtArg) (c : Option Nat := none)
  /-- Pays for one Core construct. -/
  | tick (t : Tick)
  /-- `x :=` the base of the running activation's block. -/
  | block (x : Nat)
deriving Repr, Inhabited, DecidableEq

/-- A Lin function has a name for symbols, a declared frame size in words, code, the operands
it returns and the size in bytes of its own block. -/
structure Fn where
  name : String
  frame : Nat
  code : List Instr
  ret : List Operand
  /-- the bytes of the function's own block, placed and filled at each call -/
  data : Nat := 0
deriving Repr, Inhabited, DecidableEq

/-- The number of stack words of a function's data block: its data bytes rounded up to words. -/
def Fn.dataW (fn : Fn) : Nat := (fn.data + 7) / 8

/-- A function's data fits in its data words. -/
theorem Fn.data_le_dataW (fn : Fn) : fn.data ≤ 8 * fn.dataW := by
  unfold Fn.dataW; omega

/-- A Lin program has functions referred to by index and an entry function, `main`, whose block
holds the program's root. -/
structure Prog where
  funs : List Fn
  main : Nat
deriving Repr, Inhabited

/-- The size of `main`'s block, which is the root activation's. -/
def Prog.mainData (P : Prog) : Nat := (P.funs[P.main]?.map (·.data)).getD 0

/-- The `n` bytes from address `a` lie in the `size` bytes from `first`. -/
def inDataN (first : UInt64) (size : Nat) (a : UInt64) (n : Nat) : Bool :=
  decide (first.toNat ≤ a.toNat ∧ a.toNat + n ≤ first.toNat + size)

/-- An access of width `w` at address `a` lies in the `size` bytes from `first`. -/
def inData (first : UInt64) (size : Nat) (a : UInt64) (w : Flat.Width) : Bool := inDataN first size a w.bytes

/-- The `n` bytes from address `a` lie in one reachable block. -/
def _root_.Millipede.Blocks.holds (b : Blocks) (a : UInt64) (n : Nat) : Bool :=
  b.reach.any fun blk => inDataN blk.base blk.size a n

/-- An access inside the outermost block, the root's, is allowed. -/
theorem _root_.Millipede.Blocks.holds_of_bottom {b : Blocks} {a : UInt64} {n : Nat}
    (h : inDataN b.bottom.base b.bottom.size a n = true) : b.holds a n = true :=
  List.any_eq_true.mpr ⟨_, b.mem_reach_of_live b.bottom_mem_live, h⟩

/-- The memory buffers of an extern call each lie in one reachable block, in frame `fr`. -/
def extMemOk (b : Blocks) (fr : Frame) : List ExtArg → Bool
  | [] => true
  | .mem a n :: as => b.holds (a.eval fr) (n.eval fr).toNat && extMemOk b fr as
  | .outMem a n :: as => b.holds (a.eval fr) (n.eval fr).toNat && extMemOk b fr as
  | .wordOut a :: as => b.holds (a.eval fr) 8 && extMemOk b fr as
  | _ :: as => extMemOk b fr as

/-- The memory access of instruction `i`, if any, lies in one reachable block, in frame `fr`. -/
def Instr.memOk (b : Blocks) (fr : Frame) : Instr → Bool
  | .load w _ a off => b.holds (a.eval fr + off) w.bytes
  | .store w a off _ => b.holds (a.eval fr + off) w.bytes
  | .ext _ _ _ args _ => extMemOk b fr args
  | _ => true

/-- A suspended activation: the caller's function, its return position, its frame, and where
the callee's results go. -/
structure Act where
  fn : Nat
  pc : Nat
  frame : Frame
  dst : Nat

/-- A Lin machine state. -/
structure State where
  fn : Nat
  pc : Nat
  frame : Frame
  stack : List Act
  mem : Heap
  world : World
  clock : Nat
  /-- the stack oracle, the call count and the live activations' blocks -/
  blocks : Blocks

/-- The initial state from `start`: `main` at position `0`, zero frame, empty stack, the start's
heap, and the start's root block and stack oracle. -/
def Prog.init (P : Prog) (start : Start) : State :=
  ⟨P.main, 0, Frame.zero, [], start.heap, World.init, 0, Blocks.start start⟩

/-- Executes one instruction `i` of the running function `fn` in state `s`. -/
def exec (costModel : CostModel) (oracle : Oracle) (P : Prog) (fn : Fn) (i : Instr) (s : State) :
    Option State :=
  match i with
  | .mov x a => some { s with pc := s.pc + 1, frame := s.frame.set x (a.eval s.frame) }
  | .bin op x a b =>
    some { s with pc := s.pc + 1,
                  frame := s.frame.set x (op.eval (a.eval s.frame) (b.eval s.frame)) }
  | .load w x a off =>
    some { s with pc := s.pc + 1, frame := s.frame.set x (s.mem.load w (a.eval s.frame + off)) }
  | .store w a off b =>
    some { s with pc := s.pc + 1, mem := s.mem.store w (a.eval s.frame + off) (b.eval s.frame) }
  | .jmp l => some { s with pc := l }
  | .jz c l => some { s with pc := if c.eval s.frame = 0 then l else s.pc + 1 }
  | .jcmp cs l => some { s with pc := if cs.all (Cmp.holds s.frame) then s.pc + 1 else l }
  | .call f args d =>
    let own := (P.funs[f]?.map (·.data)).getD 0
    some { s with fn := f, pc := 0, frame := Frame.ofList (args.map (Operand.eval s.frame)),
                  stack := ⟨s.fn, s.pc + 1, s.frame, d⟩ :: s.stack,
                  mem := s.blocks.enterHeap s.mem own, blocks := s.blocks.push own }
  | .ret =>
    match s.stack with
    | [] => none
    | a :: st =>
      some { s with fn := a.fn, pc := a.pc, stack := st,
                    frame := a.frame.writes a.dst (fn.ret.map (Operand.eval s.frame)),
                    blocks := s.blocks.pop }
  | .ext sym nr x args _ =>
    let r := Flat.extRun oracle sym nr args s.frame s.mem s.world
    some { s with pc := s.pc + 1, frame := s.frame.set x r.1, mem := r.2.1, world := r.2.2 }
  | .tick t => some { s with pc := s.pc + 1, clock := s.clock + t.cost costModel }
  | .block x => some { s with pc := s.pc + 1, frame := s.frame.set x s.blocks.cur.base }

/-- One transition. A halted state stutters, and otherwise the instruction is fetched and
executed, with `none` meaning stuck. -/
def step (costModel : CostModel) (P : Prog) (oracle : Oracle) (s : State) : Option State :=
  if s.world.halted then some s
  else
    match P.funs[s.fn]? with
    | none => none
    | some fn =>
      match fn.code[s.pc]? with
      | none => none
      | some i => if i.memOk s.blocks s.frame then exec costModel oracle P fn i s else none

/-- Lin as a `Sem` for cost model `costModel` and program `P`. Its events
are the world's, and its clock is the sum of the ticks executed. -/
abbrev sem (costModel : CostModel) (P : Prog) : Sem where
  State := State
  step oracle s := step costModel P oracle s
  events s := s.world.events
  clock s := s.clock

/-- `jz c l` steps as the branch on the one comparison `c ≠ 0`. -/
theorem exec_jz (costModel : CostModel) (oracle : Oracle) (P : Prog) (fn : Fn) (c : Operand) (l : Nat)
    (s : State) : exec costModel oracle P fn (.jz c l) s = exec costModel oracle P fn (.jcmp [⟨.ne, c, .imm 0⟩] l) s := by
  by_cases h : c.eval s.frame = 0 <;> simp [exec, Cmp.holds, Flat.BinOp.eval, h]

theorem exec_mono (costModel : CostModel) (oracle : Oracle) (P : Prog) (fn : Fn) (i : Instr) (s s' : State)
    (h : exec costModel oracle P fn i s = some s') :
    s.world.events <+: s'.world.events ∧ s.clock ≤ s'.clock := by
  cases i <;> simp only [exec, Option.some.injEq] at h
  case ret =>
    split at h
    · cases h
    · cases h; exact ⟨List.prefix_refl _, Nat.le_refl _⟩
  case ext => subst h; exact ⟨Flat.extRun_prefix .., Nat.le_refl _⟩
  case tick => subst h; exact ⟨List.prefix_refl _, Nat.le_add_right _ _⟩
  all_goals (subst h; exact ⟨List.prefix_refl _, Nat.le_refl _⟩)

theorem step_mono (costModel : CostModel) (P : Prog) (oracle : Oracle) (s s' : State)
    (h : step costModel P oracle s = some s') :
    s.world.events <+: s'.world.events ∧ s.clock ≤ s'.clock := by
  unfold step at h
  split at h
  · cases h; exact ⟨List.prefix_refl _, Nat.le_refl _⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact exec_mono costModel oracle P _ _ s s' h
        · cases h

/-- A Lin step keeps the lent blocks, since a call and a return change only the activation
blocks. -/
theorem step_lent {costModel : CostModel} {P : Prog} {oracle : Oracle} {s s' : State}
    (h : step costModel P oracle s = some s') : s'.blocks.lent = s.blocks.lent := by
  -- every instruction keeps the lent blocks
  have key : ∀ fn i, exec costModel oracle P fn i s = some s' → s'.blocks.lent = s.blocks.lent := by
    intro fn i he
    cases i <;> simp only [exec] at he <;> (try split at he) <;> (try split at he) <;>
      (try cases he) <;> simp
  unfold step at h
  split at h; · cases h; rfl
  split at h; · cases h
  split at h; · cases h
  split at h
  · exact key _ _ h
  · cases h

/-- Lin only extends the trace and never decreases the clock. -/
theorem sem_mono (costModel : CostModel) (P : Prog) : (sem costModel P).Mono where
  events oracle s s' h := (step_mono costModel P oracle s s' h).1
  clock oracle s s' h := (step_mono costModel P oracle s s' h).2

/-- A halted state stutters. -/
theorem step_halted (costModel : CostModel) (P : Prog) (oracle : Oracle) (s : State)
    (h : s.world.halted = true) : step costModel P oracle s = some s := by
  simp [step, h]

/-- A running state with function `fn` and instruction `i` at its pc, whose memory access, if any,
lies in a live or lent block, executes `i`. -/
theorem step_fetch {costModel : CostModel} {P : Prog} {oracle : Oracle} {s : State} {fn : Fn}
    {i : Instr} (hw : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some i) (hm : i.memOk s.blocks s.frame = true) :
    step costModel P oracle s = exec costModel oracle P fn i s := by
  simp [step, hw, hf, hi, hm]

/-! ## Tables of functions

A call names its callee by index, so a pass that needs the callee's frame or number of returned
words at every call looks it up in the list of functions. Compiled passes instead put these
numbers in an array once, `Prog.frames` and `Prog.retLens`, and read them with `natAt` in
constant time, while proofs and the kernel see the list lookups, which `@[csimp]` lemmas prove
equal. -/

/-- Entry `g` of `a`, or 0 when it is missing. -/
def natAt (a : Array Nat) (g : Nat) : Nat := a[g]?.getD 0

/-- The frame sizes of the functions of `P`, in order. -/
def Prog.frames (P : Prog) : Array Nat := (P.funs.map (·.frame)).toArray

/-- The numbers of words the functions of `P` return, in order. -/
def Prog.retLens (P : Prog) : Array Nat := (P.funs.map (·.ret.length)).toArray

@[simp] theorem natAt_frames (P : Prog) (g : Nat) :
    natAt P.frames g = ((P.funs[g]?).map Fn.frame).getD 0 := by
  simp [natAt, Prog.frames]

@[simp] theorem natAt_retLens (P : Prog) (g : Nat) :
    natAt P.retLens g = ((P.funs[g]?).map fun f => f.ret.length).getD 0 := by
  simp [natAt, Prog.retLens]

/-! ## Stack depth -/

/-- The bytes of stack of one activation of function `f` under `frameModel`, its frame and its data
block, which is `0` for a missing function. -/
def Prog.frameBytes (frameModel : FrameModel) (P : Prog) (f : Nat) : Nat :=
  match P.funs[f]? with
  | some fn => frameModel.frame fn.frame + 8 * fn.dataW
  | none => 0

/-- The stack in bytes: the running activation plus every suspended one. -/
def State.depth (frameModel : FrameModel) (P : Prog) (s : State) : Nat :=
  P.frameBytes frameModel s.fn + (s.stack.map (fun a => P.frameBytes frameModel a.fn)).sum

/-- The largest stack need of the callees in `code`, given the needs `acc` of the functions before
it. A call to an unknown index counts `0`, and a call of a C function counts `cCallStack` of its declared stack, so that every
need is a whole number of words when the frames are. -/
def callMax (acc : List Nat) : List Instr → Nat
  | [] => 0
  | .call g _ _ :: is => max (acc.getD g 0) (callMax acc is)
  | .ext _ _ _ _ c :: is => max (cCallStack c) (callMax acc is)
  | _ :: is => callMax acc is

/-- The stack need of function `fn`, its frame and data block plus its deepest callee, given the
needs `acc` of the functions before it. -/
def fnNeed (frameModel : FrameModel) (acc : List Nat) (fn : Fn) : Nat :=
  frameModel.frame fn.frame + 8 * fn.dataW + callMax acc fn.code

/-- The needs of the functions `fs`, appended to `acc`, by structural recursion on `fs`. -/
def needsFrom (frameModel : FrameModel) (acc : List Nat) : List Fn → List Nat
  | [] => acc
  | f :: fs => needsFrom frameModel (acc ++ [fnNeed frameModel acc f]) fs

/-- The stack need of each function, its frame plus the maximum of the callees' needs over its call
instructions. In a `CallsDown` program the callees have smaller indices. -/
def needs (frameModel : FrameModel) (fs : List Fn) : List Nat := needsFrom frameModel [] fs

/-- `callMax` with the needs in an array. -/
def callMaxArr (acc : Array Nat) : List Instr → Nat
  | [] => 0
  | .call g _ _ :: is => max (acc[g]?.getD 0) (callMaxArr acc is)
  | .ext _ _ _ _ c :: is => max (cCallStack c) (callMaxArr acc is)
  | _ :: is => callMaxArr acc is

/-- `needsFrom` with the needs in an array, which grows by `push`, so each function costs time
proportional to its code. -/
def needsArr (frameModel : FrameModel) (acc : Array Nat) : List Fn → Array Nat
  | [] => acc
  | f :: fs => needsArr frameModel (acc.push (frameModel.frame f.frame + 8 * f.dataW + callMaxArr acc f.code)) fs

theorem callMaxArr_eq (acc : Array Nat) : ∀ code, callMaxArr acc code = callMax acc.toList code
  | [] => rfl
  | i :: is => by
    cases i <;> simp [callMaxArr, callMax, callMaxArr_eq acc is, List.getD_eq_getElem?_getD]

theorem needsArr_eq (frameModel : FrameModel) :
    ∀ (fs : List Fn) (acc : Array Nat), (needsArr frameModel acc fs).toList = needsFrom frameModel acc.toList fs
  | [], _ => rfl
  | f :: fs, acc => by
    simp [needsArr, needsFrom, needsArr_eq frameModel fs, fnNeed, callMaxArr_eq]

/-- `needs` through an array, which is what the compiled code runs. -/
def needsFast (frameModel : FrameModel) (fs : List Fn) : List Nat := (needsArr frameModel #[] fs).toList

@[csimp] theorem needs_eq_fast : @needs = @needsFast := by
  funext frameModel fs; simp [needsFast, needs, needsArr_eq]

/-- The static stack bound of a program is the need of `main`, the maximum over call paths of the
sum of the frames, in bytes under `frameModel`. -/
def Prog.stackBytes (frameModel : FrameModel) (P : Prog) : Nat := (needs frameModel P.funs).getD P.main 0

/-- Calls go only to functions with a smaller index, so there is no recursion. -/
def Prog.CallsDown (P : Prog) : Prop :=
  ∀ i fn, P.funs[i]? = some fn → ∀ g args d, Instr.call g args d ∈ fn.code → g < i

theorem needsFrom_prefix (frameModel : FrameModel) :
    ∀ (fs : List Fn) (acc : List Nat), acc <+: needsFrom frameModel acc fs
  | [], acc => List.prefix_refl acc
  | _ :: fs, acc => (List.prefix_append acc _).trans (needsFrom_prefix frameModel fs _)

theorem needsFrom_length (frameModel : FrameModel) :
    ∀ (fs : List Fn) (acc : List Nat), (needsFrom frameModel acc fs).length = acc.length + fs.length
  | [], acc => by simp [needsFrom]
  | f :: fs, acc => by
    simp only [needsFrom, needsFrom_length frameModel fs, List.length_append, List.length_cons,
      List.length_nil]
    omega

theorem needsFrom_get (frameModel : FrameModel) :
    ∀ (fs : List Fn) (acc : List Nat) (i : Nat) (h : i < fs.length),
      (needsFrom frameModel acc fs)[acc.length + i]? =
        some (fnNeed frameModel ((needsFrom frameModel acc fs).take (acc.length + i)) fs[i])
  | [], _, _, h => by simp at h
  | f :: fs, acc, 0, _ => by
    have hp := needsFrom_prefix frameModel fs (acc ++ [fnNeed frameModel acc f])
    obtain ⟨r, hr⟩ := hp
    simp only [needsFrom, ← hr, Nat.add_zero, List.getElem_cons_zero]
    simp
  | f :: fs, acc, i + 1, h => by
    have := needsFrom_get frameModel fs (acc ++ [fnNeed frameModel acc f]) i (by simp at h; omega)
    simp only [List.length_append, List.length_singleton] at this
    simp only [needsFrom, List.getElem_cons_succ]
    rw [show acc.length + (i + 1) = acc.length + 1 + i by omega]
    exact this

theorem needs_length (frameModel : FrameModel) (fs : List Fn) : (needs frameModel fs).length = fs.length := by
  simp [needs, needsFrom_length]

/-- The need of function `i` is computed from the needs of the functions before it. -/
theorem needs_get (frameModel : FrameModel) (fs : List Fn) (i : Nat) (fn : Fn) (h : fs[i]? = some fn) :
    (needs frameModel fs)[i]? = some (fnNeed frameModel ((needs frameModel fs).take i) fn) := by
  have hi : i < fs.length := by
    rcases Nat.lt_or_ge i fs.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h
  have := needsFrom_get frameModel fs [] i hi
  simp only [List.length_nil, Nat.zero_add] at this
  have hfn : fs[i] = fn := by simp [List.getElem?_eq_getElem hi] at h; exact h
  rw [← hfn]; exact this

/-- The stack bytes of a C call, `cCallStack` of its declared stack, and `0` for every other
instruction. -/
def Instr.cStack : Instr → Nat
  | .ext _ _ _ _ c => cCallStack c
  | _ => 0

/-- Whether an instruction calls a C function, which is an external call that carries a declared
stack; an external call without one is a system call. -/
def Instr.isCCall : Instr → Bool
  | .ext _ _ _ _ (some _) => true
  | _ => false

/-- An instruction that calls no C function declares no stack. -/
theorem Instr.cStack_eq_zero {ins : Instr} (h : ins.isCCall = false) : ins.cStack = 0 := by
  cases ins with
  | ext _ _ _ _ c => cases c <;> simp_all [isCCall, cStack, cCallStack]
  | _ => rfl

/-- The callee need of code is at least the declared stack of each C call in it. -/
theorem cStack_le_callMax (acc : List Nat) :
    ∀ (code : List Instr) (ins : Instr), ins ∈ code → ins.cStack ≤ callMax acc code
  | [], _, h => by simp at h
  | i :: is, ins, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; cases ins <;> simp [callMax, Instr.cStack, Nat.le_max_left]
    · have := cStack_le_callMax acc is ins h
      cases i <;> simp only [callMax] <;> omega

theorem callMax_ge (acc : List Nat) :
    ∀ (code : List Instr) (g : Nat) (args : List Operand) (d : Nat),
      Instr.call g args d ∈ code → acc.getD g 0 ≤ callMax acc code
  | [], _, _, _, h => by simp at h
  | i :: is, g, args, d, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; simp only [callMax]; exact Nat.le_max_left _ _
    · have := callMax_ge acc is g args d h
      cases i <;> simp only [callMax] <;> omega

/-- One activation fits in its function's need. -/
theorem frameBytes_le (frameModel : FrameModel) (P : Prog) (f : Nat) :
    P.frameBytes frameModel f ≤ (needs frameModel P.funs).getD f 0 := by
  unfold Prog.frameBytes
  split
  · rename_i fn hf
    simp only [List.getD_eq_getElem?_getD, needs_get frameModel _ _ _ hf, Option.getD_some, fnNeed]
    omega
  · exact Nat.zero_le _

/-- The stack invariant with bottom function `b`: walking from the running function down the
stack, each callee's need plus its caller's frame fits in the caller's need, and the bottom
function is `b`. -/
def BChain (frameModel : FrameModel) (P : Prog) (b : Nat) : Nat → List Act → Prop
  | f, [] => f = b
  | f, a :: st =>
    (needs frameModel P.funs).getD f 0 + P.frameBytes frameModel a.fn ≤ (needs frameModel P.funs).getD a.fn 0 ∧
      BChain frameModel P b a.fn st

/-- The need of the running function and the frames of the suspended ones fit in the need of the
bottom function. -/
theorem bchain_le (frameModel : FrameModel) (P : Prog) (b : Nat) :
    ∀ (st : List Act) (f : Nat), BChain frameModel P b f st →
      (needs frameModel P.funs).getD f 0 + (st.map (fun a => P.frameBytes frameModel a.fn)).sum ≤
        (needs frameModel P.funs).getD b 0
  | [], _, h => by simp only [BChain] at h; subst h; simp
  | a :: st, f, h => by
    have := bchain_le frameModel P b st a.fn h.2
    simp only [List.map_cons, List.sum_cons]
    have := h.1
    omega

/-- Under the invariant, the depth is within the need of the bottom function. -/
theorem depth_le_of_bchain (frameModel : FrameModel) (P : Prog) (b : Nat) (s : State)
    (h : BChain frameModel P b s.fn s.stack) :
    s.depth frameModel P ≤ (needs frameModel P.funs).getD b 0 := by
  have h₁ := bchain_le frameModel P b s.stack s.fn h
  have h₂ := frameBytes_le frameModel P s.fn
  unfold State.depth; omega

/-- A call from function `i` to some `g < i` satisfies the invariant's step. -/
theorem need_call (frameModel : FrameModel) (P : Prog) (i : Nat) (fn : Fn) (hf : P.funs[i]? = some fn)
    (g : Nat) (args : List Operand) (d : Nat) (hc : Instr.call g args d ∈ fn.code) (hg : g < i) :
    (needs frameModel P.funs).getD g 0 + P.frameBytes frameModel i ≤ (needs frameModel P.funs).getD i 0 := by
  have h₁ := callMax_ge ((needs frameModel P.funs).take i) fn.code g args d hc
  have h₂ : ((needs frameModel P.funs).take i).getD g 0 = (needs frameModel P.funs).getD g 0 := by
    simp [List.getD_eq_getElem?_getD, hg]
  simp only [List.getD_eq_getElem?_getD, needs_get frameModel _ _ _ hf, Option.getD_some, fnNeed,
    Prog.frameBytes, hf] at h₁ h₂ ⊢
  omega

theorem chain_step (costModel : CostModel) (frameModel : FrameModel) (P : Prog) (b : Nat) (hP : P.CallsDown)
    (oracle : Oracle) (s s' : State) (h : step costModel P oracle s = some s') (hc : BChain frameModel P b s.fn s.stack) :
    BChain frameModel P b s'.fn s'.stack := by
  unfold step at h
  split at h
  · cases h; exact hc
  · split at h
    · cases h
    · rename_i fn hf
      split at h
      · cases h
      · rename_i i hi
        have hmem : i ∈ fn.code := List.mem_of_getElem? hi
        cases hmo : i.memOk s.blocks s.frame with
        | false => simp [hmo] at h
        | true =>
          simp only [hmo, ite_true] at h
          clear hmo
          cases i <;> simp only [exec, Option.some.injEq] at h
          case call g args d =>
            subst h
            exact ⟨need_call frameModel P s.fn fn hf g args d hmem (hP _ _ hf _ _ _ hmem), hc⟩
          case ret =>
            split at h
            · cases h
            · rename_i a st hst
              cases h; rw [hst] at hc; exact hc.2
          all_goals (subst h; exact hc)

/-- The stack bound. In a program whose calls go down, every state reached from `P.init start` has stack
depth at most `P.stackBytes frameModel`, for every frame model `frameModel`. -/
theorem depth_le (costModel : CostModel) (frameModel : FrameModel) (P : Prog) (hP : P.CallsDown)
    (oracle : Oracle) (start : Start) (n : Nat) (s : State)
    (h : (sem costModel P).run oracle (P.init start) n = some s) :
    s.depth frameModel P ≤ P.stackBytes frameModel := by
  suffices ∀ n (s₀ s : State), BChain frameModel P P.main s₀.fn s₀.stack →
      (sem costModel P).run oracle s₀ n = some s →
      BChain frameModel P P.main s.fn s.stack from
    depth_le_of_bchain frameModel P P.main s (this n (P.init start) s rfl h)
  intro n
  induction n with
  | zero => intro s₀ s hc h; cases h; exact hc
  | succ n ih =>
    intro s₀ s hc h
    rw [Sem.run_succ] at h
    cases hs : step costModel P oracle s₀ with
    | none => simp [hs] at h
    | some s₁ =>
      simp only [hs, Option.bind_some] at h
      exact ih s₁ s (chain_step costModel frameModel P P.main hP oracle s₀ s₁ hs hc) h

theorem callMax_append (acc : List Nat) :
    ∀ (a b : List Instr), callMax acc (a ++ b) = max (callMax acc a) (callMax acc b)
  | [], b => by simp [callMax]
  | i :: a, b => by
    cases i <;> simp only [List.cons_append, callMax, callMax_append acc a b] <;> omega

/-- The callee needs of code whose calls go below `g` are read from the first `g` needs. -/
theorem callMax_take (acc : List Nat) (g : Nat) :
    ∀ (code : List Instr), (∀ g' a d, Instr.call g' a d ∈ code → g' < g) →
      callMax (acc.take g) code = callMax acc code
  | [], _ => rfl
  | i :: is, h => by
    have ih := callMax_take acc g is (fun g' a d hm => h g' a d (List.mem_cons_of_mem _ hm))
    cases i with
    | call g' a d =>
      have := h g' a d List.mem_cons_self
      simp [callMax, ih, List.getD_eq_getElem?_getD, this]
    | ext => simp [callMax, ih]
    | _ => simpa [callMax] using ih

/-! ## Well-formedness -/

/-- The operands mention only slots `< n`. -/
def OpsBelow (ops : List Operand) (n : Nat) : Prop := ∀ x, Operand.slot x ∈ ops → x < n

/-- The operands of a list of comparisons, in order. -/
def Cmp.ops : List Cmp → List Operand
  | [] => []
  | c :: cs => c.a :: c.b :: Cmp.ops cs

/-- Well-formedness of instruction `ins` in function number `i` of `P`, whose frame has `fr` slots
and whose code has `len` instructions. -/
def Instr.Wf (P : Prog) (i fr len : Nat) : Instr → Prop
  | .mov x a => x < fr ∧ OpsBelow [a] fr
  | .bin _ x a b => x < fr ∧ OpsBelow [a, b] fr
  | .load _ x a _ => x < fr ∧ OpsBelow [a] fr
  | .store _ a _ b => OpsBelow [a, b] fr
  | .jmp l => l < len
  | .jz c l => OpsBelow [c] fr ∧ l < len
  | .jcmp cs l => OpsBelow (Cmp.ops cs) fr ∧ l < len
  | .call g args d => g < i ∧ OpsBelow args fr ∧
      ∃ gf, P.funs[g]? = some gf ∧ args.length ≤ gf.frame ∧ d + gf.ret.length ≤ fr
  | .ret => True
  | .ext _ _ x args _ => x < fr ∧ (∀ o, ExtArg.word o ∈ args → OpsBelow [o] fr) ∧
    (∀ a l, ExtArg.mem a l ∈ args → OpsBelow [a, l] fr) ∧
    ∀ a l, ExtArg.outMem a l ∈ args → OpsBelow [a, l] fr
  | .tick _ => True
  | .block x => x < fr

/-- A well-formed function keeps its returned operands and every instruction within its frame. -/
def Fn.Wf (P : Prog) (i : Nat) (fn : Fn) : Prop :=
  OpsBelow fn.ret fn.frame ∧ ∀ ins ∈ fn.code, ins.Wf P i fn.frame fn.code.length

/-- A well-formed program has `main` and every function well formed. -/
def Prog.Wf (P : Prog) : Prop :=
  P.main < P.funs.length ∧ ∀ (i : Nat) (fn : Fn), P.funs[i]? = some fn → fn.Wf P i

end Millipede.Lin
