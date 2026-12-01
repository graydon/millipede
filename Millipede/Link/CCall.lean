module

public import Millipede.Link.X64Link
public import Millipede.Object.ElfRel.Objects

@[expose] public section

/-!
# Calls of C functions as Link-layer contracts

A program calls a C function by its symbol, and the call is one event of the trace, which the
environment oracle answers with the result word and the bytes the function writes back. The
program trusts one thing about the C code, that it conforms to the C ABI: it returns to its caller,
preserves the callee-saved registers and the stack pointer, writes only the output buffers handed
to it, and stays within its declared cost and stack. This module states that assumption as a
contract of the Link layer, in the form a module's imports take, so that the outcome of the
contract is the oracle's answer for the call's event.

A C function is described by a `CFn`, which is data: its symbol, the kinds of its parameters, and
its declared cost and stack. Its contract `CFn.export` passes one argument word for a word
parameter and two, the address and the length, for a buffer, and its meaning `CFn.mean` rebuilds
the call from those words and runs it as Lin's `ext` step does. `CAbi` is the trusted assumption:
the linker places each C function, and the code at its address meets its contract.

## The gap between the trace model and real C code

The x64 machine records only system-call events, so no machine code produces an event whose symbol
is a C function's. A contract whose outcome appends the C call's event to the world is therefore
met by no machine code from a world that has not halted, and `CAbi` is an assumption the machine
model cannot discharge. It is the trust boundary of a program with C calls: the C code's
internals, its own system calls included, are hidden behind the one event. `CCallSound.Statement` is the soundness of
a program compiled with C calls under `CAbi`, and it is open.

## Theorem map

- `extRun_rebuild` says that the call rebuilt from the argument words, as `CFn.mean` rebuilds
  it, runs as the Lin call it came from. It rests on `extWords_rebuild`, `extBytes_rebuild`,
  `extCaps_rebuild` and `extOutArg_rebuild`.
- `CFn.imp_exec` says that the open semantics' call of the C function's import reaches the state
  that Lin's `ext` step reaches, with the clock advanced by the declared cost, and `CFn.cost_event`
  that this cost is what `Program.sysCost` charges the event the step records.
- `ostep_cCall` lifts this to one step of the open semantics against one step of Lin.
- `selInstr_cCall` says that a C call is selected only on a platform that accepts C calls, as the
  block `cCallBlock`, and `cCallBlock_call` that this block ends with the call of the symbol and
  the move of the result from `rax`.
-/

namespace Millipede.Comp.X64

open Flat (Operand ExtArg Frame Heap)

/-- The kind of a parameter of a C function, which is data: a word, a buffer the function reads,
or a buffer the function writes. Each kind but a word takes two argument words, the address and
the length. -/
inductive CKind where
  | word
  | mem
  | outMem
deriving DecidableEq, Repr

/-- The kinds of the arguments of a C call, or `none` when an argument has no C form, a constant
buffer or an output buffer the backend provides. -/
def cKinds : List ExtArg → Option (List CKind)
  | [] => some []
  | .word _ :: as => (cKinds as).map (.word :: ·)
  | .mem _ _ :: as => (cKinds as).map (.mem :: ·)
  | .outMem _ _ :: as => (cKinds as).map (.outMem :: ·)
  | .bytes _ :: _ => none
  | .out _ :: _ => none

/-- The argument operands of a C call in parameter order: one for a word and two, the address
and the length, for a buffer. -/
def cOps : List ExtArg → List Operand
  | [] => []
  | .word a :: as => a :: cOps as
  | .mem a l :: as => a :: l :: cOps as
  | .outMem a l :: as => a :: l :: cOps as
  | .bytes _ :: as => cOps as
  | .out _ :: as => cOps as

/-- The call of kinds `ks` rebuilt from its argument words `vs`, each operand an immediate. -/
def cRebuild : List CKind → List UInt64 → List ExtArg
  | .word :: ks, v :: vs => .word (.imm v) :: cRebuild ks vs
  | .mem :: ks, a :: l :: vs => .mem (.imm a) (.imm l) :: cRebuild ks vs
  | .outMem :: ks, a :: l :: vs => .outMem (.imm a) (.imm l) :: cRebuild ks vs
  | _, _ => []

/-- The rebuilt call's word arguments are the original call's. -/
theorem extWords_rebuild (f g : Frame) : ∀ (args : List ExtArg) (ks : List CKind),
    cKinds args = some ks → Flat.extWords g (cRebuild ks ((cOps args).map (Operand.eval f))) =
      Flat.extWords f args
  | [], _, h => by cases h; rfl
  | .word _ :: as, ks, h | .mem _ _ :: as, ks, h | .outMem _ _ :: as, ks, h => by
    simp only [cKinds, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [cOps, cRebuild, Flat.extWords, extWords_rebuild f g as ks' h']
  | .bytes _ :: _, _, h | .out _ :: _, _, h => by cases h

/-- The rebuilt call's input buffers are the original call's. -/
theorem extBytes_rebuild (f g : Frame) (hp : Heap) : ∀ (args : List ExtArg) (ks : List CKind),
    cKinds args = some ks → Flat.extBytes hp g (cRebuild ks ((cOps args).map (Operand.eval f))) =
      Flat.extBytes hp f args
  | [], _, h => by cases h; rfl
  | .word _ :: as, ks, h | .mem _ _ :: as, ks, h | .outMem _ _ :: as, ks, h => by
    simp only [cKinds, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [cOps, cRebuild, Flat.extBytes, extBytes_rebuild f g hp as ks' h']
  | .bytes _ :: _, _, h | .out _ :: _, _, h => by cases h

/-- The rebuilt call's output capacities are the original call's. -/
theorem extCaps_rebuild (f g : Frame) : ∀ (args : List ExtArg) (ks : List CKind),
    cKinds args = some ks → Flat.extCaps g (cRebuild ks ((cOps args).map (Operand.eval f))) =
      Flat.extCaps f args
  | [], _, h => by cases h; rfl
  | .word _ :: as, ks, h | .mem _ _ :: as, ks, h | .outMem _ _ :: as, ks, h => by
    simp only [cKinds, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [cOps, cRebuild, Flat.extCaps, extCaps_rebuild f g as ks' h']
  | .bytes _ :: _, _, h | .out _ :: _, _, h => by cases h

/-- The rebuilt call's first output buffer in memory is the original call's, its operands
evaluated. -/
theorem extOutArg_rebuild (f : Frame) : ∀ (args : List ExtArg) (ks : List CKind),
    cKinds args = some ks → Flat.extOutArg (cRebuild ks ((cOps args).map (Operand.eval f))) =
      (Flat.extOutArg args).map fun p => (.imm (p.1.eval f), .imm (p.2.eval f))
  | [], _, h => by cases h; rfl
  | .word _ :: as, ks, h | .mem _ _ :: as, ks, h => by
    simp only [cKinds, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [cOps, cRebuild, Flat.extOutArg, extOutArg_rebuild f as ks' h']
  | .outMem _ _ :: as, ks, h => by
    simp only [cKinds, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [cOps, cRebuild, Flat.extOutArg]
  | .bytes _ :: _, _, h | .out _ :: _, _, h => by cases h

/-- A C call rebuilt from its argument words, in any frame, runs as the Lin call it came from:
the same call, so the same event, result word, written bytes and world. -/
theorem extRun_rebuild (oracle : Oracle) (sym : String) (nr : Bool) {args : List ExtArg}
    {ks : List CKind} (hk : cKinds args = some ks) (f g : Frame) (hp : Heap) (w : World) :
    Flat.extRun oracle sym nr (cRebuild ks ((cOps args).map (Operand.eval f))) g hp w =
      Flat.extRun oracle sym nr args f hp w := by
  unfold Flat.extRun
  rw [extWords_rebuild f g args ks hk, extBytes_rebuild f g hp args ks hk,
    extCaps_rebuild f g args ks hk, extOutArg_rebuild f args ks hk]
  cases Flat.extOutArg args <;> rfl

/-- A C function as the program calls it, which is data: its symbol, whether it returns, the
kinds of its parameters, and its declared cost and stack. -/
structure CFn where
  /-- the function's symbol -/
  sym : String
  /-- whether a call halts the program -/
  noreturn : Bool := false
  /-- the kinds of its parameters, in order -/
  kinds : List CKind
  /-- the declared bound on its instructions, over the call's event -/
  cost : CostExp
  /-- the declared stack in bytes, counted from the stack pointer at the call -/
  stack : Nat

/-- The call that a C function's argument words `vs` and memory `hp` describe. -/
def CFn.call (x : CFn) (vs : List UInt64) (hp : Heap) : Call :=
  let args := cRebuild x.kinds vs
  ⟨x.sym, Flat.extWords Frame.zero args, Flat.extBytes hp Frame.zero args, Flat.extCaps Frame.zero args⟩

/-- The meaning of a C function: the call rebuilt from the argument words runs as Lin's `ext`
step runs it, so the oracle answers the call's event, the result word is the one result and the
bytes it writes back land in the output buffer. The region base is not read. -/
def CFn.mean (x : CFn) : Meaning := fun oracle _ vs hp w =>
  let r := Flat.extRun oracle x.sym x.noreturn (cRebuild x.kinds vs) Frame.zero hp w
  ⟨[r.1], r.2.1, r.2.2⟩

/-- The declared cost of a call, from its argument words and memory. The cost reads only the
call's word arguments and input buffers, so the reply in the event does not matter. -/
def CFn.costOf (x : CFn) (vs : List UInt64) (hp : Heap) : Nat :=
  x.cost.eval ((x.call vs hp).event ⟨0, []⟩)

/-- The output buffers handed to a C function with argument words `vs`, which are the bytes it
may write. -/
def cOutRanges : List CKind → List UInt64 → List (UInt64 × Nat)
  | .word :: ks, _ :: vs => cOutRanges ks vs
  | .mem :: ks, _ :: _ :: vs => cOutRanges ks vs
  | .outMem :: ks, a :: l :: vs => (a, l.toNat) :: cOutRanges ks vs
  | _, _ => []

/-- The number of argument words of a call of kinds `ks`. -/
def cWords : List CKind → Nat
  | [] => 0
  | .word :: ks => cWords ks + 1
  | _ :: ks => cWords ks + 2

/-- The signature of a C function under the x64 contract: its argument words, one result, its
declared stack, no scratch memory, its output buffers as the data it may write, and its declared
cost as its bound. -/
def CFn.sig (x : CFn) : Sig where
  args := cWords x.kinds
  rets := 1
  stack := x.stack
  memNeed := 0
  data := cOutRanges x.kinds
  cost := fun _ _ vs hp _ => x.costOf vs hp

/-- The contract of a C function as a function a module imports. -/
def CFn.export (x : CFn) : Export := ⟨x.sym, x.sig, x.mean, 0⟩

/-- The C-ABI conformance of the C functions `fns`, under the symbol assignment `symTab` and in
memories that satisfy `Ctx`. This is the only assumption a program with C calls makes about the
C code, and it is trusted. `Spec`, which `Holds` asks of each function, says that a call returns
to its caller with the stack pointer and the callee-saved registers as they were, leaves every
byte outside its output buffers and its stack as it was, executes at most the declared cost and
uses at most the declared stack, and that its result word, the bytes it writes and the world are
the oracle's answer for the call's event. No machine code produces an event for a C symbol, so the
machine model cannot discharge this assumption from a world that has not halted; it is the trust
boundary between the trace and the C code. -/
structure CAbi (symTab : String → Option UInt64) (Ctx : Memory → Prop) (fns : List CFn) : Prop where
  /-- the linker gives every C function an address -/
  placed : ∀ x ∈ fns, (symTab x.sym).isSome
  /-- the code at each C function's address meets its contract -/
  conforms : ∀ x ∈ fns, Holds symTab Ctx x.export

/-- A C function as an import of the open semantics: its meaning, its declared cost and its
declared stack rounded up to whole words. -/
def CFn.imp (x : CFn) : Imp :=
  ⟨x.mean, fun _ _ vs hp _ => x.costOf vs hp, 8 * ((x.stack + 7) / 8), fun _ _ _ _ _ => True⟩

/-- `Frame.writes` of one word is `Frame.set`. -/
theorem Frame.writes_one (f : Frame) (d : Nat) (v : UInt64) : f.writes d [v] = f.set d v := rfl

/-- The open semantics' call of a C function's import with the argument operands of a C call
reaches the state that Lin's `ext` step reaches, with the clock advanced by the declared cost. -/
theorem CFn.imp_exec (x : CFn) {args : List ExtArg} (hk : cKinds args = some x.kinds)
    (costModel : CostModel) (D : UInt64) (oracle : Oracle) (fn : Lin.Fn) (n : Option Nat) (d : Nat)
    (s : Lin.State) :
    Lin.exec costModel D oracle fn (.ext x.sym x.noreturn d args n) s =
      some { x.imp.exec D oracle (cOps args) d s with
        clock := s.clock } := by
  simp only [Lin.exec, Imp.exec, CFn.imp, CFn.mean]
  rw [extRun_rebuild oracle x.sym x.noreturn hk s.frame Frame.zero s.mem s.world]
  rfl

/-- A cost expression reads only an event's word arguments and input buffers, so two events of
the same call with different replies cost the same. -/
theorem CostExp.eval_event (ce : CostExp) (c : Call) (r r' : Reply) :
    ce.eval (c.event r) = ce.eval (c.event r') := by
  induction ce <;> simp_all [CostExp.eval, Call.event]

/-- The C function's import is charged what `SysCost.withC` charges each event of its call, when
the program declares the function with the cost `x.cost`. -/
theorem CFn.cost_event (x : CFn) {sys : SysCost} {cs : List (String × CExt)} {cx : CExt}
    (hl : cs.lookup x.sym = some cx) (hc : cx.cost = some x.cost) (vs : List UInt64) (hp : Heap)
    (r : Reply) : (sys.withC cs).event ((x.call vs hp).event r) = x.costOf vs hp := by
  rw [SysCost.withC_event (by simpa [Call.event, CFn.call] using hl) hc, CFn.costOf,
    CostExp.eval_event]

/-- From a running world, a C function's meaning records exactly one event, of its call. -/
theorem CFn.mean_events (x : CFn) (oracle : Oracle) (D : UInt64) (vs : List UInt64) (hp : Heap)
    {w : World} (hw : w.halted = false) :
    ∃ r, (x.mean oracle D vs hp w).world.events = w.events ++ [(x.call vs hp).event r] := by
  simp only [CFn.mean, Flat.extRun, CFn.call]
  split
  · simp only [World.call, hw]; cases x.noreturn <;> exact ⟨_, rfl⟩
  · simp only [World.ask_snd, World.call, hw]; cases x.noreturn <;> exact ⟨_, rfl⟩

/-- One step of the open semantics of `P'`, whose instruction at `s` calls the C function's
import with the C call's argument operands, reaches the state that one Lin step of `P` reaches
from `s`, where `P` makes the C call itself, with the clock advanced by the declared cost. -/
theorem ostep_cCall (x : CFn) {args : List ExtArg} (hk : cKinds args = some x.kinds)
    {costModel : CostModel} {D : UInt64} {P P' : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s₁ : Lin.State} {fn fn' : Lin.Fn} {n : Option Nat} {d g : Nat}
    (hfn : P.funs[s.fn]? = some fn) (hc : fn.code[s.pc]? = some (.ext x.sym x.noreturn d args n))
    (hfn' : P'.funs[s.fn]? = some fn') (hc' : fn'.code[s.pc]? = some (.call g (cOps args) d))
    (hg : I g = some x.imp) (hw : s.world.halted = false)
    (hs : Lin.step costModel D P oracle s = some s₁) :
    ostep costModel D P' I oracle s =
      some { s₁ with clock := s₁.clock + x.costOf ((cOps args).map (Operand.eval s.frame)) s.mem } := by
  simp only [Lin.step, hw, hfn, hc, Bool.false_eq_true, ite_false] at hs
  split at hs
  · rw [CFn.imp_exec x hk] at hs
    cases hs
    simp [ostep, hw, impAt, hfn', hc', hg, Imp.exec, CFn.imp]
  · cases hs

end Millipede.Comp.X64

namespace Millipede.X64

/-- A C call is selected only on a platform that accepts C calls and under the standard
convention, and then as the block `cCallBlock`. -/
theorem selInstr_cCall {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {P : Lin.Prog}
    {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool} {x : Nat} {args : List Flat.ExtArg}
    {n : Nat} {pl : Plat} {r : List SI × List (String × List UInt8)}
    (h : selInstr k c mb lvo P i pc fn (.ext sym nr x args (some n)) pl = .ok r) :
    pl.cCalls = true ∧ mb.abi = true ∧ cCallBlock k c i pc sym x args = .ok r := by
  simp only [selInstr] at h
  split at h
  · simp_all
  · cases h

/-- The block of a C call ends with the call of the function's symbol and the move of the result
from `rax` to its location. -/
theorem cCallBlock_call {k c i pc : Nat} {sym : String} {x : Nat} {args : List Flat.ExtArg}
    {b : List SI} {items : List (String × List UInt8)}
    (h : cCallBlock k c i pc sym x args = .ok (b, items)) :
    ∃ pre, b = pre ++ .call (.sym sym) :: ops (stTo k c x .rax) := by
  unfold cCallBlock at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp only [] at h
        split at h
        · cases h
        · cases h; exact ⟨_, rfl⟩

end Millipede.X64

namespace Millipede.Comp.X64

/-- The C functions `fns` are those of program `p` compiled to the Lin program `P'`, which is
proof-only evidence: every C call of `P'` calls a function of `fns` with arguments of its kinds,
and each function of `fns` carries the cost and the stack that `p` declares. -/
structure CFnsOf (p : Program) (P' : Lin.Prog) (fns : List CFn) : Prop where
  /-- every C call of `P'` is a call of a function of `fns` -/
  calls : ∀ fn ∈ P'.funs, ∀ sym nr d args n, Lin.Instr.ext sym nr d args (some n) ∈ fn.code →
    ∃ y ∈ fns, y.sym = sym ∧ y.noreturn = nr ∧ cKinds args = some y.kinds
  /-- each function of `fns` has the cost and stack that `p` declares -/
  declared : ∀ y ∈ fns, ∃ cx, p.cExts.lookup y.sym = some cx ∧ cx.cost = some y.cost ∧
    cx.stack = some y.stack

/-- The soundness of a program compiled with C calls on x64 Linux, under C-ABI conformance. The
program's selected code on the platform `cPlat`, as a module that imports the contracts of its C
functions, runs as the source program does from every start, provided `CAbi` holds: it never gets
stuck, produces the source's events with each C call as its one event, keeps its stack within the
source's bound, and runs each reactor step within the source's bound where each C call is charged
its declared cost. The hypotheses are those of `entrySound_whole` with the platform `cPlat`. It is
open: the backend's simulation of `cCallBlock` against Lin's `ext` step, which `Sel.Cases.ext`
excludes today, is not proved. -/
def CCallSound.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (mb : Sel.Flags)
    (A : Asm.Prog Millipede.X64.arch) (entry : String) (sz : Nat) (fns : List CFn) (D : UInt64),
    Compile.checks p = true → Flat.lower p = .ok fp → p.Safe → Millipede.X64.KC k c →
    RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c →
    Millipede.X64.select k c P' mb Compile.cPlat = .ok A →
    Millipede.X64.budgetAt (k, c) Millipede.X64.costModel P' mb Compile.cPlat = true →
    (∃ f, A.funs[P'.main]? = some f ∧ f.name = entry) →
    P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz → CFnsOf p P' fns →
    ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop),
      (∀ a, symTab Sel.memSym = some a → a = D) → Stable Ctx →
      (∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX) → CAbi symTab Ctx fns →
      ∀ s₀ : MState Millipede.X64.Regs, Ctx s₀.mem → Start ⟨A, fns.map CFn.export, []⟩ symTab entry sz s₀ →
      ∀ oracle : Oracle,
        let m := Machine.run x64Linux s₀ oracle
        let costModel := { x64Linux.costModel with sys := p.sysCost x64Linux.costModel.sys }
        m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧
          m.StackWithin (p.stackBytes x64Linux.frameModel) ∧
          m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle costModel)

end Millipede.Comp.X64
