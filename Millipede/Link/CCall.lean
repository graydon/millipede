module

public import Millipede.Link.X64Abi
public import Millipede.Target.X64.SelectCall
public import Millipede.Object.ElfRel.Objects
public import Millipede.Compile.CCheck

@[expose] public section

/-!
# Calls of C functions as Link-layer contracts

A program calls a C function by its symbol, and in the source semantics the call is one event of
the trace, which the environment oracle answers with the result word and the bytes the function
writes back. The program trusts one thing about the C code, that it conforms to the C ABI, and
this module states that assumption, `CAbi`. The linker places each C function, and the code at its
address returns to its caller, or halts when the function is declared not to return, with the
callee-saved registers and the stack pointer as they were. It writes no byte of Millipede's memory,
which is the stack above its return address, other than its output buffer, it runs none of the
program's code, and it stays within its declared cost and stack.

A C function is described by a `CFn`, which is data: its symbol, the kinds of its parameters, and
its declared cost and stack. A call passes one argument word for a word parameter and two, the
address and the length, for a buffer. `CAbi` leaves the result word and the bytes of the output
buffer free, and it says nothing of memory outside Millipede's, so the C code may keep state of its
own, such as statics, and its answer may depend on it.

On the machine the C code runs as instructions, and its own system calls are events of the machine
trace. Whatever word and bytes it returns become the oracle's answer for the call's event, the
reply `CFn.reply`, and `cOutcome` is Lin's step of the call under that reply. The machine trace and
the source trace then differ at each C call, where the machine records the C code's own system calls
and the source records the call's one event. `CCollapse` relates the two: the machine trace is the
source trace with each event of a C symbol replaced by a list of machine events. The source
environment that answers each C call with what the C code returned exists only once the machine has
run, so `CCallSound.Statement`, the soundness of a program compiled with C calls, chooses it after
the machine's oracle. It follows from the backend's run of such a program, `CRun.Statement`
(Millipede/Link/CCallSound.lean), and `ccallSound` (Millipede/Link/CDriveProof.lean) proves it.

## Theorem map

- `rebuild_parts` says that the call rebuilt from a C call's argument words, as `CFn.call` rebuilds
  it, has the Lin call's word arguments, buffer lengths and output capacities, a constant buffer
  becoming a buffer at its data item's address. `cArgsOf_some` and `cArgsOf_length` say that a call
  whose signature `cSig` has C kinds has `cWords` argument words.
- `extRun_reply` says that Lin's step of a returning C call under the reply `CFn.reply` delivers
  the reply's word, writes the output buffer with the C code's bytes, from `cOutRanges_words`,
  `extCaps_sig` and `writeBytes_read`, and stores the reply's second word at the call's second-word
  destination (`hiStore`).
- `CFn.costOf_heap` says that the declared cost does not depend on memory (`CostExp.eval_congr`),
  `CFn.costOf_words` that over the argument words it is the cost `CFn.costAt` of Lin's call, from
  `rebuild_parts`, and `CFn.cost_event` that `CFn.costAt` is what `Program.sysCost` charges the
  call's event.
- `CFnsOf.of_cCallsOk` says that the C functions `cFns` that `cFnOf` finds at the calls of a
  program which passes the compiler's check `cCallsOk` satisfy `CFnsOf`, when every declaration
  gives a cost and a stack.
- `CCollapse.nil_iff` says that with no C symbols the collapse is equality of traces.
- `selInstr_cCall` says that a C call is selected only on a platform that accepts C calls, as the
  block `cCallBlock`.
-/

namespace Millipede.Comp.X64

open Flat (Operand ExtArg Frame Heap)

/-- The value of an argument word of a C call in frame `f`, where the symbol assignment `symTab`
gives the address of the data item that holds a constant buffer. -/
def cWordVal (symTab : String → Option UInt64) (f : Frame) : Millipede.X64.CWord → UInt64
  | .op o => o.eval f
  | .data nm => (symTab nm).getD 0

/-- The call of kinds `ks` rebuilt from its argument words `vs`, each operand an immediate. -/
def cRebuild : List CKind → List UInt64 → List ExtArg
  | .word :: ks, v :: vs => .word (.imm v) :: cRebuild ks vs
  | .mem :: ks, a :: l :: vs => .mem (.imm a) (.imm l) :: cRebuild ks vs
  | .outMem :: ks, a :: l :: vs => .outMem (.imm a) (.imm l) :: cRebuild ks vs
  | _, _ => []

/-- The call of the symbol `sym` with arguments `args` in frame `f` and memory `hp`, as Lin's `ext`
step makes it. -/
def cCallOf (sym : String) (args : List ExtArg) (f : Frame) (hp : Heap) : Call :=
  ⟨sym, Flat.extWords f args, Flat.extBytes hp f args, Flat.extCaps f args⟩

/-- A C call with C kinds has its argument words: one for a word, and two, the address and the
length, for a buffer, constant buffers included. -/
theorem cArgsOf_some (base : String) : ∀ (args : List ExtArg) (ks : List CKind) (j : Nat),
    cSig args = some ks → ∃ ca, Millipede.X64.cArgsOf base j args = some ca
  | [], ks, j, h => by cases h; exact ⟨_, rfl⟩
  | .word _ :: as, ks, j, h | .mem _ _ :: as, ks, j, h | .outMem _ _ :: as, ks, j, h => by
    simp only [cSig, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    obtain ⟨ca, hc⟩ := cArgsOf_some base as ks' j h'
    simp [Millipede.X64.cArgsOf, hc]
  | .bytes _ :: as, ks, j, h => by
    simp only [cSig] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks', h', rfl⟩ := h
      obtain ⟨ca, hc⟩ := cArgsOf_some base as ks' (j + 1) h'
      simp [Millipede.X64.cArgsOf, hc]
    · cases h
  | .out _ :: _, _, _, h => by cases h
  | .wordOut _ :: as, ks, j, h => by
    simp only [cSig] at h
    simpa [Millipede.X64.cArgsOf] using cArgsOf_some base as ks j h

/-- The call of a C function rebuilt from its argument words, in any frame and memory, has the
original call's word arguments, the lengths of its input buffers and its output capacities. A
constant buffer becomes a buffer in memory at its data item's address, of the same length. -/
theorem rebuild_parts (symTab : String → Option UInt64) (f g : Frame) (hp hp' : Heap) (base : String) :
    ∀ (args : List ExtArg) (ks : List CKind) (j : Nat) (ca : Millipede.X64.CArgs),
    cSig args = some ks → Millipede.X64.cArgsOf base j args = some ca →
    let r := cRebuild ks (ca.words.map (cWordVal symTab f))
    Flat.extWords g r = Flat.extWords f args ∧
      (Flat.extBytes hp' g r).map List.length = (Flat.extBytes hp f args).map List.length ∧
      Flat.extCaps g r = Flat.extCaps f args
  | [], ks, j, ca, h, hc => by
    cases h; cases hc; simp [cRebuild, Flat.extWords, Flat.extBytes, Flat.extCaps]
  | .word _ :: as, ks, j, ca, h, hc | .mem _ _ :: as, ks, j, ca, h, hc
  | .outMem _ _ :: as, ks, j, ca, h, hc => by
    simp only [cSig, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    obtain ⟨e1, e2, e3⟩ := rebuild_parts symTab f g hp hp' base as ks' j ca' h' hc'
    simp_all [cWordVal, cRebuild, Flat.extWords, Flat.extBytes, Flat.extCaps, Flat.Heap.read]
  | .bytes bs :: as, ks, j, ca, h, hc => by
    simp only [cSig] at h
    split at h
    · rename_i hlt
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks', h', rfl⟩ := h
      simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
      obtain ⟨ca', hc', rfl⟩ := hc
      obtain ⟨e1, e2, e3⟩ := rebuild_parts symTab f g hp hp' base as ks' (j + 1) ca' h' hc'
      simp_all [cWordVal, cRebuild, Flat.extWords, Flat.extBytes, Flat.extCaps, Flat.Heap.read,
        Nat.mod_eq_of_lt hlt]
    · cases h
  | .out _ :: _, _, _, _, h, _ => by cases h
  | .wordOut _ :: as, ks, j, ca, h, hc => by
    simp only [cSig] at h
    simp only [Millipede.X64.cArgsOf] at hc
    simpa [Flat.extWords, Flat.extBytes, Flat.extCaps] using rebuild_parts symTab f g hp hp' base as ks j ca h hc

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

/-- The declared cost of a call, from its argument words and memory. The cost reads only the
call's word arguments and input buffers, so the reply in the event does not matter. -/
def CFn.costOf (x : CFn) (vs : List UInt64) (hp : Heap) : Nat :=
  x.cost.eval ((x.call vs hp).event ⟨0, [], 0⟩)

/-- The output buffer a C function with argument words `vs` may write, which is its first one,
because the source's call writes back the bytes of its first output buffer only. -/
def cOutRanges : List CKind → List UInt64 → List (UInt64 × Nat)
  | .word :: ks, _ :: vs => cOutRanges ks vs
  | .mem :: ks, _ :: _ :: vs => cOutRanges ks vs
  | .outMem :: _, a :: l :: _ => [(a, l.toNat)]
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
  data := cOutRanges x.kinds
  cost := fun _ vs hp _ => x.costOf vs hp

/-- The bytes of Millipede's own memory at a call whose return address is at `sp`: its stack above
the return address, up to `2^47`, the top of a Linux process's user addresses. Every frame of the
program and every function's data block lies there, so a C function may write anything else it
can, such as its own statics, because the program does not read it. -/
def MpMem (sp a : UInt64) : Prop :=
  Memory.InRange (sp + 8) (2 ^ 47 - (sp.toNat + 8)) a

/-- State `s'` is a return, under the C ABI, of the call of the C function `x` entered at `s` with
argument words `args`. This is proof-only
evidence. The result word and the bytes of the output buffer are whatever the code left. -/
structure CFn.Returns (x : CFn) (args : List UInt64) (s s' : MState Millipede.X64.Regs) :
    Prop where
  /-- the function returns to the address its caller pushed -/
  pc : s.mem.readWord (s.regs.gpr .rsp) 8 = some s'.regs.rip
  /-- the return pops the return address -/
  sp : s'.regs.gpr .rsp = s.regs.gpr .rsp + 8
  /-- the callee-saved registers are as they were -/
  saved : ∀ r ∈ savedRegs, s'.regs.gpr r = s.regs.gpr r
  /-- the permissions and the bytes that are not writable are as they were -/
  frame : Memory.Frame s.mem s'.mem
  /-- the function did not exit -/
  running : s'.world.halted = false
  /-- every byte of Millipede's memory outside the call's stack and its output buffer is as it
  was -/
  keeps : ∀ a, MpMem (s.regs.gpr .rsp) a → ¬ x.sig.Scratch (s.regs.gpr .rsp) a →
    (∀ r ∈ cOutRanges x.kinds args, ¬ Memory.InRange r.1 r.2 a) → s'.mem.bytes a = s.mem.bytes a

/-- The code at `ag` conforms to the C ABI as the C function `x`, in memories that satisfy `Ctx`.
From every entry that meets `x`'s signature the
machine runs, within the declared cost and with `rsp` at every state of the run at most the declared
stack below the caller's `rsp` before the call, to a state whose world extends the entry's world by
some events, the C code's own system calls. No state of the run after the entry and before that state
has its `pc` at an address of `own`, the program's code, so the C code neither calls back into the
program nor runs any of its instructions. That state has halted when `x` does not return, and is otherwise a return,
`CFn.Returns`. -/
def CFn.Abi (Ctx : Memory → Prop) (own : UInt64 → Prop) (x : CFn) (ag : UInt64) : Prop :=
  ∀ (oracle : Oracle) (args : List UInt64) (s : MState Millipede.X64.Regs), Ctx s.mem → Pre x.sig ag args s →
    ∃ n s' c, msem.run oracle (s, 0) n = some (s', c) ∧ c ≤ x.costOf args s.mem.bytes ∧
      (∀ i, i ≤ n → ∃ t, msem.run oracle (s, 0) i = some t ∧
        (s.regs.gpr .rsp + 8 - t.1.regs.gpr .rsp).toNat ≤ x.stack) ∧
      (∃ es, s'.world.events = s.world.events ++ es) ∧
      (∀ i t, 0 < i → i < n → msem.run oracle (s, 0) i = some t → ¬ own t.1.regs.rip) ∧
      (if x.noreturn then s'.world.halted = true else x.Returns args s s')

/-- The C-ABI conformance of the C functions `fns`, under the symbol assignment `symTab`, in
memories that satisfy `Ctx` and for the program's code at the addresses `own`. This is the only
assumption a program with C calls makes about the C code, and it is trusted. The linker places each
function outside the program's code, and the code at its address returns, or halts when the function does not return, with the
stack pointer and the callee-saved registers as they were, having written no byte of Millipede's
memory but its output buffer and its stack, without running any of the program's code, within its declared cost and stack. The result word and
the bytes the function writes into its output buffer are free, and so is the function's own memory,
so the function may keep state of its own. -/
structure CAbi (symTab : String → Option UInt64) (Ctx : Memory → Prop) (own : UInt64 → Prop)
    (fns : List CFn) : Prop where
  /-- the linker gives every C function an address -/
  placed : ∀ x ∈ fns, (symTab x.sym).isSome
  /-- the code at each C function's address conforms to the C ABI -/
  abi : ∀ x ∈ fns, ∀ ag, symTab x.sym = some ag → x.Abi Ctx own ag
  /-- the linker places each C function outside the program's code, so a call of a C function is
  a call of none of the program's own functions -/
  outside : ∀ x ∈ fns, ∀ ag, symTab x.sym = some ag → ¬ own ag

/-- The address `y` lies in the code of a function of `A` placed by `symTab`. -/
def CodeAt (A : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64) (y : UInt64) : Prop :=
  ∃ g ∈ A.funs, ∃ b, symTab g.name = some b ∧ (y - b).toNat < Asm.seqSize _ g.code

/-- An oracle that answers every call with the reply `r`. -/
def Oracle.const (r : Reply) : Oracle := ⟨fun _ _ => r⟩

/-- The reply that the C function `x`, called with argument words `vs`, gave when it returned the
words `res` in `rax` and `res2` in `rdx` with memory `h`: those words, and the bytes of its output
buffer in `h`. -/
def CFn.reply (x : CFn) (vs : List UInt64) (res res2 : UInt64) (h : Heap) : Reply :=
  ⟨res, (cOutRanges x.kinds vs).map fun r => h.read r.1 r.2, res2⟩

/-- Lin's memory `hp` after a call with arguments `args` in frame `f` stores the second result word
`v` at its second-word destination, and `hp` itself for a call without one. -/
def hiStore (args : List ExtArg) (f : Frame) (hp : Heap) (v : UInt64) : Heap :=
  match Flat.extHiArg args with
  | none => hp
  | some a => hp.store .w64 (a.eval f) v

/-- The outcome of a call of the C function `x` from Lin state `s` with arguments `args`, which
the C code answered with reply `r` after its own system calls `es`: the result word and memory of
Lin's `ext` step under that reply, and the world extended by `es`, halted when `x` does not return. -/
def cOutcome (x : CFn) (s : Lin.State) (args : List ExtArg) (r : Reply) (es : List Event) : Outcome :=
  let e := Flat.extRun (Oracle.const r) x.sym x.noreturn args s.frame s.mem s.world
  ⟨[e.1], e.2.1, ⟨s.world.events ++ es, x.noreturn⟩⟩

/-- A cost expression reads only an event's word arguments and input buffers, so two events of
the same call with different replies cost the same. -/
theorem CostExp.eval_event (ce : CostExp) (c : Call) (r r' : Reply) :
    ce.eval (c.event r) = ce.eval (c.event r') := by
  induction ce <;> simp_all [CostExp.eval, Call.event]

/-- A cost expression reads only the word arguments and the lengths of the input buffers. -/
theorem CostExp.eval_congr (ce : CostExp) {e e' : Event} (ha : e.args = e'.args)
    (hb : e.bytesIn.map List.length = e'.bytesIn.map List.length) : ce.eval e = ce.eval e' := by
  induction ce with
  | len j _ =>
    simp only [CostExp.eval]
    have := congrArg (fun l => l[j]?.getD 0) hb
    revert this
    simp only [List.getElem?_map]
    cases e.bytesIn[j]? <;> cases e'.bytesIn[j]? <;> simp
  | _ => simp_all [CostExp.eval]

/-- The input buffers of a call have the same lengths in every memory. -/
theorem extBytes_lengths (h h' : Heap) (f : Frame) : ∀ args : List ExtArg,
    (Flat.extBytes h f args).map List.length = (Flat.extBytes h' f args).map List.length
  | [] => rfl
  | .word _ :: as | .bytes _ :: as | .out _ :: as | .outMem _ _ :: as | .wordOut _ :: as => by
    simp [Flat.extBytes, extBytes_lengths h h' f as]
  | .mem _ _ :: as => by simp [Flat.extBytes, Flat.Heap.read, extBytes_lengths h h' f as]

/-- The declared cost of a C call does not depend on memory, because it reads only the word
arguments and the lengths of the input buffers. -/
theorem CFn.costOf_heap (x : CFn) (vs : List UInt64) (h h' : Heap) : x.costOf vs h = x.costOf vs h' :=
  CostExp.eval_congr _ rfl (extBytes_lengths h h' _ _)

/-- The declared cost of the C function `x` at Lin's call with arguments `args` in frame `f` and
memory `hp`. It reads only the call's word arguments and the lengths of its input buffers. -/
def CFn.costAt (x : CFn) (args : List ExtArg) (f : Frame) (hp : Heap) : Nat :=
  x.cost.eval ((cCallOf x.sym args f hp).event ⟨0, [], 0⟩)

/-- Lin's call of a C function is charged what `SysCost.withC` charges each event of the call, when
the program declares the function with the cost `x.cost`. -/
theorem CFn.cost_event (x : CFn) {sys : SysCost} {cs : List (String × CExt)} {cx : CExt}
    (hl : cs.lookup x.sym = some cx) (hc : cx.cost = some x.cost) (args : List ExtArg) (f : Frame)
    (hp : Heap) (r : Reply) : (sys.withC cs).event ((cCallOf x.sym args f hp).event r) = x.costAt args f hp := by
  rw [SysCost.withC_event (by simpa [Call.event, cCallOf] using hl) hc, CFn.costAt,
    CostExp.eval_event]

/-- The declared cost of a C call over its argument words, which bounds the C code's run under
`CFn.Abi`, is its declared cost at Lin's call, in any memory, because both read the same word
arguments and buffer lengths. -/
theorem CFn.costOf_words (x : CFn) (symTab : String → Option UInt64) (f : Frame) (h hp : Heap)
    {base : String} {j : Nat} {args : List ExtArg} {ca : Millipede.X64.CArgs}
    (hk : cSig args = some x.kinds) (hc : Millipede.X64.cArgsOf base j args = some ca) :
    x.costOf (ca.words.map (cWordVal symTab f)) h = x.costAt args f hp := by
  obtain ⟨e1, e2, -⟩ := rebuild_parts symTab f Frame.zero hp h base args x.kinds j ca hk hc
  exact CostExp.eval_congr _ e1 e2

/-- A C call of kinds `ks` has `cWords ks` argument words. -/
theorem cArgsOf_length (base : String) : ∀ (args : List ExtArg) (ks : List CKind) (j : Nat)
    (ca : Millipede.X64.CArgs), cSig args = some ks → Millipede.X64.cArgsOf base j args = some ca →
    ca.words.length = cWords ks
  | [], ks, j, ca, h, hc => by cases h; cases hc; rfl
  | .word _ :: as, ks, j, ca, h, hc | .mem _ _ :: as, ks, j, ca, h, hc
  | .outMem _ _ :: as, ks, j, ca, h, hc => by
    simp only [cSig, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    simp [cWords, cArgsOf_length base as ks' j ca' h' hc']
  | .bytes _ :: as, ks, j, ca, h, hc => by
    simp only [cSig] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks', h', rfl⟩ := h
      simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
      obtain ⟨ca', hc', rfl⟩ := hc
      simp [cWords, cArgsOf_length base as ks' (j + 1) ca' h' hc']
    · cases h
  | .out _ :: _, _, _, _, h, _ => by cases h
  | .wordOut _ :: as, ks, j, ca, h, hc => by
    simp only [cSig] at h
    simp only [Millipede.X64.cArgsOf] at hc
    exact cArgsOf_length base as ks j ca h hc

/-- The output buffer of a C call whose arguments have C kinds is its first output buffer in
memory, at the address and with the length its operands hold. -/
theorem cOutRanges_words (symTab : String → Option UInt64) (f : Frame) (base : String) :
    ∀ (args : List ExtArg) (ks : List CKind) (j : Nat) (ca : Millipede.X64.CArgs),
    cSig args = some ks → Millipede.X64.cArgsOf base j args = some ca →
    cOutRanges ks (ca.words.map (cWordVal symTab f)) =
      ((Flat.extOutArg args).map fun p => (p.1.eval f, (p.2.eval f).toNat)).toList
  | [], ks, j, ca, h, hc => by cases h; cases hc; rfl
  | .word _ :: as, ks, j, ca, h, hc | .mem _ _ :: as, ks, j, ca, h, hc
  | .outMem _ _ :: as, ks, j, ca, h, hc => by
    simp only [cSig, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    simp [cWordVal, cOutRanges, Flat.extOutArg, cOutRanges_words symTab f base as ks' j ca' h' hc']
  | .bytes _ :: as, ks, j, ca, h, hc => by
    simp only [cSig] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks', h', rfl⟩ := h
      simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
      obtain ⟨ca', hc', rfl⟩ := hc
      simp [cWordVal, cOutRanges, Flat.extOutArg, cOutRanges_words symTab f base as ks' (j + 1) ca' h' hc']
    · cases h
  | .out _ :: _, _, _, _, h, _ => by cases h
  | .wordOut _ :: as, ks, j, ca, h, hc => by
    simp only [cSig] at h
    simp only [Millipede.X64.cArgsOf] at hc
    simpa [Flat.extOutArg] using cOutRanges_words symTab f base as ks j ca h hc

/-- The output capacities of a C call whose arguments have C kinds start with its first output
buffer's length, and are none without an output buffer in memory. -/
theorem extCaps_sig (f : Frame) : ∀ (args : List ExtArg) (ks : List CKind), cSig args = some ks →
    (Flat.extOutArg args = none → Flat.extCaps f args = []) ∧
    ∀ a c, Flat.extOutArg args = some (a, c) → (Flat.extCaps f args).head? = some (c.eval f).toNat
  | [], _, _ => by simp [Flat.extOutArg, Flat.extCaps]
  | .word _ :: as, ks, h | .mem _ _ :: as, ks, h => by
    simp only [cSig, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simpa [Flat.extOutArg, Flat.extCaps] using extCaps_sig f as ks' h'
  | .bytes _ :: as, ks, h => by
    simp only [cSig] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks', h', rfl⟩ := h
      simpa [Flat.extOutArg, Flat.extCaps] using extCaps_sig f as ks' h'
    · cases h
  | .outMem _ _ :: as, ks, h => by simp [Flat.extOutArg, Flat.extCaps]
  | .out _ :: _, _, h => by cases h
  | .wordOut _ :: as, ks, h => by
    simp only [cSig] at h
    simpa [Flat.extOutArg, Flat.extCaps] using extCaps_sig f as ks h

/-- Writing the `l` bytes that `h` holds from `a` makes each byte in that range `h`'s and leaves
every other as it was. -/
theorem writeBytes_read (hp h : Heap) (y : UInt64) : ∀ (l : Nat) (a : UInt64), l < 2 ^ 64 →
    hp.writeBytes a (h.read a l) y = if (y - a).toNat < l then h y else hp y := by
  intro l
  induction l generalizing hp with
  | zero => intro a _; simp [Flat.Heap.read, Flat.Heap.writeBytes]
  | succ l ih =>
    intro a hl
    have hr : h.read a (l + 1) = h a :: h.read (a + 1) l := by
      simp only [Flat.Heap.read, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · exact List.map_congr_left fun i _ => by simp [Function.comp, UInt64.ofNat_add]; grind
    rw [hr, Flat.Heap.writeBytes, ih _ _ (by omega)]
    simp only [Flat.Heap.store8]
    by_cases e : y = a
    · subst e
      have : (y - (y + 1)).toNat = 2 ^ 64 - 1 := by
        rw [show y - (y + 1) = -1 by grind]; rfl
      have hn : ¬ (2 ^ 64 - 1 < l) := by omega
      rw [this]; simp only [hn, ite_false]; simp
    · have : (y - a).toNat = (y - (a + 1)).toNat + 1 := by
        have h1 : y - a = (y - (a + 1)) + 1 := by grind
        have h2 : y - (a + 1) ≠ -1 := fun h' => e (by grind)
        rw [h1, UInt64.toNat_add]
        have : (y - (a + 1)).toNat < 2 ^ 64 - 1 := by
          have := UInt64.toNat_lt (y - (a + 1))
          rcases Nat.lt_or_ge (y - (a + 1)).toNat (2 ^ 64 - 1) with h | h
          · exact h
          · exact absurd (UInt64.toNat_inj.1 (by simp; omega)) h2
        simp; omega
      simp only [e, ite_false, this]
      by_cases hh : (y - (a + 1)).toNat < l <;> simp [hh]

/-- Lin's `ext` step of a call of the C function `x` that returns, from a running world and under
the reply `x.reply vs res res2 h` for argument words `vs` whose output buffer is the call's, delivers
`res`, writes the output buffer with `h`'s bytes and every other byte as `hiStore` leaves it, which
stores `res2` at the second-word destination. A call has no second-word destination next to an
output buffer. -/
theorem extRun_reply (x : CFn) {args : List ExtArg} (hk : cSig args = some x.kinds) (f : Frame)
    {vs : List UInt64}
    (hr : cOutRanges x.kinds vs = ((Flat.extOutArg args).map fun p => (p.1.eval f, (p.2.eval f).toNat)).toList)
    (hho : Flat.extHiArg args = none ∨ Flat.extOutArg args = none)
    (hp h : Heap) {w : World} (hw : w.halted = false) (res res2 : UInt64) :
    let e := Flat.extRun (Oracle.const (x.reply vs res res2 h)) x.sym false args f hp w
    e.1 = res ∧ (∀ q ∈ cOutRanges x.kinds vs, ∀ y, Memory.InRange q.1 q.2 y → e.2.1 y = h y) ∧
      ∀ y, (∀ q ∈ cOutRanges x.kinds vs, ¬ Memory.InRange q.1 q.2 y) →
        e.2.1 y = hiStore args f hp res2 y := by
  intro e
  obtain ⟨hc1, hc2⟩ := extCaps_sig f args x.kinds hk
  simp only [e, Flat.extRun]
  split
  · rename_i ho
    rw [ho] at hr
    simp only [Option.map_none, Option.toList] at hr
    -- without an output buffer: the result word, and the second word at its destination
    cases hh : Flat.extHiArg args <;>
      simp [World.call, World.ask, hw, Call.value, hc1 ho, CFn.reply, Oracle.const, hr, hiStore, hh]
  · rename_i a c ho
    have hhi : Flat.extHiArg args = none := hho.resolve_right (by rw [ho]; simp)
    simp only [hiStore, hhi]
    have hcap := hc2 a c ho
    rw [ho] at hr
    obtain ⟨cap, rest, hcs⟩ : ∃ cap rest, Flat.extCaps f args = cap :: rest := by
      cases hh : Flat.extCaps f args with
      | nil => rw [hh] at hcap; cases hcap
      | cons cap rest => exact ⟨cap, rest, rfl⟩
    rw [hcs] at hcap
    simp only [List.head?_cons, Option.some.injEq] at hcap
    subst hcap
    have hw' : ∀ y, (Flat.Heap.writeBytes hp (a.eval f)
        ((fitOut (Flat.extCaps f args) [h.read (a.eval f) (c.eval f).toNat]).headD [])) y =
        if (y - a.eval f).toNat < (c.eval f).toNat then h y else hp y := fun y => by
      rw [hcs, fitOut, List.headD_cons, List.take_of_length_le (by simp [Flat.Heap.read]),
        writeBytes_read hp h y _ _ (UInt64.toNat_lt _)]
    simp only [World.ask, hw, Bool.false_eq_true, ite_false, Oracle.const, CFn.reply, hr,
      Option.toList, Option.map_some, List.map_cons, List.map_nil]
    refine ⟨by simp, ?_, ?_⟩
    · intro q hq y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      have hp' : (y - Operand.eval f a).toNat < (Operand.eval f c).toNat := hy
      rw [hw' y]; simp only [hp', ite_true]
    · intro y hy
      have hn : ¬ (y - Operand.eval f a).toNat < (Operand.eval f c).toNat := hy _ List.mem_cons_self
      rw [hw' y]; simp only [hn, ite_false]

end Millipede.Comp.X64

namespace Millipede.X64

/-- A C call is selected only on a platform that accepts C calls and in a program that passes the
platform's check of alignment, and then as the block `cCallBlock`. -/
theorem selInstr_cCall {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {P : Lin.Prog}
    {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool} {x : Nat} {args : List Flat.ExtArg}
    {n : Nat} {pl : Plat} {r : List SI × List (String × List UInt8)}
    (h : selInstr k c mb lvo P i pc fn (.ext sym nr x args (some n)) pl = .ok r) :
    pl.cCalls = true ∧ pl.align P = true ∧ cCallBlock k c i pc fn.frame sym x args = .ok r := by
  simp only [selInstr] at h
  split at h
  · split at h
    · simp_all
    · cases h
  · cases h

end Millipede.X64

namespace Millipede.Comp.X64

/-- The C functions `fns` are those that the Lin program `P'` calls under the declarations `exts`,
which is proof-only evidence: every C call of `P'` calls a function of `fns` with arguments of its
kinds, each function of `fns` carries the cost and the stack that `exts` declares, and each C call
carries the stack of its function. A compiled program's declarations are its source's `cExts`. -/
structure CFnsOf (exts : List (String × CExt)) (P' : Lin.Prog) (fns : List CFn) : Prop where
  /-- every C call of `P'` is a call of a function of `fns` -/
  calls : ∀ fn ∈ P'.funs, ∀ sym nr d args n, Lin.Instr.ext sym nr d args (some n) ∈ fn.code →
    ∃ y ∈ fns, y.sym = sym ∧ y.noreturn = nr ∧ cSig args = some y.kinds
  /-- each function of `fns` has the cost and stack that `exts` declares -/
  declared : ∀ y ∈ fns, ∃ cx, exts.lookup y.sym = some cx ∧ cx.cost = some y.cost ∧
    cx.stack = some y.stack
  /-- every C call of `P'` declares the stack of each function of `fns` with its symbol -/
  stack : ∀ fn ∈ P'.funs, ∀ sym nr d args n, Lin.Instr.ext sym nr d args (some n) ∈ fn.code →
    ∀ y ∈ fns, y.sym = sym → y.stack = n
  /-- no system call of `P'` has the symbol of a C function, as the elaborator refuses C functions
  named `read`, `write` or `exit` -/
  apart : ∀ fn ∈ P'.funs, ∀ sym nr d args, Lin.Instr.ext sym nr d args none ∈ fn.code →
    sym ∉ fns.map CFn.sym

/-- A key that `List.lookup` finds is paired in the list with what it finds. -/
theorem mem_of_lookup {β : Type} : ∀ {l : List (String × β)} {a : String} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- The C function that instruction `ins` calls under the declarations `exts`: its symbol, whether
it returns, the kinds of its arguments, the declared cost and the stack the call carries. It is
`none` when `ins` is not a C call or its function declares no cost. -/
def cFnOf (exts : List (String × CExt)) : Lin.Instr → Option CFn
  | .ext sym nr _ args (some n) => do
    let kinds ← cSig args
    let cx ← exts.lookup sym
    let cost ← cx.cost
    pure { sym, noreturn := nr, kinds, cost, stack := n }
  | _ => none

/-- The C functions that the Lin program `P` calls under the declarations `exts`, one per call. -/
def cFns (exts : List (String × CExt)) (P : Lin.Prog) : List CFn :=
  P.funs.flatMap fun fn => fn.code.filterMap (cFnOf exts)

/-- What `cFnOf` finds is the function of a C call whose arguments have its kinds and whose
declaration in `exts` gives its cost. -/
theorem cFnOf_spec {exts : List (String × CExt)} {ins : Lin.Instr} {y : CFn}
    (h : cFnOf exts ins = some y) : ∃ d args, ins = .ext y.sym y.noreturn d args (some y.stack) ∧
      cSig args = some y.kinds ∧ ∃ cx, exts.lookup y.sym = some cx ∧ cx.cost = some y.cost := by
  cases ins <;> simp only [cFnOf, reduceCtorEq] at h
  rename_i sym nr d args c
  cases c <;> simp only [reduceCtorEq] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨ks, hk, cx, hx, cost, hc, rfl⟩ := h
  exact ⟨d, args, rfl, hk, cx, hx, hc⟩

/-- The C functions of a program whose C calls pass `cCallsOk` against declarations that give
every cost and stack are the program's C functions, as `CFnsOf` states. The check gives each call a declared function with the call's stack, so
`cFnOf` finds a function for every call, and two calls of one symbol carry the stack of its one
declaration. -/
theorem CFnsOf.of_cCallsOk {exts : List (String × CExt)} {P : Lin.Prog}
    (h : cCallsOk exts P = .ok ()) (hd : cDeclared exts = true) :
    CFnsOf exts P (cFns exts P) := by
  -- every instruction passes the check, and every declaration gives a cost and a stack
  have hall : ∀ fn ∈ P.funs, ∀ ins ∈ fn.code, cInstrOk exts ins = true := by
    unfold cCallsOk at h; split at h
    · rename_i hb; simp only [List.all_eq_true] at hb; exact hb
    · cases h
  have hdecl : ∀ {sym cx}, exts.lookup sym = some cx → ∃ cost n, cx.cost = some cost ∧ cx.stack = some n := by
    intro sym cx hl
    have := (List.all_eq_true.1 hd) _ (mem_of_lookup hl)
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at this
    obtain ⟨⟨cost, hc⟩, ⟨n, hn⟩⟩ := this
    exact ⟨cost, n, hc, hn⟩
  -- a C call has a declaration with a cost and with the call's stack
  have hcall : ∀ fn ∈ P.funs, ∀ sym nr d args n, Lin.Instr.ext sym nr d args (some n) ∈ fn.code →
      ∃ ks cx cost, cSig args = some ks ∧ exts.lookup sym = some cx ∧ cx.cost = some cost ∧
        cx.stack = some n := by
    intro fn hf sym nr d args n hi
    have hok := hall fn hf _ hi
    simp only [cInstrOk, Bool.and_eq_true, Option.isSome_iff_exists] at hok
    obtain ⟨⟨ks, hks⟩, hl⟩ := hok
    split at hl
    · rename_i cx hx
      obtain ⟨cost, m, hc, hm⟩ := hdecl hx
      rw [hm] at hl; simp only [Option.all_some, beq_iff_eq] at hl; subst hl
      exact ⟨ks, cx, cost, hks, hx, hc, hm⟩
    · cases hl
  have hmem : ∀ y ∈ cFns exts P, ∃ fn ∈ P.funs, ∃ ins ∈ fn.code, cFnOf exts ins = some y := by
    intro y hy
    simp only [cFns, List.mem_flatMap, List.mem_filterMap] at hy
    exact hy
  -- each function found carries its declaration's stack
  have hstack : ∀ y ∈ cFns exts P, ∃ cx, exts.lookup y.sym = some cx ∧ cx.cost = some y.cost ∧
      cx.stack = some y.stack := by
    intro y hy
    obtain ⟨fn, hf, ins, hi, hy⟩ := hmem y hy
    obtain ⟨d, args, rfl, -, cx, hx, hc⟩ := cFnOf_spec hy
    obtain ⟨-, cx', -, -, hx', -, hn⟩ := hcall fn hf _ _ _ _ _ hi
    rw [hx] at hx'; cases hx'
    exact ⟨cx, hx, hc, hn⟩
  refine ⟨?_, hstack, ?_, ?_⟩
  · intro fn hf sym nr d args n hi
    obtain ⟨ks, cx, cost, hks, hx, hc, -⟩ := hcall fn hf _ _ _ _ _ hi
    refine ⟨{ sym, noreturn := nr, kinds := ks, cost, stack := n }, ?_, rfl, rfl, hks⟩
    simp only [cFns, List.mem_flatMap, List.mem_filterMap]
    exact ⟨fn, hf, _, hi, by simp [cFnOf, hks, hx, hc]⟩
  · intro fn hf sym nr d args n hi y hy hs
    obtain ⟨cx, hx, -, hn⟩ := hstack y hy
    obtain ⟨-, cx', -, -, hx', -, hn'⟩ := hcall fn hf _ _ _ _ _ hi
    rw [hs, hx'] at hx; cases hx
    rw [hn] at hn'; exact Option.some.inj hn'
  · intro fn hf sym nr d args hi hs
    have hok := hall fn hf _ hi
    simp only [cInstrOk, Option.isNone_iff_eq_none] at hok
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨cx, hx, -⟩ := hstack y hy
    rw [hok] at hx; cases hx

/-- The machine trace `ms` collapses onto the source trace `ss` for the C symbols `cSyms`: `ms` is
`ss` with each event whose symbol is a C symbol replaced by a list of events, which are the C
code's own system calls, and every other event kept. -/
inductive CCollapse (cSyms : List String) : List Event → List Event → Prop where
  | nil : CCollapse cSyms [] []
  /-- an event of a system call of the program itself is kept -/
  | keep {e : Event} {ms ss : List Event} : e.sym ∉ cSyms → CCollapse cSyms ms ss →
      CCollapse cSyms (e :: ms) (e :: ss)
  /-- the event of a C call stands for the events of the C code's run -/
  | cCall {e : Event} {es ms ss : List Event} : e.sym ∈ cSyms → CCollapse cSyms ms ss →
      CCollapse cSyms (es ++ ms) (e :: ss)

/-- With no C symbols, a trace collapses onto exactly itself. -/
theorem CCollapse.nil_iff {ms ss : List Event} : CCollapse [] ms ss ↔ ms = ss := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | keep _ _ ih => rw [ih]
    | cCall he _ _ => cases he
  · rintro rfl
    induction ms with
    | nil => exact .nil
    | cons e ms ih => exact .keep (by simp) ih

/-- The machine's traces `a` and the source's traces `b` are equal up to collapsing C calls: every
machine trace extends to one that collapses onto a prefix of a source trace, and every source
trace is a prefix of one that a machine trace collapses onto. The first part allows a machine
trace that ends inside a C call. -/
def CTraceEq (cSyms : List String) (a b : Nat → List Event) : Prop :=
  (∀ n, ∃ k ms ss, a n <+: ms ∧ CCollapse cSyms ms ss ∧ ss <+: b k) ∧
    ∀ k, ∃ n ss, b k <+: ss ∧ CCollapse cSyms (a n) ss

/-- The source events before reactor step `k`, which are none before step `0`. -/
def eventsBefore (p : Program) (oracle : Oracle) : Nat → List Event
  | 0 => []
  | k + 1 => p.events oracle k

/-- The soundness of a program compiled with C calls on x64 Linux, under C-ABI conformance. The
program's selected code on the platform `cPlat`, loaded under `symTab` and started at an `Init`
state whose stack region ends at a multiple of 16, runs as the source program does, provided `CAbi`
holds. For every oracle of the machine there is a source environment `oracle'`, which answers each
C call with what the C code returned and each system call of the program as the machine's oracle
did, such that the machine never gets stuck, its traces collapse onto the source's traces under
`oracle'`, it keeps its stack within the source's bound and it runs each reactor step within the
source's bound. That bound counts the machine's instructions, those of the C code included, against
the step's static cost plus the declared cost of the events the step adds. The declarations `exts`
give that cost through `SysCost.withC`, so each C call is charged its declared cost and the kernel's
cost of the C code's own system calls is not counted. At the end of each reactor step the machine
trace collapses onto the source trace exactly. `CFnsOf` relates the C functions to the program's
calls and to `exts`. -/
def CCallSound.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (mb : Sel.Flags)
    (A : Asm.Prog Millipede.X64.arch) (fns : List CFn) (exts : List (String × CExt)),
    Compile.checks p = true → Flat.lower p = .ok fp → p.Safe → Millipede.X64.KC k c →
    RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c →
    Millipede.X64.select k c P' mb Compile.cPlat = .ok A →
    Millipede.X64.budgetAt (k, c) Millipede.X64.costModel P' mb Compile.cPlat = true →
    CFnsOf exts P' fns →
    ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop) (lo N : Nat),
      Stable Ctx →
      (∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX) →
      CAbi symTab Ctx (CodeAt A symTab) fns →
      ∀ s₀ : MState Millipede.X64.Regs, Ctx s₀.mem → Millipede.X64.Init k c P' A symTab lo N s₀ →
      (lo + 8 * N) % 16 = 0 → ∀ oracle : Oracle,
        let m := Machine.run x64Linux s₀ oracle
        let cSyms := fns.map CFn.sym
        let costModel := { x64Linux.costModel with sys := x64Linux.costModel.sys.withC exts }
        ∃ oracle' : Oracle,
          m.NeverStuck ∧ CTraceEq cSyms m.trace (p.events oracle') ∧
          m.StackWithin (p.stackOwn x64Linux.frameModel) ∧
          ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
            CCollapse cSyms (m.trace (marks (k + 1))) (p.events oracle' k) ∧
            m.instrs (marks (k + 1)) - m.instrs (marks k) ≤ p.stepCost k oracle' x64Linux.costModel +
              (costModel.sys.trace (p.events oracle' k) -
                costModel.sys.trace (eventsBefore p oracle' k))

end Millipede.Comp.X64
