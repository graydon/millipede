module

public import Millipede.Link.CallSym
public import Millipede.Object.ElfRel.Objects

@[expose] public section

/-!
# Calls of C functions as Link-layer contracts

A program calls a C function by its symbol, and in the source semantics the call is one event of
the trace, which the environment oracle answers with the result word and the bytes the function
writes back. The program trusts one thing about the C code, that it conforms to the C ABI: it
returns to its caller, preserves the callee-saved registers and the stack pointer, writes only the
output buffers handed to it and its own stack, and stays within its declared cost and stack. This
module states that assumption as a contract of the Link layer, in the form a module's imports take.

A C function is described by a `CFn`, which is data: its symbol, the kinds of its parameters, and
its declared cost and stack. Its contract `CFn.export` passes one argument word for a word
parameter and two, the address and the length, for a buffer, and its meaning `CFn.mean` rebuilds
the call from those words and runs it as Lin's `ext` step does.

On the machine, the C code runs as instructions and its own system calls are events of the machine
trace, so the outcome of a C call is whatever the code computes, not the oracle's answer for the
call's event. `CAbi` is therefore stated with a meaning that the C code determines: the linker
places each C function, and the code at its address meets the function's signature with some
meaning `F` that conforms, `CFn.Conform`, which says that `F` returns one word, only appends events
to the world, halts it when the function does not return, and leaves every byte outside the output
buffers as it was. Real C code that conforms to the ABI meets this assumption with the meaning it
computes, provided its result does not depend on registers that the ABI leaves undefined at the
call or on the address of its stack, and it keeps no state of its own in memory.

The machine trace and the source trace then differ at each C call, where the machine records the C
code's own system calls and the source records the call's one event. `CCollapse` relates the two:
the machine trace is the source trace with each event of a C symbol replaced by a list of machine
events. The source environment that answers each C call with what the C code returned exists only
once the machine has run, so `CCallSound.Statement`, the soundness of a program compiled with C
calls, chooses it after the machine's oracle. It is open, and it follows from the backend's run of
such a program, `CRun.Statement` (Millipede/Link/CCallSound.lean).

## Theorem map

- `extRun_rebuildC` says that the call rebuilt from the words that the call's block passes, as
  `CFn.mean` rebuilds it, runs as the Lin call it came from, when memory holds the call's constant
  buffers at their symbols' addresses. It rests on `rebuild_parts`. `extRun_rebuild` is its case
  of a call without constant buffers, whose words are its operands' values (`cArgsOf_ops`,
  `cKinds_iff`).
- `CFn.imp_exec` says that the open semantics' call of the C function's import reaches the state
  that Lin's `ext` step reaches, with the clock advanced by the declared cost, and `CFn.cost_event`
  that this cost is what `Program.sysCost` charges the event the step records.
- `ostep_cCall` lifts this to one step of the open semantics against one step of Lin.
- `CCollapse.nil_iff` says that with no C symbols the collapse is equality of traces.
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

/-- The kinds of the arguments of a C call, constant buffers included, or `none` when an argument
is an output buffer the backend provides. A constant buffer is a buffer the function reads, so its
kind is `mem`, and the call passes the address of the read-only data item that holds it. -/
def cSig : List ExtArg → Option (List CKind)
  | [] => some []
  | .word _ :: as => (cSig as).map (.word :: ·)
  | .mem _ _ :: as | .bytes _ :: as => (cSig as).map (.mem :: ·)
  | .outMem _ _ :: as => (cSig as).map (.outMem :: ·)
  | .out _ :: _ => none

/-- The arguments of a C call name no constant buffer. -/
def cNoConst (args : List ExtArg) : Prop := ∀ bs, ExtArg.bytes bs ∉ args

/-- The kinds of a call without constant buffers are its kinds with them. -/
theorem cKinds_iff : ∀ (args : List ExtArg) (ks : List CKind),
    cKinds args = some ks ↔ cSig args = some ks ∧ cNoConst args
  | [], ks => by simp [cKinds, cSig, cNoConst]
  | .word _ :: as, ks | .mem _ _ :: as, ks | .outMem _ _ :: as, ks => by
    simp only [cKinds, cSig, Option.map_eq_some_iff, cKinds_iff as, cNoConst, List.mem_cons,
      reduceCtorEq, false_or]
    grind
  | .bytes bs :: as, ks => by
    simp only [cKinds, reduceCtorEq, false_iff, not_and]
    exact fun _ h => h bs List.mem_cons_self
  | .out _ :: as, ks => by simp [cKinds, cSig]

/-- The words that the argument words `ws` of a C call's block hold in frame `f`: an operand's
value, or the address `symAddr` gives a constant buffer's data symbol. -/
def cCallWords (symAddr : String → UInt64) (f : Frame) : List Millipede.X64.CWord → List UInt64
  | [] => []
  | .op o :: ws => o.eval f :: cCallWords symAddr f ws
  | .data nm :: ws => symAddr nm :: cCallWords symAddr f ws

/-- Memory `hp` holds each constant buffer `items` lists at the address `symAddr` gives its
symbol, read with the length the call passes. -/
def ItemsAt (symAddr : String → UInt64) (hp : Heap) (items : List (String × List UInt8)) : Prop :=
  ∀ it ∈ items, hp.read (symAddr it.1) (UInt64.ofNat it.2.length).toNat = it.2

/-- The argument words of a C call whose arguments have C kinds are its operands in parameter
order, and it names no constant buffer. -/
theorem cArgsOf_ops (base : String) : ∀ (args : List ExtArg) (ks : List CKind) (i : Nat),
    cKinds args = some ks →
    Millipede.X64.cArgsOf base i args = some ⟨(cOps args).map .op, []⟩
  | [], _, _, _ => rfl
  | .word _ :: as, ks, i, h | .mem _ _ :: as, ks, i, h | .outMem _ _ :: as, ks, i, h => by
    simp only [cKinds, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [Millipede.X64.cArgsOf, cOps, cArgsOf_ops base as ks' i h']
  | .bytes _ :: _, _, _, h | .out _ :: _, _, _, h => by cases h

/-- The words of operands are their values. -/
theorem cArgWords_ops (symAddr : String → UInt64) (f : Frame) (os : List Operand) :
    cCallWords symAddr f (os.map .op) = os.map (Operand.eval f) := by
  induction os <;> simp_all [cCallWords]

/-- The call of a C function rebuilt from the words its block passes, in any frame, has the
original call's word arguments, input buffers, output capacities and first output buffer, when
memory holds the call's constant buffers at their symbols' addresses. -/
theorem rebuild_parts (symAddr : String → UInt64) (f g : Frame) (hp : Heap) (base : String) :
    ∀ (args : List ExtArg) (j : Nat) (ks : List CKind) (ca : Millipede.X64.CArgs),
    cSig args = some ks → Millipede.X64.cArgsOf base j args = some ca → ItemsAt symAddr hp ca.items →
    let r := cRebuild ks (cCallWords symAddr f ca.words)
    Flat.extWords g r = Flat.extWords f args ∧ Flat.extBytes hp g r = Flat.extBytes hp f args ∧
      Flat.extCaps g r = Flat.extCaps f args ∧
      Flat.extOutArg r = (Flat.extOutArg args).map fun p => (.imm (p.1.eval f), .imm (p.2.eval f))
  | [], j, ks, ca, h, hc, _ => by
    simp only [cSig, Option.some.injEq] at h
    simp only [Millipede.X64.cArgsOf, Option.some.injEq] at hc
    subst h hc; simp [cRebuild, Flat.extWords, Flat.extBytes, Flat.extCaps, Flat.extOutArg]
  | .word _ :: as, j, ks, ca, h, hc, hi | .mem _ _ :: as, j, ks, ca, h, hc, hi
  | .outMem _ _ :: as, j, ks, ca, h, hc, hi => by
    simp only [cSig, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    obtain ⟨e1, e2, e3, e4⟩ := rebuild_parts symAddr f g hp base as j ks' r h' hr hi
    simp_all [cCallWords, cRebuild, Flat.extWords, Flat.extBytes, Flat.extCaps, Flat.extOutArg]
  | .bytes bs :: as, j, ks, ca, h, hc, hi => by
    simp only [cSig, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    have hb := hi _ List.mem_cons_self
    obtain ⟨e1, e2, e3, e4⟩ := rebuild_parts symAddr f g hp base as (j + 1) ks' r h' hr
      (fun it h => hi it (List.mem_cons_of_mem _ h))
    simp_all [cCallWords, cRebuild, Flat.extWords, Flat.extBytes, Flat.extCaps, Flat.extOutArg]
  | .out _ :: _, _, _, _, h, _, _ => by cases h

/-- A C call rebuilt from the words its block passes, in any frame, runs as the Lin call it came
from, constant buffers included, when memory holds them at their symbols' addresses: the same
call, so the same event, result word, written bytes and world. -/
theorem extRun_rebuildC (oracle : Oracle) (sym : String) (nr : Bool) (symAddr : String → UInt64)
    (base : String) {args : List ExtArg} {ks : List CKind} {ca : Millipede.X64.CArgs}
    (hk : cSig args = some ks) (hc : Millipede.X64.cArgsOf base 0 args = some ca) (f g : Frame)
    (hp : Heap) (hi : ItemsAt symAddr hp ca.items) (w : World) :
    Flat.extRun oracle sym nr (cRebuild ks (cCallWords symAddr f ca.words)) g hp w =
      Flat.extRun oracle sym nr args f hp w := by
  obtain ⟨e1, e2, e3, e4⟩ := rebuild_parts symAddr f g hp base args 0 ks ca hk hc hi
  unfold Flat.extRun
  rw [e1, e2, e3, e4]
  cases Flat.extOutArg args <;> rfl

/-- A C call without constant buffers rebuilt from its argument words, in any frame, runs as the
Lin call it came from: the same call, so the same event, result word, written bytes and world. -/
theorem extRun_rebuild (oracle : Oracle) (sym : String) (nr : Bool) {args : List ExtArg}
    {ks : List CKind} (hk : cKinds args = some ks) (f g : Frame) (hp : Heap) (w : World) :
    Flat.extRun oracle sym nr (cRebuild ks ((cOps args).map (Operand.eval f))) g hp w =
      Flat.extRun oracle sym nr args f hp w := by
  have h := extRun_rebuildC oracle sym nr (fun _ => 0) "" ((cKinds_iff args ks).1 hk).1
    (cArgsOf_ops "" args ks 0 hk) f g hp (by simp [ItemsAt]) w
  rwa [cArgWords_ops] at h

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
  memNeed := 0
  data := cOutRanges x.kinds
  cost := fun _ _ vs hp _ => x.costOf vs hp

/-- The contract of a C function as a function a module imports. -/
def CFn.export (x : CFn) : Export := ⟨x.sym, x.sig, x.mean, 0⟩

/-- Meaning `F` is one that the code of the C function `x` may compute, which is proof-only
evidence. -/
structure CFn.Conform (x : CFn) (F : Meaning) : Prop where
  /-- the function returns one word -/
  one : ∀ oracle b vs h w, (F oracle b vs h w).rets.length = 1
  /-- the function only appends events to the world, its own system calls -/
  appends : ∀ oracle b vs h w, ∃ es, (F oracle b vs h w).world.events = w.events ++ es
  /-- a call from a halted world changes nothing in the world -/
  frozen : ∀ oracle b vs h w, w.halted = true → (F oracle b vs h w).world = w
  /-- a function that does not return halts the world -/
  noreturn : x.noreturn = true → ∀ oracle b vs h w, (F oracle b vs h w).world.halted = true
  /-- a function that returns does not halt a running world, so its code does not exit -/
  returns : x.noreturn = false → ∀ oracle b vs h w, w.halted = false →
    (F oracle b vs h w).world.halted = false
  /-- the function leaves every byte outside its output buffers as it was -/
  keeps : Export.Keeps ⟨x.sym, x.sig, F, 0⟩

/-- The C-ABI conformance of the C functions `fns`, under the symbol assignment `symTab` and in
memories that satisfy `Ctx`. This is the only assumption a program with C calls makes about the
C code, and it is trusted. For each function the code at its address meets the function's
signature with a meaning the code computes: from every entry that `Pre` allows it returns, with
the stack pointer and the callee-saved registers as they were, leaving every byte outside its
output buffers and its stack as it was, within the declared cost and stack, with the outcome of
that meaning, or it halts the world. The meaning conforms, `CFn.Conform`, so the function's own
system calls only append to the world. -/
structure CAbi (symTab : String → Option UInt64) (Ctx : Memory → Prop) (fns : List CFn) : Prop where
  /-- the linker gives every C function an address -/
  placed : ∀ x ∈ fns, (symTab x.sym).isSome
  /-- the code at each C function's address meets its signature with a conforming meaning -/
  conforms : ∀ x ∈ fns, ∃ F, x.Conform F ∧ Holds symTab Ctx ⟨x.sym, x.sig, F, 0⟩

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
    ∃ y ∈ fns, y.sym = sym ∧ y.noreturn = nr ∧ cSig args = some y.kinds
  /-- each function of `fns` has the cost and stack that `p` declares -/
  declared : ∀ y ∈ fns, ∃ cx, p.cExts.lookup y.sym = some cx ∧ cx.cost = some y.cost ∧
    cx.stack = some y.stack
  /-- no system call of `P'` has the symbol of a C function, as the elaborator refuses C functions
  named `read`, `write` or `exit` -/
  apart : ∀ fn ∈ P'.funs, ∀ sym nr d args, Lin.Instr.ext sym nr d args none ∈ fn.code →
    sym ∉ fns.map CFn.sym
  /-- no C call of `P'` passes a constant buffer, because the simulation of a C call does not yet
  follow the block's `lea` of a constant buffer's address -/
  noConst : ∀ fn ∈ P'.funs, ∀ sym nr d args n, Lin.Instr.ext sym nr d args (some n) ∈ fn.code →
    cNoConst args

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
program's selected code on the platform `cPlat`, as a module that imports the contracts of its C
functions, runs as the source program does from every start, provided `CAbi` holds. For every
oracle of the machine there is a source environment `oracle'`, which answers each C call with what
the C code returned and each system call of the program as the machine's oracle did, such that the
machine never gets stuck, its traces collapse onto the source's traces under `oracle'`, it keeps
its stack within the source's bound, and it runs each reactor step within the source's bound. That
bound counts the machine's instructions, those of the C code included, against the step's static
cost plus the declared cost, under `p.sysCost`, of the events the step adds, so each C call is
charged its declared cost and the kernel's cost of the C code's own system calls is not counted.
At the end of each reactor step the machine trace collapses onto the source trace exactly. The
hypotheses are those of `entrySound_whole` with the platform `cPlat`. It is open, and
`ccallSound_of` derives it from `CRun.Statement`. -/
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
        let cSyms := fns.map CFn.sym
        let costModel := { x64Linux.costModel with sys := p.sysCost x64Linux.costModel.sys }
        ∃ oracle' : Oracle,
          m.NeverStuck ∧ CTraceEq cSyms m.trace (p.events oracle') ∧
          m.StackWithin (p.stackBytes x64Linux.frameModel) ∧
          ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
            CCollapse cSyms (m.trace (marks (k + 1))) (p.events oracle' k) ∧
            m.instrs (marks (k + 1)) - m.instrs (marks k) ≤ p.stepCost k oracle' x64Linux.costModel +
              (costModel.sys.trace (p.events oracle' k) -
                costModel.sys.trace (eventsBefore p oracle' k))

end Millipede.Comp.X64
