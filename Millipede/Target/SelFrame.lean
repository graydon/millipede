module

public import Millipede.Target.SelSim
public import Millipede.Target.SelDriver
public import Millipede.RegAlloc.Live

@[expose] public section

/-!
# The frame relation

Every backend keeps each Lin activation in a frame of stack words. The running frame starts at
the word `j` that the stack pointer names and holds the function's save words and slots, whose
number `Conv.fw` gives per function. The return address of the suspended caller is in a word
above them, and the caller's frame starts further up by a number of words that depends on the
backend and the function. A `Conv` records these numbers for a caller and for the bottom
activation, `main`, together with the offset of the return address after a call block's label,
the stack-depth offset `dtop` and alignment invariants. On x64, `call` pushes the return address
above the callee's words, so the caller's frame starts one word above them. On arm64, the
callee's entry saves `x30` in the word above its own words, and the frame is rounded up to 16
bytes. The stack bound charges each activation at least its words, so the depth of the machine
stack is within the bound.

The bottom activation is `main`, entered at the program's start, or a function that a caller
outside the program entered by the platform's call. In the second case the bottom activation's
return-address word is the last word of the stack region and holds the outside caller's return
address, the caller's preserved registers are recoverable from the bottom activation's save words
and registers as a suspended activation's are, and the stack bound is that function's need.


Location `x < k` of the running activation is a machine register, and every other location is
its stack word. Registers are saved through the frame word: the caller of a function with `G`
slots saves its registers `x < min k G` in the callee's frame words `x`, which the callee does
not use because those locations are its registers, and the callee's return restores them. So
`Frames` carries a register view down the stack. The running activation's view is the machine's
registers, and a suspended activation's is the save words of the nearest deeper activation large
enough, or else the registers.

This module defines the relation `MatchAt` between a running Lin state and a machine state, with
its parts `LocsOk`, `callerView`, `RetOk`, `Frames` and `DataOk`, and the stack bound `SpBound`.
It proves once for every backend how the relation survives a step in the running frame, a call
(`matchAt_call`) and a return (`matchAt_ret`), and that a block of straight-line code reaching
the next label is matched (`sim_straight`).
-/

namespace Millipede.Sel

open Flat (Operand)

/-- Function `g` of program `P`, or the empty default function when there is none. -/
def calleeFn (P : Lin.Prog) (g : Nat) : Lin.Fn := (P.funs[g]?).getD default

theorem calleeFrame_eq_fn (P : Lin.Prog) (g : Nat) : calleeFrame P g = (calleeFn P g).frame := by
  unfold calleeFrame calleeFn; cases P.funs[g]? <;> rfl

/-- A location below `k` and the frame size of function `g` has a save word in `g`'s frame. -/
theorem save_lt_of {k c : Nat} {P : Lin.Prog} {g x : Nat} (h : x < min k (calleeFrame P g)) :
    x < frameW k c (calleeFn P g).frame :=
  save_lt_frameW (calleeFrame_eq_fn P g ▸ h)

theorem calleeFn_eq {P : Lin.Prog} {g : Nat} {fn : Lin.Fn} (h : P.funs[g]? = some fn) :
    calleeFn P g = fn := by
  simp [calleeFn, h]

/-- The caller of the bottom activation of the machine stack (data). It is either the start of the
program, which enters `main`, or a caller outside the program, which entered function `root` by
the platform's call with return address `ra` and with the value `regs x` in the register of each
preserved location `x`, which the program must give back when it returns. -/
inductive Bottom where
  | main
  | ext (root : Nat) (ra : UInt64) (regs : Nat → UInt64)

/-- The live sets a selector reads, for each program, with the evidence that the allocator's
checker accepts them against the program itself (data with its proof). Two states whose frames
differ only at locations dead under such live sets then run alike. A program compiled as a whole
uses the live sets `RegAlloc.Live.of` computes; a module compiled on its own uses the live sets
its compile computed from the signatures of its imports. -/
structure LiveFn where
  live : Lin.Prog → Option RegAlloc.LiveSets
  ok : ∀ P lv, live P = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true

/-- The live sets of a program compiled as a whole. -/
def LiveFn.of : LiveFn := ⟨RegAlloc.Live.of, fun _ _ h => RegAlloc.Live.of_check h⟩

@[simp] theorem LiveFn.of_live : LiveFn.of.live = RegAlloc.Live.of := rfl

/-- The live sets `lv` for every program that the checker accepts with them. -/
def LiveFn.fixed (lv : RegAlloc.LiveSets) : LiveFn where
  live P := if RegAlloc.check P P (RegAlloc.idMaps lv) then some lv else none
  ok P lv' h := by
    by_cases hc : RegAlloc.check P P (RegAlloc.idMaps lv) = true
    · rw [if_pos hc] at h; cases h; exact hc
    · rw [if_neg hc] at h; cases h

/-- A backend's frame convention, which says where each activation's frame, return address and
register locations are. -/
structure Conv (A : Asm.Arch) where
  /-- The frame model of the stack bound. -/
  φ : FrameModel
  /-- The bytes from the label of a call block to its return address, for the call
  `call g args d` at position `pc` of function `i` of the program. It depends on the position
  because a call block saves only the registers live after the call. -/
  retOff : Lin.Prog → Nat → Nat → Nat → List Operand → Nat → Nat
  /-- The bytes the stack bound charges for the bottom activation beyond its words. -/
  dtop : Nat
  /-- Extra invariants of the running function's address, the region base and the frame word. -/
  ok : UInt64 → Nat → Nat → Prop
  /-- An invariant of every function symbol's address, such as 4-byte alignment on arm64. -/
  fnAddr : UInt64 → Prop
  /-- The number of register locations. Location `x < k` of the running activation is a machine
  register, and with `k = 0` every location is a frame slot. -/
  k : Nat := 0
  /-- The value of register location `x` in a register file. -/
  reg : A.isa.Regs → Nat → UInt64 := fun _ _ => 0
  /-- The number of caller-saved register locations, `k … k+c-1`. They are registers of the
  running activation that a call destroys, so a suspended activation's are unconstrained, and
  they have no frame word. -/
  c : Nat := 0
  /-- The clobber set of each instruction: the locations its code destroys, which no value live
  after it may occupy unless it defines them (`RegAlloc.Live.clobOk`). -/
  kill : Lin.Instr → Nat → Bool := fun _ _ => false
  /-- An invariant of the registers in every related state, given the symbol map: on arm64 with
  `Options.memBase`, that `x29` holds the data region's address. -/
  regOk : (String → Option UInt64) → A.isa.Regs → Prop := fun _ _ => True
  /-- The stack words of an activation of a function, counted from the activation's first word:
  the save words of its preserved locations and the words of its slots. -/
  fw : Lin.Fn → Nat := fun fn => frameW k c fn.frame
  fw_slot : ∀ fn x, x < fn.frame → k + c ≤ x → x - c < fw fn := by
    intro _ _ hx hk; exact Millipede.Sel.slot_lt_frameW hx hk
  /-- A function that makes a call has at least all its words, so a frame shrinks only in a
  leaf. -/
  fw_call : ∀ fn g args d, Lin.Instr.call g args d ∈ fn.code → frameW k c fn.frame ≤ fw fn := by
    intros; exact Nat.le_refl _
  /-- Whether an activation of a function keeps its return address in the return-address
  register `ra` through its body, so that it stores no return address. Only a function that makes
  no call may. -/
  lra : Lin.Fn → Bool := fun _ => false
  lra_call : ∀ fn g args d, Lin.Instr.call g args d ∈ fn.code → lra fn = false := by intros; rfl
  /-- The value of the return-address register in a register file. -/
  ra : A.isa.Regs → UInt64 := fun _ => 0
  /-- The word of an activation that holds the return address, counted from the activation's
  first word. It lies above the activation's words and, unless the function keeps its return
  address in a register, below the next activation. -/
  raW : Lin.Fn → Nat := fw
  raW_ge : ∀ fn, fw fn ≤ raW fn := by intro; exact Nat.le_refl _
  /-- The words from the start of an activation of a function to its caller's activation. -/
  next : Lin.Fn → Nat
  next_ge : ∀ fn, fw fn ≤ next fn
  next_gt : ∀ fn, lra fn = false → raW fn < next fn
  /-- The words of the bottom activation, `main`. -/
  last : Lin.Fn → Nat
  last_ge : ∀ fn, fw fn ≤ last fn
  /-- The bytes the stack bound charges for an activation cover its words. -/
  next_le : ∀ fn, 8 * next fn ≤ φ.frame fn.frame
  last_le : ∀ fn, 8 * last fn + dtop ≤ φ.frame fn.frame
  /-- An invariant of memory that system calls rely on given the symbol map, such as library code
  at a fixed address and a table of its addresses after the image. It speaks only of permissions
  and of bytes that are not writable, so stores keep it. -/
  sys : (String → Option UInt64) → Memory → Prop := fun _ _ => True
  sys_frame : ∀ σ m m', sys σ m → Memory.Frame m m' → sys σ m' := by intros; trivial
  /-- The bytes that a system call made with stack pointer `sp` may write besides those the call
  itself writes, given the symbol map and the base `lo` of the stack region, such as the region
  where a routine saves registers. -/
  scr : (String → Option UInt64) → Nat → UInt64 → UInt64 → Prop := fun _ _ _ _ => False
  /-- The bytes below a frame that system-call code may use for its own stack, which the stack
  bound adds to the bound of the frames. -/
  win : Nat := 0
  /-- The oracles for which the system-call code reports a call as the Linux model does. -/
  oracleOk : Oracle → Prop := fun _ => True
  /-- Whether Lin's data addresses are the machine's: Lin runs with its data region at the address
  of `mp_mem`, so a Lin address is the machine address itself. Otherwise Lin's data region starts
  at `0` and Lin address `a` is the machine address `mp_mem + a`. -/
  absData : Bool := false
  /-- Whether a call to function `g` of program `P` keeps the caller's register location `x` in
  save word `x` of `g`'s frame. A register location the call does not keep there stays in its
  register across the call. -/
  saves : Lin.Prog → Nat → Nat → Bool := fun P g x => decide (x < min k (calleeFrame P g))
  saves_lt : ∀ P g x, saves P g x = true → x < min k (calleeFrame P g) := by
    intro _ _ _ h; exact of_decide_eq_true h
  /-- A save word lies in the callee's words. -/
  save_lt : ∀ P g x, saves P g x = true → x < fw (calleeFn P g)
  /-- The caller of the bottom activation. -/
  bot : Bottom := .main
  /-- The live sets the selector reads. -/
  live : LiveFn := LiveFn.of

/-- The function of the bottom activation: `main`, or the function an outside caller entered. -/
def Conv.root {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) : Nat :=
  match C.bot with
  | .main => P.main
  | .ext g _ _ => g

/-- The stack bytes the bound allows below the top of the stack region: the need of the bottom
activation's function. With `main` at the bottom it is the program's stack bound. -/
def Conv.need {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) : Nat :=
  (Lin.needs C.φ P.funs).getD (C.root P) 0

/-- The bytes the stack bound charges for the bottom activation beyond its words: `dtop` for
`main`, and nothing for a function entered from outside, whose return address is its last word. -/
def Conv.botTop {A : Asm.Arch} (C : Conv A) : Nat :=
  match C.bot with
  | .main => C.dtop
  | .ext _ _ _ => 0

theorem Conv.need_main {A : Asm.Arch} {C : Conv A} (h : C.bot = .main) (P : Lin.Prog) :
    C.need P = P.stackBytes C.φ := by
  simp [Conv.need, Conv.root, h, Lin.Prog.stackBytes]

/-! ## States equal up to dead locations -/

/-- Two Lin states of `P` that are equal up to the locations dead under the live sets `lvo`, or
equal when there are none. -/
def liveR (P : Lin.Prog) : Option RegAlloc.LiveSets → Lin.State → Lin.State → Prop
  | some lv => RegAlloc.Rel P (RegAlloc.idMaps lv)
  | none => Eq

/-- The self-simulation of a program up to the locations dead under the convention's live sets. -/
def Conv.flex {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) : RegAlloc.Flex P where
  R := liveR P (C.live.live P)
  refl s := by
    cases h : C.live.live P with
    | none => rfl
    | some lv => exact RegAlloc.Live.rel_refl P lv s
  trans {a b c} h1 h2 := by
    cases h : C.live.live P <;> simp only [h, liveR] at h1 h2 ⊢
    · exact h1.trans h2
    · exact RegAlloc.Live.rel_trans P _ h1 h2
  step {κ D ω s t s'} hR hs := by
    cases h : C.live.live P <;> simp only [h, liveR] at hR ⊢
    · subst hR; exact ⟨s', hs, rfl⟩
    · exact RegAlloc.step_sim (RegAlloc.checked_of (C.live.ok P _ h)) hR hs
  same {s t} hR := by
    cases h : C.live.live P <;> simp only [h, liveR] at hR
    · subst hR; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨hR.fn, hR.pc, hR.world⟩

/-- With the live sets of a program compiled as a whole, the relation is `RegAlloc.Live.R`. -/
theorem Conv.flex_of {A : Asm.Arch} {C : Conv A} (h : C.live = LiveFn.of) (P : Lin.Prog) :
    (C.flex P).R = RegAlloc.Live.R P := by
  funext s t
  simp only [Conv.flex, h, LiveFn.of, RegAlloc.Live.R]
  cases RegAlloc.Live.of P <;> rfl

/-- A state whose running frame has changed only at locations dead at its position is related to
the original. -/
theorem liveR_frame (P : Lin.Prog) {lv : RegAlloc.LiveSets} (s : Lin.State) {fr : Flat.Frame}
    (h : ∀ x ∈ RegAlloc.liveAt lv s.fn s.pc, fr x = s.frame x) :
    liveR P (some lv) s { s with frame := fr } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, RegAlloc.Live.stackRel_refl P lv _ _⟩
  rw [RegAlloc.mapOf_idMaps]
  intro p hp
  simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
  exact h x hx

/-- After an instruction that passed the clobber check, a frame that differs from the next state's
only at locations the instruction destroys and does not define is related to it. -/
theorem liveR_kill (P : Lin.Prog) {lvo : Option RegAlloc.LiveSets} {kill : Lin.Instr → Nat → Bool}
    (hc : RegAlloc.Live.clobOk kill lvo P = true)
    {i pc : Nat} {fn : Lin.Fn} {ins : Lin.Instr} (hfn : P.funs[i]? = some fn)
    (hi : fn.code[pc]? = some ins) {fr fr' : Flat.Frame} {st : List Lin.Act} {mem : Flat.Heap}
    {w : World} {clk : Nat}
    (h : ∀ x, kill ins x = false ∨ RegAlloc.Live.defs P ins x = true → fr' x = fr x) :
    liveR P lvo ⟨i, pc + 1, fr, st, mem, w, clk⟩ ⟨i, pc + 1, fr', st, mem, w, clk⟩ := by
  cases lvo with
  | none => cases hc
  | some lv =>
    refine liveR_frame P ⟨i, pc + 1, fr, st, mem, w, clk⟩ fun x hx => h x ?_
    cases hk : kill ins x
    · exact Or.inl rfl
    · exact Or.inr (RegAlloc.Live.clobOk_spec hc hfn hi hx hk)

/-- The callee's entry state whose frame has changed only at locations dead at the callee's
entry, and whose suspended caller's frame has changed only at locations the call does not keep,
is related to the true one. -/
theorem liveR_callLive (P : Lin.Prog) {lvo : Option RegAlloc.LiveSets} {g i pc d : Nat}
    {cf cf' fr fr' : Flat.Frame} {st : List Lin.Act} {mem : Flat.Heap} {w : World} {clk : Nat}
    (hc : ∀ x, RegAlloc.Live.liveIn lvo g 0 x = true → cf' x = cf x)
    (h : ∀ x, RegAlloc.Live.keepLive lvo i pc d (RegAlloc.retLen P g) x = true → fr' x = fr x) :
    liveR P lvo ⟨g, 0, cf, ⟨i, pc + 1, fr, d⟩ :: st, mem, w, clk⟩
      ⟨g, 0, cf', ⟨i, pc + 1, fr', d⟩ :: st, mem, w, clk⟩ := by
  cases lvo with
  | none =>
    have : fr' = fr := funext fun x => h x (by simp [RegAlloc.Live.keepLive])
    have hcf : cf' = cf := funext fun x => hc x (by simp [RegAlloc.Live.liveIn])
    subst this hcf; rfl
  | some lv =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, fun vs hl => ?_,
      RegAlloc.Live.stackRel_refl P lv _ _⟩⟩
    · rw [RegAlloc.mapOf_idMaps]
      intro p hp
      simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
      exact hc x (by simp [RegAlloc.Live.liveIn, hx])
    rw [RegAlloc.mapOf_idMaps]
    intro p hp
    simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
    show Flat.Frame.writes fr' d vs x = Flat.Frame.writes fr d vs x
    rw [writes_apply, writes_apply]
    split
    · rfl
    · rename_i hn
      refine h x ?_
      simp only [RegAlloc.Live.keepLive, RegAlloc.Live.liveIn, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, List.contains_iff_mem,
        hx, true_and]
      exact Or.inr (by rw [← hl] at *; omega)

/-- When `entryIn` accepts, a location live at a callee's entry is an argument location. -/
theorem liveIn_entry {k nA : Nat} {lvo : Option RegAlloc.LiveSets}
    (h : RegAlloc.Live.entryIn k nA lvo = true) {g x : Nat}
    (hx : RegAlloc.Live.liveIn lvo g 0 x = true) : k ≤ x ∧ x < k + nA := by
  cases lvo with
  | none => cases h
  | some lv => exact RegAlloc.Live.entryOk_spec h (by simpa [RegAlloc.Live.liveIn] using hx)

/-- `liveR_callLive` for the save set `keepCall` of the caller-saves convention. -/
theorem liveR_call (P : Lin.Prog) {lvo : Option RegAlloc.LiveSets} {g i pc d F : Nat}
    {args : List Flat.Operand} {cf cf' fr fr' : Flat.Frame}
    {st : List Lin.Act} {mem : Flat.Heap} {w : World} {clk : Nat}
    (hc : ∀ x, RegAlloc.Live.liveIn lvo g 0 x = true → cf' x = cf x)
    (h : ∀ x, RegAlloc.Live.keepCall lvo i pc F d (RegAlloc.retLen P g) args x = true → fr' x = fr x) :
    liveR P lvo ⟨g, 0, cf, ⟨i, pc + 1, fr, d⟩ :: st, mem, w, clk⟩
      ⟨g, 0, cf', ⟨i, pc + 1, fr', d⟩ :: st, mem, w, clk⟩ :=
  liveR_callLive P hc fun x hx => h x (RegAlloc.Live.keepCall_of_keepLive hx)


/-- The stack invariant with bottom function `b`: walking from the running function down the
stack, each callee's need plus its caller's frame fits in the caller's need, and the bottom
function is `b`. -/
def BChain (φ : FrameModel) (P : Lin.Prog) (b : Nat) : Nat → List Lin.Act → Prop
  | f, [] => f = b
  | f, a :: st =>
    (Lin.needs φ P.funs).getD f 0 + P.frameBytes φ a.fn ≤ (Lin.needs φ P.funs).getD a.fn 0 ∧
      BChain φ P b a.fn st



/-- The need of the running function and the frames of the suspended ones fit in the need of the
bottom function. -/
theorem bchain_le (φ : FrameModel) (P : Lin.Prog) (b : Nat) :
    ∀ (st : List Lin.Act) (f : Nat), BChain φ P b f st →
      (Lin.needs φ P.funs).getD f 0 + (st.map (fun a => P.frameBytes φ a.fn)).sum ≤
        (Lin.needs φ P.funs).getD b 0
  | [], _, h => by simp only [BChain] at h; subst h; simp
  | a :: st, f, h => by
    have := bchain_le φ P b st a.fn h.2
    simp only [List.map_cons, List.sum_cons]
    have := h.1
    omega

theorem depth_le_of_bchain (φ : FrameModel) (P : Lin.Prog) (b : Nat) (s : Lin.State)
    (h : BChain φ P b s.fn s.stack) : s.depth φ P ≤ (Lin.needs φ P.funs).getD b 0 := by
  have h₁ := bchain_le φ P b s.stack s.fn h
  have h₂ := Lin.frameBytes_le φ P s.fn
  unfold Lin.State.depth; omega

/-- The next frame starts above the words and the return-address word of a function that stores
its return address. -/
theorem Conv.fw_lt_next {A : Asm.Arch} (C : Conv A) {fn : Lin.Fn} (h : C.lra fn = false) :
    C.fw fn < C.next fn :=
  Nat.lt_of_le_of_lt (C.raW_ge fn) (C.next_gt fn h)

/-- A function that makes a call stores its return address. -/
theorem Conv.lra_of_call {A : Asm.Arch} (C : Conv A) {fn : Lin.Fn} {pc g d : Nat}
    {args : List Operand} (h : fn.code[pc]? = some (.call g args d)) : C.lra fn = false :=
  C.lra_call fn g args d (List.mem_of_getElem? h)

/-- Whether a function's code contains a call. A function without one may keep its return address
in a register. -/
def hasCall (fn : Lin.Fn) : Bool := fn.code.any fun | .call .. => true | _ => false

theorem hasCall_of_mem {fn : Lin.Fn} {g d : Nat} {args : List Operand}
    (h : Lin.Instr.call g args d ∈ fn.code) : hasCall fn = true :=
  List.any_eq_true.2 ⟨_, h, rfl⟩

/-- A call saves every register location of the caller that is below the callee's frame size,
whether or not the callee writes it. -/
def Conv.Full {A : Asm.Arch} (C : Conv A) : Prop :=
  ∀ P g x, x < C.k → x < calleeFrame P g → C.saves P g x = true

theorem Conv.Full.saves_iff {A : Asm.Arch} {C : Conv A} (h : C.Full) {P : Lin.Prog} {g x : Nat} :
    C.saves P g x = true ↔ x < min C.k (calleeFrame P g) :=
  ⟨C.saves_lt P g x, fun hx => h P g x (by omega) (by omega)⟩

/-- The address at which Lin's data region starts under the convention `C` and the symbol map
`σ`: the address of `mp_mem` when `C.absData`, and `0` otherwise. -/
def Conv.base {A : Asm.Arch} (C : Conv A) (σ : String → Option UInt64) : UInt64 :=
  if C.absData then (σ memSym).getD 0 else 0

theorem Conv.base_eq_zero {A : Asm.Arch} {C : Conv A} {σ : String → Option UInt64}
    (h : C.absData = false) : C.base σ = 0 := by
  simp [Conv.base, h]

theorem Conv.base_of {A : Asm.Arch} {C : Conv A} {σ : String → Option UInt64} {D : UInt64}
    (h : σ memSym = some D) : C.base σ = if C.absData then D else 0 := by
  simp [Conv.base, h]

/-- An instruction that falls through, keeps the stack pointer, the register invariant
`C.regOk` and the return-address register. -/
def StraightC {A : Asm.Arch} (C : Conv A) (abi : Abi A.isa) (ω : Oracle) (i : A.isa.Instr) : Prop :=
  Straight abi ω i ∧ (∀ σ (s s' : MState A.isa.Regs), A.isa.exec (abi.trap ω) i (ilen i) s = some s' →
    C.regOk σ s.regs → C.regOk σ s'.regs) ∧
  ∀ s s' : MState A.isa.Regs, A.isa.exec (abi.trap ω) i (ilen i) s = some s' → C.ra s'.regs = C.ra s.regs

/-- Straight-line code of such instructions keeps `C.regOk`. -/
theorem runIs_regOk {A : Asm.Arch} {C : Conv A} {abi : Abi A.isa} {ω : Oracle} {σ : String → Option UInt64} :
    ∀ {is : List A.isa.Instr} {s s' : MState A.isa.Regs}, (∀ i ∈ is, StraightC C abi ω i) →
      runIs abi ω is s = some s' → C.regOk σ s.regs → C.regOk σ s'.regs
  | [], _, _, _, h, hB => by cases h; exact hB
  | i :: is, s, s', hs, h, hB => by
    simp only [runIs] at h
    split at h
    · cases h
    · cases hx : A.isa.exec (abi.trap ω) i (ilen i) s with
      | none => rw [hx] at h; cases h
      | some s₁ =>
        rw [hx, Option.bind_some] at h
        exact runIs_regOk (fun j hj => hs j (List.mem_cons_of_mem _ hj)) h
          ((hs i List.mem_cons_self).2.1 σ s s₁ hx hB)

/-- Straight-line code of such instructions keeps the return-address register. -/
theorem runIs_ra {A : Asm.Arch} {C : Conv A} {abi : Abi A.isa} {ω : Oracle} :
    ∀ {is : List A.isa.Instr} {s s' : MState A.isa.Regs}, (∀ i ∈ is, StraightC C abi ω i) →
      runIs abi ω is s = some s' → C.ra s'.regs = C.ra s.regs
  | [], _, _, _, h => by cases h; rfl
  | i :: is, s, s', hs, h => by
    simp only [runIs] at h
    split at h
    · cases h
    · cases hx : A.isa.exec (abi.trap ω) i (ilen i) s with
      | none => rw [hx] at h; cases h
      | some s₁ =>
        rw [hx, Option.bind_some] at h
        exact (runIs_ra (fun j hj => hs j (List.mem_cons_of_mem _ hj)) h).trans
          ((hs i List.mem_cons_self).2.2 s s₁ hx)

/-- A register view: the value of each register location. -/
abbrev RegView := Nat → UInt64

/-- The view with location `x` set to `v`. -/
def RegView.set (rv : RegView) (x : Nat) (v : UInt64) : RegView := fun y => if y = x then v else rv y

section Rel
variable {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A) (σ : String → Option UInt64)
  (lo N : Nat)

/-- Slots `0 … F-1` of a frame are the stack words `j, j+1, …`. -/
def SlotsOk (m : Memory) (j F : Nat) (fr : Flat.Frame) : Prop :=
  ∀ x, x < F → word m lo (j + x) = fr x

/-- `v` is the return address of the call to `g` that suspended activation `a`, which is
`retOff` bytes after the label of its call block. -/
def RetOk (a : Lin.Act) (g : Nat) (v : UInt64) : Prop :=
  ∃ (fa : Lin.Fn) (args : List Operand) (f : Asm.Fn A) (addr : UInt64),
    P.funs[a.fn]? = some fa ∧ 0 < a.pc ∧ fa.code[a.pc - 1]? = some (.call g args a.dst) ∧
    AP.funs[a.fn]? = some f ∧ σ f.name = some addr ∧
    v = addr + UInt64.ofNat (f.labelOff (a.pc - 1) + C.retOff P a.fn (a.pc - 1) g args a.dst)

/-- The return address of an activation of function `g` at word `j`: the return-address register's
value `r` when `g` keeps it there, and word `j + raW` otherwise. -/
def retVal (m : Memory) (g j : Nat) (r : UInt64) : UInt64 :=
  if C.lra (calleeFn P g) then r else word m lo (j + C.raW (calleeFn P g))

/-- Locations `0 … F-1` of a frame at word `j` hold `fr`, with location `x < k + c` read in the
register view `rv` and every other location in its stack word `j + x - c`. -/
def LocsOk (k c : Nat) (rv : RegView) (m : Memory) (j F : Nat) (fr : Flat.Frame) : Prop :=
  ∀ x, x < F → (if x < k + c then rv x else word m lo (j + x - c)) = fr x

/-- The register view of the caller of an activation at word `j` with view `rv`. The registers
`x` that the call saved, those `sv` names, are read from the callee's frame words `x`. -/
def callerView (sv : Nat → Bool) (m : Memory) (j : Nat) (rv : RegView) : RegView :=
  fun x => if sv x then word m lo (j + x) else rv x

/-- The bottom activation, of function `g` with its frame at word `j`, view `rv` and
return-address register `r`, meets its caller. Under `main` its words end at word `N`. Under an
outside caller its return-address word is the last word below `N` and holds the caller's return
address, and the caller's preserved registers are in the view that the caller would see, as for a
suspended activation. -/
def BotOk (m : Memory) (g j : Nat) (rv : RegView) (r : UInt64) : Prop :=
  match C.bot with
  | .main => j + C.last (calleeFn P g) = N
  | .ext _ ra regs => j + C.next (calleeFn P g) = N ∧ C.lra (calleeFn P g) = false ∧
      retVal C P lo m g j r = ra ∧ ∀ x, x < C.k → callerView lo (C.saves P g) m j rv x = regs x

/-- The machine stack holds the Lin activations, with the running frame at word `j`, its return
address `retVal`, read in `r` or in word `j + raW`, the caller's frame at `j + next` and so on,
and the bottom activation meeting its caller as `BotOk` says. Each activation's locations `x < k` are read in its register view `rv`. The caller of
an activation of function `g` sees the words `x` of that activation's frame for which
`C.saves P g x` holds, where the call saved its registers, so a suspended activation's register
location `x` is in frame word `x` of the nearest deeper activation that saved it, or else still
in the register. A
suspended activation's caller-saved locations `k ≤ x < k + c` are read in a view that is free
there, since a call destroys those registers and no value is live in them across it. -/
def Frames (m : Memory) : Nat → Flat.Frame → List Lin.Act → Nat → RegView → UInt64 → Prop
  | g, fr, [], j, rv, r => BotOk C P lo N m g j rv r ∧
      LocsOk lo C.k C.c rv m j (calleeFrame P g) fr
  | g, fr, a :: st, j, rv, r => LocsOk lo C.k C.c rv m j (calleeFrame P g) fr ∧
      RetOk C P AP σ a g (retVal C P lo m g j r) ∧
      ∃ rv' : RegView, (∀ x, x < C.k → rv' x = callerView lo (C.saves P g) m j rv x) ∧
        Frames m a.fn a.frame st (j + C.next (calleeFn P g)) rv' 0

/-- The data region `mp_mem` is at some address `D` below the stack region and holds Lin's
memory from `C.base σ` on. -/
def DataOk (m : Memory) (h : Flat.Heap) : Prop :=
  ∃ D : UInt64, σ memSym = some D ∧ D.toNat + P.mem ≤ lo ∧ DataRel D P.mem m (hshift h (C.base σ))

/-- The relation between a running Lin state and a machine state. Its witnesses are the Lin
function `fn`, its Asm function `f` at address `a`, and the stack word `j` of its frame. -/
structure MatchAt (s : Lin.State) (m : MState A.isa.Regs) (fn : Lin.Fn) (f : Asm.Fn A)
    (a : UInt64) (j : Nat) : Prop where
  world : m.world = s.world
  run : s.world.halted = false
  wx : m.mem.WxorX
  loaded : AP.Loaded σ m.mem
  region : Region m.mem lo N
  hfn : P.funs[s.fn]? = some fn
  hf : AP.funs[s.fn]? = some f
  addr : σ f.name = some a
  ok : C.ok a lo j
  pc : s.pc ≤ fn.code.length
  rip : A.isa.pc m.regs = a + UInt64.ofNat (f.labelOff s.pc)
  sp : A.isa.sp m.regs = wa lo j
  frames : Frames C P AP σ lo N m.mem s.fn s.frame s.stack j (C.reg m.regs) (C.ra m.regs)
  chain : BChain C.φ P (C.root P) s.fn s.stack
  data : DataOk C P σ lo m.mem s.mem
  syms : ∀ g ∈ AP.funs, ∀ b, σ g.name = some b → C.fnAddr b
  regOk : C.regOk σ m.regs
  sys : C.sys σ m.mem
  /-- A system call made with `sp` at stack word `i` writes its extra bytes below that word,
  outside the data region and where memory is writable, so never in the program's constants. -/
  scr : ∀ i y, C.scr σ lo (wa lo i) y → y.toNat < lo + 8 * i ∧
    (∀ D, σ memSym = some D → y.toNat < D.toNat ∨ D.toNat + P.mem ≤ y.toNat) ∧
    m.mem.writable y = true

/-- `sp` is within the static stack bound of the bottom activation, with the room `C.win` of
system-call code, below the top of the stack region. -/
def SpBound (x : MState A.isa.Regs) : Prop :=
  (wa lo N - A.isa.sp x.regs).toNat ≤ C.need P + C.win

end Rel

variable {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {σ : String → Option UInt64} {lo N : Nat}

theorem calleeFrame_eq {g : Nat} {fn : Lin.Fn} (h : P.funs[g]? = some fn) : calleeFrame P g = fn.frame := by
  simp [calleeFrame, h]

/-- Stores keep which bytes are writable. -/
theorem writable_frame {m m' : Memory} (h : Memory.Frame m m') (a : UInt64) :
    m'.writable a = m.writable a := by
  simp [Memory.writable, Memory.permAt, Memory.page, h.1, h.2.1]

/-- The bytes a system call may write besides its own stay where they were across stores. -/
theorem scr_frame {m m' : Memory}
    (h : ∀ i y, C.scr σ lo (wa lo i) y → y.toNat < lo + 8 * i ∧
      (∀ D, σ memSym = some D → y.toNat < D.toNat ∨ D.toNat + P.mem ≤ y.toNat) ∧
      m.writable y = true) (hF : Memory.Frame m m') :
    ∀ i y, C.scr σ lo (wa lo i) y → y.toNat < lo + 8 * i ∧
      (∀ D, σ memSym = some D → y.toNat < D.toNat ∨ D.toNat + P.mem ≤ y.toNat) ∧
      m'.writable y = true := fun i y hy =>
  ⟨(h i y hy).1, (h i y hy).2.1, (writable_frame hF y).trans (h i y hy).2.2⟩

/-- `LocsOk` depends on the view only below `k + c`. -/
theorem locsOk_view {k c : Nat} {rv rv' : RegView} {m : Memory} {j F : Nat} {fr : Flat.Frame}
    (hv : ∀ x, x < k + c → rv' x = rv x) (h : LocsOk lo k c rv m j F fr) :
    LocsOk lo k c rv' m j F fr := by
  intro x hx
  have := h x hx
  by_cases hxk : x < k + c <;> simp only [hxk, ite_true, ite_false] at this ⊢
  · rw [hv x hxk]; exact this
  · exact this

/-- `LocsOk` depends on memory only through the words of the slot locations. -/
theorem locsOk_congr {k c : Nat} {rv : RegView} {m m' : Memory} {j F : Nat} {fr : Flat.Frame}
    (hc : ∀ x, x < F → k + c ≤ x → word m' lo (j + x - c) = word m lo (j + x - c))
    (h : LocsOk lo k c rv m j F fr) : LocsOk lo k c rv m' j F fr := by
  intro x hx
  have := h x hx
  by_cases hxk : x < k + c <;> simp only [hxk, ite_true, ite_false] at this ⊢
  · exact this
  · rw [hc x hx (by omega)]; exact this

/-- The function of a suspended activation makes a call, so it stores its return address. -/
theorem RetOk.lra {a : Lin.Act} {g : Nat} {v : UInt64} (h : RetOk C P AP σ a g v) :
    C.lra (calleeFn P a.fn) = false := by
  obtain ⟨fa, _, _, _, h1, _, h3, _⟩ := h
  rw [calleeFn_eq h1]; exact C.lra_of_call h3

/-- `retVal` depends on memory only through the words of the activation above its words. -/
theorem retVal_congr {m m' : Memory} {g j : Nat} {r : UInt64}
    (hc : ∀ i, j + C.fw (calleeFn P g) ≤ i → i < j + C.next (calleeFn P g) →
      word m' lo i = word m lo i) :
    retVal C P lo m' g j r = retVal C P lo m g j r := by
  unfold retVal; split
  · rfl
  · rename_i h
    have := C.raW_ge (calleeFn P g); have := C.next_gt (calleeFn P g) (by simpa using h)
    exact hc _ (by omega) (by omega)

/-- `retVal` of a function that stores its return address ignores the register. -/
theorem retVal_mem {m : Memory} {g j : Nat} {r r' : UInt64}
    (h : C.lra (calleeFn P g) = true → r' = r) :
    retVal C P lo m g j r' = retVal C P lo m g j r := by
  unfold retVal; split
  · exact h ‹_›
  · rfl

/-- The bottom activation's words lie below `N`. -/
theorem BotOk.le {m : Memory} {g j : Nat} {rv : RegView} {r : UInt64}
    (h : BotOk C P lo N m g j rv r) : j + C.fw (calleeFn P g) ≤ N := by
  unfold BotOk at h; split at h
  · have := C.last_ge (calleeFn P g); omega
  · have := C.next_ge (calleeFn P g); omega

/-- The bottom activation's words and what the bound charges beyond them fit in its frame
bytes. -/
theorem BotOk.depth {m : Memory} {g j : Nat} {rv : RegView} {r : UInt64} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) (h : BotOk C P lo N m g j rv r) :
    8 * N + C.botTop ≤ 8 * j + P.frameBytes C.φ g := by
  unfold BotOk at h; unfold Conv.botTop
  simp only [Lin.Prog.frameBytes, hg, calleeFn_eq hg] at h ⊢
  cases hb : C.bot <;> simp only [hb] at h ⊢
  · have := C.last_le fn; omega
  · have := C.next_le fn; omega


/-- `BotOk` depends on memory only through the words of the bottom activation, and on the view
only through the locations that the bottom function does not save. -/
theorem BotOk.update {m m' : Memory} {g j : Nat} {rv rv' : RegView} {r r' : UInt64}
    (h : BotOk C P lo N m g j rv r)
    (hsave : ∀ x, x < min C.k (calleeFrame P g) → x < C.fw (calleeFn P g) →
      word m' lo (j + x) = word m lo (j + x))
    (hc : ∀ i, j + C.fw (calleeFn P g) ≤ i → i < N → word m' lo i = word m lo i)
    (hreg : ∀ x, x < C.k → C.saves P g x = false → rv' x = rv x)
    (hr : C.lra (calleeFn P g) = true → r' = r) :
    BotOk C P lo N m' g j rv' r' := by
  unfold BotOk at h ⊢; split at h
  · exact h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, ?_, fun x hx => ?_⟩
    · rw [retVal_mem hr, retVal_congr (fun i hi hi' => hc i hi (by omega))]; exact h3
    · rw [← h4 x hx]; simp only [callerView]
      cases hs : C.saves P g x
      · simp only [Bool.false_eq_true, ite_false]; exact hreg x hx hs
      · simp only [ite_true]; rw [hsave x (C.saves_lt _ _ _ hs) (C.save_lt _ _ _ hs)]

theorem BotOk.congr {m m' : Memory} {g j : Nat} {rv : RegView} {r : UInt64}
    (h : BotOk C P lo N m g j rv r) (hc : ∀ i, j ≤ i → i < N → word m' lo i = word m lo i) :
    BotOk C P lo N m' g j rv r :=
  h.update (fun x _ hx => hc _ (by omega) (by have := h.le; omega))
    (fun i hi hi' => hc i (by omega) hi') (fun _ _ _ => rfl) (fun _ => rfl)

theorem frames_le {m : Memory} : ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (j : Nat)
    (rv : RegView) (r : UInt64), Frames C P AP σ lo N m g fr st j rv r →
      j + C.fw (calleeFn P g) ≤ N ∧ (st ≠ [] → j + C.next (calleeFn P g) ≤ N)
  | [], g, _, _, _, _, h => ⟨h.1.le, fun h => absurd rfl h⟩
  | a :: st, g, _, _, _, _, ⟨_, _, _, _, h⟩ => by
    have := (frames_le st a.fn a.frame _ _ _ h).1
    have := C.next_ge (calleeFn P g)
    exact ⟨by omega, fun _ => by omega⟩

/-- A slot's word lies in the words of its activation. -/
theorem Conv.slot_lt (C : Conv A) {P : Lin.Prog} {g x : Nat} (hx : x < calleeFrame P g)
    (hk : C.k + C.c ≤ x) : x - C.c < C.fw (calleeFn P g) :=
  C.fw_slot _ _ (calleeFrame_eq_fn P g ▸ hx) hk

/-- The words of the activations from `j` up to `N` fit in the bytes that the stack bound charges
for them. -/
theorem frames_depth {m : Memory} : ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (j : Nat)
    (rv : RegView) (r : UInt64) (fn : Lin.Fn), P.funs[g]? = some fn →
      Frames C P AP σ lo N m g fr st j rv r →
      8 * N + C.botTop ≤ 8 * j + P.frameBytes C.φ g + (st.map (fun a => P.frameBytes C.φ a.fn)).sum
  | [], g, _, _, _, _, fn, hg, h => by
    have := h.1.depth hg
    simp only [List.map_nil, List.sum_nil]; omega
  | a :: st, g, _, _, _, _, fn, hg, ⟨_, ⟨fa, _, _, _, ha, _⟩, _, _, h⟩ => by
    have := frames_depth st a.fn a.frame _ _ _ fa ha h
    have := C.next_le fn
    simp only [calleeFn_eq hg] at *
    simp only [Lin.Prog.frameBytes, hg, List.map_cons, List.sum_cons] at *; omega

/-- `Frames` depends on memory only through the words from `j` up to `N`. -/
theorem frames_congr {m m' : Memory} : ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (j : Nat)
    (rv : RegView) (r : UInt64), (∀ i, j ≤ i → i < N → word m' lo i = word m lo i) →
    Frames C P AP σ lo N m g fr st j rv r → Frames C P AP σ lo N m' g fr st j rv r
  | [], g, _, _, _, _, hc, h => by
    have := h.1.le
    exact ⟨h.1.congr hc, locsOk_congr (fun x hx hk => by
      have := C.slot_lt hx hk; exact hc _ (by omega) (by omega)) h.2⟩
  | a :: st, g, _, j, rv, _, hc, ⟨h1, h2, rv₀, h3, h4⟩ => by
    have hle := (frames_le st a.fn a.frame _ _ _ h4).1
    have := C.next_ge (calleeFn P g)
    refine ⟨locsOk_congr (fun x hx hk => by
      have := C.slot_lt hx hk; exact hc _ (by omega) (by omega)) h1,
      by rw [retVal_congr (fun i hi hi' => hc i (by omega) (by omega))]; exact h2, rv₀,
      fun x hx => ?_, frames_congr st a.fn a.frame _ _ _ (fun i hi hi' => hc i (by omega) hi') h4⟩
    rw [h3 x hx]; simp only [callerView]
    split
    · exact (hc _ (by omega)
        (by have := C.save_lt _ _ _ ‹_›; omega)).symm
    · rfl

theorem frames_locs {m : Memory} {g : Nat} {fr : Flat.Frame} {st : List Lin.Act} {j : Nat}
    {rv : RegView} {r : UInt64} (h : Frames C P AP σ lo N m g fr st j rv r) :
    LocsOk lo C.k C.c rv m j (calleeFrame P g) fr := by
  cases st with
  | nil => exact h.2
  | cons _ _ => exact h.1

/-- A slot store or a register write in the running frame keeps `Frames` with the new frame,
provided the frame's save words `x < min k F`, every word above the frame, the registers of the
preserved locations that a call to the running function does not save and, when the function
keeps its return address in a register, that register are unchanged. -/
theorem frames_update {m m' : Memory} {g : Nat} {fr fr' : Flat.Frame} {st : List Lin.Act}
    {j : Nat} {rv rv' : RegView} {r r' : UInt64} (h : Frames C P AP σ lo N m g fr st j rv r)
    (hL : LocsOk lo C.k C.c rv' m' j (calleeFrame P g) fr')
    (hsave : ∀ x, x < min C.k (calleeFrame P g) → x < C.fw (calleeFn P g) →
      word m' lo (j + x) = word m lo (j + x))
    (hc : ∀ i, j + C.fw (calleeFn P g) ≤ i → i < N → word m' lo i = word m lo i)
    (hreg : ∀ x, x < C.k → C.saves P g x = false → rv' x = rv x)
    (hr : C.lra (calleeFn P g) = true → r' = r) :
    Frames C P AP σ lo N m' g fr' st j rv' r' := by
  cases st with
  | nil => exact ⟨h.1.update hsave hc hreg hr, hL⟩
  | cons a st =>
    obtain ⟨-, h2, rv₀, h3, h4⟩ := h
    have := C.next_ge (calleeFn P g)
    have hle := (frames_le st a.fn a.frame _ _ _ h4).1
    refine ⟨hL, ?_, rv₀, fun x hx => ?_,
      frames_congr st a.fn a.frame _ _ _ (fun i hi hi' => hc i (by omega) hi') h4⟩
    · rw [retVal_mem hr, retVal_congr (fun i hi hi' => hc i hi (by omega))]; exact h2
    rw [h3 x hx]; simp only [callerView]
    cases hs : C.saves P g x
    · simp only [Bool.false_eq_true, ite_false]; exact (hreg x hx hs).symm
    · simp only [ite_true]; rw [hsave x (C.saves_lt _ _ _ hs) (C.save_lt _ _ _ hs)]

/-- A call pushes the callee onto `Frames`. The caller, function `g` with frame `fr` and view
`rv`, makes a call, so it stores its return address, and calls function `g'` whose frame is at
`j' = j - next G`. After the call sequence the callee's locations hold `fr'` in the view `rv'`,
its return address `retVal` is right, every word from `j` on is unchanged, the caller's registers
that the call to `g'` saves are in the callee's words `j' + x`, and its other registers are
unchanged. A save word holds the suspended activation's frame `fc` at a location of `g` that a
call to `g` saves too, and the register otherwise. The frame `fc` is `fr` except at locations
that both calls save, where it is whatever the save word holds, since a register that is dead
after the call need not be saved. -/
theorem frames_call {m m' : Memory} {g g' : Nat} {fr fc fr' : Flat.Frame} {st : List Lin.Act}
    {j j' : Nat} {rv rv' : RegView} {r r' : UInt64} {act : Lin.Act}
    (h : Frames C P AP σ lo N m g fr st j rv r) (hlra : C.lra (calleeFn P g) = false)
    (hact : act.fn = g ∧ act.frame = fc) (hj : j' + C.next (calleeFn P g') = j)
    (hL : LocsOk lo C.k C.c rv' m' j' (calleeFrame P g') fr')
    (hra : RetOk C P AP σ act g' (retVal C P lo m' g' j' r'))
    (hkeep : ∀ i, j ≤ i → i < N → word m' lo i = word m lo i)
    (hsave : ∀ x, C.saves P g' x = true →
      word m' lo (j' + x) = if x < calleeFrame P g ∧ C.saves P g x = true then fc x else rv x)
    (hfc : ∀ x, x < calleeFrame P g → (C.saves P g' x = false ∨ C.saves P g x = false) →
      fc x = fr x)
    (hreg : ∀ x, x < C.k → C.saves P g' x = false → rv' x = rv x) :
    Frames C P AP σ lo N m' g' fr' (act :: st) j' rv' r' := by
  obtain ⟨h1, h2⟩ := hact
  refine ⟨hL, hra, fun x => if x < C.k then callerView lo (C.saves P g') m' j' rv' x
    else rv x, fun x hx => by simp only [ite_eq_left hx], ?_⟩
  rw [h1, h2, hj]
  have hF := frames_congr st _ _ _ _ _ hkeep h
  have hl := frames_locs hF
  refine frames_update hF (fun x hx => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun x hxk hs => ?_)
    (fun h => absurd h (by rw [hlra]; decide))
  · have hlx := hl x hx
    by_cases hxk : x < C.k
    · rw [ite_eq_left (Nat.lt_of_lt_of_le hxk (Nat.le_add_right _ _))] at hlx ⊢
      rw [ite_eq_left hxk]
      simp only [callerView]
      cases hs' : C.saves P g' x
      · simp only [Bool.false_eq_true, ite_false]
        rw [hreg x hxk hs', hlx, hfc x hx (.inl hs')]
      · simp only [ite_true]; rw [hsave x hs']
        cases hg : C.saves P g x
        · rw [ite_eq_right (by simp), hlx, hfc x hx (.inr hg)]
        · rw [ite_eq_left ⟨hx, rfl⟩]
    · have hs' : C.saves P g' x = false := by
        cases h : C.saves P g' x
        · rfl
        · have := C.saves_lt P g' x h; omega
      rw [hfc x hx (.inl hs'), ← hlx]
      by_cases hxK : x < C.k + C.c
      · rw [ite_eq_left hxK, ite_eq_left hxK, ite_eq_right hxk]
      · rw [ite_eq_right hxK, ite_eq_right hxK]
  · simp only [ite_eq_left hxk, callerView]
    cases hs' : C.saves P g' x
    · simp only [Bool.false_eq_true, ite_false]; exact hreg x hxk hs'
    · simp only [ite_true]; rw [hsave x hs', ite_eq_right (by simp [hs])]

/-- The suspended caller's frame after a call that keeps location `x` in save word `x`, which
`sv` names, only when `keep x`. An unsaved location reads its save word `j' + x`, which the call
did not write. -/
def savedFrame (lo : Nat) (sv keep : Nat → Bool) (mem : Memory) (j' : Nat) (fr : Flat.Frame) :
    Flat.Frame :=
  fun x => if sv x = true ∧ keep x = false then word mem lo (j' + x) else fr x

/-- A return pops the callee from `Frames`: the caller's activation, which stores its return
address, is related in a view that agrees below `k` with `callerView`, the saved words for
`x < min k G` and the callee's registers above. -/
theorem frames_ret {m : Memory} {g : Nat} {fr : Flat.Frame} {act : Lin.Act} {st : List Lin.Act}
    {j : Nat} {rv : RegView} {r : UInt64} (h : Frames C P AP σ lo N m g fr (act :: st) j rv r) :
    C.lra (calleeFn P act.fn) = false ∧
    ∃ rv₀ : RegView, (∀ x, x < C.k → rv₀ x = callerView lo (C.saves P g) m j rv x) ∧
      Frames C P AP σ lo N m act.fn act.frame st (j + C.next (calleeFn P g)) rv₀ 0 :=
  ⟨h.2.1.lra, h.2.2⟩

/-- The suspended caller of the running activation holds its frame in its locations, in a view
that agrees below `k` with `callerView`. -/
theorem frames_caller {m : Memory} {g : Nat} {fr : Flat.Frame} {act : Lin.Act} {st : List Lin.Act}
    {j : Nat} {rv : RegView} {r : UInt64} (h : Frames C P AP σ lo N m g fr (act :: st) j rv r) :
    ∃ rv₀ : RegView, (∀ x, x < C.k → rv₀ x = callerView lo (C.saves P g) m j rv x) ∧
      LocsOk lo C.k C.c rv₀ m (j + C.next (calleeFn P g)) (calleeFrame P act.fn) act.frame :=
  let ⟨rv₀, h1, h2⟩ := (frames_ret h).2
  ⟨rv₀, h1, frames_locs h2⟩

/-- The data region survives machine steps that keep the permissions and every byte below the
stack region. -/
theorem dataOk_keep {m m' : Memory} {h : Flat.Heap} (hlo : lo ≤ 2 ^ 47) (hD : DataOk C P σ lo m h)
    (hF : Memory.Frame m m') (hl : LowSame lo m m') : DataOk C P σ lo m' h := by
  obtain ⟨D, hσ, hle, hR⟩ := hD
  refine ⟨D, hσ, hle, dataRel_congr hR hF fun i hi => hl _ ?_⟩
  have := D.toNat_lt
  rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat'] at this ⊢
  have h1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt (by omega)]; omega

/-- At the start, the zero-initialised data region `mp_mem` holds Lin's memory of zeros. -/
theorem dataOk_init_mem {m : Memory} (hb : (memSym, P.mem) ∈ AP.bss) (hB : AP.BssAt σ m)
    (hbelow : ∀ b ∈ AP.bss, ∀ D, σ b.1 = some D → D.toNat + b.2 ≤ lo) :
    DataOk C P σ lo m (fun _ => 0) := by
  obtain ⟨D, hD, hz⟩ := hB _ hb
  exact ⟨D, hD, hbelow _ hb D hD, fun i hi => hz i hi⟩

theorem dataOk_init {m : Memory} (hbss : AP.bss = [(memSym, P.mem)]) (hB : AP.BssAt σ m)
    (hbelow : ∀ b ∈ AP.bss, ∀ D, σ b.1 = some D → D.toNat + b.2 ≤ lo) :
    DataOk C P σ lo m (fun _ => 0) :=
  dataOk_init_mem (by simp [hbss]) hB hbelow

section Match
variable {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
  {j : Nat}

/-- A related machine state has not halted. -/
theorem MatchAt.halted (hM : MatchAt C P AP σ lo N s m fn f a j) : m.world.halted = false := by
  rw [hM.world]; exact hM.run

/-- The running frame's locations hold its Lin frame, in registers below `k` and in stack words
above. -/
theorem MatchAt.locs (hM : MatchAt C P AP σ lo N s m fn f a j) :
    LocsOk lo C.k C.c (C.reg m.regs) m.mem j fn.frame s.frame :=
  calleeFrame_eq hM.hfn ▸ frames_locs hM.frames

/-- The words of the running activation and of the suspended ones fit in the stack depth. -/
theorem MatchAt.depth_le (hM : MatchAt C P AP σ lo N s m fn f a j) :
    8 * N + C.botTop ≤ 8 * j + s.depth C.φ P := by
  have := frames_depth _ _ _ _ _ _ fn hM.hfn hM.frames
  simp only [Lin.State.depth]; omega

/-- The running frame lies in the region. -/
theorem MatchAt.room (hM : MatchAt C P AP σ lo N s m fn f a j) : j + C.fw fn ≤ N :=
  calleeFn_eq hM.hfn ▸ (frames_le _ _ _ _ _ _ hM.frames).1

/-- At a related state, the frame word `j` is within the region, and the stack below the top
fits the static bound. -/
theorem matchAt_room (hM : MatchAt C P AP σ lo N s m fn f a j) :
    j ≤ N ∧ 8 * (N - j) ≤ C.need P := by
  have h1 := (frames_le _ _ _ _ _ _ hM.frames).1
  have h2 := depth_le_of_bchain C.φ P _ s hM.chain
  unfold Conv.need
  have h3 := hM.depth_le
  omega

/-- A state whose `sp` is word `i` of the region, at or above a related frame, is within the
bound. -/
theorem spBound_of_match (hM : MatchAt C P AP σ lo N s m fn f a j) {x : MState A.isa.Regs}
    {i : Nat} (hi : j ≤ i) (hiN : i ≤ N) (h : A.isa.sp x.regs = wa lo i) : SpBound C P lo N x := by
  have := matchAt_room hM
  have htop := hM.region.top
  unfold SpBound; rw [h]
  have : lo + 8 * i ≤ lo + 8 * N := by omega
  simp only [wa, UInt64.toNat_sub, UInt64.toNat_ofNat']
  simp; omega

theorem spBound_of_keep (hM : MatchAt C P AP σ lo N s m fn f a j) {x : MState A.isa.Regs}
    (h : A.isa.sp x.regs = A.isa.sp m.regs) : SpBound C P lo N x :=
  spBound_of_match hM (Nat.le_refl _) (matchAt_room hM).1 (h.trans hM.sp)

/-- A step that stays in the running activation re-establishes the relation when the running
frame's locations hold the new frame and the frame's save words, every word above the frame and
the registers of the locations beyond it are unchanged. -/
theorem matchAt_local (hM : MatchAt C P AP σ lo N s m fn f a j)
    (hfn : s'.fn = s.fn) (hst : s'.stack = s.stack) (hw : m'.world = s'.world)
    (hh : s'.world.halted = false) (hwx : m'.mem.WxorX) (hF : Memory.Frame m.mem m'.mem)
    (hR : Region m'.mem lo N) (hpc : s'.pc ≤ fn.code.length)
    (hrip : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s'.pc))
    (hsp : A.isa.sp m'.regs = wa lo j)
    (hS : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j fn.frame s'.frame)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.fw fn → word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hD : DataOk C P σ lo m'.mem s'.mem) (hB : C.regOk σ m'.regs)
    (hra : C.lra fn = true → C.ra m'.regs = C.ra m.regs) :
    MatchAt C P AP σ lo N s' m' fn f a j := by
  have hfr := calleeFrame_eq hM.hfn
  have hfw := calleeFn_eq hM.hfn
  refine ⟨hw, hh, hwx, loaded_frame hM.loaded hM.wx hF, hR, hfn ▸ hM.hfn, hfn ▸ hM.hf, hM.addr,
    hM.ok, hpc, hrip, hsp, ?_, by rw [hfn, hst]; exact hM.chain, hD, hM.syms, hB, C.sys_frame _ _ _ hM.sys hF, scr_frame hM.scr hF⟩
  rw [hfn, hst]
  exact frames_update hM.frames (hfr ▸ hS) (hfr ▸ hfw ▸ hsave) (hfw ▸ hc) hreg (hfw ▸ hra)

/-- A step that changes neither memory, the frame, the world, `sp` nor a location's register
re-establishes the relation at the new `pc`. -/
theorem matchAt_keep (hM : MatchAt C P AP σ lo N s m fn f a j)
    (hfn : s'.fn = s.fn) (hst : s'.stack = s.stack) (hfr : s'.frame = s.frame)
    (hmemL : s'.mem = s.mem) (hwL : s'.world = s.world) (hmem : m'.mem = m.mem)
    (hw : m'.world = m.world) (hsp : A.isa.sp m'.regs = A.isa.sp m.regs)
    (hpc : s'.pc ≤ fn.code.length) (hrip : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s'.pc))
    (hreg : ∀ x, x < C.k + C.c → C.reg m'.regs x = C.reg m.regs x) (hB : C.regOk σ m'.regs)
    (hra : C.ra m'.regs = C.ra m.regs) :
    MatchAt C P AP σ lo N s' m' fn f a j :=
  matchAt_local hM hfn hst (hw.trans (hM.world.trans hwL.symm)) (hwL ▸ hM.run) (hmem ▸ hM.wx)
    (hmem ▸ Memory.Frame.refl _) (hmem ▸ hM.region) hpc hrip (hsp.trans hM.sp)
    (hmem ▸ hfr ▸ locsOk_view hreg hM.locs) (fun _ _ _ => by rw [hmem]) (fun _ _ _ => by rw [hmem])
    (fun x hx _ => hreg x (by omega)) (hmem ▸ hmemL ▸ hM.data) hB (fun _ => hra)

/-- A `tick` has an empty block, so the relation holds at the next position with no machine
step. -/
theorem matchAt_tick (hM : MatchAt C P AP σ lo N s m fn f a j) {κ : CostModel} {ω : Oracle}
    {t : Flat.Tick} (hi : fn.code[s.pc]? = some (.tick t)) (hblk : f.blocks[s.pc]? = some []) :
    MatchAt C P AP σ lo N (Lin.exec κ (C.base σ) ω fn (.tick t) s |>.getD s) m fn f a j := by
  have hlt := pc_lt hi
  refine matchAt_keep hM rfl rfl rfl rfl rfl rfl rfl rfl (by show s.pc + 1 ≤ _; omega) ?_
    (fun _ _ => rfl) hM.regOk rfl
  rw [hM.rip, show ((Lin.exec κ (C.base σ) ω fn (.tick t) s).getD s).pc = s.pc + 1 from rfl,
    labelOff_succ f hblk]; rfl

/-- A write to the data region that leaves every byte from `lo` up unchanged keeps the stack
words, and the data region then holds the new Lin heap. -/
theorem MatchAt.data_write (hM : MatchAt C P AP σ lo N s m fn f a j) {mem' : Memory} {D : UInt64}
    {h' : Flat.Heap} (hD : σ memSym = some D) (hR' : DataRel D P.mem mem' (hshift h' (C.base σ)))
    (hhi : ∀ y : UInt64, lo ≤ y.toNat → mem'.bytes y = m.mem.bytes y) :
    (∀ k, k < N → word mem' lo k = word m.mem lo k) ∧ DataOk C P σ lo mem' h' := by
  obtain ⟨D', h1, h2, -⟩ := hM.data
  rw [hD] at h1; cases h1
  have htop := hM.region.top
  refine ⟨fun k hk => word_congr fun i hi => hhi _ ?_, D, hD, h2, hR'⟩
  rw [wa_add]; simp only [UInt64.toNat_ofNat']; omega

/-- The static stack bound leaves room for a callee's frame below the running one. -/
theorem MatchAt.room_call (hM : MatchAt C P AP σ lo N s m fn f a j)
    (hB : C.need P ≤ 8 * N) {g : Nat} {args : List Operand} {d : Nat}
    (hi : fn.code[s.pc]? = some (.call g args d)) (hg : g < s.fn) {gf : Lin.Fn}
    (hgf : P.funs[g]? = some gf) : C.φ.frame gf.frame + C.botTop ≤ 8 * j := by
  have h1 := bchain_le C.φ P _ s.stack s.fn hM.chain
  unfold Conv.need at hB

  have h2 := Lin.need_call C.φ P s.fn fn hM.hfn g args d (List.mem_of_getElem? hi) hg
  have h3 := Lin.frameBytes_le C.φ P g
  have h4 := hM.depth_le
  simp only [Lin.Prog.frameBytes, hgf] at h3
  simp only [Lin.State.depth] at h4
  omega

/-- The relation at a callee's entry, for any number `k` of register locations. After a call
block and the callee's entry sequence, the callee's frame at word `j'` holds a frame `cf` in its
locations, the word above it holds the return address, and every word from `j` on is unchanged.
The caller's registers that the call saves and `keep` names are in the callee's frame words `x`,
and its other location registers are unchanged. `keep` names every register location except
those of the caller's frame that a call to the caller saves too. The suspended caller's frame is
then `savedFrame`. -/
theorem matchAt_call (hM : MatchAt C P AP σ lo N s m fn f a j) {g : Nat} {args : List Operand}
    {d : Nat} (hi : fn.code[s.pc]? = some (.call g args d)) (hg : g < s.fn) {gf : Lin.Fn}
    (hgf : P.funs[g]? = some gf) {fg : Asm.Fn A} (hfg : AP.funs[g]? = some fg) {ag : UInt64}
    (hag : σ fg.name = some ag) {j' : Nat} (hj : j' + C.next gf = j) (hw : m'.world = m.world)
    (hF : Memory.Frame m.mem m'.mem) (hlow : LowSame lo m.mem m'.mem) (hR : Region m'.mem lo N)
    (hok : C.ok ag lo j') (hpc : A.isa.pc m'.regs = ag + UInt64.ofNat (fg.labelOff 0))
    (hsp : A.isa.sp m'.regs = wa lo j')
    {cf : Flat.Frame} (hL : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j' gf.frame cf)
    (hra : (if C.lra gf then C.ra m'.regs else word m'.mem lo (j' + C.raW gf)) =
      a + UInt64.ofNat (f.labelOff s.pc + C.retOff P s.fn s.pc g args d))
    (hkeep : ∀ k, j ≤ k → k < N → word m'.mem lo k = word m.mem lo k) {keep : Nat → Bool}
    (hkF : ∀ x, x < C.k → ¬(x < fn.frame ∧ C.saves P s.fn x = true) → keep x = true)
    (hsave : ∀ x, C.saves P g x = true → keep x = true → word m'.mem lo (j' + x) = C.reg m.regs x)
    (hreg : ∀ x, x < C.k → C.saves P g x = false → C.reg m'.regs x = C.reg m.regs x)
    (hB : C.regOk σ m'.regs) :
    MatchAt C P AP σ lo N ⟨g, 0, cf,
      ⟨s.fn, s.pc + 1, savedFrame lo (C.saves P g) keep m'.mem j' s.frame, d⟩ :: s.stack, s.mem,
      s.world, s.clock⟩ m' gf fg ag j' := by
  have hfr := calleeFrame_eq (P := P) hgf
  have hfw := calleeFn_eq (P := P) hgf
  have hfn := calleeFrame_eq (P := P) hM.hfn
  have hlocs := hM.locs
  refine ⟨hw.trans hM.world, hM.run, hF.wxorx hM.wx, loaded_frame hM.loaded hM.wx hF, hR, hgf,
    hfg, hag, hok, Nat.zero_le _, hpc, hsp,
    frames_call hM.frames (by rw [calleeFn_eq hM.hfn]; exact C.lra_of_call hi) ⟨rfl, rfl⟩
      (by rw [hfw]; exact hj) (hfr ▸ hL)
      ⟨fn, args, f, a, hM.hfn, Nat.succ_pos _, by simpa using hi, hM.hf, hM.addr,
        by simp only [retVal, hfw]; simpa using hra⟩ hkeep (fun x hx => ?_) (fun x hx hx' => ?_)
      hreg,
    ⟨Lin.need_call C.φ P s.fn fn hM.hfn g args d (List.mem_of_getElem? hi) hg, hM.chain⟩,
    dataOk_keep (by have := hR.top; omega) hM.data hF hlow, hM.syms, hB,
    C.sys_frame _ _ _ hM.sys hF, scr_frame hM.scr hF⟩
  · have hxk := C.saves_lt P g x hx; rw [hfn]
    simp only [savedFrame]
    cases hk : keep x
    · have hxF : x < fn.frame ∧ C.saves P s.fn x = true :=
        Classical.byContradiction fun h => by rw [hkF x (by omega) h] at hk; cases hk
      rw [ite_eq_left hxF, ite_eq_left ⟨hx, rfl⟩]
    · rw [hsave x hx hk]
      split
      · rw [ite_eq_right (by simp)]
        have := hlocs x ‹_ ∧ _›.1; rwa [ite_eq_left (by omega)] at this
      · rfl
  · rw [hfn] at hx; simp only [savedFrame]
    cases hs : C.saves P g x
    · rw [ite_eq_right (by simp)]
    · have hxk := C.saves_lt P g x hs
      have hk : keep x = true := hkF x (by omega) fun h => by
        rcases hx' with h' | h'
        · exact absurd h' (by simp [hs])
        · rw [h.2] at h'; cases h'
      rw [ite_eq_right (by simp [hk])]

/-- The caller of the running activation has a function, a call at the position before its
return position, a return address in the word above the running frame, and room for its frame
in the region. -/
theorem MatchAt.caller (hM : MatchAt C P AP σ lo N s m fn f a j) {act : Lin.Act}
    {st : List Lin.Act} (hst : s.stack = act :: st) :
    ∃ (fa : Lin.Fn) (args : List Operand) (fc : Asm.Fn A) (addr : UInt64),
      P.funs[act.fn]? = some fa ∧ AP.funs[act.fn]? = some fc ∧ σ fc.name = some addr ∧
      0 < act.pc ∧ fa.code[act.pc - 1]? = some (.call s.fn args act.dst) ∧
      (if C.lra fn then C.ra m.regs else word m.mem lo (j + C.raW fn)) =
        addr + UInt64.ofNat (fc.labelOff (act.pc - 1) + C.retOff P act.fn (act.pc - 1) s.fn args act.dst) ∧
      j + C.next fn + C.fw fa ≤ N := by
  have hFr := hM.frames
  rw [hst] at hFr
  obtain ⟨-, ⟨fa, args, fc, addr, hfa, hpc0, hcall, hfc, hσ, hra⟩, _, -, hFr'⟩ := hFr
  have := (frames_le _ _ _ _ _ _ hFr').1
  simp only [retVal] at hra
  rw [calleeFn_eq hM.hfn] at hra this
  rw [calleeFn_eq hfa] at this
  exact ⟨fa, args, fc, addr, hfa, hfc, hσ, hpc0, hcall, hra, this⟩

/-- The caller of the running activation holds its frame in its locations, in a view that agrees
below `k` with the `callerView` of the machine's registers. -/
theorem MatchAt.callerLocs (hM : MatchAt C P AP σ lo N s m fn f a j) {act : Lin.Act}
    {st : List Lin.Act} (hst : s.stack = act :: st) {fa : Lin.Fn} (hfa : P.funs[act.fn]? = some fa) :
    ∃ rv₀ : RegView, (∀ x, x < C.k → rv₀ x = callerView lo (C.saves P s.fn) m.mem j (C.reg m.regs) x) ∧
      LocsOk lo C.k C.c rv₀ m.mem (j + C.next fn) fa.frame act.frame := by
  have hFr := hM.frames
  rw [hst] at hFr
  obtain ⟨rv₀, hv, hL⟩ := frames_caller hFr
  rw [calleeFn_eq hM.hfn, calleeFrame_eq hfa] at hL
  exact ⟨rv₀, hv, hL⟩

/-- The relation back in the caller, for any number `k` of register locations. After a return
sequence and the caller's result stores, the caller's frame at `j' = j + next F` holds `fr'` in
its locations, read in the registers. Its save words and every word above it are unchanged, and
the registers of the locations that a call to the caller does not save hold what `callerView`
gives, as the callee's restores left them. -/
theorem matchAt_ret (hM : MatchAt C P AP σ lo N s m fn f a j) {act : Lin.Act}
    {st : List Lin.Act} (hst : s.stack = act :: st) {fa : Lin.Fn} (hfa : P.funs[act.fn]? = some fa)
    {fc : Asm.Fn A} (hfc : AP.funs[act.fn]? = some fc) {addr : UInt64}
    (haddr : σ fc.name = some addr) (hpcL : act.pc ≤ fa.code.length) {j' : Nat}
    (hj : j' = j + C.next fn) (hw : m'.world = m.world) (hF : Memory.Frame m.mem m'.mem) (hlow : LowSame lo m.mem m'.mem)
    (hR : Region m'.mem lo N) (hok : C.ok addr lo j')
    (hpc : A.isa.pc m'.regs = addr + UInt64.ofNat (fc.labelOff act.pc))
    (hsp : A.isa.sp m'.regs = wa lo j') {fr' : Flat.Frame}
    (hL : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j' fa.frame fr')
    (hsave : ∀ x, x < min C.k fa.frame → x < C.fw fa → word m'.mem lo (j' + x) = word m.mem lo (j' + x))
    (hc : ∀ i, j' + C.fw fa ≤ i → i < N → word m'.mem lo i = word m.mem lo i)
    (hreg : ∀ x, x < C.k → C.saves P act.fn x = false →
      C.reg m'.regs x = callerView lo (C.saves P s.fn) m.mem j (C.reg m.regs) x)
    (hB : C.regOk σ m'.regs) :
    MatchAt C P AP σ lo N ⟨act.fn, act.pc, fr', st, s.mem, s.world, s.clock⟩ m' fa fc addr j' := by
  have hFr := hM.frames
  rw [hst] at hFr
  have hfr := calleeFrame_eq (P := P) hfa
  have hfw := calleeFn_eq (P := P) hfa
  obtain ⟨hl, rv₀, hv₀, hFr'⟩ := frames_ret hFr
  rw [calleeFn_eq hM.hfn] at hFr'
  rw [← hj] at hFr'
  refine ⟨hw.trans hM.world, hM.run, hF.wxorx hM.wx, loaded_frame hM.loaded hM.wx hF, hR, hfa,
    hfc, haddr, hok, hpcL, hpc, hsp,
    frames_update hFr' (hfr ▸ hL) (hfr ▸ hfw ▸ hsave) (hfw ▸ hc)
      (fun x h1 h2 => (hreg x h1 h2).trans (hv₀ x h1).symm)
      (fun h => absurd h (by simp [hl])),
    by have := hM.chain; rw [hst] at this; exact this.2,
    dataOk_keep (by have := hR.top; omega) hM.data hF hlow, hM.syms, hB,
    C.sys_frame _ _ _ hM.sys hF, scr_frame hM.scr hF⟩

end Match

/-! ## The instruction at the running position -/

section Ctx
variable {D : Selector A}

/-- Everything known about the instruction at the running position of a program selected by
`Sel.select D`. -/
structure Ctx (D : Selector A) (P : Lin.Prog) (AP : Asm.Prog A) (σ : String → Option UInt64)
    (s : Lin.State) (m : MState A.isa.Regs) (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64)
    (ins : Lin.Instr) (b : List A.SInstr) : Prop where
  sel : SelFn D P s.fn fn f AP.data
  blk : f.blocks[s.pc]? = some b
  instr : ∃ d, D.instr P s.fn s.pc fn ins = .ok (b, d) ∧ ∀ x ∈ d, x ∈ AP.data
  code : SeqAt m.mem (f.refAddr σ a) (a + UInt64.ofNat (f.labelOff s.pc)) b
  wf : ins.Wf P s.fn fn.frame fn.code.length
  fwf : fn.Wf P s.fn
  mem : f ∈ AP.funs
  nblocks : f.blocks.length = fn.code.length

theorem ctx_of {asm : Asm.Assembler A} (hl : asm.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf)
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP σ lo N s m fn f a j) {ins : Lin.Instr} (hi : fn.code[s.pc]? = some ins) :
    ∃ b, Ctx D P AP σ s m fn f a ins b := by
  obtain ⟨_, _, _, hk, -⟩ := select_spec hsel
  obtain ⟨f', hf', hsf⟩ := hk s.fn fn hM.hfn
  rw [hM.hf] at hf'; cases hf'
  obtain ⟨d, hc, hd⟩ := hsf.code
  obtain ⟨hnb, hk'⟩ := selCode_spec fn.code 0 f.blocks d hc
  obtain ⟨b, d', hb, hsi, hd'⟩ := hk' s.pc ins hi
  have hmem : f ∈ AP.funs := List.mem_of_getElem? hM.hf
  obtain ⟨a', ha', _, hblk⟩ := fn_code hl hM.loaded hmem
  rw [hM.addr] at ha'; cases ha'
  exact ⟨b, ⟨hsf, hb, ⟨d', by simpa using hsi, fun x hx => hd x (hd' x hx)⟩,
    hblk s.pc b hb, (hwf.2 s.fn fn hM.hfn).2 ins (List.mem_of_getElem? hi), hwf.2 s.fn fn hM.hfn,
    hmem, hnb⟩⟩

/-- For any position `p` of a selected and loaded function `g`, the block that `select`
produced for it is in memory at its label. -/
theorem block_at {asm : Asm.Assembler A} (hl : asm.Laws) (hsel : select D P = .ok AP) {m : Memory}
    (hL : AP.Loaded σ m) {g p : Nat} {fa : Lin.Fn} {fc : Asm.Fn A} {addr : UInt64}
    (hfa : P.funs[g]? = some fa) (hfc : AP.funs[g]? = some fc) (hσ : σ fc.name = some addr)
    {ins : Lin.Instr} (hi : fa.code[p]? = some ins) :
    ∃ b d, fc.blocks[p]? = some b ∧ D.instr P g p fa ins = .ok (b, d) ∧
      SeqAt m (fc.refAddr σ addr) (addr + UInt64.ofNat (fc.labelOff p)) b ∧ SelFn D P g fa fc AP.data := by
  obtain ⟨_, _, _, hk, -⟩ := select_spec hsel
  obtain ⟨f', hf', hsf⟩ := hk g fa hfa
  rw [hfc] at hf'; cases hf'
  obtain ⟨d, hc, -⟩ := hsf.code
  obtain ⟨-, hk'⟩ := selCode_spec fa.code 0 fc.blocks d hc
  obtain ⟨b, d', hb, hsi, -⟩ := hk' p ins hi
  obtain ⟨a', ha', _, hblk⟩ := fn_code hl hL (List.mem_of_getElem? hfc)
  rw [hσ] at ha'; cases ha'
  exact ⟨b, d', hb, by simpa using hsi, hblk p b hb, hsf⟩

end Ctx

/-! ## Straight-line blocks -/

/-- A state that a block's code reached from a related state is matched when it has the same
`sp`, is at the next label, its locations hold the next Lin state's frame, and the words above
the frame and the data region are as required. The code changed memory only by stores and kept
the register invariant. -/
theorem sim_leg {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP σ lo N s m fn f a j) {b : List A.SInstr}
    (hblk : f.blocks[s.pc]? = some b) (hlt : s.pc < fn.code.length)
    (hsp : A.isa.sp m'.regs = A.isa.sp m.regs) (hF : Memory.Frame m.mem m'.mem)
    (hpc' : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A b))
    (hB : C.regOk σ m'.regs)
    (hw : m'.world = s'.world) (hh : s'.world.halted = false) (hfn : s'.fn = s.fn)
    (hst : s'.stack = s.stack) (hpc : s'.pc = s.pc + 1)
    (hS : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j fn.frame s'.frame)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.fw fn → word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hD : DataOk C P σ lo m'.mem s'.mem) (hra : C.lra fn = true → C.ra m'.regs = C.ra m.regs) :
    MatchAt C P AP σ lo N s' m' fn f a j := by
  refine matchAt_local hM hfn hst hw hh (hF.wxorx hM.wx) hF (region_frame hM.region hF)
    (by rw [hpc]; omega) ?_ (hsp.trans hM.sp) hS hsave hc hreg hD hB hra
  rw [hpc', hpc, labelOff_succ f hblk, UInt64.ofNat_add, UInt64.add_assoc]

/-- `sim_leg` for a block of straight-line code: the machine reaches the next label in a related
state and keeps `sp` throughout. -/
theorem sim_straight {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {abi : Abi A.isa}
    {ω : Oracle} {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP σ lo N s m fn f a j) {b : List A.SInstr}
    (hblk : f.blocks[s.pc]? = some b) (hlt : s.pc < fn.code.length)
    {is : List A.isa.Instr} {code : List UInt8}
    (hr : Asm.resolveAt A (f.refAddr σ a) (a + UInt64.ofNat (f.labelOff s.pc)) b = some is)
    (he : Asm.encodeAll A.isa is = some code)
    (hcode : m.mem.CodeAt (a + UInt64.ofNat (f.labelOff s.pc)) code)
    (hs : ∀ i ∈ is, StraightC C abi ω i) (hrun : runIs abi ω is m = some m')
    (hw : m'.world = s'.world) (hh : s'.world.halted = false) (hfn : s'.fn = s.fn)
    (hst : s'.stack = s.stack) (hpc : s'.pc = s.pc + 1)
    (hS : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j fn.frame s'.frame)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.fw fn → word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hD : DataOk C P σ lo m'.mem s'.mem) (c : Nat) :
    (M abi).run ω (m, c) is.length = some (m', c + is.length) ∧
      MatchAt C P AP σ lo N s' m' fn f a j ∧
      RunAll abi ω (fun x => A.isa.sp x.regs = A.isa.sp m.regs) (m, c) is.length := by
  obtain ⟨hrun', hF, -, hpc', hall⟩ :=
    run_straight (abi := abi) hil c hM.wx he (by rw [hM.rip]; exact hcode) (fun i h => (hs i h).1) hrun
  refine ⟨hrun', sim_leg hM hblk hlt (hall _ (Nat.le_refl _) _ hrun') hF ?_ (runIs_regOk hs hrun hM.regOk) hw hh hfn
    hst hpc hS hsave hc hreg hD (fun _ => runIs_ra hs hrun), hall⟩
  rw [hpc', hM.rip, (Asm.resolveAt_size hl _ _ _ _ hr he).1]

end Millipede.Sel
