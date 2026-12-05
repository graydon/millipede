module

public import Millipede.Target.SelSim
public import Millipede.Target.SelDriver
public import Millipede.RegAlloc.Live

@[expose] public section

/-!
# The frame relation

Every backend keeps each Lin activation in a frame of stack words. The running frame starts at
the word `j` that the stack pointer names and holds the function's save words and slots from `j`
up to the word `Conv.off` gives, then its data block, in `Conv.fw` words in all. The return
address of the suspended caller is in a word above them, and the caller's frame starts further up
by a number of words that depends on the backend and the function. A `Conv` records these numbers
for a caller and for the bottom activation, `main`, together with the offset of the return
address after a call block's label, the stack-depth offset `dtop` and alignment invariants. On
x64, `call` pushes the return address above the callee's words, so the caller's frame starts one
word above them. The stack bound charges each activation at least its words, so the depth of the
machine stack is within the bound.

The bottom activation is `main`, entered at the program's start, or a function that a caller
outside the program entered by the platform's call. In the second case the bottom activation's
return-address word is the last word of the stack region and holds the outside caller's return
address, and the caller's preserved registers are recoverable from the bottom activation's save
words and registers as a suspended activation's are.

Location `x < k` of the running activation is a machine register, location `x < k + c` a
caller-saved register, and every other location is its slot, frame word `x - slotB`. A call to a
function saves the caller's registers that it names in the callee's save words, where the save
word of location `x` is frame word `saveB fn + x` of the callee, and the callee's return restores
them. With the default bases the save words are a frame's first words and the slots lie above
them. The x64 convention puts the slots first, from the stack pointer up, and the save words above
them, so that a caller's lowest frame words are its own slots. The frame relation carries a register
view down the stack. The running activation's view is the machine's registers, and a suspended
activation's is the save words of the nearest deeper activation large enough, or else the
registers.

This module defines the convention `Conv` and the parts of the frame relation of one activation:
`LocsOk` for its locations, `callerView` for the view it leaves its caller, `RetOk` and `retVal`
for its return address and `BotOk` for the bottom activation. The
relation over the whole stack, `FramesB`, and the relation `MatchAt` of a Lin state to a machine
state are in Millipede/Target/SelBlocks.lean.

## Theorem map
- `locsOk_view` and `locsOk_congr` keep `LocsOk` under an equal view or equal words, and
  `retVal_congr`, `retVal_mem` and `BotOk.congr` do the same for the return address and the bottom.
- `BotOk.le` and `BotOk.depth` bound the bottom frame's words, and `BotOk.update` keeps `BotOk`
  after a step that changes the running locations but no save word.
- `Conv.slot_lt` places a slot below the data block, and `Conv.fw_lt_next` starts the caller's
  frame above the words of a function that stores its return address.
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

end Sel

namespace Sel

open Flat (Operand)

/-- The caller of the bottom activation of the machine stack (data). It is either the start of the
program, which enters `main`, or a caller outside the program, which entered function `root` by
the platform's call with return address `ra` and with the value `regs x` in the register of each
preserved location `x`, which the program must give back when it returns. -/
inductive Bottom where
  | main
  | ext (root : Nat) (ra : UInt64) (regs : Nat → UInt64)

/-- A backend's frame convention, which says where each activation's frame, return address and
register locations are. -/
structure Conv (A : Asm.Arch) where
  /-- The frame model of the stack bound. -/
  frameModel : FrameModel
  /-- The bytes from the label of a call block to its return address, for the call
  `call g args d` at position `pc` of function `i` of the program. It depends on the position
  because a call block saves only the registers live after the call. -/
  retOff : Lin.Prog → Nat → Nat → Nat → List Operand → Nat → Nat
  /-- The bytes of the transfer instruction that ends a call block, so a call block's transfer
  lies at its return address less this length. -/
  xferLen : Nat := 0
  /-- The bytes the stack bound charges for the bottom activation beyond its words. -/
  dtop : Nat
  /-- Extra invariants of the running function's address, the stack region's base and the frame word. -/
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
  /-- An invariant of the registers in every related state, given the symbol map. -/
  regOk : (String → Option UInt64) → A.isa.Regs → Prop := fun _ _ => True
  /-- The data block's first word in an activation of a function, counted from the activation's
  first word. The save words and slots lie below it and the block's words from it on. -/
  off : Lin.Fn → Nat := fun fn => frameW k c fn.frame
  /-- The stack words of an activation of a function, counted from the activation's first word:
  the save words of its preserved locations, the words of its slots and its data block. -/
  fw : Lin.Fn → Nat := fun fn => frameW k c fn.frame + fn.dataW
  /-- The location whose slot is an activation's first word: slot `x ≥ k + c` is frame word
  `x - slotB`. With the default `c` the slots lie above the save words, and with `k + c` they
  start at the frame's first word, below the save words. -/
  slotB : Nat := c
  slotB_le : slotB ≤ k + c := by omega
  c_le_slotB : c ≤ slotB := by omega
  /-- The frame word of the save word of preserved location `0` in an activation of a function:
  the save word of location `x` is frame word `saveB fn + x`. -/
  saveB : Lin.Fn → Nat := fun _ => 0
  /-- A save word and a slot's word of one activation are different words. -/
  save_ne_slot : ∀ fn x y, x < min k fn.frame → k + c ≤ y → y < fn.frame →
      saveB fn + x ≠ y - slotB := by
    intro _ _ _ _ _ _; (try dsimp only); omega
  /-- A slot's word lies below the data block. -/
  fw_slot : ∀ fn x, x < fn.frame → k + c ≤ x → x - slotB < off fn := by
    intro _ _ hx hk; exact Millipede.Sel.slot_lt_frameW hx hk
  /-- The data block's words lie within the frame's words. -/
  off_data : ∀ fn : Lin.Fn, off fn + fn.dataW ≤ fw fn := by intro _; exact Nat.le_refl _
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
  /-- The bytes the stack bound charges for an activation, its frame and its data block, cover its
  words. -/
  next_le : ∀ fn, 8 * next fn ≤ frameModel.frame fn.frame + 8 * fn.dataW
  /-- The same for the bottom activation, with the words above it. -/
  last_le : ∀ fn, 8 * last fn + dtop ≤ frameModel.frame fn.frame + 8 * fn.dataW
  /-- An invariant of memory that system calls rely on given the symbol map, such as library code
  at a fixed address and a table of its addresses after the image. It speaks only of permissions
  and of bytes that are not writable, so stores keep it. -/
  sys : (String → Option UInt64) → Memory → Prop := fun _ _ => True
  sys_frame : ∀ symTab m m', sys symTab m → Memory.Frame m m' → sys symTab m' := by intros; trivial
  /-- The bytes that a system call made with stack pointer `sp` may write besides those the call
  itself writes, given the symbol map and the base `lo` of the stack region, such as the region
  where a routine saves registers. -/
  scr : (String → Option UInt64) → Nat → UInt64 → UInt64 → Prop := fun _ _ _ _ => False
  /-- The bytes below a frame that system-call code may use for its own stack, which the stack
  bound adds to the bound of the frames. -/
  win : Nat := 0
  /-- The oracles for which the system-call code reports a call as the Linux model does. -/
  oracleOk : Oracle → Prop := fun _ => True
  /-- Whether a call to function `g` of program `P` keeps the caller's register location `x` in
  its save word in `g`'s frame. A register location the call does not keep there stays in its
  register across the call. -/
  saves : Lin.Prog → Nat → Nat → Bool := fun P g x => decide (x < min k (calleeFrame P g))
  saves_lt : ∀ P g x, saves P g x = true → x < min k (calleeFrame P g) := by
    intro _ _ _ h; exact of_decide_eq_true h
  /-- A save word lies below the callee's data block. -/
  save_lt : ∀ P g x, saves P g x = true → saveB (calleeFn P g) + x < off (calleeFn P g)
  /-- What the bottom activation of function `fn` at word `j` keeps for an outside caller whose
  kept registers are `regs`, in the words from the end of its frame to its caller, given the base
  `lo` of the stack region: on x64, the caller's frame pointer in the word above the frame. -/
  botKeep : Nat → Memory → Nat → Lin.Fn → (Nat → UInt64) → Prop := fun _ _ _ _ _ => True
  /-- `botKeep` reads only the words from the end of the frame to the caller. -/
  botKeep_congr : ∀ lo m m' j fn regs, (∀ i, j + fw fn ≤ i → i < j + next fn →
      word m' lo i = word m lo i) → botKeep lo m j fn regs → botKeep lo m' j fn regs := by
    intros; trivial
  /-- What the return tail of an activation of function `fn` at word `j` restores from memory `m`
  into the registers it returns with: on x64, `rbp` from the word above the frame. -/
  tailOut : Nat → Memory → Nat → Lin.Fn → A.isa.Regs → Prop := fun _ _ _ _ _ => True
  /-- The caller of the bottom activation. -/
  bot : Bottom := .main
  /-- The live sets the selector reads. -/
  live : RegAlloc.LiveFn := .of

/-- The function of the bottom activation: `main`, or the function an outside caller entered. -/
def Conv.root {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) : Nat :=
  match C.bot with
  | .main => P.main
  | .ext g _ _ => g

/-- The stack bytes the bound allows below the top of the stack region: the need of the bottom
activation's function. With `main` at the bottom it is the program's stack bound. -/
def Conv.need {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) : Nat :=
  (Lin.needs C.frameModel P.funs).getD (C.root P) 0

/-- The bytes the stack bound charges for the bottom activation beyond its words: `dtop` for
`main`, and nothing for a function entered from outside, whose return address is its last word. -/
def Conv.botTop {A : Asm.Arch} (C : Conv A) : Nat :=
  match C.bot with
  | .main => C.dtop
  | .ext _ _ _ => 0

theorem Conv.need_main {A : Asm.Arch} {C : Conv A} (h : C.bot = .main) (P : Lin.Prog) :
    C.need P = P.stackBytes C.frameModel := by
  simp [Conv.need, Conv.root, h, Lin.Prog.stackBytes]

/-! ## States equal up to dead locations -/

/-- The self-simulation of a program up to the locations dead under the convention's live sets. -/
abbrev Conv.flex {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) : RegAlloc.Flex P :=
  RegAlloc.Live.flex P C.live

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

/-- An instruction that falls through, keeps the stack pointer, the register invariant
`C.regOk` and the return-address register. -/
def StraightC {A : Asm.Arch} (C : Conv A) (abi : Abi A.isa) (oracle : Oracle) (i : A.isa.Instr) : Prop :=
  Straight abi oracle i ∧ (∀ symTab (s s' : MState A.isa.Regs), A.isa.exec (abi.trap oracle) i (ilen i) s = some s' →
    C.regOk symTab s.regs → C.regOk symTab s'.regs) ∧
  ∀ s s' : MState A.isa.Regs, A.isa.exec (abi.trap oracle) i (ilen i) s = some s' → C.ra s'.regs = C.ra s.regs

/-- Straight-line code of such instructions keeps `C.regOk`. -/
theorem runIs_regOk {A : Asm.Arch} {C : Conv A} {abi : Abi A.isa} {oracle : Oracle} {symTab : String → Option UInt64} :
    ∀ {is : List A.isa.Instr} {s s' : MState A.isa.Regs}, (∀ i ∈ is, StraightC C abi oracle i) →
      runIs abi oracle is s = some s' → C.regOk symTab s.regs → C.regOk symTab s'.regs
  | [], _, _, _, h, hB => by cases h; exact hB
  | i :: is, s, s', hs, h, hB => by
    simp only [runIs] at h
    split at h
    · cases h
    · cases hx : A.isa.exec (abi.trap oracle) i (ilen i) s with
      | none => rw [hx] at h; cases h
      | some s₁ =>
        rw [hx, Option.bind_some] at h
        exact runIs_regOk (fun j hj => hs j (List.mem_cons_of_mem _ hj)) h
          ((hs i List.mem_cons_self).2.1 symTab s s₁ hx hB)

/-- Straight-line code of such instructions keeps the return-address register. -/
theorem runIs_ra {A : Asm.Arch} {C : Conv A} {abi : Abi A.isa} {oracle : Oracle} :
    ∀ {is : List A.isa.Instr} {s s' : MState A.isa.Regs}, (∀ i ∈ is, StraightC C abi oracle i) →
      runIs abi oracle is s = some s' → C.ra s'.regs = C.ra s.regs
  | [], _, _, _, h => by cases h; rfl
  | i :: is, s, s', hs, h => by
    simp only [runIs] at h
    split at h
    · cases h
    · cases hx : A.isa.exec (abi.trap oracle) i (ilen i) s with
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
variable {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A) (symTab : String → Option UInt64)
  (lo N : Nat)

/-- Slots `0 … F-1` of a frame are the stack words `j, j+1, …`. -/
def SlotsOk (m : Memory) (j F : Nat) (fr : Flat.Frame) : Prop :=
  ∀ x, x < F → word m lo (j + x) = fr x

/-- `v` is the return address of the call to `g` that suspended activation `a`, which is
`retOff` bytes after the label of its call block. -/
def RetOk (a : Lin.Act) (g : Nat) (v : UInt64) : Prop :=
  ∃ (fa : Lin.Fn) (args : List Operand) (f : Asm.Fn A) (addr : UInt64),
    P.funs[a.fn]? = some fa ∧ 0 < a.pc ∧ fa.code[a.pc - 1]? = some (.call g args a.dst) ∧
    AP.funs[a.fn]? = some f ∧ symTab f.name = some addr ∧
    v = addr + UInt64.ofNat (f.labelOff (a.pc - 1) + C.retOff P a.fn (a.pc - 1) g args a.dst)

/-- The return address of an activation of function `g` at word `j`: the return-address register's
value `r` when `g` keeps it there, and word `j + raW` otherwise. -/
def retVal (m : Memory) (g j : Nat) (r : UInt64) : UInt64 :=
  if C.lra (calleeFn P g) then r else word m lo (j + C.raW (calleeFn P g))

/-- Locations `0 … F-1` of a frame at word `j` hold `fr`, with location `x < k + c` read in the
register view `rv` and every other location in its stack word `j + x - sb`. -/
def LocsOk (k c sb : Nat) (rv : RegView) (m : Memory) (j F : Nat) (fr : Flat.Frame) : Prop :=
  ∀ x, x < F → (if x < k + c then rv x else word m lo (j + x - sb)) = fr x

/-- The register view of the caller of an activation whose save words start at word `j` and
whose view is `rv`. The registers `x` that the call saved, those `sv` names, are read from the
callee's save words `j + x`. -/
def callerView (sv : Nat → Bool) (m : Memory) (j : Nat) (rv : RegView) : RegView :=
  fun x => if sv x then word m lo (j + x) else rv x

/-- The bottom activation, of function `g` with its frame at word `j`, view `rv` and
return-address register `r`, meets its caller. Under `main` its words end at word `N`. Under an
outside caller its return-address word is the last word below `N` and holds the caller's return
address, the caller's preserved registers are in the view that the caller would see, as for a
suspended activation, and the words above the frame keep what `botKeep` says. -/
def BotOk (m : Memory) (g j : Nat) (rv : RegView) (r : UInt64) : Prop :=
  match C.bot with
  | .main => j + C.last (calleeFn P g) = N
  | .ext _ ra regs => j + C.next (calleeFn P g) = N ∧ C.lra (calleeFn P g) = false ∧
      retVal C P lo m g j r = ra ∧
      (∀ x, x < C.k → callerView lo (C.saves P g) m (j + C.saveB (calleeFn P g)) rv x = regs x) ∧
      C.botKeep lo m j (calleeFn P g) regs

end Rel

variable {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat}

theorem calleeFrame_eq {g : Nat} {fn : Lin.Fn} (h : P.funs[g]? = some fn) : calleeFrame P g = fn.frame := by
  simp [calleeFrame, h]

/-- Stores keep which bytes are writable. -/
theorem writable_frame {m m' : Memory} (h : Memory.Frame m m') (a : UInt64) :
    m'.writable a = m.writable a := by
  simp [Memory.writable, Memory.permAt, Memory.page, h.1, h.2.1]

/-- The bytes a system call may write besides its own stay where they were across stores. -/
theorem scr_frame {m m' : Memory}
    (h : ∀ i y, C.scr symTab lo (wa lo i) y → y.toNat < lo + 8 * i ∧
      m.writable y = true) (hF : Memory.Frame m m') :
    ∀ i y, C.scr symTab lo (wa lo i) y → y.toNat < lo + 8 * i ∧
      m'.writable y = true := fun i y hy =>
  ⟨(h i y hy).1, (writable_frame hF y).trans (h i y hy).2⟩

/-- `LocsOk` depends on the view only below `k + c`. -/
theorem locsOk_view {k c sb : Nat} {rv rv' : RegView} {m : Memory} {j F : Nat} {fr : Flat.Frame}
    (hv : ∀ x, x < k + c → rv' x = rv x) (h : LocsOk lo k c sb rv m j F fr) :
    LocsOk lo k c sb rv' m j F fr := by
  intro x hx
  have := h x hx
  by_cases hxk : x < k + c <;> simp only [hxk, ite_true, ite_false] at this ⊢
  · rw [hv x hxk]; exact this
  · exact this

/-- `LocsOk` depends on memory only through the words of the slot locations. -/
theorem locsOk_congr {k c sb : Nat} {rv : RegView} {m m' : Memory} {j F : Nat} {fr : Flat.Frame}
    (hc : ∀ x, x < F → k + c ≤ x → word m' lo (j + x - sb) = word m lo (j + x - sb))
    (h : LocsOk lo k c sb rv m j F fr) : LocsOk lo k c sb rv m' j F fr := by
  intro x hx
  have := h x hx
  by_cases hxk : x < k + c <;> simp only [hxk, ite_true, ite_false] at this ⊢
  · exact this
  · rw [hc x hx (by omega)]; exact this

/-- The function of a suspended activation makes a call, so it stores its return address. -/
theorem RetOk.lra {a : Lin.Act} {g : Nat} {v : UInt64} (h : RetOk C P AP symTab a g v) :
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
    8 * N + C.botTop ≤ 8 * j + P.frameBytes C.frameModel g := by
  unfold BotOk at h; unfold Conv.botTop
  simp only [Lin.Prog.frameBytes, hg, calleeFn_eq hg] at h ⊢
  cases hb : C.bot <;> simp only [hb] at h ⊢
  · have := C.last_le fn; omega
  · have := C.next_le fn; omega


/-- `BotOk` depends on memory only through the words of the bottom activation, and on the view
only through the locations that the bottom function does not save. -/
theorem BotOk.update {m m' : Memory} {g j : Nat} {rv rv' : RegView} {r r' : UInt64}
    (h : BotOk C P lo N m g j rv r)
    (hsave : ∀ x, x < min C.k (calleeFrame P g) → C.saveB (calleeFn P g) + x < C.off (calleeFn P g) →
      word m' lo (j + C.saveB (calleeFn P g) + x) = word m lo (j + C.saveB (calleeFn P g) + x))
    (hc : ∀ i, j + C.fw (calleeFn P g) ≤ i → i < N → word m' lo i = word m lo i)
    (hreg : ∀ x, x < C.k → C.saves P g x = false → rv' x = rv x)
    (hr : C.lra (calleeFn P g) = true → r' = r) :
    BotOk C P lo N m' g j rv' r' := by
  unfold BotOk at h ⊢; split at h
  · exact h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, h2, ?_, fun x hx => ?_, C.botKeep_congr _ _ _ _ _ _ (fun i hi hi' => hc i hi (by omega)) h5⟩
    · rw [retVal_mem hr, retVal_congr (fun i hi hi' => hc i hi (by omega))]; exact h3
    · rw [← h4 x hx]; simp only [callerView]
      cases hs : C.saves P g x
      · simp only [Bool.false_eq_true, ite_false]; exact hreg x hx hs
      · simp only [ite_true]; rw [hsave x (C.saves_lt _ _ _ hs) (C.save_lt _ _ _ hs)]

theorem BotOk.congr {m m' : Memory} {g j : Nat} {rv : RegView} {r : UInt64}
    (h : BotOk C P lo N m g j rv r) (hc : ∀ i, j ≤ i → i < N → word m' lo i = word m lo i) :
    BotOk C P lo N m' g j rv r :=
  h.update (fun x _ hx => hc _ (by omega) (by have := h.le; have := C.off_data (calleeFn P g); omega))
    (fun i hi hi' => hc i (by omega) hi') (fun _ _ _ => rfl) (fun _ => rfl)

/-- A slot's word lies at or above the activation's first word and below its data block. -/
theorem Conv.slot_word (C : Conv A) (fn : Lin.Fn) (x : Nat) (hx : x < fn.frame)
    (hk : C.k + C.c ≤ x) : x - C.slotB < C.off fn ∧ C.slotB ≤ x :=
  ⟨C.fw_slot fn x hx hk, Nat.le_trans C.slotB_le hk⟩

/-- A slot's word lies below the data block of its activation. -/
theorem Conv.slot_lt (C : Conv A) {P : Lin.Prog} {g x : Nat} (hx : x < calleeFrame P g)
    (hk : C.k + C.c ≤ x) : x - C.slotB < C.off (calleeFn P g) :=
  C.fw_slot _ _ (calleeFrame_eq_fn P g ▸ hx) hk

/-- The suspended caller's frame after a call that keeps location `x` in its save word, which
`sv` names, only when `keep x`. With the callee's save words from word `j'` on, an unsaved
location reads its save word `j' + x`, which the call did not write. -/
def savedFrame (lo : Nat) (sv keep : Nat → Bool) (mem : Memory) (j' : Nat) (fr : Flat.Frame) :
    Flat.Frame :=
  fun x => if sv x = true ∧ keep x = false then word mem lo (j' + x) else fr x

end Millipede.Sel
