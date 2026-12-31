module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's prologue head and epilogue

`enter_runs` and `leave_runs` prove the fields of `SelTarget.Patterns` for `enter` and `leave`
using the shared `spRun_plain`, `SpRun.seqWiden`, and `loadAt_writes` combinators from
`SelOkPieces`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some loadAt_congr loadAt_stored_same8)
open Millipede.Backend.SelTarget (Writes)

/-! ## Stack-pointer adjustments and push/pop steps -/

/-- `rsp` holding a number between the bounds lies in `SpIn`. -/
public theorem spIn_ofNat {low high n : Nat} {state : MachState}
    (held : state.regs .rsp = some (BitVec.ofNat 64 n)) (fits : n < 2 ^ 64) (lo : low ≤ n)
    (hi : n ≤ high) : target.SpIn low high state :=
  ⟨_, held, by
    simp only [target, BitVec.toNat_ofNat]
    omega, by
    simp only [target, BitVec.toNat_ofNat]
    omega⟩

/-- The word a return finds is the one at `rsp`. -/
private theorem load_rsp {state : MachState} {a : Nat}
    (held : state.regs .rsp = some (BitVec.ofNat 64 a)) (fits : a < 2 ^ 64) :
    state.load 8 (Sel.slotMem 0) = (state.loadAt 8 a).bind id := by
  simp [MachState.load, MachState.addr, Sel.slotMem, held, Nat.mod_eq_of_lt fits]
  rfl

/-- Preconditions for `adjust_run` adjusting `rsp` from `a` to `b` by `bytes` with `op`. This is
proof-only evidence. -/
private structure AdjustReady (op : AluOp) (bytes a b : Nat) (state : MachState) : Prop where
  /-- `rsp` currently holds `a` -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 a)
  /-- `a` fits in 64 bits -/
  aLt : a < 2 ^ 64
  /-- `b` fits in 64 bits -/
  bLt : b < 2 ^ 64
  /-- zero adjustment leaves `rsp` unchanged -/
  zeroEq : bytes = 0 → a = b
  /-- `op.eval` on `a` and `bytes` produces `b` -/
  evalEq : (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).value = some (BitVec.ofNat 64 b)

/-- Adding or subtracting `bytes` on `rsp` runs as an `SpRun` within `[min a b, max a b]` and
writes only `rsp`. -/
private theorem adjust_run {op : AluOp} {bytes a b : Nat} {state : MachState}
    (ready : AdjustReady op bytes a b state) :
    ∃ final : MachState,
      SpRun target (if bytes = 0 then [] else [.aluRI op .rsp bytes]) ⟨min a b, max a b, [.rsp], []⟩
          state final ∧
        final.regs .rsp = some (BitVec.ofNat 64 b) := by
  by_cases h0 : bytes = 0
  · simp only [h0, ↓reduceIte]
    exact
      ⟨state,
        (SpRun.refl
              (spIn_ofNat ready.rsp ready.aLt (Nat.min_le_left ..) (Nat.le_max_left ..))).weaken
          ⟨Nat.le_refl _, Nat.le_refl _, by simp, by simp⟩,
        by rw [ready.rsp, ready.zeroEq h0]⟩
  · simp only [h0, ↓reduceIte]
    let final : MachState :=
      { state.setReg .rsp (BitVec.ofNat 64 b) with
        flags := (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).flags, rip := state.rip }
    have hsp : final.regs .rsp = some (BitVec.ofNat 64 b) := by simp [final, MachState.setReg]
    exact
      ⟨final,
        spRun_plain
          ⟨rfl, by simp [execPlain, ready.rsp, ready.evalEq, final],
            spIn_ofNat ready.rsp ready.aLt (Nat.min_le_left ..) (Nat.le_max_left ..),
            spIn_ofNat hsp ready.bLt (Nat.min_le_right ..) (Nat.le_max_right ..),
            writes_ripFlags (writes_setReg _ _ _) _ _⟩,
        hsp⟩

/-- Machine state reached after executing one `push` storing `val` at `top - 8 * (start + 1)`. -/
private abbrev pushNext (top start : Nat) (val : BitVec 64) (state : MachState) : MachState :=
  {
    stored (state.setReg .rsp (BitVec.ofNat 64 (top - 8 * (start + 1)))) 8 (top - 8 * (start + 1))
      val with
    rip := state.rip }

/-- Preconditions for stepping a single `push r` at offset `start` below `top`. This is proof-only
evidence. -/
private structure PushStepReady (top start : Nat) (r : Reg) (val : BitVec 64) (state : MachState) :
    Prop where
  /-- `rsp` sits at `top - 8 * start` -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- `r` holds `val` -/
  held : state.regs r = some val
  /-- the new stack word fits below `top` -/
  room : 8 * (start + 1) ≤ top
  /-- `top` fits in 64 bits -/
  topLt : top < 2 ^ 64
  /-- the new stack word is writable -/
  writable : state.mem.writable (top - 8 * (start + 1)) 8 = true

/-- Executing a single `push r` lowers `rsp` by 8 bytes, writes `val` to the new stack word, and
produces an `SpRun` over `[top - 8 * (start + 1), top - 8 * start]`. -/
private theorem push_step_run {top start : Nat} {r : Reg} {val : BitVec 64} {state : MachState}
    (ready : PushStepReady top start r val state) :
    SpRun target [.push r] ⟨top - 8 * (start + 1), top - 8 * start, [.rsp], [top - 8 * (start + 1)]⟩
      state (pushNext top start val state) := by
  have hroom := ready.room
  have hlt := ready.topLt
  have hsp :
    (pushNext top start val state).regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1))) := by
    simp [stored, MachState.setReg, MachState.markBytes]
  have sub : BitVec.ofNat 64 (top - 8 * start) - 8 = BitVec.ofNat 64 (top - 8 * (start + 1)) :=
    BitVec.eq_of_toNat_eq
      (by
        simp [BitVec.toNat_sub]
        omega)
  exact
    spRun_plain
      ⟨rfl, by
        simp only [pushNext, execPlain, MachState.pushOpt, ready.rsp, ready.held, sub,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64)]
        rw [storeAt_some val (by simpa [MachState.setReg] using ready.writable)]
        rfl,
        spIn_ofNat ready.rsp (by omega)
          (by
            dsimp only
            omega)
          (Nat.le_refl _),
        spIn_ofNat hsp (by omega) (Nat.le_refl _)
          (by
            dsimp only
            omega),
        writes_ripFlags (writes_setReg _ _ _ |>.trans (writes_stored _ _ _)) _ state.flags⟩

/-- Machine state reached after executing one `pop r` loading `val` from
`top - 8 * (start + 1)`. -/
private abbrev popNext (top start : Nat) (r : Reg) (val : BitVec 64) (mid : MachState) :
    MachState :=
  { (mid.setReg .rsp (BitVec.ofNat 64 (top - 8 * start))).setReg r val with rip := mid.rip }

/-- Preconditions for stepping a single `pop r` at offset `start` below `top`. This is proof-only
evidence. -/
private structure PopStepReady (top start : Nat) (r : Reg) (val : BitVec 64) (mid : MachState) :
    Prop where
  /-- `rsp` sits at `top - 8 * (start + 1)` -/
  rsp : mid.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1)))
  /-- the word at `rsp` holds `val` -/
  loaded : mid.loadAt 8 (top - 8 * (start + 1)) = some (some val)
  /-- destination register `r` is not `rsp` -/
  notRsp : r ≠ .rsp
  /-- the popped word fits below `top` -/
  room : 8 * (start + 1) ≤ top
  /-- `top` fits in 64 bits -/
  topLt : top < 2 ^ 64

/-- Executing a single `pop r` raises `rsp` by 8 bytes, loads `val` into `r`, and produces an
`SpRun` over `[top - 8 * (start + 1), top - 8 * start]`. -/
private theorem pop_step_run {top start : Nat} {r : Reg} {val : BitVec 64} {mid : MachState}
    (ready : PopStepReady top start r val mid) :
    SpRun target [.pop r] ⟨top - 8 * (start + 1), top - 8 * start, [.rsp, r], []⟩ mid
      (popNext top start r val mid) := by
  have hroom := ready.room
  have hlt := ready.topLt
  have add : BitVec.ofNat 64 (top - 8 * (start + 1)) + 8 = BitVec.ofNat 64 (top - 8 * start) :=
    BitVec.eq_of_toNat_eq
      (by
        simp [BitVec.toNat_add]
        omega)
  have hsp :
    (popNext top start r val mid).regs .rsp = some (BitVec.ofNat 64 (top - 8 * start)) := by
    simp [MachState.setReg, Ne.symm ready.notRsp]
  exact
    spRun_plain
      ⟨rfl, by
        simp only [popNext, execPlain, MachState.pop, ready.rsp, ready.loaded, add,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64), MachState.setRegOpt,
          MachState.setReg],
        spIn_ofNat ready.rsp (by omega) (Nat.le_refl _)
          (by
            dsimp only
            omega),
        spIn_ofNat hsp (by omega)
          (by
            dsimp only
            omega)
          (Nat.le_refl _),
        writes_ripFlags (writes_setReg mid .rsp _ |>.trans (writes_setReg _ r val)) mid.rip
          mid.flags⟩

/-- A state ready for pushes of `regs` holding `value`. This is proof-only evidence. -/
private structure PushReady (top start : Nat) (regs : List Reg) (value : Reg → BitVec 64)
    (state : MachState) : Prop where
  /-- `rsp` is at `top - 8 * start` -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- each register is not `rsp` and holds its value -/
  held : ∀ r ∈ regs, r ≠ .rsp ∧ state.regs r = some (value r)
  /-- the words fit below `top`, which is an address -/
  room : 8 * (start + regs.length) ≤ top ∧ top < 2 ^ 64
  /-- the words' bytes are writable -/
  writable : state.mem.writable (top - 8 * (start + regs.length)) (8 * regs.length) = true
  /-- no byte is undefined -/
  defined : ∀ a, state.undef a = false

/-- A state ready for pops of `regs.reverse`. This is proof-only evidence. -/
private structure PopReady (top start : Nat) (regs : List Reg) (value : Reg → BitVec 64)
    (state : MachState) : Prop where
  /-- `rsp` is at the last pushed word -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + regs.length)))
  /-- no register is `rsp` -/
  notRsp : ∀ r ∈ regs, r ≠ .rsp
  /-- the words fit below `top`, which is an address -/
  room : 8 * (start + regs.length) ≤ top ∧ top < 2 ^ 64
  /-- the word of the register pushed `i`-th is at its place -/
  loads :
    ∀ i (h : i < regs.length),
      state.loadAt 8 (top - 8 * (start + i + 1)) = some (some (value regs[i]))
  /-- no byte is undefined -/
  defined : ∀ a, state.undef a = false

/-- Pushes execute as an `SpRun` writing only `rsp` and the pushed words, and leave the state
ready for the pops that undo them. -/
private theorem pushes_run {top start : Nat} {value : Reg → BitVec 64} {regs : List Reg}
    {state : MachState} (ready : PushReady top start regs value state) :
    ∃ final : MachState,
      SpRun target (regs.map .push)
          ⟨top - 8 * (start + regs.length), top - 8 * start, [.rsp],
            (List.range' (start + 1) regs.length).map (top - 8 * ·)⟩
          state final ∧
        PopReady top start regs value final := by
  induction regs generalizing start state with
  | nil =>
    exact
      ⟨state,
        (SpRun.refl
              (spIn_ofNat ready.rsp (Nat.lt_of_le_of_lt (Nat.sub_le ..) ready.room.2) (by simp)
                (Nat.le_refl _))).weaken
          ⟨Nat.le_refl _, Nat.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        ⟨by simpa using ready.rsp, (fun _ hm => nomatch hm), ready.room, (fun _ hi => nomatch hi),
          ready.defined⟩⟩
  | cons r rest ih =>
    have hlen : (r :: rest).length = rest.length + 1 := rfl
    have hr : 8 * (start + (rest.length + 1)) ≤ top ∧ top < 2 ^ 64 := ready.room
    have hwr :
      state.mem.writable (top - 8 * (start + (rest.length + 1))) (8 * (rest.length + 1)) = true :=
      ready.writable
    have hwr1 : state.mem.writable (top - 8 * (start + 1)) 8 = true :=
      SelTarget.writable_sub hwr (by omega) (by omega)
    have r1 :=
      push_step_run (top := top) (start := start) (r := r) (val := value r)
        ⟨ready.rsp, (ready.held r (by simp)).2, by omega, hr.2, hwr1⟩
    obtain ⟨final, rTail, pTail⟩ :=
      ih (start := start + 1)
        ⟨by simp [MachState.setReg], fun r' hr' =>
          ⟨(ready.held r' (by simp [hr'])).1,
            (r1.writes.regs r' fun hm =>
                  (ready.held r' (by simp [hr'])).1 (List.mem_singleton.mp hm)).trans
              (ready.held r' (by simp [hr'])).2⟩,
          ⟨by omega, hr.2⟩,
          (SelTarget.access_of_regions r1.writes.regions _ _).2.trans
            (SelTarget.writable_sub hwr (by omega) (by omega)),
          r1.writes.defined ready.defined⟩
    refine
      ⟨final,
        SpRun.seqWiden r1 rTail
          ⟨by
            dsimp only [SpFrame.join]
            omega, by
            dsimp only [SpFrame.join]
            omega, fun _ hx => (List.mem_append.mp hx).elim id id, fun _ hw =>
            (List.mem_append.mp hw).elim
              (fun h1 => List.mem_cons.mpr (.inl (List.mem_singleton.mp h1)))
              (fun h2 => List.mem_cons_of_mem _ (by simpa [List.range'_succ] using h2))⟩,
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using pTail.rsp, fun r' hr' =>
          (ready.held r' hr').1, ready.room, fun i hi => ?_, pTail.defined⟩⟩
    cases i with
    | zero =>
      rw [loadAt_writes rTail.writes
          ⟨r1.writes.defined ready.defined, fun w hw => by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
            simp at hj
            omega⟩]
      exact loadAt_stored_same8 _ _ hwr1
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using pTail.loads i (by simpa using hi)

/-- Pops execute as an `SpRun`, raising `rsp` and restoring `regs.reverse` back into the
registers. -/
private theorem pops_run {top start : Nat} {value : Reg → BitVec 64} {regs : List Reg}
    {state : MachState} (ready : PopReady top start regs value state) :
    ∃ final : MachState,
      SpRun target (regs.reverse.map .pop)
          ⟨top - 8 * (start + regs.length), top - 8 * start, Reg.rsp :: regs, []⟩ state final ∧
        ∀ r ∈ Reg.rsp :: regs,
          final.regs r =
            some (if r = .rsp then BitVec.ofNat 64 (top - 8 * start) else value r) := by
  induction regs generalizing start state with
  | nil =>
    exact
      ⟨state,
        (SpRun.refl
              (spIn_ofNat (by simpa using ready.rsp)
                (Nat.lt_of_le_of_lt (Nat.sub_le ..) ready.room.2) (by simp) (Nat.le_refl _))).weaken
          ⟨Nat.le_refl _, Nat.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        simpa using ready.rsp⟩
  | cons r rest ih =>
    have hlen : (r :: rest).length = rest.length + 1 := rfl
    have hr : 8 * (start + (rest.length + 1)) ≤ top ∧ top < 2 ^ 64 := ready.room
    obtain ⟨mid, rRest, pRest⟩ :=
      ih (start := start + 1)
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using ready.rsp, fun r' hr' =>
          ready.notRsp r' (List.mem_cons_of_mem _ hr'), ⟨by omega, hr.2⟩, fun i hi => by
          rw [show start + 1 + i + 1 = start + (i + 1) + 1 by omega]
          exact ready.loads (i + 1) (by simpa using hi), ready.defined⟩
    have rLast :=
      pop_step_run (top := top) (start := start) (r := r) (val := value r)
        ⟨by simpa using pRest .rsp (by simp),
          (loadAt_writes rRest.writes ⟨ready.defined, fun _ hw => nomatch hw⟩).trans
            (ready.loads 0 (by simp)),
          ready.notRsp r (by simp), by omega, hr.2⟩
    refine ⟨popNext top start r (value r) mid, ?_, fun r' hr' => ?_⟩
    · rw [show
          ((r :: rest).reverse.map .pop : List target.Instr) = rest.reverse.map .pop ++ [.pop r]
          by
          change ((r :: rest).reverse.map .pop : List Instr) = rest.reverse.map .pop ++ [.pop r]
          simp]
      exact
        SpRun.seqWiden rRest rLast
          ⟨by
            dsimp only [SpFrame.join]
            omega, by
            dsimp only [SpFrame.join]
            omega, fun x hx => by
            change x ∈ (Reg.rsp :: rest) ++ [Reg.rsp, r] at hx
            change x ∈ Reg.rsp :: r :: rest
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            rcases hx with (rfl | h) | rfl | rfl <;> simp [*], fun _ hm => nomatch hm⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · simp [MachState.setReg, Ne.symm (ready.notRsp r (by simp))]
    · have hneRsp := ready.notRsp r' hr'
      by_cases e : r' = r
      · subst e
        simp [MachState.setReg, hneRsp]
      · refine
          (rLast.writes.regs r' fun hm =>
                (List.mem_cons.mp hm).elim hneRsp fun h2 => e (List.mem_singleton.mp h2)).trans
            ?_
        simpa [target, hneRsp] using
          pRest r' (List.mem_cons_of_mem _ ((List.mem_cons.mp hr').resolve_left e))

/-! ## The prologue's head and the epilogue -/

/-- What `enter_runs` and `leave_runs` assume of the entry. This is proof-only evidence. -/
private structure EnterReady (frame : Frame) (top : Nat) (entry : MachState) : Prop where
  /-- `rsp` points at the return address, below `top` -/
  rsp : entry.regs .rsp = some (BitVec.ofNat 64 (top - 8))
  /-- the frame fits below `top`, which is an address -/
  room : frame.stackBytes ≤ top ∧ top < 2 ^ 64
  /-- the frame's bytes are writable -/
  writable : entry.mem.writable (top - frame.stackBytes) frame.stackBytes = true
  /-- no byte is undefined -/
  defined : ∀ a, entry.undef a = false
  /-- `rbp` and the callee-saved registers hold values -/
  kept : ∀ r ∈ Reg.rbp :: calleeSaved, (entry.regs r).isSome
  /-- the saved registers are callee-saved -/
  saved : ∀ r ∈ frame.savedRegs, r ∈ calleeSaved
  /-- the frame uses 8-byte words -/
  wordBytes : frame.wordBytes = 8

/-- A frame with 8-byte words has `stackBytes = bodyBytes + 8 * savedRegs.length + 16`. -/
private theorem frame_stackBytes {R : Type} {frame : Backend.Frame R} (hwb : frame.wordBytes = 8) :
    frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
  simp [Frame.stackBytes, Frame.rbpOffset, hwb]

/-- `rbp` and the saved registers are not `rsp` and hold their values at entry. -/
private theorem EnterReady.value {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∀ r ∈ Reg.rbp :: frame.savedRegs, r ≠ .rsp ∧ entry.regs r = some ((entry.regs r).getD 0) := by
  intro r hr
  have mem : r ∈ Reg.rbp :: calleeSaved := by
    rcases List.mem_cons.mp hr with rfl | hs
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ready.saved r hs)
  have hsome := ready.kept r mem
  refine ⟨?_, by cases h : entry.regs r <;> simp_all⟩
  revert mem
  cases r <;> decide

/-- Post-state facts left by `enter` recording `rsp`, `rbp`, and readback of pushed words. This
is proof-only evidence. -/
private structure HeadPost (frame : Frame) (top : Nat) (entry headed : MachState) : Prop where
  /-- `rsp` is at the bottom of the frame -/
  rsp : headed.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- `rbp` holds a defined word -/
  rbp : (headed.regs .rbp).isSome
  /-- the register pushed `i`-th reads back from its place -/
  loads :
    ∀ i (h : i < (Reg.rbp :: frame.savedRegs).length),
      headed.loadAt 8 (top - 8 * (1 + i + 1)) =
        some (some ((entry.regs (Reg.rbp :: frame.savedRegs)[i]).getD 0))

/-- Post-state facts left by `push rbp; mov rbp, rsp` in `head_link_run`. This is proof-only
evidence. -/
private structure HeadLinkPost (top : Nat) (entry framed : MachState) : Prop where
  /-- `rsp` sits at `top - 16` -/
  rsp : framed.regs .rsp = some (BitVec.ofNat 64 (top - 16))
  /-- `rbp` holds the frame pointer `top - 16` -/
  rbp : framed.regs .rbp = some (BitVec.ofNat 64 (top - 16))
  /-- the entry `rbp` word reads back from `top - 16` -/
  savedRbp : framed.loadAt 8 (top - 16) = some (some ((entry.regs .rbp).getD 0))

/-- Runs `push rbp; mov rbp, rsp` as an `SpRun`, leaving `rsp = rbp = top - 16` and the saved
`rbp` word at `top - 16`. -/
private theorem head_link_run {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∃ framed : MachState,
      SpRun target [.push .rbp, .movRR .rbp .rsp] ⟨top - 16, top - 8, [.rsp, .rbp], [top - 16]⟩
          entry framed ∧
        HeadLinkPost top entry framed := by
  have stack := frame_stackBytes ready.wordBytes
  have room := ready.room
  rw [stack] at room
  have hwrRbp : entry.mem.writable (top - 16) 8 = true :=
    SelTarget.writable_sub ready.writable (by omega) (by omega)
  have rPush :=
    push_step_run (top := top) (start := 1) (r := .rbp) (val := (entry.regs .rbp).getD 0)
      ⟨ready.rsp, (ready.value .rbp (by simp)).2, by omega, room.2, hwrRbp⟩
  let pushed : MachState := pushNext top 1 ((entry.regs .rbp).getD 0) entry
  have rbpRsp : pushed.regs .rsp = some (BitVec.ofNat 64 (top - 16)) := by
    simp [pushed, stored, MachState.setReg, MachState.markBytes]
  have rMov0 :=
    StraightRun.of_plain1 (instr := .movRR .rbp .rsp) (rs := [.rbp]) (src := pushed) (dst :=
      { pushed.setReg .rbp (BitVec.ofNat 64 (top - 16)) with rip := pushed.rip }) rfl
      (by simp [execPlain, rbpRsp])
  exact
    ⟨_,
      SpRun.seqWiden (f := ⟨top - 16, top - 8, [.rsp, .rbp], [top - 16]⟩) rPush
        (SpRun.ofStraight rMov0 (spIn_ofNat rbpRsp (by omega) (Nat.le_refl _) (Nat.le_refl _)))
        ⟨by
          dsimp only [SpFrame.join]
          omega, by
          dsimp only [SpFrame.join]
          omega, fun _ h => h, fun _ h => by simpa [SpFrame.join, SelFootprint.ofRegs] using h⟩,
      ⟨(rMov0.kept .rsp (by decide : Reg.rsp ∉ ([.rbp] : List Reg))).trans rbpRsp, by
        simp [MachState.setReg],
        (loadAt_writes rMov0.writes
              ⟨rPush.writes.defined ready.defined, by simp [SelFootprint.ofRegs]⟩).trans
          (loadAt_stored_same8 _ _ hwrRbp)⟩⟩

/-- The prologue head pushes `rbp`, links `rbp := rsp`, pushes `frame.savedRegs`, and reserves
`frame.bodyBytes` as a single composed `SpRun`. -/
private theorem head_run {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∃ headed : MachState,
      SpRun target (enter frame)
          ⟨top - frame.stackBytes, top, [.rsp, .rbp],
            (List.range' 2 (frame.savedRegs.length + 1)).map (top - 8 * ·)⟩
          entry headed ∧
        HeadPost frame top entry headed := by
  have stack := frame_stackBytes ready.wordBytes
  have room := ready.room
  rw [stack] at room
  obtain ⟨framed, rLink, hLink⟩ := head_link_run ready
  obtain ⟨all, rPushSaved, popSaved⟩ :=
    pushes_run (top := top) (start := 2) (value := fun r => (entry.regs r).getD 0) (regs :=
      frame.savedRegs)
      ⟨hLink.rsp, fun r hr => by
        obtain ⟨ne, ne'⟩ :=
          (by decide : ∀ r ∈ calleeSaved, r ≠ .rsp ∧ r ≠ .rbp) r (ready.saved r hr)
        exact
          ⟨ne,
            (rLink.writes.regs r fun hm =>
                  (List.mem_cons.mp hm).elim ne fun h2 => ne' (List.mem_singleton.mp h2)).trans
              (ready.value r (by simp [hr])).2⟩,
        ⟨by omega, room.2⟩,
        (SelTarget.access_of_regions rLink.writes.regions _ _).2.trans
          (SelTarget.writable_sub ready.writable (by omega) (by omega)),
        rLink.writes.defined ready.defined⟩
  obtain ⟨headed, rSub, subRsp⟩ :=
    adjust_run (op := .sub) (bytes := frame.bodyBytes) (b := top - frame.stackBytes)
      ⟨popSaved.rsp, by omega, by omega, by omega, by
        simp [AluOp.eval, BitVec.toNat_eq, BitVec.toNat_sub]
        omega⟩
  refine
    ⟨headed,
      SpRun.seqWiden (rLink.append rPushSaved) rSub
        ⟨by
          dsimp only [SpFrame.join]
          omega, by
          dsimp only [SpFrame.join]
          omega,
          (by decide : ∀ r : Reg, r ∈ (([.rsp, .rbp] ++ [.rsp]) ++ [.rsp]) → r ∈ [.rsp, .rbp]),
          fun _ hw => by
          simp only [SpFrame.join, List.append_nil, List.mem_append, List.mem_singleton] at hw
          exact
            hw.elim (fun h => List.mem_cons.mpr (.inl (by simpa using h)))
              (List.mem_cons_of_mem _)⟩,
      subRsp, by
      have hrbp : headed.regs .rbp = some (BitVec.ofNat 64 (top - 16)) :=
        (rSub.writes.regs .rbp (by decide : Reg.rbp ∉ ([.rsp] : List Reg))).trans
          ((rPushSaved.writes.regs .rbp (by decide : Reg.rbp ∉ ([.rsp] : List Reg))).trans
            hLink.rbp)
      simp [hrbp], fun i h => ?_⟩
  rw [loadAt_writes rSub.writes ⟨popSaved.defined, by simp⟩]
  cases i with
  | zero =>
    rw [loadAt_writes rPushSaved.writes
        ⟨rLink.writes.defined ready.defined, fun w hw => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
          simp at hj
          omega⟩]
    exact hLink.savedRbp
  | succ i =>
    rw [show 1 + (i + 1) + 1 = 2 + i + 1 by omega]
    exact popSaved.loads i (by simpa using h)

/-- The prologue head satisfies `SelTarget.EnterRuns`. -/
public theorem enter_runs : target.EnterRuns := by
  intro frame state top retAddr hwb rsp _ fits room _ writable defined kept saved
  have hwb8 : frame.wordBytes = 8 := hwb
  obtain ⟨headed, rHead, post⟩ := head_run ⟨rsp, ⟨room, fits⟩, writable, defined, kept, saved, hwb8⟩
  have stack := frame_stackBytes hwb8
  refine
    ⟨headed, rHead.runs, post.rsp, post.rbp, fun (r : Reg) ne ne' _ =>
      rHead.writes.regs r
        (fun hm => (List.mem_cons.mp hm).elim ne (fun h2 => ne' (List.mem_singleton.mp h2))),
      rHead.writes.defRegs, fun a out => rHead.writes.bytes a fun w hw => ?_, rHead.writes.regions,
      rHead.writes.defined defined, rHead.writes.world, rHead.writes.exitStatus⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
  have hk' : k < frame.savedRegs.length + 1 := hk
  rw [stack] at out
  have hwbT : target.wordBytes = 8 := rfl
  rw [hwbT]
  simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at out ⊢
  omega

/-- Preconditions for `leave_body_run` entering the epilogue with `rsp` at the bottom of the frame
and all pushed register words intact. This is proof-only evidence. -/
private structure LeaveBodyReady (frame : Frame) (top : Nat) (entry state : MachState) : Prop where
  /-- `rsp` sits at `top - frame.stackBytes` -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- every byte in `state` is defined -/
  defined : ∀ a, state.undef a = false
  /-- each pushed register word reads back from its saved stack slot -/
  loads :
    ∀ i (hi : i < (Reg.rbp :: frame.savedRegs).length),
      state.loadAt 8 (top - 8 * (1 + i + 1)) =
        some (some ((entry.regs (Reg.rbp :: frame.savedRegs)[i]).getD 0))

/-- Post-state facts left by `leave_body_run` recording restored `rsp` and saved registers. This is
proof-only evidence. -/
private structure PopsPost (frame : Frame) (top : Nat) (entry next : MachState) : Prop where
  /-- `rsp` returns to `top - 8` -/
  rsp : next.regs .rsp = some (BitVec.ofNat 64 (top - 8))
  /-- `rbp` and all saved registers match their entry values -/
  saved : ∀ r ∈ Reg.rbp :: frame.savedRegs, next.regs r = entry.regs r

/-- Releases `frame.bodyBytes` and pops `frame.savedRegs.reverse` and `rbp` as a single `SpRun`
for `leave frame`. -/
private theorem leave_body_run {frame : Frame} {top : Nat} {entry state : MachState}
    (ready : EnterReady frame top entry) (h : LeaveBodyReady frame top entry state) :
    ∃ next : MachState,
      SpRun target (leave frame)
          ⟨top - frame.stackBytes, top, Reg.rsp :: Reg.rbp :: frame.savedRegs, []⟩ state next ∧
        PopsPost frame top entry next := by
  have stack := frame_stackBytes ready.wordBytes
  have hroom := ready.room
  have savedLen : (Reg.rbp :: frame.savedRegs).length = frame.savedRegs.length + 1 := rfl
  obtain ⟨released, rAdd, addRsp⟩ :=
    adjust_run (op := .add) (bytes := frame.bodyBytes) (b :=
      top - 8 * (1 + (Reg.rbp :: frame.savedRegs).length))
      ⟨h.rsp, by omega, by omega, by omega, by
        simp [AluOp.eval, BitVec.toNat_eq, BitVec.toNat_add, stack]
        omega⟩
  obtain ⟨next, rPops, postPops⟩ :=
    pops_run (top := top) (start := 1) (value := fun r => (entry.regs r).getD 0) (regs :=
      Reg.rbp :: frame.savedRegs) (state := released)
      ⟨addRsp, fun r hr => (ready.value r hr).1, ⟨by omega, hroom.2⟩, fun i hi => by
        rw [loadAt_writes rAdd.writes ⟨h.defined, by simp⟩]
        exact h.loads i hi, rAdd.writes.defined h.defined⟩
  have hleave :
    (leave frame : List target.Instr) =
      (if frame.bodyBytes = 0 then [] else [.aluRI .add .rsp frame.bodyBytes]) ++
        ((Reg.rbp :: frame.savedRegs).reverse.map .pop : List Instr) := by
    let saved : List Reg := frame.savedRegs
    change
      ((if frame.bodyBytes = 0 then [] else [Instr.aluRI .add .rsp frame.bodyBytes]) ++
            saved.reverse.map Instr.pop ++
            [Instr.pop .rbp] :
          List Instr) =
        _
    simp [saved, List.append_assoc]
  refine
    ⟨next, by
      rw [hleave]
      exact
        SpRun.seqWiden rAdd rPops
          ⟨by
            dsimp only [SpFrame.join]
            rw [stack, savedLen]
            omega, by
            dsimp only [SpFrame.join]
            omega, fun _ hx =>
            (List.mem_append.mp hx).elim
              (fun h1 => by
                rw [List.mem_singleton.mp h1]
                exact List.mem_cons_self ..)
              id,
            fun _ hm => by simp [SpFrame.join] at hm⟩,
      ⟨by simpa using postPops .rsp (by simp), fun r hr => by
        have hne := (ready.value r hr).1
        have hp : next.regs r = some ((entry.regs r).getD 0) := by
          simpa [hne] using postPops r (List.mem_cons_of_mem _ hr)
        exact hp.trans (ready.value r hr).2.symm⟩⟩

/-- The epilogue satisfies `SelTarget.LeaveRuns`, restoring the words `HeadPost.loads` records. -/
public theorem leave_runs : target.LeaveRuns := by
  intro frame entry headed state top retAddr hwb rsp fits room _ writable defined kept saved ret ran
    stateRsp bytes regions stateDefined
  have hwb8 : frame.wordBytes = 8 := hwb
  have hfits : top < 2 ^ 64 := fits
  have ready : EnterReady frame top entry :=
    ⟨rsp, ⟨room, hfits⟩, writable, defined, kept, saved, hwb8⟩
  obtain ⟨headed', rHead, post⟩ := head_run ready
  obtain rfl := ran.det rHead.runs
  have stack := frame_stackBytes hwb8
  have savedLoad (a : Nat) (lo : top - 8 * (frame.savedRegs.length + 2) ≤ a) (hi : a + 8 ≤ top) :
    state.loadAt 8 a = headed.loadAt 8 a :=
    loadAt_congr (regions.trans rHead.writes.regions.symm)
      (fun _ _ =>
        bytes _
          (by
            simp [inRange, stack]
            omega))
      (fun _ _ => (stateDefined _).trans (rHead.writes.defined defined _).symm)
  obtain ⟨next, rLeave, hPost⟩ :=
    leave_body_run ready
      ⟨stateRsp, stateDefined, fun i hi => by
        have hi' : i < frame.savedRegs.length + 1 := hi
        rw [savedLoad _ (by omega) (by omega)]
        exact post.loads i hi⟩
  have retLoad : next.load 8 (Sel.slotMem 0) = entry.load 8 (Sel.slotMem 0) := by
    rw [load_rsp hPost.rsp (by omega), load_rsp ready.rsp (by omega),
      loadAt_writes rLeave.writes ⟨stateDefined, by simp⟩, savedLoad _ (by omega) (by omega),
      loadAt_writes rHead.writes
        ⟨defined, fun w hw => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          simp at hi
          omega⟩]
  exact
    ⟨next, rLeave.runs, hPost.rsp, retLoad.trans ret, hPost.saved, fun (r : Reg) ne notSaved _ _ =>
      rLeave.writes.regs r (fun hm => (List.mem_cons.mp hm).elim ne notSaved), rLeave.writes.mem_eq,
      rLeave.writes.defined stateDefined, rLeave.writes.world, rLeave.writes.exitStatus⟩

end Millipede.X64.Sel
