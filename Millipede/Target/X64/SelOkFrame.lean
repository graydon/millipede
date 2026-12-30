module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's prologue head and epilogue

`enter_runs` and `leave_runs` prove the fields of `SelTarget.Patterns` for `enter` and `leave`
using `Backend.MachRun.SpRun`: `adjust_run`, `pushes_run`, and `pops_run` produce `SpRun` segments
whose stack-pointer intervals and write footprints compose via `SpRun.append` and `SpRun.weaken`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some loadAt_congr loadAt_stored_same8)
open Millipede.Backend.SelTarget (Writes)

/-! ## Stack-pointer and memory tools -/

/-- `rsp` holding a number between the bounds lies in `SpIn`. -/
public theorem spIn_ofNat {low high n : Nat} {state : MachState}
    (held : state.regs .rsp = some (BitVec.ofNat 64 n)) (fits : n < 2 ^ 64) (lo : low ≤ n)
    (hi : n ≤ high) : target.SpIn low high state :=
  ⟨_, held, by
    simp only [target, BitVec.toNat_ofNat]
    omega, by
    simp only [target, BitVec.toNat_ofNat]
    omega⟩

/-- A load apart from the words a run writes, with all bytes defined, reads what it read before. -/
private theorem loadAt_writes {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (defined : ∀ a, state.undef a = false) :
    ∀ {a : Nat}, (∀ w ∈ words, w + 8 ≤ a ∨ a + 8 ≤ w) → next.loadAt 8 a = state.loadAt 8 a :=
  fun {a} apart =>
  loadAt_congr writes.regions
    (fun _ _ =>
      writes.bytes _ fun w hw => by
        have h := apart w hw
        have hwb : target.wordBytes = 8 := rfl
        rw [hwb]
        omega)
    (fun i _ => (writes.defined defined (a + i)).trans (defined (a + i)).symm)

/-- The word a return finds is the one at `rsp`. -/
private theorem load_rsp {state : MachState} {a : Nat}
    (held : state.regs .rsp = some (BitVec.ofNat 64 a)) (fits : a < 2 ^ 64) :
    state.load 8 (Sel.slotMem 0) = (state.loadAt 8 a).bind id := by
  simp [MachState.load, MachState.addr, Sel.slotMem, held, Nat.mod_eq_of_lt fits]
  rfl

/-- Preconditions for `adjust_run` adding or subtracting `bytes` on `rsp`. This is proof-only
evidence. -/
private structure AdjustReady (op : AluOp) (bytes a b : Nat) (state : MachState) : Prop where
  /-- `rsp` holds `BitVec.ofNat 64 a` -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 a)
  /-- `a` fits in 64 bits -/
  aLt : a < 2 ^ 64
  /-- `b` fits in 64 bits -/
  bLt : b < 2 ^ 64
  /-- `op.eval` maps `a` and `bytes` to `b` -/
  eval : (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).value = some (BitVec.ofNat 64 b)
  /-- zero adjustment leaves `a = b` -/
  zero : bytes = 0 → a = b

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
    have hab : a = b := ready.zero h0
    refine
      ⟨state,
        (SpRun.refl
              (spIn_ofNat ready.rsp ready.aLt (Nat.min_le_left ..) (Nat.le_max_left ..))).weaken
          ⟨Nat.le_refl _, Nat.le_refl _, by simp, by simp⟩,
        by rw [ready.rsp, hab]⟩
  · simp only [h0, ↓reduceIte]
    let final : MachState :=
      { state.setReg .rsp (BitVec.ofNat 64 b) with
        flags := (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).flags, rip := state.rip }
    have hspFinal : final.regs .rsp = some (BitVec.ofNat 64 b) := by simp [final, MachState.setReg]
    refine
      ⟨final,
        ⟨.cons (Instr.aluRI op .rsp bytes) ([] : List Instr) state final final
            (spIn_ofNat ready.rsp ready.aLt (Nat.min_le_left ..) (Nat.le_max_left ..)) rfl
            ((exec_eq _ _).trans
              (by
                simp [execPlain, ready.rsp, ready.eval, final]
                rfl))
            (.nil _ (spIn_ofNat hspFinal ready.bLt (Nat.min_le_right ..) (Nat.le_max_right ..))),
          writes_ripFlags (writes_setReg _ _ _) _ _⟩,
        hspFinal⟩

/-! ## Pushes and pops -/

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

/-- Preconditions for a single `push r` step. This is proof-only evidence. -/
private structure PushStepReady (top start : Nat) (r : Reg) (val : BitVec 64) (state : MachState) :
    Prop where
  /-- `rsp` sits at `top - 8 * start` -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- `r` holds `val` -/
  held : state.regs r = some val
  /-- the pushed word fits below `top` -/
  room : 8 * (start + 1) ≤ top
  /-- `top` fits in 64 bits -/
  fits : top < 2 ^ 64
  /-- the destination word is writable -/
  writable : state.mem.writable (top - 8 * (start + 1)) 8 = true

/-- Executing a single `push r` lowers `rsp` by 8 bytes, writes `val` to the new stack word, and
produces an `SpRun` over `[top - 8 * (start + 1), top - 8 * start]`. -/
private theorem push_step_run {top start : Nat} {r : Reg} {val : BitVec 64} {state : MachState}
    (ready : PushStepReady top start r val state) :
    let first : MachState :=
      {
        stored (state.setReg .rsp (BitVec.ofNat 64 (top - 8 * (start + 1)))) 8
          (top - 8 * (start + 1)) val with
        rip := state.rip }
    SpRun target [.push r] ⟨top - 8 * (start + 1), top - 8 * start, [.rsp], [top - 8 * (start + 1)]⟩
      state first := by
  have hroom := ready.room
  have hlt := ready.fits
  intro first
  have hfirstRsp : first.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1))) := by
    simp [first, stored, MachState.setReg, MachState.markBytes]
  have sub : BitVec.ofNat 64 (top - 8 * start) - 8 = BitVec.ofNat 64 (top - 8 * (start + 1)) :=
    BitVec.eq_of_toNat_eq
      (by
        simp [BitVec.toNat_sub]
        omega)
  have ran1 : execPlain state state.rip (.push r) = some first := by
    simp only [execPlain, MachState.pushOpt, ready.rsp, ready.held, sub, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64)]
    rw [storeAt_some val (by simpa [MachState.setReg] using ready.writable)]
    rfl
  exact
    ⟨.cons (Instr.push r) ([] : List Instr) state first first
        (spIn_ofNat ready.rsp (by omega) (by omega) (Nat.le_refl _)) rfl ((exec_eq _ _).trans ran1)
        (.nil _ (spIn_ofNat hfirstRsp (by omega) (Nat.le_refl _) (by omega))),
      writes_rip (writes_trans (writes_setReg _ _ _) (writes_stored _ _ _)) _⟩

/-- Empty code at stack pointer `top - 8 * start` runs as an `SpRun` over any wider frame. -/
private theorem spRun_nil_at {top start : Nat} {regs : List Reg} {words : List Nat}
    {state : MachState} (rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start)))
    (fits : top < 2 ^ 64) :
    SpRun target [] ⟨top - 8 * start, top - 8 * start, regs, words⟩ state state :=
  (SpRun.refl
        (spIn_ofNat (low := top - 8 * start) (high := top - 8 * start) rsp (by omega)
          (Nat.le_refl _) (Nat.le_refl _))).weaken
    ⟨Nat.le_refl _, Nat.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- After pushing `r`, the remaining registers `rest` satisfy `PushReady` at `start + 1`. -/
private theorem PushReady.tail {top start : Nat} {r : Reg} {rest : List Reg}
    {value : Reg → BitVec 64} {state : MachState}
    (ready : PushReady top start (r :: rest) value state) :
    ∀ {first : MachState},
      SpRun target [.push r]
          ⟨top - 8 * (start + 1), top - 8 * start, [.rsp], [top - 8 * (start + 1)]⟩ state first →
        first.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1))) →
        PushReady top (start + 1) rest value first := by
  intro first rHead hrsp
  have room := ready.room
  simp only [List.length_cons] at room
  exact
    { rsp := hrsp
      held := fun r' hr' =>
        let h := ready.held r' (by simp [hr'])
        ⟨h.1, (writes_kept rHead.writes (fun hm => h.1 (List.mem_singleton.mp hm))).trans h.2⟩
      room := by omega
      writable :=
        (SelTarget.access_of_regions rHead.writes.regions _ _).2.trans
          (SelTarget.writable_sub ready.writable
            (by
              simp
              omega)
            (by
              simp
              omega))
      defined := rHead.writes.defined ready.defined }

/-- Pushes execute as an `SpRun`, writing only `rsp` and the pushed words, and leave the state
ready for the pops that undo them. -/
private theorem pushes_run (top : Nat) (value : Reg → BitVec 64) :
    ∀ (regs : List Reg) (start : Nat) (state : MachState),
      PushReady top start regs value state →
        ∃ final : MachState,
          SpRun target (regs.map .push)
              ⟨top - 8 * (start + regs.length), top - 8 * start, [.rsp],
                (List.range' (start + 1) regs.length).map (top - 8 * ·)⟩
              state final ∧
            PopReady top start regs value final
  | [], start, state, ready =>
    ⟨state, by
      change SpRun target [] ⟨top - 8 * start, top - 8 * start, [.rsp], []⟩ state state
      exact spRun_nil_at ready.rsp ready.room.2,
      ⟨by simpa using ready.rsp, (fun _ h => nomatch h), ready.room, (fun _ h => nomatch h),
        ready.defined⟩⟩
  | r :: rest, start, state, ready => by
    have room := ready.room
    simp only [List.length_cons] at room
    obtain ⟨-, held⟩ := ready.held r (by simp)
    have writable : state.mem.writable (top - 8 * (start + 1)) 8 = true :=
      SelTarget.writable_sub ready.writable
        (by
          simp
          omega)
        (by
          simp
          omega)
    let first : MachState :=
      {
        stored (state.setReg .rsp (BitVec.ofNat 64 (top - 8 * (start + 1)))) 8
          (top - 8 * (start + 1)) (value r) with
        rip := state.rip }
    have rHead :=
      push_step_run (top := top) (start := start) (r := r) (val := value r)
        ⟨ready.rsp, held, by omega, room.2, writable⟩
    have restReady := ready.tail rHead (by simp [stored, MachState.setReg, MachState.markBytes])
    obtain ⟨final, rTail, popTail⟩ := pushes_run top value rest (start + 1) first restReady
    have rFull :
      SpRun target ((r :: rest).map .push)
        ⟨top - 8 * (start + (r :: rest).length), top - 8 * start, [.rsp],
          (List.range' (start + 1) (r :: rest).length).map (top - 8 * ·)⟩
        state final :=
      (rHead.append rTail).weaken
        ⟨by
          simp only [SpFrame.join, List.length_cons]
          omega, by
          simp only [SpFrame.join]
          omega, fun x hx => (List.mem_append.mp hx).elim id id, fun _ h => h⟩
    refine
      ⟨final, rFull,
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using popTail.rsp, fun r' hr' =>
          (ready.held r' hr').1, ready.room, fun i h => ?_, popTail.defined⟩⟩
    cases i with
    | zero =>
      rw [loadAt_writes rTail.writes restReady.defined
          (by
            simp
            omega)]
      exact loadAt_stored_same8 _ _ writable
    | succ i =>
      rw [show start + (i + 1) + 1 = start + 1 + i + 1 by omega]
      exact popTail.loads i (by simpa using h)

/-- Post-state predicate for `pops_run`: `rsp` is raised and each popped register holds its value.
This is proof-only evidence. -/
private structure PopsPost (top start : Nat) (regs : List Reg) (value : Reg → BitVec 64)
    (final : MachState) : Prop where
  /-- `rsp` is raised by a word per pop -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- each popped register holds its value -/
  popped : ∀ r ∈ regs, final.regs r = some (value r)

/-- Preconditions for a single `pop r` step. This is proof-only evidence. -/
private structure PopStepReady (top start : Nat) (r : Reg) (val : BitVec 64) (mid : MachState) :
    Prop where
  /-- `rsp` sits at `top - 8 * (start + 1)` -/
  rsp : mid.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1)))
  /-- the saved word at `rsp` reads back as `val` -/
  word : mid.loadAt 8 (top - 8 * (start + 1)) = some (some val)
  /-- `r` is not `rsp` -/
  notRsp : r ≠ .rsp
  /-- the popped word fits below `top` -/
  room : 8 * (start + 1) ≤ top
  /-- `top` fits in 64 bits -/
  fits : top < 2 ^ 64

/-- Executing a single `pop r` raises `rsp` by 8 bytes, loads `val` into `r`, and produces an
`SpRun` over `[top - 8 * (start + 1), top - 8 * start]`. -/
private theorem pop_step_run {top start : Nat} {r : Reg} {val : BitVec 64} {mid : MachState}
    (ready : PopStepReady top start r val mid) :
    let final : MachState :=
      { (mid.setReg .rsp (BitVec.ofNat 64 (top - 8 * start))).setReg r val with rip := mid.rip }
    SpRun target [.pop r] ⟨top - 8 * (start + 1), top - 8 * start, [.rsp, r], []⟩ mid final := by
  have hroom := ready.room
  have hlt := ready.fits
  intro final
  have add : BitVec.ofNat 64 (top - 8 * (start + 1)) + 8 = BitVec.ofNat 64 (top - 8 * start) :=
    BitVec.eq_of_toNat_eq
      (by
        simp [BitVec.toNat_add]
        omega)
  have finalRsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start)) := by
    simp [final, MachState.setReg, Ne.symm ready.notRsp]
  exact
    ⟨.cons (Instr.pop r) ([] : List Instr) mid final final
        (spIn_ofNat ready.rsp (by omega) (Nat.le_refl _) (by omega)) rfl
        ((exec_eq _ _).trans
          (by
            simp only [final, execPlain, MachState.pop, ready.rsp, ready.word, add,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64), MachState.setRegOpt,
              MachState.setReg]
            rfl))
        (.nil _ (spIn_ofNat finalRsp (by omega) (by omega) (Nat.le_refl _))),
      writes_rip (writes_trans (writes_setReg mid .rsp _) (writes_setReg _ r val)) mid.rip⟩

/-- Pops execute as an `SpRun`, restoring `regs.reverse` back into the registers. -/
private theorem pops_run (top : Nat) (value : Reg → BitVec 64) :
    ∀ (regs : List Reg) (start : Nat) (state : MachState),
      PopReady top start regs value state →
        ∃ final : MachState,
          SpRun target (regs.reverse.map .pop)
              ⟨top - 8 * (start + regs.length), top - 8 * start, Reg.rsp :: regs, []⟩ state final ∧
            PopsPost top start regs value final
  | [], start, state, ready =>
    ⟨state, by
      change SpRun target [] ⟨top - 8 * start, top - 8 * start, [.rsp], []⟩ state state
      exact spRun_nil_at (by simpa using ready.rsp) ready.room.2,
      ⟨by simpa using ready.rsp, (fun _ h => nomatch h)⟩⟩
  | r :: rest, start, state, ready => by
    have room := ready.room
    simp only [List.length_cons] at room
    obtain ⟨mid, rRest, postRest⟩ :=
      pops_run top value rest (start + 1) state
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using ready.rsp, fun r' hr' =>
          ready.notRsp r' (by simp [hr']), by omega, fun i h => by
          have hl := ready.loads (i + 1) (by simpa using h)
          rwa [show start + (i + 1) + 1 = start + 1 + i + 1 by omega] at hl, ready.defined⟩
    have word : mid.loadAt 8 (top - 8 * (start + 1)) = some (some (value r)) := by
      rw [loadAt_writes rRest.writes ready.defined (by simp)]
      exact ready.loads 0 (by simp)
    let final : MachState :=
      { (mid.setReg .rsp (BitVec.ofNat 64 (top - 8 * start))).setReg r (value r) with
        rip := mid.rip }
    have rPop :=
      pop_step_run (top := top) (start := start) (r := r) (val := value r)
        ⟨postRest.rsp, word, ready.notRsp r (by simp), by omega, room.2⟩
    have hrev :
      ((r :: rest).reverse.map .pop : List target.Instr) =
        (rest.reverse.map .pop : List Instr) ++ [.pop r] := by
      have h0 :
        ((r :: rest).reverse.map .pop : List Instr) = rest.reverse.map .pop ++ [.pop r] := by
        rw [List.reverse_cons, List.map_append]
        rfl
      exact h0
    have rFull :
      SpRun target ((r :: rest).reverse.map .pop)
        ⟨top - 8 * (start + (r :: rest).length), top - 8 * start, Reg.rsp :: r :: rest, []⟩ state
        final := by
      rw [hrev]
      exact
        (rRest.append rPop).weaken
          ⟨by
            simp only [SpFrame.join, List.length_cons]
            omega, by
            simp only [SpFrame.join]
            omega, fun x hx => by
            simp only [SpFrame.join, List.mem_append] at hx ⊢
            grind, fun _ h => by simp [SpFrame.join] at h⟩
    refine
      ⟨final, rFull, by simp [final, MachState.setReg, Ne.symm (ready.notRsp r (by simp))],
        fun r' hr' => ?_⟩
    by_cases e : r' = r
    · simp [final, MachState.setReg, e]
    · exact
        (writes_kept rPop.writes
              (fun hm =>
                (List.mem_cons.mp hm).elim (ready.notRsp r' hr') fun h2 =>
                  e (List.mem_singleton.mp h2))).trans
          (postRest.popped r' (by simpa [e] using hr'))

/-! ## The prologue's head and the epilogue -/

/-- What `enter_runs` and `leave_runs` assume of the entry. This is proof-only evidence. -/
public structure EnterReady (frame : Frame) (top : Nat) (entry : MachState) : Prop where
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

/-- `rbp` and the saved registers are not `rsp` and hold their values at entry. -/
public theorem EnterReady.value {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∀ r ∈ Reg.rbp :: frame.savedRegs, r ≠ .rsp ∧ entry.regs r = some ((entry.regs r).getD 0) := by
  intro r hr
  have mem : r ∈ Reg.rbp :: calleeSaved := by
    rcases List.mem_cons.mp hr with rfl | hsaved
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ready.saved r hsaved)
  have hsome := ready.kept r mem
  exact
    ⟨by
      revert mem
      cases r <;> decide, by cases h : entry.regs r <;> simp_all⟩

/-- Post-state facts left by `enter`: `rsp`, `rbp`, and readback of pushed words. This is
proof-only evidence. -/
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

/-- Post-state facts left by the frame-pointer link `[push rbp, mov rbp, rsp]`. This is
proof-only evidence. -/
private structure LinkPost (top : Nat) (entry framed : MachState) : Prop where
  /-- `rsp` sits at `top - 16` -/
  rsp : framed.regs .rsp = some (BitVec.ofNat 64 (top - 16))
  /-- `rbp` holds `top - 16` -/
  rbp : framed.regs .rbp = some (BitVec.ofNat 64 (top - 16))
  /-- entry `rbp` reads back from `top - 16` -/
  loadRbp : framed.loadAt 8 (top - 16) = some (some ((entry.regs .rbp).getD 0))
  /-- every byte remains defined -/
  defined : ∀ a, framed.undef a = false

/-- Runs `[push rbp, mov rbp, rsp]` as an `SpRun` over `[top - 16, top - 8]`. -/
private theorem head_link_run {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∃ framed : MachState,
      SpRun target [.push .rbp, .movRR .rbp .rsp] ⟨top - 16, top - 8, [.rsp, .rbp], [top - 16]⟩
          entry framed ∧
        LinkPost top entry framed := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  obtain ⟨pushed, rPushRbp, popRbp⟩ :=
    pushes_run top (fun r => (entry.regs r).getD 0) [.rbp] 1 entry
      ⟨by simpa using ready.rsp, fun r hr => ready.value r (by simp [List.mem_singleton.mp hr]),
        ⟨by
          simp
          omega, room.2⟩,
        SelTarget.writable_sub ready.writable
          (by
            simp
            omega)
          (by
            simp
            omega),
        ready.defined⟩
  have rbpRsp : pushed.regs .rsp = some (BitVec.ofNat 64 (top - 16)) := by simpa using popRbp.rsp
  let framed : MachState :=
    { pushed.setReg .rbp (BitVec.ofNat 64 (top - 16)) with rip := pushed.rip }
  have rMov0 : StraightRun target [.movRR .rbp .rsp] (.reg .rbp) pushed framed :=
    StraightRun.setReg (instr := .movRR .rbp .rsp) (r := .rbp) (val := BitVec.ofNat 64 (top - 16))
      (fl := pushed.flags) (state := pushed)
      ⟨by simp [keepsRsp], by
        simp [execPlain, rbpRsp]
        rfl⟩
  have rMov := SpRun.ofStraight rMov0 (spIn_ofNat rbpRsp (by omega) (Nat.le_refl _) (Nat.le_refl _))
  refine
    ⟨framed,
      (rPushRbp.append rMov).weaken
        ⟨by
          simp only [SpFrame.join, List.length_cons, List.length_nil]
          omega, by
          simp only [SpFrame.join]
          omega, fun x hx => by
          simp only [SpFrame.join, SelFootprint.reg] at hx
          exact hx, fun w hw => by simpa [SpFrame.join, SelFootprint.reg] using hw⟩,
      (keptReg rMov0 .rsp (by decide)).trans rbpRsp, by simp [framed, MachState.setReg], ?_,
      rMov.writes.defined popRbp.defined⟩
  rw [loadAt_writes rMov0.writes popRbp.defined (by simp [SelFootprint.reg])]
  exact popRbp.loads 0 (by simp)

/-- After `head_link_run`, the frame is ready to push `frame.savedRegs`. -/
private theorem head_saved_ready {frame : Frame} {top : Nat} {entry framed : MachState}
    (ready : EnterReady frame top entry)
    (rLink :
      SpRun target [.push .rbp, .movRR .rbp .rsp] ⟨top - 16, top - 8, [.rsp, .rbp], [top - 16]⟩
        entry framed)
    (linkPost : LinkPost top entry framed) :
    PushReady top 2 frame.savedRegs (fun r => (entry.regs r).getD 0) framed := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  exact
    { rsp := linkPost.rsp
      held := fun r hr => by
        obtain ⟨ne, ne'⟩ :=
          (by decide : ∀ r ∈ calleeSaved, r ≠ .rsp ∧ r ≠ .rbp) r (ready.saved r hr)
        exact
          ⟨ne,
            (writes_kept rLink.writes
                  (fun hm =>
                    (List.mem_cons.mp hm).elim ne (fun h2 => ne' (List.mem_singleton.mp h2)))).trans
              (ready.value r (by simp [hr])).2⟩
      room := ⟨by omega, room.2⟩
      writable :=
        (SelTarget.access_of_regions rLink.writes.regions _ _).2.trans
          (SelTarget.writable_sub ready.writable (by omega) (by omega))
      defined := linkPost.defined }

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
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  obtain ⟨framed, rLink, linkPost⟩ := head_link_run ready
  obtain ⟨all, rPushSaved, popSaved⟩ :=
    pushes_run top (fun r => (entry.regs r).getD 0) frame.savedRegs 2 framed
      (head_saved_ready ready rLink linkPost)
  obtain ⟨headed, rSub, subRsp⟩ :=
    adjust_run (op := .sub) (bytes := frame.bodyBytes) (b := top - frame.stackBytes)
      ⟨popSaved.rsp, by omega, by omega, by
        simp [AluOp.eval]
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_sub]
              omega),
        by omega⟩
  have rFull :
    SpRun target (enter frame)
      ⟨top - frame.stackBytes, top, [.rsp, .rbp],
        (List.range' 2 (frame.savedRegs.length + 1)).map (top - 8 * ·)⟩
      entry headed :=
    ((rLink.append rPushSaved).append rSub).weaken
      ⟨by
        simp only [SpFrame.join]
        omega, by
        simp only [SpFrame.join]
        omega, fun x hx => by
        simp only [SpFrame.join, List.mem_append] at hx ⊢
        grind, fun w hw => by
        simp only [SpFrame.join, List.append_nil, List.mem_append, List.mem_singleton] at hw
        exact
          hw.elim (fun h => List.mem_cons.mpr (.inl (by simpa using h)))
            (fun h => List.mem_cons_of_mem _ h)⟩
  refine
    ⟨headed, rFull, subRsp, by
      rw [writes_kept rSub.writes (by decide : Reg.rbp ∉ ([.rsp] : List Reg)),
        writes_kept rPushSaved.writes (by decide : Reg.rbp ∉ ([.rsp] : List Reg)), linkPost.rbp]
      rfl, fun i h => ?_⟩
  rw [loadAt_writes rSub.writes popSaved.defined (by simp)]
  cases i with
  | zero =>
    rw [loadAt_writes rPushSaved.writes linkPost.defined
        (fun w hw => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
          simp at hj
          omega)]
    exact linkPost.loadRbp
  | succ i =>
    rw [show 1 + (i + 1) + 1 = 2 + i + 1 by omega]
    exact popSaved.loads i (by simpa using h)

/-- The prologue head satisfies `SelTarget.EnterRuns`. -/
public theorem enter_runs : target.EnterRuns := by
  intro frame state top retAddr hwb rsp _ fits room _ writable defined kept saved
  have hfits : top < 2 ^ 64 := fits
  have hwb8 : frame.wordBytes = 8 := hwb
  have hrsp : state.regs .rsp = some (BitVec.ofNat 64 (top - 8)) := rsp
  have ready : EnterReady frame top state :=
    ⟨hrsp, ⟨room, hfits⟩, writable, defined, kept, saved, hwb8⟩
  obtain ⟨headed, rHead, post⟩ := head_run ready
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb8]
  refine
    ⟨headed, rHead.runs, post.rsp, post.rbp, fun (r : Reg) ne ne' _ =>
      writes_kept rHead.writes
        (fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact ne h1
          · exact ne' (List.mem_singleton.mp h2)),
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

/-- Preconditions on the post-body state entering `leave_body_run`. This is proof-only evidence. -/
private structure LeaveBodyReady (frame : Frame) (top : Nat) (headed state : MachState) : Prop where
  /-- `rsp` is at the bottom of the frame -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- every saved word above the body reads back as in `headed` -/
  savedLoad :
    ∀ a,
      top - 8 * (frame.savedRegs.length + 2) ≤ a →
        a + 8 ≤ top → state.loadAt 8 a = headed.loadAt 8 a
  /-- no byte is undefined in `state` -/
  defined : ∀ a, state.undef a = false

/-- Runs `leave frame` as an `SpRun` restoring `rsp` and `rbp :: frame.savedRegs` from the saved
words above the body. -/
private theorem leave_body_run {frame : Frame} {top : Nat} {entry headed state : MachState}
    (ready : EnterReady frame top entry) (post : HeadPost frame top entry headed)
    (bodyReady : LeaveBodyReady frame top headed state) :
    ∃ next : MachState,
      SpRun target (leave frame)
          ⟨top - frame.stackBytes, top, Reg.rsp :: Reg.rbp :: frame.savedRegs, []⟩ state next ∧
        PopsPost top 1 (Reg.rbp :: frame.savedRegs) (fun r => (entry.regs r).getD 0) next := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  have savedLen : (Reg.rbp :: frame.savedRegs).length = frame.savedRegs.length + 1 := rfl
  obtain ⟨released, rAdd, addRsp⟩ :=
    adjust_run (op := .add) (bytes := frame.bodyBytes) (b :=
      top - 8 * (1 + (Reg.rbp :: frame.savedRegs).length))
      ⟨bodyReady.rsp, by omega, by omega, by
        simp [AluOp.eval]
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_add, stack]
              omega),
        by omega⟩
  obtain ⟨next, rPops, postPops⟩ :=
    pops_run top (fun r => (entry.regs r).getD 0) (Reg.rbp :: frame.savedRegs) 1 released
      ⟨addRsp, fun r hr => (ready.value r hr).1, ⟨by omega, room.2⟩, fun i h => by
        rw [loadAt_writes rAdd.writes bodyReady.defined (by simp),
          bodyReady.savedLoad _
            (by
              rw [savedLen] at h
              omega)
            (by omega)]
        exact post.loads i h, rAdd.writes.defined bodyReady.defined⟩
  have hleave :
    (leave frame : List target.Instr) =
      (if frame.bodyBytes = 0 then [] else [.aluRI .add .rsp frame.bodyBytes]) ++
        ((Reg.rbp :: frame.savedRegs).reverse.map .pop : List Instr) := by
    simp [leave, List.append_assoc]
  refine ⟨next, ?_, postPops⟩
  rw [hleave]
  exact
    (rAdd.append rPops).weaken
      ⟨by
        simp only [SpFrame.join, stack, savedLen]
        omega, by
        simp only [SpFrame.join]
        omega, fun x hx =>
        (List.mem_append.mp hx).elim
          (fun h1 => by
            rw [List.mem_singleton.mp h1]
            exact List.mem_cons_self ..)
          id,
        fun _ h => by simp [SpFrame.join] at h⟩

/-- The epilogue satisfies `SelTarget.LeaveRuns`, restoring the words `HeadPost.loads` records. -/
public theorem leave_runs : target.LeaveRuns := by
  intro frame entry headed state top retAddr hwb rsp fits room _ writable defined kept saved ret ran
    stateRsp bytes regions stateDefined
  have hfits : top < 2 ^ 64 := fits
  have hwb8 : frame.wordBytes = 8 := hwb
  have hrsp : entry.regs .rsp = some (BitVec.ofNat 64 (top - 8)) := rsp
  have ready : EnterReady frame top entry :=
    ⟨hrsp, ⟨room, hfits⟩, writable, defined, kept, saved, hwb8⟩
  obtain ⟨headed', rHead, post⟩ := head_run ready
  obtain rfl := ran.det rHead.runs
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb8]
  have savedLoad :
    ∀ a,
      top - 8 * (frame.savedRegs.length + 2) ≤ a →
        a + 8 ≤ top → state.loadAt 8 a = headed.loadAt 8 a :=
    fun a lo hi =>
    loadAt_congr (regions.trans rHead.writes.regions.symm)
      (fun _ _ =>
        bytes _
          (by
            simp [inRange, stack]
            omega))
      (fun _ _ => (stateDefined _).trans (rHead.writes.defined defined _).symm)
  obtain ⟨next, rLeave, postPops⟩ := leave_body_run ready post ⟨stateRsp, savedLoad, stateDefined⟩
  have nextRsp : next.regs .rsp = some (BitVec.ofNat 64 (top - 8)) := by simpa using postPops.rsp
  have retLoad : next.load 8 (Sel.slotMem 0) = entry.load 8 (Sel.slotMem 0) := by
    rw [load_rsp nextRsp (by omega), load_rsp hrsp (by omega),
      loadAt_writes rLeave.writes stateDefined (by simp), savedLoad _ (by omega) (by omega),
      loadAt_writes rHead.writes defined fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        simp at hi
        omega]
  refine
    ⟨next, rLeave.runs, nextRsp, retLoad.trans ret, fun r hr =>
      (postPops.popped r hr).trans (ready.value r hr).2.symm, fun (r : Reg) ne notSaved _ _ =>
      writes_kept rLeave.writes
        (fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact ne h1
          · exact notSaved h2),
      rLeave.writes.mem_eq, rLeave.writes.defined stateDefined, rLeave.writes.world,
      rLeave.writes.exitStatus⟩

end Millipede.X64.Sel
