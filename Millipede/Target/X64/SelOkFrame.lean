module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's prologue head and epilogue

`enter_runs` and `leave_runs` prove the fields of `SelTarget.Patterns` for `enter` and `leave`:
`head_run` runs `enter` to `HeadDone`, and the words `pops_run` pops are those `pushes_run` pushed.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some loadAt_congr loadAt_stored_same8)
open Millipede.Backend.SelTarget (Writes)

/-! ## Tools -/

/-- A run within bounds is a run because `exec` is deterministic. -/
private theorem run_of_runsIn {low high : Nat} {code : List target.Instr}
    {state final : target.State} (ran : target.RunsIn low high code state final) :
    run code state = some final := by
  induction ran with
  | nil => rfl
  | cons i rest s0 s1 s2 _ _ step _ ih =>
    exact
      (show (execPlain s0 s0.rip i).bind (run rest) = some s2
        by
        rw [show execPlain s0 s0.rip i = some s1 from step]
        exact ih)

/-- `rsp` holding a number between the bounds lies in `SpIn`. -/
public theorem spIn_ofNat {low high n : Nat} {state : MachState}
    (held : state.regs .rsp = some (BitVec.ofNat 64 n)) (fits : n < 2 ^ 64) (lo : low ≤ n)
    (hi : n ≤ high) : target.SpIn low high state :=
  ⟨_, held, by
    simp only [target, BitVec.toNat_ofNat]
    omega, by
    simp only [target, BitVec.toNat_ofNat]
    omega⟩

/-- A write record starting from a state with all bytes defined. This is proof-only evidence. -/
private structure DefinedWrites (regs : List Reg) (words : List Nat) (state next : MachState) :
    Prop where
  /-- the transition writes only `regs` and `words` -/
  writes : target.Writes regs words state next
  /-- every byte in `state` is defined -/
  defined : ∀ a, state.undef a = false

/-- A load apart from the words a run writes, with all bytes defined, reads what it read before. -/
private theorem loadAt_writes {regs : List Reg} {words : List Nat} {state next : MachState}
    {a : Nat} (dw : DefinedWrites regs words state next)
    (apart : ∀ w ∈ words, w + 8 ≤ a ∨ a + 8 ≤ w) : next.loadAt 8 a = state.loadAt 8 a :=
  loadAt_congr dw.writes.regions
    (fun _ _ =>
      dw.writes.bytes _ fun w hw => by
        have h := apart w hw
        have hwb : target.wordBytes = 8 := rfl
        rw [hwb]
        omega)
    (fun i _ => (dw.writes.defined dw.defined (a + i)).trans (dw.defined (a + i)).symm)

/-- The word a return finds is the one at `rsp`. -/
private theorem load_rsp {state : MachState} {a : Nat}
    (held : state.regs .rsp = some (BitVec.ofNat 64 a)) (fits : a < 2 ^ 64) :
    state.load 8 (Sel.slotMem 0) = (state.loadAt 8 a).bind id := by
  simp [MachState.load, MachState.addr, Sel.slotMem, held, Nat.mod_eq_of_lt fits]
  rfl

/-- Outcome of adjusting `rsp` by an immediate byte count. This is proof-only evidence. -/
private structure AdjustOut (op : AluOp) (bytes b : Nat) (state final : MachState) : Prop where
  /-- the adjustment runs within any stack bounds holding both `state` and `final` -/
  runs :
    ∀ low high,
      target.SpIn low high state →
        target.SpIn low high final →
        target.RunsIn low high (if bytes = 0 then [] else [.aluRI op .rsp bytes]) state final
  /-- `rsp` holds the adjusted address `b` -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 b)
  /-- only `rsp` is modified -/
  writes : target.Writes ([.rsp] : List Reg) [] state final

/-- Adding a number of bytes to `rsp`, or subtracting it, moves `rsp` and writes nothing else. -/
private theorem adjust_run {op : AluOp} {bytes a b : Nat} {state : MachState}
    (held : state.regs .rsp = some (BitVec.ofNat 64 a))
    (eval : (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).value = some (BitVec.ofNat 64 b))
    (zero : bytes = 0 → a = b) : ∃ final : MachState, AdjustOut op bytes b state final := by
  by_cases none : bytes = 0
  · exact
      ⟨state,
        { runs := fun _ _ h _ => by
            rw [ite_eq_left_of_eq_true _ _ (eq_true none)]
            exact .nil _ h
          rsp := by rw [held, zero none]
          writes := writes_mono (Writes.refl _) (fun _ h => nomatch h) (by simp) }⟩
  refine
    ⟨{ state.setReg .rsp (BitVec.ofNat 64 b) with
        flags := (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).flags, rip := state.rip },
      { runs := fun low high h h' => by
          rw [ite_eq_right_of_eq_false _ _ (eq_false none)]
          exact
            .cons (Instr.aluRI op .rsp bytes) ([] : List Instr) state _ _ h rfl
              ((exec_eq _ _).trans
                (by
                  simp [execPlain, held, eval]
                  rfl))
              (.nil _ h')
        rsp := by simp [MachState.setReg]
        writes := writes_ripFlags (writes_setReg _ _ _) _ _ }⟩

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

/-- Outcome of pushing `regs` below `top - 8 * start`. This is proof-only evidence. -/
private structure PushesOut (top start : Nat) (regs : List Reg) (value : Reg → BitVec 64)
    (state final : MachState) : Prop where
  /-- the push sequence executes within the pushed region bounds -/
  runs :
    target.RunsIn (top - 8 * (start + regs.length)) (top - 8 * start) (regs.map .push : List Instr)
      state final
  /-- the resulting state is ready for the matching pop sequence -/
  popReady : PopReady top start regs value final
  /-- only `rsp` and the pushed stack slots are modified -/
  writes :
    target.Writes ([.rsp] : List Reg) ((List.range' (start + 1) regs.length).map (top - 8 * ·))
      state final

/-- Outcome of executing the first `push r` in a `PushReady` state. This is proof-only evidence. -/
private structure PushHeadOut (top start : Nat) (r : Reg) (rest : List Reg)
    (value : Reg → BitVec 64) (state first : MachState) : Prop where
  /-- `push r` executes to `first` -/
  ran : execPlain state state.rip (.push r) = some first
  /-- only `rsp` and the newly pushed slot are written -/
  writes : target.Writes ([.rsp] : List Reg) [top - 8 * (start + 1)] state first
  /-- the pushed slot reads back `value r` -/
  loaded : first.loadAt 8 (top - 8 * (start + 1)) = some (some (value r))
  /-- `first` is ready to push the remaining registers -/
  restReady : PushReady top (start + 1) rest value first

/-- Executing the leading `push r` of a `PushReady` sequence leaves `first` ready for `rest`. -/
private theorem push_head_step {top start : Nat} {r : Reg} {rest : List Reg}
    {value : Reg → BitVec 64} {state : MachState}
    (ready : PushReady top start (r :: rest) value state) :
    ∃ first : MachState, PushHeadOut top start r rest value state first := by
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
      stored (state.setReg .rsp (BitVec.ofNat 64 (top - 8 * (start + 1)))) 8 (top - 8 * (start + 1))
        (value r) with
      rip := state.rip }
  have ran : execPlain state state.rip (.push r) = some first := by
    have sub : BitVec.ofNat 64 (top - 8 * start) - 8 = BitVec.ofNat 64 (top - 8 * (start + 1)) :=
      BitVec.eq_of_toNat_eq
        (by
          simp [BitVec.toNat_sub]
          omega)
    simp only [execPlain, MachState.pushOpt, ready.rsp, held, sub, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64)]
    rw [storeAt_some (value r) (by simpa [MachState.setReg] using writable)]
    rfl
  have firstWrites : target.Writes ([.rsp] : List Reg) [top - 8 * (start + 1)] state first :=
    writes_rip (writes_trans (writes_setReg _ _ _) (writes_stored _ _ _)) _
  refine
    ⟨first, ran, firstWrites, loadAt_stored_same8 _ _ writable,
      { rsp := by simp [first, stored, MachState.setReg, MachState.markBytes]
        held := fun r' hr' =>
          let h := ready.held r' (by simp [hr'])
          ⟨h.1, (writes_kept firstWrites (by simpa using h.1)).trans h.2⟩
        room := by omega
        writable :=
          (SelTarget.access_of_regions firstWrites.regions _ _).2.trans
            (SelTarget.writable_sub ready.writable
              (by
                simp
                omega)
              (by
                simp
                omega))
        defined := firstWrites.defined ready.defined }⟩

/-- Pushes execute in sequence, writing only `rsp` and the pushed words, and leave the state ready
for the pops that undo them. -/
private theorem pushes_run (top : Nat) (value : Reg → BitVec 64) :
    ∀ (regs : List Reg) (start : Nat) (state : MachState),
      PushReady top start regs value state →
        ∃ final : MachState, PushesOut top start regs value state final
  | [], start, state, ready =>
    ⟨state,
      { runs :=
          .nil _
            (spIn_ofNat ready.rsp
              (by
                have h := ready.room
                omega)
              (by simp) (Nat.le_refl _))
        popReady :=
          ⟨by simpa using ready.rsp, (fun _ h => nomatch h), ready.room, (fun _ h => nomatch h),
            ready.defined⟩
        writes := writes_mono (Writes.refl _) (fun _ h => nomatch h) (by simp) }⟩
  | r :: rest, start, state, ready => by
    have room := ready.room
    simp only [List.length_cons] at room
    obtain ⟨first, head⟩ := push_head_step ready
    obtain ⟨final, tail⟩ := pushes_run top value rest (start + 1) first head.restReady
    refine
      ⟨final,
        { runs :=
            .cons (Instr.push r) (rest.map Instr.push) state first final
              (spIn_ofNat ready.rsp (by omega)
                (by
                  simp
                  omega)
                (Nat.le_refl _))
              rfl ((exec_eq _ _).trans head.ran)
              (tail.runs.widen
                (by
                  simp
                  omega)
                (by omega))
          popReady :=
            ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using tail.popReady.rsp, fun r' hr' =>
              (ready.held r' hr').1, ready.room, fun i h => ?_, tail.popReady.defined⟩
          writes := writes_mono (writes_trans head.writes tail.writes) (by simp) (fun _ h => h) }⟩
    cases i with
    | zero =>
      rw [loadAt_writes ⟨tail.writes, head.restReady.defined⟩
          (by
            simp
            omega)]
      exact head.loaded
    | succ i =>
      rw [show start + (i + 1) + 1 = start + 1 + i + 1 by omega]
      exact tail.popReady.loads i (by simpa using h)

/-- What pops leave. This is proof-only evidence. -/
private structure PopsDone (top start : Nat) (regs : List Reg) (value : Reg → BitVec 64)
    (state final : MachState) : Prop where
  /-- `rsp` is raised by a word per pop -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- each popped register holds its value -/
  popped : ∀ r ∈ regs, final.regs r = some (value r)
  /-- only `rsp` and the popped registers are written -/
  writes : target.Writes (Reg.rsp :: regs : List Reg) [] state final

/-- Preconditions for appending a single pop to an existing `PopsDone` prefix. This is proof-only
evidence. -/
private structure PopStepReady (top start : Nat) (value : Reg → BitVec 64) (r : Reg)
    (rest : List Reg) (state mid : MachState) : Prop where
  /-- `state` satisfies `PopReady` for `r :: rest` -/
  ready : PopReady top start (r :: rest) value state
  /-- the suffix `rest.reverse.map .pop` runs to `mid` -/
  runRest :
    target.RunsIn (top - 8 * (start + 1 + rest.length)) (top - 8 * (start + 1))
      (rest.reverse.map .pop : List Instr) state mid
  /-- `mid` satisfies `PopsDone` for `rest` -/
  done : PopsDone top (start + 1) rest value state mid

/-- A single pop after a `PopsDone` prefix appends `.pop r` and extends `PopsDone`. -/
private theorem pop_step {top start : Nat} {value : Reg → BitVec 64} {r : Reg} {rest : List Reg}
    {state mid : MachState} (step : PopStepReady top start value r rest state mid) :
    ∃ final : MachState,
      target.RunsIn (top - 8 * (start + (r :: rest).length)) (top - 8 * start)
          ((r :: rest).reverse.map .pop : List Instr) state final ∧
        PopsDone top start (r :: rest) value state final := by
  have room := step.ready.room
  simp only [List.length_cons] at room
  have word : mid.loadAt 8 (top - 8 * (start + 1)) = some (some (value r)) := by
    rw [loadAt_writes ⟨step.done.writes, step.ready.defined⟩ (by simp)]
    exact step.ready.loads 0 (by simp)
  have add : BitVec.ofNat 64 (top - 8 * (start + 1)) + 8#64 = BitVec.ofNat 64 (top - 8 * start) :=
    BitVec.eq_of_toNat_eq
      (by
        simp [BitVec.toNat_add]
        omega)
  let final : MachState :=
    { (mid.setReg .rsp (BitVec.ofNat 64 (top - 8 * start))).setReg r (value r) with rip := mid.rip }
  have ran : execPlain mid mid.rip (.pop r) = some final := by
    simp [final, execPlain, MachState.pop, step.done.rsp, word, add,
      Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64), MachState.setRegOpt,
      MachState.setReg]
  have finalRsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start)) := by
    simp [final, MachState.setReg, Ne.symm (step.ready.notRsp r (by simp))]
  have popWrites : target.Writes ([.rsp, r] : List Reg) [] mid final :=
    writes_rip (writes_trans (writes_setReg mid .rsp _) (writes_setReg _ r (value r))) mid.rip
  have whole :
    target.RunsIn (top - 8 * (start + (rest.length + 1))) (top - 8 * start)
      (rest.reverse.map .pop ++ [.pop r]) state final :=
    (step.runRest.widen (by omega) (by omega)).append
      (.cons (Instr.pop r) ([] : List Instr) mid final final
        (spIn_ofNat step.done.rsp (by omega) (by omega) (by omega)) rfl ((exec_eq _ _).trans ran)
        (.nil _ (spIn_ofNat finalRsp (by omega) (by omega) (Nat.le_refl _))))
  refine
    ⟨final, by
      rw [List.reverse_cons, List.map_append]
      exact whole, finalRsp, fun r' hr' => ?_,
      writes_mono (writes_trans step.done.writes popWrites)
        (fun x hx => by
          simp at hx ⊢
          grind)
        (by simp)⟩
  by_cases e : r' = r
  · simp [final, MachState.setReg, e]
  · exact
      (writes_kept popWrites (by simpa [e] using step.ready.notRsp r' hr')).trans
        (step.done.popped r' (by simpa [e] using hr'))

/-- Pops execute in sequence, restoring `regs.reverse` back into the registers. -/
private theorem pops_run (top : Nat) (value : Reg → BitVec 64) :
    ∀ (regs : List Reg) (start : Nat) (state : MachState),
      PopReady top start regs value state →
        ∃ final : MachState,
          target.RunsIn (top - 8 * (start + regs.length)) (top - 8 * start)
              (regs.reverse.map .pop : List Instr) state final ∧
            PopsDone top start regs value state final
  | [], start, state, ready =>
    ⟨state,
      .nil _
        (spIn_ofNat (by simpa using ready.rsp)
          (by
            have h := ready.room
            omega)
          (by simp) (Nat.le_refl _)),
      by simpa using ready.rsp, (fun _ h => nomatch h),
      writes_mono (Writes.refl _) (fun _ h => nomatch h) (by simp)⟩
  | r :: rest, start, state, ready => by
    have room := ready.room
    simp only [List.length_cons] at room
    obtain ⟨mid, runRest, done⟩ :=
      pops_run top value rest (start + 1) state
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using ready.rsp, fun r' hr' =>
          ready.notRsp r' (by simp [hr']), by omega, fun i h => by
          have hload := ready.loads (i + 1) (by simpa using h)
          rwa [show start + (i + 1) + 1 = start + 1 + i + 1 by omega] at hload, ready.defined⟩
    exact pop_step ⟨ready, runRest, done⟩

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

/-- What `enter` leaves. This is proof-only evidence. -/
private structure HeadDone (frame : Frame) (top : Nat) (entry headed : MachState) : Prop where
  /-- `rsp` is the body's -/
  rsp : headed.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- `rbp` holds a value -/
  rbp : (headed.regs .rbp).isSome
  /-- only `rsp`, `rbp` and the pushed words are written -/
  writes :
    target.Writes ([.rsp, .rbp] : List Reg)
      ((List.range' 2 (frame.savedRegs.length + 1)).map (top - 8 * ·)) entry headed
  /-- the register pushed `i`-th reads back from its place -/
  loads :
    ∀ i (h : i < (Reg.rbp :: frame.savedRegs).length),
      headed.loadAt 8 (top - 8 * (1 + i + 1)) =
        some (some ((entry.regs (Reg.rbp :: frame.savedRegs)[i]).getD 0))

/-- Outcome of pushing `rbp` and linking the frame pointer `mov rbp, rsp`. This is proof-only
evidence. -/
private structure FrameLinkOut (frame : Frame) (top : Nat) (entry framed : MachState) : Prop where
  /-- the `push rbp` and `mov rbp, rsp` prefix runs within the frame bounds -/
  runs : target.RunsIn (top - frame.stackBytes) top [.push .rbp, .movRR .rbp .rsp] entry framed
  /-- `rbp` holds the frame pointer `top - 16` -/
  rbp : framed.regs .rbp = some (BitVec.ofNat 64 (top - 16))
  /-- only `rsp`, `rbp`, and the saved `rbp` slot are modified -/
  writes : target.Writes ([.rsp, .rbp] : List Reg) [top - 16] entry framed
  /-- the saved `rbp` word reads back from `top - 16` -/
  rbpLoaded : framed.loadAt 8 (top - 16) = some (some ((entry.regs .rbp).getD 0))
  /-- `framed` is ready to push `frame.savedRegs` -/
  savedReady : PushReady top 2 frame.savedRegs (fun r => (entry.regs r).getD 0) framed

/-- `EnterReady` supplies the `PushReady` preconditions for pushing `rbp` at slot index 1. -/
private theorem head_link_pushRbp_ready {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    PushReady top 1 [.rbp] (fun r => (entry.regs r).getD 0) entry := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  exact
    ⟨by simpa using ready.rsp, fun r hr =>
      ready.value r
        (by
          simp at hr
          simp [hr]),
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

/-- Pushing `rbp` and copying `rsp` into `rbp` establishes the frame link and prepares for pushing
callee-saved registers. -/
private theorem head_link_step {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∃ framed : MachState, FrameLinkOut frame top entry framed := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  obtain ⟨pushed, pushRbp⟩ :=
    pushes_run top (fun r => (entry.regs r).getD 0) [.rbp] 1 entry (head_link_pushRbp_ready ready)
  have rbpRsp : pushed.regs .rsp = some (BitVec.ofNat 64 (top - 16)) := by
    simpa using pushRbp.popReady.rsp
  let framed : MachState :=
    { pushed.setReg .rbp (BitVec.ofNat 64 (top - 16)) with rip := pushed.rip }
  have movWrites : target.Writes ([.rbp] : List Reg) [] pushed framed :=
    writes_rip (writes_setReg _ _ _) _
  have runMov :=
    (straight_of_run (code := [.movRR .rbp .rsp]) (final := framed) (by decide)
          (by simp [framed, execPlain, rbpRsp])).runsIn
      (spIn_ofNat rbpRsp (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have framedDefined := movWrites.defined (pushRbp.writes.defined ready.defined)
  refine
    ⟨framed,
      { runs :=
          (pushRbp.runs.widen
                (by
                  simp
                  omega)
                (by omega)).append
            (runMov.widen (by omega) (by omega))
        rbp := by simp [framed, MachState.setReg]
        writes := writes_mono (writes_trans pushRbp.writes movWrites) (by simp) (by simp)
        rbpLoaded := by
          rw [loadAt_writes ⟨movWrites, pushRbp.writes.defined ready.defined⟩ (by simp)]
          exact pushRbp.popReady.loads 0 (by simp)
        savedReady :=
          ⟨(writes_kept movWrites (by decide)).trans rbpRsp, fun r hr => by
            obtain ⟨ne, ne'⟩ :=
              (by decide : ∀ r ∈ calleeSaved, r ≠ .rsp ∧ r ≠ .rbp) r (ready.saved r hr)
            exact
              ⟨ne,
                ((writes_kept movWrites (by simpa using ne')).trans
                      (writes_kept pushRbp.writes (by simpa using ne))).trans
                  (ready.value r (by simp [hr])).2⟩,
            ⟨by omega, room.2⟩,
            (SelTarget.access_of_regions (movWrites.regions.trans pushRbp.writes.regions) _
                  _).2.trans
              (SelTarget.writable_sub ready.writable (by omega) (by omega)),
            framedDefined⟩ }⟩

/-- The prologue head pushes `rbp`, sets `rbp := rsp`, pushes the saved registers, and reserves
the frame body. -/
private theorem head_run {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∃ headed : MachState,
      target.RunsIn (top - frame.stackBytes) top (enter frame) entry headed ∧
        HeadDone frame top entry headed := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  obtain ⟨framed, link⟩ := head_link_step ready
  obtain ⟨all, pushSaved⟩ :=
    pushes_run top (fun r => (entry.regs r).getD 0) frame.savedRegs 2 framed link.savedReady
  obtain ⟨headed, subOut⟩ :=
    adjust_run (op := .sub) (bytes := frame.bodyBytes) (b := top - frame.stackBytes)
      pushSaved.popReady.rsp
      (by
        simp [AluOp.eval]
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_sub]
              omega))
      (by omega)
  refine
    ⟨headed,
      (link.runs.append (pushSaved.runs.widen (by omega) (by omega))).append
        (subOut.runs _ _ (spIn_ofNat pushSaved.popReady.rsp (by omega) (by omega) (by omega))
          (spIn_ofNat subOut.rsp (by omega) (Nat.le_refl _) (by omega))),
      subOut.rsp, by
      rw [writes_kept subOut.writes (by decide), writes_kept pushSaved.writes (by decide), link.rbp]
      rfl,
      writes_mono (writes_trans (writes_trans link.writes pushSaved.writes) subOut.writes) (by simp)
        (fun _ h => by
          simp only [List.append_nil, List.mem_append, List.mem_singleton] at h
          exact
            h.elim (fun h => List.mem_cons.mpr (.inl (by simpa using h)))
              (fun h => List.mem_cons_of_mem _ h)),
      fun i h => ?_⟩
  rw [loadAt_writes ⟨subOut.writes, pushSaved.writes.defined link.savedReady.defined⟩ (by simp)]
  cases i with
  | zero =>
    rw [loadAt_writes ⟨pushSaved.writes, link.savedReady.defined⟩
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          simp at hi
          omega)]
    exact link.rbpLoaded
  | succ i =>
    rw [show 1 + (i + 1) + 1 = 2 + i + 1 by omega]
    exact pushSaved.popReady.loads i (by simpa using h)

/-- Named outcome of running `enter frame` from `state` to `headed`. This is proof-only
evidence. -/
private structure EnterRunsOut (frame : Frame) (top : Nat) (state headed : MachState) : Prop where
  /-- `enter frame` executes within the frame bounds -/
  runs : target.RunsIn (top - frame.stackBytes) top (enter frame) state headed
  /-- `rsp` sits at the bottom of the frame -/
  rsp : headed.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- `rbp` holds a defined word -/
  rbp : (headed.regs .rbp).isSome
  /-- registers other than `rsp` and `rbp` are preserved -/
  keptRegs : ∀ r : Reg, r ≠ .rsp → r ≠ .rbp → headed.regs r = state.regs r
  /-- defined registers remain defined -/
  defRegs : ∀ r : Reg, (state.regs r).isSome → (headed.regs r).isSome
  /-- bytes outside the saved-register region are unchanged -/
  bytes :
    ∀ a,
      inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes) a =
          false →
        headed.mem.bytes a = state.mem.bytes a
  /-- memory regions are unchanged -/
  regions : headed.mem.regions = state.mem.regions
  /-- every byte in `headed` is defined -/
  defined : ∀ a, headed.undef a = false
  /-- world state is unchanged -/
  world : headed.world = state.world
  /-- exit status is unchanged -/
  exitStatus : headed.exitStatus = state.exitStatus

/-- Concrete-type body of `enter_runs` derived from `EnterReady`. -/
private theorem enter_runs_out {frame : Frame} {state : MachState} {top : Nat}
    (ready : EnterReady frame top state) :
    ∃ headed : MachState, EnterRunsOut frame top state headed := by
  obtain ⟨headed, ran, done⟩ := head_run ready
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  have hwbT : target.wordBytes = 8 := rfl
  refine
    ⟨headed, ran, done.rsp, done.rbp, fun r ne ne' => writes_kept done.writes (by simp [ne, ne']),
      done.writes.defRegs, fun a out => done.writes.bytes a fun w hw => ?_, done.writes.regions,
      done.writes.defined ready.defined, done.writes.world, done.writes.exitStatus⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  rw [stack] at out
  simp [inRange] at out hi
  omega

/-- The prologue head satisfies `SelTarget.EnterRuns`. -/
public theorem enter_runs : target.EnterRuns := by
  intro frame state top retAddr hwb rsp _ fits room _ writable defined kept saved
  obtain ⟨headed, out⟩ := enter_runs_out ⟨rsp, ⟨room, fits⟩, writable, defined, kept, saved, hwb⟩
  exact
    ⟨headed, out.runs, out.rsp, out.rbp, fun r ne ne' _ => out.keptRegs r ne ne', out.defRegs,
      out.bytes, out.regions, out.defined, out.world, out.exitStatus⟩

/-- Preconditions linking a body exit state to the `HeadDone` record produced by `enter`. This is
proof-only evidence. -/
private structure LeaveStateReady (frame : Frame) (top : Nat) (entry headed state : MachState) :
    Prop where
  /-- the entry satisfied `EnterReady` -/
  enterReady : EnterReady frame top entry
  /-- `enter` produced `headed` with `HeadDone` -/
  headDone : HeadDone frame top entry headed
  /-- `rsp` at exit is at the bottom of the frame -/
  stateRsp : state.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- the saved-register region of the frame agrees with `headed` -/
  bytes :
    ∀ a,
      inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes) a =
          true →
        state.mem.bytes a = headed.mem.bytes a
  /-- memory regions match `entry` -/
  regions : state.mem.regions = entry.mem.regions
  /-- no byte is undefined in `state` -/
  defined : ∀ a, state.undef a = false

/-- Outcome of running `leave` from a body exit state matching `HeadDone`. This is proof-only
evidence. -/
private structure LeaveOut (frame : Frame) (top : Nat) (entry state next : MachState) : Prop where
  /-- `leave frame` executes within the frame bounds -/
  runs : target.RunsIn (top - frame.stackBytes) top (leave frame) state next
  /-- `rsp` returns to the return-address slot -/
  rsp : next.regs .rsp = some (BitVec.ofNat 64 (top - 8))
  /-- the return address at `rsp` matches `entry` -/
  retLoad : next.load 8 (Sel.slotMem 0) = entry.load 8 (Sel.slotMem 0)
  /-- `rbp` and every saved register regain their entry values -/
  restored : ∀ r ∈ Reg.rbp :: frame.savedRegs, next.regs r = entry.regs r
  /-- only `rsp`, `rbp`, and saved registers are written -/
  writes : target.Writes (Reg.rsp :: Reg.rbp :: frame.savedRegs : List Reg) [] state next

/-- Saved-register words in `state` match `headed` across the saved-register area of the frame. -/
private theorem leave_load_same {frame : Frame} {top a : Nat} {entry headed state : MachState}
    (lr : LeaveStateReady frame top entry headed state)
    (lo : top - 8 * (frame.savedRegs.length + 2) ≤ a) (hi : a + 8 ≤ top) :
    state.loadAt 8 a = headed.loadAt 8 a := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, lr.enterReady.wordBytes]
  have room := lr.enterReady.room
  rw [stack] at room
  exact
    loadAt_congr (lr.regions.trans lr.headDone.writes.regions.symm)
      (fun i _ =>
        lr.bytes _
          (by
            simp [inRange, stack]
            omega))
      (fun i _ => (lr.defined _).trans (lr.headDone.writes.defined lr.enterReady.defined _).symm)

/-- Running `leave` releases the frame body and pops the saved registers back to their entry
values. -/
private theorem leave_body {frame : Frame} {top : Nat} {entry headed state : MachState}
    (lr : LeaveStateReady frame top entry headed state) :
    ∃ next : MachState, LeaveOut frame top entry state next := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, lr.enterReady.wordBytes]
  have room := lr.enterReady.room
  rw [stack] at room
  have savedLen : (Reg.rbp :: frame.savedRegs).length = frame.savedRegs.length + 1 := rfl
  obtain ⟨released, addOut⟩ :=
    adjust_run (op := .add) (bytes := frame.bodyBytes) (b :=
      top - 8 * (1 + (Reg.rbp :: frame.savedRegs).length)) lr.stateRsp
      (by
        simp [AluOp.eval]
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_add, stack]
              omega))
      (by omega)
  obtain ⟨next, runPops, popsDone⟩ :=
    pops_run top (fun r => (entry.regs r).getD 0) (Reg.rbp :: frame.savedRegs) 1 released
      ⟨addOut.rsp, fun r hr => (lr.enterReady.value r hr).1, ⟨by omega, room.2⟩, fun i h => by
        rw [loadAt_writes ⟨addOut.writes, lr.defined⟩ (by simp),
          leave_load_same lr (by omega) (by omega)]
        exact lr.headDone.loads i h, addOut.writes.defined lr.defined⟩
  have writes := writes_trans addOut.writes popsDone.writes
  have nextRsp : next.regs .rsp = some (BitVec.ofNat 64 (top - 8)) := by simpa using popsDone.rsp
  have leaveEq :
    leave frame =
      (if frame.bodyBytes = 0 then [] else [.aluRI .add .rsp frame.bodyBytes]) ++
        ((Reg.rbp :: frame.savedRegs).reverse.map .pop : List Instr) := by
    simp [leave]
  refine
    ⟨next,
      { runs := by
          rw [leaveEq]
          exact
            (addOut.runs _ _ (spIn_ofNat lr.stateRsp (by omega) (Nat.le_refl _) (by omega))
                  (spIn_ofNat addOut.rsp (by omega) (by omega) (by omega))).append
              (runPops.widen (by omega) (by omega))
        rsp := nextRsp
        retLoad := by
          rw [load_rsp nextRsp (by omega), load_rsp lr.enterReady.rsp (by omega),
            loadAt_writes ⟨writes, lr.defined⟩ (by simp), leave_load_same lr (by omega) (by omega),
            loadAt_writes ⟨lr.headDone.writes, lr.enterReady.defined⟩
              (fun w hw => by
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                simp at hi
                omega)]
        restored := fun r hr => (popsDone.popped r hr).trans (lr.enterReady.value r hr).2.symm
        writes := writes_mono writes (by simp) (by simp) }⟩

/-- The epilogue satisfies `SelTarget.LeaveRuns`, restoring the words `HeadDone.loads` records. -/
public theorem leave_runs : target.LeaveRuns := by
  intro frame entry headed state top retAddr hwb rsp fits room _ writable defined kept saved ret ran
    stateRsp bytes regions stateDefined
  have ready : EnterReady frame top entry :=
    ⟨rsp, ⟨room, fits⟩, writable, defined, kept, saved, hwb⟩
  obtain ⟨headed', ran', done⟩ := head_run ready
  obtain rfl := ran.det ran'
  obtain ⟨next, out⟩ := leave_body ⟨ready, done, stateRsp, bytes, regions, stateDefined⟩
  exact
    ⟨next, out.runs, out.rsp, out.retLoad.trans ret, out.restored, fun (r : Reg) ne notSaved _ _ =>
      writes_kept out.writes
        (by
          have h1 : r ≠ .rsp := ne
          have h2 : r ∉ Reg.rbp :: frame.savedRegs := notSaved
          simp [h1, h2]),
      writes_mem out.writes, out.writes.defined stateDefined, out.writes.world,
      out.writes.exitStatus⟩

end Millipede.X64.Sel
