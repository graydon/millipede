module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's prologue head and epilogue

`enter_runs` and `leave_runs` prove the fields of `SelTarget.Patterns` for `enter` and `leave`
using `Backend.MachRun.SpRun` and the unified `RegStackLoop` combinator `regStackLoop_run`
covering both `pushes_run` and `pops_run`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some loadAt_congr loadAt_stored_same8)
open Millipede.Backend.SelTarget (Writes)

/-! ## Stack-pointer, memory, and `RegStackLoop` tools -/

/-- `rsp` holding a number between the bounds lies in `SpIn`. -/
public theorem spIn_ofNat {low high n : Nat} {state : MachState}
    (held : state.regs .rsp = some (BitVec.ofNat 64 n)) (fits : n < 2 ^ 64) (lo : low ≤ n)
    (hi : n ≤ high) : target.SpIn low high state :=
  ⟨_, held, by
    simp only [target, BitVec.toNat_ofNat]
    omega, by
    simp only [target, BitVec.toNat_ofNat]
    omega⟩

/-- Preconditions guaranteeing an 8-byte load at `addr` is unaffected by writing `words`. This is
proof-only evidence. -/
private structure LoadAtApart (words : List Nat) (state : MachState) (addr : Nat) : Prop where
  /-- every byte in `state` is defined -/
  defined : ∀ b, state.undef b = false
  /-- every written word is disjoint from `[addr, addr + 8)` -/
  apart : ∀ w ∈ words, w + 8 ≤ addr ∨ addr + 8 ≤ w

/-- A load apart from the words a run writes, with all bytes defined, reads what it read before. -/
private theorem loadAt_writes {regs : List Reg} {words : List Nat} {state next : MachState}
    {a : Nat} (writes : target.Writes regs words state next) (ready : LoadAtApart words state a) :
    next.loadAt 8 a = state.loadAt 8 a :=
  loadAt_congr writes.regions
    (fun _ _ =>
      writes.bytes _ fun w hw => by
        have h := ready.apart w hw
        have hwb : target.wordBytes = 8 := rfl
        rw [hwb]
        omega)
    (fun i _ => (writes.defined ready.defined (a + i)).trans (ready.defined (a + i)).symm)

/-- The word a return finds is the one at `rsp`. -/
private theorem load_rsp {state : MachState} {a : Nat}
    (held : state.regs .rsp = some (BitVec.ofNat 64 a)) (fits : a < 2 ^ 64) :
    state.load 8 (Sel.slotMem 0) = (state.loadAt 8 a).bind id := by
  simp [MachState.load, MachState.addr, Sel.slotMem, held, Nat.mod_eq_of_lt fits]
  rfl

/-- Hypotheses for lifting one plain instruction step into `SpRun`. This is proof-only
evidence. -/
private structure SingleSpStep (instr : Instr) (frame : SpFrame Reg) (state next : MachState) :
    Prop where
  /-- the instruction has plain control flow -/
  plain : ctlOf instr = .plain
  /-- executing the instruction steps `state` to `next` -/
  exec : execPlain state state.rip instr = some next
  /-- `rsp` lies in `frame` before the step -/
  spIn : target.SpIn frame.lo frame.hi state
  /-- `rsp` lies in `frame` after the step -/
  spOut : target.SpIn frame.lo frame.hi next
  /-- the step writes only `frame`'s registers and words -/
  writes : target.Writes frame.regs frame.words state next

/-- Lifts a single plain instruction step into `SpRun`. -/
private theorem spRun_single {instr : Instr} {frame : SpFrame Reg} {state next : MachState}
    (step : SingleSpStep instr frame state next) : SpRun target [instr] frame state next :=
  ⟨.cons instr ([] : List Instr) state next next step.spIn step.plain
      ((exec_eq _ _).trans step.exec) (.nil _ step.spOut),
    step.writes⟩

/-- Preconditions for adjusting `rsp` by `bytes` from `a` to `b` via `op`. This is proof-only
evidence. -/
private structure AdjustReady (op : AluOp) (bytes a b : Nat) (state : MachState) : Prop where
  /-- `rsp` holds `a` at entry -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 a)
  /-- `a` fits in 64 bits -/
  aFits : a < 2 ^ 64
  /-- `b` fits in 64 bits -/
  bFits : b < 2 ^ 64
  /-- a zero adjustment leaves `a = b` -/
  zeroEq : bytes = 0 → a = b
  /-- `op` maps `(a, bytes)` to `b` -/
  eval : (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).value = some (BitVec.ofNat 64 b)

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
              (spIn_ofNat ready.rsp ready.aFits (Nat.min_le_left ..) (Nat.le_max_left ..))).weaken
          ⟨Nat.le_refl _, Nat.le_refl _, by simp, by simp⟩,
        by rw [ready.rsp, ready.zeroEq h0]⟩
  · simp only [h0, ↓reduceIte]
    let final : MachState :=
      { state.setReg .rsp (BitVec.ofNat 64 b) with
        flags := (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).flags, rip := state.rip }
    have hspFinal : final.regs .rsp = some (BitVec.ofNat 64 b) := by simp [final, MachState.setReg]
    exact
      ⟨final,
        spRun_single
          ⟨rfl, by simp [execPlain, ready.rsp, ready.eval, final],
            spIn_ofNat ready.rsp ready.aFits (Nat.min_le_left ..) (Nat.le_max_left ..),
            spIn_ofNat hspFinal ready.bFits (Nat.min_le_right ..) (Nat.le_max_right ..),
            writes_ripFlags (writes_setReg _ _ _) _ _⟩,
        hspFinal⟩

/-- Footprint and bound widening obligations for joining two adjacent `SpRun` frames into `f`. This
is proof-only evidence. -/
private structure StackJoinOk (f1 f2 f : SpFrame Reg) : Prop where
  /-- combined lower bound fits in `f.lo` -/
  lo : f.lo ≤ min f1.lo f2.lo
  /-- combined upper bound fits in `f.hi` -/
  hi : max f1.hi f2.hi ≤ f.hi
  /-- first frame's written registers lie in `f.regs` -/
  regs1 : ∀ r ∈ f1.regs, r ∈ f.regs
  /-- second frame's written registers lie in `f.regs` -/
  regs2 : ∀ r ∈ f2.regs, r ∈ f.regs
  /-- first frame's written words lie in `f.words` -/
  words1 : ∀ w ∈ f1.words, w ∈ f.words
  /-- second frame's written words lie in `f.words` -/
  words2 : ∀ w ∈ f2.words, w ∈ f.words

/-- Composes two adjacent `SpRun`s and widens the joined footprint into `f`. -/
private theorem spRun_stackJoin {c1 c2 : List Instr} {f1 f2 f : SpFrame Reg} {s m e : MachState}
    (r1 : SpRun target c1 f1 s m) (r2 : SpRun target c2 f2 m e) (ok : StackJoinOk f1 f2 f) :
    SpRun target (c1 ++ c2) f s e :=
  (r1.append r2).weaken
    ⟨ok.lo, ok.hi, fun _ h => (List.mem_append.mp h).elim (ok.regs1 _) (ok.regs2 _), fun _ h =>
      (List.mem_append.mp h).elim (ok.words1 _) (ok.words2 _)⟩

/-- Arithmetic bounds joining `[top - 8 * (st + 1), top - 8 * st]` with
`[top - 8 * (st + 1 + n), top - 8 * (st + 1)]` in either order. -/
private theorem stack_join_bounds (top st n : Nat) :
    (top - 8 * (st + (n + 1)) ≤ min (top - 8 * (st + 1)) (top - 8 * (st + 1 + n)) ∧
        max (top - 8 * st) (top - 8 * (st + 1)) ≤ top - 8 * st) ∧
      (top - 8 * (st + (n + 1)) ≤ min (top - 8 * (st + 1 + n)) (top - 8 * (st + 1)) ∧
        max (top - 8 * (st + 1)) (top - 8 * st) ≤ top - 8 * st) := by
  omega

/-- Splits writability of `n + 1` stack words below `top - 8 * st` into the first word and the
remaining `n` words below it. -/
private theorem writable_split_word {mem : Memory} {top st n : Nat}
    (hroom : 8 * (st + (n + 1)) ≤ top)
    (hwr : mem.writable (top - 8 * (st + (n + 1))) (8 * (n + 1)) = true) :
    mem.writable (top - 8 * (st + 1)) 8 = true ∧
      mem.writable (top - 8 * (st + 1 + n)) (8 * n) = true :=
  ⟨SelTarget.writable_sub hwr (by omega) (by omega),
    SelTarget.writable_sub hwr (by omega) (by omega)⟩

/-- Specification of a register-stack `SpRun` loop emitting one instruction per register in either
forward (`push`) or reverse (`pop`) order. This is data. -/
private structure RegStackLoop where
  /-- single instruction emitted for each register -/
  instrOf : Reg → Instr
  /-- `false` runs `regs.map instrOf`; `true` runs `regs.reverse.map instrOf` -/
  rev : Bool
  /-- stack-pointer interval and write footprint for `(start, regs)` -/
  frame : Nat → List Reg → SpFrame Reg
  /-- loop precondition on `(start, regs, state)` -/
  pre : Nat → List Reg → MachState → Prop
  /-- loop postcondition on `(start, regs, state)` -/
  post : Nat → List Reg → MachState → Prop

/-- Instruction sequence emitted by `loop` for `regs`. -/
private def RegStackLoop.code (loop : RegStackLoop) (regs : List Reg) : List Instr :=
  (if loop.rev then regs.reverse else regs).map loop.instrOf

/-- Inductive base and step obligations for `regStackLoop_run`. This is proof-only evidence. -/
private structure RegStackLoopOk (loop : RegStackLoop) : Prop where
  /-- empty register list satisfies `SpIn` and `post` immediately -/
  base :
    ∀ start s,
      loop.pre start [] s →
        target.SpIn (loop.frame start []).lo (loop.frame start []).hi s ∧ loop.post start [] s
  /-- non-empty step composes the per-register instruction with the tail induction hypothesis -/
  cons :
    ∀ start r rest s,
      loop.pre start (r :: rest) s →
        (∀ s',
          loop.pre (start + 1) rest s' →
            ∃ final,
              SpRun target (loop.code rest) (loop.frame (start + 1) rest) s' final ∧
                loop.post (start + 1) rest final) →
        ∃ final,
          SpRun target (loop.code (r :: rest)) (loop.frame start (r :: rest)) s final ∧
            loop.post start (r :: rest) final

/-- Unified `RegStackLoop` combinator shared by `pushes_run` and `pops_run`. -/
private theorem regStackLoop_run {loop : RegStackLoop} {start : Nat} {regs : List Reg}
    {state : MachState} (ok : RegStackLoopOk loop) (hpre : loop.pre start regs state) :
    ∃ final,
      SpRun target (loop.code regs) (loop.frame start regs) state final ∧
        loop.post start regs final := by
  induction regs generalizing start state with
  | nil =>
    obtain ⟨hsp, hpost⟩ := ok.base start state hpre
    have hnil : loop.code [] = [] := by cases h : loop.rev <;> simp [RegStackLoop.code, h]
    rw [hnil]
    exact
      ⟨state,
        (SpRun.refl hsp).weaken
          ⟨Nat.le_refl _, Nat.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
        hpost⟩
  | cons r rest ih => exact ok.cons start r rest state hpre fun _ h => ih h

/-! ## Single-register push/pop steps and loops -/

/-- Machine state reached after executing one `push` storing `val` at `top - 8 * (start + 1)`. -/
private def pushNext (top start : Nat) (val : BitVec 64) (state : MachState) : MachState :=
  {
    stored (state.setReg .rsp (BitVec.ofNat 64 (top - 8 * (start + 1)))) 8 (top - 8 * (start + 1))
      val with
    rip := state.rip }

/-- Preconditions for executing a single `push r` at stack index `start`. This is proof-only
evidence. -/
private structure PushStepReady (top start : Nat) (r : Reg) (val : BitVec 64) (state : MachState) :
    Prop where
  /-- `rsp` sits at `top - 8 * start` -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- register `r` holds `val` -/
  held : state.regs r = some val
  /-- there is room below `top` for `start + 1` words -/
  room : 8 * (start + 1) ≤ top
  /-- `top` fits in 64 bits -/
  fits : top < 2 ^ 64
  /-- the destination stack word is writable -/
  writable : state.mem.writable (top - 8 * (start + 1)) 8 = true

/-- Executing a single `push r` lowers `rsp` by 8 bytes, writes `val` to the new stack word, and
produces an `SpRun` over `[top - 8 * (start + 1), top - 8 * start]`. -/
private theorem push_step_run {top start : Nat} {r : Reg} {val : BitVec 64} {state : MachState}
    (ready : PushStepReady top start r val state) :
    SpRun target [.push r] ⟨top - 8 * (start + 1), top - 8 * start, [.rsp], [top - 8 * (start + 1)]⟩
      state (pushNext top start val state) := by
  have hroom := ready.room
  have hlt := ready.fits
  have hfirstRsp :
    (pushNext top start val state).regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1))) := by
    simp [pushNext, stored, MachState.setReg, MachState.markBytes]
  have sub : BitVec.ofNat 64 (top - 8 * start) - 8 = BitVec.ofNat 64 (top - 8 * (start + 1)) :=
    BitVec.eq_of_toNat_eq
      (by
        simp [BitVec.toNat_sub]
        omega)
  exact
    spRun_single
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
        spIn_ofNat hfirstRsp (by omega) (Nat.le_refl _)
          (by
            dsimp only
            omega),
        writes_ripFlags (writes_setReg _ _ _ |>.trans (writes_stored _ _ _)) _ state.flags⟩

/-- Machine state reached after executing one `pop r` loading `val` from
`top - 8 * (start + 1)`. -/
private def popNext (top start : Nat) (r : Reg) (val : BitVec 64) (mid : MachState) : MachState :=
  { (mid.setReg .rsp (BitVec.ofNat 64 (top - 8 * start))).setReg r val with rip := mid.rip }

/-- Preconditions for executing a single `pop r` at stack index `start`. This is proof-only
evidence. -/
private structure PopStepReady (top start : Nat) (r : Reg) (val : BitVec 64) (mid : MachState) :
    Prop where
  /-- `rsp` sits at `top - 8 * (start + 1)` -/
  rsp : mid.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1)))
  /-- the word at `top - 8 * (start + 1)` holds `val` -/
  loaded : mid.loadAt 8 (top - 8 * (start + 1)) = some (some val)
  /-- the popped register is not `rsp` -/
  notRsp : r ≠ .rsp
  /-- there is room below `top` for `start + 1` words -/
  room : 8 * (start + 1) ≤ top
  /-- `top` fits in 64 bits -/
  fits : top < 2 ^ 64

/-- Executing a single `pop r` raises `rsp` by 8 bytes, loads `val` into `r`, and produces an
`SpRun` over `[top - 8 * (start + 1), top - 8 * start]`. -/
private theorem pop_step_run {top start : Nat} {r : Reg} {val : BitVec 64} {mid : MachState}
    (ready : PopStepReady top start r val mid) :
    SpRun target [.pop r] ⟨top - 8 * (start + 1), top - 8 * start, [.rsp, r], []⟩ mid
      (popNext top start r val mid) := by
  have hroom := ready.room
  have hlt := ready.fits
  have add : BitVec.ofNat 64 (top - 8 * (start + 1)) + 8 = BitVec.ofNat 64 (top - 8 * start) :=
    BitVec.eq_of_toNat_eq
      (by
        simp [BitVec.toNat_add]
        omega)
  have finalRsp :
    (popNext top start r val mid).regs .rsp = some (BitVec.ofNat 64 (top - 8 * start)) := by
    simp [popNext, MachState.setReg, Ne.symm ready.notRsp]
  exact
    spRun_single
      ⟨rfl, by
        simp only [popNext, execPlain, MachState.pop, ready.rsp, ready.loaded, add,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64), MachState.setRegOpt,
          MachState.setReg],
        spIn_ofNat ready.rsp (by omega) (Nat.le_refl _)
          (by
            dsimp only
            omega),
        spIn_ofNat finalRsp (by omega)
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

/-- Pushes execute as an `SpRun` via `regStackLoop_run`, writing only `rsp` and the pushed words,
and leave the state ready for the pops that undo them. -/
private theorem pushes_run {top start : Nat} {value : Reg → BitVec 64} {regs : List Reg}
    {state : MachState} (ready : PushReady top start regs value state) :
    ∃ final : MachState,
      SpRun target (regs.map .push)
          ⟨top - 8 * (start + regs.length), top - 8 * start, [.rsp],
            (List.range' (start + 1) regs.length).map (top - 8 * ·)⟩
          state final ∧
        PopReady top start regs value final := by
  let loop : RegStackLoop :=
    ⟨.push, false, fun st rs =>
      ⟨top - 8 * (st + rs.length), top - 8 * st, [.rsp],
        (List.range' (st + 1) rs.length).map (top - 8 * ·)⟩,
      fun st rs s => PushReady top st rs value s, fun st rs s => PopReady top st rs value s⟩
  refine regStackLoop_run (loop := loop) ⟨?_, ?_⟩ ready
  · intro st s h
    exact
      ⟨spIn_ofNat h.rsp (Nat.lt_of_le_of_lt (Nat.sub_le ..) h.room.2) (by simp [loop])
          (Nat.le_refl _),
        ⟨by simpa using h.rsp, (fun _ hm => nomatch hm), h.room, (fun _ hi => nomatch hi),
          h.defined⟩⟩
  · intro st r rest s h ih
    have hr : 8 * (st + (rest.length + 1)) ≤ top ∧ top < 2 ^ 64 := h.room
    obtain ⟨hwr1, hwrTail⟩ := writable_split_word hr.1 h.writable
    have r1 :=
      push_step_run (top := top) (start := st) (r := r) (val := value r)
        ⟨h.rsp, (h.held r (by simp)).2, by omega, hr.2, hwr1⟩
    obtain ⟨final, rTail, pTail⟩ :=
      ih _
        ⟨by simp [pushNext, MachState.setReg], fun r' hr' =>
          ⟨(h.held r' (by simp [hr'])).1,
            (r1.writes.regs r' fun hm =>
                  (h.held r' (by simp [hr'])).1 (List.mem_singleton.mp hm)).trans
              (h.held r' (by simp [hr'])).2⟩,
          ⟨by omega, hr.2⟩, (SelTarget.access_of_regions r1.writes.regions _ _).2.trans hwrTail,
          r1.writes.defined h.defined⟩
    have hb := (stack_join_bounds top st rest.length).1
    refine
      ⟨final,
        spRun_stackJoin r1 rTail
          ⟨hb.1, hb.2, fun _ => id, fun _ => id, fun _ hw =>
            List.mem_cons.mpr (.inl (List.mem_singleton.mp hw)), fun _ hw =>
            List.mem_cons_of_mem _ (by simpa [loop, List.range'_succ] using hw)⟩,
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using pTail.rsp, fun r' hr' => (h.held r' hr').1,
          h.room, fun i hi => ?_, pTail.defined⟩⟩
    cases i with
    | zero =>
      rw [loadAt_writes rTail.writes
          ⟨r1.writes.defined h.defined, fun w hw => by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
            simp at hj
            omega⟩]
      exact loadAt_stored_same8 _ _ hwr1
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using pTail.loads i (by simpa using hi)

/-- Post-state predicate for `pops_run` recording the raised `rsp` and each popped register's
value. This is proof-only evidence. -/
private structure PopsPost (top start : Nat) (regs : List Reg) (value : Reg → BitVec 64)
    (final : MachState) : Prop where
  /-- `rsp` is raised by a word per pop -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- each popped register holds its value -/
  popped : ∀ r ∈ regs, final.regs r = some (value r)

/-- Pops execute as an `SpRun` via `regStackLoop_run`, restoring `regs.reverse` back into the
registers. -/
private theorem pops_run {top start : Nat} {value : Reg → BitVec 64} {regs : List Reg}
    {state : MachState} (ready : PopReady top start regs value state) :
    ∃ final : MachState,
      SpRun target (regs.reverse.map .pop)
          ⟨top - 8 * (start + regs.length), top - 8 * start, Reg.rsp :: regs, []⟩ state final ∧
        PopsPost top start regs value final := by
  let loop : RegStackLoop :=
    ⟨.pop, true, fun st rs => ⟨top - 8 * (st + rs.length), top - 8 * st, Reg.rsp :: rs, []⟩,
      fun st rs s => PopReady top st rs value s, fun st rs s => PopsPost top st rs value s⟩
  refine regStackLoop_run (loop := loop) ⟨?_, ?_⟩ ready
  · intro st s h
    exact
      ⟨spIn_ofNat (by simpa using h.rsp) (Nat.lt_of_le_of_lt (Nat.sub_le ..) h.room.2)
          (by simp [loop]) (Nat.le_refl _),
        ⟨by simpa using h.rsp, fun _ hm => nomatch hm⟩⟩
  · intro st r rest s h ih
    have hr : 8 * (st + (rest.length + 1)) ≤ top ∧ top < 2 ^ 64 := h.room
    obtain ⟨mid, rRest, pRest⟩ :=
      ih s
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using h.rsp, fun r' hr' =>
          h.notRsp r' (List.mem_cons_of_mem _ hr'), ⟨by omega, hr.2⟩, fun i hi => by
          rw [show st + 1 + i + 1 = st + (i + 1) + 1 by omega]
          exact h.loads (i + 1) (by simpa using hi), h.defined⟩
    have hword : mid.loadAt 8 (top - 8 * (st + 1)) = some (some (value r)) := by
      rw [loadAt_writes rRest.writes ⟨h.defined, fun _ hw => nomatch hw⟩]
      exact h.loads 0 (by simp)
    have rLast :=
      pop_step_run (top := top) (start := st) (r := r) (val := value r)
        ⟨pRest.rsp, hword, h.notRsp r (by simp), by omega, hr.2⟩
    have hcode : loop.code (r :: rest) = rest.reverse.map .pop ++ [.pop r] := by
      simp [RegStackLoop.code, loop]
    have hb := (stack_join_bounds top st rest.length).2
    refine
      ⟨_, by
        rw [hcode]
        exact
          spRun_stackJoin rRest rLast
            ⟨hb.1, hb.2, fun _ hx => by
              rcases List.mem_cons.mp hx with rfl | h2
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2), fun _ hx => by
              rcases List.mem_cons.mp hx with rfl | h2
              · exact List.mem_cons_self ..
              · rw [List.mem_singleton.mp h2]
                exact List.mem_cons_of_mem _ (List.mem_cons_self ..),
              (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩,
        ⟨by simp [popNext, MachState.setReg, Ne.symm (h.notRsp r (by simp))], fun r' hr' => ?_⟩⟩
    by_cases e : r' = r
    · simp [popNext, MachState.setReg, e]
    · exact
        (rLast.writes.regs r' fun hm =>
              (List.mem_cons.mp hm).elim (h.notRsp r' hr') fun h2 =>
                e (List.mem_singleton.mp h2)).trans
          (pRest.popped r' ((List.mem_cons.mp hr').resolve_left e))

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

/-- Post-state facts left by `[push rbp, mov rbp, rsp]`. This is proof-only evidence. -/
private structure HeadLinkPost (top : Nat) (entry framed : MachState) : Prop where
  /-- `rsp` sits 16 bytes below `top` -/
  rsp : framed.regs .rsp = some (BitVec.ofNat 64 (top - 16))
  /-- `rbp` holds the frame pointer `top - 16` -/
  rbp : framed.regs .rbp = some (BitVec.ofNat 64 (top - 16))
  /-- the saved `rbp` word reads back from `top - 16` -/
  savedRbp : framed.loadAt 8 (top - 16) = some (some ((entry.regs .rbp).getD 0))

/-- Runs `[push rbp, mov rbp, rsp]` as an `SpRun` over `[top - 16, top - 8]` directly via
`push_step_run` and `StraightRun.of_straight`. -/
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
    simp [pushed, pushNext, stored, MachState.setReg, MachState.markBytes]
  have rMov0 :=
    StraightRun.of_straight (code := [.movRR .rbp .rsp]) (rs := [.rbp]) (src := pushed) (dst :=
      { pushed.setReg .rbp (BitVec.ofNat 64 (top - 16)) with rip := pushed.rip }) rfl
      (by simp [straightExec, execPlain, rbpRsp])
  have rMov := SpRun.ofStraight rMov0 (spIn_ofNat rbpRsp (by omega) (Nat.le_refl _) (Nat.le_refl _))
  refine
    ⟨_,
      (rPush.append rMov).weaken
        ⟨by simp [SpFrame.join], by
          simp [SpFrame.join]
          omega, fun _ h => h, fun _ h => by simpa [SpFrame.join, SelFootprint.ofRegs] using h⟩,
      ⟨(rMov0.kept .rsp
              (by
                show Reg.rsp ∉ ([.rbp] : List Reg)
                decide)).trans
          rbpRsp,
        by simp [MachState.setReg], ?_⟩⟩
  rw [loadAt_writes rMov0.writes
      ⟨rPush.writes.defined ready.defined, by simp [SelFootprint.ofRegs]⟩]
  exact loadAt_stored_same8 _ _ hwrRbp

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
  have hdefFramed := rLink.writes.defined ready.defined
  obtain ⟨all, rPushSaved, popSaved⟩ :=
    pushes_run (top := top) (start := 2) (value := fun r => (entry.regs r).getD 0) (regs :=
      frame.savedRegs) (state := framed)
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
        hdefFramed⟩
  obtain ⟨headed, rSub, subRsp⟩ :=
    adjust_run (op := .sub) (bytes := frame.bodyBytes) (b := top - frame.stackBytes)
      ⟨popSaved.rsp, by omega, by omega, by omega, by
        simp [AluOp.eval]
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_sub]
              omega)⟩
  have hrbp : headed.regs .rbp = some (BitVec.ofNat 64 (top - 16)) :=
    (rSub.writes.regs .rbp (by decide : Reg.rbp ∉ ([.rsp] : List Reg))).trans
      ((rPushSaved.writes.regs .rbp (by decide : Reg.rbp ∉ ([.rsp] : List Reg))).trans hLink.rbp)
  refine
    ⟨headed,
      ((rLink.append rPushSaved).append rSub).weaken
        ⟨by
          simp only [SpFrame.join]
          omega, by
          simp only [SpFrame.join]
          omega, fun _ hx => by
          simp only [SpFrame.join, List.mem_append] at hx ⊢
          grind, fun _ hw => by
          simp only [SpFrame.join, List.append_nil, List.mem_append, List.mem_singleton] at hw
          exact
            hw.elim (fun h => List.mem_cons.mpr (.inl (by simpa using h)))
              (List.mem_cons_of_mem _)⟩,
      subRsp, by simp [hrbp], fun i h => ?_⟩
  rw [loadAt_writes rSub.writes ⟨popSaved.defined, by simp⟩]
  cases i with
  | zero =>
    rw [loadAt_writes rPushSaved.writes
        ⟨hdefFramed, fun w hw => by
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
  have stack := frame_stackBytes ready.wordBytes
  have room := ready.room
  have savedLen : (Reg.rbp :: frame.savedRegs).length = frame.savedRegs.length + 1 := rfl
  obtain ⟨released, rAdd, addRsp⟩ :=
    adjust_run (op := .add) (bytes := frame.bodyBytes) (b :=
      top - 8 * (1 + (Reg.rbp :: frame.savedRegs).length))
      ⟨bodyReady.rsp, by omega, by omega, by omega, by
        simp [AluOp.eval]
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_add, stack]
              omega)⟩
  obtain ⟨next, rPops, postPops⟩ :=
    pops_run (top := top) (start := 1) (value := fun r => (entry.regs r).getD 0) (regs :=
      Reg.rbp :: frame.savedRegs) (state := released)
      ⟨addRsp, fun r hr => (ready.value r hr).1, ⟨by omega, room.2⟩, fun i h => by
        rw [savedLen] at h
        rw [loadAt_writes rAdd.writes ⟨bodyReady.defined, by simp⟩,
          bodyReady.savedLoad _ (by omega) (by omega)]
        exact post.loads i (by omega), rAdd.writes.defined bodyReady.defined⟩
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
        omega, fun _ hx =>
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
  have hwb8 : frame.wordBytes = 8 := hwb
  have hfits : top < 2 ^ 64 := fits
  have ready : EnterReady frame top entry :=
    ⟨rsp, ⟨room, hfits⟩, writable, defined, kept, saved, hwb8⟩
  obtain ⟨headed', rHead, post⟩ := head_run ready
  obtain rfl := ran.det rHead.runs
  have stack := frame_stackBytes hwb8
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
    rw [load_rsp nextRsp (by omega), load_rsp ready.rsp (by omega),
      loadAt_writes rLeave.writes ⟨stateDefined, by simp⟩, savedLoad _ (by omega) (by omega),
      loadAt_writes rHead.writes
        ⟨defined, fun w hw => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          simp at hi
          omega⟩]
  refine
    ⟨next, rLeave.runs, nextRsp, retLoad.trans ret, fun r hr =>
      (postPops.popped r hr).trans (ready.value r hr).2.symm, fun (r : Reg) ne notSaved _ _ =>
      rLeave.writes.regs r (fun hm => (List.mem_cons.mp hm).elim ne notSaved), rLeave.writes.mem_eq,
      rLeave.writes.defined stateDefined, rLeave.writes.world, rLeave.writes.exitStatus⟩

end Millipede.X64.Sel
