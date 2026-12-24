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

/-- A run within bounds is a run: `exec` is a function. -/
private theorem run_of_runsIn {low high : Nat} {code : List target.Instr} {state final : target.State}
    (ran : target.RunsIn low high code state final) : run code state = some final := by
  induction ran with
  | nil => rfl
  | cons _ _ _ _ _ _ _ step _ ih =>
    exact
      (show (execPlain _ _ _).bind _ = _ by
        rw [show execPlain _ _ _ = _ from step]; exact ih)

/-- `rsp` holding a number between the bounds is in them. -/
public theorem spIn_ofNat {low high n : Nat} {state : MachState}
    (held : state.regs .rsp = some (BitVec.ofNat 64 n)) (fits : n < 2 ^ 64) (lo : low ≤ n)
    (hi : n ≤ high) : target.SpIn low high state :=
  ⟨_, held, by
    simp only [target, BitVec.toNat_ofNat]; omega, by
    simp only [target, BitVec.toNat_ofNat]; omega⟩

/-- A load apart from the words a run writes, all bytes defined, reads what it read before. -/
private theorem loadAt_writes {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (defined : ∀ a, state.undef a = false) {a : Nat}
    (apart : ∀ w ∈ words, w + 8 ≤ a ∨ a + 8 ≤ w) : next.loadAt 8 a = state.loadAt 8 a :=
  loadAt_congr writes.regions
    (fun _ _ =>
      writes.bytes _ fun w hw => by
        have := apart w hw; have hwb : target.wordBytes = 8 := rfl; rw [hwb]; omega)
    (fun i _ => (writes.defined defined (a + i)).trans (defined (a + i)).symm)

/-- The word a return finds is the one at `rsp`. -/
private theorem load_rsp {state : MachState} {a : Nat} (held : state.regs .rsp = some (BitVec.ofNat 64 a))
    (fits : a < 2 ^ 64) : state.load 8 (Sel.slotMem 0) = (state.loadAt 8 a).bind id := by
  simp [MachState.load, MachState.addr, Sel.slotMem, held, Nat.mod_eq_of_lt fits]; rfl

/-- Adding a number of bytes to `rsp`, or subtracting it, moves `rsp` and writes nothing else. -/
private theorem adjust_run {op : AluOp} {bytes a b : Nat} {state : MachState}
    (held : state.regs .rsp = some (BitVec.ofNat 64 a))
    (eval : (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).value = some (BitVec.ofNat 64 b))
    (zero : bytes = 0 → a = b) :
    ∃ final : MachState,
      (∀ low high,
          target.SpIn low high state →
            target.SpIn low high final →
            target.RunsIn low high (if bytes = 0 then [] else [.aluRI op .rsp bytes]) state final) ∧
        final.regs .rsp = some (BitVec.ofNat 64 b) ∧
        target.Writes ([.rsp] : List Reg) [] state final := by
  by_cases none : bytes = 0
  · exact
      ⟨state, fun _ _ h _ => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true none)]; exact .nil _ h, by rw [held, zero none],
        writes_mono (Writes.refl _) (fun _ h => nomatch h) (by simp)⟩
  refine
    ⟨{ state.setReg .rsp (BitVec.ofNat 64 b) with
        flags := (op.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 bytes)).flags, rip := state.rip },
      fun _ _ h h' => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false none)]
      exact
        .cons _ _ _ _ _ h rfl
          ((exec_eq _ _).trans
            (by
              simp [execPlain, held, eval]; rfl))
          (.nil _ h'),
      by simp [MachState.setReg], writes_ripFlags (writes_setReg _ _ _) _ _⟩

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

/-- **Pushes run**, writing only `rsp` and the pushed words, ready for the pops that undo them. -/
private theorem pushes_run (top : Nat) (value : Reg → BitVec 64) :
    ∀ (regs : List Reg) (start : Nat) (state : MachState),
      PushReady top start regs value state →
        ∃ final : MachState,
          target.RunsIn (top - 8 * (start + regs.length)) (top - 8 * start)
              (regs.map .push : List Instr) state final ∧
            PopReady top start regs value final ∧
            target.Writes ([.rsp] : List Reg)
              ((List.range' (start + 1) regs.length).map (top - 8 * ·)) state final
  | [], start, state, ready =>
    ⟨state,
      .nil _
        (spIn_ofNat ready.rsp
          (by
            have := ready.room; omega)
          (by simp) (Nat.le_refl _)),
      ⟨by simpa using ready.rsp, (fun _ h => nomatch h), ready.room, (fun _ h => nomatch h),
        ready.defined⟩,
      writes_mono (Writes.refl _) (fun _ h => nomatch h) (by simp)⟩
  | r :: rest, start, state, ready => by
    have room := ready.room; simp only [List.length_cons] at room
    obtain ⟨rNe, held⟩ := ready.held r (by simp)
    have writable : state.mem.writable (top - 8 * (start + 1)) 8 = true :=
      SelTarget.writable_sub ready.writable
        (by
          simp; omega)
        (by
          simp; omega)
    let first : MachState :=
      {
        stored (state.setReg .rsp (BitVec.ofNat 64 (top - 8 * (start + 1)))) 8
          (top - 8 * (start + 1)) (value r) with
        rip := state.rip }
    have ran : execPlain state state.rip (.push r) = some first := by
      have sub : BitVec.ofNat 64 (top - 8 * start) - 8 = BitVec.ofNat 64 (top - 8 * (start + 1)) :=
        BitVec.eq_of_toNat_eq
          (by
            simp [BitVec.toNat_sub]; omega)
      simp only [execPlain, MachState.pushOpt, ready.rsp, held, sub, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64)]
      rw [storeAt_some (value r) (by simpa [MachState.setReg] using writable)]; rfl
    have firstWrites : target.Writes ([.rsp] : List Reg) [top - 8 * (start + 1)] state first :=
      writes_rip (writes_trans (writes_setReg _ _ _) (writes_stored _ _ _)) _
    have firstDefined := firstWrites.defined ready.defined
    obtain ⟨final, runRest, done, restWrites⟩ :=
      pushes_run top value rest (start + 1) first
        ⟨by simp [first, stored, MachState.setReg, MachState.markBytes], fun r' hr' =>
          let h := ready.held r' (by simp [hr'])
          ⟨h.1, (writes_kept firstWrites (by simpa using h.1)).trans h.2⟩,
          by omega,
          (SelTarget.access_of_regions firstWrites.regions _ _).2.trans
            (SelTarget.writable_sub ready.writable
              (by
                simp; omega)
              (by
                simp; omega)),
          firstDefined⟩
    refine
      ⟨final,
        .cons _ _ _ _ _
          (spIn_ofNat ready.rsp (by omega)
            (by
              simp; omega)
            (Nat.le_refl _))
          rfl ran
          (runRest.widen
            (by
              simp; omega)
            (by omega)),
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using done.rsp, fun r' hr' =>
          (ready.held r' hr').1, ready.room, fun i h => ?_, done.defined⟩,
        writes_mono (writes_trans firstWrites restWrites) (by simp) (fun _ h => h)⟩
    cases i with
    | zero =>
      rw [loadAt_writes restWrites firstDefined
          (by
            simp; omega)]
      exact loadAt_stored_same8 _ _ writable
    | succ i =>
      rw [show start + (i + 1) + 1 = start + 1 + i + 1 by omega]
      exact done.loads i (by simpa using h)

/-- What pops leave. This is proof-only evidence. -/
private structure PopsDone (top start : Nat) (regs : List Reg) (value : Reg → BitVec 64)
    (state final : MachState) : Prop where
  /-- `rsp` is raised by a word a pop -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start))
  /-- each popped register holds its value -/
  popped : ∀ r ∈ regs, final.regs r = some (value r)
  /-- only `rsp` and the popped registers are written -/
  writes : target.Writes (Reg.rsp :: regs : List Reg) [] state final

/-- **Pops run**, popping `regs.reverse` back into the registers. -/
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
            have := ready.room; omega)
          (by simp) (Nat.le_refl _)),
      by simpa using ready.rsp, (fun _ h => nomatch h),
      writes_mono (Writes.refl _) (fun _ h => nomatch h) (by simp)⟩
  | r :: rest, start, state, ready => by
    have room := ready.room; simp only [List.length_cons] at room
    obtain ⟨mid, runRest, done⟩ :=
      pops_run top value rest (start + 1) state
        ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using ready.rsp, fun r' hr' =>
          ready.notRsp r' (by simp [hr']), by omega, fun i h => by
          have := ready.loads (i + 1) (by simpa using h)
          rwa [show start + (i + 1) + 1 = start + 1 + i + 1 by omega] at this, ready.defined⟩
    have word : mid.loadAt 8 (top - 8 * (start + 1)) = some (some (value r)) := by
      rw [loadAt_writes done.writes ready.defined (by simp)]; exact ready.loads 0 (by simp)
    have add : BitVec.ofNat 64 (top - 8 * (start + 1)) + 8#64 = BitVec.ofNat 64 (top - 8 * start) :=
      BitVec.eq_of_toNat_eq
        (by
          simp [BitVec.toNat_add]; omega)
    let final : MachState :=
      { (mid.setReg .rsp (BitVec.ofNat 64 (top - 8 * start))).setReg r (value r) with
        rip := mid.rip }
    have ran : execPlain mid mid.rip (.pop r) = some final := by
      simp [final, execPlain, MachState.pop, done.rsp, word, add,
        Nat.mod_eq_of_lt (by omega : top - 8 * (start + 1) < 2 ^ 64), MachState.setRegOpt,
        MachState.setReg]
    have rNe := ready.notRsp r (by simp)
    have finalRsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start)) := by
      simp [final, MachState.setReg, Ne.symm rNe]
    have popWrites : target.Writes ([.rsp, r] : List Reg) [] mid final :=
      writes_rip (writes_trans (writes_setReg mid .rsp _) (writes_setReg _ r (value r))) mid.rip
    have whole :
      target.RunsIn (top - 8 * (start + (rest.length + 1))) (top - 8 * start)
        (rest.reverse.map .pop ++ [.pop r]) state final :=
      (runRest.widen (by omega) (by omega)).append
        (.cons _ _ _ _ _ (spIn_ofNat done.rsp (by omega) (by omega) (by omega)) rfl ran
          (.nil _ (spIn_ofNat finalRsp (by omega) (by omega) (Nat.le_refl _))))
    refine
      ⟨final, by
        rw [List.reverse_cons, List.map_append]; exact whole, finalRsp, fun r' hr' => ?_,
        writes_mono (writes_trans done.writes popWrites)
          (fun x hx => by
            simp at hx ⊢; grind)
          (by simp)⟩
    by_cases e : r' = r
    · simp [final, MachState.setReg, e]
    · exact
        (writes_kept popWrites (by simpa [e] using ready.notRsp r' hr')).trans
          (done.popped r' (by simpa [e] using hr'))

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
  have mem : r ∈ Reg.rbp :: calleeSaved :=
    (List.mem_cons.mp hr).elim (· ▸ List.mem_cons_self ..) fun hr =>
      List.mem_cons_of_mem _ (ready.saved r hr)
  have := ready.kept r mem
  exact
    ⟨by
      revert mem; cases r <;> decide, by cases h : entry.regs r <;> simp_all⟩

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

/-- **`enter` runs**: the push of `rbp`, `mov rbp, rsp`, the saved registers' pushes and `sub`. -/
private theorem head_run {frame : Frame} {top : Nat} {entry : MachState}
    (ready : EnterReady frame top entry) :
    ∃ headed : MachState,
      target.RunsIn (top - frame.stackBytes) top (enter frame) entry headed ∧
        HeadDone frame top entry headed := by
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, ready.wordBytes]
  have room := ready.room
  rw [stack] at room
  obtain ⟨pushed, runRbp, rbpDone, rbpWrites⟩ :=
    pushes_run top (fun r => (entry.regs r).getD 0) [.rbp] 1 entry
      ⟨by simpa using ready.rsp, fun r hr =>
        ready.value r
          (by
            simp at hr; simp [hr]),
        ⟨by
          simp; omega, room.2⟩,
        SelTarget.writable_sub ready.writable
          (by
            simp; omega)
          (by
            simp; omega),
        ready.defined⟩
  have rbpRsp : pushed.regs .rsp = some (BitVec.ofNat 64 (top - 16)) := by simpa using rbpDone.rsp
  let framed : MachState :=
    { pushed.setReg .rbp (BitVec.ofNat 64 (top - 16)) with rip := pushed.rip }
  have movWrites : target.Writes ([.rbp] : List Reg) [] pushed framed :=
    writes_rip (writes_setReg _ _ _) _
  have runMov :=
    (straight_of_run (code := [.movRR .rbp .rsp]) (final := framed) (by decide)
          (by simp [framed, execPlain, rbpRsp])).runsIn
      (spIn_ofNat rbpRsp (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have framedDefined := movWrites.defined (rbpWrites.defined ready.defined)
  obtain ⟨all, runSaved, savedDone, savedWrites⟩ :=
    pushes_run top (fun r => (entry.regs r).getD 0) frame.savedRegs 2 framed
      ⟨(writes_kept movWrites (by decide)).trans rbpRsp, fun r hr => by
        obtain ⟨ne, ne'⟩ :=
          (by decide : ∀ r ∈ calleeSaved, r ≠ .rsp ∧ r ≠ .rbp) r (ready.saved r hr)
        exact
          ⟨ne,
            ((writes_kept movWrites (by simpa using ne')).trans
                  (writes_kept rbpWrites (by simpa using ne))).trans
              (ready.value r (by simp [hr])).2⟩,
        ⟨by omega, room.2⟩,
        (SelTarget.access_of_regions (movWrites.regions.trans rbpWrites.regions) _ _).2.trans
          (SelTarget.writable_sub ready.writable (by omega) (by omega)),
        framedDefined⟩
  obtain ⟨headed, runSub, subRsp, subWrites⟩ :=
    adjust_run (op := .sub) (bytes := frame.bodyBytes) (b := top - frame.stackBytes) savedDone.rsp
      (by
        simp [AluOp.eval];
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_sub]; omega))
      (by omega)
  refine
    ⟨headed,
      ((runRbp.widen
                  (by
                    simp; omega)
                  (by omega)).append
              (runMov.widen (by omega) (by omega)) |>.append
            (runSaved.widen (by omega) (by omega))).append
        (runSub _ _ (spIn_ofNat savedDone.rsp (by omega) (by omega) (by omega))
          (spIn_ofNat subRsp (by omega) (Nat.le_refl _) (by omega))),
      subRsp, by
      rw [writes_kept subWrites (by decide), writes_kept savedWrites (by decide)]
      simp [framed, MachState.setReg],
      writes_mono
        (writes_trans (writes_trans (writes_trans rbpWrites movWrites) savedWrites) subWrites)
        (by simp)
        (fun _ h => by
          simp only [List.append_nil, List.mem_append] at h
          exact
            h.elim (fun h => List.mem_cons.mpr (.inl (by simpa using h)))
              (fun h => List.mem_cons_of_mem _ h)),
      fun i h => ?_⟩
  rw [loadAt_writes subWrites (savedWrites.defined framedDefined) (by simp)]
  cases i with
  | zero =>
    rw [loadAt_writes savedWrites framedDefined
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; simp at hi; omega),
      loadAt_writes movWrites (rbpWrites.defined ready.defined) (by simp)]
    exact rbpDone.loads 0 (by simp)
  | succ i =>
    rw [show 1 + (i + 1) + 1 = 2 + i + 1 by omega]; exact savedDone.loads i (by simpa using h)

/-- **`enter` runs**, as `SelTarget.Patterns.enter_runs` states it, read off `head_run`. -/
public theorem enter_runs :
    ∀ (frame : Frame) (state : MachState) (top : Nat) (retAddr : BitVec 64),
      frame.wordBytes = 8 →
        state.regs .rsp = some (BitVec.ofNat 64 (top - 8)) →
        state.load 8 (Sel.slotMem 0) = some retAddr →
        top < 2 ^ 64 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        state.mem.writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, state.undef a = false) →
        (∀ r ∈ Reg.rbp :: calleeSaved, (state.regs r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ calleeSaved) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (enter frame) state next ∧
            next.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes)) ∧
            (next.regs .rbp).isSome ∧
            (∀ r, r ≠ .rsp → r ≠ .rbp → r ∉ regConv.scratch → next.regs r = state.regs r) ∧
            (∀ r, (state.regs r).isSome → (next.regs r).isSome) ∧
            (∀ a,
              inRange (top - frame.stackBytes + frame.bodyBytes)
                    (frame.stackBytes - frame.bodyBytes) a =
                  false →
                next.mem.bytes a = state.mem.bytes a) ∧
            next.mem.regions = state.mem.regions ∧
            (∀ a, next.undef a = false) ∧
            next.world = state.world ∧ next.exitStatus = state.exitStatus := by
  intro frame state top retAddr hwb rsp _ fits room _ writable defined kept saved
  obtain ⟨headed, ran, done⟩ := head_run ⟨rsp, ⟨room, fits⟩, writable, defined, kept, saved, hwb⟩
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb]
  rw [stack] at room
  refine
    ⟨headed, ran, done.rsp, done.rbp, fun r ne ne' _ => writes_kept done.writes (by simp [ne, ne']),
      done.writes.defRegs, fun a out => done.writes.bytes a fun w hw => ?_, done.writes.regions,
      done.writes.defined defined, done.writes.world, done.writes.exitStatus⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  simp [inRange] at out hi
  have : target.wordBytes = 8 := rfl
  omega

/-- **`leave` runs**, popping back the words `HeadDone.loads` reads. -/
public theorem leave_runs :
    ∀ (frame : Frame) (entry headed state : MachState) (top : Nat) (retAddr : BitVec 64),
      frame.wordBytes = 8 →
        entry.regs .rsp = some (BitVec.ofNat 64 (top - 8)) →
        top < 2 ^ 64 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        entry.mem.writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, entry.undef a = false) →
        (∀ r ∈ Reg.rbp :: calleeSaved, (entry.regs r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ calleeSaved) →
        entry.load 8 (Sel.slotMem 0) = some retAddr →
        target.RunsIn (top - frame.stackBytes) top (enter frame) entry headed →
        state.regs .rsp = some (BitVec.ofNat 64 (top - frame.stackBytes)) →
        (∀ a,
          inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
                a =
              true →
            state.mem.bytes a = headed.mem.bytes a) →
        state.mem.regions = entry.mem.regions →
        (∀ a, state.undef a = false) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (leave frame) state next ∧
            next.regs .rsp = some (BitVec.ofNat 64 (top - 8)) ∧
            next.load 8 (Sel.slotMem 0) = some retAddr ∧
            (∀ r ∈ Reg.rbp :: frame.savedRegs, next.regs r = entry.regs r) ∧
            (∀ r,
              r ≠ .rsp →
                r ∉ Reg.rbp :: frame.savedRegs →
                r ∉ regConv.scratch → r ∉ regConv.reserved → next.regs r = state.regs r) ∧
            next.mem = state.mem ∧
            (∀ a, next.undef a = false) ∧
            next.world = state.world ∧ next.exitStatus = state.exitStatus := by
  intro frame entry headed state top retAddr hwb rsp fits room _ writable defined kept saved ret ran
    stateRsp bytes regions stateDefined
  have ready : EnterReady frame top entry :=
    ⟨rsp, ⟨room, fits⟩, writable, defined, kept, saved, hwb⟩
  obtain ⟨headed', ran', done⟩ := head_run ready
  obtain rfl := ran.det ran'
  have stack : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb]
  rw [stack] at room
  have same :
    ∀ a,
      top - 8 * (frame.savedRegs.length + 2) ≤ a →
        a + 8 ≤ top → state.loadAt 8 a = headed.loadAt 8 a :=
    fun a lo hi =>
    loadAt_congr (regions.trans done.writes.regions.symm)
      (fun i _ =>
        bytes _
          (by
            simp [inRange]; omega))
      (fun i _ => (stateDefined _).trans (done.writes.defined defined _).symm)
  obtain ⟨released, runAdd, addRsp, addWrites⟩ :=
    adjust_run (op := .add) (bytes := frame.bodyBytes) (b :=
      top - 8 * (1 + (Reg.rbp :: frame.savedRegs).length)) stateRsp
      (by
        simp [AluOp.eval];
        exact
          BitVec.eq_of_toNat_eq
            (by
              simp [BitVec.toNat_add]; omega))
      (by
        simp; omega)
  obtain ⟨next, runPops, popsDone⟩ :=
    pops_run top (fun r => (entry.regs r).getD 0) (Reg.rbp :: frame.savedRegs) 1 released
      ⟨addRsp, fun r hr => (ready.value r hr).1,
        ⟨by
          simp; omega, fits⟩,
        fun i h => by
        rw [loadAt_writes addWrites stateDefined (by simp),
          same _
            (by
              simp at h; omega)
            (by omega)]
        exact done.loads i h, addWrites.defined stateDefined⟩
  have writes := writes_trans addWrites popsDone.writes
  have nextRsp : next.regs .rsp = some (BitVec.ofNat 64 (top - 8)) := by simpa using popsDone.rsp
  refine
    ⟨next,
      (by simp [leave] :
          leave frame =
            (if frame.bodyBytes = 0 then [] else [.aluRI .add .rsp frame.bodyBytes]) ++
              ((Reg.rbp :: frame.savedRegs).reverse.map .pop : List Instr)) ▸
        (runAdd _ _ (spIn_ofNat stateRsp (by omega) (Nat.le_refl _) (by omega))
              (spIn_ofNat addRsp (by omega)
                (by
                  simp; omega)
                (by simp))).append
          (runPops.widen
            (by
              simp; omega)
            (by omega)),
      nextRsp, ?_, fun r hr => (popsDone.popped r hr).trans (ready.value r hr).2.symm,
      fun r ne notSaved _ _ => writes_kept writes (by simp_all), writes_mem writes,
      writes.defined stateDefined, writes.world, writes.exitStatus⟩
  rw [load_rsp rsp (by omega)] at ret
  rwa [load_rsp nextRsp (by omega), loadAt_writes writes stateDefined (by simp),
    same _ (by omega) (by omega),
    loadAt_writes done.writes defined
      (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; simp at hi; omega)]
