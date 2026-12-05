module

public import Millipede.Link.CCallSound
public import Millipede.Link.CallSym

@[expose] public section

/-!
# A call of a C function, as a case of the backend's simulation

The block that the x64 backend selects for a call of a C function moves the call's operand words
into the System V registers as one parallel move, loads with `lea` the address of each constant
buffer's read-only data item, calls the function's symbol and stores the result from `rax` into the
call's destination. The function's code conforms to the C ABI, as `CAbi` assumes, so the call
returns with the callee-saved registers and the stack pointer as they were and with Millipede's
memory, the stack from the caller's frame up, as it was outside the output buffer. Lin's step
checks that the output buffer and the second-word destination lie in live blocks, which lie in that
stack, so the bytes the call changes are bytes of Lin's memory. The word in `rax` and the bytes of
the output buffer form the reply that the C code gave. `CCallSim.Statement` states the simulation
case: from a machine state related to a Lin state at the call, the block and the callee run to a
state related, up to the locations the call destroys, to the Lin state after the call answered by
that reply, or both halt when the function does not return.

## Theorem map

- `matchAt_write` keeps the relation when memory changes inside a range that a live block holds
  and outside the stack from the running frame up, as Lin's memory changes inside the range.
- `extOut_holds` and `extHi_holds` place the output buffer and the second-word destination in live
  blocks, and `heldByte` places such a byte in the stack, readable and writable. `matchAt_cCall`
  applies `matchAt_write` to the bytes a C call changes.
- `cCallBlock_inv` says that the block of a call whose arguments have C kinds is the sequentialised
  parallel move `cMoves` of its operand words, the `lea`s `cLeasOf` of its constant buffers'
  addresses, the call of the symbol, the store `cHiStore` of the second result word and the store
  of `rax`. `counts_cCall` says that the call's instruction count is the block's length, because
  the block at another position differs only in the names of its data items (`cArgsOf_erase`).
- `par_cMoves_arg` and `par_cMoves_other` say what the parallel move puts in each register, and
  `run_cMoves` runs the moves from a related machine state, putting operand word `i` in argument
  register `i` and keeping every register outside the argument registers and `r10`. `run_cLeas`
  then loads the address of each constant buffer's data item, which `cArgsOf_items` and the loaded
  program place, into its argument register.
- `CEntry` collects the facts at the C function's entry, and `CEntry.pre` turns them into the
  precondition of its signature, with `CEntry.scratch` placing the stack the function may use.
  `cCall_enter` runs the `call` of the symbol into a `CCallEntry`, which adds to `CEntry` what the
  push kept.
- `cCall_calleeLeg` and `cCall_callLeg` make the call and the callee's run one leg within the
  call's stack that passes no counted entry, because the call targets no own function and the C
  code runs outside the program's code, and `spWin_bound` bounds that stack against the stack top.
- `runAt_quiet` keeps a related pair in the module's machine run across such a leg, so a C call
  leaves Lin's count of calls and the run's count of entries as they were.
- `CCallEntry.ret` gives the facts at the callee's return, `CReturn`, from `CFn.Returns`, keeping
  the bytes from the caller's frame up outside the output buffer by `cCall_bytesKept`.
  `cOutcome_reply` says what Lin's step under the C code's reply computes, and `cCall_keepLocs`
  that every location the call does not destroy is kept, because the call destroys every
  caller-saved location (`kill_cCall`) and the moves keep the preserved registers (`preg_not_cArg`).
- `cHiStore_spec` says that the store of the second result word is no code without a second-word
  destination and otherwise `mov [r], rdx` for the destination's preserved register, and
  `run_cHiStore` runs it, storing `rdx` into its block as `hiStore` does.
- `ccallSim` proves `CCallSim.Statement`. It runs the moves by `run_cMoves`, the `lea`s by
  `run_cLeas`, the call by `cCall_enter`, the callee by its `CFn.Abi`, whose cost over the argument
  words is the declared cost at Lin's call by `CFn.costOf_words`, relates the memories by
  `matchAt_cCall`, and stores the result by `Sel.Ops.sim_setE`, which also rebuilds the relation.
-/

namespace Millipede.Sel

section Write
variable {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat}

/-- A related state stays related when memory changes, by stores that keep the permissions and
the bytes that are not writable, into the range `[ad, ad + nb)` that a live block holds, or into
bytes below the running frame or from `2^47` up, and Lin's memory changes alike into `h'`. The
proof stores the range as `matchAt_store` does and then keeps the frames' words. -/
theorem matchAt_write {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {mem' : Memory}
    {h' : Flat.Heap} {ad : UInt64} {nb : Nat} (hacc : nb = 0 ∨ s.blocks.holds ad nb = true)
    (hF : Memory.Frame m.mem mem')
    (hkeep : ∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < 2 ^ 47 → ¬ Memory.InRange ad nb y →
      mem'.bytes y = m.mem.bytes y)
    (hin : ∀ y, Memory.InRange ad nb y → mem'.bytes y = h' y)
    (hho : ∀ y, ¬ Memory.InRange ad nb y → h' y = s.mem y) :
    MatchAt C P AP symTab lo N { s with mem := h' } { m with mem := mem' } fn f a j := by
  have htop := hM.region.top
  have hbyte : ∀ i t, i < N → t < 8 → (wa lo i + UInt64.ofNat t).toNat = lo + 8 * i + t := by
    intro i t hi ht
    rw [wa_add, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  -- the words of the stack from the running frame up are the new memory's
  have hwd : ∀ (mid : Memory), (∀ y, ¬ Memory.InRange ad nb y → mid.bytes y = m.mem.bytes y) →
      (∀ y, Memory.InRange ad nb y → mid.bytes y = mem'.bytes y) →
      ∀ i, j ≤ i → i < N → word mem' lo i = word mid lo i := fun mid h1 h2 i hji hi =>
    word_congr fun t ht => by
      by_cases hy : Memory.InRange ad nb (wa lo i + UInt64.ofNat t)
      · exact (h2 _ hy).symm
      · have := hbyte i t hi ht
        rw [h1 _ hy]; exact hkeep _ (by omega) (by omega) hy
  rcases hacc with h0 | hacc
  · -- nothing is stored: Lin's memory is unchanged
    subst h0
    have hno : ∀ y, ¬ Memory.InRange ad 0 y := fun y h => absurd h (by simp [Memory.InRange])
    obtain rfl : h' = s.mem := funext fun y => hho y (hno y)
    exact hM.memKeep hF (region_frame hM.region hF)
      (hwd m.mem (fun _ _ => rfl) (fun y h => absurd h (hno y)))
  · -- `mid` holds the new bytes inside the range and the old ones elsewhere
    let mid : Memory :=
      { m.mem with bytes := fun y => if (y - ad).toNat < nb then mem'.bytes y else m.mem.bytes y }
    have hFm : Memory.Frame m.mem mid := ⟨rfl, rfl, fun y hw => by
      show (if _ then _ else _) = _
      split
      · exact hF.2.2 y hw
      · rfl⟩
    have hFm' : Memory.Frame mid mem' := ⟨hF.1, hF.2.1, fun y hw => by
      have hw' : m.mem.writable y = false := hw
      show _ = (if _ then _ else _)
      rw [hF.2.2 y hw']; split <;> rfl⟩
    have hout : ∀ y, ¬ Memory.InRange ad nb y → mid.bytes y = m.mem.bytes y := fun y hy => by
      show (if _ then _ else _) = _
      split
      · exact absurd ‹_› hy
      · rfl
    have hinm : ∀ y, Memory.InRange ad nb y → mid.bytes y = mem'.bytes y := fun y hy => by
      show (if _ then _ else _) = _
      split
      · rfl
      · exact absurd hy ‹_›
    have hM2 : MatchAt C P AP symTab lo N { s with mem := h' } { m with mem := mid } fn f a j :=
      matchAt_store hM rfl rfl rfl hM.world hM.run (hFm.wxorx hM.wx) hFm hM.pc hM.rip hM.sp hacc
        hout (fun y hy => (hinm y hy).trans (hin y hy)) hho rfl (fun _ _ => rfl) hM.regOk
        (fun _ => rfl)
    exact hM2.memKeep hFm' (region_frame hM2.region hFm') (hwd mid hout hinm)

end Write

end Millipede.Sel

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-! ## Machine runs and addresses -/

/-- A run started at a clock `T` later reaches the same state at a clock `T` later. -/
theorem run_clock {oracle : Oracle} (T : Nat) : ∀ (n : Nat) (t t' : Millipede.X64.M.State),
    Millipede.X64.M.run oracle t n = some t' →
      Millipede.X64.M.run oracle (t.1, t.2 + T) n = some (t'.1, t'.2 + T)
  | 0, t, t', h => by cases h; rfl
  | n + 1, ⟨s, c⟩, t', h => by
    change (Millipede.X64.M.step oracle (s, c)).bind (fun x => Millipede.X64.M.run oracle x n) = _ at h
    change (Millipede.X64.M.step oracle (s, c + T)).bind (fun x => Millipede.X64.M.run oracle x n) = _
    by_cases hh : s.world.halted = true
    · have e1 : Millipede.X64.M.step oracle (s, c) = some (s, c) := by
        simp [Millipede.X64.M, Asm.msem, hh]
      have e2 : Millipede.X64.M.step oracle (s, c + T) = some (s, c + T) := by
        simp [Millipede.X64.M, Asm.msem, hh]
      simp only [e1] at h; simp only [e2]
      exact run_clock T n (s, c) t' h
    · cases hs : Isa.step Millipede.X64.isa (Millipede.X64.linux.trap oracle) s with
      | none =>
        have e : Millipede.X64.M.step oracle (s, c) = none := by
          simp [Millipede.X64.M, Asm.msem, hh, hs]
        simp [e] at h
      | some x' =>
        have e1 : Millipede.X64.M.step oracle (s, c) = some (x', c + 1) := by
          simp [Millipede.X64.M, Asm.msem, hh, hs]
        have e2 : Millipede.X64.M.step oracle (s, c + T) = some (x', c + T + 1) := by
          simp [Millipede.X64.M, Asm.msem, hh, hs]
        simp only [e1] at h; simp only [e2]
        have := run_clock T n (x', c + 1) t' h
        rwa [Nat.add_right_comm]

/-! ## The buffers a C call writes -/

/-- The bytes that the store of a C call's second result word writes in frame `f`: the eight bytes
at its destination, or none for a call without one. -/
def hiRange (args : List Flat.ExtArg) (f : Flat.Frame) : UInt64 × Nat :=
  match Flat.extHiArg args with
  | none => (0, 0)
  | some a => (a.eval f, 8)


/-- The output buffer of an external call whose buffers lie in reachable blocks lies in one. -/
theorem extOut_holds {b : Blocks} {fr : Flat.Frame} : ∀ {args : List Flat.ExtArg} {p q : Flat.Operand},
    Lin.extMemOk b fr args = true → Flat.extOutArg args = some (p, q) →
      b.holds (p.eval fr) (q.eval fr).toNat = true
  | [], _, _, _, h => by cases h
  | .outMem _ _ :: _, _, _, hm, h => by
    simp only [Flat.extOutArg, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm; exact hm.1
  | .word _ :: _, _, _, hm, h | .bytes _ :: _, _, _, hm, h | .mem _ _ :: _, _, _, hm, h
  | .out _ :: _, _, _, hm, h | .wordOut _ :: _, _, _, hm, h => by
    simp only [Lin.extMemOk, Flat.extOutArg, Bool.and_eq_true] at hm h
    first | exact extOut_holds hm h | exact extOut_holds hm.2 h

/-- The second-word destination of an external call whose buffers lie in reachable blocks lies in
one. -/
theorem extHi_holds {b : Blocks} {fr : Flat.Frame} : ∀ {args : List Flat.ExtArg} {p : Flat.Operand},
    Lin.extMemOk b fr args = true → Flat.extHiArg args = some p → b.holds (p.eval fr) 8 = true
  | [], _, _, h => by cases h
  | .wordOut _ :: _, _, hm, h => by
    simp only [Flat.extHiArg, Option.some.injEq] at h
    subst h
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm; exact hm.1
  | .word _ :: _, _, hm, h | .bytes _ :: _, _, hm, h | .mem _ _ :: _, _, hm, h
  | .out _ :: _, _, hm, h | .outMem _ _ :: _, _, hm, h => by
    simp only [Lin.extMemOk, Flat.extHiArg, Bool.and_eq_true] at hm h
    first | exact extHi_holds hm h | exact extHi_holds hm.2 h

/-- A byte of a buffer that a live block holds lies from the running frame's word up to `2^47`,
is readable and writable, and holds Lin's byte. -/
theorem heldByte {C : Sel.Conv Millipede.X64.arch} {P : Lin.Prog} {AP : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : MState Regs} {fn : Lin.Fn}
    {f : Asm.Fn Millipede.X64.arch} {a : UInt64} {j : Nat}
    (hM : Sel.MatchAt C P AP symTab lo N s m fn f a j) {ad : UInt64} {nb : Nat}
    (hh : s.blocks.holds ad nb = true) (y : UInt64) (hy : Memory.InRange ad nb y) :
    lo + 8 * j ≤ y.toNat ∧ y.toNat < 2 ^ 47 ∧ m.mem.readable y = true ∧
      m.mem.writable y = true ∧ m.mem.bytes y = s.mem y := by
  obtain ⟨B, sz, hB, h47, hb, hlo⟩ := hM.access hh
  -- the byte is byte `y - B` of the block
  have hyr : (y - ad).toNat < nb := hy
  have e : y - B = (ad - B) + (y - ad) := by grind
  have ht : (y - B).toNat = (ad - B).toNat + (y - ad).toNat := by
    rw [e, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hyB : B + UInt64.ofNat (y - B).toNat = y := by
    simp only [UInt64.ofNat_toNat]; first | grind | exact UInt64.add_sub_cancel_left | bv_omega
  have hy' := toNat_inRange (b := B) (n := sz) (by omega) (show (y - B).toNat < sz by omega)
  obtain ⟨h1, h2, h3⟩ := hB _ (show (y - B).toNat < sz by omega)
  rw [hyB] at h1 h2 h3
  exact ⟨by omega, by omega, h1, h2, h3⟩

/-- After a C call, the machine whose memory is `mem₄` is related to the Lin state whose memory is
`ob`, the outcome's: inside the output buffer `outR` the outcome holds the bytes the C code left in
`mem₃`, and elsewhere it holds Lin's memory with the second result word stored as `hiStore` does,
which the machine stored into `mem₄`. The C code kept every other byte from the running frame up.
The bytes that change lie in a live block, because Lin's step checks the buffers, so
`matchAt_write` relates the new memories. -/
theorem matchAt_cCall {A : Asm.Arch} {C : Sel.Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : Sel.MatchAt C P AP symTab lo N s m fn f a j)
    {args : List Flat.ExtArg} (hmo : Lin.extMemOk s.blocks s.frame args = true)
    (hho : Flat.extHiArg args = none ∨ Flat.extOutArg args = none) {outR : List (UInt64 × Nat)}
    (hor : outR = ((Flat.extOutArg args).map fun p =>
      (p.1.eval s.frame, (p.2.eval s.frame).toNat)).toList)
    {mem₃ mem₄ : Memory} {ob : Flat.Heap} {v : UInt64} (hF : Memory.Frame m.mem mem₄)
    (h3 : ∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < 2 ^ 47 →
      (∀ r ∈ outR, ¬ Memory.InRange r.1 r.2 y) → mem₃.bytes y = m.mem.bytes y)
    (hout4 : ∀ y, ¬ Memory.InRange (hiRange args s.frame).1 (hiRange args s.frame).2 y →
      mem₄.bytes y = mem₃.bytes y)
    (hin4 : ∀ y, Memory.InRange (hiRange args s.frame).1 (hiRange args s.frame).2 y →
      mem₄.bytes y = hiStore args s.frame s.mem v y)
    (hinB : ∀ q ∈ outR, ∀ y, Memory.InRange q.1 q.2 y → ob y = mem₃.bytes y)
    (houtB : ∀ y, (∀ q ∈ outR, ¬ Memory.InRange q.1 q.2 y) → ob y = hiStore args s.frame s.mem v y) :
    Sel.MatchAt C P AP symTab lo N { s with mem := ob } { m with mem := mem₄ } fn f a j := by
  cases hoa : Flat.extOutArg args with
  | some pq =>
    -- an output buffer: the call writes it and has no second result word
    obtain ⟨p, q⟩ := pq
    have hhn : Flat.extHiArg args = none := by
      rcases hho with h | h
      · exact h
      · rw [h] at hoa; cases hoa
    rw [hoa] at hor
    subst hor
    have hnhi : ∀ y, ¬ Memory.InRange (hiRange args s.frame).1 (hiRange args s.frame).2 y :=
      fun y h => absurd h (by simp [hiRange, hhn, Memory.InRange])
    have hnot : ∀ y, ¬ Memory.InRange (p.eval s.frame) (q.eval s.frame).toNat y →
        ∀ r ∈ [(p.eval s.frame, (q.eval s.frame).toNat)], ¬ Memory.InRange r.1 r.2 y :=
      fun y hy r hr => by rw [List.mem_singleton] at hr; subst hr; exact hy
    refine Sel.matchAt_write hM (Or.inr (extOut_holds hmo hoa)) hF
      (fun y h1 h2 hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · rw [hout4 y (hnhi y)]; exact h3 y h1 h2 (hnot y hy)
    · rw [hout4 y (hnhi y)]; exact (hinB _ (List.mem_singleton_self _) y hy).symm
    · rw [houtB y (hnot y hy)]; simp [hiStore, hhn]
  | none =>
    -- no output buffer: the call writes at most its second result word
    rw [hoa] at hor
    subst hor
    refine Sel.matchAt_write hM (ad := (hiRange args s.frame).1) (nb := (hiRange args s.frame).2)
      ?_ hF (fun y h1 h2 hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · cases hha : Flat.extHiArg args with
      | none => left; simp [hiRange, hha]
      | some p => right; simpa [hiRange, hha] using extHi_holds hmo hha
    · rw [hout4 y hy]; exact h3 y h1 h2 (by simp)
    · rw [hin4 y hy, houtB y (by simp)]
    · rw [houtB y (by simp)]
      unfold hiStore
      cases hha : Flat.extHiArg args with
      | none => rfl
      | some p =>
        show s.mem.store .w64 (p.eval s.frame) v y = s.mem y
        exact Sel.store_outside _ _ _ _ _ (by simpa [hiRange, hha, Flat.Width.bytes] using hy)

/-! ## The block of a C call -/

/-- The moves of a C call's argument words `ws` into the System V argument registers, one for each
operand word, from the operand's place. -/
def cMoves (k c : Nat) (ws : List Millipede.X64.CWord) :
    List (Millipede.X64.Place × Millipede.X64.Place) :=
  (Millipede.X64.cArgRegs.zip ws).filterMap fun p => match p.2 with
    | .op o => some (.inl p.1, Millipede.X64.place k c o)
    | .data _ => none

/-- The `lea`s of a C call's argument words `ws` paired with the registers `rs`, one for each
constant buffer's address. -/
def cLeasOf (rs : List Reg) (ws : List Millipede.X64.CWord) : List Millipede.X64.SI :=
  (rs.zip ws).filterMap fun p => match p.2 with
    | .data nm => some (.lea p.1 (.sym nm))
    | .op _ => none

/-- The operand of an argument word, or `none` for the address of a data item. The argument words
of a C call at two positions differ only in the names of the data items, so they erase alike. -/
def CWord.erase : Millipede.X64.CWord → Option Flat.Operand
  | .op o => some o
  | .data _ => none

/-- The argument words of a C call, named from two bases, erase to the same operands. -/
theorem cArgsOf_erase (b b' : String) : ∀ (args : List Flat.ExtArg) (j : Nat) (ca ca' : Millipede.X64.CArgs),
    Millipede.X64.cArgsOf b j args = some ca → Millipede.X64.cArgsOf b' j args = some ca' →
    ca'.words.map CWord.erase = ca.words.map CWord.erase
  | [], _, _, _, h, h' => by cases h; cases h'; rfl
  | .word _ :: as, j, ca, ca', h, h' | .mem _ _ :: as, j, ca, ca', h, h'
  | .outMem _ _ :: as, j, ca, ca', h, h' => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at h h'
    obtain ⟨c1, h1, rfl⟩ := h
    obtain ⟨c2, h2, rfl⟩ := h'
    simp [cArgsOf_erase b b' as j c1 c2 h1 h2]
  | .bytes _ :: as, j, ca, ca', h, h' => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at h h'
    obtain ⟨c1, h1, rfl⟩ := h
    obtain ⟨c2, h2, rfl⟩ := h'
    simp [CWord.erase, cArgsOf_erase b b' as (j + 1) c1 c2 h1 h2]
  | .out _ :: _, _, _, _, h, _ => by cases h
  | .wordOut _ :: as, j, ca, ca', h, h' => by
    simp only [Millipede.X64.cArgsOf] at h h'
    exact cArgsOf_erase b b' as j ca ca' h h'

/-- The moves of argument words depend only on their erasure. -/
theorem cMoves_erase (k c : Nat) : ∀ (rs : List Reg) (ws ws' : List Millipede.X64.CWord),
    ws'.map CWord.erase = ws.map CWord.erase →
    (rs.zip ws').filterMap (fun p => match p.2 with
      | .op o => some ((.inl p.1 : Millipede.X64.Place), Millipede.X64.place k c o)
      | .data _ => none) =
    (rs.zip ws).filterMap (fun p => match p.2 with
      | .op o => some ((.inl p.1 : Millipede.X64.Place), Millipede.X64.place k c o)
      | .data _ => none)
  | [], _, _, _ => by simp
  | _ :: _, [], ws', h => by cases ws' <;> simp_all
  | _ :: _, _ :: _, [], h => by simp at h
  | r :: rs, w :: ws, w' :: ws', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases w <;> cases w' <;> simp_all [CWord.erase, cMoves_erase k c rs ws ws' h2]

/-- The `lea`s of argument words have a length that depends only on their erasure. -/
theorem cLeasOf_length_erase : ∀ (rs : List Reg) (ws ws' : List Millipede.X64.CWord),
    ws'.map CWord.erase = ws.map CWord.erase → (cLeasOf rs ws').length = (cLeasOf rs ws).length
  | [], _, _, _ => by simp [cLeasOf]
  | _ :: _, [], ws', h => by cases ws' <;> simp_all [cLeasOf]
  | _ :: _, _ :: _, [], h => by simp at h
  | r :: rs, w :: ws, w' :: ws', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ih := cLeasOf_length_erase rs ws ws' h2
    simp only [cLeasOf] at ih
    cases w <;> cases w' <;> simp_all [CWord.erase, cLeasOf]

/-- The block of a C call whose arguments have C kinds is the sequentialised parallel move of its
operand words into the argument registers, the `lea`s of its constant buffers' addresses, the call
of the symbol, the store of the second result word `cHiStore` and the store of `rax`, and its data
items are its constant buffers. -/
theorem cCallBlock_inv {k c i pc : Nat} {sym : String} {x : Nat} {args : List Flat.ExtArg}
    {ks : List CKind} (hk : cSig args = some ks) {b : List Millipede.X64.SI}
    {items : List (String × List UInt8)}
    {fr : Nat} (h : Millipede.X64.cCallBlock k c i pc fr sym x args = .ok (b, items)) :
    ∃ ca, Millipede.X64.cArgsOf (Sel.dataSym i pc) 0 args = some ca ∧ ca.words.length ≤ 6 ∧
      items = ca.items ∧ ∃ ms, Sel.PMove.seq (.inl .r10) 16 (cMoves k c ca.words) = some ms ∧
      ∃ hs, Millipede.X64.cHiStore k fr args = some hs ∧
      b = Millipede.X64.ops (ms.flatMap (Millipede.X64.emit k c)) ++
        cLeasOf Millipede.X64.cArgRegs ca.words ++
        .call (.sym sym) :: (hs ++ Millipede.X64.ops (Millipede.X64.stTo k c x .rax)) := by
  obtain ⟨ca, hca⟩ := cArgsOf_some (Sel.dataSym i pc) args ks 0 hk
  simp only [Millipede.X64.cCallBlock, hca] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h6 _ _ ms hms
        split at h
        · cases h
        · rename_i hs hhs
          cases h
          exact ⟨ca, hca, Nat.le_of_not_lt h6, rfl, ms, hms, hs, hhs, rfl⟩

/-- The count of a C call's instructions is the length of its block. -/
theorem counts_cCall {k c : Nat} {mb : Sel.Flags} {al : Lin.Prog → Bool} {err : String} {lvo : Option RegAlloc.LiveSets} {P : Lin.Prog}
    {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool} {d n : Nat} {args : List Flat.ExtArg}
    {ks : List CKind} (hk : cSig args = some ks) {b : List Millipede.X64.SI}
    {items : List (String × List UInt8)}
    (h : Millipede.X64.selInstr k c mb lvo P i pc fn (.ext sym nr d args (some n)) (Compile.cPlatOf al err) =
      .ok (b, items)) :
    (Millipede.X64.counts k c mb lvo (Compile.cPlatOf al err)).ins P i pc fn (.ext sym nr d args (some n)) =
      b.length := by
  -- the block at position `0 0` differs from the block at `i pc` only in the names of data items
  obtain ⟨-, ha, hb⟩ := Millipede.X64.selInstr_cCall h
  obtain ⟨ca, hca, h6, -, ms, hms, hs, hhs, rfl⟩ := cCallBlock_inv hk hb
  obtain ⟨ca', hca'⟩ := cArgsOf_some (Sel.dataSym 0 0) args ks 0 hk
  have he := cArgsOf_erase (Sel.dataSym i pc) (Sel.dataSym 0 0) args 0 ca ca' hca hca'
  have hlen : ca'.words.length = ca.words.length := by
    simpa using congrArg List.length he
  have hmv : cMoves k c ca'.words = cMoves k c ca.words := cMoves_erase k c _ _ _ he
  have hmp : ¬ sym.startsWith "mp_" = true := by
    intro hs
    simp only [Millipede.X64.cCallBlock, hca, hs] at hb
    split at hb <;> simp_all
  have h0 : Millipede.X64.selInstr k c mb none P 0 0 fn (.ext sym nr d args (some n)) (Compile.cPlatOf al err) =
      .ok (Millipede.X64.ops (ms.flatMap (Millipede.X64.emit k c)) ++
        cLeasOf Millipede.X64.cArgRegs ca'.words ++
        .call (.sym sym) :: (hs ++ Millipede.X64.ops (Millipede.X64.stTo k c d .rax)), ca'.items) := by
    simp only [Millipede.X64.selInstr, ha, Millipede.X64.cCallBlock, hca']
    have h6' : ¬ 6 < ca'.words.length := by omega
    have hms' : Sel.PMove.seq (.inl .r10) 16 (cMoves k c ca'.words) = some ms := by rw [hmv]; exact hms
    simp [Compile.cPlatOf, h6', hmp]
    split
    · rename_i heq; exact absurd (heq.symm.trans hms') (by simp)
    · rename_i ms' heq; cases heq.symm.trans hms'; simp [hhs]; rfl
  show Millipede.X64.instrs k c mb lvo P i pc fn _ (Compile.cPlatOf al err) = _
  simp only [Millipede.X64.instrs, h0, List.length_append, List.length_cons, cLeasOf_length_erase _ _ _ he]
  rfl

/-! ## The parallel move of the arguments -/

theorem map_fst_zip_take {α β : Type} : ∀ (l₁ : List α) (l₂ : List β),
    (l₁.zip l₂).map Prod.fst = l₁.take l₂.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: as, _ :: bs => by simp [map_fst_zip_take as bs]

/-- A `filterMap` whose results are fixed images of its inputs is a sublist of the map. -/
theorem filterMap_sublist_map {α β : Type} (g : α → Option β) (h : α → β)
    (hg : ∀ a b, g a = some b → b = h a) : ∀ l : List α, (l.filterMap g).Sublist (l.map h)
  | [] => List.Sublist.slnil
  | a :: l => by
    rw [List.filterMap_cons]
    cases hga : g a with
    | none => exact (filterMap_sublist_map g h hg l).cons _
    | some b => rw [hg a b hga]; exact (filterMap_sublist_map g h hg l).cons_cons _

/-- The destinations of the moves of a C call are among the argument registers, in order. -/
theorem cMoves_dst (k c : Nat) (ws : List Millipede.X64.CWord) :
    ((cMoves k c ws).map (·.1)).Sublist ((Millipede.X64.cArgRegs.take ws.length).map .inl) := by
  rw [← map_fst_zip_take, List.map_map, cMoves, List.map_filterMap]
  refine filterMap_sublist_map _ _ (fun p q hq => ?_) _
  obtain ⟨r, w⟩ := p
  cases w <;> simp_all

theorem cMoves_nodup (k c : Nat) (ws : List Millipede.X64.CWord) : ((cMoves k c ws).map (·.1)).Nodup :=
  (List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj e))
    (List.Pairwise.sublist (List.take_sublist _ _) (by decide : Millipede.X64.cArgRegs.Nodup))).sublist
    (cMoves_dst k c ws)

theorem cMoves_mem_dst {k c : Nat} {ws : List Millipede.X64.CWord} {p : Millipede.X64.Place × Millipede.X64.Place}
    (hp : p ∈ cMoves k c ws) : ∃ r ∈ Millipede.X64.cArgRegs, p.1 = .inl r := by
  have := (cMoves_dst k c ws).subset (List.mem_map_of_mem (f := (·.1)) hp)
  obtain ⟨r, hr, he⟩ := List.mem_map.1 this
  exact ⟨r, List.mem_of_mem_take hr, he.symm⟩

theorem cMoves_ne_r10 (k c : Nat) (ws : List Millipede.X64.CWord) :
    ∀ p ∈ cMoves k c ws, p.1 ≠ .inl .r10 := by
  intro p hp
  obtain ⟨r, hr, he⟩ := cMoves_mem_dst hp
  rw [he]; intro e; cases e
  simp [Millipede.X64.cArgRegs] at hr

/-- Argument register `i` is the `i`-th System V argument register. -/
theorem argReg_eq {i : Nat} (hi : i < 6) :
    Millipede.X64.cArgRegs[i]'(by simp [Millipede.X64.cArgRegs]; omega) = argReg i := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- The parallel move of a C call puts operand word `i` into argument register `i`. -/
theorem par_cMoves_arg {V : Type} (k c : Nat) (ws : List Millipede.X64.CWord) (f : Millipede.X64.Place → V)
    {i : Nat} (hi : i < ws.length) (h6 : ws.length ≤ 6) {o : Flat.Operand} (hw : ws[i] = .op o) :
    Sel.PMove.par f (cMoves k c ws) (.inl (argReg i)) = f (Millipede.X64.place k c o) := by
  refine Sel.PMove.par_of_mem (cMoves_nodup k c ws) f ?_
  simp only [cMoves, List.mem_filterMap]
  refine ⟨(argReg i, ws[i]), ?_, by rw [hw]⟩
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [Millipede.X64.cArgRegs]; omega, ?_⟩
  simp only [List.getElem_zip, argReg_eq (show i < 6 by omega)]

/-- The parallel move of a C call leaves every register but the argument registers. -/
theorem par_cMoves_other {V : Type} (k c : Nat) (ws : List Millipede.X64.CWord) (f : Millipede.X64.Place → V)
    {r : Reg} (hr : r ∉ Millipede.X64.cArgRegs) :
    Sel.PMove.par f (cMoves k c ws) (.inl r) = f (.inl r) := by
  refine Sel.PMove.par_of_not f fun q hq => hr ?_
  obtain ⟨r', hr', he⟩ := cMoves_mem_dst hq
  have e : r = r' := by simpa using he
  exact e ▸ hr'

theorem argReg_ne_r10 (i : Nat) : argReg i ≠ .r10 := by
  unfold argReg; rcases i with _ | _ | _ | _ | _ | _ | _ <;> simp [argRegs]

/-- The operand words of a well-formed C call lie below the frame. -/
theorem cWords_below {fr : Nat} (base : String) : ∀ {args : List Flat.ExtArg} {j : Nat}
    {ca : Millipede.X64.CArgs}, Millipede.X64.cArgsOf base j args = some ca →
    (∀ o, Flat.ExtArg.word o ∈ args → Lin.OpsBelow [o] fr) →
    (∀ a l, Flat.ExtArg.mem a l ∈ args → Lin.OpsBelow [a, l] fr) →
    (∀ a l, Flat.ExtArg.outMem a l ∈ args → Lin.OpsBelow [a, l] fr) →
    ∀ o, Millipede.X64.CWord.op o ∈ ca.words → Lin.OpsBelow [o] fr
  | [], _, _, hc, _, _, _ => by cases hc; simp
  | .word w :: as, j, ca, hc, h1, h2, h3 => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    have ih := cWords_below base hc' (fun o h => h1 o (List.mem_cons_of_mem _ h))
      (fun a l h => h2 a l (List.mem_cons_of_mem _ h)) (fun a l h => h3 a l (List.mem_cons_of_mem _ h))
    intro o ho
    simp only [List.mem_cons, Millipede.X64.CWord.op.injEq] at ho
    rcases ho with rfl | ho
    · exact h1 _ List.mem_cons_self
    · exact ih o ho
  | .mem w l :: as, j, ca, hc, h1, h2, h3 => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    have ih := cWords_below base hc' (fun o h => h1 o (List.mem_cons_of_mem _ h))
      (fun a l h => h2 a l (List.mem_cons_of_mem _ h)) (fun a l h => h3 a l (List.mem_cons_of_mem _ h))
    have h := h2 _ _ List.mem_cons_self
    intro o ho
    simp only [List.mem_cons, Millipede.X64.CWord.op.injEq] at ho
    rcases ho with rfl | rfl | ho
    · simp_all [Lin.OpsBelow]
    · simp_all [Lin.OpsBelow]
    · exact ih o ho
  | .outMem w l :: as, j, ca, hc, h1, h2, h3 => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    have ih := cWords_below base hc' (fun o h => h1 o (List.mem_cons_of_mem _ h))
      (fun a l h => h2 a l (List.mem_cons_of_mem _ h)) (fun a l h => h3 a l (List.mem_cons_of_mem _ h))
    have h := h3 _ _ List.mem_cons_self
    intro o ho
    simp only [List.mem_cons, Millipede.X64.CWord.op.injEq] at ho
    rcases ho with rfl | rfl | ho
    · simp_all [Lin.OpsBelow]
    · simp_all [Lin.OpsBelow]
    · exact ih o ho
  | .bytes _ :: as, j, ca, hc, h1, h2, h3 => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    have ih := cWords_below base hc' (fun o h => h1 o (List.mem_cons_of_mem _ h))
      (fun a l h => h2 a l (List.mem_cons_of_mem _ h)) (fun a l h => h3 a l (List.mem_cons_of_mem _ h))
    intro o ho
    simp only [List.mem_cons, reduceCtorEq, Millipede.X64.CWord.op.injEq, false_or] at ho
    rcases ho with rfl | ho
    · simp [Lin.OpsBelow]
    · exact ih o ho
  | .out _ :: _, _, _, hc, _, _, _ => by cases hc
  | .wordOut _ :: as, j, ca, hc, h1, h2, h3 => by
    simp only [Millipede.X64.cArgsOf] at hc
    exact cWords_below base hc (fun o h => h1 o (List.mem_cons_of_mem _ h))
      (fun a l h => h2 a l (List.mem_cons_of_mem _ h)) (fun a l h => h3 a l (List.mem_cons_of_mem _ h))

/-- Every data item named by an argument word of a C call is one of the call's constant buffers. -/
theorem cArgsOf_items (base : String) : ∀ {args : List Flat.ExtArg} {j : Nat} {ca : Millipede.X64.CArgs},
    Millipede.X64.cArgsOf base j args = some ca →
    ∀ nm, Millipede.X64.CWord.data nm ∈ ca.words → ∃ bs, (nm, bs) ∈ ca.items
  | [], _, _, hc => by cases hc; simp
  | .word _ :: as, j, ca, hc | .mem _ _ :: as, j, ca, hc | .outMem _ _ :: as, j, ca, hc => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    intro nm hm
    simp only [List.mem_cons, reduceCtorEq, false_or] at hm
    exact cArgsOf_items base hc' nm hm
  | .bytes bs :: as, j, ca, hc => by
    simp only [Millipede.X64.cArgsOf, Option.map_eq_some_iff] at hc
    obtain ⟨ca', hc', rfl⟩ := hc
    intro nm hm
    simp only [List.mem_cons, Millipede.X64.CWord.data.injEq, reduceCtorEq, false_or] at hm
    rcases hm with rfl | hm
    · exact ⟨bs, List.mem_cons_self⟩
    · obtain ⟨bs', h⟩ := cArgsOf_items base hc' nm hm
      exact ⟨bs', List.mem_cons_of_mem _ h⟩
  | .out _ :: _, _, _, hc => by cases hc
  | .wordOut _ :: as, j, ca, hc => by
    simp only [Millipede.X64.cArgsOf] at hc
    exact cArgsOf_items base hc

open Millipede.X64 in
/-- The moves of a C call's block, from a machine state related to the Lin state, put operand
word `i` into argument register `i`, keep every register but the argument registers and `r10`,
the memory, the world and `rsp`, and are straight-line code. -/
theorem run_cMoves {k c : Nat} {mb : Sel.Flags} {al : Lin.Prog → Bool} {err : String} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}
    {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}
    (hk : KC k c) {oracle : Oracle}
    {s : Lin.State} {m : MState Regs} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (hM : Sel.MatchAt (conv k c mb (Compile.cPlatOf al err) bt lf) P AP symTab lo N s m fn f a j)
    (hok : (selector k c mb (lf.live P) (Compile.cPlatOf al err) (Sel.fnSym P.main) P).fnOk fn = true)
    {ws : List CWord} (hos : ∀ o, CWord.op o ∈ ws → Lin.OpsBelow [o] fn.frame) (h6 : ws.length ≤ 6)
    {ms : List (Millipede.X64.Place × Millipede.X64.Place)}
    (hms : Sel.PMove.seq (.inl .r10) 16 (cMoves k c ws) = some ms) :
    ∃ t₁, Sel.runIs (A := arch) linux oracle (ms.flatMap (emit k c)) m = some t₁ ∧
      t₁.mem = m.mem ∧ t₁.world = m.world ∧ t₁.regs.gpr .rsp = m.regs.gpr .rsp ∧
      (∀ i (h : i < ws.length) o, ws[i] = .op o → t₁.regs.gpr (argReg i) = o.eval s.frame) ∧
      (∀ r, r ∉ cArgRegs → r ≠ .r10 → t₁.regs.gpr r = m.regs.gpr r) ∧
      ∀ i ∈ ms.flatMap (emit k c),
        Sel.StraightC (conv k c mb (Compile.cPlatOf al err) bt lf) linux oracle i := by
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := (Compile.cPlatOf al err)) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (bt := bt) (lf := lf) (lvo := lf.live P)
    (ms := Sel.fnSym P.main) (Ps := P) hk (platOk_linuxC true al err)
  -- every move is into an argument register, from an operand's place
  have hmsOk : ∀ p ∈ cMoves k c ws, (selOps k c mb (Compile.cPlatOf al err)).EmitOk (k + c) fn.frame p := by
    intro p hp
    simp only [cMoves, List.mem_filterMap] at hp
    obtain ⟨⟨r, w⟩, hrw, hg⟩ := hp
    cases w with
    | data _ => cases hg
    | op o =>
      cases hg
      have hr := List.of_mem_zip hrw
      refine ⟨⟨r, rfl, ?_⟩, Sel.Ops.emitOk_place (O := selOps k c mb (Compile.cPlatOf al err)) (hos o hr.2)⟩
      have h1 := hr.1
      simp only [cArgRegs, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact free_of
  obtain ⟨hl, t₁, h1, h2, h3, h4, -, h5⟩ := hE.run_seq hO hM hok (tmp := .r10) free_of hms hmsOk
    (cMoves_nodup k c ws) (cMoves_ne_r10 k c ws) (t := m) rfl rfl hM.halted trivial
  refine ⟨t₁, by rw [← emit_eq (mb := mb) (pl := (Compile.cPlatOf al err))]; exact h1, h2, h3, h4,
    fun i hi o hw => ?_, fun r hr hr10 => ?_,
    by rw [← emit_eq (mb := mb) (pl := (Compile.cPlatOf al err))]; exact hE.straight_emit hO oracle ms hl⟩
  · exact ((h5 (argReg i) (argReg_ne_r10 i)).trans (par_cMoves_arg k c ws _ hi h6 hw)).trans
      (hO.view_place hM (hos o (hw ▸ List.getElem_mem hi)) (fun _ _ _ => rfl))
  · exact (h5 r hr10).trans (par_cMoves_other k c ws _ hr)

theorem cLeasOf_op (r : Reg) (rs : List Reg) (o : Flat.Operand) (ws : List Millipede.X64.CWord) :
    cLeasOf (r :: rs) (.op o :: ws) = cLeasOf rs ws := by simp [cLeasOf]

theorem cLeasOf_data (r : Reg) (rs : List Reg) (nm : String) (ws : List Millipede.X64.CWord) :
    cLeasOf (r :: rs) (.data nm :: ws) = .lea r (.sym nm) :: cLeasOf rs ws := by simp [cLeasOf]

theorem cLeasOf_nil (rs : List Reg) : cLeasOf rs [] = [] := by simp [cLeasOf]

open Millipede.X64 in
/-- With no `lea`s, a state is a segment of no instructions to itself. -/
theorem seg_nil {k c : Nat} {mb : Sel.Flags} {al : Lin.Prog → Bool} {err : String} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn} {oracle : Oracle}
    {symTab : String → Option UInt64} {refAddr : Asm.Ref → Option UInt64} {W : Nat} {rest : List SI}
    {t : MState Regs} (cy : Nat) (hc : Sel.SeqAt (A := arch) t.mem refAddr t.regs.rip rest)
    (hwx : t.mem.WxorX) :
    Sel.Seg (A := arch) linux oracle (conv k c mb (Compile.cPlatOf al err) bt lf) symTab W t cy 0 t := by
  have hc0 := (Sel.seqAt_append (xs := []) asmLaws hc).1
  exact (Sel.Ops.seg_straight (is := []) asmLaws laws cy hc0 rfl hwx (by simp) rfl).1

open Millipede.X64 in
/-- The `lea`s of a C call's block, from a state at their code, load the address of each constant
buffer's data item into its register and keep every other register, the memory, the world and
`rsp`, as one segment of straight-line code. -/
theorem run_cLeas {k c : Nat} {mb : Sel.Flags} {al : Lin.Prog → Bool} {err : String} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn} {oracle : Oracle}
    {symTab : String → Option UInt64} {refAddr : Asm.Ref → Option UInt64} {W : Nat} :
    ∀ (rs : List Reg) (ws : List CWord) (rest : List SI) (t : MState Regs) (cy : Nat),
      Sel.SeqAt (A := arch) t.mem refAddr t.regs.rip (cLeasOf rs ws ++ rest) → t.mem.WxorX →
      t.world.halted = false → (∀ r ∈ rs, r ∈ cArgRegs) → rs.Nodup →
      (∀ nm, CWord.data nm ∈ ws → refAddr (.sym nm) = some ((symTab nm).getD 0)) →
      ∃ t', Sel.Seg (A := arch) linux oracle (conv k c mb (Compile.cPlatOf al err) bt lf) symTab W t cy
          (cLeasOf rs ws).length t' ∧
        t'.regs.rip = t.regs.rip + UInt64.ofNat (Asm.seqSize arch (cLeasOf rs ws)) ∧
        t'.mem = t.mem ∧ t'.world = t.world ∧
        (∀ i (h1 : i < rs.length) (h2 : i < ws.length) nm, ws[i] = .data nm →
          t'.regs.gpr rs[i] = (symTab nm).getD 0) ∧
        (∀ i (h1 : i < rs.length) (h2 : i < ws.length) o, ws[i] = .op o →
          t'.regs.gpr rs[i] = t.regs.gpr rs[i]) ∧
        ∀ r, r ∉ rs → t'.regs.gpr r = t.regs.gpr r
  | [], ws, rest, t, cy, hc, hwx, _, _, _, _ => by
    simp only [cLeasOf, List.zip_nil_left, List.filterMap_nil, List.nil_append] at hc ⊢
    exact ⟨t, seg_nil cy hc hwx, by simp [Asm.seqSize], rfl, rfl, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ _ => rfl⟩
  | _ :: _, [], rest, t, cy, hc, hwx, _, _, _, _ => by
    simp only [cLeasOf_nil, List.nil_append] at hc ⊢
    exact ⟨t, seg_nil cy hc hwx, by simp [Asm.seqSize], rfl, rfl, fun _ _ h => by simp at h,
      fun _ _ h => by simp at h, fun _ _ => rfl⟩
  | r :: rs, .op o :: ws, rest, t, cy, hc, hwx, hh, hrs, hnd, hD => by
    rw [cLeasOf_op] at hc ⊢
    obtain ⟨t', S, hrip, hm, hw, hd, ho, hr⟩ := run_cLeas rs ws rest t cy hc hwx hh
      (fun r h => hrs r (List.mem_cons_of_mem _ h)) (List.nodup_cons.1 hnd).2
      (fun nm h => hD nm (List.mem_cons_of_mem _ h))
    refine ⟨t', S, hrip, hm, hw, fun i h1 h2 nm hwi => ?_, fun i h1 h2 o' hwi => ?_,
      fun r' hr' => hr r' (fun h => hr' (List.mem_cons_of_mem _ h))⟩
    · cases i with
      | zero => simp at hwi
      | succ i => exact hd i (by simpa using h1) (by simpa using h2) nm (by simpa using hwi)
    · cases i with
      | zero => exact hr r (List.nodup_cons.1 hnd).1
      | succ i => exact ho i (by simpa using h1) (by simpa using h2) o' (by simpa using hwi)
  | r :: rs, .data nm :: ws, rest, t, cy, hc, hwx, hh, hrs, hnd, hD => by
    rw [cLeasOf_data] at hc ⊢
    -- the first `lea` as a segment of one instruction
    rw [List.cons_append, show ∀ (y : SI) ys, y :: ys = [y] ++ ys from fun _ _ => rfl] at hc
    obtain ⟨h1c, h2c⟩ := Sel.seqAt_append asmLaws hc
    obtain ⟨ins, code, hr, he, hcd⟩ := h1c
    have hrc : r ∈ cArgRegs := hrs r List.mem_cons_self
    have hrsp : r ≠ .rsp := by
      simp only [cArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hrc
      rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hfree : Free k r := by
      simp only [cArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hrc
      rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact free_of
    obtain ⟨pre, hins, hlen1, hpre, hrun⟩ := ops_run_sym (oracle := oracle) (xs := []) (ys := [])
      hrsp (hD nm List.mem_cons_self) hr
    simp only [List.nil_append, List.append_nil] at hins
    subst hins
    obtain ⟨i0, rfl⟩ := List.length_eq_one_iff.1 hlen1
    obtain ⟨t1, hrun1, hm1, hw1, hsp1, hr1, hk1⟩ := hrun [] t rfl (by simp) hh
    have hsC : ∀ i ∈ [i0], Sel.StraightC (conv k c mb (Compile.cPlatOf al err) bt lf) linux oracle i :=
      scw fun i hi => ⟨(hpre i hi).2.1, (hpre i hi).2.2.1, by rw [(hpre i hi).2.2.2]; exact wr1 hfree⟩
    obtain ⟨S1, hpc1⟩ := Sel.Ops.seg_straight (w := W) (symTab := symTab) asmLaws laws cy ⟨[i0], code, hr, he, hcd⟩ hr hwx hsC hrun1
    -- the rest of the `lea`s from there
    obtain ⟨t', S2, hrip, hm, hw, hd, ho, hrr⟩ := run_cLeas rs ws rest t1 (cy + 1)
      (by rw [hm1]; exact (show t1.regs.rip = _ from hpc1) ▸ h2c) (hm1 ▸ hwx) (hw1 ▸ hh)
      (fun r h => hrs r (List.mem_cons_of_mem _ h)) (List.nodup_cons.1 hnd).2
      (fun nm h => hD nm (List.mem_cons_of_mem _ h))
    have hnot : r ∉ rs := (List.nodup_cons.1 hnd).1
    refine ⟨t', by rw [List.length_cons, Nat.add_comm]; exact S1.trans S2, ?_, hm.trans hm1,
      hw.trans hw1, fun i h1 h2 nm' hwi => ?_, fun i h1 h2 o' hwi => ?_, fun r' hr' => ?_⟩
    · rw [hrip, show t1.regs.rip = _ from hpc1]
      simp only [Asm.seqSize, UInt64.ofNat_add, UInt64.add_assoc, Nat.add_zero]
      rfl
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Millipede.X64.CWord.data.injEq] at hwi ⊢
        subst hwi
        rw [hrr r hnot, hr1]
      | succ i => exact hd i (by simpa using h1) (by simpa using h2) nm' (by simpa using hwi)
    · cases i with
      | zero => simp at hwi
      | succ i =>
        have hne : rs[i]'(by simpa using h1) ≠ r := fun e => hnot (e ▸ List.getElem_mem _)
        simp only [List.getElem_cons_succ]
        rw [ho i (by simpa using h1) (by simpa using h2) o' (by simpa using hwi), hk1 _ hne]
    · simp only [List.mem_cons, not_or] at hr'
      rw [hrr r' hr'.2, hk1 r' hr'.1]

/-- A call site of a selected program lies in the code of one of its functions. -/
theorem codeAt_of_ownSite {P : Lin.Prog} {AP : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {y : UInt64} (h : Sel.ownSite P AP symTab y = true) :
    CodeAt AP symTab y := by
  simp only [Sel.ownSite, List.any_eq_true] at h
  obtain ⟨g, hg, hb⟩ := h
  cases hs : symTab g.name with
  | none => simp [hs] at hb
  | some b =>
    simp only [hs, Option.any_some, decide_eq_true_eq] at hb
    exact ⟨g, List.mem_of_mem_take hg, b, hs, hb⟩

/-- An address outside the code of a selected program is the symbol address of none of its own
functions, when every function has code and selects to code of positive size, because a function's
symbol address is then the first byte of its code. -/
theorem ownSym_ne {P : Lin.Prog} {AP : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {ag : UInt64} (hcode : ∀ g, Sel.HasCode P g)
    (hz : Sel.CodeSized P AP) (hag : ¬ CodeAt AP symTab ag) :
    ∀ g ∈ AP.funs.take P.funs.length, symTab g.name ≠ some ag := by
  intro g hg hs
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hg
  simp only [List.length_take] at hi
  have hP : i < P.funs.length := by omega
  have hA : AP.funs[i]? = some g := by
    rw [← hgi, List.getElem_take]; exact List.getElem?_eq_getElem _
  have hpos := hz i _ g (List.getElem?_eq_getElem hP) (hcode i _ (List.getElem?_eq_getElem hP)) hA
  exact hag ⟨g, List.mem_of_getElem? hA, ag, hs, by simpa using hpos⟩

/-- A pair in a machine run that counts the program's own calls stays in it across a leg that
passes no counted entry, with any Lin state of the same blocks, because the run's count does not
grow along the leg. -/
theorem runAt_quiet {A : Asm.Arch} {abi : Abi A.isa} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {oracle : Oracle} {fillOf : (Sel.M abi).State → Fill}
    {m₀ m m' : MState A.isa.Regs} {s s' : Lin.State} {t n : Nat}
    (hR : Sel.RunAt abi (Sel.machRun abi oracle (fun x => Sel.ownEntry P AP symTab x.1) fillOf m₀) s (m, t))
    (hrun : (Sel.M abi).run oracle (m, t) n = some (m', t + n))
    (hq : Sel.Quiet abi P AP symTab oracle m t n) (hb : s'.blocks = s.blocks) :
    Sel.RunAt abi (Sel.machRun abi oracle (fun x => Sel.ownEntry P AP symTab x.1) fillOf m₀) s'
      (m', t + n) := by
  refine ⟨Sel.machRun_state_add hR.state hrun, hb ▸ hR.oracle, ?_⟩
  rw [hb, hR.calls]
  exact (Sel.entryCount_none _ fun i hi => by
    obtain ⟨x, hx⟩ := Sel.M_run_mid hrun (Nat.le_of_lt hi)
    rw [Sel.machRun_entryAt (Sel.machRun_state_add hR.state hx)]
    exact hq i hi _ hx).symm

/-- The simulation case of a call of a C function on x64 under the standard convention, for a
program `P` selected on the platform `cPlatOf al err`, which accepts C calls in the programs that
pass `al`, with live sets `lf` and any bottom activation `bt`. The C function `x` sits at `ag`, where its code conforms to the C ABI. From a machine state related
to a Lin state at a call of `x` whose argument kinds are `x`'s and whose buffers lie in live blocks,
as Lin's step requires, with `rsp` a multiple of 16 and with the stack of the call within `bound`,
which the stack region covers,
the following holds. There are a reply `r`, the C code's result words and the bytes of its output
buffer, and the C code's own events `es`, such that the machine runs at least one instruction and
at most the call's instruction count plus `x`'s declared cost at Lin's call to a state related up
to destroyed locations to `cAfter s d o`, where `o` is the outcome of Lin's step under the reply
`r` with the world extended by `es`, or, when `x` does not return, to a halted state with `o`'s
world. Every machine state of the run has its stack pointer within `bound` below the stack top. -/
def CCallSim.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (al : Lin.Prog → Bool) (err : String) (P : Lin.Prog) (AP : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (own : UInt64 → Prop)
    (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) (bound : Nat),
    Millipede.X64.KC k c → Stable Ctx →
    Millipede.X64.SelectedWith k c mb lf P AP (Compile.cPlatOf al err) → P.Wf → bound ≤ 8 * N →
    let C := Millipede.X64.conv k c mb (Compile.cPlatOf al err) bt lf
    ∀ (oracle : Oracle) (m₀ : MState Regs) (s : Lin.State) (m : MState Regs) (t : Nat) (fn : Lin.Fn)
      (f : Asm.Fn Millipede.X64.arch) (a : UInt64) (j : Nat) (x : CFn) (d : Nat)
      (args : List Flat.ExtArg) (n : Nat) (ag : UInt64),
      Ctx m.mem → Sel.MatchAt C P AP symTab lo N s m fn f a j →
      Sel.RunAt Millipede.X64.linux (Sel.ownRun Millipede.X64.linux C P AP symTab oracle m₀) s (m, t) →
      (m.regs.gpr .rsp).toNat % 16 = 0 →
      fn.code[s.pc]? = some (.ext x.sym x.noreturn d args (some n)) → cSig args = some x.kinds →
      Lin.extMemOk s.blocks s.frame args = true →
      symTab x.sym = some ag → x.Abi Ctx own ag →
      (∀ y, Sel.ownSite P AP symTab y = true → own y) → ¬ own ag →
      (∀ g ∈ AP.funs.take P.funs.length, symTab g.name ≠ some ag) →
      s.depth C.frameModel P + 8 * ((x.stack - 1) / 8 + 1) ≤ bound →
      ∃ (r : Reply) (es : List Event),
      let o := cOutcome x s args r es
      ∃ n' m', (Sel.M (A := Millipede.X64.arch) Millipede.X64.linux).run oracle (m, t) n' =
          some (m', t + n') ∧ 0 < n' ∧
        n' ≤ (Millipede.X64.counts k c mb (lf.live P) (Compile.cPlatOf al err)).ins P s.fn s.pc fn
            (.ext x.sym x.noreturn d args (some n)) + x.costAt args s.frame s.mem ∧
        ((x.noreturn = false ∧ ∃ s'', (C.flex P).R (cAfter s d o) s'' ∧
            Sel.RunAt Millipede.X64.linux (Sel.ownRun Millipede.X64.linux C P AP symTab oracle m₀) s''
              (m', t + n') ∧ ∃ fn' f' a' j', Sel.MatchAt C P AP symTab lo N s'' m' fn' f' a' j') ∨
          (x.noreturn = true ∧ m'.world = o.world)) ∧
        Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (fun y : MState Regs => (Sel.wa lo N - y.regs.gpr .rsp).toNat ≤ bound) (m, t) n' ∧
        Sel.Quiet Millipede.X64.linux P AP symTab oracle m t n'

open Millipede.X64 in
/-- A C call destroys every caller-saved location. -/
theorem kill_cCall {k c : Nat} {mb : Sel.Flags} {al : Lin.Prog → Bool} {err : String} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}
    {sym : String} {nr : Bool} {d n z : Nat} {args : List Flat.ExtArg} (h1 : k ≤ z) (h2 : z < k + c) :
    (conv k c mb (Compile.cPlatOf al err) bt lf).kill (.ext sym nr d args (some n)) z = true := by
  first
    | simp [conv, RegAlloc.Alloc.Classes.across, cls]; omega

/-- A preserved register is no argument register and not `r10`. -/
theorem preg_not_cArg {y : Nat} (hy : y < 6) :
    Millipede.X64.preg y ∉ Millipede.X64.cArgRegs ∧ Millipede.X64.preg y ≠ .r10 := by
  match y, hy with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide

/-- Stores keep which bytes are readable. -/
theorem readable_frame {m m' : Memory} (h : Memory.Frame m m') (a : UInt64) :
    m'.readable a = m.readable a := by
  simp [Memory.readable, Memory.permAt, Memory.page, h.1, h.2.1]

/-- The facts at the entry of a C function's code that the block of a C call reaches, which is
proof-only evidence: the machine is at the function's address with the return address pushed onto
stack word `j - 1`, the argument words in their registers and the output buffers in the stack from
stack word `j` up and accessible. -/
structure CEntry (lo N j : Nat) (x : CFn) (ag : UInt64) (vs : List UInt64) (t : MState Regs) :
    Prop where
  /-- the machine is at the function's address -/
  pc : t.regs.rip = ag
  /-- the return address sits in stack word `j - 1` -/
  sp : t.regs.gpr .rsp = Sel.wa lo (j - 1)
  /-- the stack pointer before the call is a multiple of 16 -/
  align : (lo + 8 * j) % 16 = 0
  /-- the caller's stack word lies inside the stack, which leaves room for the declared stack -/
  room : 1 ≤ j ∧ x.stack ≤ 8 * j ∧ j ≤ N
  /-- the stack is readable and writable and ends below `2^47` -/
  region : Sel.Region t.mem lo N
  /-- there is one argument word per argument register the function reads -/
  len : vs.length = cWords x.kinds
  /-- each argument register holds its word -/
  argv : ∀ i (h : i < vs.length), t.regs.gpr (argReg i) = vs[i]
  /-- the words fit the six argument registers -/
  six : vs.length ≤ 6
  /-- the output buffers lie from the caller's stack word up to `2^47` and are readable and
  writable -/
  out : ∀ r ∈ cOutRanges x.kinds vs, ∀ y, Memory.InRange r.1 r.2 y →
    lo + 8 * j ≤ y.toNat ∧ y.toNat < 2 ^ 47 ∧ t.mem.readable y = true ∧ t.mem.writable y = true
  /-- the world is running -/
  running : t.world.halted = false

/-- A byte of the stack the C function may use lies between its declared stack below the caller's
stack word and that word. -/
theorem CEntry.scratch {lo N j : Nat} {x : CFn} {ag : UInt64} {vs : List UInt64} {t : MState Regs}
    (he : CEntry lo N j x ag vs t) {y : UInt64} (hy : x.sig.Scratch (t.regs.gpr .rsp) y) :
    lo + 8 * (j - 1) - (x.stack - 8) ≤ y.toNat ∧ y.toNat < lo + 8 * (j - 1) := by
  have htop := he.region.top
  have hr := he.room
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := Sel.wa_toNat (by omega)
  have hb : (t.regs.gpr .rsp - UInt64.ofNat (x.sig.stack - 8)).toNat =
      lo + (8 * (j - 1) - (x.sig.stack - 8)) := by
    rw [he.sp, UInt64.toNat_sub_of_le, hwaj1]
    · simp [CFn.sig]; omega
    · rw [UInt64.le_iff_toNat_le, hwaj1]; simp [CFn.sig]; omega
  have h1 := toNat_inRange (by rw [hb]; simp only [CFn.sig]; omega) hy
  have h2 : (y - (t.regs.gpr .rsp - UInt64.ofNat (x.sig.stack - 8))).toNat < x.sig.stack - 8 := hy
  simp only [CFn.sig] at hb h1 h2
  omega

/-- The entry of a C function's code that the block of a C call reaches meets the precondition of
the function's signature. -/
theorem CEntry.pre {lo N j : Nat} {x : CFn} {ag : UInt64} {vs : List UInt64} {t : MState Regs}
    (he : CEntry lo N j x ag vs t) : Pre x.sig ag vs t := by
  have htop := he.region.top
  have hr := he.room
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := Sel.wa_toNat (by omega)
  -- the bytes the function owns are its output buffers, from stack word `j` up
  have hown : ∀ y, x.sig.Owned vs y → ∃ r ∈ cOutRanges x.kinds vs, Memory.InRange r.1 r.2 y :=
    fun _ hy => hy
  obtain ⟨hsv, hst, hsa⟩ := stackPre_of_six (sg := x.sig) he.len (by have := he.six; rw [he.len] at this; exact this)
    (s := t) (by rw [he.sp, hwaj1]; omega)
  exact
    { pc := he.pc
      align := by rw [he.sp, hwaj1]; have := he.align; omega
      len := he.len
      argv := fun i h _ _ => he.argv i h
      stackv := hsv
      stackTop := hst
      stackApart := hsa
      ret := ⟨_, by rw [he.sp]; exact Sel.readWord_wa he.region (by omega)⟩
      retW := fun i hi => by
        rw [he.sp, Sel.wa_add, Nat.add_assoc]; exact (he.region.rw _ (by omega)).2
      top := by rw [he.sp, hwaj1]; simp only [CFn.sig]; omega
      rw := fun y hy => by
        rcases hy with hy | hy
        · obtain ⟨r, hr, hy⟩ := hown y hy
          exact (he.out r hr y hy).2.2
        · have := he.scratch hy
          rw [eq_ofNat (a := y) (x := lo + (y.toNat - lo)) (by omega)]
          exact he.region.rw _ (by omega)
      apart := fun y hy ho => by
        obtain ⟨r, hr, ho⟩ := hown y ho
        have := (he.out r hr y ho).1; have := he.scratch hy; omega
      retApart := fun i hi => by
        have hy : (t.regs.gpr .rsp + UInt64.ofNat i).toNat = lo + 8 * (j - 1) + i := by
          rw [he.sp, Sel.wa_add]; simp; omega
        refine ⟨fun ho => ?_, fun hs => ?_⟩
        · obtain ⟨r, hr, ho⟩ := hown _ ho
          have := (he.out r hr _ ho).1; omega
        · have := he.scratch hs; omega
      running := he.running
      lent := LentPre.of_noShared (by simp [CFn.sig]) fun y ho => by
        obtain ⟨r, hr, hy⟩ := hown y ho
        exact (he.out r hr y hy).2.1 }

/-- The run of a C function's code from its entry is a leg on which every state meets `Q`, when
`Q` holds of every state whose stack pointer is within the declared stack. -/
theorem cCall_calleeLeg {oracle : Oracle} {Q E : MState Regs → Prop} {x : CFn} {t₂ t₃ : MState Regs}
    {n₃ c₃ : Nat} (T : Nat) (hrun : msem.run oracle (t₂, 0) n₃ = some (t₃, c₃))
    (hstk : ∀ i, i ≤ n₃ → ∃ z, msem.run oracle (t₂, 0) i = some z ∧
      (t₂.regs.gpr .rsp + 8 - z.1.regs.gpr .rsp).toNat ≤ x.stack)
    (hQ : ∀ y : MState Regs, (t₂.regs.gpr .rsp + 8 - y.regs.gpr .rsp).toNat ≤ x.stack → Q y)
    (hq : ∀ i, i < n₃ → ∀ z, msem.run oracle (t₂, 0) i = some z → E z.1) :
    Sel.LegE (A := Millipede.X64.arch) Millipede.X64.linux oracle Q E t₂ T c₃ t₃ := by
  -- trim the run to its clock, then shift the clock to `T`
  obtain ⟨-, hc3n, hrun'⟩ := run_trim (oracle := oracle) n₃ (t₂, 0) (t₃, c₃) hrun
  simp only [Nat.sub_zero] at hrun'
  have h := run_clock (oracle := oracle) T c₃ (t₂, 0) (t₃, c₃) hrun'
  simp only [Nat.zero_add] at h
  -- each state of the leg is the callee's run's state at the same index, with the clock shifted
  have hat : ∀ i, i ≤ n₃ → ∀ y, Millipede.X64.M.run oracle (t₂, T) i = some y → ∃ z,
      msem.run oracle (t₂, 0) i = some z ∧ (t₂.regs.gpr .rsp + 8 - z.1.regs.gpr .rsp).toNat ≤ x.stack ∧
        y.1 = z.1 := fun i hi y hy => by
    obtain ⟨z, hz, hb'⟩ := hstk i hi
    have h' := run_clock (oracle := oracle) T i (t₂, 0) z hz
    simp only [Nat.zero_add] at h'
    have : y = (z.1, z.2 + T) := by
      have := hy.symm.trans h'; cases this; rfl
    exact ⟨z, hz, hb', by rw [this]⟩
  refine ⟨by rw [h, Nat.add_comm c₃], fun i hi y hy => ?_, fun i hi y hy => ?_⟩
  · obtain ⟨z, -, hb', he⟩ := hat i (by omega) y hy
    rw [he]; exact hQ z.1 hb'
  · obtain ⟨z, hz, -, he⟩ := hat i (by omega) y hy
    rw [he]; exact hq i (by omega) z hz

/-- A C call leaves every byte from the caller's stack word `j` up to `2^47` outside the output
buffer as it was at the callee's entry, because that is Millipede's memory outside the call's
stack. -/
theorem cCall_bytesKept {x : CFn} {lo N j : Nat} {ag : UInt64} {vs : List UInt64}
    {t₂ t₃ : MState Regs} (hP : x.Returns vs t₂ t₃) (he : CEntry lo N j x ag vs t₂) :
    ∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < 2 ^ 47 →
      (∀ r ∈ cOutRanges x.kinds vs, ¬ Memory.InRange r.1 r.2 y) →
      t₃.mem.bytes y = t₂.mem.bytes y := by
  intro y h1 h2 hno
  have htop := he.region.top
  have hr := he.room
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := Sel.wa_toNat (by omega)
  have hsp8 : (t₂.regs.gpr .rsp + 8).toNat = lo + 8 * j := by
    rw [he.sp, UInt64.toNat_add, hwaj1]; simp; omega
  -- the byte lies above the return address and below `2^47`, so the callee keeps it
  refine hP.keeps _ ?_ (fun hs => by have := he.scratch hs; omega) hno
  show (_ - (t₂.regs.gpr .rsp + 8)).toNat < 2 ^ 47 - ((t₂.regs.gpr .rsp).toNat + 8)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsp8]; omega), hsp8]
  have : (t₂.regs.gpr .rsp).toNat + 8 = lo + 8 * j := by rw [he.sp, hwaj1]; omega
  omega

open Millipede.X64 in
/-- After a C call every location that survives it holds what it held before the block: a
preserved register, which the moves and the callee keep. -/
theorem cCall_keepLocs {k c : Nat} {mb : Sel.Flags} {al : Lin.Prog → Bool} {err : String} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}
    {x : CFn} {d n : Nat} {args : List Flat.ExtArg} (hk : KC k c) {m t₁ t₃ : MState Regs}
    (hpregs : ∀ y, y < 6 → t₃.regs.gpr (preg y) = t₁.regs.gpr (preg y))
    (hother : ∀ r, r ∉ cArgRegs → r ≠ .r10 → t₁.regs.gpr r = m.regs.gpr r) :
    ∀ z, z < k + c → z ≠ d →
      (z < k ∨ (conv k c mb (Compile.cPlatOf al err) bt lf).kill (.ext x.sym x.noreturn d args (some n)) z = false) →
      t₃.regs.gpr (loc k z) = m.regs.gpr (loc k z) := by
  intro z hz _ hzk
  have hzk' : z < k := by
    rcases hzk with h | h
    · exact h
    · exact Nat.lt_of_not_le fun h' => by rw [kill_cCall h' hz] at h; cases h
  have h6' : z < 6 := by have : k ≤ maxK := hk.1; simp only [maxK] at this; omega
  rw [loc_of_lt hzk', hpregs z h6']
  exact hother _ (preg_not_cArg h6').1 (preg_not_cArg h6').2

open Millipede.X64 in
/-- The call of a C function and the run of its code form one leg on which the stack pointer stays
within `W` bytes below its value at the call, when `W` covers the return address and the declared
stack. -/
theorem cCall_callLeg {oracle : Oracle} {E : MState Regs → Prop} {x : CFn} {W T n₃ c₃ : Nat}
    {m t₁ t₂ t₃ : MState Regs}
    (hst : M.step oracle (t₁, T) = some (t₂, T + 1))
    (hsp1 : t₁.regs.gpr .rsp = m.regs.gpr .rsp) (hsp28 : t₂.regs.gpr .rsp + 8 = m.regs.gpr .rsp)
    (hW : 8 ≤ W) (hxW : x.stack ≤ W) (hrun : msem.run oracle (t₂, 0) n₃ = some (t₃, c₃))
    (hstk : ∀ i, i ≤ n₃ → ∃ z, msem.run oracle (t₂, 0) i = some z ∧
      (t₂.regs.gpr .rsp + 8 - z.1.regs.gpr .rsp).toNat ≤ x.stack) (h₁ : E t₁)
    (hq : ∀ i, i < n₃ → ∀ z, msem.run oracle (t₂, 0) i = some z → E z.1) :
    Sel.LegE (A := arch) linux oracle (Sel.SpWin (A := arch) W m) E t₁ T (1 + c₃) t₃ := by
  have hQ : ∀ y : MState Regs, (t₂.regs.gpr .rsp + 8 - y.regs.gpr .rsp).toNat ≤ x.stack →
      Sel.SpWin (A := arch) W m y := fun y hy => by
    show (m.regs.gpr .rsp - y.regs.gpr .rsp).toNat ≤ W
    rw [← hsp28]; omega
  have L2 : Sel.LegE (A := arch) linux oracle (Sel.SpWin (A := arch) W m) E t₁ T 1 t₂ :=
    Sel.LegE.one hst (by show (m.regs.gpr .rsp - t₁.regs.gpr .rsp).toNat ≤ W; rw [hsp1]; simp)
      (by show (m.regs.gpr .rsp - t₂.regs.gpr .rsp).toNat ≤ W
          rw [← hsp28, show t₂.regs.gpr .rsp + 8 - t₂.regs.gpr .rsp = 8 by grind]; show 8 ≤ W; omega) h₁
  exact L2.trans (cCall_calleeLeg (T + 1) hrun hstk hQ hq)

/-- A state whose stack pointer is within `W` bytes below stack word `j` has its stack pointer
within `bound` below the stack top, when `W` plus the words from `j` to the top is within
`bound`. -/
theorem spWin_bound {W lo N j bound : Nat} {m : MState Regs} (hspm : m.regs.gpr .rsp = Sel.wa lo j)
    (hjN : j ≤ N) (htop : lo + 8 * N < 2 ^ 64) (hb : W + 8 * (N - j) ≤ bound) :
    ∀ y : MState Regs, Sel.SpWin (A := Millipede.X64.arch) W m y →
      (Sel.wa lo N - y.regs.gpr .rsp).toNat ≤ bound := fun y hy => by
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := Sel.wa_toNat (by omega)
  have hwaN : (Sel.wa lo N - Sel.wa lo j).toNat = 8 * (N - j) := by
    rw [UInt64.toNat_sub_of_le, hwaj, Sel.wa_toNat (by omega)]
    · omega
    · rw [UInt64.le_iff_toNat_le, hwaj, Sel.wa_toNat (by omega)]; omega
  have h1 : (m.regs.gpr .rsp - y.regs.gpr .rsp).toNat ≤ W := hy
  have := toNat_sub_le (Sel.wa lo N) (m.regs.gpr .rsp) (y.regs.gpr .rsp)
  rw [hspm] at this h1; omega

/-- The facts that the `call` of a C function's symbol establishes, from the state `t₁` before it
to the callee's entry `t₂`, which is proof-only evidence: the entry facts `CEntry`, the step, the
return address `ret` in stack word `j - 1`, and everything else as it was. -/
structure CCallEntry (oracle : Oracle) (lo N j : Nat) (x : CFn) (ag : UInt64) (vs : List UInt64)
    (T : Nat) (ret : UInt64) (t₁ t₂ : MState Regs) : Prop where
  /-- the callee's entry facts -/
  entry : CEntry lo N j x ag vs t₂
  /-- the `call` is one machine step -/
  step : Millipede.X64.M.step oracle (t₁, T) = some (t₂, T + 1)
  /-- the return address is in stack word `j - 1` -/
  ra : Sel.word t₂.mem lo (j - 1) = ret
  /-- every other stack word is as it was -/
  words : ∀ q, q < N → q ≠ j - 1 → Sel.word t₂.mem lo q = Sel.word t₁.mem lo q
  /-- every byte outside the return address is as it was -/
  bytes : ∀ y, ¬ Memory.InRange (Sel.wa lo (j - 1)) 8 y → t₂.mem.bytes y = t₁.mem.bytes y
  /-- every register but `rsp` is as it was -/
  regs : ∀ r, r ≠ .rsp → t₂.regs.gpr r = t₁.regs.gpr r
  /-- the world is as it was -/
  world : t₂.world = t₁.world
  /-- the push keeps the permissions -/
  frame : Memory.Frame t₁.mem t₂.mem
  /-- the push moves `rsp` down one word -/
  sp8 : t₂.regs.gpr .rsp + 8 = t₁.regs.gpr .rsp
  /-- the state before the push is a direct call to `ag` -/
  call : Millipede.X64.arch.isa.callAt t₁ = some ag

open Millipede.X64 in
/-- The `call` of a C function's symbol from stack word `j`, 16-aligned, with the argument words in
their registers and the output buffers below the stack, reaches the callee's entry. -/
theorem cCall_enter {oracle : Oracle} {lo N j T : Nat} {x : CFn} {ag p : UInt64} {vs : List UInt64}
    {refAddr : Asm.Ref → Option UInt64} {t₁ : MState Regs}
    (hc : Sel.SeqAt (A := arch) t₁.mem refAddr p [SI.call (.sym x.sym)])
    (hag : refAddr (.sym x.sym) = some ag) (hpc : t₁.regs.rip = p) (hsp : t₁.regs.gpr .rsp = Sel.wa lo j)
    (hR : Sel.Region t₁.mem lo N) (hh : t₁.world.halted = false) (hal : (lo + 8 * j) % 16 = 0)
    (hroom : 1 ≤ j ∧ x.stack ≤ 8 * j ∧ j ≤ N) (hlen : vs.length = cWords x.kinds)
    (hargv : ∀ i (h : i < vs.length), t₁.regs.gpr (argReg i) = vs[i]) (h6 : vs.length ≤ 6)
    (hout : ∀ m', Memory.Frame t₁.mem m' → ∀ r ∈ cOutRanges x.kinds vs, ∀ y, Memory.InRange r.1 r.2 y →
      lo + 8 * j ≤ y.toNat ∧ y.toNat < 2 ^ 47 ∧ m'.readable y = true ∧ m'.writable y = true) :
    ∃ t₂, CCallEntry oracle lo N j x ag vs T (p + UInt64.ofNat (Asm.seqSize arch [SI.call (.sym x.sym)]))
      t₁ t₂ := by
  have htop := hR.top
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := Sel.wa_toNat (by omega)
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := Sel.wa_toNat (by omega)
  obtain ⟨t₂, hst2, hrip2, hsp2, hra2, hw2, hF2, -, hR2, hq2, hby2, hg2⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := T) (lo := lo) (N := N) (i := j - 1) hc hag hpc
      (by rw [show j - 1 + 1 = j by omega]; exact hsp) (by omega) hR hh
  refine ⟨t₂,
    { pc := hrip2, sp := hsp2, align := hal, room := hroom, region := hR2, len := hlen
      argv := fun i h => by rw [hg2 _ (argReg_ne_rsp i), hargv i h]
      six := h6
      out := hout _ hF2
      running := by rw [hw2]; exact hh },
    hst2, hra2, hq2, hby2, hg2, hw2, hF2, ?_, callAt_callSym hc hag hpc⟩
  rw [hsp2, hsp]; apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, hwaj1, hwaj]; simp; omega

/-- The facts at the return of a C function's code, relative to the state `t₁` before the `call`,
which is proof-only evidence: the machine is back at the return address `ret` with the stack
pointer, the preserved registers and the bytes from the caller's stack word up outside the output
buffer as they were. -/
structure CReturn (lo N j : Nat) (x : CFn) (vs : List UInt64) (ret : UInt64) (t₁ t₃ : MState Regs) :
    Prop where
  /-- the machine is at the return address -/
  pc : t₃.regs.rip = ret
  /-- the stack is still readable and writable -/
  region : Sel.Region t₃.mem lo N
  /-- the bytes from the caller's stack word up to `2^47` outside the output buffer are as they
  were -/
  bytes : ∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < 2 ^ 47 →
    (∀ r ∈ cOutRanges x.kinds vs, ¬ Memory.InRange r.1 r.2 y) → t₃.mem.bytes y = t₁.mem.bytes y
  /-- the preserved registers are as they were -/
  pregs : ∀ y, y < 6 → t₃.regs.gpr (Millipede.X64.preg y) = t₁.regs.gpr (Millipede.X64.preg y)
  /-- the stack pointer is as it was -/
  sp : t₃.regs.gpr .rsp = t₁.regs.gpr .rsp
  /-- the call and the callee keep the permissions -/
  frame : Memory.Frame t₁.mem t₃.mem

/-- A C function's code that returns, `CFn.Returns`, from the entry that a `call` reached, returns
to the state before the `call` up to the result, the caller-saved registers and the bytes the call
may write. -/
theorem CCallEntry.ret {oracle : Oracle} {lo N j T : Nat} {x : CFn} {ag ret : UInt64}
    {vs : List UInt64} {t₁ t₂ t₃ : MState Regs} (hE : CCallEntry oracle lo N j x ag vs T ret t₁ t₂)
    (hP : x.Returns vs t₂ t₃) : CReturn lo N j x vs ret t₁ t₃ := by
  have he := hE.entry
  have hr := he.room
  have htop := he.region.top
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := Sel.wa_toNat (by omega)
  refine ⟨?_, Sel.region_frame he.region hP.frame,
    fun y h1 h2 hno => (cCall_bytesKept hP he y h1 h2 hno).trans (hE.bytes _ fun h => by
      have := toNat_inRange (by rw [hwaj1]; omega) h; rw [hwaj1] at this
      have : (y - Sel.wa lo (j - 1)).toNat < 8 := h
      omega),
    fun y hy => by rw [hP.saved _ (preg_mem_saved hy), hE.regs _ (preg_ne_rsp y)],
    by rw [hP.sp, hE.sp8], hE.frame.trans hP.frame⟩
  have h1 := hP.pc
  rw [he.sp, Sel.readWord_wa he.region (by omega), hE.ra] at h1
  exact (Option.some.inj h1).symm

open Millipede.X64 in
/-- The store of a C call's second result word is no code for a call without a second-word
destination, and otherwise `mov [r], rdx` for the preserved register of the destination's slot,
in a call without an output buffer. -/
theorem cHiStore_spec {k fr : Nat} {args : List Flat.ExtArg} {hs : List SI}
    (h : cHiStore k fr args = some hs) :
    (Flat.extHiArg args = none ∧ hs = []) ∨
      ∃ y, Flat.extHiArg args = some (.slot y) ∧ y < k ∧ y < fr ∧ Flat.extOutArg args = none ∧
        hs = ops [stWR .w64 .rdx (.base (loc k y) 0)] := by
  unfold cHiStore at h
  split at h
  · cases h; exact Or.inl ⟨‹_›, rfl⟩
  · rename_i y hy ho
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Or.inr ⟨y, hy, hc.1, hc.2, ho, rfl⟩
    · cases h
  · cases h

open Millipede.X64 in
/-- The store of a C call's second result word, `cHiStore`, run from a state at its code whose
preserved registers hold the frame `f`'s slots, and whose destination lies in a block that the
state's memory holds as Lin's memory `hp`, stores `rdx` as `hiStore` does. It is one segment of
straight-line code that keeps every register, the world and every byte outside `hiRange`. -/
theorem run_cHiStore {k c fr : Nat} {mb : Sel.Flags} {al : Lin.Prog → Bool} {err : String} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}
    {oracle : Oracle} {symTab : String → Option UInt64} {refAddr : Asm.Ref → Option UInt64} {W : Nat}
    {args : List Flat.ExtArg} {hs rest : List SI} (hhs : cHiStore k fr args = some hs)
    {f : Flat.Frame} {hp : Flat.Heap} {t : MState Regs}
    (hc : Sel.SeqAt (A := arch) t.mem refAddr t.regs.rip (hs ++ rest)) (hwx : t.mem.WxorX)
    (hh : t.world.halted = false) (hloc : ∀ y, y < k → y < fr → t.regs.gpr (loc k y) = f y)
    (hblk : ∀ a, Flat.extHiArg args = some a → ∃ (B : UInt64) (sz : Nat), Sel.BlockOk t.mem hp B sz ∧
      B.toNat + sz ≤ 2 ^ 47 ∧ (a.eval f - B).toNat + 8 ≤ sz) (cy : Nat) :
    ∃ t', Sel.Seg (A := arch) linux oracle (conv k c mb (Compile.cPlatOf al err) bt lf) symTab W t cy hs.length t' ∧
      t'.regs.rip = t.regs.rip + UInt64.ofNat (Asm.seqSize arch hs) ∧ Memory.Frame t.mem t'.mem ∧
      (∀ y, ¬ Memory.InRange (hiRange args f).1 (hiRange args f).2 y → t'.mem.bytes y = t.mem.bytes y) ∧
      (∀ y, Memory.InRange (hiRange args f).1 (hiRange args f).2 y →
        t'.mem.bytes y = hiStore args f hp (t.regs.gpr .rdx) y) ∧
      t'.world = t.world ∧ t'.regs.gpr = t.regs.gpr := by
  have hc0 := (Sel.seqAt_append asmLaws hc).1
  rcases cHiStore_spec hhs with ⟨hn, rfl⟩ | ⟨z, hz, hzk, hzf, -, rfl⟩
  · -- no second-word destination: no code
    refine ⟨t, seg_nil cy (by simpa using hc) hwx, by simp [Asm.seqSize], Memory.Frame.refl _,
      fun _ _ => rfl, fun y hy => absurd hy (by simp [hiRange, hn, Memory.InRange]), rfl, rfl⟩
  · -- `mov [r], rdx`, where `r` holds the destination's address inside a block
    obtain ⟨B, sz, hB, h47, hb⟩ := hblk _ hz
    simp only [Flat.Operand.eval] at hb
    have hBz : B + (f z - B) = f z := by first | simp | grind
    obtain ⟨mem', hst, hR', hF, hout⟩ := store_data hB h47 .w64 (f z - B) (t.regs.gpr .rdx) hb
    rw [hBz] at hst hR' hout
    let t' : MState Regs := { t with mem := mem', regs := { t.regs with rip := t.regs.rip + UInt64.ofNat (Sel.ilen (A := arch) (stWR .w64 .rdx (.base (loc k z) 0))) } }
    have hrun : Sel.runIs (A := arch) linux oracle [stWR .w64 .rdx (.base (loc k z) 0)] t = some t' := by
      have ha : f z = t.regs.gpr (loc k z) + sext32 0 := by
        rw [hloc z hzk hzf, show sext32 0 = 0 by decide, UInt64.add_zero]
      exact runIs_one hh (exec_stWR _ (by simp only [Mem.addr]; rw [← ha]; exact hst))
    obtain ⟨S, hpc⟩ := Sel.Ops.seg_straight (w := W) asmLaws laws cy hc0 (resolveAt_ops _ _) hwx
      (scw fun i hi => by
        rw [List.mem_singleton.1 hi]
        exact ⟨nofun, stWR_branches _ _ _, fun r' h => by simp [stWR, Instr.writes] at h⟩) hrun
    have hz' : hiRange args f = (f z, 8) := by simp [hiRange, hz, Flat.Operand.eval]
    refine ⟨_, S, hpc, hF, fun y hy => hout y (by rw [hz'] at hy; exact hy), fun y hy => ?_, rfl, rfl⟩
    rw [hz'] at hy
    have := Sel.blockOk_inRange hR' (ad := f z - B) (n := 8) hb (by rw [hBz]; exact hy)
    simpa [hiStore, hz, Flat.Operand.eval] using this

/-- The outcome of a returning C call answered by the reply its code gave: the result word is the
code's result, the output buffer holds the code's bytes and every other byte is Lin's. -/
theorem cOutcome_reply {x : CFn} {args : List Flat.ExtArg} (hk : cSig args = some x.kinds)
    {s : Lin.State} {vs : List UInt64} (hr : cOutRanges x.kinds vs =
      ((Flat.extOutArg args).map fun p => (p.1.eval s.frame, (p.2.eval s.frame).toNat)).toList)
    (hho : Flat.extHiArg args = none ∨ Flat.extOutArg args = none)
    (hnr : x.noreturn = false) (hsw : s.world.halted = false) (res res2 : UInt64)
    (h : Flat.Heap) (es : List Event) :
    let o := cOutcome x s args (x.reply vs res res2 h) es
    o.rets.headD 0 = res ∧ (∀ q ∈ cOutRanges x.kinds vs, ∀ y, Memory.InRange q.1 q.2 y → o.bytes y = h y) ∧
      ∀ y, (∀ q ∈ cOutRanges x.kinds vs, ¬ Memory.InRange q.1 q.2 y) →
        o.bytes y = hiStore args s.frame s.mem res2 y := by
  intro o
  obtain ⟨hres, hin, hout⟩ := extRun_reply x hk s.frame hr hho s.mem h hsw res res2
  simp only [o, cOutcome, hnr, List.headD_cons]
  exact ⟨hres, hin, hout⟩

open Millipede.X64 in
/-- `CCallSim.Statement` holds: the block of a C call and the callee run as the Lin step answered by
the reply that the callee gave. The proof runs the moves, the call and the callee as one segment, and lets `Sel.Ops.sim_set` store the result and rebuild the relation. -/
theorem ccallSim : CCallSim.Statement := by
  intro k c mb al err P AP symTab lo N Ctx own bt lf bound hk hCtx hsel hwf hbN C oracle m₀ s m t fn f a j x d
    args n ag hc hM hRA hal16 hi hkind hmo hag habi hownS hnotOwn hsym hdep
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := (Compile.cPlatOf al err)) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk
  -- the block: the moves, the `lea`s, the call and the store of `rax`
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨dd, hsi, hdata⟩ := hC.instr
  have hsi' : selInstr k c mb (lf.live P) P s.fn s.pc fn (.ext x.sym x.noreturn d args (some n))
      (Compile.cPlatOf al err) = .ok (b, dd) := hsi
  obtain ⟨-, -, hcb⟩ := selInstr_cCall hsi'
  obtain ⟨ca, hca, h6, hdd, ms, hms, hs, hhs, hb⟩ := cCallBlock_inv hkind hcb
  have hho : Flat.extHiArg args = none ∨ Flat.extOutArg args = none := by
    rcases cHiStore_spec hhs with ⟨hn, -⟩ | ⟨-, -, -, -, hno, -⟩
    · exact Or.inl hn
    · exact Or.inr hno
  have hcnt := counts_cCall hkind hsi'
  obtain ⟨hdx, hwo, hwm, hwq⟩ := hC.wf
  have hok := hC.sel.ok
  -- the argument words: an operand's value, or the address of a constant buffer's data item
  let vs := ca.words.map (cWordVal symTab s.frame)
  have hDat : ∀ nm, CWord.data nm ∈ ca.words →
      f.refAddr symTab a (.sym nm) = some ((symTab nm).getD 0) := by
    intro nm hnm
    obtain ⟨bs, hbs⟩ := cArgsOf_items _ hca nm hnm
    obtain ⟨Dd, hDd, -⟩ := hM.loaded.2 _ (hdata _ (hdd ▸ hbs))
    simp [Asm.Fn.refAddr, hDd]
  obtain ⟨t₁, hrun1, hmem1, hw1, hsp1, hargv1, hother1, hstr1⟩ :=
    run_cMoves (oracle := oracle) hk hM hok (cWords_below _ hca hwo hwm hwq) h6 hms
  -- the moves as a segment
  let W := 8 * ((x.stack - 1) / 8 + 1)
  let Xm := ops (ms.flatMap (emit k c))
  let Xl := cLeasOf cArgRegs ca.words
  have hcode := hC.code
  rw [hb, List.append_assoc] at hcode
  obtain ⟨S1, hpc1⟩ := Sel.Ops.seg_pre (w := W) asmLaws laws hM hcode (hO.resolveAt_op _ _) hstr1 hrun1 t
  obtain ⟨-, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  -- the `lea`s as a segment
  obtain ⟨u, SL, hripL, hmL, hwL, hdL, hoL, hrL⟩ := run_cLeas (k := k) (c := c) (mb := mb) (bt := bt)
    (lf := lf) (oracle := oracle) (symTab := symTab) (W := W) cArgRegs ca.words _ t₁
    (t + (ms.flatMap (emit k c)).length) (by rw [hmem1, show t₁.regs.rip = _ from hpc1]; exact hc₂)
    (hmem1 ▸ hM.wx) (by rw [hw1]; exact hM.halted) (fun _ h => h) (by decide) hDat
  obtain ⟨-, hc₃⟩ := Sel.seqAt_append asmLaws hc₂
  rw [show (SI.call (.sym x.sym) :: (hs ++ ops (stTo k c d .rax))) =
    [SI.call (.sym x.sym)] ++ (hs ++ ops (stTo k c d .rax)) from rfl] at hc₃
  obtain ⟨hc₃, hc₄⟩ := Sel.seqAt_append asmLaws hc₃
  have hmemU : u.mem = m.mem := hmL.trans hmem1
  have hspU : u.regs.gpr .rsp = m.regs.gpr .rsp := SL.sp.trans hsp1
  have hotherU : ∀ r, r ∉ cArgRegs → r ≠ .r10 → u.regs.gpr r = m.regs.gpr r :=
    fun r hr hr10 => (hrL r hr).trans (hother1 r hr hr10)
  -- the stack
  have hdl := hM.depth_le
  have hroom := Sel.matchAt_room hM
  have htop := hM.region.top
  have hspm : m.regs.gpr .rsp = Sel.wa lo j := hM.sp
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := Sel.wa_toNat (by omega)
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := Sel.wa_toNat (by omega)
  -- the output buffer lies in a live block
  have hrng := cOutRanges_words symTab s.frame _ args x.kinds 0 ca hkind hca
  have hout : ∀ r ∈ cOutRanges x.kinds vs, ∀ y, Memory.InRange r.1 r.2 y →
      lo + 8 * j ≤ y.toNat ∧ y.toNat < 2 ^ 47 ∧ m.mem.readable y = true ∧
        m.mem.writable y = true ∧ m.mem.bytes y = s.mem y := by
    intro r hr y hy
    rw [hrng] at hr
    cases ho : Flat.extOutArg args with
    | none => simp [ho] at hr
    | some pq =>
      obtain ⟨p, q⟩ := pq
      simp only [ho, Option.map_some, Option.toList_some, List.mem_singleton] at hr
      subst hr
      exact heldByte hM (extOut_holds hmo ho) y hy
  -- the call reaches the callee's entry
  obtain ⟨t₂, hE⟩ :=
    cCall_enter (oracle := oracle) (vs := ca.words.map (cWordVal symTab s.frame)) (T := t + ((ms.flatMap (emit k c)).length + Xl.length))
      (hmemU ▸ hc₃) hag (by rw [hripL, show t₁.regs.rip = _ from hpc1])
      (hspU.trans hspm) (hmemU ▸ hM.region) (by rw [hwL, hw1]; exact hM.halted)
      (by rw [hspm, hwaj] at hal16; omega) ⟨by omega, by omega, hroom.1⟩
      (by simp only [List.length_map]; exact cArgsOf_length _ args x.kinds 0 ca hkind hca)
      (fun i h => by
        have h2 : i < ca.words.length := by simpa [vs] using h
        have h1 : i < cArgRegs.length := by simp [cArgRegs]; omega
        simp only [List.getElem_map]
        rw [← argReg_eq (show i < 6 by omega)]
        cases hw : ca.words[i] with
        | op o =>
          rw [hoL i h1 h2 o hw, argReg_eq (show i < 6 by omega), hargv1 i h2 o hw]; rfl
        | data nm => rw [hdL i h1 h2 nm hw]; rfl)
      (by simp only [List.length_map]; omega)
      (fun m' hF r hr y hy => by
        rw [hmemU] at hF
        obtain ⟨h1, h2, h3, h4, -⟩ := hout r hr y hy
        exact ⟨h1, h2, by rw [readable_frame hF]; exact h3, by rw [Sel.writable_frame hF]; exact h4⟩)
  obtain ⟨he, hst2, -, -, -, -, hw2, hF2, hsp28, hcall⟩ := id hE
  have hw2' : t₂.world = s.world := by rw [hw2, hwL, hw1, hM.world]
  have hF02 : Memory.Frame m.mem t₂.mem := hmemU ▸ hF2
  -- the callee's run
  obtain ⟨n₃, t₃, c₃, hrun3, hcost3, hstk3, ⟨es, hes⟩, hown3, hpost3⟩ :=
    habi oracle vs t₂ (hCtx _ _ hF02 hc) he.pre
  rw [hw2'] at hes
  have hcost' : c₃ ≤ x.costAt args s.frame s.mem := by
    rw [← x.costOf_words symTab s.frame t₂.mem.bytes s.mem hkind hca]; exact hcost3
  refine ⟨x.reply vs (t₃.regs.gpr .rax) (t₃.regs.gpr .rdx) t₃.mem.bytes, es, ?_⟩
  intro o
  -- the legs of the run, within `W` bytes below `rsp` at the call
  have hsp28 : t₂.regs.gpr .rsp + 8 = m.regs.gpr .rsp := hsp28.trans hspU
  -- no state of the run before its end is a counted entry: the call targets a C function, which
  -- is no own function, and the C code runs outside the program's code
  let E : MState Regs → Prop := fun y => Sel.ownEntry P AP symTab y = false
  have hEnc : ∀ y, Sel.NoCall (A := arch) y → E y := fun y h => Sel.ownEntry_of_callAt h
  have hEc : ∀ y : MState Regs, ¬ own y.regs.rip → E y := fun y h => by
    show Sel.ownEntry P AP symTab y = false
    simp only [Sel.ownEntry, Bool.and_eq_false_iff]
    exact .inl (.inr (Bool.eq_false_iff.2 fun h' => h (hownS _ h')))
  have hq3 : ∀ i, i < n₃ → ∀ z, msem.run oracle (t₂, 0) i = some z → E z.1 := fun i hi z hz => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · cases hz; exact hEc _ (by rw [he.pc]; exact hnotOwn)
    · exact hEc _ (hown3 i z hpos hi hz)
  have L23 := cCall_callLeg (W := W) (E := E) hst2 hspU hsp28 (by omega) (by omega) hrun3 hstk3
    (Sel.ownEntry_of_target hcall hsym) hq3
  have S1L := S1.trans SL
  have L := (S1L.mono hEnc).leg.trans L23
  -- the stack bound
  have hB := spWin_bound (W := W) (bound := bound) hspm hroom.1 (by omega) (by omega)
  have hblen : b.length = (ms.flatMap (emit k c)).length + (cLeasOf cArgRegs ca.words).length + 1 +
      hs.length + (stTo k c d .rax).length := by
    rw [hb]; simp [ops]; omega
  split at hpost3
  · -- the callee halted
    have hW : t₃.world = o.world := by
      show t₃.world = ⟨_, x.noreturn⟩
      rw [‹x.noreturn = true›, ← hes, ← hpost3]
    refine ⟨_, t₃, L.run, by omega, ?_, Or.inr ⟨‹_›, hW⟩, L.all.mono hB, L.quiet⟩
    rw [hcnt, hblen]
    exact (fun (A B H S cc K : Nat) (h : cc ≤ K) => (by omega : A + B + (1 + cc) ≤ A + B + 1 + H + S + K))
      _ _ _ _ _ _ hcost'
  · rename_i hh
    have hnr : x.noreturn = false := by simpa using hh
    have hP := hpost3
    have hh' : o.world.halted = false := hnr
    have hW : t₃.world = o.world := by
      show t₃.world = ⟨_, x.noreturn⟩
      rw [hnr, ← hes, ← hP.running]
    -- Lin's step under the reply: the result word is `rax`, the output buffer holds the callee's
    -- bytes and every other byte is Lin's, with `rdx` at the second-word destination
    obtain ⟨hv, hinB, houtB⟩ := cOutcome_reply hkind hrng hho hnr (hM.world ▸ hM.halted)
      (t₃.regs.gpr .rax) (t₃.regs.gpr .rdx) t₃.mem.bytes es
    -- the callee's return
    have hRt := hE.ret hP
    have hF13 : Memory.Frame m.mem t₃.mem := hmemU ▸ hRt.frame
    have hK := cCall_keepLocs (mb := mb) (al := al) (err := err) (bt := bt) (lf := lf) (x := x) (d := d) (n := n)
      (args := args) hk hRt.pregs hotherU
    -- the store of the second word, after the call, into a live block that the call left alone
    have hc₄' : Sel.SeqAt (A := arch) t₃.mem (f.refAddr symTab a) t₃.regs.rip
        (hs ++ ops (stTo k c d .rax)) := by
      obtain ⟨ins, code, h1, h2, h3⟩ := hc₄
      rw [hRt.pc]
      exact ⟨ins, code, h1, h2, Sel.codeAt_frame hM.wx hF13 _ _ h3⟩
    obtain ⟨t₄, Seg3, hpc4, hF34, hout4, hin4, hw4, hr4⟩ := run_cHiStore (mb := mb) (bt := bt) (lf := lf)
      (oracle := oracle) (symTab := symTab) (W := W) (f := s.frame) (hp := s.mem) hhs hc₄'
      (Memory.Frame.wxorx hF13 hM.wx) (hW ▸ hh')
      (fun y hyk hyf => by
        have h6' : y < 6 := by have : k ≤ maxK := hk.1; simp only [maxK] at this; omega
        rw [loc_of_lt hyk, hRt.pregs y h6', hotherU _ (preg_not_cArg h6').1 (preg_not_cArg h6').2,
          ← loc_of_lt hyk]
        first
          | exact hO.get_preg hM (by show y < k + c; omega) hyf
          | simpa using hO.get_preg hM (by show y < k + c; omega) hyf)
      (fun p hp => by
        -- a call with a second-word destination has no output buffer, so the callee kept the block
        have hno : Flat.extOutArg args = none := by
          rcases cHiStore_spec hhs with ⟨hn, -⟩ | ⟨-, -, -, -, hno, -⟩
          · rw [hn] at hp; cases hp
          · exact hno
        obtain ⟨B, sz, hB, h47, hb, hlo⟩ := hM.access (extHi_holds hmo hp)
        refine ⟨B, sz, Sel.blockOk_bytes hB hF13 fun i hi => ?_, h47, hb⟩
        have hBi : (B + UInt64.ofNat i).toNat = B.toNat + i := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp; omega
        rw [hRt.bytes _ (by omega) (by omega) (by simp [hrng, hno]), hmemU]) _
    -- Lin's memory after the call is the machine's inside the bytes `cWrite` the call may write,
    -- and Lin's memory before the call elsewhere
    have hM₁ : Sel.MatchAt C P AP symTab lo N { s with mem := o.bytes } { m with mem := t₄.mem }
        fn f a j :=
      matchAt_cCall hM hmo hho hrng (hF13.trans hF34)
        (fun y h1 h2 hno => (hRt.bytes y h1 h2 hno).trans (by rw [hmemU])) hout4 hin4 hinB houtB
    -- the moves, the call and the callee, and the store of the second word, as one run
    have Seg2 : Sel.SegE (A := arch) linux oracle C symTab W E u
        (t + ((ms.flatMap (emit k c)).length + Xl.length)) (1 + c₃) t₃ :=
      ⟨L23.mono (fun _ h => Sel.spWin_congr hspU.symm h) (fun _ h => h), hRt.sp,
        hRt.frame, fun h => KeepsCaller.of_eq (fun y _ hy => hRt.pregs y (by simp only [maxK] at hy; omega)) h, rfl⟩
    obtain ⟨m', hrun', hR', hall', hq'⟩ := Sel.Ops.sim_setE hO asmLaws laws hM hok hC.blk hi hdx
      (fun y h => by simpa [RegAlloc.Live.defs] using h) hsel.clobOk
      (hO.saves_of hM hi (by simp [RegAlloc.Live.defs]) hdx (by simp))
      (X := Xm ++ Xl ++ [SI.call (.sym x.sym)] ++ hs) (post := stTo k c d .rax) (Or.inl ⟨rfl, trivial⟩)
      (by rw [hb]; simp only [Xm, Xl, ops, List.append_assoc, List.cons_append, List.nil_append]; rfl)
      hC.code (fun y h _ => hEnc y h) ((((S1L.mono hEnc).trans Seg2).trans (Seg3.mono hEnc)))
      (by show t₄.regs.rip = _
          rw [hpc4, hRt.pc, Asm.seqSize_append, Asm.seqSize_append, Asm.seqSize_append]
          simp only [Xm, Xl, UInt64.ofNat_add, UInt64.add_assoc])
      (Sel.region_frame hRt.region hF34)
      (fun z hz hzd hzk => by show t₄.regs.gpr (loc k z) = _; rw [hr4]; exact hK z hz hzd hzk)
      (fr₁ := s.frame) (fun _ _ => rfl) hM₁ trivial (hw4.trans hW) hh'
      (by show t₄.regs.gpr .rax = o.rets.headD 0; rw [hr4]; exact hv.symm)
    obtain ⟨s'', h1, h2⟩ := hR'
    refine ⟨_, m', hrun', by omega, ?_, Or.inl ⟨hh', s'', h1,
      runAt_quiet hRA hrun' hq' (((C.flex P).blocks h1).trans rfl), fn, f, a, j, h2⟩, hall'.mono hB, hq'⟩
    rw [hcnt, hblen]
    exact (fun (A B H S cc K : Nat) (h : cc ≤ K) =>
      (by omega : A + B + (1 + cc) + H + S ≤ A + B + 1 + H + S + K)) _ _ _ _ _ _ hcost'

end Millipede.Comp.X64
