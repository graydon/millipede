module

public import Millipede.Compile.LowerCtBase

/-!
# Constant-time pair-execution lemmas for lowering primitives

This module proves `PairReaches` and `PairEnds` for Flat lowering primitives (`wordToBytes`,
`bytesToWord`, `WordLoop`, `zeroBytes`, `copyBytes`, `copy`, `atomSrc`, `atomOperand`,
`resolvePlace`, and `emitReturn`) by combining `Lower.Sim`'s existing `Reaches`/`Ends` lemmas
with `PairReaches.of_pubAddrs` and `WordLoop.pairReaches`.
-/

namespace Millipede.LowerCt

open Millipede
open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.Lower
open Millipede.Lower.Sim
open Millipede.Flat

/-! ## `stmtPubAddrs` over statement lists -/

public theorem stmtPubAddrs_seqs {pub : Nat → Bool} :
    ∀ {xs : List Flat.Stmt}, xs.all (stmtPubAddrs pub) = true → stmtPubAddrs pub (seqs xs) = true
  | [], _ => rfl
  | [x], h => by simpa [seqs] using h
  | x :: y :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simpa [seqs, stmtPubAddrs, h.1] using stmtPubAddrs_seqs (xs := y :: xs) (by simp [h.2])

public theorem stmtPubAddrs_flatMap {α : Type} {pub : Nat → Bool} {f : α → List Flat.Stmt}
    {xs : List α} (hf : ∀ x ∈ xs, (f x).all (stmtPubAddrs pub) = true) :
    (xs.flatMap f).all (stmtPubAddrs pub) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.all_append, Bool.and_eq_true]
    exact ⟨hf x (by simp), ih fun y hy => hf y (by simp [hy])⟩

/-! ## `wordToBytes` and `bytesToWord` -/

public theorem wordToBytes_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {size : Nat} {word : Flat.Operand} {dst offset : Nat} {alloc after : Alloc}
    {code : Flat.Stmt} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hlow : wordToBytes 8 size word dst offset alloc = .ok (code, after))
    (hdst : dst < alloc.nextSlot)
    (hagree : fst₁.frame.slots dst = fst₂.frame.slots dst)
    (r₁ : Reaches lctx₁.ctx code fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx code fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' := by
  simp only [wordToBytes, freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlow
  obtain ⟨rfl, rfl⟩ := hlow
  have hne : (alloc.nextSlot == dst) = false := beq_false_of_ne (by omega)
  refine PairReaches.of_pubAddrs (fun k => k == dst) (stmtPubAddrs_seqs ?_)
    (fun k hk => by simp only [beq_iff_eq] at hk; subst hk; exact hagree) r₁ r₂
  exact stmtPubAddrs_flatMap fun p _ => by
    simp [stmtPubAddrs, hne, Operand.readsIn, Flat.BinOp.isVarLatency]

public theorem bytesToWord_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {size src offset dst : Nat} {alloc after : Alloc}
    {code : Flat.Stmt} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hlow : bytesToWord 8 size src offset dst alloc = .ok (code, after))
    (hsrc : src < alloc.nextSlot) (hne : src ≠ dst)
    (hagree : fst₁.frame.slots src = fst₂.frame.slots src)
    (r₁ : Reaches lctx₁.ctx code fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx code fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' := by
  simp only [bytesToWord, freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlow
  obtain ⟨rfl, rfl⟩ := hlow
  have hne1 : (alloc.nextSlot == src) = false := beq_false_of_ne (by omega)
  have hne2 : (dst == src) = false := beq_false_of_ne hne.symm
  refine PairReaches.of_pubAddrs (fun k => k == src) (stmtPubAddrs_seqs ?_)
    (fun k hk => by simp only [beq_iff_eq] at hk; subst hk; exact hagree) r₁ r₂
  simp only [List.all_cons, Bool.and_eq_true, stmtPubAddrs, hne2, Bool.not_false, true_and]
  exact stmtPubAddrs_flatMap fun p _ => by
    simp [stmtPubAddrs, hne1, hne2, Operand.readsIn, Flat.BinOp.isVarLatency]

/-! ## `WordLoop` -/

@[expose] public def advance (wb : Nat) (addrs : List Nat) : List Flat.Stmt :=
  addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)

private theorem advance_leakFree (wb : Nat) (addrs : List Nat) :
    (advance wb addrs).all stmtLeakFree = true := by
  induction addrs with
  | nil => rfl
  | cons a as ih => simp [advance, stmtLeakFree, Flat.BinOp.isVarLatency, ih]

private theorem stmtLeakFree_seqs :
    ∀ {xs : List Flat.Stmt}, xs.all stmtLeakFree = true → stmtLeakFree (seqs xs) = true
  | [], _ => rfl
  | [x], h => by simpa [seqs] using h
  | x :: y :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simpa [seqs, stmtLeakFree, h.1] using stmtLeakFree_seqs (xs := y :: xs) (by simp [h.2])

private theorem exec_advance_reaches {w : Nat} {ctx : Flat.Ctx w} {wb : Nat} :
    ∀ {addrs : List Nat} {st : Flat.State w},
      addrs.Nodup →
      ∃ st', Reaches ctx (seqs (advance wb addrs)) st st' ∧
        st'.mem = st.mem ∧ st'.world = st.world ∧ st'.cost = st.cost ∧
        st'.frame.dataAddr = st.frame.dataAddr ∧
        (∀ a ∈ addrs, st'.frame.slots a = BitVec.ofNat w ((st.frame.slots a).toNat + wb)) ∧
        (∀ k, k ∉ addrs → st'.frame.slots k = st.frame.slots k)
  | [], st, _ => ⟨st, Reaches.skip st, rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | a :: as, st, hnd => by
    rw [List.nodup_cons] at hnd
    have r1 : Reaches ctx (.bin a .add (.slot a) (.imm wb)) st
        { st with frame := st.frame.set a (st.frame.slots a + BitVec.ofNat w wb) } :=
      Reaches.bin st a .add (.slot a) (.imm wb)
    obtain ⟨st', r2, hm, hw, hc, hd, ha, ho⟩ :=
      exec_advance_reaches (ctx := ctx) (wb := wb) (addrs := as)
        (st := { st with frame := st.frame.set a (st.frame.slots a + BitVec.ofNat w wb) }) hnd.2
    refine ⟨st', Reaches.seqs_cons r1 r2, hm, hw, hc, hd, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [ho b hnd.1]
        simp only [Flat.Frame.set, ↓reduceIte]
        exact BitVec.eq_of_toNat_eq (by simp)
      · rw [ha b hb]
        simp [Flat.Frame.set, show b ≠ a from fun e => hnd.1 (e ▸ hb)]
    · intro k hk
      simp only [List.mem_cons, not_or] at hk
      rw [ho k hk.2]; simp [Flat.Frame.set, hk.1]

private theorem PairEnds.seqs_append_of_leakFree {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {xs ys : List Flat.Stmt} {fst₁ fst₂ mid₁ mid₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (hlf : xs.all stmtLeakFree = true)
    (r₁ : Reaches lctx₁.ctx (seqs xs) fst₁ mid₁)
    (r₂ : Reaches lctx₂.ctx (seqs xs) fst₂ mid₂)
    (hrest : PairEnds lctx₁ lctx₂ (seqs ys) mid₁ mid₂ out₁ out₂) :
    PairEnds lctx₁ lctx₂ (seqs (xs ++ ys)) fst₁ fst₂ out₁ out₂ := by
  induction xs generalizing fst₁ fst₂ with
  | nil =>
    obtain ⟨f₁, e₁⟩ := r₁; obtain ⟨f₂, e₂⟩ := r₂
    cases f₁ with | zero => simp [seqs, Flat.exec] at e₁ | succ _ =>
    cases f₂ with | zero => simp [seqs, Flat.exec] at e₂ | succ _ =>
    simp [seqs, Flat.exec, Flat.execSimple] at e₁ e₂
    subst e₁ e₂; exact hrest
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hlf
    cases xs with
    | nil =>
      exact PairEnds.seqs_cons (.of_leakFree hlf.1 r₁ r₂) hrest
    | cons z zs =>
      obtain ⟨m₁, rx₁, rxs₁⟩ := Reaches.seq_inv r₁
      obtain ⟨m₂, rx₂, rxs₂⟩ := Reaches.seq_inv r₂
      exact PairEnds.seqs_cons (.of_leakFree hlf.1 rx₁ rx₂) (ih hlf.2 rxs₁ rxs₂)

@[expose] public def loopBody (c : WordLoop) : Flat.Stmt :=
  seqs
    ([.bin c.test .ult (.slot c.counter) (.imm c.words), .ite (.slot c.test) .skip (.br 1), .tick 1,
        c.piece] ++
      advance c.wordBytes c.addrs ++
      [.bin c.counter .add (.slot c.counter) (.imm 1), .br 0])

@[expose] public def LoopAt (c : WordLoop) (memAt : Nat → Memory) (st₀ st : Flat.State 64) (i : Nat) : Prop :=
  st.mem = memAt i ∧
  st.frame.slots c.counter = BitVec.ofNat 64 i ∧
  ∀ a ∈ c.addrs, st.frame.slots a = BitVec.ofNat 64 ((st₀.frame.slots a).toNat + c.wordBytes * i)

private theorem wordLoop_iter_exit {lctx₁ lctx₂ : Flat.LeakCtx 64} {c : WordLoop}
    {memAt₁ memAt₂ : Nat → Memory} {st₀₁ st₀₂ st₁ st₂ : Flat.State 64}
    (hwords : c.words < 2 ^ 64)
    (at₁ : LoopAt c memAt₁ st₀₁ st₁ c.words) (at₂ : LoopAt c memAt₂ st₀₂ st₂ c.words) :
    PairEnds lctx₁ lctx₂ (loopBody c) st₁ st₂
      (.branch 1 { st₁ with frame := st₁.frame.set c.test 0 })
      (.branch 1 { st₂ with frame := st₂.frame.set c.test 0 }) := by
  have r1 : Reaches lctx₁.ctx (.bin c.test .ult (.slot c.counter) (.imm c.words)) st₁
      { st₁ with frame := st₁.frame.set c.test 0 } := by
    simpa [Flat.BinOp.eval, Flat.Operand.eval, at₁.2.1, Nat.mod_eq_of_lt hwords] using
      Reaches.bin st₁ c.test .ult (.slot c.counter) (.imm c.words)
  have r2 : Reaches lctx₂.ctx (.bin c.test .ult (.slot c.counter) (.imm c.words)) st₂
      { st₂ with frame := st₂.frame.set c.test 0 } := by
    simpa [Flat.BinOp.eval, Flat.Operand.eval, at₂.2.1, Nat.mod_eq_of_lt hwords] using
      Reaches.bin st₂ c.test .ult (.slot c.counter) (.imm c.words)
  have p1 := PairReaches.of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) r1 r2
  have p2 : PairEnds lctx₁ lctx₂ (.ite (.slot c.test) .skip (.br 1))
      { st₁ with frame := st₁.frame.set c.test 0 }
      { st₂ with frame := st₂.frame.set c.test 0 }
      (.branch 1 { st₁ with frame := st₁.frame.set c.test 0 })
      (.branch 1 { st₂ with frame := st₂.frame.set c.test 0 }) :=
    PairEnds.ite_false (by simp [Flat.Operand.eval, Flat.Frame.set])
      (by simp [Flat.Operand.eval, Flat.Frame.set])
      (PairEnds.of_leakFree rfl (by simp) (by simp) (by simp) (by simp)
        ⟨1, by simp [Flat.exec, Flat.execSimple]⟩
        ⟨1, by simp [Flat.exec, Flat.execSimple]⟩)
  exact PairEnds.seq_normal p1 (PairEnds.seq_stop p2 (.inl ⟨1, _, rfl⟩) (.inl ⟨1, _, rfl⟩))

private theorem wordLoop_iter_step {lctx₁ lctx₂ : Flat.LeakCtx 64} {c : WordLoop}
    {memAt₁ memAt₂ : Nat → Memory} {st₀₁ st₀₂ st₁ st₂ : Flat.State 64}
    (hwords : c.words < 2 ^ 64)
    (hnd : (c.counter :: c.test :: c.addrs).Nodup)
    (haddrs : ∀ a ∈ c.addrs, st₀₁.frame.slots a = st₀₂.frame.slots a)
    (hpiece : stmtPubAddrs (fun k => k == c.counter || k == c.test || k ∈ c.addrs) c.piece = true)
    (hstep₁ : ∀ i s, i < c.words → LoopAt c memAt₁ st₀₁ s i →
      ∃ s', Reaches lctx₁.ctx c.piece s s' ∧ s'.mem = memAt₁ (i + 1))
    (hstep₂ : ∀ i s, i < c.words → LoopAt c memAt₂ st₀₂ s i →
      ∃ s', Reaches lctx₂.ctx c.piece s s' ∧ s'.mem = memAt₂ (i + 1))
    {i : Nat} (hlt : i < c.words)
    (at₁ : LoopAt c memAt₁ st₀₁ st₁ i) (at₂ : LoopAt c memAt₂ st₀₂ st₂ i) :
    ∃ st₁' st₂',
      PairEnds lctx₁ lctx₂ (loopBody c) st₁ st₂ (.branch 0 st₁') (.branch 0 st₂') ∧
      LoopAt c memAt₁ st₀₁ st₁' (i + 1) ∧ LoopAt c memAt₂ st₀₂ st₂' (i + 1) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨counterTest, counterAddrs⟩, testAddrs, addrsNodup⟩ := hnd'
  have hfit_i : i < 2 ^ 64 := Nat.lt_trans hlt hwords
  let st₁a : Flat.State 64 := { st₁ with frame := st₁.frame.set c.test 1 }
  let st₂a : Flat.State 64 := { st₂ with frame := st₂.frame.set c.test 1 }
  have mk_ata : ∀ {st₀ st : Flat.State 64} {memAt : Nat → Memory},
      LoopAt c memAt st₀ st i →
      LoopAt c memAt st₀ { st with frame := st.frame.set c.test 1 } i := fun at_ =>
    ⟨at_.1, by simp [Flat.Frame.set, counterTest, at_.2.1], fun a ha => by
      simp [Flat.Frame.set, show a ≠ c.test from fun e => testAddrs (e ▸ ha), at_.2.2 a ha]⟩
  have p_test : PairReaches lctx₁ lctx₂ (.bin c.test .ult (.slot c.counter) (.imm c.words))
      st₁ st₂ st₁a st₂a :=
    .of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency])
      (by simpa [st₁a, Flat.BinOp.eval, Flat.Operand.eval, at₁.2.1,
          Nat.mod_eq_of_lt hfit_i, Nat.mod_eq_of_lt hwords, hlt] using
          Reaches.bin st₁ c.test .ult (.slot c.counter) (.imm c.words))
      (by simpa [st₂a, Flat.BinOp.eval, Flat.Operand.eval, at₂.2.1,
          Nat.mod_eq_of_lt hfit_i, Nat.mod_eq_of_lt hwords, hlt] using
          Reaches.bin st₂ c.test .ult (.slot c.counter) (.imm c.words))
  have p_ite : PairReaches lctx₁ lctx₂ (.ite (.slot c.test) .skip (.br 1)) st₁a st₂a st₁a st₂a := by
    have h := PairEnds.ite_true (lctx₁ := lctx₁) (lctx₂ := lctx₂) (cond := .slot c.test)
      (t := .skip) (e := .br 1)
      (by simp [st₁a, Flat.Operand.eval, Flat.Frame.set])
      (by simp [st₂a, Flat.Operand.eval, Flat.Frame.set])
      (PairReaches.skip st₁a st₂a).ends
    exact h.2.2.2.2
  let st₁b : Flat.State 64 := { st₁a with cost := st₁a.cost + 1 }
  let st₂b : Flat.State 64 := { st₂a with cost := st₂a.cost + 1 }
  have p_tick : PairReaches lctx₁ lctx₂ (.tick 1) st₁a st₂a st₁b st₂b :=
    .of_leakFree rfl (Reaches.tick st₁a 1) (Reaches.tick st₂a 1)
  have at₁b : LoopAt c memAt₁ st₀₁ st₁b i := mk_ata at₁
  have at₂b : LoopAt c memAt₂ st₀₂ st₂b i := mk_ata at₂
  obtain ⟨st₁p, rp₁, hm₁p⟩ := hstep₁ i st₁b hlt at₁b
  obtain ⟨st₂p, rp₂, hm₂p⟩ := hstep₂ i st₂b hlt at₂b
  have hp_agree : ∀ k, (k == c.counter || k == c.test || decide (k ∈ c.addrs)) = true →
      st₁b.frame.slots k = st₂b.frame.slots k := by
    intro k hk
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    rcases hk with (rfl | rfl) | hk
    · rw [at₁b.2.1, at₂b.2.1]
    · simp [st₁b, st₁a, st₂b, st₂a, Flat.Frame.set]
    · rw [at₁b.2.2 k hk, at₂b.2.2 k hk, haddrs k hk]
  have p_piece : PairReaches lctx₁ lctx₂ c.piece st₁b st₂b st₁p st₂p :=
    PairReaches.of_pubAddrs (fun k => k == c.counter || k == c.test || k ∈ c.addrs)
      hpiece hp_agree rp₁ rp₂
  have ⟨ps₁, _⟩ := Reaches.pub_preserved hpiece rp₁
  have ⟨ps₂, _⟩ := Reaches.pub_preserved hpiece rp₂
  obtain ⟨st₁c, ra₁, hm₁c, _, _, _, ha₁, ho₁⟩ :=
    exec_advance_reaches (ctx := lctx₁.ctx) (wb := c.wordBytes) (st := st₁p) addrsNodup
  obtain ⟨st₂c, ra₂, hm₂c, _, _, _, ha₂, ho₂⟩ :=
    exec_advance_reaches (ctx := lctx₂.ctx) (wb := c.wordBytes) (st := st₂p) addrsNodup
  let st₁d : Flat.State 64 :=
    { st₁c with frame := st₁c.frame.set c.counter (st₁c.frame.slots c.counter + 1) }
  let st₂d : Flat.State 64 :=
    { st₂c with frame := st₂c.frame.set c.counter (st₂c.frame.slots c.counter + 1) }
  have p_inc : PairReaches lctx₁ lctx₂ (.bin c.counter .add (.slot c.counter) (.imm 1))
      st₁c st₂c st₁d st₂d :=
    .of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency])
      (Reaches.bin st₁c c.counter .add (.slot c.counter) (.imm 1))
      (Reaches.bin st₂c c.counter .add (.slot c.counter) (.imm 1))
  have p_br : PairEnds lctx₁ lctx₂ (.br 0) st₁d st₂d (.branch 0 st₁d) (.branch 0 st₂d) :=
    PairEnds.of_leakFree rfl (by simp) (by simp) (by simp) (by simp)
      ⟨1, by simp [Flat.exec, Flat.execSimple]⟩ ⟨1, by simp [Flat.exec, Flat.execSimple]⟩
  have p_tail := PairEnds.seqs_append_of_leakFree (advance_leakFree c.wordBytes c.addrs)
    ra₁ ra₂ (PairEnds.seqs_cons (ss := [.br 0]) p_inc p_br)
  have mk_atd : ∀ {st₀ sb sp sc : Flat.State 64} {memAt : Nat → Memory},
      LoopAt c memAt st₀ sb i →
      (∀ k, (k == c.counter || k == c.test || decide (k ∈ c.addrs)) = true → sp.frame.slots k = sb.frame.slots k) →
      sc.mem = memAt (i + 1) →
      (∀ a ∈ c.addrs, sc.frame.slots a = BitVec.ofNat 64 ((sp.frame.slots a).toNat + c.wordBytes)) →
      (∀ k, k ∉ c.addrs → sc.frame.slots k = sp.frame.slots k) →
      LoopAt c memAt st₀ { sc with frame := sc.frame.set c.counter (sc.frame.slots c.counter + 1) } (i + 1) := by
    intro st₀ sb sp sc memAt atb hps hcm hca hco
    refine ⟨hcm, ?_, ?_⟩
    · simp only [Flat.Frame.set, ↓reduceIte]
      rw [hco c.counter counterAddrs, hps c.counter (by simp), atb.2.1]
      exact BitVec.eq_of_toNat_eq (by simp)
    · intro a ha
      simp only [Flat.Frame.set, show a ≠ c.counter from fun e => counterAddrs (e ▸ ha), ite_false]
      rw [hca a ha, hps a (by simp [ha]), atb.2.2 a ha, BitVec.toNat_ofNat]
      exact BitVec.eq_of_toNat_eq (by simp [Nat.add_assoc, Nat.mul_add])
  exact ⟨st₁d, st₂d,
    PairEnds.seqs_cons p_test (PairEnds.seqs_cons p_ite (PairEnds.seqs_cons p_tick
      (PairEnds.seqs_cons p_piece p_tail))),
    mk_atd at₁b ps₁ (hm₁c.trans hm₁p) ha₁ ho₁,
    mk_atd at₂b ps₂ (hm₂c.trans hm₂p) ha₂ ho₂⟩

public theorem WordLoop.pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {c : WordLoop}
    {memAt₁ memAt₂ : Nat → Memory} {st₀₁ st₀₂ : Flat.State 64}
    (hwords : c.words < 2 ^ 64)
    (hnd : (c.counter :: c.test :: c.addrs).Nodup)
    (mem₁ : st₀₁.mem = memAt₁ 0) (mem₂ : st₀₂.mem = memAt₂ 0)
    (haddrs : ∀ a ∈ c.addrs, st₀₁.frame.slots a = st₀₂.frame.slots a)
    (hpiece : stmtPubAddrs (fun k => k == c.counter || k == c.test || k ∈ c.addrs) c.piece = true)
    (hstep₁ : ∀ i s, i < c.words → LoopAt c memAt₁ st₀₁ s i →
      ∃ s', Reaches lctx₁.ctx c.piece s s' ∧ s'.mem = memAt₁ (i + 1))
    (hstep₂ : ∀ i s, i < c.words → LoopAt c memAt₂ st₀₂ s i →
      ∃ s', Reaches lctx₂.ctx c.piece s s' ∧ s'.mem = memAt₂ (i + 1)) :
    ∃ st₁' st₂',
      PairReaches lctx₁ lctx₂ (seqs [.mov c.counter (.imm 0), .block (.loop (loopBody c))])
        st₀₁ st₀₂ st₁' st₂' ∧
      LoopAt c memAt₁ st₀₁ st₁' c.words ∧
      LoopAt c memAt₂ st₀₂ st₂' c.words := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨counterTest, counterAddrs⟩, testAddrs, _⟩ := hnd'
  let st₁ : Flat.State 64 := { st₀₁ with frame := st₀₁.frame.set c.counter 0 }
  let st₂ : Flat.State 64 := { st₀₂ with frame := st₀₂.frame.set c.counter 0 }
  have p_init : PairReaches lctx₁ lctx₂ (.mov c.counter (.imm 0)) st₀₁ st₀₂ st₁ st₂ :=
    .of_leakFree rfl (Reaches.mov st₀₁ c.counter (.imm 0)) (Reaches.mov st₀₂ c.counter (.imm 0))
  have at₁0 : LoopAt c memAt₁ st₀₁ st₁ 0 :=
    ⟨mem₁, by simp [st₁, Flat.Frame.set], fun a ha => by
      simp [st₁, Flat.Frame.set, show a ≠ c.counter from fun e => counterAddrs (e ▸ ha)]⟩
  have at₂0 : LoopAt c memAt₂ st₀₂ st₂ 0 :=
    ⟨mem₂, by simp [st₂, Flat.Frame.set], fun a ha => by
      simp [st₂, Flat.Frame.set, show a ≠ c.counter from fun e => counterAddrs (e ▸ ha)]⟩
  suffices hloop : ∀ (rem i : Nat), i + rem = c.words → ∀ {s₁ s₂ : Flat.State 64},
      LoopAt c memAt₁ st₀₁ s₁ i → LoopAt c memAt₂ st₀₂ s₂ i →
      ∃ st₁' st₂',
        PairEnds lctx₁ lctx₂ (.loop (loopBody c)) s₁ s₂
          (.branch 0 { st₁' with frame := st₁'.frame.set c.test 0 })
          (.branch 0 { st₂' with frame := st₂'.frame.set c.test 0 }) ∧
        LoopAt c memAt₁ st₀₁ st₁' c.words ∧ LoopAt c memAt₂ st₀₂ st₂' c.words by
    obtain ⟨st₁', st₂', hl, a₁', a₂'⟩ := hloop c.words 0 (Nat.zero_add _) at₁0 at₂0
    have pb := PairEnds.block hl
    simp only [blockOutcome] at pb
    have hfull := PairEnds.seqs_cons (ss := [.block (.loop (loopBody c))]) p_init pb
    refine ⟨_, _, hfull.2.2.2.2, ?_, ?_⟩
    · exact ⟨a₁'.1, by simp [Frame.set_slots, counterTest, a₁'.2.1], fun a ha => by
        simp [Frame.set_slots, show a ≠ c.test from fun e => testAddrs (e ▸ ha), a₁'.2.2 a ha]⟩
    · exact ⟨a₂'.1, by simp [Frame.set_slots, counterTest, a₂'.2.1], fun a ha => by
        simp [Frame.set_slots, show a ≠ c.test from fun e => testAddrs (e ▸ ha), a₂'.2.2 a ha]⟩
  intro rem
  induction rem with
  | zero =>
    intro i hi s₁ s₂ as₁ as₂
    have heq : i = c.words := by omega
    subst heq
    have hexit := wordLoop_iter_exit (lctx₁ := lctx₁) (lctx₂ := lctx₂) hwords as₁ as₂
    obtain ⟨_, _, _, _, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := hexit
    refine ⟨s₁, s₂, ⟨by simp, by simp, by simp, by simp, f₁ + 1, f₂ + 1, tr, ?_, ?_, ?_, ?_⟩,
      as₁, as₂⟩
    · simp [Flat.exec, e₁]
    · simp [Flat.exec, e₂]
    · exact Flat.Stmt.leak_loop_stop e₁ (.inr (.inl ⟨0, _, rfl⟩)) l₁
    · exact Flat.Stmt.leak_loop_stop e₂ (.inr (.inl ⟨0, _, rfl⟩)) l₂
  | succ rem ih =>
    intro i hi s₁ s₂ as₁ as₂
    obtain ⟨m₁, m₂, hstep, am₁, am₂⟩ :=
      wordLoop_iter_step hwords hnd haddrs hpiece hstep₁ hstep₂ (by omega) as₁ as₂
    obtain ⟨st₁', st₂', hrest, a₁', a₂'⟩ := ih (i + 1) (by omega) am₁ am₂
    exact ⟨st₁', st₂', PairEnds.loop_step hstep hrest, a₁', a₂'⟩
/-! ## `zeroBytes`, `copyBytes`, and `copy` -/

private theorem PairReaches.of_reaches_det {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' alt₁ alt₂ : Flat.State 64}
    (hp : PairReaches lctx₁ lctx₂ s fst₁ fst₂ alt₁ alt₂)
    (r₁ : Reaches lctx₁.ctx s fst₁ fst₁') (r₂ : Reaches lctx₂.ctx s fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂' := by
  dsimp only [PairReaches] at hp
  obtain ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := hp
  obtain ⟨g₁, hg₁⟩ := r₁; obtain ⟨g₂, hg₂⟩ := r₂
  have eq₁ := Flat.Outcome.normal.inj (exec_det e₁ (by simp) hg₁ (by simp))
  have eq₂ := Flat.Outcome.normal.inj (exec_det e₂ (by simp) hg₂ (by simp))
  subst eq₁ eq₂; exact ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩

private theorem PairReaches.seqs_cons_tail {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {ts : List Flat.Stmt} {fst₁ fst₂ mid₁ mid₂ out₁ out₂ : Flat.State 64}
    (hs : PairReaches lctx₁ lctx₂ s fst₁ fst₂ mid₁ mid₂)
    (ht : ts = [] → mid₁ = out₁ ∧ mid₂ = out₂)
    (hts : ts ≠ [] → PairReaches lctx₁ lctx₂ (seqs ts) mid₁ mid₂ out₁ out₂) :
    PairReaches lctx₁ lctx₂ (seqs (s :: ts)) fst₁ fst₂ out₁ out₂ := by
  cases ts with
  | nil => obtain ⟨rfl, rfl⟩ := ht rfl; exact hs
  | cons y ys => exact PairReaches.seq hs (hts (by simp))

private theorem zeros_add (a b : Nat) :
    Layout.zeros (a + b) = Layout.zeros a ++ Layout.zeros b := by
  induction a with
  | zero => simp [Layout.zeros]
  | succ k ih => simp [Layout.zeros, Nat.succ_add, List.replicate_succ]

private theorem pieces_eq_nil_iff {n : Nat} (hn : n < 8) :
    pieces 8 n = [] ↔ n = 0 := by
  match n with
  | 0 => simp [pieces]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => constructor <;> intro h <;> simp_all [pieces]
  | m + 8 => omega

private theorem zeroPieces_reaches_local {ctx : Flat.Ctx 64} {st : Flat.State 64}
    {base off count addr : Nat}
    (haddr : 0 < count → (st.frame.slots base).toNat + off = addr)
    (hfits : 0 < count → addr + count ≤ 2 ^ 64)
    (hw : st.mem.writable addr count = true) :
    Reaches ctx
      (seqs ((pieces 8 count).map fun p => Flat.Stmt.store p.2 (.slot base) (off + p.1) (.imm 0)))
      st { st with mem := st.mem.writeBytes addr (Layout.zeros count) } := by
  have hlen : ∀ m, (Layout.zeros m).length = m := fun m => by simp [Layout.zeros]
  obtain ⟨s', hr, hm, hf, hwo, hc⟩ :=
    Reaches.pieces (w := 64) (ctx := ctx) (wordBytes := 8) (size := count)
      (fun p => [Flat.Stmt.store p.2 (.slot base) (off + p.1) (.imm 0)])
      (fun c s => s.mem = st.mem.writeBytes addr (Layout.zeros c) ∧ s.frame = st.frame ∧
        s.world = st.world ∧ s.cost = st.cost)
      (.inr rfl)
      (fun o width mid widthLe within ⟨hm, hf, hwo, hc⟩ => by
        have wpos := Width.bytes_pos width
        have := haddr (by omega); have := hfits (by omega)
        have hat : effectiveAddr (mid.frame.slots base) (off + o) = addr + o := by
          have hlt_s : (st.frame.slots base).toNat + (off + o) < 2 ^ 64 := by omega
          simp [effectiveAddr, hf, BitVec.toNat_add, Nat.mod_eq_of_lt (show off + o < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hlt_s]
          omega
        have hwr := writable_within (mem := mid.mem) (addr := addr) (count := count) (start := o) (len := width.bytes)
          (by rw [hm, writable_writeBytes]; exact hw) (by omega)
        have hs := Reaches.store (ctx := ctx) (st := mid) (width := width)
          (base := .slot base) (offset := off + o) (src := .imm 0) (addr := addr + o)
          (by simp only [Flat.Operand.eval]; exact hat) hwr
        refine ⟨_, hs, ?_, hf, hwo, hc⟩
        have hnat0 : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by cases width <;> decide
        rw [hm, Memory.writeNat, Flat.Operand.eval, BitVec.toNat_ofNat, Nat.zero_mod, hnat0,
          show addr + o = addr + (Layout.zeros o).length by rw [hlen],
          writeBytes_append, zeros_add])
      (st := st) ⟨by simp [Layout.zeros, writeBytes_nil], rfl, rfl, rfl⟩
  have hs' : s' = { st with mem := st.mem.writeBytes addr (Layout.zeros count) } := by
    cases s'; simp_all
  have hfm : (pieces 8 count).flatMap (fun p => [Flat.Stmt.store p.2 (.slot base) (off + p.1) (.imm 0)]) =
      (pieces 8 count).map (fun p => Flat.Stmt.store p.2 (.slot base) (off + p.1) (.imm 0)) := by
    induction pieces 8 count <;> simp [*]
  simpa [hs', hfm] using hr

private theorem zeroBytes_loop_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {alloc after : Alloc} {size dst offset : Nat} {code : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hle : ¬ size ≤ unrollLimit)
    (hlow : zeroBytes 8 size dst offset alloc = .ok (code, after))
    (ready₁ : ZeroReady alloc fst₁ size dst offset)
    (ready₂ : ZeroReady alloc fst₂ size dst offset)
    (hdst : fst₁.frame.slots dst = fst₂.frame.slots dst)
    (r₁ : Reaches lctx₁.ctx code fst₁ fst₁') (r₂ : Reaches lctx₂.ctx code fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' := by
  simp only [zeroBytes, hle, ↓reduceIte, accessOf, bind, Except.bind, pure, Except.pure,
    freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, wordLoop, addWork,
    Except.ok.injEq, Prod.mk.injEq] at hlow
  obtain ⟨rfl, rfl⟩ := hlow
  let N := alloc.nextSlot
  let x := (fst₁.frame.slots dst).toNat
  have hx₂ : (fst₂.frame.slots dst).toNat = x := congrArg BitVec.toNat hdst.symm
  have hfits₁ := ready₁.fits (by simp [unrollLimit] at hle; omega)
  have hfits₂ := ready₂.fits (by simp [unrollLimit] at hle; omega)
  let c : WordLoop := ⟨8, N + 1, N + 1 + 1, [N], .store .w8 (.slot N) offset (.imm 0), size / 8⟩
  let memAt₁ : Nat → Memory := fun n => fst₁.mem.writeBytes (x + offset) (Layout.zeros n)
  let memAt₂ : Nat → Memory := fun n => fst₂.mem.writeBytes (x + offset) (Layout.zeros n)
  let s₁a : Flat.State 64 := { fst₁ with frame := fst₁.frame.set N (fst₁.frame.slots dst) }
  let s₂a : Flat.State 64 := { fst₂ with frame := fst₂.frame.set N (fst₂.frame.slots dst) }
  have p_mov : PairReaches lctx₁ lctx₂ (.mov N (.slot dst)) fst₁ fst₂ s₁a s₂a :=
    .of_leakFree rfl (Reaches.mov fst₁ N (.slot dst)) (Reaches.mov fst₂ N (.slot dst))
  have mk_step : ∀ (ctx : Flat.Ctx 64) (fst : Flat.State 64) (memAt : Nat → Memory)
      (rdy : ZeroReady alloc fst size dst offset)
      (hm : memAt = fun n => fst.mem.writeBytes ((fst.frame.slots dst).toNat + offset) (Layout.zeros n))
      (s₀ : Flat.State 64) (_ : s₀ = { fst with frame := fst.frame.set N (fst.frame.slots dst) }),
      ∀ i s, i < c.words → LoopAt c (fun k => memAt (8 * k)) s₀ s i →
        ∃ s', Reaches ctx c.piece s s' ∧ s'.mem = memAt (8 * (i + 1)) := by
    intro ctx fst memAt rdy hm s₀ hs₀ i s lt at_
    change i < size / 8 at lt
    have hfits := rdy.fits (by simp [unrollLimit] at hle; omega)
    have hw := writable_within rdy.writable (show 8 * i + 8 ≤ size by omega)
    have had : s.frame.slots N = BitVec.ofNat 64 ((fst.frame.slots dst).toNat + 8 * i) := by
      simpa [hs₀, Flat.Frame.set] using at_.2.2 N (by simp [c])
    have hr : Reaches ctx (.store .w8 (.slot N) offset (.imm 0)) s { s with mem := memAt (8 * (i + 1)) } := by
      have hm_eq : memAt (8 * (i + 1)) = s.mem.writeBytes ((fst.frame.slots dst).toNat + offset + 8 * i) (Layout.zeros 8) := by
        rw [at_.1, hm]; dsimp only
        rw [show 8 * (i + 1) = 8 * i + 8 by omega, zeros_add, ← writeBytes_append,
          show (Layout.zeros (8 * i)).length = 8 * i by simp [Layout.zeros]]
      rw [hm_eq]
      have hlt_i : 8 * i + 8 ≤ size := by omega
      have hlt_sum : (fst.frame.slots dst).toNat + 8 * i < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega) hfits
      have hz := zeroPieces_reaches_local (ctx := ctx) (st := s) (base := N) (off := offset) (count := 8)
        (addr := (fst.frame.slots dst).toNat + offset + 8 * i)
        (fun _ => by rw [had, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_sum]; omega)
        (fun _ => by omega) (by rw [at_.1, hm]; exact hw)
      simpa [pieces, seqs] using hz
    exact ⟨_, hr, rfl⟩
  let memAt₁' : Nat → Memory := fun i => memAt₁ (8 * i)
  let memAt₂' : Nat → Memory := fun i => memAt₂ (8 * i)
  obtain ⟨s₁b, s₂b, p_loop, a₁b, a₂b⟩ := WordLoop.pairReaches (c := c)
    (show c.words < 2 ^ 64 by change size / 8 < 2 ^ 64; omega)
    (by simp [c, List.nodup_cons, List.mem_cons]; omega)
    (by simp [s₁a, memAt₁', memAt₁, Layout.zeros, writeBytes_nil])
    (by simp [s₂a, memAt₂', memAt₂, Layout.zeros, writeBytes_nil])
    (fun a ha => by simp only [c, List.mem_singleton] at ha; subst ha; simp [s₁a, s₂a, Flat.Frame.set, hdst])
    (by simp [c, stmtPubAddrs, Operand.readsIn])
    (mk_step lctx₁.ctx fst₁ memAt₁ ready₁ rfl s₁a rfl)
    (mk_step lctx₂.ctx fst₂ (fun n => fst₂.mem.writeBytes ((fst₂.frame.slots dst).toNat + offset) (Layout.zeros n)) ready₂ rfl s₂a rfl)
  let tail := (pieces 8 (size % 8)).map fun p => Flat.Stmt.store p.2 (.slot N) (offset + p.1) (.imm 0)
  have ht1 : Reaches lctx₁.ctx (seqs tail) s₁b { s₁b with mem := memAt₁ (8 * (size / 8) + size % 8) } := by
    have hm_eq : memAt₁ (8 * (size / 8) + size % 8) = s₁b.mem.writeBytes (x + offset + 8 * (size / 8)) (Layout.zeros (size % 8)) := by
      rw [a₁b.1]; simp only [memAt₁', memAt₁, zeros_add]
      rw [show x + offset + 8 * (size / 8) = (x + offset) + (Layout.zeros (8 * (size / 8))).length by
        simp [Layout.zeros, Nat.add_assoc]]
      exact (writeBytes_append _ _ _ _).symm
    rw [hm_eq]
    have hdiv := Nat.div_add_mod size 8
    exact zeroPieces_reaches_local (ctx := lctx₁.ctx) (st := s₁b) (base := N)
      (off := offset) (count := size % 8) (addr := x + offset + 8 * (size / 8))
      (fun hpos => by
        have hlt_tail : x + 8 * (size / 8) < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega) hfits₁
        rw [a₁b.2.2 N (by simp [c]), BitVec.toNat_ofNat]
        simp [s₁a, c, Flat.Frame.set, x, Nat.mod_eq_of_lt hlt_tail]; omega)
      (fun _ => by omega)
      (by rw [a₁b.1]; simpa [memAt₁', memAt₁, Nat.add_assoc] using writable_within ready₁.writable (by omega))
  have ht2 : Reaches lctx₂.ctx (seqs tail) s₂b { s₂b with mem := memAt₂ (8 * (size / 8) + size % 8) } := by
    have hm_eq : memAt₂ (8 * (size / 8) + size % 8) = s₂b.mem.writeBytes (x + offset + 8 * (size / 8)) (Layout.zeros (size % 8)) := by
      rw [a₂b.1]; simp only [memAt₂', memAt₂, zeros_add, hx₂]
      rw [show x + offset + 8 * (size / 8) = (x + offset) + (Layout.zeros (8 * (size / 8))).length by
        simp [Layout.zeros, Nat.add_assoc]]
      exact (writeBytes_append _ _ _ _).symm
    rw [hm_eq]
    have hdiv := Nat.div_add_mod size 8
    exact zeroPieces_reaches_local (ctx := lctx₂.ctx) (st := s₂b) (base := N)
      (off := offset) (count := size % 8) (addr := x + offset + 8 * (size / 8))
      (fun hpos => by
        have hlt_tail : x + 8 * (size / 8) < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega) hfits₂
        rw [a₂b.2.2 N (by simp [c]), BitVec.toNat_ofNat]
        simp [s₂a, c, Flat.Frame.set, hx₂, Nat.mod_eq_of_lt hlt_tail]; omega)
      (fun _ => by omega)
      (by rw [a₂b.1]; simpa [memAt₂', memAt₂, hx₂, Nat.add_assoc] using writable_within ready₂.writable (by omega))
  have p_tail : PairReaches lctx₁ lctx₂ (seqs tail) s₁b s₂b
      { s₁b with mem := memAt₁ (8 * (size / 8) + size % 8) }
      { s₂b with mem := memAt₂ (8 * (size / 8) + size % 8) } :=
    PairReaches.of_pubAddrs (fun k => k == N) (stmtPubAddrs_seqs (by
      simp [tail, List.all_map, Function.comp_def, stmtPubAddrs, Operand.readsIn]))
      (fun k hk => by
        simp only [beq_iff_eq] at hk; subst hk
        rw [a₁b.2.2 N (by simp [c]), a₂b.2.2 N (by simp [c])]; simp [s₁a, s₂a, Flat.Frame.set, hdst]) ht1 ht2
  have p_rest : PairReaches lctx₁ lctx₂ (seqs (seqs [.mov c.counter (.imm 0), .block (.loop (loopBody c))] :: tail))
      s₁a s₂a { s₁b with mem := memAt₁ (8 * (size / 8) + size % 8) } { s₂b with mem := memAt₂ (8 * (size / 8) + size % 8) } :=
    PairReaches.seqs_cons_tail p_loop
      (fun h => by
        have h0 : size % 8 = 0 := (pieces_eq_nil_iff (Nat.mod_lt size (by decide))).1 (by simpa [tail] using h)
        have hm₁ : s₁b.mem = memAt₁ (8 * (size / 8) + size % 8) := by
          rw [a₁b.1]; simp [c, h0, memAt₁', memAt₁]
        have hm₂ : s₂b.mem = memAt₂ (8 * (size / 8) + size % 8) := by
          rw [a₂b.1]; simp [c, h0, memAt₂', memAt₂, hx₂]
        exact ⟨by rw [← hm₁], by rw [← hm₂]⟩)
      (fun _ => p_tail)
  exact PairReaches.of_reaches_det (PairReaches.seqs_cons p_mov p_rest) r₁ r₂

/-- `zeroBytes` preserves leakage traces when `dst` agrees. -/
public theorem zeroBytes_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {alloc after : Alloc} {size dst offset : Nat} {code : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64}
    (hlow : zeroBytes 8 size dst offset alloc = .ok (code, after))
    (ready₁ : ZeroReady alloc fst₁ size dst offset)
    (ready₂ : ZeroReady alloc fst₂ size dst offset)
    (hdst : fst₁.frame.slots dst = fst₂.frame.slots dst) :
    ∃ fst₁' fst₂' charged₁ charged₂,
      alloc.work + charged₁ ≤ after.work ∧
      alloc.work + charged₂ ≤ after.work ∧
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ { fst₁' with cost := fst₁'.cost + charged₁ }
        { fst₂' with cost := fst₂'.cost + charged₂ } ∧
      OnlyFresh alloc
        { fst₁ with mem := fst₁.mem.writeBytes ((fst₁.frame.slots dst).toNat + offset) (Layout.zeros size) }
        fst₁' ∧
      OnlyFresh alloc
        { fst₂ with mem := fst₂.mem.writeBytes ((fst₂.frame.slots dst).toNat + offset) (Layout.zeros size) }
        fst₂' := by
  obtain ⟨st₁', c₁, hc₁, r₁, of₁⟩ := zeroBytes_reaches (ctx := lctx₁.ctx) hlow ready₁
  obtain ⟨st₂', c₂, hc₂, r₂, of₂⟩ := zeroBytes_reaches (ctx := lctx₂.ctx) hlow ready₂
  refine ⟨st₁', st₂', c₁, c₂, hc₁, hc₂, ?_, of₁, of₂⟩
  by_cases hle : size ≤ unrollLimit
  · simp only [zeroBytes, hle, ↓reduceIte, M.pure_ok] at hlow
    obtain ⟨rfl, rfl⟩ := hlow
    refine PairReaches.of_pubAddrs (fun k => k == dst) (stmtPubAddrs_seqs ?_)
      (fun k hk => by simp only [beq_iff_eq] at hk; subst hk; exact hdst) r₁ r₂
    simp only [List.all_map]
    exact List.all_eq_true.2 fun p _ => by simp [stmtPubAddrs, Operand.readsIn]
  · exact zeroBytes_loop_pairReaches hle hlow ready₁ ready₂ hdst r₁ r₂

private theorem copyBytes_iter_step {ctx : Flat.Ctx 64} {alloc : Alloc} {slots : CopySlots}
    {fst : Flat.State 64} {cp : ByteCopy} {sz i : Nat} {s : Flat.State 64}
    (rdy : slots.Ready alloc fst cp) (hcp : cp.size = sz) (lt : i < sz / 8)
    (at_ : LoopAt ⟨8, alloc.nextSlot + 1 + 1 + 1, alloc.nextSlot + 1 + 1 + 1 + 1,
        [alloc.nextSlot + 1, alloc.nextSlot + 1 + 1],
        seqs [.load alloc.nextSlot .w8 (.slot (alloc.nextSlot + 1)) slots.srcOffset,
          .store .w8 (.slot (alloc.nextSlot + 1 + 1)) slots.dstOffset (.slot alloc.nextSlot)], sz / 8⟩
      (fun j => cp.after (8 * j))
      { fst with frame := ((fst.frame.set (alloc.nextSlot + 1) (fst.frame.slots slots.src)).set (alloc.nextSlot + 1 + 1) (fst.frame.slots slots.dst)) } s i) :
    ∃ s', Reaches ctx
      (seqs [.load alloc.nextSlot .w8 (.slot (alloc.nextSlot + 1)) slots.srcOffset,
        .store .w8 (.slot (alloc.nextSlot + 1 + 1)) slots.dstOffset (.slot alloc.nextSlot)]) s s' ∧
      s'.mem = cp.after (8 * (i + 1)) := by
  let N := alloc.nextSlot
  have := rdy.ok.srcFits; have := rdy.ok.dstFits; have := rdy.srcAt; have := rdy.dstAt
  have hlt_src : (fst.frame.slots slots.src).toNat + 8 * i < 2 ^ 64 := by omega
  have hlt_dst : (fst.frame.slots slots.dst).toNat + 8 * i < 2 ^ 64 := by omega
  have hne_s : slots.src ≠ N + 1 := by have := rdy.srcBelow; omega
  have hdiv := Nat.div_add_mod sz 8
  obtain ⟨fr', run, _⟩ := PiecesRun.reaches (w := 64) (.inr rfl) (ctx := ctx) (copy := cp)
    (r := ⟨⟨N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset⟩, N, 8 * i, 8⟩) (st := s)
    ⟨rdy.ok, by rw [hcp]; dsimp; omega, at_.1,
      fun _ => by
        dsimp; rw [at_.2.2 (N + 1) (by simp [N]), BitVec.toNat_ofNat]
        simp only [N, Frame.set_slots, show alloc.nextSlot + 1 ≠ alloc.nextSlot + 1 + 1 by omega, ↓reduceIte, hne_s]
        rw [Nat.mod_eq_of_lt hlt_src]; omega,
      fun _ => by
        dsimp; rw [at_.2.2 (N + 1 + 1) (by simp [N]), BitVec.toNat_ofNat]
        simp [N, Frame.set_slots, Nat.mod_eq_of_lt hlt_dst]; omega,
      by dsimp; omega, by dsimp; omega⟩
  exact ⟨_, by simpa [pieces, accessOf, Nat.mul_add] using run, rfl⟩

private theorem copyBytes_loop_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {alloc after : Alloc} {slots : CopySlots} {copy₁ copy₂ : ByteCopy} {code : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hle : ¬ copy₁.size ≤ unrollLimit) (hsz : copy₁.size = copy₂.size)
    (hlow : copyBytes 8 copy₁.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
      .ok (code, after))
    (ready₁ : slots.Ready alloc fst₁ copy₁) (ready₂ : slots.Ready alloc fst₂ copy₂)
    (hsrc : fst₁.frame.slots slots.src = fst₂.frame.slots slots.src)
    (hdst : fst₁.frame.slots slots.dst = fst₂.frame.slots slots.dst)
    (r₁ : Reaches lctx₁.ctx code fst₁ fst₁') (r₂ : Reaches lctx₂.ctx code fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' := by
  simp only [copyBytes, M.bind_ok, freshSlot_ok, hle, ↓reduceIte, accessOf, bind, Except.bind,
    pure, Except.pure, wordLoop, addWork, Except.ok.injEq, Prod.mk.injEq] at hlow
  obtain ⟨rfl, rfl⟩ := hlow
  let N := alloc.nextSlot
  let c : WordLoop := ⟨8, N + 1 + 1 + 1, N + 1 + 1 + 1 + 1, [N + 1, N + 1 + 1],
    seqs [.load N .w8 (.slot (N + 1)) slots.srcOffset,
      .store .w8 (.slot (N + 1 + 1)) slots.dstOffset (.slot N)], copy₁.size / 8⟩
  let s₁a : Flat.State 64 := { fst₁ with frame := (fst₁.frame.set (N + 1) (fst₁.frame.slots slots.src)).set (N + 1 + 1) (fst₁.frame.slots slots.dst) }
  let s₂a : Flat.State 64 := { fst₂ with frame := (fst₂.frame.set (N + 1) (fst₂.frame.slots slots.src)).set (N + 1 + 1) (fst₂.frame.slots slots.dst) }
  have p_m1 : PairReaches lctx₁ lctx₂ (.mov (N + 1) (.slot slots.src)) fst₁ fst₂
      { fst₁ with frame := fst₁.frame.set (N + 1) (fst₁.frame.slots slots.src) }
      { fst₂ with frame := fst₂.frame.set (N + 1) (fst₂.frame.slots slots.src) } :=
    .of_leakFree rfl (Reaches.mov fst₁ (N + 1) (.slot slots.src)) (Reaches.mov fst₂ (N + 1) (.slot slots.src))
  have p_m2 : PairReaches lctx₁ lctx₂ (.mov (N + 1 + 1) (.slot slots.dst))
      { fst₁ with frame := fst₁.frame.set (N + 1) (fst₁.frame.slots slots.src) }
      { fst₂ with frame := fst₂.frame.set (N + 1) (fst₂.frame.slots slots.src) } s₁a s₂a :=
    .of_leakFree rfl
      (by simpa [s₁a, Flat.Operand.eval, Frame.set_slots, show slots.dst ≠ N + 1 by have := ready₁.dstBelow; omega] using
        Reaches.mov { fst₁ with frame := fst₁.frame.set (N + 1) (fst₁.frame.slots slots.src) } (N + 1 + 1) (.slot slots.dst))
      (by simpa [s₂a, Flat.Operand.eval, Frame.set_slots, show slots.dst ≠ N + 1 by have := ready₂.dstBelow; omega] using
        Reaches.mov { fst₂ with frame := fst₂.frame.set (N + 1) (fst₂.frame.slots slots.src) } (N + 1 + 1) (.slot slots.dst))
  obtain ⟨s₁b, s₂b, p_loop, a₁b, a₂b⟩ := WordLoop.pairReaches (c := c)
    (show c.words < 2 ^ 64 by have := ready₁.ok.srcFits; change copy₁.size / 8 < 2 ^ 64; omega)
    (by simp [c, List.nodup_cons, List.mem_cons]; omega)
    (by simp [s₁a, ready₁.mem, ByteCopy.after, Memory.readBytes, writeBytes_nil])
    (by simp [s₂a, ready₂.mem, ByteCopy.after, Memory.readBytes, writeBytes_nil])
    (fun a ha => by
      simp only [c, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp [s₁a, s₂a, N, Frame.set_slots, show alloc.nextSlot + 1 ≠ alloc.nextSlot + 1 + 1 by omega, hsrc]
      · simp [s₁a, s₂a, N, Frame.set_slots, hdst])
    (by
      simp only [c, seqs, stmtPubAddrs, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        Bool.or_eq_true, beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, Operand.readsIn, Flat.BinOp.isVarLatency,
        Bool.not_false, true_and]
      exact ⟨⟨⟨by omega, by omega⟩, .inr (.inl trivial)⟩, .inr (.inr trivial)⟩)
    (fun i s lt at_ => copyBytes_iter_step ready₁ rfl lt at_)
    (fun i s lt at_ => copyBytes_iter_step ready₂ hsz.symm lt at_)
  let tail := (pieces 8 (copy₁.size % 8)).flatMap fun x =>
    [Flat.Stmt.load N x.2 (.slot (N + 1)) (slots.srcOffset + x.1),
      Flat.Stmt.store x.2 (.slot (N + 1 + 1)) (slots.dstOffset + x.1) (.slot N)]
  have mk_tail : ∀ {ctx : Flat.Ctx 64} {fst sb : Flat.State 64} {cp : ByteCopy},
      slots.Ready alloc fst cp → cp.size = copy₁.size →
      LoopAt c (fun i => cp.after (8 * i))
        { fst with frame := (fst.frame.set (N + 1) (fst.frame.slots slots.src)).set (N + 1 + 1) (fst.frame.slots slots.dst) }
        sb (copy₁.size / 8) →
      ∃ fr', Reaches ctx (seqs tail) sb { sb with frame := fr', mem := cp.after (8 * (copy₁.size / 8) + copy₁.size % 8) } := by
    intro ctx fst sb cp rdy hcp ab
    have := rdy.ok.srcFits; have := rdy.ok.dstFits; have := rdy.srcAt; have := rdy.dstAt
    have hdiv := Nat.div_add_mod copy₁.size 8
    have hne_s : slots.src ≠ N + 1 := by have := rdy.srcBelow; omega
    obtain ⟨fr', run, _⟩ := PiecesRun.reaches (w := 64) (.inr rfl) (ctx := ctx) (copy := cp)
      (r := ⟨⟨N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset⟩, N, 8 * (copy₁.size / 8), copy₁.size % 8⟩)
      (st := sb) ⟨rdy.ok, by rw [hcp]; dsimp; omega, ab.1,
        fun hpos => by
          have hlt_src : (fst.frame.slots slots.src).toNat + 8 * (copy₁.size / 8) < 2 ^ 64 := by
            dsimp at hpos; rw [← hcp]; omega
          dsimp; rw [ab.2.2 (N + 1) (by simp [c]), BitVec.toNat_ofNat]
          simp only [c, Frame.set_slots, show N + 1 ≠ N + 1 + 1 by omega, ↓reduceIte, hne_s]
          rw [Nat.mod_eq_of_lt hlt_src]; omega,
        fun hpos => by
          have hlt_dst : (fst.frame.slots slots.dst).toNat + 8 * (copy₁.size / 8) < 2 ^ 64 := by
            dsimp at hpos; rw [← hcp]; omega
          dsimp; rw [ab.2.2 (N + 1 + 1) (by simp [c]), BitVec.toNat_ofNat]
          simp [c, Frame.set_slots, Nat.mod_eq_of_lt hlt_dst]; omega,
        by dsimp; omega, by dsimp; omega⟩
    exact ⟨fr', run⟩
  obtain ⟨fr₁', ht1⟩ := mk_tail (ctx := lctx₁.ctx) ready₁ rfl a₁b
  obtain ⟨fr₂', ht2⟩ := mk_tail (ctx := lctx₂.ctx) ready₂ hsz.symm a₂b
  have p_tail := PairReaches.of_pubAddrs (fun k => k == N + 1 || k == N + 1 + 1)
    (stmtPubAddrs_seqs (stmtPubAddrs_flatMap fun _ _ => by
      simp [stmtPubAddrs, Operand.readsIn,
        beq_false_of_ne (show N ≠ N + 1 by omega),
        beq_false_of_ne (show N ≠ N + 1 + 1 by omega)]))
    (fun k hk => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with rfl | rfl
      · rw [a₁b.2.2 (N + 1) (by simp [c]), a₂b.2.2 (N + 1) (by simp [c])]
        simp [s₁a, s₂a, N, Frame.set_slots, show alloc.nextSlot + 1 ≠ alloc.nextSlot + 1 + 1 by omega, hsrc]
      · rw [a₁b.2.2 (N + 1 + 1) (by simp [c]), a₂b.2.2 (N + 1 + 1) (by simp [c])]
        simp [s₁a, s₂a, N, Frame.set_slots, hdst]) ht1 ht2
  have p_rest : PairReaches lctx₁ lctx₂ (seqs (seqs [.mov c.counter (.imm 0), .block (.loop (loopBody c))] :: tail))
      s₁a s₂a _ _ :=
    PairReaches.seqs_cons_tail p_loop
      (fun h => by
        have h0 : copy₁.size % 8 = 0 := (pieces_eq_nil_iff (Nat.mod_lt copy₁.size (by decide))).1 (by
          cases hp : pieces 8 (copy₁.size % 8) with
          | nil => rfl
          | cons x xs => simp [tail, hp] at h)
        have htail_eq : tail = [] := h
        rw [htail_eq] at ht1 ht2
        have eq₁ := Reaches.skip_inv (by simpa [seqs] using ht1)
        have eq₂ := Reaches.skip_inv (by simpa [seqs] using ht2)
        have hm₁ : s₁b.mem = copy₁.after (8 * (copy₁.size / 8) + copy₁.size % 8) := by rw [a₁b.1]; simp [c, h0]
        have hm₂ : s₂b.mem = copy₂.after (8 * (copy₁.size / 8) + copy₁.size % 8) := by rw [a₂b.1]; simp [c, h0]
        rw [← eq₁, ← eq₂]
        exact ⟨by rw [← hm₁], by rw [← hm₂]⟩)
      (fun _ => p_tail)
  exact PairReaches.of_reaches_det (PairReaches.seqs_cons p_m1 (PairReaches.seqs_cons p_m2 p_rest)) r₁ r₂

/-- `copyBytes` preserves leakage traces when `src` and `dst` agree. -/
public theorem copyBytes_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {alloc after : Alloc} {slots : CopySlots} {copy₁ copy₂ : ByteCopy} {code : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64}
    (hsz : copy₁.size = copy₂.size)
    (hlow : copyBytes 8 copy₁.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
      .ok (code, after))
    (ready₁ : slots.Ready alloc fst₁ copy₁)
    (ready₂ : slots.Ready alloc fst₂ copy₂)
    (hsrc : fst₁.frame.slots slots.src = fst₂.frame.slots slots.src)
    (hdst : fst₁.frame.slots slots.dst = fst₂.frame.slots slots.dst) :
    ∃ fst₁' fst₂' charged₁ charged₂,
      alloc.work + charged₁ ≤ after.work ∧
      alloc.work + charged₂ ≤ after.work ∧
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ { fst₁' with cost := fst₁'.cost + charged₁ }
        { fst₂' with cost := fst₂'.cost + charged₂ } ∧
      OnlyFresh alloc { fst₁ with mem := copy₁.after copy₁.size } fst₁' ∧
      OnlyFresh alloc { fst₂ with mem := copy₂.after copy₂.size } fst₂' := by
  obtain ⟨st₁', c₁, hc₁, r₁, of₁⟩ := copyBytes_reaches (ctx := lctx₁.ctx) hlow ready₁
  obtain ⟨st₂', c₂, hc₂, r₂, of₂⟩ := copyBytes_reaches (ctx := lctx₂.ctx) (hsz ▸ hlow) ready₂
  refine ⟨st₁', st₂', c₁, c₂, hc₁, hc₂, ?_, of₁, of₂⟩
  by_cases hle : copy₁.size ≤ unrollLimit
  · simp only [copyBytes, M.bind_ok, freshSlot_ok, hle, ↓reduceIte, M.pure_ok] at hlow
    obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := hlow
    have hne1 : (alloc.nextSlot == slots.src) = false := beq_false_of_ne (by have := ready₁.srcBelow; omega)
    have hne2 : (alloc.nextSlot == slots.dst) = false := beq_false_of_ne (by have := ready₁.dstBelow; omega)
    refine PairReaches.of_pubAddrs (fun k => k == slots.src || k == slots.dst) (stmtPubAddrs_seqs ?_)
      (fun k hk => by
        simp only [Bool.or_eq_true, beq_iff_eq] at hk
        rcases hk with rfl | rfl <;> assumption) r₁ r₂
    exact stmtPubAddrs_flatMap fun p _ => by
      simp [stmtPubAddrs, hne1, hne2, Operand.readsIn]
  · exact copyBytes_loop_pairReaches hle hsz hlow ready₁ ready₂ hsrc hdst r₁ r₂

/-- `copy` preserves leakage traces when any memory address slots in `src` and `dest` agree. -/
public theorem copy_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {homeOf₁ homeOf₂ : Path → Option PathHome} {alloc mid after : Alloc}
    {fst₁ fst₂ : Flat.State 64} {ty : Ty} {v₁ v₂ : Val} {src : Src} {dest : Dest}
    {code : Flat.Stmt}
    (ready₁ : CopyReady (width := .w64) homeOf₁ alloc mid fst₁ ty v₁ src dest)
    (ready₂ : CopyReady (width := .w64) homeOf₂ alloc mid fst₂ ty v₂ src dest)
    (hlow : copy .w64 ty src dest mid = .ok (code, after))
    (hsrc : ∀ a o, src = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a)
    (hdest : ∀ b p, dest = .mem b p → fst₁.frame.slots b = fst₂.frame.slots b) :
    ∃ fst₁' fst₂' charged₁ charged₂,
      mid.work + charged₁ ≤ after.work ∧
      mid.work + charged₂ ≤ after.work ∧
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ { fst₁' with cost := fst₁'.cost + charged₁ }
        { fst₂' with cost := fst₂'.cost + charged₂ } ∧
      Stored (width := .w64) homeOf₁ alloc ty v₁ fst₁ fst₁' dest ∧
      Stored (width := .w64) homeOf₂ alloc ty v₂ fst₂ fst₂' dest := by
  obtain ⟨fst₁', c₁, hc₁, r₁, st₁⟩ := copy_stored (width := .w64) (ctx := lctx₁.ctx) ready₁ hlow
  obtain ⟨fst₂', c₂, hc₂, r₂, st₂⟩ := copy_stored (width := .w64) (ctx := lctx₂.ctx) ready₂ hlow
  refine ⟨fst₁', fst₂', c₁, c₂, hc₁, hc₂, ?_, st₁, st₂⟩
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact .of_leakFree rfl r₁ r₂
  | slot n =>
    cases src with
    | none | word _ | pair _ | wide _ _ =>
      simp [copy] at hlow
      all_goals try (obtain ⟨rfl, rfl⟩ := hlow; exact .of_leakFree rfl r₁ r₂)
    | mem a o =>
      obtain ⟨wb, a₁, hwb, w, a₂, hw, hcode⟩ := by simpa only [copy, M.bind_ok] using hlow
      cases ty with
      | scalar s =>
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcode
        by_cases hcan : (s.signed && decide (s.bytes .w64 < Width.w64.bytes)) = true
        · simp only [hcan, ↓reduceIte] at r₁ r₂ ⊢
          obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
          obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
          have hlf : stmtLeakFree (canonOf .w64 s n) = true := by
            unfold canonOf
            split <;> simp [stmtLeakFree]
            split <;> simp [stmtLeakFree, Flat.BinOp.isVarLatency]
          exact PairReaches.seq (.load_of_reaches (by simp [Flat.Operand.eval, hsrc a o rfl]) r₁a r₂a)
            (.of_leakFree hlf r₁b r₂b)
        · simp only [hcan, Bool.false_eq_true, ↓reduceIte] at r₁ r₂ ⊢
          exact .load_of_reaches (by simp [Flat.Operand.eval, hsrc a o rfl]) r₁ r₂
      | _ =>
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcode
        exact .load_of_reaches (by simp [Flat.Operand.eval, hsrc a o rfl]) r₁ r₂
  | pair g =>
    cases src with
    | none | pair _ | wide _ _ =>
      simp [copy] at hlow
      all_goals try (obtain ⟨rfl, rfl⟩ := hlow; exact .of_leakFree rfl r₁ r₂)
    | mem a o =>
      obtain ⟨w, hw, rfl, rfl⟩ := by simpa [copy, M.bind_ok, M.pure_ok] using hlow
      obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
      obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
      have hne : g ≠ a := (ready₁.pairApart.2.2 a o g rfl rfl).symm
      have hpres₁ := Reaches.pub_preserved (pub := fun k => k == a)
        (by simp [stmtPubAddrs, Operand.readsIn, beq_false_of_ne hne]) r₁a
      have hpres₂ := Reaches.pub_preserved (pub := fun k => k == a)
        (by simp [stmtPubAddrs, Operand.readsIn, beq_false_of_ne hne]) r₂a
      have hm_eq : m₁.frame.slots a = m₂.frame.slots a := by
        rw [hpres₁.1 a (by simp), hpres₂.1 a (by simp)]; exact hsrc a o rfl
      exact PairReaches.seq (.load_of_reaches (by simp [Flat.Operand.eval, hsrc a o rfl]) r₁a r₂a)
        (.load_of_reaches (by simp [Flat.Operand.eval]; exact hm_eq) r₁b r₂b)
    | word _ => simp [copy] at hlow
  | mem b p =>
    cases src with
    | none => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact .of_leakFree rfl r₁ r₂
    | word op =>
      obtain ⟨wb, a₁, hwb, w, a₂, hw, rfl, rfl⟩ := by simpa only [copy, M.bind_ok, M.pure_ok] using hlow
      exact .store_of_reaches (by simp [Flat.Operand.eval, hdest b p rfl]) r₁ r₂
    | pair _ | wide _ _ =>
      obtain ⟨w, a₁, hw, hcode⟩ := by simpa only [copy, M.bind_ok] using hlow
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcode
      exact PairReaches.of_pubAddrs (fun k => k == b)
        (by simp [stmtPubAddrs, seqs, Operand.readsIn])
        (fun k hk => by simp only [beq_iff_eq] at hk; rw [hk]; exact hdest b p rfl) r₁ r₂
    | mem a o =>
      by_cases zero : ty.size .w64 = 0
      · have hp0 : pieces 8 0 = [] := by simp [pieces]
        obtain ⟨t, a₁, -, rfl, rfl⟩ := by
          simpa only [copy, zero, copyBytes, hp0, List.flatMap_nil, seqs, M.bind_ok,
            freshSlot_ok, Nat.zero_le, ↓reduceIte, M.pure_ok, show Width.w64.bytes = 8 by rfl] using hlow
        exact .of_leakFree rfl r₁ r₂
      · have pos : 0 < ty.size .w64 := Nat.pos_of_ne_zero zero
        obtain ⟨b₁, e₁, fs₁, rd₁, _⟩ := ready₁.holds
        obtain ⟨b₂, e₂, fs₂, rd₂, _⟩ := ready₂.holds
        rw [Ty.encodeIn_length .w64 homeOf₁ ty v₁ _ e₁] at fs₁ rd₁
        rw [Ty.encodeIn_length .w64 homeOf₂ ty v₂ _ e₂] at fs₂ rd₂
        obtain ⟨fd₁, wr₁⟩ := ready₁.room b p rfl pos
        obtain ⟨fd₂, wr₂⟩ := ready₂.room b p rfl pos
        have sr₁ : ({ src := a, srcOffset := o, dst := b, dstOffset := p } : CopySlots).Ready mid fst₁
            ⟨(fst₁.frame.slots a).toNat + o, (fst₁.frame.slots b).toNat + p, ty.size .w64, fst₁.mem⟩ :=
          ⟨.inr rfl, ready₁.srcBelow a (by simp [srcSlots]), ready₁.destBelow b (by simp [destReads]),
            ⟨fs₁ pos, fd₁, rd₁, wr₁, ready₁.memApart a o b p rfl rfl⟩,
            rfl, rfl, rfl⟩
        have sr₂ : ({ src := a, srcOffset := o, dst := b, dstOffset := p } : CopySlots).Ready mid fst₂
            ⟨(fst₂.frame.slots a).toNat + o, (fst₂.frame.slots b).toNat + p, ty.size .w64, fst₂.mem⟩ :=
          ⟨.inr rfl, ready₂.srcBelow a (by simp [srcSlots]), ready₂.destBelow b (by simp [destReads]),
            ⟨fs₂ pos, fd₂, rd₂, wr₂, ready₂.memApart a o b p rfl rfl⟩,
            rfl, rfl, rfl⟩
        obtain ⟨_, _, _, _, _, _, hp, _, _⟩ :=
          copyBytes_pairReaches (copy₁ := ⟨(fst₁.frame.slots a).toNat + o, (fst₁.frame.slots b).toNat + p, ty.size .w64, fst₁.mem⟩)
            (copy₂ := ⟨(fst₂.frame.slots a).toNat + o, (fst₂.frame.slots b).toNat + p, ty.size .w64, fst₂.mem⟩)
            rfl (by simpa [copy, show Width.w64.bytes = 8 by rfl] using hlow)
            sr₁ sr₂ (hsrc a o rfl) (hdest b p rfl)
        exact PairReaches.of_reaches_det hp r₁ r₂
  | wide _ _ =>
    have hfits := ready₁.fits
    exfalso; cases ty <;> simp [destFits, Ty.isWide] at hfits
    rename_i s; cases s <;> simp [Scalar.bytes, Core.Width.bytes, Core.Width.bits] at hfits
    all_goals exact absurd hfits (by decide)
