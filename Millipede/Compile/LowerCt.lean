module

public import Millipede.Compile.LowerCtExpr

/-!
# Constant-time lowering soundness for Core functions

This module proves `lowerFn_ct_sound`: if a function passes Core's constant-time checks
(`CtSound.CtPremises` and `ctLowerFnOk`), then lowering it with `lowerFn .w64` preserves
constant-time leakage noninterference at the Flat level.
-/

namespace Millipede.LowerCt

open Millipede
open Millipede.Core
open Millipede.Lower
open Millipede.Lower.Sim
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.Core.Noninterference
open Millipede.CtSound

private theorem reaches_frameAddr_inv {w : Nat} {ctx : Flat.Ctx w} {t off : Nat} {fst fst' : Flat.State w}
    (r : Reaches ctx (.frameAddr t off) fst fst') :
    fst' = { fst with frame := fst.frame.set t (BitVec.ofNat w (fst.frame.dataAddr + off)) } := by
  obtain ⟨f, hf⟩ := r
  cases f with
  | zero => simp [Flat.exec] at hf
  | succ _ => simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf; exact hf.symm

private theorem stmtLeakFree_canonOf (s : Scalar) (slot : Nat) :
    stmtLeakFree (canonOf .w64 s slot) = true := by
  simp only [canonOf]
  split
  · split <;> simp [stmtLeakFree, Flat.BinOp.isVarLatency]
  · simp [stmtLeakFree]

private theorem stmt_canonOf_dataAddr {ctx : Flat.Ctx 64} {s : Scalar} {slot : Nat}
    {fst m : Flat.State 64} (r : Reaches ctx (canonOf .w64 s slot) fst m) :
    m.frame.dataAddr = fst.frame.dataAddr := by
  simp only [canonOf] at r
  split at r
  · split at r
    · obtain ⟨m1, r1, r2⟩ := Reaches.seq_inv r
      obtain ⟨f1, hf1⟩ := r1; obtain ⟨f2, hf2⟩ := r2
      cases f1 with | zero => simp [Flat.exec] at hf1 | succ _ =>
      cases f2 with | zero => simp [Flat.exec] at hf2 | succ _ =>
      simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf1 hf2
      rw [← hf2, ← hf1]; rfl
    · obtain ⟨f, hf⟩ := r
      cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf
      rw [← hf]; rfl
  · rw [Reaches.skip_inv r]

private theorem seqs_cons_cons (a b : Flat.Stmt) (cs : List Flat.Stmt) :
    seqs (a :: b :: cs) = match cs with | [] => .seq a b | _ => .seq a (.seq b (seqs cs)) := by
  cases cs <;> rfl

private theorem wordToBytes_frame_pres {ctx : Flat.Ctx 64}
    {size : Nat} {word : Flat.Operand} {dst offset : Nat} {alloc after : Alloc}
    {code : Flat.Stmt} {fst fst' : Flat.State 64}
    (hlow : wordToBytes 8 size word dst offset alloc = .ok (code, after))
    (hdst : dst < alloc.nextSlot)
    (r : Reaches ctx code fst fst') :
    fst'.frame.dataAddr = fst.frame.dataAddr ∧
      ∀ k < alloc.nextSlot, fst'.frame.slots k = fst.frame.slots k := by
  simp only [wordToBytes, freshSlot_ok, M.bind_ok, M.pure_ok] at hlow
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, _⟩ := hlow
  have hpa : stmtPubAddrs (fun k => decide (k < alloc.nextSlot))
      (seqs ((pieces 8 size).flatMap fun (o, w) =>
        [(.bin alloc.nextSlot .shr word (.imm (8 * o)) : Flat.Stmt),
         (.store w (.slot dst) (offset + o) (.slot alloc.nextSlot) : Flat.Stmt)])) = true :=
    stmtPubAddrs_seqs (stmtPubAddrs_flatMap fun ⟨o, w⟩ _ => by
      simp [stmtPubAddrs, Flat.BinOp.isVarLatency, Operand.readsIn, hdst])
  have hp := Reaches.pub_preserved hpa r
  exact ⟨hp.2, fun k hk => hp.1 k (decide_eq_true hk)⟩

private theorem lowerParams_step_word_borrowed {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {body : Exp} {dataAddr : Nat} {ty : Ty} {cls : ParamClass} {tys : List Ty}
    {clss : List ParamClass} {slot count bytes : Nat} {mid after : Alloc}
    {params : Lower.Params} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hd₁ : fst₁.frame.dataAddr = dataAddr) (hd₂ : fst₂.frame.dataAddr = dataAddr)
    (r₁ : Reaches lctx₁.ctx params.entry fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx params.entry fst₂ fst₂')
    (h : (do
      let off ← allocData .w64 ty
      let t ← freshSlot
      let store ← wordToBytes 8 bytes (.slot slot) t 0
      let __x ← pure (Lower.Var.mk ty (.frame off) false, seqs [.frameAddr t off, store])
      let rest ← lowerParams .w64 body tys clss (slot + ParamClass.wordCount cls) count
      pure (Lower.Params.mk (__x.1 :: rest.vars) (.seq __x.2 rest.entry))) mid = .ok (params, after)) :
    ∃ (v : Lower.Var) (entry : Flat.Stmt) (a₁ : Alloc) (rest : Lower.Params) (a₂ : Alloc),
      lowerParams .w64 body tys clss (slot + ParamClass.wordCount cls) count a₁ = .ok (rest, a₂) ∧
      params = ⟨v :: rest.vars, .seq entry rest.entry⟩ ∧
      ∃ m₁ m₂, Reaches lctx₁.ctx entry fst₁ m₁ ∧ Reaches lctx₂.ctx entry fst₂ m₂ ∧
        Reaches lctx₁.ctx rest.entry m₁ fst₁' ∧ Reaches lctx₂.ctx rest.entry m₂ fst₂' ∧
        PairReaches lctx₁ lctx₂ entry fst₁ fst₂ m₁ m₂ ∧
        m₁.frame.dataAddr = dataAddr ∧ m₂.frame.dataAddr = dataAddr := by
  obtain ⟨off, a_off, hoff, h⟩ := M.bind_ok.1 h
  obtain ⟨t, a_t, ht, h⟩ := M.bind_ok.1 h
  obtain ⟨store, a_s, hstore, h⟩ := M.bind_ok.1 h
  obtain ⟨_, a_x, hx, h⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hx
  obtain ⟨rest, a₂, hrest, hpure⟩ := M.bind_ok.1 h
  obtain ⟨rfl, -⟩ := M.pure_ok.1 hpure
  obtain ⟨m₁, r₁e, r₁r⟩ := Reaches.seq_inv r₁
  obtain ⟨m₂, r₂e, r₂r⟩ := Reaches.seq_inv r₂
  obtain ⟨f₁a, rf₁, rs₁⟩ := Reaches.seq_inv r₁e
  obtain ⟨f₂a, rf₂, rs₂⟩ := Reaches.seq_inv r₂e
  rw [reaches_frameAddr_inv rf₁] at rs₁
  rw [reaches_frameAddr_inv rf₂] at rs₂
  have hlt : t < a_t.nextSlot := by
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 ht; exact Nat.lt_succ_self _
  have hsame : ({ fst₁ with frame := fst₁.frame.set t (BitVec.ofNat 64 (fst₁.frame.dataAddr + off)) } : Flat.State 64).frame.slots t =
      ({ fst₂ with frame := fst₂.frame.set t (BitVec.ofNat 64 (fst₂.frame.dataAddr + off)) } : Flat.State 64).frame.slots t := by
    simp [Frame.set_slots, hd₁, hd₂]
  have hps := wordToBytes_pairReaches hstore hlt hsame rs₁ rs₂
  have hpf : PairReaches lctx₁ lctx₂ (.frameAddr t off) fst₁ fst₂ _ _ :=
    PairReaches.of_leakFree rfl rf₁ rf₂
  rw [reaches_frameAddr_inv rf₁] at hpf
  rw [reaches_frameAddr_inv rf₂] at hpf
  have of₁ := wordToBytes_frame_pres hstore hlt rs₁
  have of₂ := wordToBytes_frame_pres hstore hlt rs₂
  exact ⟨⟨ty, .frame off, false⟩, seqs [.frameAddr t off, store], a_s, rest, a₂, hrest, rfl,
    m₁, m₂, r₁e, r₂e, r₁r, r₂r, PairReaches.seq hpf hps,
    by rw [of₁.1]; simp [Flat.Frame.dataAddr, Frame.set_slots, hd₁],
    by rw [of₂.1]; simp [Flat.Frame.dataAddr, Frame.set_slots, hd₂]⟩

private theorem lowerParams_step_wide_borrowed {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {body : Exp} {dataAddr : Nat} {ty : Ty} {cls : ParamClass} {tys : List Ty}
    {clss : List ParamClass} {slot count : Nat} {mid after : Alloc}
    {params : Lower.Params} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hd₁ : fst₁.frame.dataAddr = dataAddr) (hd₂ : fst₂.frame.dataAddr = dataAddr)
    (r₁ : Reaches lctx₁.ctx params.entry fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx params.entry fst₂ fst₂')
    (h : (do
      let off ← allocData .w64 ty
      let t ← freshSlot
      let s1 ← wordToBytes 8 8 (.slot slot) t 0
      let s2 ← wordToBytes 8 8 (.slot (slot + 1)) t 8
      let __x ← pure (Lower.Var.mk ty (.frame off) false, seqs [.frameAddr t off, s1, s2])
      let rest ← lowerParams .w64 body tys clss (slot + ParamClass.wordCount cls) count
      pure (Lower.Params.mk (__x.1 :: rest.vars) (.seq __x.2 rest.entry))) mid = .ok (params, after)) :
    ∃ (v : Lower.Var) (entry : Flat.Stmt) (a₁ : Alloc) (rest : Lower.Params) (a₂ : Alloc),
      lowerParams .w64 body tys clss (slot + ParamClass.wordCount cls) count a₁ = .ok (rest, a₂) ∧
      params = ⟨v :: rest.vars, .seq entry rest.entry⟩ ∧
      ∃ m₁ m₂, Reaches lctx₁.ctx entry fst₁ m₁ ∧ Reaches lctx₂.ctx entry fst₂ m₂ ∧
        Reaches lctx₁.ctx rest.entry m₁ fst₁' ∧ Reaches lctx₂.ctx rest.entry m₂ fst₂' ∧
        PairReaches lctx₁ lctx₂ entry fst₁ fst₂ m₁ m₂ ∧
        m₁.frame.dataAddr = dataAddr ∧ m₂.frame.dataAddr = dataAddr := by
  obtain ⟨off, a_off, hoff, h⟩ := M.bind_ok.1 h
  obtain ⟨t, a_t, ht, h⟩ := M.bind_ok.1 h
  obtain ⟨s1, a_s1, hs1, h⟩ := M.bind_ok.1 h
  obtain ⟨s2, a_s2, hs2, h⟩ := M.bind_ok.1 h
  obtain ⟨_, a_x, hx, h⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hx
  obtain ⟨rest, a₂, hrest, hpure⟩ := M.bind_ok.1 h
  obtain ⟨rfl, -⟩ := M.pure_ok.1 hpure
  obtain ⟨m₁, r₁e, r₁r⟩ := Reaches.seq_inv r₁
  obtain ⟨m₂, r₂e, r₂r⟩ := Reaches.seq_inv r₂
  obtain ⟨f₁a, rf₁, r1s⟩ := Reaches.seq_inv r₁e
  obtain ⟨f₂a, rf₂, r2s⟩ := Reaches.seq_inv r₂e
  obtain ⟨m₁a, r1s1, r1s2⟩ := Reaches.seq_inv r1s
  obtain ⟨m₂a, r2s1, r2s2⟩ := Reaches.seq_inv r2s
  rw [reaches_frameAddr_inv rf₁] at r1s1
  rw [reaches_frameAddr_inv rf₂] at r2s1
  have hlt : t < a_t.nextSlot := by
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 ht; exact Nat.lt_succ_self _
  have hsame : ({ fst₁ with frame := fst₁.frame.set t (BitVec.ofNat 64 (fst₁.frame.dataAddr + off)) } : Flat.State 64).frame.slots t =
      ({ fst₂ with frame := fst₂.frame.set t (BitVec.ofNat 64 (fst₂.frame.dataAddr + off)) } : Flat.State 64).frame.slots t := by
    simp [Frame.set_slots, hd₁, hd₂]
  have hps1 := wordToBytes_pairReaches hs1 hlt hsame r1s1 r2s1
  have hof1₁ := wordToBytes_frame_pres hs1 hlt r1s1
  have hof1₂ := wordToBytes_frame_pres hs1 hlt r2s1
  have hlt2 : t < a_s1.nextSlot := Nat.lt_of_lt_of_le hlt (grows_wordToBytes _ _ _ _ _ _ _ _ hs1).slots
  have hof2₁ := wordToBytes_frame_pres hs2 hlt2 r1s2
  have hof2₂ := wordToBytes_frame_pres hs2 hlt2 r2s2
  have hsame2 : m₁a.frame.slots t = m₂a.frame.slots t := by
    rw [hof1₁.2 t hlt, hof1₂.2 t hlt]; exact hsame
  have hps2 := wordToBytes_pairReaches hs2 hlt2 hsame2 r1s2 r2s2
  have hpf : PairReaches lctx₁ lctx₂ (.frameAddr t off) fst₁ fst₂ _ _ :=
    PairReaches.of_leakFree rfl rf₁ rf₂
  rw [reaches_frameAddr_inv rf₁] at hpf
  rw [reaches_frameAddr_inv rf₂] at hpf
  exact ⟨⟨ty, .frame off, false⟩, seqs [.frameAddr t off, s1, s2], a_s2, rest, a₂, hrest, rfl,
    m₁, m₂, r₁e, r₂e, r₁r, r₂r, PairReaches.seq hpf (PairReaches.seq hps1 hps2),
    by rw [hof2₁.1, hof1₁.1]; simp [Flat.Frame.dataAddr, Frame.set_slots, hd₁],
    by rw [hof2₂.1, hof1₂.1]; simp [Flat.Frame.dataAddr, Frame.set_slots, hd₂]⟩

private theorem lowerParams_step_skip {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {body : Exp} {dataAddr : Nat} {tys : List Ty} {clss : List ParamClass}
    {cls : ParamClass} {slot count : Nat} {mid after : Alloc} {params : Lower.Params}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (v : Lower.Var)
    (hd₁ : fst₁.frame.dataAddr = dataAddr) (hd₂ : fst₂.frame.dataAddr = dataAddr)
    (r₁ : Reaches lctx₁.ctx params.entry fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx params.entry fst₂ fst₂')
    (h : (do
      let rest ← lowerParams .w64 body tys clss (slot + ParamClass.wordCount cls) count
      pure (Lower.Params.mk (v :: rest.vars) (.seq .skip rest.entry))) mid = .ok (params, after)) :
    ∃ (v' : Lower.Var) (entry : Flat.Stmt) (a₁ : Alloc) (rest : Lower.Params) (a₂ : Alloc),
      lowerParams .w64 body tys clss (slot + ParamClass.wordCount cls) count a₁ = .ok (rest, a₂) ∧
      params = ⟨v' :: rest.vars, .seq entry rest.entry⟩ ∧
      ∃ m₁ m₂, Reaches lctx₁.ctx entry fst₁ m₁ ∧ Reaches lctx₂.ctx entry fst₂ m₂ ∧
        Reaches lctx₁.ctx rest.entry m₁ fst₁' ∧ Reaches lctx₂.ctx rest.entry m₂ fst₂' ∧
        PairReaches lctx₁ lctx₂ entry fst₁ fst₂ m₁ m₂ ∧
        m₁.frame.dataAddr = dataAddr ∧ m₂.frame.dataAddr = dataAddr := by
  obtain ⟨rest, a₂, hrest, hpure⟩ := M.bind_ok.1 h
  obtain ⟨rfl, -⟩ := M.pure_ok.1 hpure
  obtain ⟨m₁, r₁e, r₁r⟩ := Reaches.seq_inv r₁
  obtain ⟨m₂, r₂e, r₂r⟩ := Reaches.seq_inv r₂
  rw [Lower.Sim.Reaches.skip_inv r₁e] at r₁r
  rw [Lower.Sim.Reaches.skip_inv r₂e] at r₂r
  exact ⟨v, .skip, mid, rest, a₂, hrest, rfl, fst₁, fst₂,
    Lower.Sim.Reaches.skip fst₁, Lower.Sim.Reaches.skip fst₂, r₁r, r₂r,
    PairReaches.skip fst₁ fst₂, hd₁, hd₂⟩

private theorem lowerParams_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64} (body : Exp)
    (dataAddr : Nat) :
    ∀ (tys : List Ty) (clss : List ParamClass) (slot count : Nat) (mid after : Alloc)
      (params : Lower.Params) (fst₁ fst₂ fst₁' fst₂' : Flat.State 64),
      lowerParams .w64 body tys clss slot count mid = .ok (params, after) →
      fst₁.frame.dataAddr = dataAddr →
      fst₂.frame.dataAddr = dataAddr →
      Reaches lctx₁.ctx params.entry fst₁ fst₁' →
      Reaches lctx₂.ctx params.entry fst₂ fst₂' →
      PairReaches lctx₁ lctx₂ params.entry fst₁ fst₂ fst₁' fst₂' ∧
        fst₁'.frame.dataAddr = dataAddr ∧ fst₂'.frame.dataAddr = dataAddr
  | [], [], _, _, mid, after, params, fst₁, fst₂, fst₁', fst₂', hlow, hd₁, hd₂, r₁, r₂ => by
    simp only [lowerParams, M.pure_ok] at hlow
    obtain ⟨rfl, -⟩ := hlow
    dsimp only at r₁ r₂
    rw [Lower.Sim.Reaches.skip_inv r₁, Lower.Sim.Reaches.skip_inv r₂]
    exact ⟨PairReaches.skip fst₁ fst₂, hd₁, hd₂⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hlow, _, _, _, _ => by
    simp only [lowerParams] at hlow; cases hlow
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hlow, _, _, _, _ => by
    simp only [lowerParams] at hlow; cases hlow
  | ty :: tys, cls :: clss, slot, count, mid, after, params, fst₁, fst₂, fst₁', fst₂',
      hlow, hd₁, hd₂, r₁, r₂ => by
    simp only [lowerParams] at hlow
    have hpe_and_rest : ∃ (v : Lower.Var) (entry : Flat.Stmt) (a₁ : Alloc)
        (rest : Lower.Params) (a₂ : Alloc),
        lowerParams .w64 body tys clss (slot + ParamClass.wordCount cls) count a₁ = .ok (rest, a₂) ∧
        params = ⟨v :: rest.vars, .seq entry rest.entry⟩ ∧
        ∃ m₁ m₂, Reaches lctx₁.ctx entry fst₁ m₁ ∧ Reaches lctx₂.ctx entry fst₂ m₂ ∧
          Reaches lctx₁.ctx rest.entry m₁ fst₁' ∧ Reaches lctx₂.ctx rest.entry m₂ fst₂' ∧
          PairReaches lctx₁ lctx₂ entry fst₁ fst₂ m₁ m₂ ∧
          m₁.frame.dataAddr = dataAddr ∧ m₂.frame.dataAddr = dataAddr := by
      cases cls with
      | none =>
        exact lowerParams_step_skip (cls := .none) ⟨ty, .none, false⟩ hd₁ hd₂ r₁ r₂
          (by simpa [Bind.bind, StateT.bind, pure, Pure.pure, StateT.pure, Except.bind, Except.pure] using hlow)
      | ref =>
        exact lowerParams_step_skip (cls := .ref) ⟨ty, .slot slot, false⟩ hd₁ hd₂ r₁ r₂
          (by simpa [Bind.bind, StateT.bind, pure, Pure.pure, StateT.pure, Except.bind, Except.pure] using hlow)
      | slice =>
        exact lowerParams_step_skip (cls := .slice) ⟨ty, .slot slot, false⟩ hd₁ hd₂ r₁ r₂
          (by simpa [Bind.bind, StateT.bind, pure, Pure.pure, StateT.pure, Except.bind, Except.pure] using hlow)
      | word bytes =>
        cases ty with
        | scalar s =>
          dsimp only at hlow
          split at hlow
          · exact lowerParams_step_word_borrowed (cls := .word bytes) hd₁ hd₂ r₁ r₂ hlow
          · have hlow' : (do
                let __x ← pure (Lower.Var.mk (.scalar s) (.slot slot) false, canonOf .w64 s slot)
                let rest ← lowerParams .w64 body tys clss (slot + ParamClass.wordCount (.word bytes)) count
                pure (Lower.Params.mk (__x.1 :: rest.vars) (.seq __x.2 rest.entry))) mid = .ok (params, after) := hlow
            obtain ⟨_, a₁', hp₁, hlow''⟩ := M.bind_ok.1 hlow'
            obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hp₁
            obtain ⟨rest, a₂, hrest, hpure⟩ := M.bind_ok.1 hlow''
            obtain ⟨rfl, -⟩ := M.pure_ok.1 hpure
            obtain ⟨m₁, r₁e, r₁r⟩ := Reaches.seq_inv r₁
            obtain ⟨m₂, r₂e, r₂r⟩ := Reaches.seq_inv r₂
            exact ⟨⟨.scalar s, .slot slot, false⟩, canonOf .w64 s slot, mid, rest, a₂, hrest, rfl,
              m₁, m₂, r₁e, r₂e, r₁r, r₂r,
              PairReaches.of_leakFree (stmtLeakFree_canonOf s slot) r₁e r₂e,
              stmt_canonOf_dataAddr r₁e |>.trans hd₁,
              stmt_canonOf_dataAddr r₂e |>.trans hd₂⟩
        | unit | ref _ _ | slice _ _ | slots _ _ | arr _ _ | struct _ _ | enum _ _ =>
          exact lowerParams_step_word_borrowed (cls := .word bytes) hd₁ hd₂ r₁ r₂ hlow
      | wide =>
        dsimp only at hlow
        split at hlow
        · exact lowerParams_step_wide_borrowed (cls := .wide) hd₁ hd₂ r₁ r₂ hlow
        · exact lowerParams_step_skip (cls := .wide) ⟨ty, .slot slot, false⟩ hd₁ hd₂ r₁ r₂
            (by simpa [Bind.bind, StateT.bind, pure, Pure.pure, StateT.pure, Except.bind, Except.pure] using hlow)
    obtain ⟨v, entry, a₁, rest, a₂, hrest, rfl, m₁, m₂, r₁e, r₂e, r₁r, r₂r, hpe, hm₁, hm₂⟩ := hpe_and_rest
    have ih := lowerParams_pairReaches body dataAddr tys clss (slot + ParamClass.wordCount cls) count a₁ a₂
      rest m₁ m₂ fst₁' fst₂' hrest hm₁ hm₂ r₁r r₂r
    exact ⟨PairReaches.seq hpe ih.1, ih.2⟩

private theorem enterFrame_of_free (mem : Memory) (dataAddr dataBytes : Nat)
    (hfree : ∀ a, dataAddr ≤ a → a < dataAddr + dataBytes →
      (mem.regions.any fun r => r.contains a) = false) :
    enterFrame mem dataAddr dataBytes =
      some { mem with regions := frameRegion dataAddr dataBytes :: mem.regions } := by
  simp only [enterFrame]
  split
  · rfl
  · exfalso; rename_i h; apply h
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro r hr
    by_cases hz : r.size = 0 ∨ dataBytes = 0
    · rcases hz with h1 | h1 <;> simp [h1]
    · simp only [not_or] at hz
      by_cases hdisj : r.base + r.size ≤ dataAddr ∨ dataAddr + dataBytes ≤ r.base
      · rcases hdisj with h1 | h1 <;> simp [h1]
      · exfalso; simp only [not_or, Nat.not_le] at hdisj
        let a := max dataAddr r.base
        have hf := hfree a (Nat.le_max_left _ _) (Nat.max_lt.mpr ⟨by omega, hdisj.2⟩)
        simp only [List.any_eq_false] at hf
        have hfa := hf r hr
        simp only [Region.contains, Bool.and_eq_true, decide_eq_true_eq] at hfa
        omega

private theorem leakTrace_of_fnLeak {lctx : Flat.LeakCtx 64} {flatFn : Flat.Fn}
    {fuel dataAddr : Nat} {w : World} {words : List Nat} {mem : Memory} {tr : Flat.LeakTrace}
    (hparams : (words.map (BitVec.ofNat 64)).length = flatFn.params)
    (henter : enterFrame mem dataAddr flatFn.dataBytes =
      some { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions })
    (hlk : Flat.Fn.leak lctx flatFn fuel dataAddr w (words.map (BitVec.ofNat 64)) mem = some tr) :
    Flat.Stmt.leak lctx fuel flatFn.body
      (Flat.State.mk (Flat.Frame.entry (words.map (BitVec.ofNat 64)) dataAddr)
        { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions } w 0) = some tr := by
  simp only [Flat.Fn.leak, hparams, ne_eq, not_true_eq_false, ↓reduceIte, henter] at hlk
  cases hex : Flat.exec lctx.ctx fuel flatFn.body
    { frame := Flat.Frame.entry (words.map (BitVec.ofNat 64)) dataAddr,
      mem := { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions },
      world := w, cost := 0 } <;>
    cases hst : Flat.Stmt.leak lctx fuel flatFn.body
      { frame := Flat.Frame.entry (words.map (BitVec.ofNat 64)) dataAddr,
        mem := { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions },
        world := w, cost := 0 } <;>
    simp [hex, hst] at hlk
  · rw [← hlk.2]
  · rw [← hlk.2]

private theorem leakTrace_eq_of_pairEnds {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {stmt : Flat.Stmt} {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    {fuel₁ fuel₂ : Nat} {tr₁ tr₂ : Flat.LeakTrace}
    (hpe : PairEnds lctx₁ lctx₂ stmt fst₁ fst₂ out₁ out₂)
    (hlk₁ : Flat.Stmt.leak lctx₁ fuel₁ stmt fst₁ = some tr₁)
    (hlk₂ : Flat.Stmt.leak lctx₂ fuel₂ stmt fst₂ = some tr₂) :
    tr₁ = tr₂ := by
  obtain ⟨_, _, _, _, f₁, f₂, tr, _, _, hl₁, hl₂⟩ := hpe
  have hm₁ := Flat.Stmt.leak_fuel_mono lctx₁ f₁ (max f₁ fuel₁ - f₁) stmt fst₁ tr hl₁
  have hm₁' := Flat.Stmt.leak_fuel_mono lctx₁ fuel₁ (max f₁ fuel₁ - fuel₁) stmt fst₁ tr₁ hlk₁
  rw [Nat.add_sub_of_le (Nat.le_max_left _ _)] at hm₁
  rw [Nat.add_sub_of_le (Nat.le_max_right _ _)] at hm₁'
  have hm₂ := Flat.Stmt.leak_fuel_mono lctx₂ f₂ (max f₂ fuel₂ - f₂) stmt fst₂ tr hl₂
  have hm₂' := Flat.Stmt.leak_fuel_mono lctx₂ fuel₂ (max f₂ fuel₂ - fuel₂) stmt fst₂ tr₂ hlk₂
  rw [Nat.add_sub_of_le (Nat.le_max_left _ _)] at hm₂
  rw [Nat.add_sub_of_le (Nat.le_max_right _ _)] at hm₂'
  exact (Option.some.inj (hm₁.symm.trans hm₁')).symm.trans (Option.some.inj (hm₂.symm.trans hm₂'))

private theorem ctFnAt_unpack {labels : Callee → Option FnLabels} {f : Core.Fn} {own : FnLabels}
    {inst : Nat → Bool} (h : ctFnAt labels f own inst = .ok ()) :
    own.params.length = f.sig.params.length ∧
      own.paramTreesList.length = f.sig.params.length ∧
      slicesFit own.slices f.sig.params = true ∧
      ∃ out,
        ctCheck ⟨labels, own.resTree.at inst⟩
          (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst)))
          false f.body = .ok out := by
  dsimp only [ctFnAt] at h; repeat' split at h <;> try (cases h; done)
  obtain ⟨out, ho, h⟩ := Borrow.NoAlias.bind_eq_ok h
  split at h <;> first | (cases h; done) | exact ⟨by simp_all, by simp_all, by simp_all, out, ho⟩

private theorem tempFor_mem_spec {result : Ty} {a₁ a₂ : Alloc}
    {dc : Flat.Stmt} {dest : Dest} {src : Src}
    (tempOk : tempFor .w64 result a₁ = .ok ((dc, dest, src), a₂))
    {addr off : Nat} (hdest : dest = .mem addr off) :
    ∃ off' a_off, allocData .w64 result a₁ = .ok (off', a_off) ∧
      freshSlot a_off = .ok (addr, a₂) ∧ dc = .frameAddr addr off' ∧ off = 0 := by
  rw [hdest] at tempOk
  cases hty : result <;> rw [hty] at tempOk <;>
    simp only [tempFor, M.bind_ok, M.pure_ok, Prod.mk.injEq] at tempOk
  case scalar s =>
    by_cases hw : Width.w64.bytes < s.bytes .w64
    · simp only [hw, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at tempOk
      obtain ⟨_, _, ⟨rfl, hd_eq, _⟩, _, _, ⟨rfl, rfl⟩, ⟨_, hd_eq2, _⟩, _⟩ := tempOk; cases hd_eq2
    · simp only [hw, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at tempOk
      obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨_, hd_eq, _⟩, _⟩ := tempOk; cases hd_eq
  all_goals
    first
    | (obtain ⟨⟨_, hd_eq, _⟩, _⟩ := tempOk; cases hd_eq)
    | (obtain ⟨t', a_t, ht', ⟨_, hd_eq, _⟩, _⟩ := tempOk; cases hd_eq)
    | (obtain ⟨_, _, _, _, _, _, ⟨_, hd_eq, _⟩, _⟩ := tempOk; cases hd_eq; done)
    | (obtain ⟨off', a_off, hoff, t', a_t, ht, ⟨hdc_eq, hd_eq, _⟩, ha_eq⟩ := tempOk
       cases hd_eq; exact ⟨off', a_off, hty ▸ hoff, ha_eq ▸ ht, hdc_eq.symm, rfl⟩)

private def entryInitCode (dest : Dest) : Flat.Stmt :=
  match dest with
  | .slot n => .mov n (.imm 0)
  | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
  | _ => .skip

private theorem entry_init_dest {e₁ e₂ : Lower.Sim.Entry .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {low : Lowered} {a₁ a₂ : Alloc}
    {dest : Dest} {src : Src} {ty : Ty}
    {fstQ₁ fstQ₂ : Flat.State 64}
    (srcIs : TempSrc .w64 ty dest src)
    (above₁ : ∀ n ∈ destSlots dest, a₁.nextSlot ≤ n)
    (d₁ : DestOk e₁.run low.scope a₂ fstQ₁ ty dest)
    (d₂ : DestOk e₂.run low.scope a₂ fstQ₂ ty dest)
    (memEq : ∀ a o, dest = .mem a o → fstQ₁.frame.slots a = fstQ₂.frame.slots a ∧ a < a₂.nextSlot) :
    ∃ fst₂₁ fst₂₂,
      Reaches lctx₁.ctx (entryInitCode dest) fstQ₁ fst₂₁ ∧
      Reaches lctx₂.ctx (entryInitCode dest) fstQ₂ fst₂₂ ∧
      OnlyFresh a₁ fstQ₁ fst₂₁ ∧ OnlyFresh a₁ fstQ₂ fst₂₂ ∧
      PairReaches lctx₁ lctx₂ (entryInitCode dest) fstQ₁ fstQ₂ fst₂₁ fst₂₂ ∧
      DestAgree a₂ dest fst₂₁ fst₂₂ ∧
      DestOk e₁.run low.scope a₂ fst₂₁ ty dest ∧
      DestOk e₂.run low.scope a₂ fst₂₂ ty dest := by
  cases dest with
  | none =>
    simp only [entryInitCode]
    exact ⟨fstQ₁, fstQ₂, Reaches.skip _, Reaches.skip _, OnlyFresh.refl _ _, OnlyFresh.refl _ _,
      PairReaches.skip _ _, DestAgree.nonMem (by nofun), d₁, d₂⟩
  | slot n =>
    simp only [entryInitCode]
    have of₁ := OnlyFresh.set (fst := fstQ₁) (alloc := a₁) (above₁ n (by simp [destSlots])) (0 : Word 64)
    have of₂ := OnlyFresh.set (fst := fstQ₂) (alloc := a₁) (above₁ n (by simp [destSlots])) (0 : Word 64)
    exact ⟨_, _, Reaches.mov _ _ _, Reaches.mov _ _ _, of₁, of₂,
      PairReaches.of_leakFree rfl (Reaches.mov _ _ _) (Reaches.mov _ _ _),
      DestAgree.nonMem (by nofun), d₁.reframe (fun k hk => by simp [destReads] at hk),
      d₂.reframe (fun k hk => by simp [destReads] at hk)⟩
  | pair n =>
    simp only [entryInitCode]
    have of₁ := (OnlyFresh.set (fst := fstQ₁) (alloc := a₁) (above₁ n (by simp [destSlots])) (0 : Word 64)).trans
      (OnlyFresh.set (above₁ (n + 1) (by simp [destSlots])) (0 : Word 64))
    have of₂ := (OnlyFresh.set (fst := fstQ₂) (alloc := a₁) (above₁ n (by simp [destSlots])) (0 : Word 64)).trans
      (OnlyFresh.set (above₁ (n + 1) (by simp [destSlots])) (0 : Word 64))
    exact ⟨_, _, (Reaches.mov _ _ _).seq (Reaches.mov _ _ _), (Reaches.mov _ _ _).seq (Reaches.mov _ _ _),
      of₁, of₂,
      PairReaches.of_leakFree rfl ((Reaches.mov _ _ _).seq (Reaches.mov _ _ _)) ((Reaches.mov _ _ _).seq (Reaches.mov _ _ _)),
      DestAgree.nonMem (by nofun), d₁.reframe (fun k hk => by simp [destReads] at hk),
      d₂.reframe (fun k hk => by simp [destReads] at hk)⟩
  | wide _ =>
    simp only [entryInitCode]
    exact ⟨fstQ₁, fstQ₂, Reaches.skip _, Reaches.skip _, OnlyFresh.refl _ _, OnlyFresh.refl _ _,
      PairReaches.skip _ _, DestAgree.nonMem (by nofun), d₁, d₂⟩
  | mem _ _ =>
    simp only [entryInitCode]
    exact ⟨fstQ₁, fstQ₂, Reaches.skip _, Reaches.skip _, OnlyFresh.refl _ _, OnlyFresh.refl _ _,
      PairReaches.skip _ _, fun a o heq => memEq a o heq, d₁, d₂⟩

private theorem targetCells_eq_of_shapeAgree :
    ∀ (tys : List Ty) (vals₁ vals₂ : List Val) (spans : List Span),
      TypeSound.Each TypeSound.PassedFits tys vals₁ →
      TypeSound.Each TypeSound.PassedFits tys vals₂ →
      ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
      Lower.Sim.targetCells tys vals₁ spans = Lower.Sim.targetCells tys vals₂ spans
  | [], [], [], _, _, _, _ => rfl
  | ty :: tys, v₁ :: vals₁, v₂ :: vals₂, spans, hf₁, hf₂, hsa => by
    have hsa_tail : ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ := fun k e₁ e₂ hk h1 h2 =>
      hsa (k + 1) e₁ e₂ (by simpa using hk) h1 h2
    cases ty with
    | ref target ex =>
      cases spans with
      | nil => exact targetCells_eq_of_shapeAgree tys vals₁ vals₂ [] hf₁.2 hf₂.2 hsa_tail
      | cons sp sps =>
        simp only [Lower.Sim.targetCells]
        congr 1
        exact targetCells_eq_of_shapeAgree tys vals₁ vals₂ sps hf₁.2 hf₂.2 hsa_tail
    | slice elem ex =>
      cases spans with
      | nil =>
        simp only [Lower.Sim.targetCells]
        exact targetCells_eq_of_shapeAgree tys vals₁ vals₂ [] hf₁.2 hf₂.2 hsa_tail
      | cons sp sps =>
        obtain ⟨elems₁, rfl, -⟩ := hf₁.1
        obtain ⟨elems₂, rfl, -⟩ := hf₂.1
        have hlen := hsa 0 elems₁ elems₂ (by simp [Inline.isSlice]) rfl rfl
        simp only [Lower.Sim.targetCells, hlen]
        congr 1
        exact targetCells_eq_of_shapeAgree tys vals₁ vals₂ sps hf₁.2 hf₂.2 hsa_tail
    | unit | scalar _ | arr _ _ | struct _ _ | enum _ _ | slots _ _ =>
      exact targetCells_eq_of_shapeAgree tys vals₁ vals₂ spans hf₁.2 hf₂.2 hsa_tail
  | _ :: _, [], _, _, hf₁, _, _ => by cases hf₁
  | _ :: _, _ :: _, [], _, _, hf₂, _ => by cases hf₂
  | [], _ :: _, _, _, hf₁, _, _ => by cases hf₁
  | [], [], _ :: _, _, _, hf₂, _ => by cases hf₂

private theorem entryCells_params_ref_eq :
    ∀ (tys : List Ty) (secret : List LabelTree) (vals₁ vals₂ : List Val)
      (next : Nat) (en₁ en₂ : EntryCells),
      secret.length = tys.length →
      ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
      Core.entryCells tys vals₁ next = some en₁ →
      Core.entryCells tys vals₂ next = some en₂ →
      en₁.params.length = tys.length ∧ en₂.params.length = tys.length ∧
        ∀ (i : Nat), (tys[i]?.map Ty.isByRef).getD false = true →
          en₁.params[i]? = en₂.params[i]?
  | [], [], [], [], _, _, _, _, _, h₁, h₂ => by
    simp only [Core.entryCells, Option.some.injEq] at h₁ h₂
    subst h₁; subst h₂
    exact ⟨rfl, rfl, fun i hi => by simp at hi⟩
  | ty :: tys, sec :: secs, v₁ :: vs₁, v₂ :: vs₂, next, en₁, en₂, hlen, hsa, h₁, h₂ => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hsa_tail : ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ := fun k e₁ e₂ hk h1 h2 =>
      hsa (k + 1) e₁ e₂ (by simpa using hk) h1 h2
    cases ty with
    | ref _ _ =>
      simp only [Core.entryCells, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨l₁, hl₁, rfl⟩ := h₁; obtain ⟨l₂, hl₂, rfl⟩ := h₂
      obtain ⟨lp₁, lp₂, ih⟩ := entryCells_params_ref_eq tys secs vs₁ vs₂ (next + 1) l₁ l₂
        hlen hsa_tail hl₁ hl₂
      refine ⟨by simp [lp₁], by simp [lp₂], fun i hi => ?_⟩
      cases i with
      | zero => simp
      | succ i => exact ih i (by simpa using hi)
    | slice _ _ =>
      cases v₁ <;> simp [Core.entryCells] at h₁
      cases v₂ <;> simp [Core.entryCells] at h₂
      rename_i elems₁ elems₂
      obtain ⟨l₁, hl₁, rfl⟩ := h₁
      obtain ⟨l₂, hl₂, rfl⟩ := h₂
      have helem_len : elems₁.length = elems₂.length :=
        hsa 0 elems₁ elems₂ (by simp [Inline.isSlice]) rfl rfl
      obtain ⟨lp₁, lp₂, ih⟩ := entryCells_params_ref_eq tys secs vs₁ vs₂ (next + 1) l₁ l₂
        hlen hsa_tail hl₁ hl₂
      refine ⟨by simp [lp₁], by simp [lp₂], fun i hi => ?_⟩
      cases i with
      | zero => simp [helem_len]
      | succ i => exact ih i (by simpa using hi)
    | unit | scalar _ | arr _ _ | struct _ _ | enum _ _ | slots _ _ =>
      simp only [Core.entryCells, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨l₁, hl₁, rfl⟩ := h₁; obtain ⟨l₂, hl₂, rfl⟩ := h₂
      obtain ⟨lp₁, lp₂, ih⟩ := entryCells_params_ref_eq tys secs vs₁ vs₂ next l₁ l₂
        hlen hsa_tail hl₁ hl₂
      refine ⟨by simp [lp₁], by simp [lp₂], fun i hi => ?_⟩
      cases i with
      | zero => simp [Ty.isByRef] at hi
      | succ i => exact ih i (by simpa using hi)
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h₁, _ => by simp [Core.entryCells] at h₁
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, h₂ => by simp [Core.entryCells] at h₂
  | [], _, _ :: _, _, _, _, _, _, _, h₁, _ => by simp [Core.entryCells] at h₁
  | [], _, [], _ :: _, _, _, _, _, _, _, h₂ => by simp [Core.entryCells] at h₂

private theorem entryCells_ref_val_eq (tys : List Ty) (secret : List LabelTree)
    (args₁ args₂ : List Val) (en₁ en₂ : EntryCells)
    (hlen : secret.length = tys.length)
    (hsa : ShapeAgree (tys.map Inline.isSlice) args₁ args₂)
    (h₁ : Core.entryCells tys args₁ 0 = some en₁)
    (h₂ : Core.entryCells tys args₂ 0 = some en₂)
    (i : Nat) (c : LabelCheck.Cell)
    (hc : (LabelCheck.entryCells tys secret)[i]? = some c) (href : c.ref = true) :
    (en₁.params.reverse ++ en₁.targets.reverse)[i]? =
      (en₂.params.reverse ++ en₂.targets.reverse)[i]? := by
  obtain ⟨lp₁, lp₂, hpar⟩ := entryCells_params_ref_eq tys secret args₁ args₂ 0 en₁ en₂ hlen hsa h₁ h₂
  have hpc_len : ((tys.zip secret).map fun pair => (⟨pair.2, pair.1.isByRef⟩ : LabelCheck.Cell)).length = tys.length := by
    simp [hlen]
  by_cases hlt : i < tys.length
  · have hlt₁ : i < en₁.params.reverse.length := by simp [lp₁, hlt]
    have hlt₂ : i < en₂.params.reverse.length := by simp [lp₂, hlt]
    rw [List.getElem?_append_left hlt₁, List.getElem?_append_left hlt₂]
    simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_left (by simp [hpc_len, hlt])] at hc
    rw [List.getElem?_reverse (by rw [hpc_len]; omega)] at hc
    have hby : (tys[tys.length - 1 - i]?.map Ty.isByRef).getD false = true := by
      simp only [hpc_len, List.getElem?_map] at hc
      obtain ⟨⟨a, b⟩, hzip, rfl⟩ := Option.map_eq_some_iff.1 hc
      have hlt_k : tys.length - 1 - i < (tys.zip secret).length := by
        simp [hlen]; omega
      rw [List.getElem?_eq_getElem hlt_k, List.getElem_zip, Option.some.injEq] at hzip
      have ha : a = tys[tys.length - 1 - i] := by cases hzip; rfl
      rw [List.getElem?_eq_getElem (by omega : tys.length - 1 - i < tys.length), Option.map_some,
        Option.getD_some, ← ha]
      exact href
    rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega), lp₁, lp₂]
    exact hpar (tys.length - 1 - i) hby
  · exfalso
    simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_right (by simp [hpc_len]; omega)] at hc
    obtain ⟨⟨_, _⟩, -, hcell⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? hc))
    cases hcell; simp at href

private theorem fn_hidden_eq (e₁ e₂ : Lower.Sim.Entry .w64)
    {conv : Convention}
    (hspans_len : e₁.args.spans.length = e₂.args.spans.length)
    (hsame : e₁.view.spans = e₂.view.spans)
    (hp₁ : e₁.view.spans = e₁.args.spans ++ (Lower.hiddenSpan conv e₁.words).toList)
    (hp₂ : e₂.view.spans = e₂.args.spans ++ (Lower.hiddenSpan conv e₂.words).toList)
    (hc₁ : e₁.hiddenCount = e₂.hiddenCount) (hres₁ : e₁.conv = conv) (hres₂ : e₂.conv = conv) :
    e₁.run.hidden = e₂.run.hidden := by
  dsimp only [Lower.Sim.Entry.run]
  by_cases hhc : e₁.hiddenCount = 1
  · have hhc₂ : e₂.hiddenCount = 1 := hc₁ ▸ hhc
    simp only [hhc, hhc₂, ↓reduceIte]
    rw [hp₁, hp₂] at hsame
    have hhs := List.append_inj_right hsame hspans_len
    have hres_ex : ∃ bytes, conv.result = .hidden bytes := by
      dsimp only [Lower.Sim.Entry.hiddenCount] at hhc
      rw [hres₁] at hhc
      cases hres : conv.result <;> simp_all
    obtain ⟨bytes, hres⟩ := hres_ex
    cases h1 : e₁.words with
    | nil =>
      cases h2 : e₂.words with
      | nil => rfl
      | cons _ _ => simp [Lower.hiddenSpan, hres, h1, h2] at hhs
    | cons w₁ _ =>
      cases h2 : e₂.words with
      | nil => simp [Lower.hiddenSpan, hres, h1, h2] at hhs
      | cons w₂ _ =>
        simp only [Lower.hiddenSpan, hres, h1, h2, Option.toList_some, List.cons.injEq, and_true] at hhs
        exact congrArg Span.addr hhs
  · have hhc₂ : e₂.hiddenCount ≠ 1 := hc₁ ▸ hhc
    simp [hhc, hhc₂]

private def spanCount : ParamClass → Nat
  | .ref | .slice => 1
  | _ => 0

private theorem paramView_span_length (width : Width) (mem : Memory) (cls : ParamClass) (ty : Ty)
    (v : Val) (w : List Nat) (hr : (Lower.paramView width mem cls ty v w).represents = true) :
    (Lower.paramView width mem cls ty v w).span.toList.length = spanCount cls := by
  cases cls with
  | none =>
    cases w with | nil => simp [Lower.paramView, spanCount] | cons _ _ => simp [Lower.paramView] at hr
  | word bytes =>
    cases w with
    | nil => simp [Lower.paramView] at hr
    | cons _ w' => cases w' with
      | nil => simp only [Lower.paramView, spanCount] at hr ⊢; split at hr <;> simp_all
      | cons _ _ => simp [Lower.paramView] at hr
  | wide =>
    cases w with
    | nil => simp [Lower.paramView] at hr
    | cons _ w' => cases w' with
      | nil => simp [Lower.paramView] at hr
      | cons _ w'' => cases w'' with
        | nil => simp only [Lower.paramView, spanCount] at hr ⊢; split at hr <;> simp_all
        | cons _ _ => simp [Lower.paramView] at hr
  | ref =>
    cases ty <;> cases w with
    | nil => simp [Lower.paramView] at hr
    | cons _ w' =>
      first
      | (simp [Lower.paramView] at hr; done)
      | (cases w' with
        | nil => simp [Lower.paramView, spanCount] at hr ⊢; split at hr <;> simp_all
        | cons _ _ => simp [Lower.paramView] at hr)
  | slice =>
    cases ty <;> cases w with
    | nil => simp [Lower.paramView] at hr
    | cons _ w' =>
      first
      | (simp [Lower.paramView] at hr; done)
      | (cases w' with
        | nil => simp [Lower.paramView] at hr
        | cons _ w'' => cases w'' with
          | nil =>
            simp only [Lower.paramView, spanCount] at hr ⊢
            cases v <;> simp at hr ⊢
            split at hr <;> simp_all
          | cons _ _ => simp [Lower.paramView] at hr)

private theorem argsView_spans_length (width : Width) (mem₁ mem₂ : Memory) :
    ∀ (classes : List ParamClass) (tys : List Ty) (vals₁ vals₂ : List Val) (w₁ w₂ : List Nat),
      (Lower.argsView width mem₁ classes tys vals₁ w₁).represents = true →
      (Lower.argsView width mem₂ classes tys vals₂ w₂).represents = true →
      (Lower.argsView width mem₁ classes tys vals₁ w₁).spans.length =
        (Lower.argsView width mem₂ classes tys vals₂ w₂).spans.length
  | [], [], [], [], w₁, w₂, h₁, h₂ => by
    cases w₁ <;> cases w₂ <;> first | rfl | (simp [Lower.argsView] at h₁; done) | (simp [Lower.argsView] at h₂; done)
  | cls :: classes, ty :: tys, v₁ :: vals₁, v₂ :: vals₂, w₁, w₂, h₁, h₂ => by
    simp only [Lower.argsView, Bool.and_eq_true] at h₁ h₂
    have hsp : (Lower.paramView width mem₁ cls ty v₁ (w₁.take cls.wordCount)).span.toList.length =
        (Lower.paramView width mem₂ cls ty v₂ (w₂.take cls.wordCount)).span.toList.length := by
      rw [paramView_span_length width mem₁ cls ty v₁ _ h₁.1,
        paramView_span_length width mem₂ cls ty v₂ _ h₂.1]
    simp only [Lower.argsView, List.length_append, hsp,
      argsView_spans_length width mem₁ mem₂ classes tys vals₁ vals₂ _ _ h₁.2 h₂.2]
  | [], _ :: _, _, _, _, _, h₁, _ | _ :: _, [], _, _, _, _, h₁, _
  | _ :: _, _ :: _, [], _, _, _, h₁, _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h₁ => by
    simp [Lower.argsView] at h₁

private def signalKind : Signal → Nat
  | .normal _ => 0
  | .brk => 1
  | .cont => 2
  | .ret _ => 3

private theorem ct_inst_congr {labels : Callee → Option FnLabels} {env : Oracle → Core.Env}
    {fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace}
    {f : Core.Fn} {own : FnLabels}
    (ctPrem : CtPremises labels env fnLeak f own)
    (ctLow : ctLowerFnOk labels f own = true) (inst : Nat → Bool) :
    let iv := fun v => ((List.range own.vars).map inst).getD v false
    own.at inst = own.at iv ∧
      ctFnAt labels f own iv = .ok () ∧
      ctLowerOk ⟨labels, own.resTree.at iv⟩
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at iv))) false f.body = true := by
  have hctOk := ctPrem.ctOk; dsimp only [CtSound.ctFnOk] at hctOk
  split at hctOk; · cases hctOk
  rename_i closed
  have forM_ok : ∀ {α ε : Type} {fn : α → Except ε Unit} {xs : List α},
      xs.forM fn = .ok () → ∀ x ∈ xs, fn x = .ok () := by
    intro α ε fn xs h x hx
    induction xs with
    | nil => simp at hx
    | cons _ _ ih =>
      obtain ⟨_, hu, h⟩ := Borrow.NoAlias.bind_eq_ok h
      exact (List.mem_cons.mp hx).elim (· ▸ hu) (ih h)
  have mem_inst : ∀ (l : List Bool), l ∈ instantiations l.length := by
    intro l
    induction l with
    | nil => simp [instantiations]
    | cons b l ih =>
      simp only [instantiations, List.length_cons, List.mem_flatMap]
      exact ⟨l, ih, by cases b <;> simp⟩
  have hmem_inst : ((List.range own.vars).map inst) ∈ instantiations own.vars := by
    simpa using mem_inst ((List.range own.vars).map inst)
  have hctAt := forM_ok hctOk ((List.range own.vars).map inst) hmem_inst
  have hlow_all : ((LabelCheck.instantiations own.vars).all fun inst =>
      ctLowerOk ⟨labels, own.resTree.at (fun v => inst.getD v false)⟩
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at (fun v => inst.getD v false))))
        false f.body) = true := by
    simpa only [ctLowerFnOk] using ctLow
  have hlow_at := List.all_eq_true.1 hlow_all _ hmem_inst
  exact ⟨FnLabels.at_congr (by simpa using closed) fun v hv => by simp [hv], hctAt, hlow_at⟩

private theorem ret_sim_w64 (a : Atom) : Lower.Sim.ExpSim .w64 (.ret a) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, ret, after, retOk, lowCode, rfl⟩ := by
    simpa only [lowerExp_ret, M.bind_ok, M.pure_ok, seqs] using before.lowered
  obtain ⟨v, value, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  have inv := before.inv.tick
  obtain ⟨fst₁, found⟩ := atomSrc_found inv srcOk (before.inv.runOk.coreWidth ▸ value)
  obtain rfl :=
    atomSrc_typed (t := low.scope.resultTy) before.agrees
      (by rw [← before.agrees.result]; exact typed_ret before.typed) srcOk
  obtain ⟨vals, fst₂, charged, le, cost, ends, returns, inv₂⟩ :=
    emitReturn_ends
      (found.returnReady inv before.agrees.resultClass (grows_atomSrc _ _ _ _ _ srcOk).slots) retOk
  obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal found.reach ends)
  have paid := inv₂.withCost (cost := fst₂.cost + charged)
    (by simpa [cost, found.fresh.cost, State.tick] using
      charge_le before.inv.cost (Nat.le_trans le before.workFits))
  exact ⟨fuel, by rw [← lowCode, ran]; exact ⟨v, rfl, returns, paid⟩⟩

mutual
private theorem expSim_w64 : (e : Exp) → Lower.Sim.ExpSim .w64 e
  | .atom a => Lower.Sim.atom_sim .w64 a
  | .bin op ty lhs rhs => Lower.Sim.bin_sim .w64 op ty lhs rhs
  | .checked op ty lhs rhs => Lower.Sim.checked_sim .w64 op ty lhs rhs
  | .un op ty arg => Lower.Sim.un_sim .w64 op ty arg
  | .read p => Lower.Sim.read_sim .w64 p
  | .borrow exclusive p => Lower.Sim.borrow_sim .w64 exclusive p
  | .borrow2 p q => Lower.Sim.borrow2_sim .w64 p q
  | .slice exclusive p lo hi => Lower.Sim.slice_sim .w64 exclusive p lo hi
  | .len p => Lower.Sim.len_sim .w64 p
  | .mk ty args => Lower.Sim.mk_sim .w64 ty args
  | .ctor ty tag payload => Lower.Sim.ctor_sim .w64 ty tag payload
  | .call callee sig args => Lower.Sim.call_sim .w64 callee sig args
  | .letIn _ bound body => Lower.Sim.letIn_sim .w64 (expSim_w64 bound) (expSim_w64 body)
  | .assign p rhs => Lower.Sim.assign_sim .w64 p rhs (expSim_w64 rhs)
  | .seq first second => Lower.Sim.seq_sim .w64 (expSim_w64 first) (expSim_w64 second)
  | .ite _ thenBranch elseBranch =>
    Lower.Sim.ite_sim .w64 (expSim_w64 thenBranch) (expSim_w64 elseBranch)
  | .matchEnum _ arms => Lower.Sim.matchEnum_sim .w64 (armsSim_w64 arms)
  | .switch _ _ arms dflt => Lower.Sim.switch_sim .w64 (armsSim_w64 arms) (expSim_w64 dflt)
  | .loop _ _ _ _ body => Lower.Sim.loop_sim .w64 (expSim_w64 body)
  | .brk => Lower.Sim.brk_sim .w64
  | .cont => Lower.Sim.cont_sim .w64
  | .ret a => ret_sim_w64 a

private theorem armsSim_w64 : (arms : ExpList) → Lower.Sim.ArmsSim .w64 arms
  | .nil => trivial
  | .cons arm rest => ⟨expSim_w64 arm, armsSim_w64 rest⟩
end

private theorem tempReady_w64 {width : Width} {run : Lower.Sim.Run width} {scope : Lower.Scope}
    {a mid : Alloc} {st : Core.State} {fst : Flat.State width.bits} {dest : Dest} {src : Src} {v : Val}
    (ready : Lower.Sim.StoreReady run scope a st fst scope.resultTy dest)
    (srcIs : TempSrc width scope.resultTy dest src)
    (unit : dest = .none → scope.resultTy = .unit ∧ v = .unit)
    (holds : ∀ cell, Lower.Sim.destCell fst scope.resultTy dest = some cell →
      Lower.Sim.Holds width (Lower.Sim.homeIn run scope) fst cell v)
    (cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result)
    (below : a.nextSlot ≤ mid.nextSlot) : Lower.Sim.ReturnReady run scope a mid st fst src v := by
  obtain ⟨srcAt, slots⟩ := ready.tempSrc srcIs unit holds
  refine ⟨ready.inv, srcAt, fun n h => Nat.lt_of_lt_of_le (ready.dest.below n (slots n h)).1 below,
    fun t o hs hr pos => ?_, cls, below⟩
  obtain ⟨rfl, rfl⟩ : dest = .mem t 0 ∧ o = 0 := by
    rcases srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨t', d, h⟩ <;>
      rw [h] at hs <;> cases hs
    exact ⟨d, rfl⟩
  have noWrap := ready.dest.noWrap _ _ rfl pos
  obtain ⟨lo, hi, -⟩ := ready.dest.fresh.2 _ rfl _ rfl pos
  simp only [effectiveAddr_ofNat noWrap rfl] at lo hi
  obtain ⟨-, -, outside, -⟩ := ready.inv.hiddenBuf _ hr
  have top := Nat.le_trans ready.inv.allocated.top ready.fits
  refine Decidable.byContradiction fun h => ?_
  have := (outside (max ((fst.frame.slots t).toNat + 0) run.hidden) (by omega) (by omega)).1
  rw [ready.inv.runOk.block _ (by omega) (by omega)] at this; cases this

private theorem fn_body_ret_pairEnds {e₁ e₂ : Lower.Sim.Entry .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {env : Oracle → Core.Env}
    {fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace} {o₁ o₂ : Oracle}
    {f : Core.Fn} {own : FnLabels} {inst' : Nat → Bool}
    {conv : Convention} {vars : List Lower.Var} {a₂ a₃ a₄ : Alloc} {dest : Dest} {src : Src}
    {bodyCode ret : Flat.Stmt} {chk : Checked} {st₁₀ st₂₀ : Core.State}
    {fst₂₁ fst₂₂ : Flat.State 64} {out₁ out₂ : Core.Outcome}
    {result₁ result₂ : Val} {finals₁ finals₂ : List Val} {chkOut : LabelCheck.Out}
    {fB₁ fB₂ : Nat}
    (ctPrem : CtPremises lctx₁.labels env fnLeak f own)
    (hagree : OraclesAgree lctx₁.labels o₁ o₂)
    (convOk : Convention.ofSig .w64 f.sig = .ok conv)
    (g₃ : Alloc.Grows a₂ a₃) (g₄ : Alloc.Grows a₃ a₄)
    (fitsAt₁ : ∀ a, Alloc.Grows a a₄ → a.dataMax ≤ e₁.run.dataBytes)
    (fitsAt₂ : ∀ a, Alloc.Grows a a₄ → a.dataMax ≤ e₂.run.dataBytes)
    (hhidden : e₁.run.hidden = e₂.run.hidden) (htargets : e₁.run.targets = e₂.run.targets)
    (noneUnit : dest = .none → f.sig.result = .unit) (srcIs : TempSrc .w64 f.sig.result dest src)
    (retOk : emitReturn { width := .w64, vars, inLoop := false, resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 } src a₃ = .ok (ret, a₄))
    (tyIs : ∀ t, chk.ty = some t → t = f.sig.result)
    (sigResult₁ : out₁.signal.result = some result₁) (sigResult₂ : out₂.signal.result = some result₂)
    (d₁ : DestOk e₁.run { width := .w64, vars, inLoop := false, resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 } a₂ fst₂₁ f.sig.result dest)
    (d₂ : DestOk e₂.run { width := .w64, vars, inLoop := false, resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 } a₂ fst₂₂ f.sig.result dest)
    (hd_start : DestAgree a₂ dest fst₂₁ fst₂₂)
    (ct_start : CtInv e₁.run e₂.run lctx₁ lctx₂
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst')))
      { width := .w64, vars, inLoop := false, resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 } a₂ st₁₀ st₂₀ fst₂₁ fst₂₂)
    (srel : LabelSound.Rel lctx₁.labels
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst'))) st₁₀ st₂₀)
    (evalBody₁ : f.body.eval ⟨.w64, env o₁, o₁⟩ st₁₀ = some out₁)
    (evalBody₂ : f.body.eval ⟨.w64, env o₂, o₂⟩ st₂₀ = some out₂)
    (fnTyped₁ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₁, o₁⟩ f.body st₁₀, TypeSound.Typed ⟨.w64, env o₁, o₁⟩ x)
    (fnTyped₂ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₂, o₂⟩ f.body st₂₀, TypeSound.Typed ⟨.w64, env o₂, o₂⟩ x)
    (hbody_chk : LabelCheck.ctCheck ⟨lctx₁.labels, own.resTree.at inst'⟩
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst'))) false f.body = .ok chkOut)
    (fin₁ : Finish e₁.run { width := .w64, vars, inLoop := false, resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 } a₂ chk.ty dest fst₂₁ out₁ (Flat.exec e₁.run.flat fB₁ bodyCode fst₂₁))
    (fin₂ : Finish e₂.run { width := .w64, vars, inLoop := false, resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 } a₂ chk.ty dest fst₂₂ out₂ (Flat.exec e₂.run.flat fB₂ bodyCode fst₂₂))
    (hpe_body : PairEnds lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂
      (Flat.exec e₁.run.flat fB₁ bodyCode fst₂₁) (Flat.exec e₂.run.flat fB₂ bodyCode fst₂₂)) :
    ∃ vals₁' fstF₁ vals₂' fstF₂,
      PairEnds lctx₁ lctx₂ (seqs [bodyCode, ret]) fst₂₁ fst₂₂
        (.ret vals₁' fstF₁) (.ret vals₂' fstF₂) := by
  have hchk_ok := CtSound.ctCheck_implies_check _ _ _ _ _ hbody_chk
  have hlock := LabelSound.lock ctPrem.envOk (LabelSound.externs_noninterfere .w64 lctx₁.labels)
    hagree hchk_ok srel fnTyped₁ fnTyped₂
    (fun sym sg m own' inst'' hown => ctPrem.callees sym sg m own' hown inst'') evalBody₁ evalBody₂
  have hsig_same := hlock.agree (CtSound.ctCheck_exit_false _ _ _ _ hbody_chk)
  cases hs₁ : out₁.signal with
  | normal v₁ =>
    have hs₂ : ∃ v₂, out₂.signal = .normal v₂ := by
      rw [hs₁] at hsig_same
      cases h2 : out₂.signal <;> rw [h2] at hsig_same <;> simp [LabelSound.Agree] at hsig_same
      exact ⟨_, rfl⟩
    obtain ⟨v₂, hs₂⟩ := hs₂
    have ⟨fstB₁, hx₁⟩ : ∃ fstB₁, Flat.exec e₁.run.flat fB₁ bodyCode fst₂₁ = .normal fstB₁ := by
      cases h : Flat.exec e₁.run.flat fB₁ bodyCode fst₂₁ with
      | normal fstB₁ => exact ⟨fstB₁, rfl⟩ | _ => rw [h] at fin₁; simp [Finish, hs₁] at fin₁
    have ⟨fstB₂, hx₂⟩ : ∃ fstB₂, Flat.exec e₂.run.flat fB₂ bodyCode fst₂₂ = .normal fstB₂ := by
      cases h : Flat.exec e₂.run.flat fB₂ bodyCode fst₂₂ with
      | normal fstB₂ => exact ⟨fstB₂, rfl⟩ | _ => rw [h] at fin₂; simp [Finish, hs₂] at fin₂
    rw [hx₁] at fin₁; rw [hx₂] at fin₂; simp only [Finish, hs₁] at fin₁; simp only [Finish, hs₂] at fin₂
    have hpe_body' : PairEnds lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂ (.normal fstB₁) (.normal fstB₂) :=
      (congrArg (fun x => PairEnds lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂ x (.normal fstB₂)) hx₁).mp
        ((congrArg (fun y => PairEnds lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂ _ y) hx₂).mp hpe_body)
    obtain ⟨keeps₁, ⟨⟨t₁, ht₁, unitOk₁⟩, invB₁, holdsB₁⟩⟩ := fin₁
    obtain ⟨keeps₂, ⟨⟨t₂, ht₂, unitOk₂⟩, invB₂, holdsB₂⟩⟩ := fin₂
    obtain rfl := tyIs t₁ ht₁; obtain rfl := tyIs t₂ ht₂
    obtain rfl : v₁ = result₁ := by simpa [hs₁, Signal.result] using sigResult₁
    obtain rfl : v₂ = result₂ := by simpa [hs₂, Signal.result] using sigResult₂
    have rdy₁ := tempReady_w64 ⟨invB₁, d₁.reframe (keeps₁.reads d₁), fitsAt₁ _ (g₃.trans g₄)⟩
      srcIs (fun h => ⟨noneUnit h, unitOk₁ (noneUnit h)⟩) (fun cell hc => holdsB₁ _ cell ht₁ hc)
      (Lower.Sim.ofSig_parts convOk).2 g₃.slots
    have rdy₂ := tempReady_w64 ⟨invB₂, d₂.reframe (keeps₂.reads d₂), fitsAt₂ _ (g₃.trans g₄)⟩
      srcIs (fun h => ⟨noneUnit h, unitOk₂ (noneUnit h)⟩) (fun cell hc => holdsB₂ _ cell ht₂ hc)
      (Lower.Sim.ofSig_parts convOk).2 g₃.slots
    have hsrcMem : ∀ a o, src = .mem a o → fstB₁.frame.slots a = fstB₂.frame.slots a ∧ a < a₃.nextSlot := by
      intro a o hsrc
      rcases srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨t, hdest, h⟩ <;> rw [h] at hsrc <;> cases hsrc
      have hd_a := hd_start a 0 hdest
      have hb₁ := keeps₁.slots a hd_a.2 (fun c hc hmem => absurd hmem (d₁.fresh.1 a (by simp [hdest, destSlots]) c hc)) (by simp [hdest, destWrites])
      have hb₂ := keeps₂.slots a hd_a.2 (fun c hc hmem => absurd hmem (d₁.fresh.1 a (by simp [hdest, destSlots]) c (ct_start.cellsOf_eq ▸ hc))) (by simp [hdest, destWrites])
      exact ⟨by rw [hb₁, hb₂, hd_a.1], Nat.lt_of_lt_of_le hd_a.2 g₃.slots⟩
    have ctB : CtInv e₁.run e₂.run lctx₁ lctx₂
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst')))
        { width := .w64, vars, inLoop := false, resultTy := f.sig.result, result := conv.result, hiddenSlot := 0 }
        a₂ out₁.state out₂.state fstB₁ fstB₂ :=
      { inv₁ := invB₁, inv₂ := invB₂, rel := hlock.rel,
        refAgree := ctCheck_refAgree_of_holds ctPrem.envOk hbody_chk ct_start.rel ct_start.refAgree evalBody₁ evalBody₂,
        hsl := ct_start.hsl, ctx₁ := ct_start.ctx₁, ctx₂ := ct_start.ctx₂,
        dataAddrEq := by rw [invB₁.dataAddr, invB₂.dataAddr, ← ct_start.inv₁.dataAddr, ← ct_start.inv₂.dataAddr, ct_start.dataAddrEq],
        hiddenEq := hhidden, targetsEq := htargets, freeEq := ct_start.freeEq }
    obtain ⟨vals₁', vals₂', _, _, _, _, _, _, _, _, hpe_ret⟩ := emitReturn_pairEnds ctB rdy₁ rdy₂ retOk hsrcMem
    obtain ⟨fb₁, hpe_ex1⟩ := hpe_body'.2.2.2.2; obtain ⟨fb₂, tr_b, hb₁', hb₂', hlb₁, hlb₂⟩ := hpe_ex1
    exact ⟨vals₁', _, vals₂', _, PairEnds.seq_normal ⟨fb₁, fb₂, tr_b, hb₁', hb₂', hlb₁, hlb₂⟩ hpe_ret.1⟩
  | brk => simp [hs₁, Signal.result] at sigResult₁
  | cont => simp [hs₁, Signal.result] at sigResult₁
  | ret v₁ =>
    have hs₂ : ∃ v₂, out₂.signal = .ret v₂ := by
      rw [hs₁] at hsig_same
      cases h2 : out₂.signal <;> rw [h2] at hsig_same <;> simp [LabelSound.Agree] at hsig_same
      exact ⟨_, rfl⟩
    obtain ⟨v₂, hs₂⟩ := hs₂
    have ⟨vals₁', fstF₁, hx₁⟩ : ∃ vals₁' fstF₁, Flat.exec e₁.run.flat fB₁ bodyCode fst₂₁ = .ret vals₁' fstF₁ := by
      cases h : Flat.exec e₁.run.flat fB₁ bodyCode fst₂₁ with
      | ret vals₁' fstF₁ => exact ⟨vals₁', fstF₁, rfl⟩ | _ => rw [h] at fin₁; simp [Finish, hs₁] at fin₁
    have ⟨vals₂', fstF₂, hx₂⟩ : ∃ vals₂' fstF₂, Flat.exec e₂.run.flat fB₂ bodyCode fst₂₂ = .ret vals₂' fstF₂ := by
      cases h : Flat.exec e₂.run.flat fB₂ bodyCode fst₂₂ with
      | ret vals₂' fstF₂ => exact ⟨vals₂', fstF₂, rfl⟩ | _ => rw [h] at fin₂; simp [Finish, hs₂] at fin₂
    have hpe_body' : PairEnds lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂ (.ret vals₁' fstF₁) (.ret vals₂' fstF₂) :=
      (congrArg (fun x => PairEnds lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂ x (.ret vals₂' fstF₂)) hx₁).mp
        ((congrArg (fun y => PairEnds lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂ _ y) hx₂).mp hpe_body)
    exact ⟨vals₁', fstF₁, vals₂', fstF₂, PairEnds.seq_stop hpe_body' (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩)⟩

/-- Lowering a constant-time checked function to Flat preserves leakage noninterference. -/
public theorem lowerFn_ct_sound
    (lctx₁ lctx₂ : Flat.LeakCtx 64) (env : Oracle → Core.Env)
    (fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace)
    (o₁ o₂ : Oracle) (f : Core.Fn) (flatFn : Flat.Fn) (own : FnLabels)
    (dataAddr : Nat) (free : Nat → Bool)
    (hsl : lctx₁.labels = lctx₂.labels)
    (henv : env o₁ = env o₂)
    (hagree : OraclesAgree lctx₁.labels o₁ o₂)
    (lowered : lowerFn .w64 f = .ok flatFn)
    (ctPrem : CtPremises lctx₁.labels env fnLeak f own)
    (ctLow : ctLowerFnOk lctx₁.labels f own = true)
    (prem₁ : Lower.Premises .w64 ⟨.w64, env o₁, o₁⟩ lctx₁.ctx f flatFn dataAddr free)
    (prem₂ : Lower.Premises .w64 ⟨.w64, env o₂, o₂⟩ lctx₂.ctx f flatFn dataAddr free)
    (fcallees : FlatCalleesLeak lctx₁ lctx₂ f.body)
    (inst : Nat → Bool)
    {conv : Convention}
    (convOk : Convention.ofSig .w64 f.sig = .ok conv)
    {args₁ args₂ : List Val} {w₁ w₂ : World}
    {words₁ words₂ : List Nat} {mem₁ mem₂ : Memory}
    {r₁ r₂ : Core.CallResult} {fuel₁ fuel₂ : Nat} {tr₁ tr₂ : Flat.LeakTrace}
    (pub : PublicAgree (own.at inst).params args₁ args₂)
    (trace : publicTrace lctx₁.labels w₁ = publicTrace lctx₁.labels w₂)
    (shape : ShapeAgree (own.at inst).slices args₁ args₂)
    (fit₁ : TypeSound.Each TypeSound.PassedFits f.sig.params args₁)
    (fit₂ : TypeSound.Each TypeSound.PassedFits f.sig.params args₂)
    (small₁ : ∀ w ∈ words₁, w < 2 ^ 64)
    (small₂ : ∀ w ∈ words₂, w < 2 ^ 64)
    (view₁ : (Lower.callView .w64 f.sig conv args₁ words₁ mem₁).represents = true)
    (view₂ : (Lower.callView .w64 f.sig conv args₂ words₂ mem₂).represents = true)
    (sameSpans :
      (Lower.callView .w64 f.sig conv args₁ words₁ mem₁).spans =
        (Lower.callView .w64 f.sig conv args₂ words₂ mem₂).spans)
    (freeOk₁ : ∀ a, free a = true → (mem₁.regions.any fun r => r.contains a) = false)
    (freeOk₂ : ∀ a, free a = true → (mem₂.regions.any fun r => r.contains a) = false)
    (m₁ : f.meaning ⟨.w64, env o₁, o₁⟩ args₁ w₁ = some r₁)
    (m₂ : f.meaning ⟨.w64, env o₂, o₂⟩ args₂ w₂ = some r₂)
    (lk₁ : Flat.Fn.leak lctx₁ flatFn fuel₁ dataAddr w₁ (words₁.map (BitVec.ofNat 64)) mem₁ = some tr₁)
    (lk₂ : Flat.Fn.leak lctx₂ flatFn fuel₂ dataAddr w₂ (words₂.map (BitVec.ofNat 64)) mem₂ = some tr₂) :
    tr₁ = tr₂ := by
  obtain ⟨hat_congr, hctAt, hlow_at⟩ := ct_inst_congr ctPrem ctLow inst
  rw [hat_congr] at pub shape
  obtain ⟨plen, ptlen, hslices, chkOut, hbody_chk⟩ := ctFnAt_unpack hctAt
  generalize (fun v => ((List.range own.vars).map inst).getD v false) = inst' at pub shape hbody_chk hlow_at
  have lowered' := lowered
  simp only [lowerFn, convOk, bind, Except.bind, pure, Except.pure] at lowered'
  split at lowered'; · cases lowered'
  rename_i flatBody alloc runOk; simp only [Except.ok.injEq, StateT.run] at lowered' runOk
  obtain ⟨params, a₁, paramsOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨⟨dc, dest, src⟩, a₂, tempOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨bodyCode, a₃, bodyOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨ret, a₄, retOk, runOk⟩ := M.bind_ok.1 runOk; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 runOk
  simp only [Fn.meaning] at m₁ m₂
  (split at m₁ <;> try (cases m₁; done)); rename_i en₁ hen₁
  (split at m₁ <;> try (cases m₁; done)); rename_i out₁ evalBody₁
  (split at m₁ <;> try (cases m₁; done)); rename_i result₁ finals₁ sigResult₁ finalsOk₁
  cases m₁
  (split at m₂ <;> try (cases m₂; done)); rename_i en₂ hen₂
  (split at m₂ <;> try (cases m₂; done)); rename_i out₂ evalBody₂
  (split at m₂ <;> try (cases m₂; done)); rename_i result₂ finals₂ sigResult₂ finalsOk₂
  cases m₂
  let e₁ : Lower.Sim.Entry .w64 :=
    ⟨⟨.w64, env o₁, o₁⟩, lctx₁.ctx, f, flatFn, dataAddr, free, conv, args₁, w₁, words₁, mem₁⟩
  let e₂ : Lower.Sim.Entry .w64 :=
    ⟨⟨.w64, env o₂, o₂⟩, lctx₂.ctx, f, flatFn, dataAddr, free, conv, args₂, w₂, words₂, mem₂⟩
  have ok₁ : e₁.Ok :=
    { coreWidth := prem₁.sameWidth, conv := convOk, small := small₁, represents := view₁,
      free := freeOk₁, block := prem₁.placed.2.1, blockEnd := prem₁.placed.2.2 }
  have ok₂ : e₂.Ok :=
    { coreWidth := prem₂.sameWidth, conv := convOk, small := small₂, represents := view₂,
      free := freeOk₂, block := prem₂.placed.2.1, blockEnd := prem₂.placed.2.2 }
  have g₁ := grows_lowerParams .w64 f.body _ _ _ _ _ _ _ paramsOk
  have g₂ := grows_tempFor .w64 f.sig.result _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ bodyOk
  have g₄ := grows_emitReturn _ src _ _ _ retOk
  have fitsAt₁ : ∀ a, Alloc.Grows a a₄ → a.dataMax ≤ e₁.run.dataBytes := fun a g => by
    show _ ≤ flatFn.dataBytes
    have align := (g₁.trans (g₂.trans (g₃.trans g₄))).align; simp only at align
    exact lowered' ▸ Nat.le_trans g.size (Layout.roundUp_ge _ _ (by omega))
  have fitsAt₂ : ∀ a, Alloc.Grows a a₄ → a.dataMax ≤ e₂.run.dataBytes := fun a g => by
    show _ ≤ flatFn.dataBytes
    have align := (g₁.trans (g₂.trans (g₃.trans g₄))).align; simp only at align
    exact lowered' ▸ Nat.le_trans g.size (Layout.roundUp_ge _ _ (by omega))
  have hspans_len : e₁.args.spans.length = e₂.args.spans.length :=
    argsView_spans_length .w64 mem₁ mem₂ conv.params f.sig.params args₁ args₂ _ _ ok₁.parts.2.1 ok₂.parts.2.1
  have hargs_spans : e₁.args.spans = e₂.args.spans := by
    have hv : e₁.view.spans = e₂.view.spans := sameSpans
    rw [ok₁.parts.2.2.2.2, ok₂.parts.2.2.2.2] at hv
    exact List.append_inj_left hv hspans_len
  have hhidden : e₁.run.hidden = e₂.run.hidden :=
    fn_hidden_eq e₁ e₂ hspans_len sameSpans ok₁.parts.2.2.2.2 ok₂.parts.2.2.2.2 rfl rfl rfl
  have htargets : e₁.run.targets = e₂.run.targets := by
    simp only [Lower.Sim.Entry.run, hargs_spans]
    congr 1
    exact targetCells_eq_of_shapeAgree f.sig.params args₁ args₂ e₂.args.spans fit₁ fit₂
      (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) shape)
  obtain ⟨paramTys₁, paramW₁, fstP₁, reachP₁, invP₁⟩ :=
    ok₁.paramsInv hen₁ paramsOk (fitsAt₁ _ (g₂.trans (g₃.trans g₄)))
  obtain ⟨paramTys₂, paramW₂, fstP₂, reachP₂, invP₂⟩ :=
    ok₂.paramsInv hen₂ paramsOk (fitsAt₂ _ (g₂.trans (g₃.trans g₄)))
  have hpe_params :=
    lowerParams_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂) f.body dataAddr
      f.sig.params conv.params _ _ { nextSlot := conv.argWords } a₁ params e₁.start e₂.start
      fstP₁ fstP₂ paramsOk rfl rfl reachP₁ reachP₂
  obtain ⟨home, shapeT, srcIs⟩ := tempFor_shape tempOk
  obtain ⟨fstQ₁, reachQ₁, freshQ₁, temp₁⟩ :=
    letHome invP₁ (nv := ⟨f.sig.result, home, true⟩) shapeT (fitsAt₁ _ (g₃.trans g₄))
  obtain ⟨fstQ₂, reachQ₂, freshQ₂, temp₂⟩ :=
    letHome invP₂ (nv := ⟨f.sig.result, home, true⟩) shapeT (fitsAt₂ _ (g₃.trans g₄))
  have hpe_temp : PairReaches lctx₁ lctx₂ dc fstP₁ fstP₂ fstQ₁ fstQ₂ := by
    have hlf : stmtLeakFree dc = true := by cases shapeT <;> simp [stmtLeakFree]
    exact PairReaches.of_leakFree hlf reachQ₁ reachQ₂
  let ctx : Check.Ctx :=
    { width := .w64, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
      inLoop := false, callable := callSites f.body }
  obtain ⟨tyB, typed, tyIs⟩ :
      ∃ tyB, Check.typeOf ctx f.body = .ok tyB ∧ ∀ t, tyB = some t → t = f.sig.result := by
    have h := prem₁.checked.1; simp only [Check.fn, convOk] at h; split at h <;> try cases h
    · exact ⟨_, ‹_›, by simp⟩
    · (split at h <;> try cases h); exact ⟨_, ‹_›, fun _ h' => by cases h'; exact beq_iff_eq.1 ‹_›⟩
  obtain ⟨borrowed, borrowOk⟩ : ∃ r, Borrow.borrowExp ctx [] [] f.body = .ok r := by
    have h := ctPrem.borrowed; unfold Borrow.fn at h; dsimp only at h; repeat' split at h
    all_goals
      first
      | exact ⟨_, (Borrow.borrowExp_inLoop ctx false [] [] [] f.body).symm.trans ‹_›⟩
      | simp only [bind, Except.bind, reduceCtorEq] at h
  let low : Lowered :=
    ⟨{ width := .w64, vars := params.vars.reverse, inLoop := false, resultTy := f.sig.result,
       result := conv.result, hiddenSlot := 0 }, dest, a₂, a₃, bodyCode⟩
  have hmemEq : ∀ a o, dest = .mem a o → fstQ₁.frame.slots a = fstQ₂.frame.slots a ∧ a < a₂.nextSlot := by
    intro addr off hdest
    obtain ⟨off', a_off, _, ht', hdc, rfl⟩ := tempFor_mem_spec tempOk hdest
    have hlt : addr < a₂.nextSlot := by obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 ht'; exact Nat.lt_succ_self _
    have rQ₁ := reachQ₁; have rQ₂ := reachQ₂
    rw [hdc] at rQ₁ rQ₂
    rw [reaches_frameAddr_inv rQ₁, reaches_frameAddr_inv rQ₂]
    exact ⟨by simp [Frame.set_slots, hpe_params.2.1, hpe_params.2.2], hlt⟩
  obtain ⟨fst₂₁, fst₂₂, reachI₁, reachI₂, freshI₁, freshI₂, hpe_init, hd_start, d₁, d₂⟩ :=
    entry_init_dest (e₁ := e₁) (e₂ := e₂) (lctx₁ := lctx₁) (lctx₂ := lctx₂) (low := low)
      srcIs (fun n hn => temp₁.slotsAbove n hn) temp₁.dest temp₂.dest hmemEq
  have fnPrem (o : Oracle) (fctx : Flat.Ctx 64)
      (prem : Lower.Premises .w64 ⟨.w64, env o, o⟩ fctx f flatFn dataAddr free)
      (vals : List Val) (words : List Nat) (mem : Memory)
      (hv : (Lower.callView .w64 f.sig conv vals words mem).represents = true) :
      Borrow.NoAlias.Premises ⟨.w64, env o, o⟩ (callSites f.body) f vals :=
    ⟨prem.sameWidth ▸ prem.checked.1, prem.sameWidth ▸ prem.checked.2, callView_refFree hv, prem.calleesRefFree⟩
  let st₁₀ : Core.State := { cells := en₁.params.reverse ++ en₁.targets.reverse, world := w₁, steps := 0 }
  let st₂₀ : Core.State := { cells := en₂.params.reverse ++ en₂.targets.reverse, world := w₂, steps := 0 }
  have mkAgrees (paramTys : List.map (fun x => x.ty) params.vars = f.sig.params)
      (paramW : ∀ (v : Var), v ∈ params.vars → v.writable = false) : Lower.Sim.Agrees low.scope ctx :=
    ⟨rfl, by simp [low, ctx, List.map_reverse, Function.comp_def, paramTys], rfl, rfl,
      (Lower.Sim.ofSig_parts convOk).2, by
      simp only [low, ctx, List.map_map, Function.comp_def]
      rw [← paramTys, List.map_reverse, List.map_reverse, List.map_map]; congr 1
      exact List.map_congr_left fun v h => by simp [paramW v h]⟩
  have before₁ : Before e₁.run low ⟨ctx, tyB, [], []⟩ f.body st₁₀ fst₂₁ :=
    { lowered := bodyOk, fits := fitsAt₁ _ g₄,
      workFits := by show _ ≤ flatFn.work; rw [← lowered']; exact g₄.work,
      typed, borrowed := ⟨_, borrowOk⟩, agrees := mkAgrees paramTys₁ paramW₁,
      callees := ⟨prem₁.callees, prem₁.externs, prem₁.syscalls, prem₁.sameOracle⟩,
      inv := ((freshQ₁.trans freshI₁).inv invP₁).realloc (invP₁.allocated.grow g₂),
      sound := fun visit mem => by
        have fnMem : visit ∈ Borrow.NoAlias.fnVisits ⟨.w64, env o₁, o₁⟩ f args₁ w₁ := by
          unfold Borrow.NoAlias.fnVisits; rw [hen₁]; exact mem
        have hst := Borrow.NoAlias.statement ⟨.w64, env o₁, o₁⟩ _ f args₁ w₁
          (fnPrem o₁ lctx₁.ctx prem₁ args₁ words₁ mem₁ view₁) visit fnMem
        exact ⟨by simpa [prem₁.sameWidth] using hst,
          Borrow.NoAlias.valueNoEscape ⟨.w64, env o₁, o₁⟩ _ f args₁ w₁
            (fnPrem o₁ lctx₁.ctx prem₁ args₁ words₁ mem₁ view₁) visit fnMem⟩,
      dest := fun t ht => by rw [tyIs t ht]; exact d₁ }
  have before₂ : Before e₂.run low ⟨ctx, tyB, [], []⟩ f.body st₂₀ fst₂₂ :=
    { lowered := bodyOk, fits := fitsAt₂ _ g₄,
      workFits := by show _ ≤ flatFn.work; rw [← lowered']; exact g₄.work,
      typed, borrowed := ⟨_, borrowOk⟩, agrees := mkAgrees paramTys₂ paramW₂,
      callees := ⟨prem₂.callees, prem₂.externs, prem₂.syscalls, prem₂.sameOracle⟩,
      inv := ((freshQ₂.trans freshI₂).inv invP₂).realloc (invP₂.allocated.grow g₂),
      sound := fun visit mem => by
        have fnMem : visit ∈ Borrow.NoAlias.fnVisits ⟨.w64, env o₂, o₂⟩ f args₂ w₂ := by
          unfold Borrow.NoAlias.fnVisits; rw [hen₂]; exact mem
        have hst := Borrow.NoAlias.statement ⟨.w64, env o₂, o₂⟩ _ f args₂ w₂
          (fnPrem o₂ lctx₂.ctx prem₂ args₂ words₂ mem₂ view₂) visit fnMem
        exact ⟨by simpa [prem₂.sameWidth] using hst,
          Borrow.NoAlias.valueNoEscape ⟨.w64, env o₂, o₂⟩ _ f args₂ w₂
            (fnPrem o₂ lctx₂.ctx prem₂ args₂ words₂ mem₂ view₂) visit fnMem⟩,
      dest := fun t ht => by rw [tyIs t ht]; exact d₂ }
  have free₁ : ∀ v ∈ args₁, Borrow.NoAlias.refFree v = true := fit₁.mem fun _ _ fits => fits.refFree
  have free₂ : ∀ v ∈ args₂, Borrow.NoAlias.refFree v = true := fit₂.mem fun _ _ fits => fits.refFree
  have srel := LabelSound.start_rel (by simp [FnLabels.at, ptlen]) pub
    (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) shape) free₁ free₂ hen₁ hen₂ trace
  have href_agree : RefAgree (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst'))) st₁₀ st₂₀ :=
    fun i c hc href => entryCells_ref_val_eq f.sig.params (own.paramTreesList.map (·.at inst'))
      args₁ args₂ en₁ en₂ (by simp [ptlen]) (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) shape) hen₁ hen₂ i c hc href
  have ct_start : CtInv e₁.run e₂.run lctx₁ lctx₂
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst'))) low.scope low.before
      st₁₀ st₂₀ fst₂₁ fst₂₂ :=
    { inv₁ := before₁.inv, inv₂ := before₂.inv, rel := srel, refAgree := href_agree,
      hsl, ctx₁ := rfl, ctx₂ := rfl,
      dataAddrEq := by
        rw [before₁.inv.dataAddr, before₂.inv.dataAddr]
        exact rfl
      hiddenEq := hhidden, targetsEq := htargets, freeEq := rfl }
  have rctx : CtRunCtx e₁.run e₂.run lctx₁ lctx₂ env o₁ o₂ f.body :=
    { env₁ := rfl, env₂ := rfl, envOk := ctPrem.envOk,
      ext := LabelSound.externs_noninterfere .w64 lctx₁.labels,
      agree := hagree, fcallees,
      calls := fun sym sg m own' inst'' hown => ctPrem.callees sym sg m own' hown inst'' }
  have fnTyped₁ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₁, o₁⟩ f.body st₁₀,
      TypeSound.Typed ⟨.w64, env o₁, o₁⟩ x := by
    simpa only [Borrow.NoAlias.fnVisits, hen₁] using
      TypeSound.fn_typed (ctx := ⟨.w64, env o₁, o₁⟩)
        ⟨ctPrem.checked, ctPrem.borrowed, fun sym sig m => ctPrem.fits sym sig m o₁,
          fun sym _ => ctPrem.envOk.refFree sym o₁⟩ (world := w₁) fit₁
  have fnTyped₂ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₂, o₂⟩ f.body st₂₀,
      TypeSound.Typed ⟨.w64, env o₂, o₂⟩ x := by
    simpa only [Borrow.NoAlias.fnVisits, hen₂] using
      TypeSound.fn_typed (ctx := ⟨.w64, env o₂, o₂⟩)
        ⟨ctPrem.checked, ctPrem.borrowed, fun sym sig m => ctPrem.fits sym sig m o₂,
          fun sym _ => ctPrem.envOk.refFree sym o₂⟩ (world := w₂) fit₂
  obtain ⟨fB₁, fin₁⟩ := expSim_w64 f.body e₁.run _ _ _ fst₂₁ out₁ before₁ evalBody₁
  obtain ⟨fB₂, fin₂⟩ := expSim_w64 f.body e₂.run _ _ _ fst₂₂ out₂ before₂ evalBody₂
  have hpe_body :=
    lowerExp_leak_pairEnds f.body ct_start rctx before₁ before₂ evalBody₁ evalBody₂
      fnTyped₁ fnTyped₂ hbody_chk hlow_at (fun _ _ => hd_start) fin₁ fin₂
  have hpe_body_ret := fn_body_ret_pairEnds (finals₁ := finals₁) (finals₂ := finals₂)
    ctPrem hagree convOk g₃ g₄ fitsAt₁ fitsAt₂ hhidden htargets (by rintro rfl; cases shapeT; assumption) srcIs retOk tyIs
    sigResult₁ sigResult₂ d₁ d₂ hd_start ct_start srel evalBody₁ evalBody₂ fnTyped₁ fnTyped₂
    hbody_chk fin₁ fin₂ hpe_body
  obtain ⟨vals₁', fstF₁, vals₂', fstF₂, hpe_end⟩ := hpe_body_ret
  have hpe_fn : PairEnds lctx₁ lctx₂ flatFn.body e₁.start e₂.start (.ret vals₁' fstF₁) (.ret vals₂' fstF₂) := by
    rw [← lowered']
    exact PairEnds.seqs_cons hpe_params.1 (PairEnds.seqs_cons hpe_temp
      (PairEnds.seqs_cons (show PairReaches lctx₁ lctx₂ _ fstQ₁ fstQ₂ fst₂₁ fst₂₂ from hpe_init) hpe_end))
  have hparams₁ : (words₁.map (BitVec.ofNat 64)).length = flatFn.params := by
    rw [List.length_map, ok₁.parts.1, ← lowered']
  have hparams₂ : (words₂.map (BitVec.ofNat 64)).length = flatFn.params := by
    rw [List.length_map, ok₂.parts.1, ← lowered']
  have hlk₁' := leakTrace_of_fnLeak hparams₁
    (enterFrame_of_free mem₁ dataAddr flatFn.dataBytes fun a lo hi => freeOk₁ a (prem₁.placed.2.1 a lo hi)) lk₁
  have hlk₂' := leakTrace_of_fnLeak hparams₂
    (enterFrame_of_free mem₂ dataAddr flatFn.dataBytes fun a lo hi => freeOk₂ a (prem₂.placed.2.1 a lo hi)) lk₂
  exact leakTrace_eq_of_pairEnds hpe_fn hlk₁' hlk₂'

end Millipede.LowerCt
