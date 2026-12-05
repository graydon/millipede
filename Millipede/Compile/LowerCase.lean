module

public import Millipede.Compile.LowerLet

@[expose] public section

/-!
# The memory refinement of enum `case`

A `case s sp eP eQ`, one step of a match on a derived enum, is lowered to a tag test. The code
loads the scrutinee's tag byte and compares it with `sp.tag`. On a hit it copies the payload to the
arm's variable, and otherwise it builds the rest and runs the other arm. The rest is the other
payload, a renumbered smaller sum or the whole value, as `RestMode` selects, and `Split.Lawful`
relates its bytes to `sp.split`.

A slot-resident scrutinee is taken apart in its frame slots. Its tag is the low byte of its first
word, the payload and a `payload` rest are in the words after it, and a `whole` rest is its words.
The tag test needs no bound on the number of variants, because `Split.Lawful` states what the tag
byte means. `Exp.memOk` still bounds the variants by 256, because the lowering writes one tag byte.

See doc/design/compiler.md.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

section
variable {run : RunSetting}

theorem rd_headD {h : Heap} {A S : Nat} (hS : 1 ≤ S) : (rd h A S).headD 0 = h (UInt64.ofNat A) := by
  cases S with
  | zero => omega
  | succ S => rfl

theorem rd_head? {h : Heap} {A S : Nat} (hS : 1 ≤ S) : (rd h A S).head? = some (h (UInt64.ofNat A)) := by
  cases S with
  | zero => omega
  | succ S => rfl

/-- The code of a renumbered rest builds bytes satisfying `RestOk` at `n'` and changes nothing
below `bp + n'`. -/
theorem restCode_runs (tag ls po n' po' m qsize S bp : Nat) {f : Frame} {h : Heap}
    (hf : f BP = UInt64.ofNat bp) (hS : 1 ≤ S) (hls : ls + S ≤ n')
    (hb : bp + n' + qsize ≤ UInt64.size)
    (hmode : 1 ≤ po' ∧ po' + m ≤ qsize ∧ po + m ≤ S)
    (hbL : bl.Covers bp (bp + n' + qsize)) :
    ∃ f' h', f' BP = f BP ∧ Runs run bl (restCode tag ls po n' po' m) f h f' h' ∧
      (∀ y, y < UInt64.size → y < bp + n' ∨ bp + n' + qsize ≤ y →
        h' (UInt64.ofNat y) = h (UInt64.ofNat y)) ∧
      RestOk (.retag po' m) tag po qsize (rd h (bp + ls) S) (rd h' (bp + n') qsize) := by
  obtain ⟨h1, h2, h3⟩ := hmode
  let b := h (UInt64.ofNat (bp + ls))
  let v : UInt64 := b.toUInt64 - (if UInt64.ofNat tag < b.toUInt64 then 1 else 0)
  let f₁ := f.set RT (h.load .w8 ((Operand.slot BP).eval f + UInt64.ofNat ls))
  have hf₁ : f₁ BP = UInt64.ofNat bp := by
    simp only [f₁]; rw [Frame.set_ne _ _ (by decide)]; exact hf
  have hRT : f₁ RT = b.toUInt64 := by
    simp only [f₁, Frame.set, ↓reduceIte, eval_slot, hf, ofNat_add_ofNat, Heap.load, b]
  let f₂ := f₁.set RX (BinOp.ult.eval ((Operand.imm (UInt64.ofNat tag)).eval f₁)
    ((Operand.slot RT).eval f₁))
  let f₃ := f₂.set RT (BinOp.sub.eval ((Operand.slot RT).eval f₂) ((Operand.slot RX).eval f₂))
  have hf₃ : f₃ BP = UInt64.ofNat bp := by
    simp only [f₃, f₂]; rw [Frame.set_ne _ _ (by decide), Frame.set_ne _ _ (by decide)]; exact hf₁
  have hv : f₃ RT = v := by
    simp only [f₃, f₂, Frame.set_same, eval_slot, eval_imm, BinOp.eval, v]
    rw [Frame.set_ne _ _ (by decide)]; simp only [hRT]
  let h₄ := h.store .w8 ((Operand.slot BP).eval f₃ + UInt64.ofNat n') ((Operand.slot RT).eval f₃)
  have hh₄ : h₄ = h.store8 (UInt64.ofNat (bp + n')) v.toUInt8 := by
    simp only [h₄, eval_slot, hf₃, hv, ofNat_add_ofNat, Heap.store]
  obtain ⟨f₅, hf₅, hr₅⟩ := payload_copy (run := run) (ls := ls) (po := po) (sz := m)
    (S := S) (n' := n' + po') (h := h₄) hf₃ h3 (by omega) (by omega)
    (hbL.mono (Nat.le_refl _) (by omega))
  have hr : Runs run bl (restCode tag ls po n' po' m) f h f₅
      (wr h₄ (bp + (n' + po')) (rd h₄ (bp + ls + po) m)) :=
    Runs.seq (Runs.load .w8 RT (.slot BP) (UInt64.ofNat ls) f h
      (acc_off (b := 1) (hbL.mono (by omega) (by omega)) (by omega) hf)) (Runs.seq (Runs.bin _ _ _ _ _ _)
      (Runs.seq (Runs.bin _ _ _ _ _ _) (Runs.seq (Runs.store .w8 (.slot BP) (UInt64.ofNat n')
        (.slot RT) f₃ h (acc_off (b := 1) (hbL.mono (by omega) (by omega)) (by omega) hf₃)) hr₅)))
  have h₄lo : ∀ y, y < UInt64.size → y ≠ bp + n' → h₄ (UInt64.ofNat y) = h (UInt64.ofNat y) := by
    intro y hy hne
    rw [hh₄]; simp only [Heap.store8]
    rw [ite_eq_right (ofNat_ne hy (by omega) hne)]
  have hrd₄ : rd h₄ (bp + ls + po) m = rd h (bp + ls + po) m :=
    rd_congr fun i hi => h₄lo _ (by omega) (by omega)
  refine ⟨f₅, _, hf₅.trans (hf₃.trans hf.symm), hr, fun y hy hy' => ?_, ?_⟩
  · rw [wr_out (by simp; omega) hy (by simp; omega)]
    exact h₄lo y hy (by omega)
  · simp only [RestOk]
    refine ⟨?_, ?_⟩
    · rw [rd_head? (by omega), wr_out (by simp; omega) (by omega) (by simp; omega), hh₄,
        rd_headD hS]
      simp [Heap.store8, v, b]
    · rw [← rd_slice _ (bp + n') qsize _ _ h2, ← rd_slice _ (bp + ls) S _ _ h3, ← Nat.add_assoc]
      have := rd_wr h₄ (bp + (n' + po')) (rd h₄ (bp + ls + po) m) (by simp; omega)
      rw [rd_length] at this
      rw [← Nat.add_assoc] at this
      rw [this, hrd₄]

/-- One arm of a `case`, which is a prelude that builds the arm's variable at `n' ≥ n` followed by
the arm. -/
theorem case_arm {varTypes : List Ty} {a u : Ty} (eA : Exp fnSigs (a :: varTypes) u) (ihA : MSoundAt run eA cs)
    {e₀ : Exp fnSigs varTypes u} {pre : Stmt} {tm : Tl} {n' d : Nat} {env : Env varTypes} {x : a.carrier} {f₀ : Frame}
    {h₀ : Heap}
    {k : List Kont} {f₁ f₂ : Frame} {h₁ h₂ : Heap} {w : World} {c : Nat} {shape : FrameShape}
    (H : MHyp run bl e₀ tm shape d env f₀ h₀ w cs) (A : ArmOk e₀ eA tm shape.writable)
    (hnn : shape.frameBytes ≤ n')
    (hroom : n' + (a.size + eA.ownData) ≤ bl.cur.size)
    (hf₁ : f₁ BP = UInt64.ofNat shape.frameBase)
    (hr : Runs run bl pre f₁ h₁ f₂ h₂) (hf₂ : f₂ BP = f₁ BP)
    (hm : ∀ y, y < UInt64.size → y < shape.frameBase + n' ∨ shape.frameBase + n' + a.size ≤ y →
      h₂ (UInt64.ofNat y) = h₁ (UInt64.ofNat y))
    (hx : Data.reprBytes x (rd h₂ (shape.frameBase + n') a.size))
    (henv : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo)
    (hfe : FEnvRel f₁ env shape.locations shape.slotInfo)
    (hs : eA.safeArgs run.oracle cs.sems (.cons x env) w) :
    MSimAt run bl ⟨.seq pre (lowerM eA tm.up ⟨.own n' :: shape.locations, n' + a.size, d⟩ cs.targets), k, f₁, h₁, w, c, Blocks.any⟩ k
      (TQ tm shape.frameBase d shape.locations shape.slotInfo u) (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable) (eA.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons x env) w) (SProt shape.locations shape.writable) :=
  have hbase := H.base
  MSimAt.runs H.notHalted hr hf₂ (fun y hy hl => hm y (hl.lt64 H.sep) (by unfold Prot at hy; omega))
    (arm_step eA ihA H A x hnn (by omega) (hf₂.trans hf₁)
      (henv.above H.layout fun y hl hy => hm y (hl.lt64 H.sep) (by omega)) (hfe.keep hr.keep) hx hs)

theorem conf_case {varTypes : List Ty} {t p q u : Ty} {s : Atom varTypes t} {sp : Split t p q}
    {eP : Exp fnSigs (p :: varTypes) u} {eQ : Exp fnSigs (q :: varTypes) u} {tm : Tl}
    (h : (Exp.case s sp eP eQ).Conf tm = true) : eP.Conf tm.up = true ∧ eQ.Conf tm.up = true := by
  cases tm with
  | none => exact ⟨eP.conf_none, eQ.conf_none⟩
  | whole _ | split _ _ => simpa [Exp.Conf] using h
  | word k => simpa [Exp.Conf] using h

section
variable {varTypes : List Ty} {t p q u : Ty} {s : Atom varTypes t} {sp : Split t p q} {eP : Exp fnSigs (p :: varTypes) u}
  {eQ : Exp fnSigs (q :: varTypes) u} {tm : Tl} {W : List Bool} {locs : List Loc} {S : List SI} {n d bp : Nat}
  {env : Env varTypes} {f : Frame} {h : Heap} {w : World}

theorem MHyp.caseP {shape : FrameShape} (H : MHyp run bl (.case s sp eP eQ) tm shape d env f h w cs) :
    ArmOk (.case s sp eP eQ) eP tm shape.writable :=
  { conf := (conf_case H.conf).1, restr := H.restr.1, lawful := H.lawful.2.1, frozen := H.frozen.1,
    avoids := fun _ _ h => h.2.1 }

theorem MHyp.caseQ {shape : FrameShape} (H : MHyp run bl (.case s sp eP eQ) tm shape d env f h w cs) :
    ArmOk (.case s sp eP eQ) eQ tm shape.writable :=
  { conf := (conf_case H.conf).2, restr := H.restr.2, lawful := H.lawful.2.2, frozen := H.frozen.2,
    avoids := fun _ _ h => h.2.2 }

end

/-- A `case` on a slot-resident scrutinee in the slots from `K`. The tag is the low byte of its
first word, the tested payload is in the words after it, and the rest is either the other payload,
also after the tag's word, or the scrutinee's own words. -/
theorem case_slot {varTypes : List Ty} {t p q u : Ty} (s : Atom varTypes t) (sp : Split t p q)
    (eP : Exp fnSigs (p :: varTypes) u) (eQ : Exp fnSigs (q :: varTypes) u) (ihP : MSoundAt run eP cs)
    (ihQ : MSoundAt run eQ cs)
    {tm : Tl} {d : Nat} {env : Env varTypes}
    {kk : List Kont} {f : Frame} {h : Heap} {w : World} {c K : Nat} {shape : FrameShape}
    (H : MHyp run bl (.case s sp eP eQ) tm shape d env f h w cs)
    (hso : s.slotOf shape.locations = some K) :
    MSimAt run bl ⟨lowerM (fnSigs := fnSigs) (.case s sp eP eQ) tm (shape.code d) cs.targets, kk, f, h, w, c, Blocks.any⟩ kk (TQ tm shape.frameBase d shape.locations shape.slotInfo u)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable) ((Exp.case s sp eP eQ).exec run.oracle cs.sems run.costModel cs.costs tm.hb env w) (SProt shape.locations shape.writable) := by
  obtain ⟨m, rfl, hna, hnw, B, hB, hBl, hwB, hts, hFRK, hran, hr₁, hRT⟩ :=
    slot_scrut (run := run) (h := h) H.sl hso
  simp only [lowerM, hso]
  have hb := H.size; have hbL := H.room; have hbase := H.base; have hab := H.live; have hs := H.safe
  simp only [Exp.ownData] at hb hbL; simp only [Exp.safeArgs, Exp.safe] at hs
  obtain ⟨hLp, hLs, hLm, hLx⟩ := H.lawful.1
  have hmP := Nat.le_max_left (p.size + eP.ownData) (q.size + eQ.ownData)
  have hmQ := Nat.le_max_right (p.size + eP.ownData) (q.size + eQ.ownData)
  have hok : sp.slotOk = true := by
    simp only [Exp.noAddr, Atom.isVar, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_self_eq_true] at hna
    simpa using hna.1.1
  have hx := hLx _ _ hB
  let f₁ := f.set RT (f K &&& 0xFF)
  let f₂ := f₁.set RX (BinOp.eq.eval ((Operand.slot RT).eval f₁)
    ((Operand.imm (UInt64.ofNat sp.tag)).eval f₁))
  have hr₂ : Runs run bl (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))) f₁ h f₂ h :=
    Runs.bin _ _ _ _ _ _
  have hf₂ : f₂ BP = UInt64.ofNat shape.frameBase := by
    simp only [f₂, f₁]; rw [Frame.set_ne _ _ (by decide), Frame.set_ne _ _ (by decide)]
    exact H.bpOk
  have hfe₂ := (H.sl.rel.keep hr₁.keep).keep hr₂.keep
  have hf₁ : f₁ BP = UInt64.ofNat shape.frameBase := by
    simp only [f₁]; rw [Frame.set_ne _ _ (by decide)]; exact H.bpOk
  have hRX : (Operand.slot RX).eval f₂ =
      if (B.headD 0).toUInt64 = UInt64.ofNat sp.tag then 1 else 0 := by
    simp only [f₂, eval_slot, Frame.set_same, eval_imm, BinOp.eval, show f₁ RT = _ from hRT]
  have hw₂ : ∀ (p : Ty) (v : p.carrier) (j : Nat), K ≤ j → (p.slotTy = true → WordsRel p v f j) →
      p.slotTy = true → WordsRel p v f₂ j := fun p v j hj hw hts =>
    (hw hts).congr fun x hx _ => by
      simp only [f₂, f₁]
      rw [Frame.set_ne _ _ (by simp only [FR, RX] at hFRK ⊢; omega),
        Frame.set_ne _ _ (by simp only [FR, RT] at hFRK ⊢; omega)]
  simp only [Split.slotOk, Ty.wordPay, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨-, hpP⟩, h8P⟩, hmode⟩ := hok
  cases hsv : sp.split ((Atom.var m).denote env) with
  | inl x =>
    obtain ⟨htag, hpx⟩ := hx.1 x hsv
    obtain ⟨hv0, hw, hn⟩ := slot_payload hts hBl hwB hpP hLp h8P hpx
    have hA := arm_slot (run := run) (k := kk) (c := c + (Tick.match_ (width t)).cost run.costModel)
      (sz := t.size) (src := K + 1)
      (cnt := (Atom.var m).slotNw shape.locations - 1) eP ihP H H.caseP x
      (hpP.imp_right And.left) (by omega) (by simp only [Atom.slotNw, hnw]; omega) (by omega)
      hf₂ H.envRel hfe₂ hv0 (hw₂ _ _ _ (by omega) hw) (by omega) (hs.1 x hsv)
    exact (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted hr₁ (hf₁.trans H.bpOk.symm) (fun _ _ _ => rfl)
      (MSimAt.runs H.notHalted hr₂ (hf₂.trans hf₁.symm) (fun _ _ _ => rfl) (MSimAt.ite_t H.notHalted
        (by rw [hRX, ite_eq_left_of_eq_true _ _ (eq_true htag)]; decide) hA)))).of_eq
      (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tick.cost, Tl.hb_up])
  | inr y =>
    obtain ⟨htag, hqy⟩ := hx.2 y hsv
    -- the rest: the other payload after the tag's word, or the scrutinee's own words
    obtain ⟨hpay, hsrc, hmin, hv0, hw, hqs⟩ : (q.size = 0 ∨ q.slotTy = true) ∧
        K + sp.restOff + q.slotN ≤ FR + slotsIn shape.locations ∧
        min q.slotN ((Atom.var m).slotNw shape.locations - sp.restOff) = q.slotN ∧
        (q.size = 0 → Data.reprBytes y []) ∧
        (q.slotTy = true → WordsRel q y f (K + sp.restOff)) ∧ q.size ≤ t.size := by
      unfold Split.restOff
      cases hmd : sp.mode with
      | payload =>
        simp only [hmd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmode hLm; rw [hmd] at hqy
        obtain ⟨hv0, hw, hn⟩ := slot_payload hts hBl hwB hmode.1 hLm hmode.2
          (hqy _ (slice_length_of_le (by omega)) rfl)
        simp only [reduceCtorEq, ↓reduceIte, Atom.slotNw, hnw]
        exact ⟨hmode.1.imp_right And.left, by omega, by omega, hv0, hw, by omega⟩
      | whole =>
        simp only [hmd] at hmode hLm; rw [hmd] at hqy
        have hn : q.slotN = t.slotN := by unfold Ty.slotN; rw [hLm]
        simp only [↓reduceIte, Atom.slotNw, hnw, Nat.add_zero, Nat.sub_zero]
        exact ⟨Or.inr hmode, by omega, by omega, fun h0 => by omega,
          fun _ => ⟨B, hqy B (by rw [hBl, hLm]) rfl, by rw [hn]; exact hwB⟩, by omega⟩
      | retag => simp [hmd] at hmode
    have hA := arm_slot (run := run) (k := kk) (c := c + (Tick.match_ (width t)).cost run.costModel)
      (sz := t.size) (src := K + sp.restOff)
      (cnt := (Atom.var m).slotNw shape.locations - sp.restOff) eQ ihQ
      H H.caseQ y hpay hsrc hmin hqs hf₂ H.envRel hfe₂ hv0 (hw₂ _ _ _ (by omega) hw) (by omega) (hs.2 y hsv)
    exact (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted hr₁ (hf₁.trans H.bpOk.symm) (fun _ _ _ => rfl)
      (MSimAt.runs H.notHalted hr₂ (hf₂.trans hf₁.symm) (fun _ _ _ => rfl) (MSimAt.ite_e H.notHalted
        (by rw [hRX, ite_eq_right_of_eq_false _ _ (eq_false htag)]) hA)))).of_eq
      (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tick.cost, Tl.hb_up])

/-- The case of `case` on an enum, which tests the tag byte, then copies the payload or builds the
rest, and runs the arm. -/
theorem msound_case {varTypes : List Ty} {t p q u : Ty} (s : Atom varTypes t) (sp : Split t p q)
    (eP : Exp fnSigs (p :: varTypes) u) (eQ : Exp fnSigs (q :: varTypes) u) (ihP : MSoundAt run eP cs)
    (ihQ : MSoundAt run eQ cs) :
    MSoundAt run (.case s sp eP eQ) cs := by
  refine fun tm shape d env k f h w c bl H => ?_
  cases hso : s.slotOf shape.locations with
  | some K => exact case_slot s sp eP eQ ihP ihQ H hso
  | none =>
  simp only [lowerM, hso]
  have hb := H.size; have hbL := H.room; have hbase := H.base; have hab := H.live; have hs := H.safe
  simp only [Exp.ownData] at hb hbL; simp only [Exp.safeArgs, Exp.safe] at hs
  obtain ⟨hLp, hLs, hLm, hLx⟩ := H.lawful.1
  have hmP := Nat.le_max_left (p.size + eP.ownData) (q.size + eQ.ownData)
  have hmQ := Nat.le_max_right (p.size + eP.ownData) (q.size + eQ.ownData)
  obtain ⟨f₁, h₁, hf₁, hfk₁, hRT, hm₁, hls, hrep, hpre⟩ := scrut_load (run := run) s
    H.lay (by omega) H.bpOk H.envRel H.sl.rel (s.noHole fun i H' h' => (H.hole i H' h').1) H.base (by omega)
    (H.vs.atom s fun i h => by
      simp only [Exp.VSafe, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1)
    (fun m e => by subst e; unfold Loc.isSlot; simp only [Atom.slotOf] at hso; rw [hso]; rfl)
    hab H.sep H.notHalted hLs
  have hfe₂ : ∀ v, FEnvRel (f₁.set RX v) env shape.locations shape.slotInfo := fun v =>
    H.sl.rel.keep fun x hx => (Frame.set_keep f₁ v (by decide) x hx).trans (hfk₁ x hx)
  have henv₁ := H.envRel.above H.layout fun a hl ha => hm₁ a (hl.lt64 H.sep) (by omega)
  have hx := hLx _ _ hrep
  rw [rd_headD hLs] at hx
  have hRX : ∀ v : UInt64, (Operand.slot RX).eval (f₁.set RX (BinOp.eq.eval ((Operand.slot RT).eval f₁)
      ((Operand.imm v).eval f₁))) = if (h₁ (UInt64.ofNat (shape.frameBase + scrutLoc s shape.locations shape.frameBytes))).toUInt64 = v then 1 else 0 := by
    intro v; simp only [eval_slot, Frame.set_same, eval_imm, BinOp.eval, hRT]
  have hp : ∀ x, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable x →
      x < shape.frameBase + shape.frameBytes ∨ shape.frameBase + shape.frameBytes + t.size ≤ x :=
    fun x hx => by have := hx.1; omega
  have hf₂ : ∀ v, (f₁.set RX v) BP = UInt64.ofNat shape.frameBase := fun v =>
    (Frame.set_ne f₁ (x := RX) (y := BP) v (by decide)).trans hf₁
  have hf₂' := hf₂ (BinOp.eq.eval ((Operand.slot RT).eval f₁) ((Operand.imm (UInt64.ofNat sp.tag)).eval f₁))
  cases hsv : sp.split (s.denote env) with
  | inl x =>
    obtain ⟨htag, hpx⟩ := hx.1 x hsv
    have hA := arm_in (run := run) (k := k) (c := c + (Tick.match_ (width t)).cost run.costModel) eP ihP H H.caseP x
      hLp hls hf₂' henv₁ (hfe₂ _) (by rw [rd_slice _ _ _ _ _ hLp]; exact hpx) (by omega) (hs.1 x hsv)
    exact (MSimAt.tick H.notHalted (hpre hp (MSimAt.runs H.notHalted (Runs.bin _ _ _ _ _ _) (hf₂'.trans hf₁.symm)
      (fun _ _ _ => rfl) (MSimAt.ite_t H.notHalted (by rw [hRX, ite_eq_left_of_eq_true _ _ (eq_true htag)]; decide) hA)))).of_eq
      (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tick.cost, width, Ty.words, Tl.hb_up])
  | inr y =>
    obtain ⟨htag, hqy⟩ := hx.2 y hsv
    refine (MSimAt.tick H.notHalted (hpre hp (MSimAt.runs H.notHalted (Runs.bin _ _ _ _ _ _) (hf₂'.trans hf₁.symm)
      (fun _ _ _ => rfl) (MSimAt.ite_e (r := eQ.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons y env) w) H.notHalted
        (by rw [hRX, ite_eq_right_of_eq_false _ _ (eq_false htag)]) ?arm)))).of_eq ?_ ?_ ?_
    rotate_left
    iterate 3 (simp [Exp.exec, hsv, Tick.cost, width, Ty.words, Tl.hb_up])
    -- the rest: the other payload or the whole value is taken from the scrutinee's bytes, and a
    -- renumbered rest is built at `shape.frameBytes + t.size`
    cases hmd : sp.mode with
    | payload =>
      rw [hmd] at hLm hqy; simp only at hLm
      exact (arm_in (run := run) (k := k) (c := c + (Tick.match_ (width t)).cost run.costModel) eQ ihQ H H.caseQ y
        hLm hls hf₂' henv₁ (hfe₂ _) (by rw [rd_slice _ _ _ _ _ hLm]; exact hqy _ (slice_length_of_le (by rw [rd_length]; omega)) rfl)
        (by omega) (hs.2 y hsv))
    | whole =>
      rw [hmd] at hLm hqy; simp only at hLm
      exact (arm_in (run := run) (k := k) (c := c + (Tick.match_ (width t)).cost run.costModel) eQ ihQ H H.caseQ y
        (po := 0) (sz := t.size) (by omega) hls hf₂' henv₁ (hfe₂ _) (by rw [Nat.add_zero, hLm]; exact hqy _ (by rw [rd_length, hLm]) rfl)
        (by omega) (hs.2 y hsv))
    | retag po' m =>
      obtain ⟨f₃, h₃, hf₃, hr₃, hm₃, hok⟩ := restCode_runs (run := run)
        sp.tag (scrutLoc s shape.locations shape.frameBytes) (payloadOff t.data.shape) (shape.frameBytes + t.size) po' m q.size t.size shape.frameBase (h := h₁) hf₂'
        hLs (by omega) (by omega) (by rw [hmd] at hLm; simp only at hLm; omega)
        ((H.cov (m := shape.frameBytes + t.size + q.size) (by omega)).1.mono (Nat.le_refl _) (by omega))
      rw [hmd] at hqy
      exact (case_arm (k := k) (c := c + (Tick.match_ (width t)).cost run.costModel) eQ ihQ H H.caseQ
        (Nat.le_add_right shape.frameBytes t.size) (by omega) hf₂' hr₃ hf₃ hm₃ (hqy _ (rd_length _ _ _) hok) henv₁ (hfe₂ _) (hs.2 y hsv))

end

end Millipede.Flat
