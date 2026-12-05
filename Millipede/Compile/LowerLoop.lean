module

public import Millipede.Compile.LowerSlice
public import Millipede.Compile.LowerRestr

@[expose] public section

/-!
# The memory refinement of bounded loops

A lowered loop keeps its accumulator at the watermark `n`, where the continuation finds it as its
variable, and its counter in an 8-byte cell above it at `a = n + s.size`. At the start of each
iteration the counter is copied into the counter variable's cell at `a + 8`, so that a body that
writes that variable does not change the loop. The condition is evaluated into the byte at
`a + 16`, the body into `a + 17`, and the body's new accumulator is then copied to the accumulator.

Either loop variable may instead live in frame slots. A counter variable that the body does not
write is a frame slot that is the counter itself, so it needs no cell and no copy. An accumulator
of slot-resident type lives in frame slots, receives the initial atom's words directly, and is not
copied at the exit. A body that carries no variable and whose tails compute into slots runs into
the slots after the loop variables', from which `accNext` moves the value to the accumulator. A
condition whose tails compute into slots is likewise computed into a slot. `LoopG` is stated over
the locations of the loop variables and the condition's tail mode, so one proof covers every
combination.

The tick of an iteration is charged at the start of the body when the condition holds and right
after the condition when it fails, so every path of the linearized code into the body passes it.
The clock then falls short of `exec`'s count only when the condition halts.

A loop may also write carried variables, which are variables bound outside it. They are updated in
place, because the body is lowered in tail mode `loopTl` and hands them back where they live, so
nothing is copied for them at entry, at exit or per iteration. A carried variable of slot-resident
type that nothing addresses is kept in its slots, which the body assigns.

`LoopG.head` proves the invariant at the loop head by induction on the number of remaining
iterations. `loopG_of_loop` instantiates it for `Exp.loop`: at the loop head the memory and the
frame represent the environment with the current carried values and hold the accumulator and the
counter. After an iteration, `carry_rel` shows that each carried variable holds its component of
the handed-back value and that no other live byte outside the running block's free part changed.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

variable {bl : Blocks}

section
variable {run : RunSetting}

/-- After the condition, load the flag into `RX`, and charge the iteration here if the condition
failed. If it held, the body charges the iteration. -/
abbrev loopTestM (s : Ty) (n : Nat) (tmc : Tl) : Stmt :=
  .seq (flagLoad tmc n) (.ite (.slot RX) .skip (.tick (.iter (width s))))

/-- The first part of a lowered loop iteration: the counter test, the counter variable, the
condition into `a + 16` or a frame slot, and its test. -/
abbrev loopPreM {varTypes : List Ty} {s : Ty} (N a : Nat) (lc : Loc) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (tmc : Tl) (locs' : List Loc) (m : Nat) (cs : Callees fnSigs) : Stmt :=
  .seq (cntTest lc a N)
    (.ite (.slot RX) (.seq (cntEnter lc a) (.seq (lowerM c tmc ⟨locs', m, a + 16⟩ cs.targets) (loopTestM s a tmc)))
      .skip)

/-- After the body, move its new accumulator to the accumulator and increment the counter. -/
abbrev loopNextM (s : Ty) (a : Nat) (lc la : Loc) (tmb : Tl) : Stmt :=
  .seq (accNext la (bodyLoc tmb a s.slotN) s.size) (cntNext lc a)

/-- The body part of a lowered loop iteration: the iteration's tick, the body in tail mode `tmb`
into `a + 17`, then `loopNextM`. -/
abbrev loopBodyCM {varTypes : List Ty} {t : Ty} (s : Ty) (a : Nat) (lc la : Loc)
    (body : Exp fnSigs (.usize :: s :: varTypes) t) (tmb : Tl) (locs' : List Loc) (m : Nat) (cs : Callees fnSigs) : Stmt :=
  .seq (.tick (.iter (width s))) (.seq (lowerM body tmb ⟨locs', m, a + 17⟩ cs.targets) (loopNextM s a lc la tmb))

theorem ReachL.seq_reach {a b : Stmt} {K : List Kont} {f f' : Frame} {h h' : Heap} {w : World}
    {c : Nat} {bl' : Blocks} (hc : bl'.cur = bl.cur) (hs : bl'.saved = bl.saved) (hln : bl'.lent = bl.lent)
    (hw : w.halted = false) (ha : Reaches run bl a f h f' h') :
    ReachL run ⟨.seq a b, K, f, h, w, c, bl'⟩ ⟨b, K, f', h', w, c, bl'⟩ :=
  ReachL.step' hw (by
    simp only [exec1]
    exact (ha bl' hc hs hln (.seq b :: K) w c hw).trans
      (ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _)))

/-- Code that charges no tick at the head of a continuation `seq b`, followed by `b`. -/
theorem MSimAt.reach_k {α : Type} {a b : Stmt} {k : List Kont} {f f₁ : Frame} {h h₁ : Heap}
    {w : World} {c : Nat} {Q : α → Frame → Heap → Prop} {prot pf : Nat → Prop} {r : Out α}
    (hw : w.halted = false) (ha : Reaches run bl a f h f₁ h₁) (hf : f₁ BP = f BP)
    (hm : ∀ x, prot x → InLive bl x → h₁ (UInt64.ofNat x) = h (UInt64.ofNat x))
    (hk : ∀ x, FR ≤ x → pf x → f₁ x = f x)
    (hb : MSimAt run bl ⟨b, k, f₁, h₁, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨a, .seq b :: k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  (MSimAt.preK (s := ⟨a, .seq b :: k, f, h, w, c, Blocks.any⟩) (δ := 0) hb
    (fun bl' hc hs hln => (ha bl' hc hs hln _ w c hw).trans (ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _))) rfl hf hm
    hk).of_eq rfl rfl (by simp)

theorem ReachL.while_exit {pre body : Stmt} {o : Operand} {k : List Kont} {f f' : Frame}
    {h h' : Heap} {w : World} {c : Nat} {bl' : Blocks} (hc : bl'.cur = bl.cur)
    (hs : bl'.saved = bl.saved) (hln : bl'.lent = bl.lent) (hw : w.halted = false) (hp : Reaches run bl pre f h f' h')
    (ho : o.eval f' = 0) :
    ReachL run ⟨.while pre o body, k, f, h, w, c, bl'⟩ ⟨.skip, k, f', h', w, c, bl'⟩ :=
  ReachL.step' hw (by
    simp only [exec1]
    exact (hp bl' hc hs hln _ w c hw).trans
      (ReachL.step' hw (by simp only [exec1, ho, ↓reduceIte]; exact ReachL.refl _)))

/-! ## The counter and the accumulator

Each loop variable is in memory or in frame slots. A slot-resident counter variable is the counter
itself, so the test reads the slot, the increment adds to it, and nothing is copied per iteration,
which is sound because the body does not write it. A slot-resident accumulator receives the initial
atom's words and, after each iteration, the body's new accumulator; nothing is copied at the exit.
-/

/-- A loop variable's location: its bytes at offset `o`, or for a slot-resident type its slots from
`K`. The counter's location is a `U64` at `a + 8`. -/
def AccLoc (s : Ty) (la : Loc) (n K : Nat) : Prop :=
  la = .own n ∨ (s.slotTy = true ∧ la = .slot n K s.slotN)

/-- The location of the loop counter's variable. -/
abbrev CntLoc (lc : Loc) (a K : Nat) : Prop := AccLoc .u64 lc (a + 8) K

/-- The counter holds `i`, in its slot or in the memory cell at `a`. -/
def CntAt (lc : Loc) (bp a : Nat) (f : Frame) (h : Heap) (i : Nat) : Prop :=
  match lc with
  | .slot _ k _ => f k = UInt64.ofNat i
  | _ => rd h (bp + a) 8 = natBytes 8 (UInt64.ofNat i).toNat

/-- The accumulator holds `v`, as words in its slots or as bytes that represent it at its offset. -/
def AccAt (s : Ty) (la : Loc) (bp : Nat) (f : Frame) (h : Heap) (v : s.carrier) : Prop :=
  match la with
  | .slot _ k w => w = s.slotN ∧ WordsRel s v f k
  | l => Data.reprBytes v (rd h (bp + l.off) s.size)

theorem CntAt.congr {lc : Loc} {bp a i : Nat} {f f' : Frame} {h h' : Heap}
    (hc : CntAt lc bp a f h i)
    (hh : ∀ j, j < 8 → h' (UInt64.ofNat (bp + a + j)) = h (UInt64.ofNat (bp + a + j)))
    (hf : ∀ k, lc.slot? = some k → f' k = f k) : CntAt lc bp a f' h' i := by
  cases lc with
  | slot o k _ => simp only [CntAt] at hc ⊢; rw [hf k rfl]; exact hc
  | _ => simp only [CntAt] at hc ⊢; rw [← hc]; exact rd_congr hh

theorem AccAt.congr {s : Ty} {la : Loc} {bp : Nat} {v : s.carrier} {f f' : Frame} {h h' : Heap}
    (hc : AccAt s la bp f h v)
    (hh : ∀ j, j < s.size → h' (UInt64.ofNat (bp + la.off + j)) =
      h (UInt64.ofNat (bp + la.off + j)))
    (hf : ∀ x, la.holds x = true → f' x = f x) : AccAt s la bp f' h' v := by
  cases la with
  | slot o k n =>
    simp only [AccAt] at hc ⊢
    obtain ⟨rfl, hc⟩ := hc
    exact ⟨rfl, hc.congr fun x h1 h2 => hf x (by simp; omega)⟩
  | _ => simp only [AccAt] at hc ⊢; rw [rd_congr hh]; exact hc

/-- The counter test: `RX := counter < N`. -/
theorem cnt_test {lc : Loc} {bp a i N K : Nat} {f : Frame} {hh : Heap} (hlc : CntLoc lc a K)
    (hf : f BP = UInt64.ofNat bp) (hc : CntAt lc bp a f hh i) (hN : N < UInt64.size) (hi : i ≤ N)
    (hbL : bl.Covers bp (bp + a + 8)) (hbU : bp + a + 8 ≤ UInt64.size) :
    Runs run bl (cntTest lc a N) f hh (f.set RX (if i < N then 1 else 0)) hh := by
  have hlt : (UInt64.ofNat i < UInt64.ofNat N) ↔ i < N := ofNat_lt_ofNat hN hi
  rcases hlc with rfl | ⟨-, rfl⟩
  · simp only [CntAt] at hc
    refine Runs.congr (Runs.seq (Runs.load _ _ _ _ _ _ (acc_off (hbL.mono (by omega) (by simp only [Width.bytes]; omega))
      (by omega) hf)) (Runs.bin _ _ _ _ _ _)) ?_ rfl
    funext x
    simp only [Frame.set, eval_slot, eval_imm, hf, ofNat_add_ofNat, BinOp.eval, ↓reduceIte]
    rw [load64_eq, hc, decodeLE_natBytes8]
    by_cases h : i < N <;> by_cases hx : x = RX <;> simp [h, hlt, hx]
  · simp only [CntAt] at hc
    refine Runs.congr (Runs.bin _ _ _ _ _ _) ?_ rfl
    simp only [eval_slot, eval_imm, hc, BinOp.eval]
    by_cases h : i < N <;> simp [h, hlt]

/-- Entering an iteration makes the counter variable hold the counter. Only the counter variable's
8 bytes in memory change. -/
theorem cnt_enter {lc : Loc} {bp a i K : Nat} {f : Frame} {h : Heap} (hlc : CntLoc lc a K)
    (hf : f BP = UInt64.ofNat bp) (hc : CntAt lc bp a f h i)
    (hbL : bl.Covers bp (bp + a + 16))
    (hbU : bp + a + 16 ≤ UInt64.size) :
    ∃ f' h', Runs run bl (cntEnter lc a) f h f' h' ∧ f' BP = f BP ∧
      (∀ x, x < UInt64.size → ¬ InR (bp + (a + 8)) 8 x →
        h' (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
      CntAt lc bp a f' h' i ∧
      (lc = .own (a + 8) → Data.reprBytes (UInt64.ofNat i) (rd h' (bp + (a + 8)) 8)) := by
  rcases hlc with rfl | ⟨-, rfl⟩
  · simp only [CntAt] at hc ⊢
    have hf₃ : (f.set RT (UInt64.ofNat i)) BP = UInt64.ofNat bp := by
      rw [Frame.set_ne _ _ (by decide)]; exact hf
    have hout : ∀ x, x < UInt64.size → ¬ InR (bp + (a + 8)) 8 x →
        wr h (bp + (a + 8)) (natBytes 8 (UInt64.ofNat i).toNat) (UInt64.ofNat x) =
          h (UInt64.ofNat x) :=
      fun x hx hn => wr_out (by simp; omega) hx (by simp; unfold InR at hn; omega)
    refine ⟨f.set RT (UInt64.ofNat i), wr h (bp + (a + 8)) (natBytes 8 (UInt64.ofNat i).toNat),
      Runs.seq (f₁ := f.set RT (UInt64.ofNat i)) (h₁ := h)
        (Runs.congr (Runs.load _ _ _ _ _ _ (acc_off (hbL.mono (by omega) (by simp only [Width.bytes]; omega)) (by omega)
          hf)) (by simp only [eval_slot, hf, ofNat_add_ofNat]; rw [load64_eq, hc, decodeLE_natBytes8])
          rfl)
        (Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (hbL.mono (by omega) (by simp only [Width.bytes]; omega)) (by omega)
          hf₃)) rfl (by
          simp only [eval_slot, Frame.set, ↓reduceIte, show (BP = RT) = False by decide, hf,
            ofNat_add_ofNat]
          rw [store64_eq])), hf₃.trans hf.symm, hout, ?_, fun _ => ?_⟩
    · exact (rd_congr fun j hj => hout _ (by omega) (by unfold InR; omega)).trans hc
    · have := rd_wr h (bp + (a + 8)) (natBytes 8 (UInt64.ofNat i).toNat) (by simp; omega)
      rw [natBytes_length] at this; rw [this]; exact ⟨natBytes_length _ _, rfl⟩
  · exact ⟨f, h, Runs.skip f h, rfl, fun _ _ _ => rfl, hc, fun e => by cases e⟩

/-- Incrementing the counter changes only the counter, which is its slot or the 8 bytes at `a`. -/
theorem cnt_next {lc : Loc} {bp a i K : Nat} {f : Frame} {h : Heap} (hlc : CntLoc lc a K)
    (hK : FR ≤ K) (hf : f BP = UInt64.ofNat bp) (hc : CntAt lc bp a f h i)
    (hbL : bl.Covers bp (bp + a + 8))
    (hbU : bp + a + 8 ≤ UInt64.size) :
    ∃ f' h', Reaches run bl (cntNext lc a) f h f' h' ∧ f' BP = f BP ∧
      (∀ x, FR ≤ x → lc.slot? ≠ some x → f' x = f x) ∧
      (∀ x, x < UInt64.size → ¬ InR (bp + a) 8 x → h' (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
      CntAt lc bp a f' h' (i + 1) := by
  have hKBP : BP ≠ K := by simp only [FR, BP] at hK ⊢; omega
  rcases hlc with rfl | ⟨-, rfl⟩
  · simp only [CntAt] at hc ⊢
    let f₈ := (f.set RT (UInt64.ofNat i)).set RT (UInt64.ofNat i + 1)
    have hf₈ : f₈ BP = UInt64.ofNat bp := by
      simp only [f₈, Frame.set, show (BP = RT) = False by decide, ite_false]; exact hf
    have hout : ∀ x, x < UInt64.size → ¬ InR (bp + a) 8 x →
        wr h (bp + a) (natBytes 8 (UInt64.ofNat (i + 1)).toNat) (UInt64.ofNat x) =
          h (UInt64.ofNat x) :=
      fun x hx hn => wr_out (by simp; omega) hx (by simp; unfold InR at hn; omega)
    have hr : Runs run bl (cntNext (.own (a + 8)) a) f h f₈
        (wr h (bp + a) (natBytes 8 (UInt64.ofNat (i + 1)).toNat)) :=
      Runs.seq (f₁ := f.set RT (UInt64.ofNat i)) (h₁ := h)
        (Runs.congr (Runs.load _ _ _ _ _ _ (acc_off (hbL.mono (by omega) (by simp only [Width.bytes]; omega))
          (by omega) hf)) (by simp only [eval_slot, hf, ofNat_add_ofNat]; rw [load64_eq, hc,
            decodeLE_natBytes8]) rfl)
        (Runs.seq (f₁ := f₈) (h₁ := h)
          (Runs.congr (Runs.bin _ _ _ _ (f.set RT (UInt64.ofNat i)) h) (by
            simp only [f₈, eval_slot, eval_imm, BinOp.eval, Frame.set, ↓reduceIte]) rfl)
          (Runs.congr (Runs.store _ _ _ _ f₈ h (acc_off (hbL.mono (by omega) (by simp only [Width.bytes]; omega))
            (by omega) hf₈)) rfl (by
            simp only [f₈, eval_slot, Frame.set, ↓reduceIte, show (BP = RT) = False by decide,
              hf, ofNat_add_ofNat]
            rw [store64_eq, show UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) by
              rw [UInt64.ofNat_add]; rfl])))
    refine ⟨f₈, _, hr.run, hf₈.trans hf.symm, fun x hx _ => hr.keep x hx, hout, ?_⟩
    have := rd_wr h (bp + a) (natBytes 8 (UInt64.ofNat (i + 1)).toNat) (by simp; omega)
    rwa [natBytes_length] at this
  · simp only [CntAt] at hc ⊢
    refine ⟨f.set K (UInt64.ofNat i + 1), h, Reaches.congr (Reaches.bin _ _ _ _ _ _) ?_ rfl,
      Frame.set_ne _ _ hKBP, fun x _ hx => Frame.set_ne _ _ (fun e => hx (by rw [e]; rfl)),
      fun _ _ _ => rfl, ?_⟩
    · simp only [eval_slot, eval_imm, hc, BinOp.eval]
    · simp only [Frame.set, ↓reduceIte]; rw [UInt64.ofNat_add]; rfl

/-- Where a loop body leaves the new accumulator: its destination `a + 17`, or for a slot-resident
accumulator the slots from `T`, after the accumulator's. -/
def BodyLoc (s : Ty) (la lb : Loc) (a : Nat) : Prop :=
  lb = .own (a + 17) ∨ ∃ K T, la.slot? = some K ∧ lb = .slot (a + 17) T s.slotN ∧ K + s.slotN ≤ T

/-- Moving the new accumulator from where the body left it changes only the accumulator, which is
its slots or its bytes at `n`. -/
theorem acc_next {s : Ty} {la lb : Loc} {bp n a K : Nat} {v : s.carrier} {f : Frame} {h : Heap}
    (hla : AccLoc s la n K) (hlb : BodyLoc s la lb a) (hK : FR ≤ K) (ha : a = n + s.size)
    (hf : f BP = UInt64.ofNat bp) (hv : AccAt s lb bp f h v)
    (hbL : bl.Covers bp (bp + (a + 17 + s.size)))
    (hbU : bp + (a + 17 + s.size) ≤ UInt64.size) :
    ∃ f' h', Reaches run bl (accNext la lb s.size) f h f' h' ∧ f' BP = f BP ∧
      (∀ x, FR ≤ x → la.holds x = false → f' x = f x) ∧
      (∀ x, x < UInt64.size → ¬ InR (bp + n) s.size x → h' (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
      AccAt s la bp f' h' v := by
  have hKBP : BP ≠ K := by simp only [FR, BP] at hK ⊢; omega
  rcases hlb with rfl | ⟨K', T, hK', rfl, hKT⟩
  · replace hv : Data.reprBytes v (rd h (bp + (a + 17)) s.size) := hv
    rcases hla with rfl | ⟨hts, rfl⟩
    · obtain ⟨f₇, hf₇, hr₇⟩ := copyB_runs (run := run) (.slot BP) (.slot BP)
        (by decide) (by decide) s.size (a + 17) n bp bp f h hf hf (by omega) (by omega)
        (Or.inr (by omega)) (hbL.mono (by omega) (by omega)) (hbL.mono (by omega) (by omega))
      refine ⟨f₇, _, hr₇.run, hf₇ BP (by decide), fun x hx _ => hr₇.keep x hx,
        fun x hx hn => wr_out (by simp; omega) hx (by simp; unfold InR at hn; omega), ?_⟩
      show Data.reprBytes v (rd (wr h (bp + n) (rd h (bp + (a + 17)) s.size)) (bp + n) s.size)
      have := rd_wr h (bp + n) (rd h (bp + (a + 17)) s.size) (by simp; omega)
      rw [rd_length] at this; rw [this]; exact hv
    · obtain ⟨f', hr, hout, hw⟩ := ldSlots_words (run := run) (K := K) (b := BP)
        (o := a + 17) hts hf (by simp only [FR, BP] at hK ⊢; omega) hv (hbL.mono (by omega) (by omega)) (by omega)
      exact ⟨f', h, hr, hout BP (Or.inl (by simp only [FR, BP] at hK ⊢; omega)),
        fun x _ hx => hout x (by
          have := Loc.holds_false (l := .slot n K s.slotN) rfl hx; simpa using this),
        fun _ _ _ => rfl, rfl, hw⟩
  · rcases hla with rfl | ⟨hts, rfl⟩
    · simp [Loc.slot?] at hK'
    · have hKT' : K + s.slotN ≤ T := by simp only [Loc.slot?, Option.some.injEq] at hK'; omega
      obtain ⟨-, B, hB, hW⟩ := hv
      obtain ⟨f', hr, hout, hval⟩ := movSlots_reach (run := run) s.slotN (x := K)
        (k := T) (f := f) (h := h) (Or.inl (by omega))
      refine ⟨f', h, hr, hout BP (Or.inl (by simp only [FR, BP] at hK ⊢; omega)),
        fun x _ hx => hout x (by
          have := Loc.holds_false (l := .slot n K s.slotN) rfl hx; simpa using this),
        fun _ _ _ => rfl, rfl, B, hB, ?_⟩
      exact wordsAt_iff.2 fun j hj => by rw [hval j hj]; exact wordsAt_iff.1 hW j hj

/-- The condition failed: charge the iteration and leave the loop. -/
theorem ReachL.loopTest_false {s : Ty} {a : Nat} {tmc : Tl} {pre body : Stmt} {K : List Kont} {f f' : Frame}
    {h : Heap} {w : World} {clk : Nat} {bl' : Blocks} (hc : bl'.cur = bl.cur)
    (hs : bl'.saved = bl.saved) (hln : bl'.lent = bl.lent) (hw : w.halted = false)
    (hl : Runs run bl (flagLoad tmc a) f h f' h) (hx : f' RX = 0) :
    ReachL run ⟨loopTestM s a tmc, .loop pre (.slot RX) body :: K, f, h, w, clk, bl'⟩
      ⟨.skip, K, f', h, w, clk + (Tick.iter (width s)).cost run.costModel, bl'⟩ :=
  (ReachL.seq_reach hc hs hln hw hl.run).trans (ReachL.step' hw (by
    simp only [exec1, eval_slot, hx, ↓reduceIte]; exact ReachL.step' hw (by
      simp only [exec1]; exact ReachL.step' hw (by
        simp only [exec1, eval_slot, hx, ↓reduceIte]; exact ReachL.refl _))))

/-- The condition held: enter the body, which charges the iteration. -/
theorem ReachL.loopTest_true {s : Ty} {a : Nat} {tmc : Tl} {pre b rest : Stmt} {K : List Kont}
    {f f' : Frame} {h : Heap} {w : World} {clk : Nat} {bl' : Blocks} (hc : bl'.cur = bl.cur)
    (hs : bl'.saved = bl.saved) (hln : bl'.lent = bl.lent) (hw : w.halted = false)
    (hl : Runs run bl (flagLoad tmc a) f h f' h) (hx : f' RX ≠ 0) :
    ReachL run ⟨loopTestM s a tmc,
        .loop pre (.slot RX) (.seq (.tick (.iter (width s))) (.seq b rest)) :: K, f, h, w, clk, bl'⟩
      ⟨b, .seq rest :: .seq (.while pre (.slot RX) (.seq (.tick (.iter (width s))) (.seq b rest)))
        :: K, f', h, w, clk + (Tick.iter (width s)).cost run.costModel, bl'⟩ :=
  (ReachL.seq_reach hc hs hln hw hl.run).trans (ReachL.step' hw (by
    simp only [exec1, eval_slot, hx, ↓reduceIte]; exact ReachL.step' hw (by
      simp only [exec1, eval_slot, hx, ↓reduceIte]; exact ReachL.step' hw (by
        simp only [exec1]; exact ReachL.step' hw (by
          simp only [exec1]; exact ReachL.step' hw (by
            simp only [exec1]; exact ReachL.step' hw (by
              simp only [exec1]; exact ReachL.refl _)))))))

/-! ## The generic loop invariant

A loop lowers to a fixed skeleton: the counter, the counter's variable at `a + 8`, the condition at
`a + 16`, the body's value at `a + 17`, and the accumulator. `LoopG` states the invariant over a
loop state `st`, the body's value, which gives the accumulator `fst st` and the environment
`E st`. For `Exp.loop` the state holds the accumulator and the carried variables' values.
`LoopG.head` is the invariant at the loop head, by induction on the number of remaining iterations.
-/

/-- The loop's two variables, the counter's and the accumulator. -/
abbrev loopρ (lc la : Loc) (locs : List Loc) : List Loc := lc :: la :: locs

abbrev loopS (bp a n : Nat) (S : List SI) : List SI :=
  ⟨bp + (a + 8), none, none⟩ :: ⟨bp + n, none, none⟩ :: S

/-- Inside the loop, with the watermark at `m`, the two loop variables' bytes in the running block
and the enclosing variables' storage are live. -/
theorem LiveS.loopS {bp a n m : Nat} {varTypes : List Ty} {s : Ty} {S : List SI}
    (hb : bl.cur.base.toNat = bp) (ha : a = n + s.size) (hm : a + 16 ≤ m) (hc : m ≤ bl.cur.size)
    (hS : LiveS bl (bp + n) varTypes S) :
    LiveS bl (bp + m) (.usize :: s :: varTypes) (loopS bp a n S) :=
  ⟨SI.Live.own hb (show a + 8 + 8 ≤ m by omega) hc, SI.Live.own hb (by omega) hc,
    hS.mono (by omega) (by omega)⟩

/-- The environment of the condition and the body, with counter `i` and loop state `st`. -/
abbrev loopEnv {varTypes : List Ty} {s t : Ty} (fst : t.carrier → s.carrier) (E : t.carrier → Env varTypes)
    (i : UInt64) (st : t.carrier) : Env (.usize :: s :: varTypes) :=
  .cons i (.cons (fst st) (E st))

abbrev loopPreG {varTypes : List Ty} {s : Ty} (N a : Nat) (lc la : Loc) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (tmc : Tl) (locs : List Loc) (cs : Callees fnSigs) : Stmt :=
  loopPreM N a lc c tmc (loopρ lc la locs) (a + 17 + s.size) cs

abbrev loopBodyG {varTypes : List Ty} {s t : Ty} (a : Nat) (lc la : Loc) (body : Exp fnSigs (.usize :: s :: varTypes) t)
    (tmb : Tl) (locs : List Loc) (cs : Callees fnSigs) : Stmt :=
  loopBodyCM s a lc la body tmb (loopρ lc la locs) (a + 17 + s.size) cs

theorem AccLoc.loc {s : Ty} {la : Loc} {n K : Nat} (h : AccLoc s la n K) :
    la = .own n ∨ ∃ K' w, la = .slot n K' w := by
  rcases h with rfl | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨K, _, rfl⟩

/-- The layout inside the loop. -/
theorem loop_lay {bp n a m : Nat} {varTypes : List Ty} {s : Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {lc la : Loc} {Kc Ka : Nat} (hl : Lay bp n varTypes locs S W) (hlc : CntLoc lc a Kc)
    (hla : AccLoc s la n Ka) (ha : a = n + s.size) (b₁ b₂ : Bool) (hm : a + 16 ≤ m)
    (hb : bl.cur.base.toNat = bp) (hc : a + 16 ≤ bl.cur.size) (hS : LiveS bl (bp + n) varTypes S) :
    Lay bp m (.usize :: s :: varTypes) (loopρ lc la locs) (loopS bp a n S) (b₁ :: b₂ :: W) :=
  have hlA : Lay bp (a + 8) (s :: varTypes) (la :: locs) (⟨bp + n, none, none⟩ :: S) (b₂ :: W) :=
    Lay.pushAtL s b₂ hla.loc hl (hl.away hb (Nat.le_refl _) (by omega) hS) (by omega) (by omega)
  Lay.pushAtL Ty.usize b₁ hlc.loc hlA (hlA.away hb (Nat.le_refl _) (by show a + 8 + 8 ≤ _; omega)
      ⟨SI.Live.own hb (by omega) (by omega), hS.mono (by omega) (by omega)⟩)
    (by show a + 8 + 8 ≤ _; omega) (by omega)

/-- An address below the counter's variable, outside the accumulator's bytes and the writable
storage, is protected from the condition and the body. -/
theorem loop_prot {bp a n m cap o sz x : Nat} {varTypes : List Ty} {s : Ty} {S : List SI} {W : List Bool}
    (b₁ b₂ : Bool) (hx : x < bp + (a + 8) ∨ bp + cap ≤ x) (hd : ¬ InR (bp + n) s.size x)
    (hW : ¬ InW varTypes S W x) (hm : a + 8 ≤ m) (ho : a + 8 ≤ o) (hc : o + sz ≤ cap)
    (hk : a + 16 ≤ cap) :
    Prot bp m cap o sz (.usize :: s :: varTypes) (loopS bp a n S) (b₁ :: b₂ :: W) x :=
  ⟨by omega, by unfold InR; omega, by
    rintro (⟨_, h3⟩ | ⟨_, h3⟩ | h2)
    · simp only [SI.In_mk, InR, show Ty.usize.size = 8 from rfl, SI.sz_mk_none] at h3; omega
    · exact hd (by simpa using h3)
    · exact hW h2⟩

/-- What the loop invariant needs of a lowered loop: the layout, the locations of the two loop
variables, the simulations of the condition and the body from any iteration's environment, and how
the body's value gives the next loop state. The body may write the counter variable only when it
is in memory. The condition's value is in its byte or in a frame slot. -/
structure LoopG (run : RunSetting) (bl : Blocks) (cs : Callees fnSigs) {varTypes : List Ty} {s t : Ty} (N : Nat)
    (c : Exp fnSigs (.usize :: s :: varTypes) .bool) (body : Exp fnSigs (.usize :: s :: varTypes) t)
    (fst : t.carrier → s.carrier) (E : t.carrier → Env varTypes) (tmc tmb : Tl) (lc la : Loc) (wc : Bool)
    (bp n a : Nat) (locs : List Loc) (S : List SI) (W Wb : List Bool) : Prop where
  lay : Lay bp n varTypes locs S W
  na : a = n + s.size
  /-- The frame starts at the running block's base. -/
  base : bl.cur.base.toNat = bp
  /-- The live blocks are apart and none wraps. -/
  sep : bl.Sep
  /-- The loop's bytes fit in the running block. -/
  room : a + 17 + s.size ≤ bl.cur.size
  /-- The enclosing variables' storage is live and outside the free part above `n`. -/
  live : LiveS bl (bp + n) varTypes S
  /-- The body's destination at `a + 17` fits in the accumulator's size. -/
  dn : tmb.dsz t ≤ s.size
  hN : N < UInt64.size
  /-- The slot-resident variables, none of which is carried, keep their slots. -/
  slots : SlotsOk locs
  laOk : AccLoc s la n (FR + slotsIn locs)
  lcOk : CntLoc lc a (FR + slotsIn (la :: locs))
  wcOk : lc.isSlot = true → wc = false
  /-- The condition's value is its byte at `a + 16` or a frame slot. -/
  tmcOk : tmc = .none ∨ ∃ T, tmc = .word T
  /-- The body's new accumulator is at `a + 17`, or in slots after a slot-resident accumulator's. -/
  lbOk : BodyLoc s la (bodyLoc tmb a s.slotN) a
  condS : ∀ (i : UInt64) (st : t.carrier) (f : Frame) (h : Heap) (w : World) (K : List Kont)
    (clk : Nat), f BP = UInt64.ofNat bp → FEnvRel f (loopEnv fst E i st) (loopρ lc la locs) (loopS bp a n S) →
    MEnvRel h bp (loopEnv fst E i st) (loopρ lc la locs) (loopS bp a n S) →
    c.safeArgs run.oracle cs.sems (loopEnv fst E i st) w → w.halted = false →
    MSimAt run bl ⟨lowerM c tmc ⟨loopρ lc la locs, a + 17 + s.size, a + 16⟩ cs.targets, K, f, h, w, clk, Blocks.any⟩ K
      (TQ tmc bp (a + 16) (loopρ lc la locs) (loopS bp a n S) .bool)
      (Prot bp (a + 17 + s.size) bl.cur.size (a + 16) (Tl.dsz .bool tmc) (.usize :: s :: varTypes) (loopS bp a n S)
        (false :: false :: noW W)) (c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
      (SProt (loopρ lc la locs) (false :: false :: noW W))
  bodyS : ∀ (i : UInt64) (st : t.carrier) (f : Frame) (h : Heap) (w : World) (K : List Kont)
    (clk : Nat), f BP = UInt64.ofNat bp → FEnvRel f (loopEnv fst E i st) (loopρ lc la locs) (loopS bp a n S) →
    MEnvRel h bp (loopEnv fst E i st) (loopρ lc la locs) (loopS bp a n S) →
    body.safeArgs run.oracle cs.sems (loopEnv fst E i st) w → w.halted = false →
    MSimAt run bl ⟨lowerM body tmb ⟨loopρ lc la locs, a + 17 + s.size, a + 17⟩ cs.targets, K, f, h, w, clk, Blocks.any⟩ K
      (TQ tmb bp (a + 17) (loopρ lc la locs) (loopS bp a n S) t)
      (Prot bp (a + 17 + s.size) bl.cur.size (a + 17) (tmb.dsz t) (.usize :: s :: varTypes) (loopS bp a n S)
        (wc :: true :: Wb)) (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w)
      (SProt (loopρ lc la locs) (wc :: true :: Wb))
  step : ∀ (i : UInt64) (st : t.carrier) (w : World) (f f' : Frame) (h h' : Heap),
    MEnvRel h bp (E st) locs S → FEnvRel f (E st) locs S → body.safeArgs run.oracle cs.sems (loopEnv fst E i st) w →
    TQ tmb bp (a + 17) (loopρ lc la locs) (loopS bp a n S) t
      (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w).val f' h' →
    (∀ x, Prot bp (a + 17 + s.size) bl.cur.size (a + 17) (tmb.dsz t) (.usize :: s :: varTypes)
        (loopS bp a n S) (wc :: true :: Wb) x → InLive bl x → h' (UInt64.ofNat x) = h (UInt64.ofNat x)) →
    (∀ x, FR ≤ x → SProt (loopρ lc la locs) (wc :: true :: Wb) x → f' x = f x) →
    AccAt s (bodyLoc tmb a s.slotN) bp f' h' (fst (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w).val) ∧
      MEnvRel h' bp (E (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w).val) locs S ∧
      FEnvRel f' (E (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w).val) locs S

/-- What the loop leaves: the accumulator holds the final state's, and the memory and the frame
represent the final state's environment. -/
abbrev LoopPost {varTypes : List Ty} (s : Ty) (la : Loc) (bp : Nat) (locs : List Loc) (S : List SI) {t : Ty}
    (fst : t.carrier → s.carrier) (E : t.carrier → Env varTypes) : t.carrier → Frame → Heap → Prop :=
  fun r f' h' => AccAt s la bp f' h' (fst r) ∧ MEnvRel h' bp (E r) locs S ∧ FEnvRel f' (E r) locs S

/-- The loop invariant at the loop head, with `mm` iterations left from counter `i`: the memory and
the frame represent the environment `E st`, and they hold the counter and the accumulator. -/
def LoopAt (run : RunSetting) (bl : Blocks) (cs : Callees fnSigs) (loopCostModel : CostModel) {varTypes : List Ty} {s t : Ty}
    (N : Nat) (c : Exp fnSigs (.usize :: s :: varTypes) .bool) (body : Exp fnSigs (.usize :: s :: varTypes) t)
    (fst : t.carrier → s.carrier) (E : t.carrier → Env varTypes) (tmc tmb : Tl) (lc la : Loc)
    (bp n a : Nat) (locs : List Loc) (S : List SI) (Wb : List Bool) (K : List Kont) (mm i : Nat) :
    Prop :=
  ∀ (st : t.carrier) (f : Frame) (h : Heap) (w : World) (clk : Nat),
    f BP = UInt64.ofNat bp → FEnvRel f (E st) locs S → MEnvRel h bp (E st) locs S →
    CntAt lc bp a f h i → AccAt s la bp f h (fst st) → w.halted = false →
    loopSafe (fun i st w => c.safeArgs run.oracle cs.sems (loopEnv fst E i st) w)
      (fun i st w => body.safeArgs run.oracle cs.sems (loopEnv fst E i st) w)
      (fun i st w => c.denote run.oracle cs.sems (loopEnv fst E i st) w)
      (fun i st w => body.denote run.oracle cs.sems (loopEnv fst E i st) w) mm i st w →
    MSimAt run bl ⟨.while (loopPreG N a lc la c tmc locs cs) (.slot RX) (loopBodyG a lc la body tmb locs cs), K, f, h,
        w, clk, Blocks.any⟩
      K (LoopPost s la bp locs S fst E)
      (Prot bp n bl.cur.size n s.size varTypes S Wb)
      (loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
        (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w) mm i st w) (SProt locs Wb)

namespace LoopG
variable {varTypes : List Ty} {s t : Ty} {N : Nat} {c : Exp fnSigs (.usize :: s :: varTypes) .bool}
  {body : Exp fnSigs (.usize :: s :: varTypes) t} {fst : t.carrier → s.carrier} {E : t.carrier → Env varTypes}
  {tmc tmb : Tl}
  {lc la : Loc} {wc : Bool} {bp n a : Nat} {locs : List Loc} {S : List SI} {W Wb : List Bool}

/-- The loop's bytes end below `2 ^ 64`. -/
theorem size (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) :
    bp + (a + 17 + s.size) ≤ UInt64.size := by
  have := G.sep.2 bl.cur List.mem_cons_self; have := G.base; have := G.room
  simp only [UInt64.size]; omega

/-- The loop's bytes are covered by the running block. -/
theorem cov (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) :
    bl.Covers bp (bp + (a + 17 + s.size)) :=
  have := G.base; have := G.room; Blocks.Covers.cur (by omega) (by omega)

/-- A byte of an enclosing variable's storage is live and outside the free part above `n`. -/
theorem vis (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {x : Nat}
    (hv : Vis bp varTypes locs S x) : InLive bl x ∧ (x < bp + n ∨ bp + bl.cur.size ≤ x) :=
  Lay.vis_live G.base (by have := G.room; have := G.na; omega) G.lay G.live hv

/-- The frame of the condition and the body, with the watermark at `a + 17 + s.size`, is laid out
in the running block. -/
theorem layout (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) (b₁ b₂ : Bool) :
    FrameLayout bl (.usize :: s :: varTypes)
      ⟨loopρ lc la locs, loopS bp a n S, b₁ :: b₂ :: W, bp, a + 17 + s.size⟩ :=
  have := G.room; have := G.na
  { lay := loop_lay G.lay G.lcOk G.laOk G.na b₁ b₂ (m := a + 17 + s.size) (by omega) G.base
      (by omega) G.live
    base := G.base, fits := show a + 17 + s.size ≤ _ from G.room, sep := G.sep
    live := LiveS.loopS (m := a + 17 + s.size) G.base G.na (by omega) G.room G.live }

/-- The slots of the enclosing variables are not those of the two loop variables. -/
theorem slot_ne (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {i x : Nat}
    (hx : (locs.getD i default).holds x = true) : la.holds x = false ∧ lc.slot? ≠ some x := by
  have := G.slots.holds i x hx
  constructor
  · rcases G.laOk with e' | ⟨_, e'⟩ <;> rw [e'] <;> simp; omega
  · intro e
    rcases G.lcOk with e' | ⟨-, e'⟩ <;> rw [e'] at e <;> simp at e
    rcases G.laOk with e' | ⟨_, e'⟩ <;> rw [e'] at e <;> simp at e <;> omega

theorem off_le (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) :
    la.off = n := by
  rcases G.laOk with e | ⟨_, e⟩ <;> rw [e] <;> rfl

theorem lc_ge (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {k : Nat}
    (hk : lc.slot? = some k) : FR ≤ k := by
  rcases G.lcOk with e | ⟨-, e⟩ <;> rw [e] at hk <;> simp [Loc.slot?] at hk; omega

theorem la_ge (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {x : Nat}
    (hk : la.holds x = true) : FR ≤ x := by
  rcases G.laOk with e | ⟨_, e⟩ <;> rw [e] at hk <;> simp at hk; omega

/-- The counter's slot is held by the counter variable. -/
theorem lc_holds (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {k : Nat}
    (hk : lc.slot? = some k) : lc.holds k = true := by
  rcases G.lcOk with e | ⟨-, e⟩ <;> rw [e] at hk ⊢ <;> simp [show Ty.u64.slotN = 1 from rfl] at hk ⊢; omega

/-- The counter's slot is not the accumulator's. -/
theorem lc_ne_la (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {k : Nat}
    (hk : lc.slot? = some k) : la.holds k = false := by
  rcases G.lcOk with e | ⟨-, e⟩ <;> rw [e] at hk <;> simp at hk
  rcases G.laOk with e' | ⟨_, e'⟩ <;> rw [e'] <;> simp [e', Loc.nw] at hk ⊢; omega

theorem la_ne_lc (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {x : Nat}
    (hx : la.holds x = true) : lc.slot? ≠ some x := fun e => by
  rw [G.lc_ne_la e] at hx; cases hx

/-- Once the counter variable holds the counter, the frame and the memory relate both loop
variables. -/
theorem rels (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {i : Nat}
    {st : t.carrier} {f : Frame} {h : Heap} (hfe : FEnvRel f (E st) locs S)
    (henv : MEnvRel h bp (E st) locs S)
    (hcnt : CntAt lc bp a f h i) (hacc : AccAt s la bp f h (fst st))
    (hcv : lc = .own (a + 8) → Data.reprBytes (UInt64.ofNat i) (rd h (bp + (a + 8)) 8)) :
    FEnvRel f (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S) ∧
      MEnvRel h bp (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S) := by
  have hp1 : PtrOk h bp lc ⟨bp + (a + 8), none, none⟩ := by
    rcases G.lcOk with e | ⟨-, e⟩ <;> rw [e] <;> trivial
  have hp2 : PtrOk h bp la ⟨bp + n, none, none⟩ := by
    rcases G.laOk with e | ⟨_, e⟩ <;> rw [e] <;> trivial
  refine ⟨⟨?_, ?_, hfe⟩, ⟨fun hc => ?_, hp1, fun ha => ?_, hp2, henv⟩⟩
  · rcases G.lcOk with e | ⟨-, e⟩ <;> rw [e]
    · trivial
    · exact ⟨by simp only [slotsIn_cons]; omega, rfl, rfl, (wordsRel_one rfl).2 (by
        simp only [CntAt, e] at hcnt; rw [hcnt]; exact wordRel_u64 _)⟩
  · rcases G.laOk with e | ⟨hts, e⟩ <;> rw [e]
    · trivial
    · rw [e] at hacc; exact ⟨by omega, hts, rfl, hacc.2⟩
  · rcases G.lcOk with e | ⟨-, e⟩
    · exact VarRel.of_exact (hcv e)
    · rw [e] at hc; exfalso; rcases hc with hc | hc
      · simp at hc
      · exact absurd hc (by decide)
  · rcases G.laOk with e | ⟨hts, e⟩
    · rw [e] at hacc; exact VarRel.of_exact hacc
    · rw [e] at ha; simp [Loc.isSlot, hts] at ha

/-- From the loop head with counter `i < N` to the condition: the counter variable holds the
counter, and the memory and the frame represent the iteration's environment. -/
theorem enter (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {i : Nat}
    {st : t.carrier} {f : Frame} {h : Heap} {w : World} {clk : Nat} {K : List Kont}
    (hw : w.halted = false) (hf : f BP = UInt64.ofNat bp) (hfe : FEnvRel f (E st) locs S)
    (henv : MEnvRel h bp (E st) locs S) (hcnt : CntAt lc bp a f h i)
    (hacc : AccAt s la bp f h (fst st)) (hi : i < N) :
    ∃ f₃ h₃, f₃ BP = f BP ∧ (∀ x, FR ≤ x → f₃ x = f x) ∧
      (∀ x, x < UInt64.size → ¬ InR (bp + (a + 8)) 8 x → h₃ (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
      CntAt lc bp a f₃ h₃ i ∧ AccAt s la bp f₃ h₃ (fst st) ∧
      FEnvRel f₃ (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S) ∧
      MEnvRel h₃ bp (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S) ∧
      ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent →
        ReachL run ⟨.while (loopPreG N a lc la c tmc locs cs) (.slot RX) (loopBodyG a lc la body tmb locs cs), K,
          f, h, w, clk, bl'⟩
        ⟨lowerM c tmc ⟨loopρ lc la locs, a + 17 + s.size, a + 16⟩ cs.targets,
          .seq (loopTestM s a tmc) :: .loop (loopPreG N a lc la c tmc locs cs) (.slot RX)
            (loopBodyG a lc la body tmb locs cs) :: K, f₃, h₃, w, clk, bl'⟩ := by
  have := G.room; have := G.base; have := G.size; have hcov := G.cov; have := G.na
  have hH := G.off_le
  have hr₁ := cnt_test (run := run) G.lcOk hf hcnt G.hN (by omega)
    (hcov.mono (by omega) (by omega)) (by omega)
  have hx1 : (f.set RX (if i < N then 1 else 0)) RX = 1 := by simp [Frame.set, hi]
  have hfx : (f.set RX (if i < N then 1 else 0)) BP = UInt64.ofNat bp := by
    rw [Frame.set_ne _ _ (by decide)]; exact hf
  have hkx : ∀ x, FR ≤ x → (f.set RX (if i < N then 1 else 0)) x = f x :=
    Frame.set_keep f _ (by decide)
  obtain ⟨f₃, h₃, hr₂, hf₃, hout, hcnt₃, hcv⟩ := cnt_enter (run := run) G.lcOk hfx
    (hcnt.congr (fun _ _ => rfl) fun k hk => hkx k (G.lc_ge hk)) (hcov.mono (by omega) (by omega))
    (by omega)
  have hk₃ : ∀ x, FR ≤ x → f₃ x = f x := fun x hx => (hr₂.keep x hx).trans (hkx x hx)
  have hacc₃ : AccAt s la bp f₃ h₃ (fst st) :=
    hacc.congr (fun j hj => hout _ (by omega) (by unfold InR; omega)) fun x hx => hk₃ x (G.la_ge hx)
  have henv₃ : MEnvRel h₃ bp (E st) locs S := henv.congr fun x hx =>
    have hv := G.vis hx; hout x (hv.1.lt64 G.sep) (by unfold InR; omega)
  obtain ⟨hfe₃, hme₃⟩ := G.rels (hfe.keep hk₃) henv₃ hcnt₃ hacc₃ hcv
  refine ⟨f₃, h₃, hf₃.trans (Frame.set_ne _ _ (by decide)), hk₃,
    hout, hcnt₃, hacc₃, hfe₃, hme₃, fun _ hc hs hln => ?_⟩
  apply ReachL.step' hw; simp only [exec1]
  refine (ReachL.seq_reach hc hs hln hw hr₁.run).trans ?_
  apply ReachL.step' hw
  simp only [exec1, eval_slot, hx1, show ((1 : UInt64) = 0) = False by decide, ite_false]
  refine (ReachL.seq_reach hc hs hln hw hr₂.run).trans ?_
  apply ReachL.step' hw; simp only [exec1]; exact ReachL.refl _

/-- One iteration after the condition held: the body, the new accumulator and the increment, and
then the loop head with the next counter. -/
theorem iter (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {loopCostModel : CostModel}
    {K : List Kont} {mm i : Nat}
    (ih : LoopAt run bl cs loopCostModel N c body fst E tmc tmb lc la bp n a locs S Wb K mm (i + 1)) {st : t.carrier}
    {f : Frame} {h : Heap} {w : World} {clk : Nat} (hw : w.halted = false)
    (hf : f BP = UInt64.ofNat bp)
    (hfe : FEnvRel f (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S))
    (henv : MEnvRel h bp (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S))
    (hcnt : CntAt lc bp a f h i)
    (hsb : body.safeArgs run.oracle cs.sems (loopEnv fst E (UInt64.ofNat i) st) w)
    (hsr : loopSafe (fun i st w => c.safeArgs run.oracle cs.sems (loopEnv fst E i st) w)
      (fun i st w => body.safeArgs run.oracle cs.sems (loopEnv fst E i st) w)
      (fun i st w => c.denote run.oracle cs.sems (loopEnv fst E i st) w)
      (fun i st w => body.denote run.oracle cs.sems (loopEnv fst E i st) w) mm (i + 1)
      (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
      (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world) :
    MSimAt run bl ⟨lowerM body tmb ⟨loopρ lc la locs, a + 17 + s.size, a + 17⟩ cs.targets,
        .seq (loopNextM s a lc la tmb) :: .seq (.while (loopPreG N a lc la c tmc locs cs) (.slot RX)
          (loopBodyG a lc la body tmb locs cs)) :: K, f, h, w, clk, Blocks.any⟩ K
      (LoopPost s la bp locs S fst E)
      (Prot bp n bl.cur.size n s.size varTypes S Wb)
      ⟨(loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
          (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w) mm (i + 1)
          (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
          (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world).val,
        (loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
          (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w) mm (i + 1)
          (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
          (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world).world,
        (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).steps +
        (loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
          (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w) mm (i + 1)
          (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
          (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world).steps⟩ (SProt locs Wb) := by
  have := G.room; have := G.base; have := G.size; have hcov := G.cov; have := G.na; have hH := G.off_le
  refine MSimAt.bindKF (G.bodyS _ st f h w _ clk hf hfe henv hsb hw)
    (fun hh' => loopExec_halted loopCostModel _ _ (fun _ _ _ h => exec_halted run.oracle run.costModel c _ _ h cs.halts)
      (fun _ _ _ h => exec_halted run.oracle run.costModel body _ _ h cs.halts) _ _ _ _ hh')
    (fun x hx => ⟨loop_prot wc true (by have := hx.1; omega) hx.2.1 hx.2.2
      (by omega) (by omega) (by have := G.dn; omega) (by omega), hx⟩) (fun x hx => ⟨(hx.push _ _).push _ _, hx⟩)
    fun f₆ m₆ hf₆ hfk₆ hv₆ hm₆ hh₆ => ?_
  simp only at hf₆ hm₆ hfk₆
  obtain ⟨hacc₆, henv₆, hfe₆⟩ := G.step _ st w f f₆ h m₆ henv.2.2.2.2 hfe.2.2 hsb hv₆ hm₆ hfk₆
  have hcnt₆ : CntAt lc bp a f₆ m₆ i := hcnt.congr
    (fun j hj => hm₆ _ (loop_prot wc true (by omega) (by unfold InR; omega)
      (fun h2 => by have := (InW.live G.live h2).2; omega) (by omega) (by omega)
      (by have := G.dn; omega) (by omega)) (hcov.mono (by omega) (by omega)))
    fun k hk => hfk₆ k (G.lc_ge hk) ⟨0, G.lc_holds hk, by
      rcases G.lcOk with e | ⟨-, e⟩ <;> rw [e] at hk <;> simp [Loc.slot?] at hk
      simp [G.wcOk (by rw [e]; rfl)]⟩
  obtain ⟨f₇, m₇, hr₇, hf₇, hk₇, hm₇, hacc₇⟩ := acc_next (run := run)
    (v := fst (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val) G.laOk G.lbOk (by omega) G.na
    (hf₆.trans hf) hacc₆ hcov G.size
  have hcnt₇ : CntAt lc bp a f₇ m₇ i := hcnt₆.congr
    (fun j hj => hm₇ _ (by omega) (by unfold InR; omega))
    fun k hk => hk₇ k (G.lc_ge hk) (G.lc_ne_la hk)
  obtain ⟨f₈, m₈, hr₈, hf₈, hk₈, hm₈, hcnt₈⟩ := cnt_next (run := run) G.lcOk
    (by simp only [slotsIn_cons]; omega) (hf₇.trans (hf₆.trans hf)) hcnt₇
    (hcov.mono (by omega) (by omega)) (by omega)
  have hacc₈ := hacc₇.congr (fun j hj => hm₈ _ (by omega) (by unfold InR; omega))
    fun x hx => hk₈ x (G.la_ge hx) (G.la_ne_lc hx)
  have hfρ₈ : ∀ i' x, (locs.getD i' default).holds x = true → f₈ x = f₆ x := fun i' x hx => by
    have hne := G.slot_ne hx
    have hge := (G.slots.holds i' x hx).1
    rw [hk₈ x hge hne.2, hk₇ x hge hne.1]
  have hm₈₆ : ∀ x, InLive bl x → (x < bp + n ∨ bp + bl.cur.size ≤ x) → ¬ InR (bp + n) s.size x →
      m₈ (UInt64.ofNat x) = m₆ (UInt64.ofNat x) := fun x hl hx hn => by
    have := hl.lt64 G.sep
    rw [hm₈ x this (by unfold InR; omega), hm₇ x this hn]
  exact MSimAt.reach_k hh₆ (Reaches.seq hr₇ hr₈) (hf₈.trans hf₇)
    (fun x hx hl => hm₈₆ x hl hx.1 hx.2.1)
    (fun x hx hp => by
      have hp' := (hp.push la true).push lc wc
      obtain ⟨i', hi', _⟩ := hp
      rw [hfρ₈ i' x hi', hfk₆ x hx hp'])
    (ih _ f₈ m₈ _ _ (hf₈.trans (hf₇.trans (hf₆.trans hf))) (hfe₆.congr hfρ₈)
      (henv₆.congr fun x hx => have hv := G.vis hx; hm₈₆ x hv.1 hv.2
        fun h1 => (G.lay.away (o := n) (sz := s.size) G.base (Nat.le_refl _) (by omega) G.live).not_vis
          h1 hx)
      hcnt₈ hacc₈ hh₆ hsr)

/-- After the condition, with its value `b` in its byte, either leave the loop or run the body. -/
theorem test (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {loopCostModel : CostModel}
    {K : List Kont} {mm i : Nat}
    (ih : LoopAt run bl cs loopCostModel N c body fst E tmc tmb lc la bp n a locs S Wb K mm (i + 1)) {st : t.carrier}
    {b : Bool} {f : Frame} {h : Heap} {w : World} {clk : Nat} (hw : w.halted = false)
    (hf : f BP = UInt64.ofNat bp)
    (hfe : FEnvRel f (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S))
    (hv : TQ tmc bp (a + 16) (loopρ lc la locs) (loopS bp a n S) .bool b f h)
    (henv : MEnvRel h bp (loopEnv fst E (UInt64.ofNat i) st) (loopρ lc la locs) (loopS bp a n S))
    (hcnt : CntAt lc bp a f h i) (hacc : AccAt s la bp f h (fst st))
    (hsafe : b = true → body.safeArgs run.oracle cs.sems (loopEnv fst E (UInt64.ofNat i) st) w ∧
      loopSafe (fun i st w => c.safeArgs run.oracle cs.sems (loopEnv fst E i st) w)
        (fun i st w => body.safeArgs run.oracle cs.sems (loopEnv fst E i st) w)
        (fun i st w => c.denote run.oracle cs.sems (loopEnv fst E i st) w)
        (fun i st w => body.denote run.oracle cs.sems (loopEnv fst E i st) w) mm (i + 1)
        (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
        (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world) :
    MSimAt run bl ⟨loopTestM s a tmc, .loop (loopPreG N a lc la c tmc locs cs) (.slot RX)
        (loopBodyG a lc la body tmb locs cs) :: K, f, h, w, clk, Blocks.any⟩ K
      (LoopPost s la bp locs S fst E)
      (Prot bp n bl.cur.size n s.size varTypes S Wb)
      (if b then
        ⟨(loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
            (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w) mm (i + 1)
            (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
            (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world).val,
          (loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
            (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w) mm (i + 1)
            (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
            (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world).world,
          (Tick.iter (width s)).cost run.costModel + (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).steps +
          (loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E i st) w)
            (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E i st) w) mm (i + 1)
            (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).val
            (body.exec run.oracle cs.sems run.costModel cs.costs tmb.hb (loopEnv fst E (UInt64.ofNat i) st) w).world).steps⟩
      else ⟨st, w, (Tick.iter (width s)).cost run.costModel⟩) (SProt locs Wb) := by
  have := G.room; have := G.base; have := G.size; have hcov := G.cov; have := G.na
  have hf₅ : (f.set RX (bword b)) BP = UInt64.ofNat bp := by
    simp only [Frame.set, show (BP = RX) = False by decide, ite_false]; exact hf
  have hk₅ := Frame.set_keep f (bword b) (show RX < FR by decide)
  have hl8 : Runs run bl (flagLoad tmc a) f h (f.set RX (bword b)) h := by
    rcases G.tmcOk with rfl | ⟨T, rfl⟩
    · have hcb : h (UInt64.ofNat (bp + (a + 16))) = UInt8.ofNat ((if b then 1 else 0) % 256) := by
        obtain ⟨_, hv⟩ := hv
        have hv' : rd h (bp + (a + 16)) 1 = natBytes 1 (if b then 1 else 0) := hv
        simpa [rd, natBytes] using hv'
      exact Runs.congr (Runs.load _ _ _ _ _ _ (acc_off (hcov.mono (by omega) (by simp only [Width.bytes]; omega)) (by omega)
        hf)) (by simp only [eval_slot, hf, ofNat_add_ofNat, Heap.load, hcb]; cases b <;> rfl) rfl
    · exact Runs.congr (Runs.mov _ _ _ _) (by
        rw [eval_slot, word_bool ((wordsRel_one rfl).1 hv)]) rfl
  cases b with
  | false =>
    have hx0 : (f.set RX (bword false)) RX = 0 := by simp [bword]
    exact fun _ hc hs hln => (ReachL.loopTest_false hc hs hln hw hl8 hx0).mono fun _ e => e ▸
      ⟨rfl, by simp, Or.inr ⟨rfl, rfl, by simp, hf₅.trans hf.symm,
        ⟨hacc.congr (fun _ _ => rfl) fun x hx => hk₅ x (G.la_ge hx), henv.2.2.2.2,
          hfe.2.2.keep hk₅⟩, fun _ _ _ => rfl, fun x hx _ => hk₅ x hx, hc, hs, hln⟩⟩
  | true =>
    have hx1 : (f.set RX (bword true)) RX ≠ 0 := by simp [bword]
    obtain ⟨hsb, hsr⟩ := hsafe rfl
    exact (MSimAt.preK (G.iter ih hw hf₅ (hfe.keep hk₅) henv
        (hcnt.congr (fun _ _ => rfl) fun k hk => hk₅ k (G.lc_ge hk)) hsb hsr)
      (fun _ hc hs hln => ReachL.loopTest_true hc hs hln hw hl8 hx1) rfl (hf₅.trans hf.symm) (fun _ _ _ => rfl)
      (fun x hx _ => hk₅ x hx)).of_eq rfl rfl
      (by simp; omega)

/-- One more iteration at the loop head. -/
theorem succ (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) {loopCostModel : CostModel}
    (hloopCostModel : loopCostModel.iter = run.costModel.iter + width s * run.costModel.word) {K : List Kont} {mm i : Nat}
    (hi : i < N)
    (ih : LoopAt run bl cs loopCostModel N c body fst E tmc tmb lc la bp n a locs S Wb K mm (i + 1)) :
    LoopAt run bl cs loopCostModel N c body fst E tmc tmb lc la bp n a locs S Wb K (mm + 1) i := by
  intro st f hh wd clk hf hfe henv hcnt hacc hwd hsafe
  have := G.room; have := G.base; have := G.size; have hcov := G.cov; have := G.na; have hH := G.off_le
  obtain ⟨f₃, h₃, hf₃, hk₃, hout, hcnt₃, hacc₃, hfe₃, henv₃, hhead⟩ :=
    G.enter (K := K) (clk := clk) hwd hf hfe henv hcnt hacc hi
  have hC := G.condS _ st f₃ h₃ wd (.seq (loopTestM s a tmc) :: .loop (loopPreG N a lc la c tmc locs cs) (.slot RX)
    (loopBodyG a lc la body tmb locs cs) :: K) clk (hf₃.trans hf) hfe₃ henv₃ hsafe.1 hwd
  generalize hCV : c.exec run.oracle cs.sems run.costModel cs.costs .copy (loopEnv fst E (UInt64.ofNat i) st) wd = rc at hC
  have hsafe₂ := hsafe.2
  simp only [← Exp.exec_val (calleeSems := cs.sems) (calleeCosts := cs.costs) run.oracle run.costModel (hb := .copy) c,
    ← Exp.exec_world (calleeSems := cs.sems) (calleeCosts := cs.costs) run.oracle run.costModel (hb := .copy) c, hCV,
    ← Exp.exec_val (calleeSems := cs.sems) (calleeCosts := cs.costs) run.oracle run.costModel (hb := tmb.hb) body,
    ← Exp.exec_world (calleeSems := cs.sems) (calleeCosts := cs.costs) run.oracle run.costModel (hb := tmb.hb) body] at hsafe₂
  have hds : Tl.dsz .bool tmc ≤ 1 := by
    rcases G.tmcOk with rfl | ⟨T, rfl⟩
    · exact Nat.le_of_eq (show Ty.bool.size = 1 from rfl)
    · exact Nat.zero_le _
  have hW0 : ∀ j, (false :: false :: noW W).getD j false = false := fun j => by
    match j with
    | 0 | 1 => rfl
    | j + 2 => simp only [List.getD_cons_succ, noW_getD]
  refine (MSimAt.preK (δ := 0)
    (MSimAt.bindKF hC ?_ (fun x hx => ⟨loop_prot false false (by have := hx.1; omega) hx.2.1 InW.noW
      (by omega) (by omega) (by omega) (by omega), hx⟩) (fun x hx => ⟨(hx.noW.push _ _).push _ _, hx⟩)
      fun f₄ m₄ hf₄ hfk₄ hv₄ hm₄ hh₄ => by
      have hk₄ : ∀ i' x, ((loopρ lc la locs).getD i' default).holds x = true → f₄ x = f₃ x :=
        fun i' x hx => hfk₄ x (hfe₃.ge i' x hx) ⟨i', hx, .inl (hW0 i')⟩
      have hm₄' : ∀ x, x < bp + (a + 16) → InLive bl x → m₄ (UInt64.ofNat x) = h₃ (UInt64.ofNat x) :=
        fun x hx => hm₄ x ⟨by omega, by unfold InR; omega, InW.noW (W := true :: true :: W)⟩
      exact G.test ih hh₄ (hf₄.trans (hf₃.trans hf)) (hfe₃.congr hk₄) hv₄
        (henv₃.of_prot (W := true :: true :: W) (G.layout false false)
          (Lay.away G.base (Nat.le_refl _) (by omega)
            (loop_lay G.lay G.lcOk G.laOk G.na false false (Nat.le_refl _) G.base (by omega) G.live)
            (LiveS.loopS G.base G.na (Nat.le_refl _) (by omega) G.live)) hm₄)
        (hcnt₃.congr (fun j hj => hm₄' _ (by omega) (hcov.mono (by omega) (by omega)))
          fun k hk => hk₄ 0 k (G.lc_holds hk))
        (hacc₃.congr (fun j hj => hm₄ _ ⟨by omega, by
          unfold InR; omega,
          InW.noW (W := true :: true :: W)⟩ (hcov.mono (by omega) (by omega))) fun x hx => hk₄ 1 x hx)
        hsafe₂)
    hhead rfl hf₃ (fun x hx hl => hout x (hl.lt64 G.sep) (by have := hx.1; unfold InR; omega))
    (fun x hx _ => hk₃ x hx)).of_eq ?_ ?_ ?_
  · intro hh'; split
    · have hb' := exec_halted run.oracle run.costModel (hb := tmb.hb) (calleeCosts := cs.costs) (hS := cs.halts) body (loopEnv fst E (UInt64.ofNat i) st) _ hh'
      rw [loopExec_halted loopCostModel _ _ (fun _ _ _ h => exec_halted run.oracle run.costModel c _ _ h cs.halts)
        (fun _ _ _ h => exec_halted run.oracle run.costModel body _ _ h cs.halts) _ _ _ _ (by rw [hb']; exact hh'), hb']
    · rfl
  all_goals cases hcv : rc.val <;> simp [loopExec, hcv, hCV, Tick.cost, hloopCostModel] <;> omega

/-- The loop invariant at the loop head, by induction on the remaining iterations. -/
theorem head (G : LoopG run bl cs N c body fst E tmc tmb lc la wc bp n a locs S W Wb) (loopCostModel : CostModel)
    (hloopCostModel : loopCostModel.iter = run.costModel.iter + width s * run.costModel.word) (K : List Kont) :
    ∀ mm i, i + mm = N → LoopAt run bl cs loopCostModel N c body fst E tmc tmb lc la bp n a locs S Wb K mm i := by
  intro mm
  induction mm with
  | zero =>
    intro i hi st f hh wd clk hf hfe henv hcnt hacc hwd _
    have := G.room; have := G.base; have := G.size; have hcov := G.cov; have := G.na
    have hr₁ := cnt_test (run := run) G.lcOk hf hcnt G.hN (by omega)
      (hcov.mono (by omega) (by omega)) (by omega)
    have hx0 : (f.set RX (if i < N then 1 else 0)) RX = 0 := by simp [Frame.set]; omega
    have hpre := Runs.seq hr₁ (Runs.ite_false (c := .slot RX) (e := .skip)
      (t := .seq (cntEnter lc a) (.seq (lowerM c tmc ⟨loopρ lc la locs, a + 17 + s.size, a + 16⟩ cs.targets)
        (loopTestM s a tmc)))
      (by simpa using hx0) (Runs.skip _ _))
    exact fun _ hc hs hln => (ReachL.while_exit hc hs hln hwd hpre.run (by simpa using hx0)).mono fun _ e =>
      e ▸ ⟨rfl, by simp [loopExec], Or.inr ⟨rfl, rfl, by simp [loopExec],
        by simp only; exact Frame.set_ne _ _ (by decide),
        by simp only [loopExec]; exact ⟨hacc.congr (fun _ _ => rfl) fun x hx =>
          hpre.keep x (G.la_ge hx), henv, hfe.keep hpre.keep⟩, fun _ _ _ => rfl,
        fun x hx _ => hpre.keep x hx, hc, hs, hln⟩⟩
  | succ mm ih => exact fun i hi => G.succ hloopCostModel (by omega) (ih (i + 1) (by omega))

end LoopG

end

/-! ## Positions and the carried storage -/

/-- `a` is in the storage of the variable at position `j`. -/
def InAt : List Ty → List SI → Nat → Nat → Prop
  | t :: _, s :: _, 0, a => s.In t a
  | _ :: ts, _ :: S, j + 1, a => InAt ts S j a
  | _, _, _, _ => False

theorem InAt.mem {a : Nat} : ∀ {t : Ty} {varTypes : List Ty} {S : List SI} (m : Mem t varTypes),
    S.length = varTypes.length →
    (InAt varTypes S m.idx a ↔ (S.getD m.idx default).In t a)
  | _, _ :: _, _ :: _, .here, _ => Iff.rfl
  | _, _ :: _, _ :: _, .there m, h => by
    simpa [InAt, Mem.idx] using InAt.mem m (by simpa using h)
  | _, _ :: _, [], _, h => by simp at h

theorem InW.iff {a : Nat} : ∀ {varTypes : List Ty} {S : List SI} {W : List Bool},
    InW varTypes S W a ↔ ∃ j, W.getD j false = true ∧ InAt varTypes S j a
  | [], _, _ => ⟨fun h => h.elim, fun ⟨j, _, h⟩ => by cases j <;> exact h.elim⟩
  | _ :: _, [], _ => ⟨fun h => h.elim, fun ⟨j, _, h⟩ => by cases j <;> exact h.elim⟩
  | t :: ts, s :: S, W => by
    simp only [InW]
    rw [InW.iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨j, h1, h2⟩)
      · exact ⟨0, by rwa [← headD_eq_getD], h2⟩
      · exact ⟨j + 1, by rwa [← tail_getD], h2⟩
    · rintro ⟨j, h1, h2⟩
      cases j with
      | zero => exact Or.inl ⟨by rwa [headD_eq_getD], h2⟩
      | succ j => exact Or.inr ⟨j, by rwa [tail_getD], h2⟩

/-- `a` is in the storage of one of the variables `xs`. -/
def CIn (varTypes : List Ty) (S : List SI) (xs : List Nat) (a : Nat) : Prop := ∃ j ∈ xs, InAt varTypes S j a

theorem InW.selW {varTypes : List Ty} {S : List SI} {W : List Bool} {xs : List Nat} {a : Nat}
    (h : InW varTypes S (selW xs 0 W) a) : InW varTypes S W a ∧ CIn varTypes S xs a := by
  obtain ⟨j, hj, ha⟩ := InW.iff.1 h
  rw [getD_selW, Nat.zero_add] at hj
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hj
  exact ⟨InW.iff.2 ⟨j, hj.1, ha⟩, j, hj.2, ha⟩

/-! ## Fewer writable variables keep the layout -/

section Layout
variable {bp n : Nat}

theorem Single.wle {t : Ty} {l : Loc} {s : SI} {w w' : Bool} (h : Single bp n t l s w)
    (hw : w' = true → w = true) : Single bp n t l s w' :=
  ⟨h.1, h.2.1, fun e => h.2.2.1 (hw e), h.2.2.2⟩

theorem Compat.wle {t t' : Ty} {l l' : Loc} {s s' : SI} {w w' v v' : Bool}
    (h : Compat bp t l s w t' l' s' w') (hv : v = true → w = true) (hv' : v' = true → w' = true) :
    Compat bp t l s v t' l' s' v' :=
  ⟨h.1, h.2.1, h.2.2.1, fun e => h.2.2.2.1 (hv e), fun e => h.2.2.2.2 (hv' e)⟩

theorem CompatAll.wle {t : Ty} {l : Loc} {s : SI} {w v : Bool} (hv : v = true → w = true) :
    ∀ {ts : List Ty} {locs : List Loc} {S : List SI} {W W' : List Bool},
    (∀ i, W'.getD i false = true → W.getD i false = true) →
    CompatAll bp t l s w ts locs S W → CompatAll bp t l s v ts locs S W'
  | _ :: _, _ :: _, _ :: _, W, W', hW, h => by
    refine ⟨h.1.wle hv (fun e => ?_), CompatAll.wle hv (fun i hi => ?_) h.2⟩
    · rw [headD_eq_getD] at e ⊢; exact hW 0 e
    · rw [tail_getD] at hi ⊢; exact hW _ hi
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _, _, _ => trivial

/-- Fewer writable variables keep the layout. -/
theorem Lay.wle : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {W W' : List Bool},
    (∀ i, W'.getD i false = true → W.getD i false = true) →
    Lay bp n varTypes locs S W → Lay bp n varTypes locs S W'
  | [], [], [], _, _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, W, W', hW, hl => by
    have h0 : W'.headD false = true → W.headD false = true := fun e => by
      rw [headD_eq_getD] at e ⊢; exact hW 0 e
    have ht : ∀ i, W'.tail.getD i false = true → W.tail.getD i false = true := fun i hi => by
      rw [tail_getD] at hi ⊢; exact hW _ hi
    exact ⟨hl.1.wle h0, hl.2.1.wle h0 ht, Lay.wle ht hl.2.2⟩
  | [], _ :: _, _, _, _, _, hl => hl.elim
  | [], [], _ :: _, _, _, _, hl => hl.elim
  | _ :: _, [], _, _, _, _, hl => hl.elim
  | _ :: _, _ :: _, [], _, _, _, hl => hl.elim

end Layout

/-! ## The memory after an iteration -/

theorem slice_getD_lt (bs : List UInt8) (o l l' i : Nat) (h : i < l) (h' : l ≤ l') :
    (slice bs o l).getD i 0 = (slice bs o l').getD i 0 := by
  simp [slice, List.getD_eq_getElem?_getD, h, show i < l' by omega]

section
variable {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}

/-- After a loop body, the memory and the frame represent the carried variables' handed-back
values. Each carried variable holds its component of the handed-back value, the tuple at offset `b`
of the bytes `BS`, in its storage or its frame slots. No other live byte outside the running
block's free part changes, and no other variable's slot. A carried slice view keeps its occupancy, so it is still a view of its
extent. -/
theorem carry_rel (layout : FrameLayout bl varTypes ⟨locs, S, W, bp, n⟩) (hok : SlotsOk locs)
    (m : Heap) (f' : Frame) (BS : List UInt8) :
    ∀ {ts : List Ty} (carry : Carry varTypes ts) (b : Nat) (env : Env varTypes) (h : Heap) (f : Frame)
      (vs : (Ty.tup ts).carrier),
      carry.distinct = true → (∀ x ∈ carry.idxs, W.getD x false = true) →
      MEnvRel h bp env locs S → FEnvRel f env locs S →
      Data.reprBytes vs (slice BS b (Ty.tup ts).size) →
      (∀ c ∈ carry.idxs.zip ((tupOffs ts b).zip (ts.map Ty.size)),
        CompAt BS f' m (locs.getD c.1 default) (S.getD c.1 default) c.2.1 c.2.2) →
      (∀ x ∈ carry.idxs, (S.getD x default).ext ≠ none → (carry.set env vs).occsAt x = env.occsAt x) →
      (∀ a, InLive bl a → (a < bp + n ∨ bp + bl.cur.size ≤ a) → ¬ CIn varTypes S carry.idxs a →
        m (UInt64.ofNat a) = h (UInt64.ofNat a)) →
      (∀ i y, (locs.getD i default).holds y = true →
        (i ∉ carry.idxs ∨ (locs.getD i default).isAref = true) → f' y = f y) →
      MEnvRel m bp (carry.set env vs) locs S ∧ FEnvRel f' (carry.set env vs) locs S
  | _, .nil, _, env, h, f, _, _, _, henv, hfe, _, _, _, hm, hfr =>
    ⟨henv.congr fun x hx => have hv := layout.vis hx
      hm x hv.1 hv.2 (fun ⟨_, hj, _⟩ => by simp [Carry.idxs] at hj),
      hfe.congr fun i y hy => hfr i y hy (.inl (by simp [Carry.idxs]))⟩
  | _, .cons (t := t) (ts := ts') x carry, b, env, h, f, vs, hd, hW, henv, hfe, hvs, hc, hx, hm,
      hfr => by
    obtain ⟨v, vs'⟩ := vs
    simp only [Carry.distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hd
    have hl : Lay bp n varTypes locs S W := layout.lay
    have hlen := Lay.length hl
    -- the components
    have hp := pair_repr (u := t) (t := Ty.tup ts') (v, vs') _ hvs
    rw [slice_slice _ _ _ _ _ (by rw [Nat.zero_add]; exact fst_le t (Ty.tup ts')), Nat.add_zero] at hp
    rw [slice_slice BS b (Ty.tup (t :: ts')).size _ _ (sndOff_add_le t (Ty.tup ts'))] at hp
    simp only [Carry.idxs, tupOffs, List.map_cons, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp] at hc
    have hc1 : CompAt BS f' m (locs.getD x.idx default) (S.getD x.idx default) b t.size := by
      have := hc.1; simp only [List.getD_eq_getElem?_getD] at this ⊢; exact this
    -- the memory with only `x` updated
    let m₁ : Heap := fun y => if (S.getD x.idx default).In t y.toNat then m y else h y
    have hm₁ : ∀ a, a < UInt64.size → m₁ (UInt64.ofNat a) =
        if (S.getD x.idx default).In t a then m (UInt64.ofNat a) else h (UInt64.ofNat a) :=
      fun a ha => by simp only [m₁, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha]
    have hout : ∀ a, InLive bl a → (a < bp + n ∨ bp + bl.cur.size ≤ a) →
        ¬ (S.getD x.idx default).In t a → m₁ (UInt64.ofNat a) = h (UInt64.ofNat a) :=
      fun a hl' _ hn => by rw [hm₁ a (hl'.lt64 layout.sep), ite_eq_right hn]
    -- `x` is in memory and its storage holds `v`, or in a frame slot that holds `v`'s word
    obtain ⟨f₁, henv₁, hfe₁, hfr₁⟩ : ∃ f₁ : Frame, MEnvRel m₁ bp (env.set x v) locs S ∧
        FEnvRel f₁ (env.set x v) locs S ∧ ∀ i y, (locs.getD i default).holds y = true →
          (i ∉ carry.idxs ∨ (locs.getD i default).isAref = true) → f' y = f₁ y := by
      cases hk : (locs.getD x.idx default).slot? with
      | none =>
        replace hc1 := (CompAt.mem hk).1 hc1
        have hvr : VarRel m₁ t v (S.getD x.idx default) := by
          refine ⟨slice BS b t.size, hp.1, fun i hi _ => ?_, fun e he => ?_⟩
          · have hi' : i < (S.getD x.idx default).lim t.size := hi
            have hin : (S.getD x.idx default).In t ((S.getD x.idx default).at i) := SI.In_at hi
            have hlt := (layout.live.track hl layout.base x hin).1.lt64 layout.sep
            rw [hm₁ _ hlt, ite_eq_left hin, ← rdS_getD m _ _ i hi', ← hc1]
            exact slice_getD_lt _ _ _ _ _ hi (SI.lim_le _ _)
          · have hocc := hx x.idx (by simp [Carry.idxs]) (by rw [he]; nofun)
            simp only [Carry.set] at hocc
            rw [Carry.set_occsAt_ne carry hd.1, Env.occsAt_set_same, Env.occsAt_get] at hocc
            obtain ⟨_, _, _, hvx⟩ :=
              (henv.get x ((hl.var x).ns_of_ext (by rw [he]; nofun))).1
            exact ViewOK.of_occs (hvx e he) hocc
        refine ⟨f, henv.set_var' x v hl (hW x.idx (by simp [Carry.idxs])) layout.base layout.fits layout.live hout fun _ => hvr,
          hfe.env_congr fun m' hm' => Env.get_set_ne env x m' v fun e => ?_,
          fun i k hk' hi => hfr i k hk' ?_⟩
        · rw [e, Loc.isSlot, hk] at hm'; cases hm'
        · by_cases e : i = x.idx
          · subst e; exact .inr (Loc.isAref_of_holds hk hk')
          · rcases hi with hi | hi
            · exact .inl (by simp [Carry.idxs, hi, e])
            · exact .inr hi
      | some k =>
        obtain ⟨hts, hnw, -⟩ := hfe.get x hk
        let f₁ : Frame := fun y => if (locs.getD x.idx default).holds y then f' y else f y
        have hw : WordsRel t v f₁ k := ⟨_, hp.1, by
          unfold CompAt at hc1; rw [hk, hnw] at hc1
          exact hc1.congr fun y h1 h2 => by
            simp only [f₁, Loc.holds_iff.2 ⟨k, Loc.base?_of_slot? hk, h1, by rw [hnw]; exact h2⟩,
              ↓reduceIte]⟩
        refine ⟨f₁, henv.set_var' x v hl (hW x.idx (by simp [Carry.idxs])) layout.base layout.fits layout.live hout
          fun h' => ?_, FEnvRel.set_slots x v hok hk hw (fun y _ hy => by simp only [f₁, hy]; rfl)
            hfe, fun i y hy hi => ?_⟩
        · unfold Loc.isSlot at h'; rw [hk, hts] at h'; simp at h'
        · by_cases hix : i = x.idx
          · subst hix; simp only [f₁, hy, ↓reduceIte]
          · have hxy : (locs.getD x.idx default).holds y = false := by
              cases e : (locs.getD x.idx default).holds y
              · rfl
              · exact absurd (hok.inj hy e) hix
            simp only [f₁, hxy]
            rcases hi with hi | hi
            · exact hfr i y hy (.inl (by simp [Carry.idxs, hi, hix]))
            · exact hfr i y hy (.inr hi)
    have := carry_rel layout hok m f' BS carry
      (b + fieldOff (Data.shape (t.carrier × (Ty.tup ts').carrier)) 1) (env.set x v) m₁ f₁ vs' hd.2
      (fun y hy => hW y (by simp [Carry.idxs, hy])) henv₁ hfe₁ hp.2 hc.2
      (fun y hy hy' => by
        have := hx y (by simp [Carry.idxs, hy]) hy'
        simp only [Carry.set] at this
        rw [this]
        exact (Env.occsAt_set_ne env x v y (fun e => hd.1 (e ▸ hy))).symm)
      (fun a hl' ha hn => by
        rw [hm₁ a (hl'.lt64 layout.sep)]
        split
        · rfl
        · rename_i hin
          refine hm a hl' ha fun ⟨j, hj, hja⟩ => ?_
          simp only [Carry.idxs, List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact hin ((InAt.mem x hlen.2).1 hja)
          · exact hn ⟨j, hj, hja⟩)
      hfr₁
    simpa only [Carry.set] using this

end

/-! ## The loop -/

section
variable {run : RunSetting}

/-- The facts about slot-resident variables inside a loop's condition, or inside its body in a tail
mode that hands back nothing whole. The counter's variable and the accumulator are slot-resident
only where the term does not address them. -/
theorem SlotHyp.loop {varTypes ts : List Ty} {s u t' : Ty} {N : Nat} {carry : Carry varTypes ts} {init : Atom varTypes s}
    {c : Exp fnSigs (.usize :: s :: varTypes) .bool} {body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))}
    {k : Exp fnSigs (s :: varTypes) u} {tm : Tl} {locs : List Loc} {S : List SI} {env : Env varTypes} {f₀ : Frame}
    (H : SlotHyp (.loop N carry init c body k) tm locs S env f₀) {e' : Exp fnSigs (.usize :: s :: varTypes) t'}
    {tm' : Tl}
    (htm : tm'.vars = [])
    (hna : ∀ i, (Exp.loop N carry init c body k).noAddr i = true → e'.noAddr (i + 2) = true)
    {lc la : Loc} (hla : ∀ k, la.base? = some k → k = FR + slotsIn locs)
    (hlc : ∀ k, lc.base? = some k → k = FR + slotsIn (la :: locs))
    (h0 : lc.isSlot = true → e'.noAddr 0 = true) (h1 : la.isSlot = true → e'.noAddr 1 = true)
    {f : Frame} {env₂ : Env (.usize :: s :: varTypes)} {S₂ : List SI}
    (hfe : FEnvRel f env₂ (lc :: la :: locs) S₂) :
    SlotHyp e' tm' (lc :: la :: locs) S₂ env₂ f := by
  refine ⟨⟨hlc, hla, H.ok⟩, hfe, fun i hi => ⟨?_, by rw [htm]; exact List.not_mem_nil⟩⟩
  match i, hi with
  | 0, hi => exact h0 (by simpa using hi)
  | 1, hi => exact h1 (by simpa using hi)
  | i + 2, hi => exact hna i (H.na i (by simpa using hi)).1

theorem loopTl_ok {varTypes ts : List Ty} {s : Ty} (carry : Carry varTypes ts) {W : List Bool}
    (hW : ∀ x ∈ carry.idxs, W.getD x false = true) (b₁ b₂ : Bool) (locs : List Loc) :
    (loopTl s carry).Ok (b₁ :: b₂ :: selW carry.idxs 0 W) locs := by
  intro c hc
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.of_mem_zip hc).1
  rw [← e, List.getD_cons_succ, List.getD_cons_succ, getD_selW, Nat.zero_add]
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]; exact ⟨hW x hx, hx⟩

theorem accLoc_ok {varTypes : List Ty} {s t u : Ty} {c : Exp fnSigs (.usize :: s :: varTypes) .bool}
    {body : Exp fnSigs (.usize :: s :: varTypes) t} {k : Exp fnSigs (s :: varTypes) u} (locs : List Loc) (n : Nat) :
    AccLoc s (accLoc (Exp.accSlot c body k) locs n s.slotN) n (FR + slotsIn locs) := by
  unfold accLoc; split
  · rename_i h; simp only [Exp.accSlot, Bool.and_eq_true] at h; exact Or.inr ⟨h.1.1.1, rfl⟩
  · exact Or.inl rfl

theorem cntLoc_ok (b : Bool) (locs : List Loc) (a : Nat) : CntLoc (cntLoc b locs a) a (FR + slotsIn locs) := by
  unfold cntLoc; split
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl rfl

/-- Zeroing the counter. -/
theorem cnt_init {lc : Loc} {bp a K : Nat} {f : Frame} {h : Heap} (hlc : CntLoc lc a K)
    (hK : FR ≤ K) (hf : f BP = UInt64.ofNat bp) (hbL : bl.Covers bp (bp + a + 8))
    (hbU : bp + a + 8 ≤ UInt64.size) :
    ∃ f' h', Reaches run bl (cntInit lc a) f h f' h' ∧ f' BP = f BP ∧
      (∀ x, FR ≤ x → lc.slot? ≠ some x → f' x = f x) ∧
      (∀ x, x < UInt64.size → ¬ InR (bp + a) 8 x → h' (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
      CntAt lc bp a f' h' 0 := by
  have hKBP : BP ≠ K := by simp only [FR, BP] at hK ⊢; omega
  rcases hlc with rfl | ⟨-, rfl⟩
  · have hst : Runs run bl (.store .w64 (.slot BP) (UInt64.ofNat a) (.imm 0)) f h f
        (wr h (bp + a) (natBytes 8 (UInt64.ofNat 0).toNat)) :=
      Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (hbL.mono (by omega) (by simp only [Width.bytes]; omega)) (by omega) hf))
        rfl (by simp only [eval_slot, eval_imm, hf, ofNat_add_ofNat]; rw [store64_eq]; rfl)
    refine ⟨f, _, hst.run, rfl, fun _ _ _ => rfl,
      fun x hx hn => wr_out (by simp; omega) hx (by simp; unfold InR at hn; omega), ?_⟩
    show rd _ (bp + a) 8 = _
    have := rd_wr h (bp + a) (natBytes 8 (UInt64.ofNat 0).toNat) (by simp; omega)
    rwa [natBytes_length] at this
  · exact ⟨f.set K 0, h, Reaches.congr (Reaches.mov _ _ _ _) rfl rfl, Frame.set_ne _ _ hKBP,
      fun x _ hx => Frame.set_ne _ _ (fun e => hx (by rw [e]; rfl)), fun _ _ _ => rfl,
      by simp [CntAt, Frame.set]⟩

/-- The initial accumulator: the atom's bytes at the accumulator's offset `n`, or its words in the
accumulator's slots. Only the accumulator and the scratch slots change. -/
theorem acc_init {varTypes : List Ty} {s : Ty} (init : Atom varTypes s) {la : Loc} {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp K : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (hla : AccLoc s la n K)
    (hK : FR + slotsIn locs ≤ K) (hok : SlotsOk locs)
    (layout : FrameLayout bl varTypes ⟨locs, S, W, bp, n⟩) (hroom : n + s.size ≤ bl.cur.size)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S)
    (hfe : FEnvRel f env locs S) (hnh : ∀ m, init = .var m → (S.getD m.idx default).hole = none)
    (hne : ∀ m, init = .var m → (S.getD m.idx default).ext = none) :
    ∃ f' h', Reaches run bl (accInit la init locs) f h f' h' ∧ f' BP = f BP ∧
      (∀ x, FR ≤ x → la.holds x = false → f' x = f x) ∧
      (∀ x, x < UInt64.size → ¬ InR (bp + n) s.size x → h' (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
      AccAt s la bp f' h' (init.denote env) := by
  have hKBP : BP ≠ K := by simp only [FR, BP] at hK ⊢; omega
  have hl : Lay bp n varTypes locs S W := layout.lay
  have hb : bl.cur.base.toNat = bp := layout.base
  have hbn : bp + n + s.size ≤ UInt64.size := by
    have := layout.sep.2 bl.cur List.mem_cons_self; simp only [UInt64.size]; omega
  have hbL : bl.Covers bp (bp + n + s.size) := Blocks.Covers.cur (by omega) (by omega)
  rcases hla with rfl | ⟨hts, rfl⟩
  · obtain ⟨f₁, B, hf₁, hBl, hBr, hr₁⟩ := atomTo_runs (run := run) init (d := n) hl
      (hl.away hb (Nat.le_refl _) hroom layout.live) (by omega) (by omega) hf henv hfe hnh hbL
      (hbL.mono (by omega) (by omega)) hne layout.live layout.sep
    refine ⟨f₁, _, hr₁.run, hf₁ BP (by decide) (by decide), fun x hx _ => hr₁.keep x hx,
      fun x hx hn => wr_out (by omega) hx (by rw [hBl]; unfold InR at hn; omega), ?_⟩
    show Data.reprBytes _ (rd (wr h (bp + n) B) (bp + n) s.size)
    have := rd_wr h (bp + n) B (by omega)
    rw [hBl] at this; rw [this]; exact hBr
  · obtain ⟨f', hr, hfb, hout, hw⟩ := atomSlots_reach (run := run) init K hts hf
      henv hfe hl hnh hne (hbL.mono (by omega) (by omega)) (by omega) layout.live layout.sep
        (by simp only [FR, RP] at hK ⊢; omega) fun m k' _ hk' => Or.inr (by
        have := hok.range m.idx k' (Loc.base?_of_slot? hk')
        obtain ⟨_, hn, _⟩ := hfe.get m hk'
        omega)
    exact ⟨f', h, hr, hfb, fun x hx hx' => hout x hx (by
        have := Loc.holds_false (l := .slot n K s.slotN) rfl hx'; simpa using this),
      fun _ _ _ => rfl, rfl, hw⟩

/-- The tail mode of a loop condition: a slot `T` after the loop variables', or its byte. -/
theorem flagTl_ok {varTypes : List Ty} {s : Ty} (c : Exp fnSigs (.usize :: s :: varTypes) .bool) {locs' : List Loc}
    {W : List Bool} {S : List SI} (hok : SlotsOk locs')
    (hV : ∀ i, (S.getD i default).ext ≠ none → c.VSafe (i + 2) .none = true) :
    c.Conf (flagTl c (FR + slotsIn locs')) = true ∧ (flagTl c (FR + slotsIn locs')).Ok W locs' ∧
      (flagTl c (FR + slotsIn locs')).vars = [] ∧ Tl.dsz .bool (flagTl c (FR + slotsIn locs')) ≤ 1 ∧
      ∀ i, (S.getD i default).ext ≠ none → c.VSafe (i + 2) (flagTl c (FR + slotsIn locs')) = true := by
  unfold flagTl; split
  · rename_i hw
    exact ⟨by rw [c.conf_word _ FR]; exact hw, Tl.Ok.word_top _ hok, rfl, Nat.zero_le _,
      fun i hi => by rw [Exp.VSafe_word]; exact hV i hi⟩
  · exact ⟨c.conf_none, trivial, rfl, Nat.le_of_eq rfl, hV⟩

/-- The tail mode of a loop body: into the slots from `T` after the loop variables', or with the
carried variables in place. -/
theorem bodyTl_ok {varTypes ts : List Ty} {s u : Ty} (carry : Carry varTypes ts) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u) {locs' : List Loc}
    {W : List Bool} {S : List SI} (hS : S.length = varTypes.length) (hok : SlotsOk locs')
    (hCb : body.Conf (loopTl s carry) = true)
    (hW : (loopTl s carry).Ok W locs')
    (hV : ∀ i, (S.getD i default).ext ≠ none → body.VSafe (i + 2) (loopTl s carry) = true) :
    body.Conf (bodyTl carry c body k (FR + slotsIn locs')) = true ∧
      (bodyTl carry c body k (FR + slotsIn locs')).Ok W locs' ∧
      (bodyTl carry c body k (FR + slotsIn locs')).vars = [] ∧
      Tl.dsz (.pair s (.tup ts)) (bodyTl carry c body k (FR + slotsIn locs')) ≤ s.size ∧
      ∀ i, (S.getD i default).ext ≠ none →
        body.VSafe (i + 2) (bodyTl carry c body k (FR + slotsIn locs')) = true := by
  unfold bodyTl; split
  · rename_i hw
    have hwc : body.Conf (.word (FR + slotsIn locs')) = true := by
      rw [body.conf_word _ FR]; simp only [Exp.bodyW, Bool.and_eq_true] at hw; exact hw.1.2
    refine ⟨hwc, Tl.Ok.word_top _ hok, rfl, Nat.zero_le _, fun i hi => ?_⟩
    have hi' : i < varTypes.length := by
      rw [← hS]; refine Nat.lt_of_not_le fun hge => hi ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    simp only [Exp.bodyW, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at hw
    rw [Exp.VSafe_word]
    obtain ⟨⟨⟨⟨-, hts⟩, -⟩, -⟩, hall⟩ := hw
    simp only [List.isEmpty_iff] at hts; subst hts
    have hcs : loopTl s carry = .split s.size [] := by cases carry; rfl
    exact (hall i hi').resolve_left (by rw [← hcs, hV i hi]; decide)
  · exact ⟨hCb, hW, rfl, Nat.le_refl _, hV⟩

/-- A loop body's value in its tail mode: the new accumulator where `bodyLoc` says, and bytes `bs`
whose tuple at `b` holds the carried variables' handed-back values, each where that variable lives.
-/
theorem body_value {varTypes ts : List Ty} {s u : Ty} (carry : Carry varTypes ts) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u) {locs : List Loc}
    {S : List SI} {bp a n : Nat} {lc la : Loc} {v : (Ty.pair s (.tup ts)).carrier} {f' : Frame}
    {h' : Heap}
    (hv : TQ (bodyTl carry c body k (FR + slotsIn (loopρ lc la locs))) bp (a + 17) (loopρ lc la locs)
      (loopS bp a n S) _ v f' h') :
    ∃ (bs : List UInt8) (b : Nat),
      AccAt s (bodyLoc (bodyTl carry c body k (FR + slotsIn (loopρ lc la locs))) a s.slotN) bp f' h' v.1 ∧ Data.reprBytes v.2 (slice bs b (Ty.tup ts).size) ∧
      ∀ c ∈ carry.idxs.zip ((tupOffs ts b).zip (ts.map Ty.size)),
        CompAt bs f' h' (locs.getD c.1 default) (S.getD c.1 default) c.2.1 c.2.2 := by
  unfold bodyTl at hv ⊢
  cases hw : Exp.bodyW c body k <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hv ⊢
  rotate_left
  · -- computed into the slots: no carried variable, the accumulator's words
    simp only [Exp.bodyW, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨-, rfl⟩, hsz⟩, -⟩, -⟩ := hw
    obtain ⟨B, hB, hW⟩ := hv
    have hpr := pair_repr _ B hB
    have hBl := Data.reprBytes_length hB
    have hN : (Ty.pair s (.tup [])).slotN = s.slotN := by unfold Ty.slotN; rw [hsz]
    refine ⟨B, _, ⟨rfl, B, ?_, hN ▸ hW⟩, hpr.2, by simp⟩
    rw [← slice_full B s.size (hBl.trans hsz)]; exact hpr.1
  · -- in memory: the accumulator at `a + 17`, the carried variables in place
    obtain ⟨bs, hbs, hbs0, hbsc⟩ := hv
    have hpr := pair_repr _ bs hbs
    exact ⟨bs, _, show Data.reprBytes _ (rd h' (bp + (a + 17)) s.size) by
      rw [← hbs0]; exact hpr.1, hpr.2, fun c hc => by
      have := hbsc (c.1 + 2, c.2) (by
        simp only [Carry.comps, List.zip_map_left, List.mem_map]; exact ⟨c, hc, rfl⟩)
      simpa only [List.getD_cons_succ] using this⟩

/-- The frame of a loop's condition or body: the loop's frame `shape` with the counter at `lc` and
the accumulator at `la` pushed, the accumulator's bytes at `shape.frameBase + accOffset`, and the
given write permissions and region size. -/
def FrameShape.loopBody (shape : FrameShape) (lc la : Loc) (accOffset : Nat) (writable : List Bool)
    (frameBytes : Nat) : FrameShape :=
  { locations := loopρ lc la shape.locations
    slotInfo := loopS shape.frameBase accOffset shape.frameBytes shape.slotInfo
    writable := writable
    frameBase := shape.frameBase
    frameBytes := frameBytes }

/-- `omega` on goals about a loop condition's or body's frame, whose fields it reads through
`FrameShape.loopBody`. -/
local macro "omega_loop" : tactic =>
  `(tactic| first | omega | (simp only [FrameShape.loopBody] at *; omega))

/-- A slot-resident counter location is chosen only when its flag is set. -/
theorem cntLoc_isSlot {b : Bool} {locs : List Loc} {a : Nat} (h : (cntLoc b locs a).isSlot = true) :
    b = true := by
  unfold cntLoc at h; split at h
  · assumption
  · simp [Loc.isSlot] at h

/-- A slot-resident accumulator location is chosen only when its flag is set. -/
theorem accLoc_isSlot {b : Bool} {locs : List Loc} {n w : Nat} (h : (accLoc b locs n w).isSlot = true) :
    b = true := by
  unfold accLoc at h; split at h
  · assumption
  · simp [Loc.isSlot] at h

/-- A loop condition's tail mode is either memory or a frame slot. -/
theorem flagTl_cases {varTypes : List Ty} (c : Exp fnSigs varTypes .bool) (T : Nat) :
    flagTl c T = .none ∨ ∃ K, flagTl c T = .word K := by
  unfold flagTl; split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- A loop body's new accumulator lies where `BodyLoc` allows: in memory after the accumulator,
or, when the body computes into frame slots, in the slots of a slot-resident accumulator. -/
theorem bodyTl_loc {varTypes ts : List Ty} {s u : Ty} (carry : Carry varTypes ts)
    (c : Exp fnSigs (.usize :: s :: varTypes) .bool) (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts)))
    (k : Exp fnSigs (s :: varTypes) u) (locs : List Loc) (n : Nat) {la lc : Loc}
    (hla : accLoc (Exp.accSlot c body k) locs n s.slotN = la) :
    BodyLoc s la (bodyLoc (bodyTl carry c body k (FR + slotsIn (lc :: la :: locs))) (n + s.size) s.slotN)
      (n + s.size) := by
  unfold bodyTl; split
  · rename_i hw
    have hA : Exp.accSlot c body k = true := by
      simp only [Exp.bodyW, Bool.and_eq_true] at hw; exact hw.1.1.1.1
    rw [← hla]; simp only [accLoc, hA, ↓reduceIte]
    refine Or.inr ⟨FR + slotsIn locs, _, rfl, rfl, ?_⟩
    simp only [slotsIn_cons, Loc.nw]; omega
  · exact Or.inl rfl

/-- A loop with carried variables is a generic loop `LoopG`. Its state is the accumulator and the
carried variables' values, and its environment has the carried variables set. The body either hands
the carried variables back in place or, carrying none, computes into frame slots, and it writes
only them and the counter variable when that is in memory. -/
theorem loopG_of_loop {varTypes ts : List Ty} {s u : Ty} {N : Nat} {carry : Carry varTypes ts} {init : Atom varTypes s}
    {c : Exp fnSigs (.usize :: s :: varTypes) .bool} {body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))}
    {k : Exp fnSigs (s :: varTypes) u} (ihc : MSoundAt run c cs) (ihb : MSoundAt run body cs) {tm : Tl}
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {f₀ : Frame}
    {h₀ : Heap} {w₀ : World}
    (H : MHyp run bl (.loop N carry init c body k) tm shape d env f₀ h₀ w₀ cs)
    (hN : N < UInt64.size) (hd : carry.distinct = true) (hCb : body.Conf (loopTl s carry) = true)
    {la lc : Loc}
    (hla : accLoc (Exp.accSlot c body k) shape.locations shape.frameBytes s.slotN = la)
    (hlc : cntLoc (Exp.cntSlot c body) (la :: shape.locations) (shape.frameBytes + s.size) = lc) :
    LoopG run bl cs N c body Prod.fst (fun st => carry.set env st.2) (flagTl c (FR + slotsIn (lc :: la :: shape.locations)))
      (bodyTl carry c body k (FR + slotsIn (lc :: la :: shape.locations))) lc la (!Exp.cntSlot c body) shape.frameBase shape.frameBytes
      (shape.frameBytes + s.size) shape.locations shape.slotInfo shape.writable (selW carry.idxs 0 shape.writable) := by
  have hmc := Nat.le_max_left c.ownData body.ownData
  have hmb := Nat.le_max_right c.ownData body.ownData
  have hmk := Nat.le_max_left (17 + s.size + max c.ownData body.ownData) k.ownData
  have hl := H.lay; have hR := H.restr
  have hb := H.size; have hbL := H.room; have hbase := H.base
  simp only [Exp.ownData] at hb hbL
  have hV : ∀ i, (shape.slotInfo.getD i default).ext ≠ none →
      c.VSafe (i + 2) .none = true ∧ body.VSafe (i + 2) (loopTl s carry) = true ∧
        (carry.idxs.contains i = true → body.HBx (i + 2) ((carry.after i).map (· + 2)) = true) :=
    fun i hi => by
      have := H.vs i hi
      simp only [Exp.VSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      exact ⟨this.1.1.1.2, this.1.1.2, fun h => this.1.2.resolve_left (by simpa using h)⟩
  have hWc : ∀ i, (noW shape.writable).getD i false = true → shape.writable.getD i false = true := fun i h => by
    simp only [noW, List.getD_eq_getElem?_getD, List.getElem?_map] at h
    cases hw : shape.writable[i]? <;> simp [hw] at h
  have hWb : ∀ i, (selW carry.idxs 0 shape.writable).getD i false = true → shape.writable.getD i false = true := fun i h => by
    rw [getD_selW] at h; simp only [Bool.and_eq_true] at h; exact h.1
  have hlaOk : AccLoc s la shape.frameBytes (FR + slotsIn shape.locations) := hla ▸ accLoc_ok (c := c) (body := body) (k := k) shape.locations shape.frameBytes
  have hlcOk : CntLoc lc (shape.frameBytes + s.size) (FR + slotsIn (la :: shape.locations)) := hlc ▸ cntLoc_ok _ _ _
  have hlay := fun {W' : List Bool} (hW' : ∀ i, W'.getD i false = true → shape.writable.getD i false = true) b₁ b₂ m
    (hm : shape.frameBytes + s.size + 16 ≤ m) => loop_lay (hl.wle hW') hlcOk hlaOk rfl b₁ b₂ hm H.base
      (by omega) H.live
  have hlive := fun (m : Nat) (hm : shape.frameBytes + s.size + 16 ≤ m) (hc : m ≤ bl.cur.size) =>
    LiveS.loopS (m := m) H.base rfl hm hc H.live
  have hna : ∀ i, (Exp.loop N carry init c body k).noAddr i = true →
      c.noAddr (i + 2) = true ∧ body.noAddr (i + 2) = true := by
    intro i h
    simp only [Exp.noAddr, Bool.and_eq_true] at h
    exact h.1
  have hla' : ∀ k', la.base? = some k' → k' = FR + slotsIn shape.locations :=
    fun k' hk => by rcases hlaOk with e | ⟨_, e⟩ <;> rw [e] at hk <;> simp at hk; exact hk.symm
  have hlc' : ∀ k', lc.base? = some k' → k' = FR + slotsIn (la :: shape.locations) :=
    fun k' hk => by rcases hlcOk with e | ⟨-, e⟩ <;> rw [e] at hk <;> simp at hk; exact hk.symm
  have hok' : SlotsOk (lc :: la :: shape.locations) := ⟨hlc', hla', H.sl.ok⟩
  -- the loop variables are slot-resident only where the condition and the body do not address them
  have hcs : lc.isSlot = true → Exp.cntSlot c body = true := fun h => by
    subst hlc; exact cntLoc_isSlot h
  have has : la.isSlot = true → Exp.accSlot c body k = true := fun h => by
    subst hla; exact accLoc_isSlot h
  have hcs' := fun h => by have := hcs h; simp only [Exp.cntSlot, Bool.and_eq_true] at this; exact this
  have has' := fun h => by have := has h; simp only [Exp.accSlot, Bool.and_eq_true] at this; exact this
  -- the counter variable is read-only in the body when it is slot-resident
  have hRb : body.Restr ((!Exp.cntSlot c body) :: true :: selW carry.idxs 0 shape.writable) := by
    cases e : Exp.cntSlot c body
    · exact hR.2.2.1
    · simp only [Exp.cntSlot, Bool.and_eq_true] at e
      exact body.restr_clr (fun j hj hw => by
        match j, hj with
        | j + 1, _ => simpa using hw) e.1.2 e.2 hR.2.2.1
  -- the tail modes of the condition and the body: into the slots after the loop variables', or memory
  have hcT := flagTl_ok c (W := false :: false :: noW shape.writable) hok' fun i hi => (hV i hi).1
  have hbT := bodyTl_ok carry c body k (W := (!Exp.cntSlot c body) :: true :: selW carry.idxs 0 shape.writable)
    H.lay.length.2 hok' hCb
    (loopTl_ok carry hR.1 _ _ _) fun i hi => (hV i hi).2.1
  have hdc := hcT.2.2.2.1; have hdb := hbT.2.2.2.1
  refine ⟨hl, rfl, H.base, H.sep, by omega_loop, H.live, by omega, hN, H.sl.ok, hlaOk, hlcOk, fun h => by simp [hcs h], ?_, ?_,
    fun i st f h w K clk hf hfe henv hs hw => flagTl_hb c _ ▸ ihc.app (shape := shape.loopBody lc la (shape.frameBytes + s.size)
        (false :: false :: noW shape.writable) (shape.frameBytes + s.size + 17 + s.size))
      (d := shape.frameBytes + s.size + 16) ⟨hcT.1, hcT.2.1, hR.2.1,
      H.lawful.1, H.frozen.1, HoleAv.push2 _ _ rfl rfl H.hole fun _ _ h => h.2.2.1,
      hlay hWc false false _ (by omega_loop), by omega_loop,
      Lay.away H.base (Nat.le_refl _) (by omega) (hlay hWc false false _ (Nat.le_refl _))
        (hlive _ (Nat.le_refl _) (by omega)), H.base, H.sep, hf, henv, hs, hw,
      by omega_loop, VS.push2 _ _ rfl rfl hcT.2.2.2.2,
      H.sl.loop hcT.2.2.1 (fun i h => (hna i h).1) hla' hlc' (fun h => (hcs' h).1.1)
        (fun h => (has' h).1.1.2) hfe, hlive (shape.frameBytes + s.size + 17 + s.size) (by omega) (by omega)⟩ K clk,
    fun i st f h w K clk hf hfe henv hs hw => ihb.app
      (shape := shape.loopBody lc la (shape.frameBytes + s.size)
        ((!Exp.cntSlot c body) :: true :: selW carry.idxs 0 shape.writable)
        (shape.frameBytes + s.size + 17 + s.size))
      (d := shape.frameBytes + s.size + 17) ⟨hbT.1, hbT.2.1, hRb, H.lawful.2.1, H.frozen.2.1,
      HoleAv.push2 _ _ rfl rfl H.hole fun _ _ h => h.2.2.2.1, hlay hWb _ true _ (by omega_loop),
      by omega_loop,
      Lay.away H.base (by omega) (by omega) (hlay hWc false false _ (Nat.le_refl _))
        (hlive _ (Nat.le_refl _) (by omega)), H.base, H.sep,
      hf, henv, hs, hw, by omega_loop, VS.push2 _ _ rfl rfl hbT.2.2.2.2,
      H.sl.loop hbT.2.2.1 (fun i h => (hna i h).2) hla' hlc' (fun h => (hcs' h).1.2)
        (fun h => (has' h).1.2) hfe, hlive (shape.frameBytes + s.size + 17 + s.size) (by omega) (by omega)⟩ K clk,
    fun i st w f f' h h' henv hfe hsb hv hm hfk => ?_⟩
  · exact flagTl_cases c _
  · exact bodyTl_loc carry c body k shape.locations shape.frameBytes hla
  -- the body's value: the new accumulator, and the carried variables' handed-back values
  obtain ⟨bs, b, hacc, hvs, hbsc⟩ := body_value carry c body k hv
  refine ⟨hacc, ?_⟩
  rw [← Carry.set_set carry hd env st.2]
  exact carry_rel H.layout H.sl.ok h' f' bs carry b (carry.set env st.2) h f _ hd hR.1 henv hfe hvs
    hbsc
    (fun x hx hxe => carry.exact_step hd hx _ i st.1 _ (by
      rw [Exp.exec_val]
      exact Exp.hbx_exact run.oracle cs.sems body (x + 2) _ ((hV x hxe).2.2 (by simp [hx])) _ _
        (body.safe_of_safeArgs run.oracle _ _ hsb)))
    (fun x hl' hx hn => hm x (loop_prot _ true (by omega) (by unfold InR; omega)
      (fun h2 => hn (InW.selW h2).2) (by omega) (by omega) (by omega) (by omega)) hl')
    fun j k' hk hj => hfk k' (H.sl.ok.holds j k' hk).1 ⟨j + 2, by simpa using hk, by
      rcases hj with hj | hj
      · left; rw [List.getD_cons_succ, List.getD_cons_succ, getD_selW, Nat.zero_add]; simp [hj]
      · right; simpa using hj⟩

theorem MHyp.loopK {varTypes ts : List Ty} {s u : Ty} {N : Nat} {carry : Carry varTypes ts} {init : Atom varTypes s}
    {c : Exp fnSigs (.usize :: s :: varTypes) .bool} {body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))}
    {k : Exp fnSigs (s :: varTypes) u} {tm : Tl} {shape : FrameShape} {d : Nat}
    {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    (H : MHyp run bl (.loop N carry init c body k) tm shape d env f h w cs) :
    ArmOk (.loop N carry init c body k) k tm shape.writable :=
  { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this,
    restr := H.restr.2.2.2, lawful := H.lawful.2.2, frozen := H.frozen.2.2,
    avoids := fun _ _ h => h.2.2.2.2 }

/-- A loop that writes carried variables: the initial accumulator in its bytes or its slots, the
counter zeroed, the loop, in which the body updates the carried variables in place, and then the
continuation. -/
theorem msound_loop {varTypes ts : List Ty} {s u : Ty} (N : Nat) (carry : Carry varTypes ts) (init : Atom varTypes s)
    (c : Exp fnSigs (.usize :: s :: varTypes) .bool) (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts)))
    (k : Exp fnSigs (s :: varTypes) u) (hN : N < UInt64.size) (hd : carry.distinct = true)
    (hCb : body.Conf (loopTl s carry) = true) (ihc : MSoundAt run c cs) (ihb : MSoundAt run body cs)
    (ihk : MSoundAt run k cs) : MSoundAt run (.loop N carry init c body k) cs := by
  refine fun tm shape d env kk f h w clk bl H => ?_
  have hl := H.lay
  have hb := H.size; have hbL := H.room; have hbase := H.base
  simp only [Exp.ownData] at hb hbL
  have hmk := Nat.le_max_right (17 + s.size + max c.ownData body.ownData) k.ownData
  simp only [lowerM]
  generalize hla : accLoc (Exp.accSlot c body k) shape.locations shape.frameBytes s.slotN = la
  generalize hlc : cntLoc (Exp.cntSlot c body) (la :: shape.locations) (shape.frameBytes + s.size) = lc
  have G := loopG_of_loop (run := run) ihc ihb H hN hd hCb hla hlc
  have hH := G.off_le
  -- the initial accumulator
  obtain ⟨f₂, H₁, hr₂, hf₂, hk₂, hm₂, hacc₁⟩ := acc_init (run := run) init G.laOk
    (Nat.le_refl _) H.sl.ok H.layout (by omega) H.bpOk H.envRel H.sl.rel
    (init.noHole fun i H' h' => (H.hole i H' h').1)
    (H.vs.atom init fun i h => by
      simp only [Exp.VSafe, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.1.1)
  have hH₁o : ∀ x, InLive bl x → x < shape.frameBase + shape.frameBytes ∨
      shape.frameBase + bl.cur.size ≤ x → H₁ (UInt64.ofNat x) = h (UInt64.ofNat x) := fun x hl' hx =>
    hm₂ x (hl'.lt64 H.sep) (by unfold InR; omega)
  -- the counter
  obtain ⟨f₃, H₃, hr₃, hf₃, hk₃, hm₃, hcnt⟩ := cnt_init (run := run) G.lcOk
    (by simp only [slotsIn_cons]; omega) (hf₂.trans H.bpOk)
    ((H.cov (m := shape.frameBytes + s.size + 8) (by omega)).1.mono (Nat.le_refl _) (by omega)) (by omega)
  have hacc : AccAt s la shape.frameBase f₃ H₃ (init.denote env) :=
    hacc₁.congr (fun j hj => hm₃ _ (by omega) (by unfold InR; omega))
      fun x hx => hk₃ x (G.la_ge hx) (G.la_ne_lc hx)
  have hfρ₃ : ∀ i x, (shape.locations.getD i default).holds x = true → f₃ x = f x := fun i x hx => by
    have hne := G.slot_ne hx
    have hge := (H.sl.ok.holds i x hx).1
    rw [hk₃ x hge hne.2, hk₂ x hge hne.1]
  have henv₂ : MEnvRel H₃ shape.frameBase (carry.set env (carry.get env)) shape.locations shape.slotInfo := by
    rw [Carry.set_get]
    exact H.envRel.above H.layout fun x hl' hx => by
      rw [hm₃ _ (hl'.lt64 H.sep) (by unfold InR; omega), hH₁o _ hl' hx]
  have hs := H.safe
  simp only [Exp.safeArgs, Exp.safe] at hs
  let loopCostModel : CostModel := { run.costModel with iter := run.costModel.iter + s.words * run.costModel.word }
  have hfe₁ : FEnvRel f₃ (carry.set env (carry.get env)) shape.locations shape.slotInfo := by
    rw [Carry.set_get]; exact H.sl.rel.congr hfρ₃
  have hHL := G.head loopCostModel rfl
    (.seq (lowerM k tm.up ⟨la :: shape.locations, shape.frameBytes + s.size, d⟩ cs.targets) :: kk)
    N 0 (by omega) (init.denote env, carry.get env) f₃ H₃ w (clk + (Tick.loop (width s)).cost run.costModel)
    (hf₃.trans (hf₂.trans H.bpOk)) hfe₁ henv₂ hcnt hacc H.notHalted hs.1
  -- the loop agrees with the value semantics
  rw [bodyTl_hb] at hHL
  have hls := loopExec_sound loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (.cons i (.cons st.1 (carry.set env st.2))) w)
    (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (carry.set env st.2))) w)
    (fun i st w => c.denote run.oracle cs.sems (.cons i (.cons st.1 (carry.set env st.2))) w)
    (fun i st w => body.denote run.oracle cs.sems (.cons i (.cons st.1 (carry.set env st.2))) w) (c.cost run.costModel cs.costs .copy)
    (body.cost run.costModel cs.costs (Hb.of !ts.isEmpty))
    (fun i a w => c.exec_sound (calleeSems := cs.sems) (calleeCosts := cs.costs) run.oracle run.costModel .copy _ w)
    (fun i a w => body.exec_sound (calleeSems := cs.sems) (calleeCosts := cs.costs) run.oracle run.costModel _ _ w) N 0
    (init.denote env, carry.get env) w
  generalize hR₁ : loopExec loopCostModel (fun i st w => c.exec run.oracle cs.sems run.costModel cs.costs .copy (.cons i (.cons st.1 (carry.set env st.2))) w)
    (fun i st w => body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (carry.set env st.2))) w) N 0
    (init.denote env, carry.get env) w = r₁ at hHL hls
  have hWb : ∀ i, (selW carry.idxs 0 shape.writable).getD i false = true → shape.writable.getD i false = true := fun i h => by
    rw [getD_selW] at h; simp only [Bool.and_eq_true] at h; exact h.1
  have hbind := MSimAt.bindF (pf := SProt shape.locations shape.writable) (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u) (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable)
    (r₂ := k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons r₁.val.1 (carry.set env r₁.val.2)) r₁.world) hHL
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh cs.halts)
    (fun x hx => ⟨⟨hx.1, by have := hx.1; unfold InR; omega, fun e => hx.2.2 (InW.selW e).1⟩, hx⟩)
    (fun x hx => ⟨hx.wle hWb, hx⟩)
    (fun f₅ m₄ hf₅ _ hv _ hh => by
      obtain ⟨hacc₅, henv₅, hfeK⟩ := hv
      have hsk : k.safeArgs run.oracle cs.sems (.cons r₁.val.1 (carry.set env r₁.val.2)) r₁.world := by
        rw [hls.val, hls.world]; exact hs.2
      rcases G.laOk with e | ⟨hts, e⟩
      · subst e
        exact .unpush (Nat.le_refl _) (by omega) (ihk.app (H.push H.loopK r₁.val.1
          (Nat.le_refl _) (by omega) (hf₅.trans (hf₃.trans (hf₂.trans H.bpOk))) henv₅ hfeK
          hacc₅ hsk hh) kk _)
      · subst e
        have hna0 : k.noAddr 0 = true := by
          unfold accLoc at hla
          split at hla
          · rename_i hs'; simp only [Exp.accSlot, Bool.and_eq_true] at hs'; exact hs'.2
          · cases hla
        exact .unpush (Nat.le_refl _) (by omega) (ihk.app (H.pushSlot H.loopK r₁.val.1
          (Nat.le_refl _) (by omega) (hf₅.trans (hf₃.trans (hf₂.trans H.bpOk))) henv₅ hfeK hts
          hacc₅.2 hsk hh hna0) kk _))
  refine (MSimAt.tick (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u) (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable) H.notHalted
    (MSimAt.reach H.notHalted hr₂ hf₂
      (fun x hx hl' => hm₂ x (hl'.lt64 H.sep) (by unfold Prot at hx; unfold InR; omega))
      (fun x hx hp => by
        obtain ⟨i, hi, _⟩ := hp
        rw [hk₂ x hx (G.slot_ne hi).1])
    (MSimAt.reach H.notHalted hr₃ hf₃ (fun x hx hl' => by
        rw [hm₃ _ (hl'.lt64 H.sep) (by unfold InR; unfold Prot at hx; omega)])
      (fun x hx hp => by obtain ⟨i, hi, _⟩ := hp; rw [hk₃ x hx (G.slot_ne hi).2])
      (MSimAt.seq_intro H.notHalted hbind)))).of_eq ?_ ?_ ?_
  · simp only [Exp.exec, Tl.hb_up]; rw [hR₁]
  · simp only [Exp.exec, Tl.hb_up]; rw [hR₁]
  · simp only [Exp.exec, Tick.cost, Tl.hb_up]; rw [hR₁]; simp only [width, Ty.words]; omega

end

end Millipede.Flat
