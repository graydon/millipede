module

public import Millipede.Compile.LowerSim

@[expose] public section

/-!
# The memory refinement of atoms, scalars and control

This module proves that the memory lowering of atoms, primitives, `if`, `let`, `Result`
constructors and `match` simulates the evaluation of the term. There is one lemma for each
primitive load or store and one case lemma for each construct, which takes the refinement property
of its subterms as hypotheses, so that `LowerSound.lean` can assemble the cases by induction on
the term.

An atom reads its variable at the variable's own offset in the frame, or through the reference
slot when the variable is a reference. A variable read as an atom has no hole, because the borrow
checker forbids using a lender while an exclusive loan of it is live.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

/-! ## Tail modes under binders -/

@[simp] theorem Tl.up_dsz (tm : Tl) (t : Ty) : tm.up.dsz t = tm.dsz t := by
  cases tm <;> rfl

/-- The tail mode under a binder at location `l` is well formed when it was well formed outside.
The binder is writable when it is slot-resident, and then it sits at the next free slot. -/
theorem Tl.Ok.up {tm : Tl} {W : List Bool} {locs : List Loc} (b : Bool) (l : Loc)
    (hb : l.isSlot = true → b = true) (hl : ∀ k, l.base? = some k → k = FR + slotsIn locs)
    (ha : l.isAref = false) (h : tm.Ok W locs) : tm.up.Ok (b :: W) (l :: locs) := by
  cases tm with
  | none => trivial
  | whole x => exact h
  | split f0 cs =>
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact h c' hc'
  | word k =>
    refine ⟨h.1, by simp only [slotsIn_cons]; have := h.2.1; omega, fun i k' hi => ?_⟩
    cases i with
    | zero =>
      have e := hl k' (by simpa using hi)
      have hs : l.isSlot = true := by
        simp only [List.getD_cons_zero] at hi; cases l <;> simp_all
      exact Or.inr ⟨by have := h.2.1; omega, hb hs, ha⟩
    | succ i => simpa using h.2.2 i k' (by simpa using hi)

theorem Tl.Ok.none (W : List Bool) (locs : List Loc) : Tl.none.Ok W locs := trivial

theorem TQ.up {tm : Tl} {bp d : Nat} {locs : List Loc} {S : List SI} {t : Ty} (l : Loc) (si : SI)
    (v : t.carrier) (f : Frame) (h : Heap) :
    TQ tm.up bp d (l :: locs) (si :: S) t v f h ↔ TQ tm bp d locs S t v f h := by
  cases tm with
  | none => exact Iff.rfl
  | whole x => exact Iff.rfl
  | word k => exact Iff.rfl
  | split f0 cs =>
    simp only [TQ, Tl.up, List.mem_map]
    constructor
    · rintro ⟨bs, h1, h2, h3⟩
      exact ⟨bs, h1, h2, fun c hc => by simpa using h3 (c.1 + 1, c.2) ⟨c, hc, rfl⟩⟩
    · rintro ⟨bs, h1, h2, h3⟩
      exact ⟨bs, h1, h2, fun c ⟨c', hc', e⟩ => by subst e; simpa using h3 c' hc'⟩

@[simp] theorem _root_.Millipede.Exp.conf_none {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : e.Conf .none = true := by
  cases e <;> rfl

/-- Protection below `n` implies protection for code that binds a fresh writable variable at
`n' ≥ n`. -/
theorem Prot.push {bp n n' cap d sz : Nat} {varTypes : List Ty} {S : List SI} {W : List Bool} (s : Ty)
    (m : Nat) (hn : n ≤ n') (hc : n' + s.size ≤ cap) {a : Nat} (ha : Prot bp n cap d sz varTypes S W a) :
    Prot bp (n' + m) cap d sz (s :: varTypes) (⟨bp + n', none, none⟩ :: S) (true :: W) a := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨by omega, h2, ?_⟩
  rintro (⟨_, h5⟩ | h5)
  · rw [SI.In_mk, SI.sz_none rfl] at h5; simp only [InR] at h5; omega
  · exact h3 h5

section
variable {run : RunSetting} {bl : Blocks}

/-! ## Atoms -/

/-- Live storage is covered and does not wrap. -/
theorem SI.Live.covU {free : Nat} {t : Ty} {s : SI} (h : s.Live bl free t)
    (hsep : bl.Sep) : bl.Covers s.A (s.A + s.sz t) ∧ s.A + s.sz t ≤ UInt64.size :=
  ⟨h.1, h.1.le hsep⟩

/-- A byte of a live block of unwrapped blocks is an address. -/
theorem InLive.lt64 {a : Nat} (hsep : bl.Sep) (h : InLive bl a) : a < UInt64.size := h.lt hsep

/-- Writing `B` at `A` leaves every address outside `[A, A + |B|)`. -/
theorem wr_out {h : Heap} {A : Nat} {B : List UInt8} (hb : A + B.length ≤ UInt64.size) {a : Nat}
    (ha : a < UInt64.size) (hout : ¬ (A ≤ a ∧ a < A + B.length)) :
    wr h A B (UInt64.ofNat a) = h (UInt64.ofNat a) :=
  wr_other h A B a ha hb (by omega)

/-- An access at `bp + o`, for a static offset `o`, lies in a live block when `[bp + o, bp + o + b)`
is covered. -/
theorem acc_off {o bp b : Nat} (hL : bl.Covers (bp + o) (bp + o + b))
    (hU : bp + o < UInt64.size) {f : Frame}
    (hf : f BP = UInt64.ofNat bp) :
    bl.Covers ((Operand.slot BP).eval f + UInt64.ofNat o).toNat
      (((Operand.slot BP).eval f + UInt64.ofNat o).toNat + b) := by
  rw [eval_slot, hf, ofNat_add_ofNat]; exact acc_ofNat hL hU

/-- Loading a reference slot gives the address of its value. -/
theorem ptr_load {varTypes : List Ty} {t : Ty} (m : Mem t varTypes) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp o : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) (hρ : locs.getD m.idx default = .ref o)
    (hf : f BP = UInt64.ofNat bp) (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size)
    (hx : x < FR := by decide) :
    Runs run bl (.load .w64 x (.slot BP) (UInt64.ofNat o)) f h
      (f.set x (UInt64.ofNat (S.getD m.idx default).A)) h := by
  have hs : o + 8 ≤ n := by have := (hl.var m).slotLe; rw [hρ] at this; exact this
  refine Runs.congr (Runs.load _ _ _ _ _ _ (acc_off (b := 8) (hnL.mono (by omega) (by omega))
    (by omega) hf) hx) ?_ rfl
  have hp := (henv.get' m).2
  rw [hρ] at hp
  simp only [eval_slot, hf, ofNat_add_ofNat, load64_eq]
  rw [show decodeLE (rd h (bp + o) 8) = _ from hp]

/-- Storing a one-word scalar's word at the scalar's width writes bytes representing its value. -/
theorem store_wordRel {t : Ty} {v : t.carrier} {w : UInt64} (ht : t.wordTy = true)
    (hw : WordRel t v w) (h : Heap) (A : Nat) :
    ∃ B : List UInt8, B.length = t.size ∧ Data.reprBytes v B ∧
      h.store (scalarWidth t.size) (UInt64.ofNat A) w = wr h A B := by
  obtain ⟨B, hB, rfl⟩ := hw
  have hl : B.length = t.size := Data.reprBytes_length hB
  refine ⟨B, hl, hB, ?_⟩
  rcases Ty.wordTy_size ht with ⟨h8, hw8⟩ | ⟨h1, hw1⟩
  · have hB8 : B.length = 8 := hl.trans h8
    rw [hw8, store64_eq, decodeLE_toNat B (by omega)]
    have := natBytes_natOfBytes B
    rw [hB8] at this
    rw [this]
  · have hB1 : B.length = 1 := hl.trans h1
    obtain ⟨b, rfl⟩ : ∃ b, B = [b] := by
      match B, hB1 with
      | [b], _ => exact ⟨b, rfl⟩
    rw [hw1, show decodeLE [b] = b.toUInt64 by simp [decodeLE], store8_eq]; rfl

/-! ## Chunks of slot-resident values -/

/-- `WordsAt`, pointwise: slot `k + j` holds the word of bytes `8j … 8j + 7`. -/
theorem wordsAt_iff {f : Frame} : ∀ {n k : Nat} {B : List UInt8},
    WordsAt f k B n ↔ ∀ j, j < n → f (k + j) = decodeLE ((B.drop (8 * j)).take 8)
  | 0, _, _ => by simp [WordsAt]
  | n + 1, k, B => by
    simp only [WordsAt]
    rw [wordsAt_iff]
    constructor
    · rintro ⟨h0, h1⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        rw [show k + (j + 1) = k + 1 + j by omega, h1 j (by omega), List.drop_drop]
        congr 3; omega
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      rw [show k + 1 + j = k + (j + 1) by omega, h (j + 1) (by omega), List.drop_drop]
      congr 3; omega

theorem chunks_getD : ∀ (B : List UInt8) (n j : Nat), j < n →
    (chunks B n).getD j 0 = decodeLE ((B.drop (8 * j)).take 8)
  | _, n + 1, 0, _ => by simp [chunks]
  | B, n + 1, j + 1, hj => by
    simp only [chunks, List.getD_cons_succ]
    rw [chunks_getD (B.drop 8) n j (by omega), List.drop_drop]; congr 3; omega

/-- The chunks of `8n` bytes read from memory. -/
theorem rd_chunk (h : Heap) (A n j : Nat) (hj : j < n) :
    ((rd h A (8 * n)).drop (8 * j)).take 8 = rd h (A + 8 * j) 8 := by
  have e := rd_slice h A (8 * n) (8 * j) 8 (by omega)
  simpa [slice] using e.symm

/-- Loading `n` chunks of width `w` from `b + o, b + o + 8, …` into the slots from `K`, where the
base slot `b` is below `K`. -/
theorem ldSlots_reach {run : RunSetting} (w : Width) :
    ∀ (n : Nat) {K b o A : Nat} {f : Frame} {h : Heap}, f b = UInt64.ofNat A → b < K →
    (∀ j, j < n → bl.Covers (A + o) (A + o + 8 * j + w.bytes) ∧ A + o + 8 * j < UInt64.size) →
    ∃ f', Reaches run bl (ldSlots w K (.slot b) o n) f h f' h ∧
      (∀ x, (x < K ∨ K + n ≤ x) → f' x = f x) ∧
      ∀ j, j < n → f' (K + j) = h.load w (UInt64.ofNat (A + o + 8 * j))
  | 0, _, _, _, _, f, _, _, _, _ => ⟨f, (Runs.skip f _).run, fun _ _ => rfl, fun _ h => by omega⟩
  | n + 1, K, b, o, A, f, h, hf, hb, hj => by
    have ha : ((Operand.slot b).eval f + UInt64.ofNat o) = UInt64.ofNat (A + o) := by
      rw [eval_slot, hf, ofNat_add_ofNat]
    have hr₁ : Reaches run bl _ _ _ _ _ := Reaches.load (run := run) w K (.slot b) (UInt64.ofNat o) f h
      (by rw [ha]; exact acc_ofNat ((hj 0 (by omega)).1.mono (by omega) (by omega)) (hj 0 (by omega)).2)
    rw [ha] at hr₁
    obtain ⟨f', hr, hout, hval⟩ := ldSlots_reach (run := run) w n (K := K + 1) (b := b)
      (o := o + 8) (A := A) (f := f.set K (h.load w (UInt64.ofNat (A + o)))) (h := h)
      (by rw [Frame.set_ne _ _ (by omega)]; exact hf) (by omega)
      (fun j hj' => by
        have := hj (j + 1) (by omega); exact ⟨this.1.mono (by omega) (by omega), by omega⟩)
    refine ⟨f', Reaches.seq hr₁ hr, fun x hx => ?_, fun j hj' => ?_⟩
    · rw [hout x (by omega), Frame.set_ne _ _ (by omega)]
    · cases j with
      | zero => simp only [Nat.add_zero, Nat.mul_zero]; rw [hout K (by omega)]; simp
      | succ j =>
        rw [show K + (j + 1) = K + 1 + j by omega, hval j (by omega),
          show A + o + 8 * (j + 1) = A + (o + 8) + 8 * j by omega]

/-- Loading the chunks of a slot-resident value from bytes representing it at `b + o`, where the
base slot `b` is below `K`, leaves the slots from `K` holding the value. -/
theorem ldSlots_words {run : RunSetting} {t : Ty} (ht : t.slotTy = true)
    {v : t.carrier} {K b o A : Nat} {f : Frame} {h : Heap} (hf : f b = UInt64.ofNat A)
    (hbK : b < K) (hv : Data.reprBytes v (rd h (A + o) t.size))
    (hL : bl.Covers (A + o) (A + o + t.size))
    (hU : A + o + t.size ≤ UInt64.size) :
    ∃ f', Reaches run bl (ldSlots (scalarWidth t.size) K (.slot b) o t.slotN) f h f' h ∧
      (∀ x, (x < K ∨ K + t.slotN ≤ x) → f' x = f x) ∧ WordsRel t v f' K := by
  rcases Ty.slotTy_cases ht with ⟨h1, hn, hw⟩ | ⟨h8, hn, hw⟩
  · rw [hn, hw]
    obtain ⟨f', hr, hout, hval⟩ := ldSlots_reach (run := run) .w8 1 (K := K) (o := o) (h := h) hf hbK
      (fun j hj => ⟨hL.mono (by omega) (by simp only [Width.bytes]; omega), by omega⟩)
    refine ⟨f', hr, hout, _, hv, ?_⟩
    rw [hn, wordsAt_one (by rw [rd_length]; omega), h1]
    have := hval 0 (by omega)
    simp only [Nat.add_zero, Nat.mul_zero] at this
    rw [this, load8_eq]
  · rw [hw]
    obtain ⟨f', hr, hout, hval⟩ := ldSlots_reach (run := run) .w64 t.slotN (K := K) (o := o) (h := h) hf hbK
      (fun j hj => ⟨hL.mono (by omega) (by simp only [Width.bytes]; omega), by omega⟩)
    refine ⟨f', hr, hout, _, hv, wordsAt_iff.2 fun j hj => ?_⟩
    rw [hval j hj, h8, rd_chunk h _ _ _ hj, load64_eq]

/-- Storing `n` whole-word chunks at `b + o, …` writes `B` when the slots from `K` hold the words
of `B`. -/
theorem stSlots64 {run : RunSetting} {b : Nat} :
    ∀ (n : Nat) {K o A : Nat} {B : List UInt8} {f : Frame} {h : Heap}, f b = UInt64.ofNat A →
    B.length = 8 * n → WordsAt f K B n → bl.Covers (A + o) (A + o + 8 * n) →
    A + o + 8 * n ≤ UInt64.size →
    Runs run bl (stSlots .w64 (.slot b) o K n) f h f (wr h (A + o) B)
  | 0, _, _, _, B, f, h, _, hB, _, _, _ => by
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (by simpa using hB)
    exact Runs.skip f h
  | n + 1, K, o, A, B, f, h, hf, hB, hw, hL, hU => by
    have ha : ((Operand.slot b).eval f + UInt64.ofNat o) = UInt64.ofNat (A + o) := by
      rw [eval_slot, hf, ofNat_add_ofNat]
    have h8 : (B.take 8).length = 8 := by simp; omega
    have hst : h.store .w64 (UInt64.ofNat (A + o)) (f K) = wr h (A + o) (B.take 8) := by
      rw [hw.1, store64_eq, decodeLE_toNat _ (by omega)]
      have := natBytes_natOfBytes (B.take 8)
      rw [h8] at this; rw [this]
    have hr₁ := Runs.store (run := run) .w64 (.slot b) (UInt64.ofNat o) (.slot K) f h
      (by rw [ha]; exact acc_ofNat (hL.mono (by omega) (by simp only [Width.bytes]; omega)) (by omega))
    rw [ha, eval_slot, hst] at hr₁
    have hr₂ := stSlots64 (run := run) (b := b) n (K := K + 1) (o := o + 8) (A := A)
      (B := B.drop 8) (f := f) (h := wr h (A + o) (B.take 8)) hf (by simp; omega) hw.2
      (hL.mono (by omega) (by omega)) (by omega)
    have e : wr (wr h (A + o) (B.take 8)) (A + (o + 8)) (B.drop 8) = wr h (A + o) B := by
      rw [← List.take_append_drop 8 B, wr_append, h8, List.take_append_drop,
        show A + o + 8 = A + (o + 8) by omega]
    exact Runs.seq hr₁ (by rw [e] at hr₂; exact hr₂)

/-- Storing the chunks of a slot-resident value from the slots from `K` that hold it at `b + o`
writes bytes representing it. -/
theorem stSlots_words {run : RunSetting} {t : Ty} (ht : t.slotTy = true)
    {v : t.carrier} {K b o A : Nat} {f : Frame} {h : Heap} (hf : f b = UInt64.ofNat A)
    (hv : WordsRel t v f K) (hL : bl.Covers (A + o) (A + o + t.size))
    (hU : A + o + t.size ≤ UInt64.size) :
    ∃ B, B.length = t.size ∧ Data.reprBytes v B ∧
      Runs run bl (stSlots (scalarWidth t.size) (.slot b) o K t.slotN) f h f (wr h (A + o) B) := by
  obtain ⟨B, hB, hw⟩ := hv
  have hl : B.length = t.size := Data.reprBytes_length hB
  refine ⟨B, hl, hB, ?_⟩
  have ha : ((Operand.slot b).eval f + UInt64.ofNat o) = UInt64.ofNat (A + o) := by
    rw [eval_slot, hf, ofNat_add_ofNat]
  rcases Ty.slotTy_cases ht with ⟨h1, hn, hwd⟩ | ⟨h8, hn, hwd⟩
  · rw [hn, hwd]
    rw [hn, wordsAt_one (by omega)] at hw
    obtain ⟨c, rfl⟩ : ∃ c, B = [c] := by
      match B, (show B.length = 1 by omega) with
      | [c], _ => exact ⟨c, rfl⟩
    have hr₁ := Runs.store (run := run) .w8 (.slot b) (UInt64.ofNat o) (.slot K) f h
      (by rw [ha]; exact acc_ofNat (hL.mono (by omega) (by simp only [Width.bytes]; omega)) (by omega))
    rw [ha, eval_slot, hw, show decodeLE [c] = c.toUInt64 by simp [decodeLE], store8_eq] at hr₁
    exact Runs.seq hr₁ (Runs.skip _ _)
  · rw [hwd]
    exact stSlots64 t.slotN hf (by omega) hw (hL.mono (by omega) (by omega)) (by omega)

/-- Copying `n` slots from `k` to `x` in increasing order, which is correct when the source starts
at or above the destination or lies wholly below it. -/
theorem movSlots_reach {run : RunSetting} :
    ∀ (n : Nat) {x k : Nat} {f : Frame} {h : Heap}, (x ≤ k ∨ k + n ≤ x) →
    ∃ f', Reaches run bl (movSlots x k n) f h f' h ∧ (∀ y, (y < x ∨ x + n ≤ y) → f' y = f y) ∧
      ∀ j, j < n → f' (x + j) = f (k + j)
  | 0, _, _, f, h, _ => ⟨f, (Runs.skip f h).run, fun _ _ => rfl, fun _ h => by omega⟩
  | n + 1, x, k, f, h, hov => by
    obtain ⟨f', hr, hout, hval⟩ := movSlots_reach (run := run) n (x := x + 1)
      (k := k + 1) (f := f.set x (f k)) (h := h) (by omega)
    refine ⟨f', Reaches.seq (Reaches.mov x (.slot k) f h) hr, fun y hy => ?_, fun j hj => ?_⟩
    · rw [hout y (by omega), Frame.set_ne _ _ (by omega)]
    · cases j with
      | zero => simp only [Nat.add_zero]; rw [hout x (by omega)]; simp
      | succ j =>
        rw [show x + (j + 1) = x + 1 + j by omega, hval j (by omega),
          Frame.set_ne _ _ (by omega)]
        congr 1; omega

/-- Writing constant words to the slots from `x`. -/
theorem immSlots_reach {run : RunSetting} :
    ∀ (vs : List UInt64) {x : Nat} {f : Frame} {h : Heap},
    ∃ f', Reaches run bl (immSlots x vs) f h f' h ∧ (∀ y, (y < x ∨ x + vs.length ≤ y) → f' y = f y) ∧
      ∀ j, j < vs.length → f' (x + j) = vs.getD j 0
  | [], _, f, h => ⟨f, (Runs.skip f h).run, fun _ _ => rfl, fun _ h => by simp at h⟩
  | v :: vs, x, f, h => by
    obtain ⟨f', hr, hout, hval⟩ := immSlots_reach (run := run) vs (x := x + 1)
      (f := f.set x v) (h := h)
    refine ⟨f', Reaches.seq (Reaches.mov x (.imm v) f h) hr, fun y hy => ?_, fun j hj => ?_⟩
    · simp only [List.length_cons] at hy
      rw [hout y (by omega), Frame.set_ne _ _ (by omega)]
    · cases j with
      | zero => simp only [Nat.add_zero]; rw [hout x (by omega)]; simp
      | succ j =>
        rw [show x + (j + 1) = x + 1 + j by omega, hval j (by simpa using hj)]
        simp

/-! ## The bytes of frame words -/

/-- The little-endian bytes of `n` frame words from slot `K`. -/
def wordsBytes (f : Frame) : Nat → Nat → List UInt8
  | _, 0 => []
  | K, n + 1 => natBytes 8 (f K).toNat ++ wordsBytes f (K + 1) n

@[simp] theorem wordsBytes_length (f : Frame) : ∀ (K n : Nat), (wordsBytes f K n).length = 8 * n
  | _, 0 => rfl
  | K, n + 1 => by simp [wordsBytes, wordsBytes_length f (K + 1) n]; omega

theorem wordsAt_wordsBytes (f : Frame) : ∀ (K n : Nat), WordsAt f K (wordsBytes f K n) n
  | _, 0 => trivial
  | K, n + 1 => by
    refine ⟨?_, ?_⟩
    · simp only [wordsBytes]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
        decodeLE_natBytes8]
    · simp only [wordsBytes]
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append]
      exact wordsAt_wordsBytes f (K + 1) n

/-- Whole-word bytes held by the frame are its words' bytes. -/
theorem wordsBytes_eq {f : Frame} : ∀ {K n : Nat} {B : List UInt8}, B.length = 8 * n →
    WordsAt f K B n → wordsBytes f K n = B
  | _, 0, B, hl, _ => (List.eq_nil_of_length_eq_zero (by simpa using hl)).symm
  | K, n + 1, B, hl, hw => by
    have h8 : (B.take 8).length = 8 := by simp; omega
    simp only [wordsBytes]
    rw [wordsBytes_eq (B := B.drop 8) (by simp; omega) hw.2, hw.1,
      decodeLE_toNat _ (by omega)]
    have := natBytes_natOfBytes (B.take 8)
    rw [h8] at this; rw [this, List.take_append_drop]

theorem wordsBytes_add (f : Frame) : ∀ (K a b : Nat),
    wordsBytes f K (a + b) = wordsBytes f K a ++ wordsBytes f (K + a) b
  | _, 0, b => by simp [wordsBytes]
  | K, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [wordsBytes, List.append_assoc]
    rw [wordsBytes_add f (K + 1) a b, show K + 1 + a = K + (a + 1) by omega]

/-- The words of a slice of whole words. -/
theorem wordsBytes_slice (f : Frame) (K i j m : Nat) (h : i + j ≤ m) :
    slice (wordsBytes f K m) (8 * i) (8 * j) = wordsBytes f (K + i) j := by
  rw [show m = i + (j + (m - i - j)) by omega, wordsBytes_add, wordsBytes_add]
  simp [slice]

theorem wordsBytes_congr {f f' : Frame} : ∀ {K n : Nat},
    (∀ j, j < n → f' (K + j) = f (K + j)) → wordsBytes f' K n = wordsBytes f K n
  | _, 0, _ => rfl
  | K, n + 1, h => by
    simp only [wordsBytes]
    rw [show f' K = f K from h 0 (by omega), wordsBytes_congr (f := f) fun j hj => by
      rw [show K + 1 + j = K + (j + 1) by omega]; exact h (j + 1) (by omega)]

/-- The low byte of a little-endian word is its first byte. -/
theorem decodeLE_low (b : UInt8) (bs : List UInt8) (hl : bs.length ≤ 7) :
    decodeLE (b :: bs) &&& 255 = b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, decodeLE_toNat _ (by simp; omega)]
  simp only [natOfBytes, UInt8.toNat_toUInt64]
  have := b.toNat_lt; omega

/-- The word of a slot holding a `U64`. -/
theorem word_u64 {v : UInt64} {w : UInt64} (hw : WordRel .u64 v w) : w = v := by
  obtain ⟨B, ⟨_, hB⟩, rfl⟩ := hw
  have hB' : B = natBytes 8 v.toNat := hB
  rw [hB', decodeLE_natBytes8]

/-- The word of a slot holding a size. -/
theorem word_usize {v : Word} {w : UInt64} (hw : WordRel .usize v w) : w = v :=
  word_u64 (v := v) hw

/-- The word of a boolean: `1` or `0`. -/
abbrev bword (b : Bool) : UInt64 := if b then 1 else 0

theorem decode_bool (b : Bool) : decodeLE (natBytes 1 (if b then 1 else 0)) = bword b := by
  cases b <;> rfl

theorem word_bool {v : Bool} {w : UInt64} (hw : WordRel .bool v w) : w = bword v := by
  obtain ⟨B, ⟨_, hB⟩, rfl⟩ := hw
  have hB' : B = natBytes 1 (if v then 1 else 0) := hB
  rw [hB', decode_bool]

theorem decode_u8 (b : UInt8) : decodeLE (natBytes 1 b.toNat) = b.toUInt64 := by
  simp [natBytes, decodeLE, UInt8.ofNat_toNat]

theorem word_u8 {v : UInt8} {w : UInt64} (hw : WordRel .u8 v w) : w = v.toUInt64 := by
  obtain ⟨B, ⟨_, hB⟩, rfl⟩ := hw
  have hB' : B = natBytes 1 v.toNat := hB
  rw [hB', decode_u8]

/-- `atomTo a locs d` writes bytes representing the atom's value at `bp + d`, and only `RT` and `RP`
change in the frame. -/
theorem atomTo_runs {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n d bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
    (hl : Lay bp n varTypes locs S W) (hd : Away bp d t.size varTypes locs S)
    (hbd : bp + d + t.size ≤ UInt64.size) (hbn : bp + n ≤ UInt64.size)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hdL : bl.Covers bp (bp + d + t.size))
    (hnL : bl.Covers bp (bp + n)) (hne : ∀ m, a = .var m → (S.getD m.idx default).ext = none)
    (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f' B, (∀ x, x ≠ RT → x ≠ RP → f' x = f x) ∧ B.length = t.size ∧
      Data.reprBytes (a.denote env) B ∧ Runs run bl (atomTo a locs d) f h f' (wr h (bp + d) B) := by
  cases a with
  | var m =>
    have hsing := hl.var m
    obtain ⟨hcv, hdl⟩ := (hab.var' hl m).covU hsep
    have hlen := hl.length
    have hdj := Away.var m hd hlen.1 hlen.2
    rw [SI.Out_iff] at hdj
    rw [SI.sz_none (hne m rfl)] at hcv hdl hdj
    simp only [atomTo]
    split
    · rename_i o hρ
      have hv := (henv.get m (by rw [hρ]; rfl)).1.exact (hnh m rfl) (hne m rfl)
      have hA : (S.getD m.idx default).A = bp + o := by have := hsing.2.1; rw [hρ] at this; exact this.1
      have hs : o + t.size ≤ n := by have := hsing.slotLe; rw [hρ] at this; exact this
      have hdj1 : Disj d t.size o t.size := by have := hdj.1; rw [hρ] at this; exact this
      obtain ⟨f', hf', hr⟩ := copyB_runs (run := run) (.slot BP) (.slot BP) (by decide)
        (by decide) t.size o d bp bp f h hf hf (by omega) (by omega)
        (by unfold Disj at hdj1; omega) (by rw [← hA]; exact hcv) (hdL.mono (by omega) (by omega))
      refine ⟨f', _, fun x h1 _ => hf' x h1, rd_length _ _ _, ?_, hr⟩
      rw [← hA]; exact hv
    · rename_i o hρ
      have hv := (henv.get m (by rw [hρ]; rfl)).1.exact (hnh m rfl) (hne m rfl)
      have hr₁ := ptr_load (run := run) m RP hl henv hρ hf hnL hbn
      have hdj2 := hdj.2
      have hfP : (f.set RP (UInt64.ofNat (S.getD m.idx default).A)) BP = UInt64.ofNat bp := by
        rw [Frame.set_ne _ _ (by decide)]; exact hf
      obtain ⟨f', hf', hr⟩ := copyB_runs (run := run) (.slot RP) (.slot BP)
        (by decide) (by decide) t.size 0 d (S.getD m.idx default).A bp
        (f.set RP (UInt64.ofNat (S.getD m.idx default).A)) h (by simp) hfP
        (by omega) (by omega) (by unfold Disj at hdj2; omega) (by simpa using hcv)
        (hdL.mono (by omega) (by omega))
      refine ⟨f', _, fun x h1 h2 => (hf' x h1).trans (Frame.set_ne _ _ h2), rd_length _ _ _, ?_,
        Runs.seq hr₁ (by simpa using hr)⟩
      exact hv
    · rename_i o k w hρ
      obtain ⟨hty, hnw, hw⟩ := hfe.get m (k := k) (by rw [hρ]; rfl)
      rw [hρ] at hnw; simp only [Loc.nw_slot] at hnw; subst hnw
      obtain ⟨B, hBl, hBr, hr⟩ := stSlots_words (run := run) (o := d) hty hf hw
        (hdL.mono (by omega) (by omega)) (by omega)
      exact ⟨f, B, fun _ _ _ => rfl, hBl, hBr, hr⟩
    · rename_i o k hρ
      have hv := (henv.get m (by rw [hρ]; rfl)).1.exact (hnh m rfl) (hne m rfl)
      obtain ⟨hFR, hfk⟩ := hfe.aref_addr hρ
      have hdj2 := hdj.2
      obtain ⟨f', hf', hr⟩ := copyB_runs (run := run) (.slot k) (.slot BP)
        (by simp only [ne_eq, Operand.slot.injEq]; simp only [FR, RT] at *; omega) (by decide)
        t.size 0 d (S.getD m.idx default).A bp f h (by rw [eval_slot]; exact hfk) hf
        (by omega) (by omega) (by unfold Disj at hdj2; omega) (by simpa using hcv)
        (hdL.mono (by omega) (by omega))
      exact ⟨f', _, fun x h1 _ => hf' x h1, rd_length _ _ _, hv, by simpa using hr⟩
  | lit v =>
    exact ⟨f, _, fun _ _ _ => rfl, Data.encodeBytes_length v, Data.reprBytes_encode v,
      writeB_runs (.slot BP) _ d bp f h hf
        (by rw [Data.encodeBytes_length]; exact hdL.mono (by omega) (Nat.le_refl _))
        (by rw [Data.encodeBytes_length]; omega)⟩

/-- Loading an atom of a one-word scalar type into any slot `x` gives a word holding its value.
The word is the decoding of the bytes for a variable in memory, the variable's slot for a
slot-resident one, and the `encode` bytes for a literal. -/
theorem atomWord_word {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W) (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hts : t.wordTy = true)
    (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ v, WordRel t (a.denote env) v ∧ Reaches run bl (atomWord a locs x) f h (f.set x v) h := by
  have hw := Ty.wordTy_size hts
  have hsz : ∀ fs, t.data.shape ≠ .prod fs := by
    unfold Ty.wordTy at hts; intro fs he; rw [he] at hts; cases hts
  have hss : ∀ cnt sh, t.data.shape ≠ .slots cnt sh := by
    unfold Ty.wordTy at hts; intro cnt sh he; rw [he] at hts; cases hts
  cases a with
  | var m =>
    have hsing := hl.var m
    obtain ⟨hcv, hdl⟩ := (hab.var' hl m).covU hsep
    simp only [atomWord]
    split
    · rename_i o hρ
      have hvr := (henv.get m (by rw [hρ]; rfl)).1
      have hne := hvr.ext_none hss
      rw [SI.sz_none hne] at hcv hdl
      have hv := hvr.exact (hnh m rfl) hne
      have hA : (S.getD m.idx default).A = bp + o := by have := hsing.2.1; rw [hρ] at this; exact this.1
      refine ⟨_, ⟨_, hv, rfl⟩, Reaches.congr (Reaches.load _ _ _ _ _ _ (acc_off
        (b := (scalarWidth t.size).bytes) (by rw [Ty.wordTy_bytes hts, ← hA]; exact hcv)
        (by rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega) hf)) ?_ rfl⟩
      simp only [Operand.eval, hf, ofNat_add_ofNat]
      rw [← hA]
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, load64_eq, h1]
      · rw [h2, load8_eq, h1]
    · rename_i o hρ
      have hvr := (henv.get m (by rw [hρ]; rfl)).1
      have hne := hvr.ext_none hss
      rw [SI.sz_none hne] at hcv hdl
      have hv := hvr.exact (hnh m rfl) hne
      have hs : o + 8 ≤ n := by have := hsing.slotLe; rw [hρ] at this; exact this
      have hp := (henv.get' m).2
      rw [hρ] at hp
      refine ⟨_, ⟨_, hv, rfl⟩, Reaches.congr (Reaches.seq (Reaches.load _ _ _ _ _ _
        (acc_off (b := 8) (hnL.mono (by omega) (by omega)) (by omega) hf)) (Reaches.load _ _ _ _ _ _ ?_)) ?_ rfl⟩
      · simp only [eval_slot, Frame.set_same, UInt64.add_zero, hf, ofNat_add_ofNat, load64_eq]
        rw [show decodeLE (rd h (bp + o) 8) = _ from hp]
        exact acc_ofNat (by rw [Ty.wordTy_bytes hts]; exact hcv) (by omega)
      · funext y
        simp only [Frame.set, eval_slot, ↓reduceIte, UInt64.add_zero, hf, ofNat_add_ofNat,
          load64_eq]
        rw [show decodeLE (rd h (bp + o) 8) = _ from hp]
        split
        · rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2, load64_eq, h1]
          · rw [h2, load8_eq, h1]
        · rfl
    · rename_i o k w hρ
      obtain ⟨_, _, hwr⟩ := hfe.get m (k := k) (by rw [hρ]; rfl)
      exact ⟨_, (wordsRel_one (Ty.wordTy_slotN hts)).1 hwr, Reaches.mov _ _ _ _⟩
    · rename_i o k hρ
      have hvr := (henv.get m (by rw [hρ]; rfl)).1
      have hne := hvr.ext_none hss
      rw [SI.sz_none hne] at hcv hdl
      have hv := hvr.exact (hnh m rfl) hne
      obtain ⟨-, hfk⟩ := hfe.aref_addr hρ
      refine ⟨_, ⟨_, hv, rfl⟩, Reaches.congr (Reaches.load _ _ _ _ _ _ ?_) ?_ rfl⟩
      · simp only [eval_slot, hfk, UInt64.add_zero]
        exact acc_ofNat (by rw [Ty.wordTy_bytes hts]; exact hcv) (by omega)
      · simp only [eval_slot, hfk, UInt64.add_zero]
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, load64_eq, h1]
        · rw [h2, load8_eq, h1]
  | lit v =>
    exact ⟨_, ⟨_, Data.reprBytes_encode v, rfl⟩, Reaches.mov _ _ _ _⟩

/-- `atomWord` into a scratch slot changes only scratch slots. -/
theorem atomWord_runs {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W) (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hts : t.wordTy = true) (wd : t.carrier → UInt64) (hwd : ∀ v w, WordRel t v w → w = wd v)
    (hx : x < FR) :
    Runs run bl (atomWord a locs x) f h (f.set x (wd (a.denote env))) h := by
  obtain ⟨v, hv, hr⟩ := atomWord_word (run := run) a x hf henv hfe hl hnh hnL hnU
    hts hab hsep
  rw [← hwd _ _ hv]
  exact ⟨hr, Frame.set_keep f _ hx⟩

/-- The atom's word: a `U64` atom loads its value. -/
theorem atomWord_u64 {varTypes : List Ty} (a : Atom varTypes .u64) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none) (hnL : bl.Covers bp (bp + n))
    (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) (hx : x < FR := by decide) :
    Runs run bl (atomWord a locs x) f h (f.set x (a.denote env)) h :=
  atomWord_runs a x hf henv hfe hl hnh hnL hnU hab hsep rfl id (fun _ _ hw => word_u64 hw) hx

/-- The atom's word: a size atom loads its value. -/
theorem atomWord_usize {varTypes : List Ty} (a : Atom varTypes .usize) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none) (hnL : bl.Covers bp (bp + n))
    (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) (hx : x < FR := by decide) :
    Runs run bl (atomWord a locs x) f h (f.set x (a.denote env)) h :=
  atomWord_runs a x hf henv hfe hl hnh hnL hnU hab hsep rfl id (fun _ _ hw => word_usize hw) hx

/-- The atom's word: a `Bool` atom loads `1` or `0`. -/
theorem atomWord_bool {varTypes : List Ty} (a : Atom varTypes .bool) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none) (hnL : bl.Covers bp (bp + n))
    (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) (hx : x < FR := by decide) :
    Runs run bl (atomWord a locs x) f h (f.set x (bword (a.denote env))) h :=
  atomWord_runs a x hf henv hfe hl hnh hnL hnU hab hsep rfl bword (fun _ _ hw => word_bool hw) hx

/-- The atom's word: a `U8` atom loads its byte zero-extended. -/
theorem atomWord_u8 {varTypes : List Ty} (a : Atom varTypes .u8) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none) (hnL : bl.Covers bp (bp + n))
    (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) (hx : x < FR := by decide) :
    Runs run bl (atomWord a locs x) f h (f.set x (a.denote env : UInt8).toUInt64) h :=
  atomWord_runs a x hf henv hfe hl hnh hnL hnU hab hsep rfl (fun v : UInt8 => v.toUInt64)
    (fun _ _ hw => word_u8 hw) hx

theorem rp_lt {x : Nat} (h : FR ≤ x) : RP < x := by simp only [FR, RP] at h ⊢; omega

/-- A slot-resident variable lies wholly below a word destination or starts at or above it. -/
theorem Tl.Ok.word_ov {varTypes : List Ty} {t : Ty} {K : Nat} {W : List Bool} {locs : List Loc}
    {env : Env varTypes} {f : Frame} (hk : (Tl.word K).Ok W locs) (hfe : FEnvRel f env locs S) (m : Mem t varTypes)
    {k : Nat} (h : (locs.getD m.idx default).slot? = some k) : K ≤ k ∨ k + t.slotN ≤ K := by
  obtain ⟨_, hn, _⟩ := hfe.get m h
  rcases hk.2.2 m.idx k (Loc.base?_of_slot? h) with h1 | ⟨h1, _⟩
  · right; omega
  · left; exact h1

/-- A form of `atomSlots_reach` that needs only the source variable's words instead of the whole
frame relation, and keeps every slot outside the destination except `RP`. -/
theorem atomSlots_reach' {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hts : t.slotTy = true) (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S)
    (hfe : ∀ m k, a = .var m → (locs.getD m.idx default).slot? = some k →
      t.slotTy = true ∧ (locs.getD m.idx default).nw = t.slotN ∧ WordsRel t (env.get m) f k)
    (hfa : ∀ m o k, a = .var m → locs.getD m.idx default = .aref o k →
      f k = UInt64.ofNat (S.getD m.idx default).A)
    (hl : Lay bp n varTypes locs S W)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hne : ∀ m, a = .var m → (S.getD m.idx default).ext = none)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hx : RP < x)
    (hov : ∀ m k, a = .var m → (locs.getD m.idx default).slot? = some k → x ≤ k ∨ k + t.slotN ≤ x) :
    ∃ f', Reaches run bl (atomSlots a locs x t.slotN) f h f' h ∧ f' BP = f BP ∧
      (∀ y, y ≠ RP → (y < x ∨ x + t.slotN ≤ y) → f' y = f y) ∧ WordsRel t (a.denote env) f' x := by
  cases a with
  | var m =>
    have hsing := hl.var m
    obtain ⟨hcv, hdl⟩ := (hab.var' hl m).covU hsep
    rw [SI.sz_none (hne m rfl)] at hcv hdl
    simp only [atomSlots]
    split
    · rename_i o hρ
      have hv := (henv.get m (by rw [hρ]; rfl)).1.exact (hnh m rfl) (hne m rfl)
      have hA : (S.getD m.idx default).A = bp + o := by have := hsing.2.1; rw [hρ] at this; exact this.1
      rw [hA] at hv hcv hdl
      obtain ⟨f', hr, hout, hw⟩ := ldSlots_words (run := run) (K := x) (b := BP)
        hts hf (by simp only [RP, BP] at hx ⊢; omega) hv (by omega) (by omega)
      exact ⟨f', hr, hout BP (Or.inl (by simp only [RP, BP] at hx ⊢; omega)),
        fun y _ hy => hout y hy, hw⟩
    · rename_i o hρ
      have hv := (henv.get m (by rw [hρ]; rfl)).1.exact (hnh m rfl) (hne m rfl)
      have hr₁ := ptr_load (run := run) m RP hl henv hρ hf hnL hnU
      obtain ⟨f', hr, hout, hw⟩ := ldSlots_words (run := run) (K := x) (b := RP)
        (o := 0) (A := (S.getD m.idx default).A)
        (f := f.set RP (UInt64.ofNat (S.getD m.idx default).A)) hts (Frame.set_same _ _ _)
        (by simp only [RP] at hx ⊢; omega) (by rw [Nat.add_zero]; exact hv) (by omega)
        (by omega)
      refine ⟨f', Reaches.seq hr₁.run hr, ?_, fun y hy hy' => ?_, hw⟩
      · rw [hout BP (Or.inl (by simp only [RP, BP] at hx ⊢; omega)), Frame.set_ne _ _ (by decide)]
      · rw [hout y hy', Frame.set_ne _ _ hy]
    · rename_i o k w hρ
      obtain ⟨_, hnw, B, hB, hw⟩ := hfe m k rfl (by rw [hρ]; rfl)
      rw [hρ] at hnw; simp only [Loc.nw_slot] at hnw; subst hnw
      rw [Nat.min_self]
      obtain ⟨f', hr, hout, hval⟩ := movSlots_reach (run := run) t.slotN
        (x := x) (k := k) (f := f) (h := h) (by have := hov m k rfl (by rw [hρ]; rfl); omega)
      refine ⟨f', hr, hout BP (Or.inl (by simp only [RP, BP] at hx ⊢; omega)),
        fun y _ hy => hout y hy, B, hB, wordsAt_iff.2 fun j hj => ?_⟩
      rw [hval j hj]; exact wordsAt_iff.1 hw j hj
    · rename_i o k hρ
      have hv := (henv.get m (by rw [hρ]; rfl)).1.exact (hnh m rfl) (hne m rfl)
      have hr₁ : Reaches run bl _ _ _ _ _ := Reaches.mov (run := run) RP (.slot k) f h
      rw [eval_slot, hfa m o k rfl hρ] at hr₁
      obtain ⟨f', hr, hout, hw⟩ := ldSlots_words (run := run) (K := x) (b := RP)
        (o := 0) (A := (S.getD m.idx default).A)
        (f := f.set RP (UInt64.ofNat (S.getD m.idx default).A)) hts (Frame.set_same _ _ _)
        (by simp only [RP] at hx ⊢; omega) (by rw [Nat.add_zero]; exact hv) (by omega)
        (by omega)
      refine ⟨f', Reaches.seq hr₁ hr, ?_, fun y hy hy' => ?_, hw⟩
      · rw [hout BP (Or.inl (by simp only [RP, BP] at hx ⊢; omega)), Frame.set_ne _ _ (by decide)]
      · rw [hout y hy', Frame.set_ne _ _ hy]
  | lit v =>
    obtain ⟨f', hr, hout, hval⟩ := immSlots_reach (run := run)
      (chunks (Data.encodeBytes v) t.slotN) (x := x) (f := f) (h := h)
    rw [chunks_length] at hout hval
    refine ⟨f', hr, hout BP (Or.inl (by simp only [RP, BP] at hx ⊢; omega)),
      fun y _ hy => hout y hy, _, Data.reprBytes_encode v, wordsAt_iff.2 fun j hj => ?_⟩
    rw [hval j hj, chunks_getD _ _ _ hj]

/-- Loading the words of an atom of a slot-resident type into the slots from `x ≥ FR` makes those
slots hold its value and leaves every other slot from `FR` on unchanged. A source variable's slots
must start at or above `x` or lie wholly below it. -/
theorem atomSlots_reach {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hts : t.slotTy = true) (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S)
    (hfe : FEnvRel f env locs S) (hl : Lay bp n varTypes locs S W)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hne : ∀ m, a = .var m → (S.getD m.idx default).ext = none)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hx : RP < x)
    (hov : ∀ m k, a = .var m → (locs.getD m.idx default).slot? = some k → x ≤ k ∨ k + t.slotN ≤ x) :
    ∃ f', Reaches run bl (atomSlots a locs x t.slotN) f h f' h ∧ f' BP = f BP ∧
      (∀ y, FR ≤ y → (y < x ∨ x + t.slotN ≤ y) → f' y = f y) ∧ WordsRel t (a.denote env) f' x :=
  have ⟨f', hr, hb, hout, hw⟩ := atomSlots_reach' a x hts hf henv (fun m _ _ hk => hfe.get m hk)
    (fun _ _ _ _ hk => (hfe.aref_addr hk).2) hl hnh hne hnL hnU hab hsep hx hov
  ⟨f', hr, hb, fun y hy => hout y (by simp only [FR, RP] at hy ⊢; omega), hw⟩

/-- `atomSlotsS` copies an atom through the scratch slots, for a source that straddles the
destination. The slots from `x` then hold the atom's value and the other slots from `FR` on are
unchanged. -/
theorem atomSlotsS_reach {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (x : Nat)
    (hts : t.slotTy = true) (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S)
    (hfe : FEnvRel f env locs S) (hl : Lay bp n varTypes locs S W)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hne : ∀ m, a = .var m → (S.getD m.idx default).ext = none)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hx : FR ≤ x) :
    ∃ f', Reaches run bl (atomSlotsS a locs x t.slotN) f h f' h ∧ f' BP = f BP ∧
      (∀ y, FR ≤ y → (y < x ∨ x + t.slotN ≤ y) → f' y = f y) ∧ WordsRel t (a.denote env) f' x := by
  have hcap := Ty.slotN_le hts
  unfold atomSlotsS
  cases ho : a.slotOf locs with
  | none =>
    simp only
    exact atomSlots_reach a x hts hf henv hfe hl hnh hne hnL hnU hab hsep (rp_lt hx) fun m k e hk => by
      subst e; simp only [Atom.slotOf] at ho; rw [ho] at hk; cases hk
  | some k =>
    have hk : ∀ m k', a = .var m → (locs.getD m.idx default).slot? = some k' → k' = k := by
      intro m k' e hk'; subst e; simp only [Atom.slotOf] at ho; rw [ho] at hk'; cases hk'; rfl
    have hFRk : FR ≤ k := by
      cases a with
      | var m =>
        simp only [Atom.slotOf] at ho
        obtain ⟨_, hn, _⟩ := hfe.get m ho
        exact hfe.ge m.idx k (Loc.holds_iff.2 ⟨k, Loc.base?_of_slot? ho, Nat.le_refl _, by
          rw [hn]; have := Ty.slotN_pos hts; omega⟩)
      | lit v => simp [Atom.slotOf] at ho
    simp only
    split
    · rename_i hc
      exact atomSlots_reach a x hts hf henv hfe hl hnh hne hnL hnU hab hsep (rp_lt hx)
        fun m k' e hk' => by rw [hk m k' e hk']; exact hc
    · obtain ⟨f₁, hr₁, hb₁, hout₁, hw₁⟩ := atomSlots_reach a REXT hts hf henv hfe hl hnh hne hnL hnU hab hsep
        (by decide) fun m k' e hk' => by rw [hk m k' e hk']; left; simp only [FR, REXT] at hFRk ⊢; omega
      obtain ⟨f₂, hr₂, hout₂, hval₂⟩ := movSlots_reach (run := run) t.slotN
        (x := x) (k := REXT) (f := f₁) (h := h)
        (by right; simp only [FR, REXT, SLOT_CAP] at hx hcap ⊢; omega)
      have hBx : BP < x := by simp only [FR, BP] at hx ⊢; omega
      have hRy : ∀ y, FR ≤ y → REXT + t.slotN ≤ y := fun y hy => by
        simp only [FR, REXT, SLOT_CAP] at hy hcap ⊢; omega
      refine ⟨f₂, Reaches.seq hr₁ hr₂, by rw [hout₂ BP (Or.inl hBx), hb₁],
        fun y hy hy' => by rw [hout₂ y hy', hout₁ y hy (Or.inr (hRy y hy))], ?_⟩
      obtain ⟨B, hB, hw⟩ := hw₁
      exact ⟨B, hB, wordsAt_iff.2 fun j hj => by rw [hval₂ j hj]; exact wordsAt_iff.1 hw j hj⟩

/-! ## Cases -/

/-- An atom conforms to tail mode `whole x` only when it is the variable `x`. The proof unfolds
`Exp.Conf`, because `simp` over its equations is slow. -/
theorem _root_.Millipede.Exp.conf_atom_whole {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} {a : Atom varTypes t} {x : Nat}
    (h : (Exp.atom (fnSigs := fnSigs) a).Conf (.whole x) = true) : ∃ m, a = .var m ∧ m.idx = x := by
  cases a with
  | var m => exact ⟨m, rfl, beq_iff_eq.mp h⟩
  | lit v => exact absurd h Bool.false_ne_true

/-- A slot-resident binder has a slot-resident type. -/
theorem _root_.Millipede.Ty.slotTy_of_bind {varTypes : List Ty} {s t : Ty} {e : Exp fnSigs (s :: varTypes) t}
    (h : e.slotBind = true) : s.slotTy = true := by
  simp only [Exp.slotBind, Bool.and_eq_true] at h; exact h.1.1

/-- An atom is copied to the destination, or in tail mode `whole x` it is the variable `x` itself,
which is already in place. -/
theorem msound_atom {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) : MSoundAt run (.atom a) cs := by
  refine fun tm shape d env k f h w c bl H => ?_
  have hb := H.size; have hbL := H.room; have hdn := H.dn; have hd := H.away
  simp only [Exp.ownData] at hb hbL
  have hne := H.vs.atom a fun i h => by simpa [Exp.VSafe] using h
  cases tm with
  | none =>
    simp only [Tl.dsz] at hdn hd ⊢
    obtain ⟨f', B, hf', hBl, hBr, hr⟩ := atomTo_runs (run := run) a H.lay hd
      (by omega) (by omega) H.bpOk H.envRel H.sl.rel (a.noHole H.hole)
      (H.inSpan.mono (Nat.le_refl _) (by omega)) H.inSpan hne H.live H.sep
    refine MSimAt.tick_done H.notHalted hr rfl rfl (hf' BP (by decide) (by decide))
      (by show Data.reprBytes _ (rd _ _ t.size); rw [← hBl, rd_wr _ _ _ (by omega)]; exact hBr)
      (fun x hx hl => wr_out (by omega) (hl.lt H.sep) (by unfold Prot InR at hx; omega))
  | whole x =>
    obtain ⟨m, rfl, rfl⟩ := Exp.conf_atom_whole H.conf
    refine MSimAt.tick_done H.notHalted (Runs.skip f h) rfl rfl rfl ?_
      (fun _ _ _ => rfl)
    exact (H.envRel.get m (H.sl.ns_of_tm (by simp [Tl.vars]))).1.exact
      ((H.lay.var m).2.2.1 H.tmOk) (hne m rfl)
  | split f0 cs => exact absurd H.conf (by cases a <;> exact Bool.false_ne_true)
  | word K =>
    have hts : t.slotTy = true := H.conf
    obtain ⟨f', hr, hfb, hout, hv⟩ := atomSlots_reach (run := run) a K hts H.bpOk
      H.envRel H.sl.rel H.lay (a.noHole H.hole) hne H.inSpan H.noWrap H.live H.sep (rp_lt H.tmOk.1)
      fun m k e hk => by subst e; exact H.tmOk.word_ov H.sl.rel m hk
    simp only [lowerM]
    exact MSimAt.tick_word H.notHalted hr rfl rfl hfb
      (fun y hy hy' => hout y hy (Or.inl hy')) hv
      fun x hx => SProt.lt_word H.tmOk hx

/-! ## Tail modes of the constructs -/

theorem conf_leaf {varTypes : List Ty} {t : Ty} {e : Exp fnSigs varTypes t} {tm : Tl} (hC : e.Conf tm = true)
    (hl : ∀ tm', tm' ≠ Tl.none → e.Conf tm' = false) : tm = .none := by
  cases tm with
  | none => rfl
  | whole _ | split _ _ => rw [hl _ (fun h => by cases h)] at hC; cases hC
  | word k => rw [hl _ (fun h => by cases h)] at hC; cases hC

/-- A leaf construct that computes a one-word scalar has the refinement property when its lowered
code simulates `exec` in tail mode `none` and in tail mode `word K`, in which it writes its word
straight into slot `K`, since it conforms to no other tail mode. -/
theorem MSoundAt.leafW {varTypes : List Ty} {t : Ty} {e : Exp fnSigs varTypes t}
    (H : ∀ (shape : FrameShape) (dest : Nat) (env : Env varTypes) (k : List Kont)
      (frame : Frame) (heap : Heap) (world : World) (clock : Nat) (bl : Blocks),
      MHyp run bl e .none shape dest env frame heap world cs →
      MSimAt run bl ⟨lowerM e .none (shape.code dest) cs.targets, k, frame, heap, world,
          clock, Blocks.any⟩ k
        (TQ .none shape.frameBase dest shape.locations shape.slotInfo t)
        (Prot shape.frameBase shape.frameBytes bl.cur.size dest t.size varTypes shape.slotInfo shape.writable)
        (e.exec run.oracle cs.sems run.costModel cs.costs .copy env world) (SProt shape.locations shape.writable))
    (HW : ∀ (K : Nat) (shape : FrameShape) (dest : Nat) (env : Env varTypes)
      (k : List Kont) (frame : Frame) (heap : Heap) (world : World) (clock : Nat) (bl : Blocks),
      MHyp run bl e (.word K) shape dest env frame heap world cs →
      MSimAt run bl ⟨lowerM e (.word K) (shape.code dest) cs.targets, k, frame, heap,
          world, clock, Blocks.any⟩ k
        (TQ (.word K) shape.frameBase dest shape.locations shape.slotInfo t)
        (Prot shape.frameBase shape.frameBytes bl.cur.size dest 0 varTypes shape.slotInfo shape.writable)
        (e.exec run.oracle cs.sems run.costModel cs.costs .copy env world) (SProt shape.locations shape.writable))
    (hleaf : ∀ x f0 cs, e.Conf (.whole x) = false ∧ e.Conf (.split f0 cs) = false := by
      intro x f0 cs; exact ⟨rfl, rfl⟩) : MSoundAt run e cs :=
  fun tm shape dest env k frame heap world clock bl Hm => by
    cases tm with
    | none => exact H shape dest env k frame heap world clock bl Hm
    | word K => exact HW K shape dest env k frame heap world clock bl Hm
    | whole x => have := Hm.conf; rw [(hleaf x 0 []).1] at this; cases this
    | split f0 cs => have := Hm.conf; rw [(hleaf 0 f0 cs).2] at this; cases this

/-- A leaf construct, which conforms only to tail mode `none`, has the refinement property when its
lowered code simulates `exec` in that mode. -/
theorem MSoundAt.leaf {varTypes : List Ty} {t : Ty} {e : Exp fnSigs varTypes t}
    (H : ∀ (shape : FrameShape) (dest : Nat) (env : Env varTypes) (k : List Kont)
      (frame : Frame) (heap : Heap) (world : World) (clock : Nat) (bl : Blocks),
      MHyp run bl e .none shape dest env frame heap world cs →
      MSimAt run bl ⟨lowerM e .none (shape.code dest) cs.targets, k, frame, heap, world,
          clock, Blocks.any⟩ k
        (TQ .none shape.frameBase dest shape.locations shape.slotInfo t)
        (Prot shape.frameBase shape.frameBytes bl.cur.size dest t.size varTypes shape.slotInfo shape.writable)
        (e.exec run.oracle cs.sems run.costModel cs.costs .copy env world) (SProt shape.locations shape.writable))
    (hleaf : ∀ tm', tm' ≠ Tl.none → e.Conf tm' = false := by
      intro tm' h'; cases tm' <;> first | rfl | exact absurd rfl h') : MSoundAt run e cs :=
  fun tm shape dest env k frame heap world clock bl Hm => by
    obtain rfl := conf_leaf Hm.conf hleaf; exact H shape dest env k frame heap world clock bl Hm

/-- The frame under one more binder, a writable variable of type `s` owned in memory at offset
`offset`, which ends the frame. This is data, computed from the enclosing frame. -/
def FrameShape.pushOwn (shape : FrameShape) (s : Ty) (offset : Nat) : FrameShape :=
  { locations := .own offset :: shape.locations
    slotInfo := ⟨shape.frameBase + offset, none, none⟩ :: shape.slotInfo
    writable := true :: shape.writable
    frameBase := shape.frameBase
    frameBytes := offset + s.size }

/-- The frame under one more binder, a writable slot-resident variable of type `s` whose value is
in the frame slots after the enclosing frame's and whose bytes are reserved at offset `offset`.
This is data, computed from the enclosing frame. -/
def FrameShape.pushSlot (shape : FrameShape) (s : Ty) (offset : Nat) : FrameShape :=
  { locations := .slot offset (FR + slotsIn shape.locations) s.slotN :: shape.locations
    slotInfo := ⟨shape.frameBase + offset, none, none⟩ :: shape.slotInfo
    writable := true :: shape.writable
    frameBase := shape.frameBase
    frameBytes := offset + s.size }

section
variable {varTypes : List Ty} {u : Ty} {e₀ : Exp fnSigs varTypes u} {tm : Tl} {shape : FrameShape}
  {dest : Nat} {env : Env varTypes} {frame₀ : Frame} {heap₀ : Heap} {world : World}

/-- The hypotheses pass from `e₀` to a continuation `k` in the same context, with environment
`env'`, frame slots `frame` and memory `heap`. -/
theorem MHyp.cont (H : MHyp run bl e₀ tm shape dest env frame₀ heap₀ world cs) {k : Exp fnSigs varTypes u}
    (A : SubOk e₀ k tm shape.writable) {env' : Env varTypes} {frame : Frame} {heap : Heap}
    (basePtr : frame BP = UInt64.ofNat shape.frameBase)
    (heapRep : MEnvRel heap shape.frameBase env' shape.locations shape.slotInfo)
    (frameRep : FEnvRel frame env' shape.locations shape.slotInfo)
    (safe : k.safeArgs run.oracle cs.sems env' world) :
    MHyp run bl k tm shape dest env' frame heap world cs :=
  have := H.size; have := H.room; have := A.mem
  ⟨A.conf, H.tmOk, A.restr, A.lawful, A.frozen, H.hole.sub A.avoids, H.lay, H.dn, H.away, H.base,
    H.sep, basePtr, heapRep, safe, H.notHalted, by omega, H.vs.mono A.vsafe,
    H.sl.sub frameRep fun i h ht => ⟨A.noAddr i h, ht⟩, H.live⟩

/-- The hypotheses pass from `e₀` to a term `k` under one more binder, a fresh writable variable
at offset `offset ≥ shape.frameBytes` holding `v`, in the frame `shape.pushOwn s offset`. -/
theorem MHyp.push (H : MHyp run bl e₀ tm shape dest env frame₀ heap₀ world cs) {s : Ty}
    {k : Exp fnSigs (s :: varTypes) u} (A : ArmOk e₀ k tm shape.writable) {offset : Nat} {env' : Env varTypes}
    {frame : Frame} {heap : Heap} {world' : World} (v : s.carrier)
    (above : shape.frameBytes ≤ offset)
    (room : offset + s.size + k.ownData ≤ bl.cur.size)
    (basePtr : frame BP = UInt64.ofNat shape.frameBase)
    (heapRep : MEnvRel heap shape.frameBase env' shape.locations shape.slotInfo)
    (frameRep : FEnvRel frame env' shape.locations shape.slotInfo)
    (valueRep : Data.reprBytes v (rd heap (shape.frameBase + offset) s.size))
    (safe : k.safeArgs run.oracle cs.sems (.cons v env') world') (running : world'.halted = false) :
    MHyp run bl k tm.up (shape.pushOwn s offset) dest (.cons v env') frame heap world' cs :=
  have := H.dn
  -- `omega` does not look into `shape.pushOwn`, so the arithmetic fields are stated first
  { conf := A.conf, tmOk := H.tmOk.up true _ (fun _ => rfl) (by simp) rfl, restr := A.restr
    lawful := A.lawful, frozen := A.frozen, hole := H.hole.push _ rfl A.avoids
    lay := (H.lay.mono above).push s true (H.live.mono (by omega) (by rw [H.base]; omega)) H.base
      (by omega)
    dn := show dest + tm.up.dsz u ≤ offset + s.size by simp only [Tl.up_dsz]; omega
    away := by simp only [Tl.up_dsz]; exact H.away.push s (by omega)
    bpOk := basePtr, envRel := ⟨(fun _ => VarRel.of_exact valueRep), trivial, heapRep⟩
    safe, notHalted := running
    base := H.base, sep := H.sep
    room := show offset + s.size + k.ownData ≤ bl.cur.size from room
    vs := VS.push _ rfl (H.vs.mono A.vsafe)
    sl := H.sl.push (.own offset) (by simp) ⟨trivial, frameRep⟩ (by simp) A.noAddr
    live := show LiveS bl (shape.frameBase + (offset + s.size)) (s :: varTypes)
        (⟨shape.frameBase + offset, none, none⟩ :: shape.slotInfo) from
      ⟨SI.Live.own H.base (Nat.le_refl _) (by omega),
        H.live.mono (by omega) (by rw [H.base]; omega)⟩ }

/-- The hypotheses pass from `e₀` to a term `k` under a slot-resident binder, in the frame
`shape.pushSlot s offset`: its value `v` is in the frame slots from `FR + slotsIn
shape.locations`, and its bytes are reserved at offset `offset ≥ shape.frameBytes`. -/
theorem MHyp.pushSlot (H : MHyp run bl e₀ tm shape dest env frame₀ heap₀ world cs) {s : Ty}
    {k : Exp fnSigs (s :: varTypes) u} (A : ArmOk e₀ k tm shape.writable) {offset : Nat} {env' : Env varTypes}
    {frame : Frame} {heap : Heap} {world' : World} (v : s.carrier)
    (above : shape.frameBytes ≤ offset)
    (room : offset + s.size + k.ownData ≤ bl.cur.size)
    (basePtr : frame BP = UInt64.ofNat shape.frameBase)
    (heapRep : MEnvRel heap shape.frameBase env' shape.locations shape.slotInfo)
    (frameRep : FEnvRel frame env' shape.locations shape.slotInfo) (slotTy : s.slotTy = true)
    (valueRep : WordsRel s v frame (FR + slotsIn shape.locations))
    (safe : k.safeArgs run.oracle cs.sems (.cons v env') world') (running : world'.halted = false)
    (noAddr : k.noAddr 0 = true) :
    MHyp run bl k tm.up (shape.pushSlot s offset) dest (.cons v env') frame heap world' cs :=
  have := H.dn
  -- `omega` does not look into `shape.pushSlot`, so the arithmetic fields are stated first
  { conf := A.conf, tmOk := H.tmOk.up true _ (fun _ => rfl) (by simp) rfl, restr := A.restr
    lawful := A.lawful, frozen := A.frozen, hole := H.hole.push _ rfl A.avoids
    lay := (H.lay.mono above).pushSlot s true _ _ (H.live.mono (by omega) (by rw [H.base]; omega))
      H.base (by omega)
    dn := show dest + tm.up.dsz u ≤ offset + s.size by simp only [Tl.up_dsz]; omega
    away := by simp only [Tl.up_dsz]; exact H.away.pushL s ⟨rfl, rfl⟩ (by omega)
    bpOk := basePtr, envRel := ⟨(fun h => by rw [slotTy] at h; simp at h), trivial, heapRep⟩
    safe, notHalted := running
    base := H.base, sep := H.sep
    room := show offset + s.size + k.ownData ≤ bl.cur.size from room
    vs := VS.push _ rfl (H.vs.mono A.vsafe)
    sl := H.sl.push _ (by simp) ⟨⟨Nat.le_add_right _ _, slotTy, rfl, valueRep⟩, frameRep⟩
      (fun _ => noAddr) A.noAddr
    live := show LiveS bl (shape.frameBase + (offset + s.size)) (s :: varTypes)
        (⟨shape.frameBase + offset, none, none⟩ :: shape.slotInfo) from
      ⟨SI.Live.own H.base (Nat.le_refl _) (by omega),
        H.live.mono (by omega) (by rw [H.base]; omega)⟩ }

end

section
variable {varTypes : List Ty} {u : Ty} {e₀ : Exp fnSigs varTypes u} {tm : Tl} {W : List Bool}
  {locs : List Loc} {S : List SI} {n d bp : Nat} {env : Env varTypes} {f₀ : Frame} {h₀ : Heap} {w : World}

/-- A simulation under one more binder, as set up by `MHyp.push` or `MHyp.pushSlot`, is a
simulation for the enclosing term. -/
theorem MSimAt.unpush {s : State} {k : List Kont} {r : Out u.carrier} {s' : Ty}
    {n' cap : Nat} {l : Loc} (hnn : n ≤ n') (hc : n' + s'.size ≤ cap)
    (h : MSimAt run bl s k (TQ tm.up bp d (l :: locs) (⟨bp + n', none, none⟩ :: S) u)
      (Prot bp (n' + s'.size) cap d (tm.up.dsz u) (s' :: varTypes) (⟨bp + n', none, none⟩ :: S) (true :: W)) r
      (SProt (l :: locs) (true :: W))) :
    MSimAt run bl s k (TQ tm bp d locs S u) (Prot bp n cap d (tm.dsz u) varTypes S W) r (SProt locs W) :=
  (h.post fun _ _ hq _ => (TQ.up _ _ _ _ _).mp hq).weaken (fun a ha => by
    rw [Tl.up_dsz]; exact Prot.push s' _ hnn hc ha) fun x hx => hx.push l true

end

theorem conf_let {varTypes : List Ty} {s t : Ty} {e₁ : Exp fnSigs varTypes s} {e₂ : Exp fnSigs (s :: varTypes) t} {tm : Tl}
    (h : (Exp.let_ e₁ e₂).Conf tm = true) : e₂.Conf tm.up = true := by
  cases tm with
  | none => exact e₂.conf_none
  | _ => exact h

theorem conf_ite {varTypes : List Ty} {t : Ty} {c : Atom varTypes .bool} {e₁ e₂ : Exp fnSigs varTypes t} {tm : Tl}
    (h : (Exp.ite c e₁ e₂).Conf tm = true) : e₁.Conf tm = true ∧ e₂.Conf tm = true := by
  cases tm with
  | none => exact ⟨e₁.conf_none, e₂.conf_none⟩
  | _ => exact Bool.and_eq_true_iff.mp h

theorem conf_match {varTypes : List Ty} {ε α t : Ty} {s : Atom varTypes (.result ε α)} {eE : Exp fnSigs (ε :: varTypes) t}
    {eO : Exp fnSigs (α :: varTypes) t} {tm : Tl} (h : (Exp.match_ s eE eO).Conf tm = true) :
    eE.Conf tm.up = true ∧ eO.Conf tm.up = true := by
  cases tm with
  | none => exact ⟨eE.conf_none, eO.conf_none⟩
  | _ => exact Bool.and_eq_true_iff.mp h

section
variable {varTypes : List Ty} {ε α t : Ty} {s : Atom varTypes (.result ε α)} {eE : Exp fnSigs (ε :: varTypes) t}
  {eO : Exp fnSigs (α :: varTypes) t} {tm : Tl} {W : List Bool} {locs : List Loc} {S : List SI}
  {n d bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}

theorem MHyp.matchE {shape : FrameShape} (H : MHyp run bl (.match_ s eE eO) tm shape d env f h w cs) :
    ArmOk (.match_ s eE eO) eE tm shape.writable :=
  { conf := (conf_match H.conf).1, restr := H.restr.1, lawful := H.lawful.1, frozen := H.frozen.1,
    avoids := fun _ _ h => h.2.1 }

theorem MHyp.matchO {shape : FrameShape} (H : MHyp run bl (.match_ s eE eO) tm shape d env f h w cs) :
    ArmOk (.match_ s eE eO) eO tm shape.writable :=
  { conf := (conf_match H.conf).2, restr := H.restr.2, lawful := H.lawful.2, frozen := H.frozen.2,
    avoids := fun _ _ h => h.2.2 }

end

/-- The hypotheses pass to the branch that an `if` takes, in a frame that keeps `BP` and the slots
from `FR` on. -/
theorem MHyp.ite {varTypes : List Ty} {t : Ty} {cnd : Atom varTypes .bool} {e₁ e₂ : Exp fnSigs varTypes t} {tm : Tl}
    {shape : FrameShape} {dest : Nat} {env : Env varTypes} {frame frame' : Frame}
    {heap : Heap} {world : World}
    (H : MHyp run bl (.ite cnd e₁ e₂) tm shape dest env frame heap world cs)
    (basePtr : frame' BP = UInt64.ofNat shape.frameBase) (keep : ∀ x, FR ≤ x → frame' x = frame x) :
    MHyp run bl (bif cnd.denote env then e₁ else e₂) tm shape dest env frame' heap world cs := by
  have hC := conf_ite H.conf
  have hs := H.safe; simp only [Exp.safeArgs, Exp.safe] at hs
  cases hc : cnd.denote env <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact H.cont
      { conf := hC.2, restr := H.restr.2, lawful := H.lawful.2, frozen := H.frozen.2,
        avoids := fun _ _ h => h.2.2 } basePtr H.envRel (H.sl.rel.keep keep) (hs.2 hc)
  · exact H.cont
      { conf := hC.1, restr := H.restr.1, lawful := H.lawful.1, frozen := H.frozen.1,
        avoids := fun _ _ h => h.2.1 } basePtr H.envRel (H.sl.rel.keep keep) (hs.1 hc)

/-- An `if` loads its condition into `RT` and then runs the branch it selects. -/
theorem msound_ite {varTypes : List Ty} {t : Ty} (cnd : Atom varTypes .bool) (e₁ e₂ : Exp fnSigs varTypes t)
    (ih₁ : MSoundAt run e₁ cs) (ih₂ : MSoundAt run e₂ cs) : MSoundAt run (.ite cnd e₁ e₂) cs := by
  refine fun tm shape d env k f h w c bl H => ?_
  have hr := atomWord_bool (run := run) cnd RT H.bpOk H.envRel H.sl.rel H.lay
    (cnd.noHole fun i H' h' => (H.hole i H' h').1) H.inSpan H.noWrap H.live H.sep
  have hfc : (f.set RT (bword (cnd.denote env))) BP = UInt64.ofNat shape.frameBase := by
    rw [Frame.set_ne _ _ (by decide)]; exact H.bpOk
  have hA := (show MSoundAt run (bif cnd.denote env then e₁ else e₂) cs by
    cases cnd.denote env <;> assumption).app (H.ite hfc hr.keep) k
      (c + Tick.ite.cost run.costModel)
  revert hA hr hfc; cases hc : cnd.denote env <;> intro hr hfc hA <;>
  exact (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted hr (by rw [hfc, H.bpOk]) (fun _ _ _ => rfl)
    (MSimAt.ite H.notHalted (by simpa [Operand.eval, Frame.set, bword] using hA)))).of_eq
      (by simp [Exp.exec, hc]) (by simp [Exp.exec, hc]) (by simp [Exp.exec, hc, Tick.cost])

/-! ## Scalar results -/

theorem wordRel_u64 (x : UInt64) : WordRel .u64 x x :=
  ⟨natBytes 8 x.toNat, ⟨natBytes_length _ _, rfl⟩, decodeLE_natBytes8 x⟩

theorem wordRel_usize (x : Word) : WordRel .usize x x :=
  ⟨natBytes 8 x.toNat, ⟨natBytes_length _ _, rfl⟩, decodeLE_natBytes8 x⟩

theorem wordRel_bool (b : Bool) : WordRel .bool b (bword b) :=
  ⟨natBytes 1 (if b then 1 else 0), ⟨natBytes_length _ _, rfl⟩, decode_bool b⟩

theorem wordRel_u8 (b : UInt8) : WordRel .u8 b b.toUInt64 :=
  ⟨natBytes 1 b.toNat, ⟨natBytes_length _ _, rfl⟩, decode_u8 b⟩

/-- Storing a `U64` writes its eight bytes. -/
theorem storeOk_u64 (x : UInt64) (h : Heap) (A : Nat) :
    ∃ B : List UInt8, B.length = Ty.u64.size ∧ Data.reprBytes x B ∧
      h.store (scalarWidth Ty.u64.size) (UInt64.ofNat A) x = wr h A B :=
  store_wordRel rfl (wordRel_u64 x) h A

theorem bword_decide (P : Prop) [Decidable P] : (if P then (1 : UInt64) else 0) = bword (decide P) := by
  by_cases h : P <;> simp [h, bword]

theorem bword_ne (P : Prop) [Decidable P] : (if P then (0 : UInt64) else 1) = bword (decide ¬ P) := by
  by_cases h : P <;> simp [h, bword]

/-- The arguments of a term read no variable with a hole. -/
def _root_.Millipede.Args.NoHole {varTypes : List Ty} (S : List SI) : {ps : List Ty} → Args varTypes ps → Prop
  | _, .nil => True
  | _, .cons a as => (∀ m, a = .var m → (S.getD m.idx default).hole = none) ∧ Args.NoHole S as

theorem _root_.Millipede.Args.noHole {varTypes : List Ty} {S : List SI} : {ps : List Ty} → (as : Args varTypes ps) →
    (∀ i H, (S.getD i default).hole = some H → as.Avoids i ⟨true, H.path⟩) → as.NoHole S
  | _, .nil, _ => trivial
  | _, .cons a as, h => ⟨a.noHole fun i H h' => (h i H h').1,
      Args.noHole as fun i H h' => (h i H h').2⟩

/-- The arguments of a term read no variable with an extent, that is, no slice view. -/
def _root_.Millipede.Args.NoExt {varTypes : List Ty} (S : List SI) : {ps : List Ty} → Args varTypes ps → Prop
  | _, .nil => True
  | _, .cons a as => (∀ m, a = .var m → (S.getD m.idx default).ext = none) ∧ Args.NoExt S as

theorem _root_.Millipede.Args.noExt {varTypes : List Ty} {S : List SI} {P : Nat → Bool} (hV : VS S P) :
    {ps : List Ty} → (as : Args varTypes ps) → (∀ i, P i = true → as.mentions i = false) → as.NoExt S
  | _, .nil, _ => trivial
  | _, .cons a as, h => ⟨hV.atom a fun i hi => by
      have := h i hi; simp only [Args.mentions, Bool.or_eq_false_iff] at this; exact this.1,
      Args.noExt hV as fun i hi => by
        have := h i hi; simp only [Args.mentions, Bool.or_eq_false_iff] at this; exact this.2⟩

/-- The loads, the operation and the cost of a primitive, after which the operation's word holds
the primitive's value. -/
theorem prim_spec {varTypes ps : List Ty} {r : Ty} (p : Prim ps r) (args : Args varTypes ps) {locs : List Loc}
    {S : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hl : Lay bp n varTypes locs S W)
    (hnh : args.NoHole S) (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size)
    (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f', Runs run bl (primLoad args locs) f h f' h ∧ f' BP = f BP ∧
      (primCode p [.slot RX, .slot RY]).1.cost run.costModel = p.cost run.costModel ∧
      WordRel r (p.denote (args.denote env)) ((primCode p [.slot RX, .slot RY]).2.1.eval
        ((primCode p [.slot RX, .slot RY]).2.2.1.eval f')
        ((primCode p [.slot RX, .slot RY]).2.2.2.eval f')) := by
  have hfx : ∀ v : UInt64, (f.set RX v) BP = UInt64.ofNat bp := fun v => by
    rw [Frame.set_ne _ _ (by decide)]; exact hf
  have hfex : ∀ v : UInt64, FEnvRel (f.set RX v) env locs S := fun v =>
    hfe.keep (Frame.set_keep f v (by decide))
  have hn : (0xFFFFFFFFFFFFFFFF : UInt64) = -1 := by decide
  cases p <;> rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  all_goals first
    | (refine ⟨_, Runs.seq (atomWord_u64 a RX hf henv hfe hl hnh.1 hnL hnU hab hsep)
          (atomWord_u64 b RY (hfx _) henv (hfex _) hl hnh.2.1 hnL hnU hab hsep),
        by simp [Frame.set], by simp [primCode, Tick.cost, Prim.cost], ?_⟩)
    | (refine ⟨_, Runs.seq (atomWord_bool a RX hf henv hfe hl hnh.1 hnL hnU hab hsep)
          (atomWord_bool b RY (hfx _) henv (hfex _) hl hnh.2.1 hnL hnU hab hsep),
        by simp [Frame.set], by simp [primCode, Tick.cost, Prim.cost], ?_⟩)
    | (refine ⟨_, Runs.seq (atomWord_usize a RX hf henv hfe hl hnh.1 hnL hnU hab hsep)
          (atomWord_usize b RY (hfx _) henv (hfex _) hl hnh.2.1 hnL hnU hab hsep),
        by simp [Frame.set], by simp [primCode, Tick.cost, Prim.cost], ?_⟩)
    | (refine ⟨_, atomWord_u64 a RX hf henv hfe hl hnh.1 hnL hnU hab hsep, by simp [Frame.set],
        by simp [primCode, Tick.cost, Prim.cost], ?_⟩)
    | (refine ⟨_, atomWord_usize a RX hf henv hfe hl hnh.1 hnL hnU hab hsep, by simp [Frame.set],
        by simp [primCode, Tick.cost, Prim.cost], ?_⟩)
    | (refine ⟨_, atomWord_bool a RX hf henv hfe hl hnh.1 hnL hnU hab hsep, by simp [Frame.set],
        by simp [primCode, Tick.cost, Prim.cost], ?_⟩)
    | (refine ⟨_, atomWord_u8 a RX hf henv hfe hl hnh.1 hnL hnU hab hsep, by simp [Frame.set],
        by simp [primCode, Tick.cost, Prim.cost], ?_⟩)
  all_goals simp only [primCode, Operand.eval, Frame.set, BinOp.eval, Prim.denote, Args.denote,
    List.getD_cons_zero, List.getD_cons_succ,
    show RX = RY ↔ False by decide, ↓reduceIte, hn,
    UInt64.xor_neg_one, UInt64.or_zero]
  all_goals first
    | exact wordRel_u64 _
    | exact wordRel_usize _
    | (rw [word_and_255]; exact wordRel_u8 _)
    | (rw [bword_decide]; exact wordRel_bool _)
    | (rw [bword_ne]; exact wordRel_bool _)
    | (generalize a.denote env = x; cases x <;> exact wordRel_bool _)
    | (generalize a.denote env = x; generalize b.denote env = y; cases x <;> cases y <;>
        exact wordRel_bool _)
    | skip

/-- The case of a primitive. -/
theorem msound_prim {varTypes ps : List Ty} {r : Ty} (p : Prim ps r) (args : Args varTypes ps) :
    MSoundAt run (.prim p args) cs := by
  refine .leafW (fun shape d env k f h w c bl H => ?_) fun K shape d env k f h w c bl H => ?_
  rotate_left
  · obtain ⟨f', hr, hf', hcost, hst⟩ := prim_spec (run := run) p args (locs := shape.locations) H.bpOk
      H.envRel H.sl.rel H.lay (Args.noHole args H.hole) H.inSpan H.noWrap H.live H.sep
    simp only [lowerM]
    have hK := H.tmOk.1
    exact MSimAt.tick_word H.notHalted (Reaches.seq hr.run (Reaches.bin _ _ _ _ _ _)) rfl
      (by simp [Exp.exec, hcost]) (by rw [Frame.set_ne _ _ (by simp only [FR, BP] at hK ⊢; omega)]; exact hf')
      (fun x hx hlt => by rw [Frame.set_ne _ _ (by omega)]; exact hr.keep x hx)
      ((wordsRel_one (Ty.wordTy_slotN p.wordTy)).2 (by rw [Frame.set_same]; exact hst))
      fun x hx => SProt.lt_word H.tmOk hx
  have hdn := H.dn0; have hb := H.noWrap; have hbL := H.inSpan; have hf := H.bpOk
  obtain ⟨f', hr, hf', hcost, hst⟩ := prim_spec (run := run) p args (locs := shape.locations) hf H.envRel
    H.sl.rel H.lay (Args.noHole args H.hole) hbL hb H.live H.sep
  have hwr : (scalarWidth r.size).bytes ≤ r.size := by cases p <;> decide
  have hw1 : 1 ≤ (scalarWidth r.size).bytes := by
    cases (scalarWidth r.size) <;> decide
  generalize hv : (primCode p [.slot RX, .slot RY]).2.1.eval
    ((primCode p [.slot RX, .slot RY]).2.2.1.eval f')
    ((primCode p [.slot RX, .slot RY]).2.2.2.eval f') = v at hst
  obtain ⟨B, hBl, hBr, hBs⟩ := store_wordRel p.wordTy hst h (shape.frameBase + d)
  have hrun : Runs run bl (.seq (primLoad args shape.locations) (.seq (.bin (primCode p [.slot RX, .slot RY]).2.1 RT
      (primCode p [.slot RX, .slot RY]).2.2.1 (primCode p [.slot RX, .slot RY]).2.2.2)
      (.store (scalarWidth r.size) (.slot BP) (UInt64.ofNat d) (.slot RT)))) f h
      (f'.set RT v) (wr h (shape.frameBase + d) B) := by
    have e1 : (Operand.slot BP).eval (f'.set RT v) = UInt64.ofNat shape.frameBase := by
      simp only [eval_slot]; rw [Frame.set_ne _ _ (by decide), hf', hf]
    refine Runs.seq hr (Runs.seq (Runs.congr (Runs.bin _ _ _ _ _ _) (by rw [hv]) rfl) ?_)
    refine Runs.congr (Runs.store _ _ _ _ _ _ (by
      rw [e1, ofNat_add_ofNat]
      exact acc_ofNat (H.inSpan.mono (by omega) (by omega)) (by omega))) rfl ?_
    have e2 : (Operand.slot RT).eval (f'.set RT v) = v := by simp [Frame.set]
    rw [e1, e2, ofNat_add_ofNat, hBs]
  refine MSimAt.tick_done H.notHalted hrun rfl (by simp [Exp.exec, hcost])
    (by rw [Frame.set_ne _ _ (by decide), hf']) ?_ ?_
  · show Data.reprBytes _ (rd _ _ r.size); rw [← hBl, rd_wr _ _ _ (by omega)]; exact hBr
  · intro x hx hl
    exact wr_out (by omega) (hl.lt64 H.sep) (by unfold Prot InR at hx; omega)

/-! ## `let` -/

/-- Loading the chunks of a slot-resident value into the slots from `K ≥ FR`, from bytes
representing it at offset `o` from the address in the scratch slot `b`, makes those slots hold the
value and leaves the slots below `K` unchanged. -/
theorem load_words {s : Ty} (hts : s.slotTy = true) {v : s.carrier} {A o K b : Nat} {f : Frame}
    {h : Heap} (hf : f b = UInt64.ofNat A) (hb : b < FR) (hK : FR ≤ K)
    (hv : Data.reprBytes v (rd h (A + o) s.size))
    (hbL : bl.Covers (A + o) (A + o + s.size)) (hbU : A + o + s.size ≤ UInt64.size) :
    ∃ f', Reaches run bl (ldSlots (scalarWidth s.size) K (.slot b) o s.slotN) f h f' h ∧
      f' BP = f BP ∧ (∀ x, x < K → f' x = f x) ∧ WordsRel s v f' K := by
  obtain ⟨f', hr, hout, hw⟩ := ldSlots_words (run := run) (K := K) hts hf (by omega)
    hv hbL hbU
  exact ⟨f', hr, hout BP (Or.inl (by simp only [FR, BP] at hK ⊢; omega)),
    fun x hx => hout x (Or.inl hx), hw⟩

/-! ## `Result` -/

/-- A `Result` has a one-byte tag. -/
theorem except_tagBytes (ε α : Ty) : Shape.tagBytes [Data.shape ε.carrier, Data.shape α.carrier] = 1 := rfl

theorem rpo_eq (ε α : Ty) : rpo ε α = Shape.payloadOffset [Data.shape ε.carrier, Data.shape α.carrier] := rfl

theorem rpo_ge (ε α : Ty) : 1 ≤ rpo ε α := by
  have := Shape.tagBytes_le_payloadOffset [Data.shape ε.carrier, Data.shape α.carrier]
  rw [except_tagBytes] at this; rw [rpo_eq]; exact this

theorem rpo_ok (ε α : Ty) : rpo ε α + α.size ≤ (Ty.result ε α).size := by
  rw [rpo_eq]; exact Shape.payload_add_size_le _ _ (by simp)

theorem rpo_err (ε α : Ty) : rpo ε α + ε.size ≤ (Ty.result ε α).size := by
  rw [rpo_eq]; exact Shape.payload_add_size_le _ _ (by simp)

theorem result_repr_ok {ε α : Ty} (v : α.carrier) (bs : List UInt8)
    (hl : bs.length = (Ty.result ε α).size) (ht : slice bs 0 1 = [1])
    (hp : Data.reprBytes v (slice bs (rpo ε α) α.size)) :
    @Data.reprBytes (Ty.result ε α).carrier _ (Except.ok v) bs :=
  ⟨hl, ht, hp⟩

theorem result_repr_err {ε α : Ty} (v : ε.carrier) (bs : List UInt8)
    (hl : bs.length = (Ty.result ε α).size) (ht : slice bs 0 1 = [0])
    (hp : Data.reprBytes v (slice bs (rpo ε α) ε.size)) :
    @Data.reprBytes (Ty.result ε α).carrier _ (Except.error v) bs :=
  ⟨hl, ht, hp⟩

/-- The tag byte and the payload of a represented `Result`. -/
theorem result_repr_inv {ε α : Ty} (r : (Ty.result ε α).carrier) (bs : List UInt8)
    (h : Data.reprBytes r bs) :
    (∀ v, r = .ok v → slice bs 0 1 = [1] ∧ Data.reprBytes v (slice bs (rpo ε α) α.size)) ∧
    (∀ v, r = .error v → slice bs 0 1 = [0] ∧ Data.reprBytes v (slice bs (rpo ε α) ε.size)) := by
  obtain ⟨_, hr⟩ := h
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> subst hv <;> exact hr

/-- A tag byte `v` at `d`, then an atom at the payload offset: the bytes of a `Result`. -/
theorem tagged_runs {varTypes : List Ty} {ε α p : Ty} (a : Atom varTypes p) (v : UInt64) {locs : List Loc}
    {S : List SI} {W : List Bool} {n d bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
    (hp : rpo ε α + p.size ≤ (Ty.result ε α).size) (hl : Lay bp n varTypes locs S W)
    (hdn : d + (Ty.result ε α).size ≤ n) (hd : Away bp d (Ty.result ε α).size varTypes locs S)
    (hbase : bl.cur.base.toNat = bp) (hfit : n ≤ bl.cur.size) (hf : f BP = UInt64.ofNat bp)
    (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hne : ∀ m, a = .var m → (S.getD m.idx default).ext = none) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f' h', Runs run bl (.seq (.store .w8 (.slot BP) (UInt64.ofNat d) (.imm v))
        (atomTo a locs (d + rpo ε α))) f h f' h' ∧ f' BP = f BP ∧
      slice (rd h' (bp + d) (Ty.result ε α).size) 0 1 = [v.toUInt8] ∧
      Data.reprBytes (a.denote env) (slice (rd h' (bp + d) (Ty.result ε α).size) (rpo ε α) p.size) ∧
      ∀ x, Prot bp n bl.cur.size d (Ty.result ε α).size varTypes S W x → InLive bl x →
        h' (UInt64.ofNat x) = h (UInt64.ofNat x) := by
  have hp1 := rpo_ge ε α
  have layout : FrameLayout bl varTypes ⟨locs, S, W, bp, n⟩ := ⟨hl, hbase, hfit, hsep, hab⟩
  have hbL : bl.Covers bp (bp + n) := layout.inSpan
  have hb : bp + n ≤ UInt64.size := by have : bp + bl.cur.size ≤ UInt64.size := layout.noWrap; omega
  have hst : Runs run bl (.store .w8 (.slot BP) (UInt64.ofNat d) (.imm v)) f h f
      (wr h (bp + d) [v.toUInt8]) :=
    Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (hbL.mono (by omega) (by simp only [Width.bytes]; omega))
      (by omega) hf))
      rfl (by simp only [eval_slot, eval_imm, hf, ofNat_add_ofNat]; rfl)
  obtain ⟨f', B, hf', hBl, hBr, hr⟩ := atomTo_runs (run := run) a (d := d + rpo ε α)
    (h := wr h (bp + d) [v.toUInt8]) hl (hd.sub (by omega) (by omega)) (by omega) (by omega) hf
    (henv.wr_away (shape := ⟨locs, S, W, bp, n⟩) layout [_] (hd.sub (by omega) (by simp; omega))
      (by simp; omega))
    hfe hnh (hbL.mono (Nat.le_refl _) (by omega)) hbL hne hab hsep
  refine ⟨f', _, Runs.seq hst hr, hf' BP (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [← rd_slice _ (bp + d) (Ty.result ε α).size 0 1 (by omega)]
    simp only [Nat.add_zero, rd]
    rw [wr_out (by omega) (by omega) (by omega)]
    simp [wr, Heap.store8]
  · rw [← rd_slice _ (bp + d) (Ty.result ε α).size _ _ (by omega), ← hBl, ← Nat.add_assoc,
      rd_wr _ _ _ (by omega)]
    exact hBr
  · intro x hx hlx; have hx64 := hlx.lt64 hsep; unfold Prot InR at hx
    rw [wr_out (by omega) (by omega) (by omega)]
    exact wr_out (B := [_]) (by simp only [List.length_cons, List.length_nil]; omega) (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega)

/-- A whole-word payload type has `8 · slotN` bytes. -/
theorem wordPay_size {p : Ty} (h8 : p.size % 8 = 0) : p.size = 8 * p.slotN := by
  unfold Ty.slotN; omega

/-! ## Constructors into frame slots -/

/-- The first `p.size` bytes of the words of a slot-resident value are its bytes. -/
theorem wordsBytes_take {p : Ty} (hts : p.slotTy = true) {f : Frame} {K : Nat} {B : List UInt8}
    (hB : B.length = p.size) (hw : WordsAt f K B p.slotN) :
    (wordsBytes f K p.slotN).take p.size = B := by
  rcases Ty.slotTy_cases hts with ⟨h1, hn, _⟩ | ⟨h8, -, _⟩
  · rw [hn, h1]; rw [hn, wordsAt_one (by omega)] at hw
    match B, (show B.length = 1 by omega), hw with
    | [b], _, hw => simp [wordsBytes, hw, decodeLE, natBytes, Nat.mod_eq_of_lt b.toNat_lt]
  · rw [wordsBytes_eq (by omega) hw, List.take_of_length_le (by omega)]

/-- A value's bytes at a multiple of 8 inside whole words are the first bytes of its words. -/
theorem slice_wordsBytes (f : Frame) {x N o s m : Nat} (ho : o % 8 = 0) (hm : o / 8 + m ≤ N)
    (hs : s ≤ 8 * m) : slice (wordsBytes f x N) o s = (wordsBytes f (x + o / 8) m).take s := by
  rw [← wordsBytes_slice f x (o / 8) m N hm, show o = 8 * (o / 8) by omega]
  simp only [slice, List.take_take, Nat.min_eq_left hs, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

/-- An empty value is represented by no bytes. -/
theorem reprBytes_empty {p : Ty} (v : p.carrier) (h0 : p.size = 0) : Data.reprBytes v [] := by
  have := Data.reprBytes_encode v
  rwa [List.eq_nil_of_length_eq_zero (show (Data.encodeBytes v).length = 0 by simpa using h0)] at this

/-- The arguments' words are in the slots from `x`, each non-empty argument's at word `o / 8` for
its placement `[o]`. -/
def ArgsW (f : Frame) (x : Nat) : {ps : List Ty} → List (List Nat) → Env ps → Prop
  | _, os :: oss, .cons (t := p) v env =>
    (p.size = 0 ∨ WordsRel p v f (x + os.headD 0 / 8)) ∧ ArgsW f x oss env
  | _, _, _ => True

/-- The arguments' words, when the arguments fit in order, give their bytes in the words. -/
theorem argsAt_of_words {f : Frame} {x N : Nat} : ∀ {ps : List Ty} (oss : List (List Nat))
    (env : Env ps) (lo : Nat), wordsFit ps oss lo N = true → ArgsW f x oss env →
    ArgsAt oss env (wordsBytes f x N)
  | _, [], .nil, _, _, _ => trivial
  | _, os :: oss, .cons (t := p) v env, lo, hfit, hh => by
    obtain ⟨hv, hw⟩ := hh
    obtain ⟨o, rfl⟩ : ∃ o, os = [o] := by
      match os, hfit with
      | [o], _ => exact ⟨o, rfl⟩
      | [], h => simp [wordsFit] at h
      | _ :: _ :: _, h => simp [wordsFit] at h
    simp only [wordsFit] at hfit
    simp only [List.headD_cons] at hv
    refine ⟨fun o' ho' => ?_, ?_⟩
    · rw [List.mem_singleton] at ho'; rw [ho']
      split at hfit
      · rename_i h0; rw [h0, show slice _ o 0 = [] by simp [slice]]; exact reprBytes_empty v h0
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
        obtain ⟨⟨⟨⟨hts, ho8⟩, -⟩, hle⟩, -⟩ := hfit
        obtain ⟨B, hB, hwB⟩ := hv.resolve_left ‹_›
        have := Ty.slotTy_cases hts
        rw [slice_wordsBytes f ho8 hle (by omega)]
        rw [wordsBytes_take hts (Data.reprBytes_length hB) hwB]; exact hB
    · split at hfit
      · exact argsAt_of_words oss env lo hfit hw
      · simp only [Bool.and_eq_true] at hfit; exact argsAt_of_words oss env _ hfit.2 hw
  | _, [], .cons _ _, _, h, _ => by simp [wordsFit] at h
  | _, _ :: _, .nil, _, h, _ => by simp [wordsFit] at h

/-- `argsSlots` puts each argument's words at its place in the slots from `x`, provided each
argument variable's slots are away from the slots written so far, which start at `x + lo`. Only the
slots from `x + lo` below `x + N`, and `RP`, are written. -/
theorem argsSlots_reach {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {h : Heap} (x N : Nat) (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hx : RP < x)
    (hge : ∀ i k, (locs.getD i default).slot? = some k → RP < k) :
    ∀ {ps : List Ty} (args : Args varTypes ps) (oss : List (List Nat)) (lo : Nat) (f : Frame),
    f BP = UInt64.ofNat bp → wordsFit ps oss lo N = true → args.slotsAway locs x N oss = true →
    args.NoHole S → args.NoExt S →
    (∀ {t : Ty} (m : Mem t varTypes) k, args.mentions m.idx = true →
      (locs.getD m.idx default).slot? = some k → (x + lo ≤ k ∨ k + (locs.getD m.idx default).nw ≤ x) →
      t.slotTy = true ∧ (locs.getD m.idx default).nw = t.slotN ∧ WordsRel t (env.get m) f k) →
    (∀ {t : Ty} (m : Mem t varTypes) o k, locs.getD m.idx default = .aref o k → (x + N ≤ k ∨ k < x) →
      RP < k ∧ f k = UInt64.ofNat (S.getD m.idx default).A) →
    ∃ f', Reaches run bl (argsSlots locs x N args oss) f h f' h ∧ f' BP = f BP ∧
      (∀ y, y ≠ RP → (y < x + lo ∨ x + N ≤ y) → f' y = f y) ∧ ArgsW f' x oss (args.denote env)
  | _, .nil, oss, _, f, _, _, _, _, _, _, _ => by
    refine ⟨f, ?_, rfl, fun _ _ _ => rfl, ?_⟩
    · cases oss <;> exact (Runs.skip f h).run
    · cases oss <;> trivial
  | _, .cons (t := p) a as, [], _, f, _, hfit, _, _, _, _, _ => by simp [wordsFit] at hfit
  | _, .cons (t := p) a as, os :: oss, lo, f, hf, hfit, haw, hnh, hnx, hsrc, hsa => by
    obtain ⟨o, rfl⟩ : ∃ o, os = [o] := by
      match os, hfit with
      | [o], _ => exact ⟨o, rfl⟩
      | [], h => simp [wordsFit] at h
      | _ :: _ :: _, h => simp [wordsFit] at h
    simp only [Args.slotsAway, Bool.and_eq_true, List.headD_cons] at haw
    have hment : ∀ i, as.mentions i = true → (Args.cons a as).mentions i = true := fun i h => by
      simp [Args.mentions, h]
    simp only [wordsFit] at hfit
    simp only [argsSlots, List.headD_cons]
    split at hfit
    · -- an empty argument: nothing
      rename_i h0
      have hts : p.slotTy = false := by
        cases e : p.slotTy
        · rfl
        · have := Ty.slotN_pos e; unfold Ty.slotN at this; omega
      obtain ⟨f', hr, hb, hout, hw⟩ := argsSlots_reach x N henv hl hnL hnU hab hsep hx hge as oss lo f hf
        hfit haw.2 hnh.2 hnx.2 (fun m k hm hk hc => hsrc m k (hment _ hm) hk hc) hsa
      refine ⟨f', ?_, hb, hout, Or.inl h0, hw⟩
      simp only [hts, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Reaches.seq (Runs.skip f h).run hr
    · rename_i h0
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
      obtain ⟨⟨⟨⟨hts, ho8⟩, hlo⟩, hle⟩, hfit⟩ := hfit
      have hmin : min p.slotN (N - o / 8) = p.slotN := by omega
      -- the argument's words at `x + o / 8`
      obtain ⟨f₁, hr₁, hb₁, hout₁, hw₁⟩ : ∃ f₁, Reaches run bl (if p.slotTy && a.slotOf locs !=
            some (x + o / 8) then atomSlots a locs (x + o / 8) (min p.slotN (N - o / 8)) else .skip)
            f h f₁ h ∧ f₁ BP = f BP ∧
          (∀ y, y ≠ RP → (y < x + o / 8 ∨ x + o / 8 + p.slotN ≤ y) → f₁ y = f y) ∧
          WordsRel p (a.denote env) f₁ (x + o / 8) := by
        rw [hmin, hts, Bool.true_and]
        split
        · rename_i hne
          -- the source's slots are away from the destination; an argument already in place is skipped
          have hA : ∀ m k, a = .var m → (locs.getD m.idx default).slot? = some k →
              x + N ≤ k ∨ k + (locs.getD m.idx default).nw ≤ x := fun m k e hk => by
            subst e
            have h1 := haw.1
            simp only [Atom.slotOf, hk, Atom.slotNw, Bool.or_eq_true, beq_iff_eq] at h1 hne
            simp only [bne_iff_ne, ne_eq, Option.some.injEq] at hne
            rcases h1 with (h | h) | h
            · exact absurd h hne
            · exact Or.inl (of_decide_eq_true h)
            · exact Or.inr (of_decide_eq_true h)
          refine atomSlots_reach' a _ hts hf henv (fun m k e hk => hsrc m k (by subst e; simp
            [Args.mentions, Atom.isVar]) hk ?_) (fun m o k e hk => (hsa m o k hk (by
              subst e; have h1 := haw.1
              simp only [Atom.slotOf, Atom.arefOf, hk, Loc.slot?] at h1
              simpa using h1)).2) hl hnh.1 hnx.1 hnL hnU hab hsep (by omega)
            fun m k e hk => ?_
          · have := hA m k e hk; omega
          · have := hA m k e hk
            obtain ⟨_, hn, _⟩ := hsrc m k (by subst e; simp [Args.mentions, Atom.isVar]) hk
              (by omega)
            omega
        · rename_i heq
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
          obtain ⟨m, rfl, hk⟩ : ∃ m, a = .var m ∧ (locs.getD m.idx default).slot? = some (x + o / 8) := by
            cases a with
            | var m => exact ⟨m, rfl, heq⟩
            | lit v => simp [Atom.slotOf] at heq
          obtain ⟨-, -, hw⟩ := hsrc m _ (by simp [Args.mentions, Atom.isVar]) hk (Or.inl (by omega))
          exact ⟨f, (Runs.skip f h).run, rfl, fun _ _ _ => rfl, hw⟩
      obtain ⟨f', hr, hb, hout, hw⟩ := argsSlots_reach x N henv hl hnL hnU hab hsep hx hge as oss
        (o / 8 + p.slotN) f₁ (by rw [hb₁, hf]) hfit haw.2 hnh.2 hnx.2
        (fun m k hm hk hc => by
          obtain ⟨h1, h2, hw⟩ := hsrc m k (hment _ hm) hk (by omega)
          refine ⟨h1, h2, hw.congr fun y hy hy' => hout₁ y ?_ ?_⟩
          · have := hge _ _ hk; omega
          · omega)
        fun m o k hk hc => by
          obtain ⟨h1, h2⟩ := hsa m o k hk hc
          exact ⟨h1, by rw [hout₁ k (by omega) (by omega)]; exact h2⟩
      refine ⟨f', Reaches.seq hr₁ hr, by rw [hb, hb₁], fun y hy hy' => by
        rw [hout y hy (by omega), hout₁ y hy (by omega)], Or.inr ?_, hw⟩
      exact hw₁.congr fun y hy hy' => hout y (by omega) (by omega)

theorem ArgsAt.congr {bs bs' : List UInt8} : ∀ {ps : List Ty} (oss : List (List Nat)) (env : Env ps),
    ArgsAt oss env bs → (∀ q ∈ placements ps oss, slice bs' q.1 q.2 = slice bs q.1 q.2) →
    ArgsAt oss env bs'
  | _, [], _, _, _ => by cases ‹Env _› <;> trivial
  | _, _ :: _, .nil, _, _ => trivial
  | _, os :: oss, .cons (t := t) (varTypes := ts) v env, hh, he => by
    obtain ⟨h1, h2⟩ := hh
    refine ⟨fun o ho => ?_, ArgsAt.congr oss env h2 fun q hq => he q ?_⟩
    · have hm : (o, t.size) ∈ placements (t :: ts) (os :: oss) := by
        simp only [placements]; exact List.mem_append_left _ (List.mem_map_of_mem ho)
      rw [he (o, t.size) hm]; exact h1 o ho
    · simp only [placements]; exact List.mem_append_right _ hq

/-- No argument variable's slots meet the scratch slots from `REXT`, because every slot-resident
variable is from `FR` on. -/
theorem slotsAway_scratch {varTypes : List Ty} {locs : List Loc} {N : Nat} (hN : N ≤ SLOT_CAP)
    (hge : ∀ i k, (locs.getD i default).base? = some k → FR ≤ k) :
    ∀ {ps : List Ty} (args : Args varTypes ps) (oss : List (List Nat)), args.slotsAway locs REXT N oss = true
  | _, .nil, _ => by simp [Args.slotsAway]
  | _, .cons _ _, [] => by simp [Args.slotsAway]
  | _, .cons a as, os :: oss => by
    simp only [Args.slotsAway, slotsAway_scratch hN hge as oss, Bool.and_true]
    cases a with
    | lit _ => rfl
    | var m =>
      simp only [Atom.slotOf, Atom.arefOf]
      cases hk : (locs.getD m.idx default).slot? with
      | none =>
        cases hl : locs.getD m.idx default <;> simp only [Option.all] <;> try rfl
        rename_i k; have := hge m.idx k (by rw [hl]; rfl)
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; simp only [FR, REXT, SLOT_CAP] at this hN ⊢; omega
      | some k =>
        have := hge _ _ (Loc.base?_of_slot? hk)
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; right; simp only [FR, REXT, SLOT_CAP] at this hN ⊢; omega

/-- The only argument of a one-byte value is one byte at word 0, which leaves its byte
zero-extended in the word. -/
theorem argsW_one_byte {f : Frame} {x : Nat} : ∀ {ps : List Ty} {oss : List (List Nat)}
    {env : Env ps}, tySizes ps = [1] → wordsFit ps oss 0 1 = true → ArgsW f x oss env →
    (f x).toNat < 256
  | [p], [o] :: oss', .cons v .nil, h1, hfit, hw => by
    simp only [tySizes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    simp only [wordsFit, h1, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hfit
    obtain ⟨⟨⟨⟨hts, -⟩, -⟩, hle⟩, -⟩ := hfit
    obtain ⟨B, hB, hwB⟩ := hw.1.resolve_left (by omega)
    have hBl : B.length = 1 := (Data.reprBytes_length hB).trans h1
    have hn : p.slotN = 1 := by unfold Ty.slotN; omega
    rw [hn, wordsAt_one (by omega), show x + [o].headD 0 / 8 = x by simp; omega] at hwB
    match B, hBl with
    | [c], _ => rw [hwB]; simp [decodeLE]; exact c.toNat_lt
  | [], _, _, h1, _, _ => by simp [tySizes] at h1
  | _ :: _ :: _, _, _, h1, _, _ => by simp [tySizes] at h1
  | [_], [], _, _, h, _ => by simp [wordsFit] at h
  | [_], [] :: _, _, _, h, _ => by simp [wordsFit] at h
  | [_], (_ :: _ :: _) :: _, _, _, h, _ => by simp [wordsFit] at h

/-- The bytes of a constructor's words, as written by `ctorSlots`, are the tag byte and the
arguments' bytes at their placements inside `sz`. -/
theorem ctor_words {f : Frame} {x : Nat} {ps : List Ty} {oss : List (List Nat)} {env : Env ps}
    {tag : Option Nat} {N sz : Nat} (hN1 : 1 ≤ N)
    (hfit : wordsFit ps oss (if tag.isSome then 1 else 0) N = true)
    (hsz : sz = 8 * N ∨ (sz = 1 ∧ N = 1 ∧ (tag.isSome ∨ tySizes ps = [1])))
    (hin : ∀ q ∈ placements ps oss, q.1 + q.2 ≤ sz) (hw : ArgsW f x oss env)
    (htag : ∀ i, tag = some i → f x = UInt64.ofNat (i % 256)) :
    ∃ B : List UInt8, B.length = sz ∧ TagAt tag B ∧ ArgsAt oss env B ∧ WordsAt f x B N := by
  have hargs := argsAt_of_words oss env _ hfit hw
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hW : wordsBytes f x (N' + 1) = natBytes 8 (f x).toNat ++ wordsBytes f (x + 1) N' := rfl
  have hhead : ∀ i, tag = some i → (f x).toUInt8 = (UInt64.ofNat i).toUInt8 := fun i hi => by
    rw [htag i hi]; apply UInt8.toNat_inj.mp; simp
  rcases hsz with rfl | ⟨rfl, hN, h1⟩
  · refine ⟨wordsBytes f x (N' + 1), by simp, ?_, hargs, wordsAt_wordsBytes _ _ _⟩
    cases tag with
    | none => trivial
    | some i =>
      show (wordsBytes f x (N' + 1)).head? = some _
      rw [hW, natBytes8_eq]; simp [hhead i rfl]
  · obtain rfl : N' = 0 := by omega
    -- the word is the zero-extended byte
    have hlt : (f x).toNat < 256 := by
      cases ht : tag.isSome
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, false_or] at hfit h1
        exact argsW_one_byte h1 hfit hw
      · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ht
        rw [htag i hi]; simp [UInt64.toNat_ofNat']; omega
    have hb : decodeLE [(f x).toUInt8] = f x := by
      apply UInt64.toNat_inj.mp; simp [decodeLE]; omega
    refine ⟨[(f x).toUInt8], rfl, ?_, ArgsAt.congr oss env hargs fun q hq => ?_, ?_⟩
    · cases tag with
      | none => trivial
      | some i => show [(f x).toUInt8].head? = some _; simp [hhead i rfl]
    · have := hin q hq
      rw [hW, natBytes8_eq]
      rcases (show q.2 = 0 ∨ (q.1 = 0 ∧ q.2 = 1) by omega) with h0 | ⟨h0, h1⟩
      · simp [slice, h0]
      · simp [slice, h0, h1]
    · rw [wordsAt_one (by simp), hb]

/-- `ctorSlots` into the `N` slots from `x`, where `x` is above the scratch slot `RP`, writes the
tag word and then the arguments' words. Only the slots from `x` below `x + N`, and `RP`, are
written. -/
theorem ctorSlots_reach {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat)
    {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame}
    {h : Heap} (x N : Nat) (hN1 : 1 ≤ N) (hf : f BP = UInt64.ofNat bp)
    (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S) (hl : Lay bp n varTypes locs S W)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hx : RP < x)
    (hge : ∀ i k, (locs.getD i default).slot? = some k → RP < k)
    (hfit : wordsFit ps plan.1 (if plan.2.isSome then 1 else 0) N = true)
    (haw : args.slotsAway locs x N plan.1 = true)
    (hnh : args.NoHole S) (hne : args.NoExt S) :
    ∃ f', Reaches run bl (ctorSlots args plan locs x N) f h f' h ∧ f' BP = f BP ∧
      (∀ y, y ≠ RP → (y < x ∨ x + N ≤ y) → f' y = f y) ∧ ArgsW f' x plan.1 (args.denote env) ∧
      ∀ i, plan.2 = some i → f' x = UInt64.ofNat (i % 256) := by
  obtain ⟨os, tag⟩ := plan
  simp only at hfit haw ⊢
  -- the tag word
  obtain ⟨f₁, hr₁, hb₁, hout₁, ht₁, lo, hlo, hlo1, hfit'⟩ : ∃ f₁, Reaches run bl
      (match tag with | some i => .mov x (.imm (UInt64.ofNat (i % 256))) | none => .skip) f h f₁ h ∧
      f₁ BP = f BP ∧ (∀ y, (y < x ∨ x + (if tag.isSome then 1 else 0) ≤ y) → f₁ y = f y) ∧
      (∀ i, tag = some i → f₁ x = UInt64.ofNat (i % 256)) ∧
      ∃ lo, lo ≤ 1 ∧ lo = (if tag.isSome then 1 else 0) ∧ wordsFit ps os lo N = true := by
    cases tag with
    | none => exact ⟨f, (Runs.skip f h).run, rfl, fun _ _ => rfl, nofun, 0, by omega, rfl, hfit⟩
    | some i =>
      refine ⟨_, Reaches.mov x _ f h, by rw [Frame.set_ne _ _ (by simp only [RP, BP] at hx ⊢; omega)],
        fun y hy => Frame.set_ne _ _ (by simp at hy; omega), fun i' hi => ?_, 1, Nat.le_refl _, rfl,
        hfit⟩
      cases hi; simp
  obtain ⟨f', hr, hb, hout, hw⟩ := argsSlots_reach x N henv hl hnL hnU hab hsep hx hge args os lo f₁
    (by rw [hb₁, hf]) hfit' haw hnh hne (fun m k _ hk hc => by
      obtain ⟨h1, h2, hw⟩ := hfe.get m hk
      exact ⟨h1, h2, hw.congr fun y hy hy' => hout₁ y (by omega)⟩) fun m o k hk hc => by
      obtain ⟨h1, h2⟩ := hfe.aref_addr hk
      exact ⟨rp_lt h1, by rw [hout₁ k (by omega)]; exact h2⟩
  refine ⟨f', Reaches.seq hr₁ hr, by rw [hb, hb₁], fun y hy hy' => ?_, hw, fun i hi => ?_⟩
  · rw [hout y hy (by omega), hout₁ y (by omega)]
  · subst hi
    simp only [Option.isSome_some, ↓reduceIte] at hlo1
    rw [hout x (by simp only [RP] at hx ⊢; omega) (by omega)]; exact ht₁ i rfl

/-- `ctorCode` builds a constructor in the `N` slots from `k ≥ FR`, either directly or through the
scratch slots from `REXT` followed by a move. The slots from `k` then hold `sz` bytes with the tag
byte and the arguments at their placements, and the other slots from `FR` on are unchanged. -/
theorem ctorCode_reach {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat)
    {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame}
    {h : Heap} (k N sz : Nat) (hN1 : 1 ≤ N) (hN : N ≤ SLOT_CAP) (hK : FR ≤ k)
    (hf : f BP = UInt64.ofNat bp)
    (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S) (hl : Lay bp n varTypes locs S W)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hge : ∀ i k, (locs.getD i default).base? = some k → FR ≤ k)
    (hfit : wordsFit ps plan.1 (if plan.2.isSome then 1 else 0) N = true)
    (hsz : sz = 8 * N ∨ (sz = 1 ∧ N = 1 ∧ (plan.2.isSome ∨ tySizes ps = [1])))
    (hin : ∀ q ∈ placements ps plan.1, q.1 + q.2 ≤ sz)
    (hnh : args.NoHole S) (hne : args.NoExt S) :
    ∃ f', Reaches run bl (ctorCode args plan locs k N) f h f' h ∧ f' BP = f BP ∧
      (∀ y, FR ≤ y → (y < k ∨ k + N ≤ y) → f' y = f y) ∧
      ∃ B : List UInt8, B.length = sz ∧ TagAt plan.2 B ∧ ArgsAt plan.1 (args.denote env) B ∧
        WordsAt f' k B N := by
  have hge' : ∀ i k, (locs.getD i default).slot? = some k → RP < k := fun i k hk => by
    have := hge i k (Loc.base?_of_slot? hk); simp only [FR, RP] at this ⊢; omega
  have hFR : ∀ y, FR ≤ y → y ≠ RP := fun y hy => by simp only [FR, RP] at hy ⊢; omega
  unfold ctorCode; split
  · rename_i haw
    obtain ⟨f', hr, hb, hout, hw, ht⟩ := ctorSlots_reach args plan k N hN1 hf henv hfe hl hnL hnU hab hsep
      (by simp only [FR, RP] at hK ⊢; omega) hge' hfit haw hnh hne
    exact ⟨f', hr, hb, fun y hy hy' => hout y (hFR y hy) hy',
      ctor_words hN1 hfit hsz hin hw ht⟩
  · obtain ⟨f₁, hr₁, hb₁, hout₁, hw, ht⟩ := ctorSlots_reach args plan REXT N hN1 hf henv hfe hl
      hnL hnU hab hsep (by decide) hge' hfit (slotsAway_scratch hN hge args plan.1) hnh hne
    obtain ⟨B, hBl, hBt, hBa, hBw⟩ := ctor_words hN1 hfit hsz hin hw ht
    obtain ⟨f₂, hr₂, hout₂, hval₂⟩ := movSlots_reach (run := run) N (x := k)
      (k := REXT) (f := f₁) (h := h) (by right; simp only [FR, REXT, SLOT_CAP] at hK hN ⊢; omega)
    have hRy : ∀ y, FR ≤ y → REXT + N ≤ y := fun y hy => by
      simp only [FR, REXT, SLOT_CAP] at hy hN ⊢; omega
    refine ⟨f₂, Reaches.seq hr₁ hr₂, by
        rw [hout₂ BP (Or.inl (by simp only [FR, BP] at hK ⊢; omega)), hb₁],
      fun y hy hy' => by rw [hout₂ y hy', hout₁ y (hFR y hy) (Or.inr (hRy y hy))],
      B, hBl, hBt, hBa, wordsAt_iff.2 fun j hj => by rw [hval₂ j hj]; exact wordsAt_iff.1 hBw j hj⟩

/-- The case of `ok` and `err`, which `resultCode` lowers by writing the tag byte and the payload
atom `a` at offset `rpo` to the destination. When the result is slot-resident, it is instead built
as a constructor in the slots from `K`. -/
theorem msound_result {varTypes : List Ty} {ε α p : Ty} {e : Exp fnSigs varTypes (.result ε α)} (a : Atom varTypes p)
    (tag : Nat) (v : Env varTypes → (Ty.result ε α).carrier)
    (hcode : ∀ tm locs n d, lowerM e tm ⟨locs, n, d⟩ cs.targets =
      .seq (.tick (.ctor (width (.result ε α)))) (resultCode ε α a tag tm locs d))
    (hexec : ∀ env w, e.exec run.oracle cs.sems run.costModel cs.costs .copy env w = ⟨v env, w, (Tick.ctor (width (.result ε α))).cost run.costModel⟩)
    (hconf : ∀ K, e.Conf (.word K) = Ty.slotSum ε α)
    (hle : rpo ε α + p.size ≤ (Ty.result ε α).size)
    (hpay : Ty.slotSum ε α = true →
      (rpo ε α = 8 ∨ p.size = 0) ∧ (p.size = 0 ∨ (p.slotTy = true ∧ p.size % 8 = 0)))
    (hrepr : ∀ env B, B.length = (Ty.result ε α).size → slice B 0 1 = [(UInt64.ofNat tag).toUInt8] →
      Data.reprBytes (a.denote env) (slice B (rpo ε α) p.size) → Data.reprBytes (v env) B)
    (hhole : ∀ S, HoleAv e S → ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hvs : ∀ i tm, e.VSafe i tm = true → a.isVar i = false)
    (hleaf : ∀ x f0 cs, e.Conf (.whole x) = false ∧ e.Conf (.split f0 cs) = false) :
    MSoundAt run e cs := by
  refine .leafW (fun shape d env k f h w c bl H => ?_)
    (fun K shape d env k f h w c bl H => ?_) hleaf
  · obtain ⟨f', h', hr, hf', h1, h2, hm⟩ := tagged_runs (run := run) a
      (UInt64.ofNat tag) hle H.lay H.dn H.away H.base (by have := H.room; omega) H.bpOk H.envRel H.sl.rel (hhole shape.slotInfo H.hole)
      (H.vs.atom a fun i h => hvs i _ h) H.live H.sep
    rw [hcode]
    exact MSimAt.tick_done H.notHalted hr (by rw [hexec]) (by simp [hexec, Tick.cost]) hf'
      (by rw [hexec]; exact hrepr env _ (rd_length _ _ _) h1 h2) hm
  · have hs : Ty.slotSum ε α = true := by rw [← hconf K]; exact H.conf
    obtain ⟨hres, -⟩ := slotSum_facts hs
    obtain ⟨hpo, hpay⟩ := hpay hs
    have hN1 := Ty.slotN_pos hres
    have hfit : wordsFit [p] [[rpo ε α]] 1 (Ty.result ε α).slotN = true := by
      simp only [wordsFit]
      split
      · rfl
      · rename_i h0
        obtain ⟨hts, hp8⟩ := hpay.resolve_left h0
        have h8 := hpo.resolve_right h0
        have := wordPay_size hp8
        rcases Ty.slotTy_cases hres with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · omega
        · have hle' : 8 + p.size ≤ (Ty.result ε α).size := h8 ▸ hle
          simp only [hts, h8, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          refine ⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, ?_⟩, trivial⟩; unfold Ty.slotN at *; omega
    obtain ⟨f'', hr, hb, hlo, B, hBl, hBt, hBa, hw⟩ := ctorCode_reach (run := run)
      (.cons a .nil) ([[rpo ε α]], some tag) K _ (Ty.result ε α).size hN1 (Ty.slotN_le hres)
      H.tmOk.1 H.bpOk H.envRel H.sl.rel H.lay H.inSpan H.noWrap H.live H.sep
        (fun i k hk => H.sl.ok.range i k hk |>.1)
      hfit (by rcases Ty.slotTy_cases hres with ⟨h1, h2, _⟩ | ⟨h1, _, _⟩ <;> simp_all)
      (by simp [placements]; omega) ⟨hhole shape.slotInfo H.hole, trivial⟩
      ⟨H.vs.atom a fun i h => hvs i _ h, trivial⟩
    rw [hcode]
    simp only [resultCode, hs, ↓reduceIte]
    have hB0 : slice B 0 1 = [(UInt64.ofNat tag).toUInt8] := by
      cases B with
      | nil => simp [TagAt] at hBt
      | cons b _ => simp only [TagAt, List.head?_cons, Option.some.injEq] at hBt; simp [slice, hBt]
    exact MSimAt.tick_word H.notHalted hr (by rw [hexec]) (by simp [hexec, Tick.cost]) hb
      (fun y hy hy' => hlo y hy (Or.inl hy'))
      ⟨B, by rw [hexec]; exact hrepr env B hBl hB0 (hBa.1 _ (List.mem_singleton_self _)), hw⟩
      fun x hx => SProt.lt_word H.tmOk hx

theorem msound_ok {varTypes : List Ty} {ε α : Ty} (a : Atom varTypes α) :
    MSoundAt run (Exp.ok (ε := ε) a) cs :=
  msound_result a 1 (fun env => .ok (a.denote env)) (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (rpo_ok ε α)
    (fun h => ⟨((slotSum_facts h).2.1).imp_right fun h => h.2, (slotSum_facts h).2.2.2⟩)
    (fun _ B hl ht hp => result_repr_ok _ B hl ht hp) (fun _ H => a.noHole H)
    (fun i _ h => by simpa [Exp.VSafe] using h) fun _ _ _ => ⟨rfl, rfl⟩

theorem msound_err {varTypes : List Ty} {ε α : Ty} (a : Atom varTypes ε) :
    MSoundAt run (Exp.err (α := α) a) cs :=
  msound_result a 0 (fun env => .error (a.denote env)) (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (rpo_err ε α)
    (fun h => ⟨((slotSum_facts h).2.1).imp_right fun h => h.1, (slotSum_facts h).2.2.1⟩)
    (fun _ B hl ht hp => result_repr_err _ B hl ht hp) (fun _ H => a.noHole H)
    (fun i _ h => by simpa [Exp.VSafe] using h) fun _ _ _ => ⟨rfl, rfl⟩

/-! ## Scrutinees and arms -/

/-- A scrutinee's bytes are those of its owned variable, or, for a literal or a reference, a copy
at the watermark. -/
theorem scrut_spec {varTypes : List Ty} {t : Ty} (s : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} (hl : Lay bp n varTypes locs S W)
    (hbn : bp + n + t.size ≤ UInt64.size) (hf : f BP = UInt64.ofNat bp)
    (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hnh : ∀ m, s = .var m → (S.getD m.idx default).hole = none)
    (hbase : bl.cur.base.toNat = bp) (hroom : n + t.size ≤ bl.cur.size) (hne : ∀ m, s = .var m →
    (S.getD m.idx default).ext = none)
    (hns : ∀ m, s = .var m → (locs.getD m.idx default).isSlot = false) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f₁ h₁, Runs run bl (scrutPre s locs n) f h f₁ h₁ ∧ f₁ BP = f BP ∧
      (∀ a, a < UInt64.size → a < bp + n ∨ bp + n + t.size ≤ a →
        h₁ (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      scrutLoc s locs n ≤ n ∧
      Data.reprBytes (s.denote env) (rd h₁ (bp + scrutLoc s locs n) t.size) := by
  have hnL : bl.Covers bp (bp + n + t.size) := Blocks.Covers.cur (by omega) (by omega)
  cases s with
  | var m =>
    have hsing := hl.var m
    simp only [scrutPre, scrutLoc]
    split
    · rename_i o hρ
      have hA : (S.getD m.idx default).A = bp + o := by have := hsing.2.1; rw [hρ] at this; exact this.1
      have hs : o + t.size ≤ n := by have := hsing.slotLe; rw [hρ] at this; exact this
      refine ⟨f, h, Runs.skip _ _, rfl, fun _ _ _ => rfl, by omega, ?_⟩
      rw [← hA]; exact (henv.get m (hns m rfl)).1.exact (hnh m rfl) (hne m rfl)
       
    · rename_i o k hρ; have := hns m rfl; rw [hρ] at this; cases this
    · rename_i o hρ
      obtain ⟨f', B, hf', hBl, hBr, hr⟩ := atomTo_runs (run := run) (.var m) (d := n)
        hl (Lay.away hbase (Nat.le_refl _) hroom hl hab) (by omega) (by omega) hf henv hfe hnh
        (hnL.mono (Nat.le_refl _) (by omega)) (hnL.mono (Nat.le_refl _) (by omega)) hne hab hsep
      refine ⟨f', _, by simpa [atomTo, hρ] using hr, hf' BP (by decide) (by decide),
        fun a hU ha => wr_out (by omega) hU (by omega), Nat.le_refl _, ?_⟩
      rw [← hBl, rd_wr _ _ _ (by omega)]; exact hBr
    · rename_i o k hρ
      obtain ⟨f', B, hf', hBl, hBr, hr⟩ := atomTo_runs (run := run) (.var m) (d := n)
        hl (Lay.away hbase (Nat.le_refl _) hroom hl hab) (by omega) (by omega) hf henv hfe hnh
        (hnL.mono (Nat.le_refl _) (by omega)) (hnL.mono (Nat.le_refl _) (by omega)) hne hab hsep
      refine ⟨f', _, by simpa [atomTo, hρ] using hr, hf' BP (by decide) (by decide),
        fun a hU ha => wr_out (by omega) hU (by omega), Nat.le_refl _, ?_⟩
      rw [← hBl, rd_wr _ _ _ (by omega)]; exact hBr
  | lit v =>
    refine ⟨f, _, writeB_runs (.slot BP) _ n bp f h hf
      (by rw [Data.encodeBytes_length]; exact hnL.mono (by omega) (Nat.le_refl _))
      (by rw [Data.encodeBytes_length]; omega), rfl, fun a hU ha =>
      wr_out (by simp; omega) hU (by have e : (Data.shape t.carrier).size = t.size := rfl; simp at ha ⊢; omega), Nat.le_refl _, ?_⟩
    have e := rd_wr h (bp + n) (Data.encodeBytes v) (by simp; omega)
    rw [Data.encodeBytes_length] at e
    show Data.reprBytes v (rd _ (bp + n) t.size)
    rw [e]; exact Data.reprBytes_encode v

theorem rd_head {h : Heap} {A S : Nat} {b : UInt8} (hS : 1 ≤ S) (e : slice (rd h A S) 0 1 = [b]) :
    h (UInt64.ofNat A) = b := by
  cases S with
  | zero => omega
  | succ S => simpa [rd, slice] using e

/-- Copying a payload from inside the scrutinee's region `[ls, ls + S)`, where `ls + S ≤ n'`, to a
fresh variable at `n'`. -/
theorem payload_copy {ls po sz S n' bp : Nat} {f : Frame} {h : Heap} (hf : f BP = UInt64.ofNat bp)
    (hpo : po + sz ≤ S) (hls : ls + S ≤ n') (hb : bp + n' + sz ≤ UInt64.size)
    (hbL : bl.Covers bp (bp + n' + sz)) :
    ∃ f', f' BP = f BP ∧ Runs run bl (copyM (ls + po) n' sz) f h f'
      (wr h (bp + n') (rd h (bp + ls + po) sz)) := by
  obtain ⟨f', hf', hr⟩ := copyB_runs (run := run) (.slot BP) (.slot BP) (by decide)
    (by decide) sz (ls + po) n' bp bp f h hf hf (by omega) (by omega) (Or.inl (by omega))
    (hbL.mono (by omega) (by omega)) (hbL.mono (by omega) (by omega))
  exact ⟨f', hf' BP (by decide), by rw [← Nat.add_assoc] at hr; exact hr⟩

/-- Placing the scrutinee's bytes, then loading its tag byte into `RT`, then running `rest`. -/
theorem scrut_load {varTypes : List Ty} {t : Ty} (s : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    (hl : Lay bp n varTypes locs S W) (hbn : bp + n + t.size ≤ UInt64.size) (hf : f BP = UInt64.ofNat bp)
    (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hnh : ∀ m, s = .var m → (S.getD m.idx default).hole = none)
    (hbase : bl.cur.base.toNat = bp) (hroom : n + t.size ≤ bl.cur.size) (hne : ∀ m, s = .var m →
    (S.getD m.idx default).ext = none)
    (hns : ∀ m, s = .var m → (locs.getD m.idx default).isSlot = false) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep)
    (hw : w.halted = false) (ht : 1 ≤ t.size) :
    ∃ f₁ h₁, f₁ BP = UInt64.ofNat bp ∧ (∀ x, FR ≤ x → f₁ x = f x) ∧
      f₁ RT = (h₁ (UInt64.ofNat (bp + scrutLoc s locs n))).toUInt64 ∧
      (∀ a, a < UInt64.size → a < bp + n ∨ bp + n + t.size ≤ a →
        h₁ (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧ scrutLoc s locs n ≤ n ∧
      Data.reprBytes (s.denote env) (rd h₁ (bp + scrutLoc s locs n) t.size) ∧
      ∀ {α : Type} {rest : Stmt} {k : List Kont} {c : Nat} {Q : α → Frame → Heap → Prop}
        {prot pf : Nat → Prop} {r : Out α}, (∀ x, prot x → x < bp + n ∨ bp + n + t.size ≤ x) →
        MSimAt run bl ⟨rest, k, f₁, h₁, w, c, Blocks.any⟩ k Q prot r pf →
        MSimAt run bl ⟨.seq (scrutPre s locs n) (.seq (.load .w8 RT (.slot BP)
          (UInt64.ofNat (scrutLoc s locs n))) rest), k, f, h, w, c, Blocks.any⟩ k Q prot r pf := by
  obtain ⟨f₀, h₁, hr₁, hfb₀, hm₁, hls, hrep⟩ := scrut_spec (run := run) s hl hbn hf
    henv hfe hnh hbase hroom hne hns hab hsep
  have hnL : bl.Covers bp (bp + n + t.size) := Blocks.Covers.cur (by omega) (by omega)
  have hf₀ : f₀ BP = UInt64.ofNat bp := hfb₀.trans hf
  refine ⟨_, h₁, by rw [Frame.set_ne _ _ (by decide)]; exact hf₀,
    fun x hx => (Frame.set_keep f₀ _ (by decide) x hx).trans (hr₁.keep x hx),
    by simp only [Frame.set, ↓reduceIte, eval_slot, hf₀, ofNat_add_ofNat, Heap.load], hm₁, hls, hrep,
    fun hp hm => MSimAt.runs hw hr₁ hfb₀ (fun x hx hl => hm₁ x (hl.lt64 hsep) (hp x hx))
      (MSimAt.runs hw (Runs.load .w8 RT (.slot BP) _ f₀ h₁
        (acc_off (b := 1) (hnL.mono (by omega) (by omega)) (by omega) hf₀))
        (by rw [Frame.set_ne _ _ (by decide)]) (fun _ _ _ => rfl) hm)⟩

/-- An arm binds a fresh variable at `n'` holding the payload and runs the arm's code under one
more binder, in the context given by the enclosing term's hypotheses `H`. -/
theorem arm_step {varTypes : List Ty} {p t : Ty} (e : Exp fnSigs (p :: varTypes) t) (ih : MSoundAt run e cs)
    {e₀ : Exp fnSigs varTypes t} {tm : Tl} {n' d : Nat} {env : Env varTypes} {f₀ : Frame} {h₀ : Heap} {w : World}
    {shape : FrameShape} (H : MHyp run bl e₀ tm shape d env f₀ h₀ w cs) (A : ArmOk e₀ e tm shape.writable)
    {k : List Kont} {f : Frame} {h : Heap} {c : Nat} (v : p.carrier) (hnn : shape.frameBytes ≤ n')
    (hroom : n' + p.size + e.ownData ≤ bl.cur.size)
    (hf : f BP = UInt64.ofNat shape.frameBase)
    (henv : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (hfe : FEnvRel f env shape.locations shape.slotInfo)
    (hv : Data.reprBytes v (rd h (shape.frameBase + n') p.size))
    (hs : e.safeArgs run.oracle cs.sems (.cons v env) w) :
    MSimAt run bl ⟨lowerM e tm.up ⟨.own n' :: shape.locations, n' + p.size, d⟩ cs.targets, k, f, h, w, c, Blocks.any⟩ k (TQ tm shape.frameBase d shape.locations shape.slotInfo t)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable) (e.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons v env) w) (SProt shape.locations shape.writable) :=
  .unpush hnn (by omega) (ih.app (H.push A v hnn hroom hf henv hfe hv hs H.notHalted) k c)

/-- A continuation under a slot-resident binder runs after code `X`, which puts the binder's value
in the slots from `FR + slotsIn shape.locations` and keeps the slots below. -/
theorem slot_step {varTypes : List Ty} {p t : Ty} (e : Exp fnSigs (p :: varTypes) t) (ih : MSoundAt run e cs)
    {e₀ : Exp fnSigs varTypes t} {tm : Tl} {n' d : Nat} {env₀ env : Env varTypes} {f₀ : Frame} {h₀ : Heap} {w : World}
    {shape : FrameShape} (H : MHyp run bl e₀ tm shape d env₀ f₀ h₀ w cs)
    (A : ArmOk e₀ e tm shape.writable)
    {k : List Kont} {X : Stmt} {f f' : Frame} {h : Heap} {c : Nat} (v : p.carrier)
    (hX : Reaches run bl X f h f' h) (hlo : ∀ y, y < FR + slotsIn shape.locations → f' y = f y)
    (hsb : e.slotBind = true) (hword : WordsRel p v f' (FR + slotsIn shape.locations))
    (hnn : shape.frameBytes ≤ n')
    (hroom : n' + p.size + e.ownData ≤ bl.cur.size)
    (hf : f BP = UInt64.ofNat shape.frameBase)
    (henv : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (hfe : FEnvRel f env shape.locations shape.slotInfo)
    (hs : e.safeArgs run.oracle cs.sems (.cons v env) w) :
    MSimAt run bl ⟨.seq X (lowerM e tm.up ⟨.slot n' (FR + slotsIn shape.locations) p.slotN :: shape.locations, n' + p.size, d⟩ cs.targets),
        k, f, h, w, c, Blocks.any⟩ k (TQ tm shape.frameBase d shape.locations shape.slotInfo t)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable) (e.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons v env) w) (SProt shape.locations shape.writable) := by
  simp only [Exp.slotBind, Bool.and_eq_true] at hsb
  have hfb : f' BP = f BP := hlo BP (by simp only [FR, BP]; omega)
  exact MSimAt.reach H.notHalted hX hfb (fun _ _ _ => rfl) (fun x _ hp => hlo x (SProt.lt H.sl.ok hp))
    (.unpush hnn (by omega) (ih.app (H.pushSlot A v hnn hroom (hfb.trans hf) henv
      (hfe.below H.sl.ok fun x _ hx => hlo x hx) hsb.1.1 hword hs H.notHalted hsb.1.2) k c))

/-- An arm whose variable is a copy, at `shape.frameBytes + sz`, of the payload at `ls + po`, which
lies inside the scrutinee's `sz` bytes at `ls ≤ shape.frameBytes`. -/
theorem copy_arm {varTypes : List Ty} {p t : Ty} (e : Exp fnSigs (p :: varTypes) t) (ih : MSoundAt run e cs)
    {e₀ : Exp fnSigs varTypes t} {tm : Tl} {d : Nat} {env : Env varTypes} {f₀ : Frame} {h₀ : Heap} {w : World}
    {shape : FrameShape} (H : MHyp run bl e₀ tm shape d env f₀ h₀ w cs) (A : ArmOk e₀ e tm shape.writable)
    {k : List Kont} {f : Frame} {h : Heap} {c ls po sz : Nat} (v : p.carrier)
    (hpo : po + p.size ≤ sz) (hls : ls ≤ shape.frameBytes)
    (hf : f BP = UInt64.ofNat shape.frameBase)
    (henv : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (hfe : FEnvRel f env shape.locations shape.slotInfo)
    (hv : Data.reprBytes v (rd h (shape.frameBase + ls + po) p.size))
    (hroom : shape.frameBytes + sz + p.size + e.ownData ≤ bl.cur.size)
    (hs : e.safeArgs run.oracle cs.sems (.cons v env) w) :
    MSimAt run bl ⟨.seq (copyM (ls + po) (shape.frameBytes + sz) p.size)
        (lowerM e tm.up ⟨.own (shape.frameBytes + sz) :: shape.locations, shape.frameBytes + sz + p.size, d⟩ cs.targets), k, f, h, w, c, Blocks.any⟩ k
      (TQ tm shape.frameBase d shape.locations shape.slotInfo t) (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable) (e.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons v env) w) (SProt shape.locations shape.writable) := by
  have hcov := H.cov (m := shape.frameBytes + sz + p.size) (by omega)
  obtain ⟨f₂, hf₂, hr₂⟩ := payload_copy (run := run) (ls := ls) (po := po)
    (sz := p.size) (S := sz) (n' := shape.frameBytes + sz)
    (h := h) hf hpo (by omega) (by omega) (hcov.1.mono (by omega) (by omega))
  have hh₂ := rd_wr h (shape.frameBase + (shape.frameBytes + sz)) (rd h (shape.frameBase + ls + po) p.size) (by simp; omega)
  rw [rd_length] at hh₂
  refine MSimAt.runs H.notHalted hr₂ hf₂ (fun x hx hl => wr_out (by simp; omega) (hl.lt64 H.sep)
    (by unfold Prot at hx; simp; omega)) ?_
  exact arm_step e ih H A v (by omega) (by omega) (hf₂.trans hf)
    (henv.above H.layout fun a hl ha => wr_out (by simp; omega) (hl.lt64 H.sep) (by simp; omega))
    (hfe.keep hr₂.keep) (by rw [hh₂]; exact hv) hs

/-- An arm whose variable is the payload at `ls + po`, inside the scrutinee's `sz` bytes at
`ls ≤ shape.frameBytes`. The payload is loaded into the binder's frame slots when the binder is
slot-resident, and otherwise copied to `shape.frameBytes + sz`. -/
theorem arm_in {varTypes : List Ty} {p t : Ty} (e : Exp fnSigs (p :: varTypes) t) (ih : MSoundAt run e cs)
    {e₀ : Exp fnSigs varTypes t} {tm : Tl} {d : Nat} {env : Env varTypes} {f₀ : Frame} {h₀ : Heap} {w : World}
    {shape : FrameShape} (H : MHyp run bl e₀ tm shape d env f₀ h₀ w cs) (A : ArmOk e₀ e tm shape.writable)
    {k : List Kont} {f : Frame} {h : Heap} {c ls po sz : Nat} (v : p.carrier)
    (hpo : po + p.size ≤ sz) (hls : ls ≤ shape.frameBytes)
    (hf : f BP = UInt64.ofNat shape.frameBase)
    (henv : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (hfe : FEnvRel f env shape.locations shape.slotInfo)
    (hv : Data.reprBytes v (rd h (shape.frameBase + ls + po) p.size))
    (hroom : shape.frameBytes + sz + p.size + e.ownData ≤ bl.cur.size)
    (hs : e.safeArgs run.oracle cs.sems (.cons v env) w) :
    MSimAt run bl ⟨memArm e.slotBind p (FR + slotsIn shape.locations) BP (ls + po) (shape.frameBytes + sz)
        fun l => lowerM e tm.up ⟨l :: shape.locations, shape.frameBytes + sz + p.size, d⟩ cs.targets, k, f, h, w, c, Blocks.any⟩ k
      (TQ tm shape.frameBase d shape.locations shape.slotInfo t) (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable) (e.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons v env) w) (SProt shape.locations shape.writable) := by
  have hcov := H.cov (m := shape.frameBytes + sz + p.size) (by omega)
  unfold memArm; split
  · rename_i hsb
    obtain ⟨f', hld, -, hlo, hword⟩ := load_words (run := run)
      (K := FR + slotsIn shape.locations) (o := ls + po) (Ty.slotTy_of_bind hsb) hf (by decide)
      (Nat.le_add_right _ _) (by rw [← Nat.add_assoc]; exact hv)
      (hcov.1.mono (by omega) (by omega)) (by omega)
    exact slot_step e ih H A v hld hlo hsb hword (by omega) (by omega) hf henv hfe hs
  · exact copy_arm e ih H A v hpo hls hf henv hfe hv hroom hs

/-- An arm whose payload is in the frame slots from `src`, as for a slot-resident scrutinee. The
payload is moved into the binder's slots when the binder is slot-resident, and otherwise stored to
its memory at `shape.frameBytes + sz`, where `sz` is at least the payload's size. -/
theorem arm_slot {varTypes : List Ty} {p t : Ty} (e : Exp fnSigs (p :: varTypes) t) (ih : MSoundAt run e cs)
    {e₀ : Exp fnSigs varTypes t} {tm : Tl} {d : Nat} {env : Env varTypes} {f₀ : Frame} {h₀ : Heap} {w : World}
    {shape : FrameShape} (H : MHyp run bl e₀ tm shape d env f₀ h₀ w cs) (A : ArmOk e₀ e tm shape.writable)
    {k : List Kont} {f : Frame} {h : Heap} {c src cnt sz : Nat} (v : p.carrier)
    (hpay : p.size = 0 ∨ p.slotTy = true)
    (hsrc : src + p.slotN ≤ FR + slotsIn shape.locations) (hmin : min p.slotN cnt = p.slotN)
    (_hsz : p.size ≤ sz)
    (hf : f BP = UInt64.ofNat shape.frameBase)
    (henv : MEnvRel h shape.frameBase env shape.locations shape.slotInfo)
    (hfe : FEnvRel f env shape.locations shape.slotInfo)
    (hv0 : p.size = 0 → Data.reprBytes v []) (hw : p.slotTy = true → WordsRel p v f src)
    (hroom : shape.frameBytes + sz + p.size + e.ownData ≤ bl.cur.size)
    (hs : e.safeArgs run.oracle cs.sems (.cons v env) w) :
    MSimAt run bl ⟨slotArm e.slotBind p (FR + slotsIn shape.locations) src cnt (shape.frameBytes + sz)
        fun l => lowerM e tm.up ⟨l :: shape.locations, shape.frameBytes + sz + p.size, d⟩ cs.targets, k, f, h, w, c, Blocks.any⟩ k
      (TQ tm shape.frameBase d shape.locations shape.slotInfo t) (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable) (e.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons v env) w) (SProt shape.locations shape.writable) := by
  have hdn := H.dn
  have hcov := H.cov (m := shape.frameBytes + sz + p.size) (by omega)
  unfold slotArm; rw [hmin]; split
  · rename_i hsb
    obtain ⟨f', hr, hout, hval⟩ := movSlots_reach (run := run) p.slotN
      (x := FR + slotsIn shape.locations) (k := src) (f := f) (h := h) (Or.inr hsrc)
    obtain ⟨B, hB, hwB⟩ := hw (Ty.slotTy_of_bind hsb)
    exact slot_step e ih H A v hr (fun y hy => hout y (Or.inl hy)) hsb
      ⟨B, hB, wordsAt_iff.2 fun j hj => by rw [hval j hj]; exact wordsAt_iff.1 hwB j hj⟩
      (by omega) (by omega) hf henv hfe hs
  · -- the payload's bytes stored to the binder's memory
    obtain ⟨B, hBl, hBr, hrun⟩ : ∃ B : List UInt8, B.length = p.size ∧ Data.reprBytes v B ∧
        Runs run bl (stSlots (scalarWidth p.size) (.slot BP) (shape.frameBytes + sz) src p.slotN) f h f
          (wr h (shape.frameBase + (shape.frameBytes + sz)) B) := by
      rcases hpay with h0 | hts
      · have hn0 : p.slotN = 0 := by unfold Ty.slotN; omega
        refine ⟨[], by simp [h0], hv0 h0, ?_⟩
        rw [hn0]; exact Runs.skip f h
      · exact stSlots_words (run := run) (o := shape.frameBytes + sz) hts hf (hw hts)
          (hcov.1.mono (by omega) (by omega)) (by omega)
    have hh₂ := rd_wr h (shape.frameBase + (shape.frameBytes + sz)) B (by omega)
    rw [hBl] at hh₂
    refine MSimAt.runs H.notHalted hrun rfl (fun x hx hl => wr_out (by omega) (hl.lt64 H.sep)
      (by unfold Prot at hx; omega)) ?_
    exact arm_step e ih H A v (by omega) (by omega) hf
      (henv.above H.layout fun a hl ha => wr_out (by omega) (hl.lt64 H.sep) (by omega))
      hfe (by rw [hh₂]; exact hBr) hs

/-- The payload of a slot-resident sum with bytes `B` in the slots from `K` is in the words after
the tag's, at `po = 8`, or it is empty. -/
theorem slot_payload {t p : Ty} {po : Nat} {v : p.carrier} {B : List UInt8} {f : Frame} {K : Nat}
    (hres : t.slotTy = true) (hBl : B.length = t.size) (hwB : WordsAt f K B t.slotN)
    (hpay : p.size = 0 ∨ (p.slotTy = true ∧ p.size % 8 = 0))
    (hle : po + p.size ≤ t.size) (h8 : p.size = 0 ∨ po = 8)
    (hrep : Data.reprBytes v (slice B po p.size)) :
    (p.size = 0 → Data.reprBytes v []) ∧ (p.slotTy = true → WordsRel p v f (K + 1)) ∧
      p.slotN + 1 ≤ t.slotN := by
  refine ⟨fun h0 => by rwa [h0, show slice B po 0 = [] by simp [slice]] at hrep,
    fun hts => ?_, ?_⟩
  · have hp8 : p.size % 8 = 0 := by
      rcases hpay with h0 | h1
      · have := Ty.slotN_pos hts; unfold Ty.slotN at this; omega
      · exact h1.2
    have hp0 : p.size ≠ 0 := by have := Ty.slotN_pos hts; unfold Ty.slotN at this; omega
    have hr8 := h8.resolve_left hp0
    rcases Ty.slotTy_cases hres with ⟨h1, _, _⟩ | ⟨hsz8, _, _⟩
    · omega
    · refine ⟨_, hrep, ?_⟩
      rw [← wordsBytes_eq (by rw [hBl]; exact hsz8) hwB, hr8, wordPay_size hp8,
        show 8 = 8 * 1 by rfl, wordsBytes_slice _ _ _ _ _ (by have := wordPay_size hp8; omega)]
      exact wordsAt_wordsBytes _ _ _
  · rcases hpay with h0 | ⟨hts, hp8⟩
    · have : p.slotN = 0 := by unfold Ty.slotN; omega
      rw [this]; exact Ty.slotN_pos hres
    · have hp0 : p.size ≠ 0 := by have := Ty.slotN_pos hts; unfold Ty.slotN at this; omega
      have hr8 := h8.resolve_left hp0
      rcases Ty.slotTy_cases hres with ⟨h1, _, _⟩ | ⟨hsz8, _, _⟩
      · omega
      · have := wordPay_size hp8; omega

/-- A scrutinee in the frame slots from `K` is a variable `m`, at which the enclosing term `e` takes
no address and whose bytes `B` are in the frame words from `K`, above the scratch slots. The
instruction that masks the low byte of the first word into `RT` reads the tag, which is the first
byte of `B`. -/
theorem slot_scrut {varTypes : List Ty} {t u : Ty} {e : Exp fnSigs varTypes u} {tm : Tl} {s : Atom varTypes t} {locs : List Loc}
    {env : Env varTypes} {f : Frame} {h : Heap} {K : Nat} (hsl : SlotHyp e tm locs S env f)
    (hso : s.slotOf locs = some K) :
    ∃ m : Mem t varTypes, s = .var m ∧ e.noAddr m.idx = true ∧ (locs.getD m.idx default).nw = t.slotN ∧
      ∃ B : List UInt8, Data.reprBytes (env.get m) B ∧ B.length = t.size ∧ WordsAt f K B t.slotN ∧
        t.slotTy = true ∧ FR ≤ K ∧ K + t.slotN ≤ FR + slotsIn locs ∧
        Runs run bl (.bin .band RT (.slot K) (.imm 0xFF)) f h (f.set RT (f K &&& 0xFF)) h ∧
        (f.set RT (f K &&& 0xFF)) RT = (B.headD 0).toUInt64 := by
  cases s with
  | lit v => simp [Atom.slotOf] at hso
  | var m =>
  obtain ⟨hts, hnw, B, hB, hwB⟩ := hsl.rel.get m hso
  have hBl : B.length = t.size := Data.reprBytes_length hB
  have hran := hsl.ok.range m.idx K (Loc.base?_of_slot? hso)
  rw [hnw] at hran
  refine ⟨m, rfl, (hsl.na m.idx (Loc.isSlot_iff.2 ⟨K, hso⟩)).1, hnw, B, hB, hBl, hwB, hts, hran.1,
    hran.2, Runs.bin _ _ _ _ _ _, ?_⟩
  have hn1 := Ty.slotN_pos hts
  obtain ⟨b0, rest, rfl⟩ : ∃ b0 rest, B = b0 :: rest := by
    cases B with
    | nil => unfold Ty.slotN at hn1; simp at hBl; omega
    | cons b0 rest => exact ⟨b0, rest, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', t.slotN = m' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn1).symm⟩
  have hK0 : f K = decodeLE (b0 :: rest.take 7) := by
    have := hwB; rw [hm'] at this; rw [this.1]; rfl
  rw [Frame.set_same, hK0]; exact decodeLE_low b0 _ (by simp; omega)

/-- A `match` on a slot-resident scrutinee in the slots from `K` reads the tag from the low byte
of its first word and the payload from its next words. -/
theorem match_slot {varTypes : List Ty} {ε α t : Ty} (s : Atom varTypes (.result ε α)) (eE : Exp fnSigs (ε :: varTypes) t)
    (eO : Exp fnSigs (α :: varTypes) t) (ihE : MSoundAt run eE cs) (ihO : MSoundAt run eO cs) {tm : Tl}
    {d : Nat} {env : Env varTypes} {kk : List Kont}
    {f : Frame} {h : Heap} {w : World} {c K : Nat} {shape : FrameShape}
    (H : MHyp run bl (.match_ s eE eO) tm shape d env f h w cs)
    (hso : s.slotOf shape.locations = some K) :
    MSimAt run bl ⟨lowerM (.match_ s eE eO) tm (shape.code d) cs.targets, kk, f, h, w, c, Blocks.any⟩ kk (TQ tm shape.frameBase d shape.locations shape.slotInfo t)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable) ((Exp.match_ s eE eO).exec run.oracle cs.sems run.costModel cs.costs tm.hb env w) (SProt shape.locations shape.writable) := by
  obtain ⟨m, rfl, hna, hnw, B, hB, hBl, hwB, -, hFRK, hran, hr₁, hRT₁⟩ :=
    slot_scrut (run := run) (h := h) H.sl hso
  simp only [lowerM, hso]
  have hb := H.size; have hbL := H.room; have hs := H.safe
  simp only [Exp.ownData] at hb hbL; simp only [Exp.safeArgs, Exp.safe] at hs
  have hmE := Nat.le_max_left (ε.size + eE.ownData) (α.size + eO.ownData)
  have hmO := Nat.le_max_right (ε.size + eE.ownData) (α.size + eO.ownData)
  have hS1 := rpo_ok ε α; have hS2 := rpo_err ε α
  have hsum : Ty.slotSum ε α = true := by
    simp only [Exp.noAddr, Atom.isVar, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_self_eq_true] at hna
    simpa using hna.1.1
  obtain ⟨hres, hpo, hpE, hpA⟩ := slotSum_facts hsum
  have hinv := result_repr_inv _ _ hB
  have hf₁ : (f.set RT (f K &&& 0xFF)) BP = UInt64.ofNat shape.frameBase := by
    rw [Frame.set_ne _ _ (by decide)]; exact H.bpOk
  have hfe₁ := H.sl.rel.keep hr₁.keep
  have hw₁ : ∀ (p : Ty) (v : p.carrier), (p.slotTy = true → WordsRel p v f (K + 1)) →
      p.slotTy = true → WordsRel p v (f.set RT (f K &&& 0xFF)) (K + 1) := fun p v hw hts =>
    (hw hts).congr fun x hx _ => by
      rw [Frame.set_ne _ _ (by simp only [FR, RT] at hFRK ⊢; omega)]
  have hhd : ∀ b, slice B 0 1 = [b] → B.headD 0 = b := fun b hb => by
    cases B with
    | nil => simp [slice] at hb
    | cons b0 _ => simpa [slice] using hb
  cases hsv : (env.get m : Except ε.carrier α.carrier) with
  | error e =>
    obtain ⟨ht, hpe⟩ := hinv.2 e hsv
    obtain ⟨hv0, hw, hn⟩ := slot_payload hres hBl hwB hpE hS2
      (hpo.symm.imp And.left id) hpe
    have hA := arm_slot (run := run) (k := kk) (c := c + (Tick.match_ (width (.result ε α))).cost run.costModel) (sz :=
      (Ty.result ε α).size) (src := K + 1) (cnt := (Atom.var m).slotNw shape.locations - 1) eE ihE H H.matchE e
      (hpE.imp_right And.left) (by omega)
      (by simp only [Atom.slotNw, hnw]; omega) (by omega) hf₁ H.envRel hfe₁ hv0 (hw₁ _ _ hw)
      (by omega) (hs.1 e (by simpa [Atom.denote] using hsv))
    exact (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted hr₁ (by rw [hf₁, H.bpOk]) (fun _ _ _ => rfl)
      (MSimAt.ite_e H.notHalted (by rw [eval_slot, hRT₁, hhd 0 ht]; rfl) hA))).of_eq
      (by simp [Exp.exec, Atom.denote, hsv, Tl.hb_up]) (by simp [Exp.exec, Atom.denote, hsv, Tl.hb_up])
      (by simp [Exp.exec, Atom.denote, hsv, Tick.cost, Tl.hb_up])
  | ok v =>
    obtain ⟨ht, hpv⟩ := hinv.1 v hsv
    obtain ⟨hv0, hw, hn⟩ := slot_payload hres hBl hwB hpA hS1
      (hpo.symm.imp And.right id) hpv
    have hA := arm_slot (run := run) (k := kk) (c := c + (Tick.match_ (width (.result ε α))).cost run.costModel) (sz :=
      (Ty.result ε α).size) (src := K + 1) (cnt := (Atom.var m).slotNw shape.locations - 1) eO ihO H H.matchO v
      (hpA.imp_right And.left) (by omega)
      (by simp only [Atom.slotNw, hnw]; omega) (by omega) hf₁ H.envRel hfe₁ hv0 (hw₁ _ _ hw)
      (by omega) (hs.2 v (by simpa [Atom.denote] using hsv))
    exact (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted hr₁ (by rw [hf₁, H.bpOk]) (fun _ _ _ => rfl)
      (MSimAt.ite_t H.notHalted (by rw [eval_slot, hRT₁, hhd 1 ht]; decide) hA))).of_eq
      (by simp [Exp.exec, Atom.denote, hsv, Tl.hb_up]) (by simp [Exp.exec, Atom.denote, hsv, Tl.hb_up])
      (by simp [Exp.exec, Atom.denote, hsv, Tick.cost, Tl.hb_up])

/-- A `match` on a `Result` tests the tag byte, copies the payload and runs the arm. A
slot-resident scrutinee is tested and taken apart in its frame slots. -/
theorem msound_match {varTypes : List Ty} {ε α t : Ty} (s : Atom varTypes (.result ε α)) (eE : Exp fnSigs (ε :: varTypes) t)
    (eO : Exp fnSigs (α :: varTypes) t) (ihE : MSoundAt run eE cs) (ihO : MSoundAt run eO cs) :
    MSoundAt run (.match_ s eE eO) cs := by
  refine fun tm shape d env k f h w c bl H => ?_
  cases hso : s.slotOf shape.locations with
  | some K => exact match_slot s eE eO ihE ihO H hso
  | none =>
  simp only [lowerM, hso]
  have hb := H.size; have hbL := H.room; have hs := H.safe
  simp only [Exp.ownData] at hb hbL; simp only [Exp.safeArgs, Exp.safe] at hs
  have hmE := Nat.le_max_left (ε.size + eE.ownData) (α.size + eO.ownData)
  have hmO := Nat.le_max_right (ε.size + eE.ownData) (α.size + eO.ownData)
  have hS1 := rpo_ok ε α; have hS2 := rpo_err ε α
  have hS0 : 1 ≤ (Ty.result ε α).size := by have := rpo_ge ε α; omega
  obtain ⟨f₁, h₁, hf₁, hfk₁, hRT, hm₁, hls, hrep, hpre⟩ := scrut_load (run := run) s
    H.lay (by omega) H.bpOk H.envRel H.sl.rel (s.noHole fun i H' h' => (H.hole i H' h').1) H.base
    (by omega) (H.vs.atom s fun i h => by simp only [Exp.VSafe, Bool.and_eq_true] at h; simpa using h.1.1)
    (fun m e => by subst e; unfold Loc.isSlot; simp only [Atom.slotOf] at hso; rw [hso]; rfl)
    H.live H.sep H.notHalted hS0
  have hfe₁ := H.sl.rel.keep hfk₁
  have hinv := result_repr_inv _ _ hrep
  have henv₁ := H.envRel.above H.layout fun a hl ha => hm₁ a (hl.lt64 H.sep) (by omega)
  have hp : ∀ x, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes
      shape.slotInfo shape.writable x → x < shape.frameBase + shape.frameBytes ∨
      shape.frameBase + shape.frameBytes + (Ty.result ε α).size ≤ x := fun x hx => by
    have := hx.1; omega
  cases hsv : (s.denote env : Except ε.carrier α.carrier) with
  | error e =>
    obtain ⟨ht, hpe⟩ := hinv.2 e hsv
    have hA := arm_in (run := run) (k := k) (c := c + (Tick.match_ (width (.result ε α))).cost run.costModel) eE ihE H H.matchE e
      hS2 hls hf₁ henv₁ hfe₁ (by rw [rd_slice _ _ _ _ _ (by omega)]; exact hpe) (by omega)
      (hs.1 e hsv)
    exact (MSimAt.tick H.notHalted (hpre hp (MSimAt.ite_e H.notHalted
      (by rw [eval_slot, hRT, rd_head hS0 ht]; rfl) hA))).of_eq
      (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tick.cost, Tl.hb_up])
  | ok v =>
    obtain ⟨ht, hpv⟩ := hinv.1 v hsv
    have hA := arm_in (run := run) (k := k) (c := c + (Tick.match_ (width (.result ε α))).cost run.costModel) eO ihO H H.matchO v
      hS1 hls hf₁ henv₁ hfe₁ (by rw [rd_slice _ _ _ _ _ (by omega)]; exact hpv) (by omega)
      (hs.2 v hsv)
    exact (MSimAt.tick H.notHalted (hpre hp (MSimAt.ite_t H.notHalted
      (by rw [eval_slot, hRT, rd_head hS0 ht]; decide) hA))).of_eq
      (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tl.hb_up]) (by simp [Exp.exec, hsv, Tick.cost, Tl.hb_up])

end

end Millipede.Flat
