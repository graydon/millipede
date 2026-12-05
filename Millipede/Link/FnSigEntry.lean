module

public import Millipede.Compile.LowerSigEntry
public import Millipede.Compile.LowerSigSim
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The body's hypotheses at the entry of a function compiled by its convention

A function that the module compiles by its convention (`addFnSig`, `fnCodeSig`) is entered by a
call by signature. Its frame then holds the parameters' words from slot `FR`, the last parameter's
word in `FR`, and its own block is the block the call pushed. A parameter that the convention
passes by address arrives as the address of a copy in the caller's memory. The entry code
(`paramEntry`) moves each word to where the body keeps it.

`fnSigEntry_mhyp` says that the entry code leaves the lowering's hypotheses `MHyp` for the body, at
the frame `FrameShape.sigCallee`, whenever the arguments hold the parameters' values
(`ArgsHold`), the copies are apart and live in the caller's blocks, and the body's static facts and
safety hold. This is the callee's half of a call by signature: with it, a function compiled by its
convention meets the contract `SigHookSound` that its callers assume.

Theorem map:
- `Lay.sigParams` (with `Away.sigParams`, `OutAll.sigParams`, `NoPtrs.paramLocsSig`) gives the
  layout invariant of the parameters, `LiveS.sigParams` their liveness and `SlotsOk.paramLocsSig`
  the numbering of their slots.
- `entryMem_out` says the entry code writes only the function's own parameter bytes, and
  `MEnvRel.sigParams` that the memory after it represents the parameters kept in memory.
- `FEnvRel.sigParams` reads the parameters kept in slots off `EntrySlots`.
- `fnSigEntry_mhyp` assembles them with `paramEntry_reaches`.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig}

/-- What is known at run time of the parameters `ps` of a function compiled by its convention,
number `j` first, from offset `o` of its block at `base`, with argument words `ws`: a parameter that
arrives as a word has its storage at its offset, and any other parameter's value is the caller's
copy at the address its word holds. -/
def sigParamS (cw : Nat → Bool) (base : Nat) : List Ty → List UInt64 → Nat → Nat → List SI
  | t :: ts, w :: ws, o, j =>
    (if cw j then ⟨base + o, none, none⟩ else ⟨w.toNat, none, none⟩) ::
      sigParamS cw base ts ws (o + if cw j then t.size else 8) (j + 1)
  | _, _, _, _ => []

/-- The frame of a function with convention `c` and body `body` entered with argument words `ws`
in the block at `base`. The locations are those its code was lowered with, every parameter is
writable, and the frame covers the parameters' bytes and the result. The run-time knowledge and
the writable flags are used only in proofs. -/
def FrameShape.sigCallee (c : SigConv) {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r)
    (ws : List UInt64) (base : Nat) : FrameShape :=
  { locations := (fnFrameSig c body).paramLocs
    slotInfo := sigParamS c.wordParam base ps ws 0 0
    writable := allW ps
    frameBase := base
    frameBytes := (fnFrameSig c body).paramBytes + r.size }

/-- Every copy that the parameters `ps` from number `j` pass by address lies apart from the range
`[lo, lo + len)`. -/
def CopiesOut (cw : Nat → Bool) (lo len : Nat) (ps : List Ty) (ws : List UInt64) (j : Nat) : Prop :=
  ∀ x ∈ copyRanges cw ps ws j, Disj lo len x.1 x.2

theorem copyRanges_cons (cw : Nat → Bool) (t : Ty) (ts : List Ty) (w : UInt64) (ws : List UInt64)
    (j : Nat) : copyRanges cw (t :: ts) (w :: ws) j =
      (if cw j then [] else [(w.toNat, t.size)]) ++ copyRanges cw ts ws (j + 1) := rfl

theorem CopiesOut.tail {cw : Nat → Bool} {lo len : Nat} {t : Ty} {ts : List Ty} {w : UInt64}
    {ws : List UInt64} {j : Nat} (h : CopiesOut cw lo len (t :: ts) (w :: ws) j) :
    CopiesOut cw lo len ts ws (j + 1) :=
  fun x hx => h x (by rw [copyRanges_cons]; exact List.mem_append_right _ hx)

theorem CopiesOut.head {cw : Nat → Bool} {lo len : Nat} {t : Ty} {ts : List Ty} {w : UInt64}
    {ws : List UInt64} {j : Nat} (h : CopiesOut cw lo len (t :: ts) (w :: ws) j) (hc : cw j = false) :
    Disj lo len w.toNat t.size :=
  h (w.toNat, t.size) (by rw [copyRanges_cons, hc]; simp)

theorem CopiesOut.mono {cw : Nat → Bool} {lo len lo' len' : Nat} {ps : List Ty} {ws : List UInt64}
    {j : Nat} (h : CopiesOut cw lo len ps ws j) (h1 : lo ≤ lo') (h2 : lo' + len' ≤ lo + len) :
    CopiesOut cw lo' len' ps ws j :=
  fun x hx => by have := h x hx; unfold Disj at *; omega

/-- The arguments hold one word per parameter. -/
theorem ArgsHold.length {wp : Nat → Bool} {h : Heap} : ∀ {ps : List Ty} {penv : Env ps}
    {ws : List UInt64} {j : Nat}, ArgsHold wp h penv ws j → ws.length = ps.length
  | _, .nil, [], _, _ => rfl
  | _, .cons _ _, _ :: _, _, hA => by simp [ArgsHold.length hA.2]
  | _, .nil, _ :: _, _, hA => hA.elim
  | _, .cons _ _, [], _, hA => hA.elim

section lists
variable (cw bw : Nat → Bool)

/-- The parameters' slots are numbered as `SlotsOk` requires. -/
theorem SlotsOk.paramLocsSig : ∀ (ps : List Ty) (o j : Nat), SlotsOk (paramLocsSig cw bw ps o j)
  | [], _, _ => trivial
  | t :: ts, o, j => by
    refine ⟨fun k hk => ?_, SlotsOk.paramLocsSig ts _ _⟩
    revert hk
    cases cw j <;> cases bw j <;> simp <;> omega

/-- The parameters have no pointer slots. -/
theorem NoPtrs.paramLocsSig : ∀ (ps : List Ty) (o j : Nat), NoPtrs (paramLocsSig cw bw ps o j)
  | [], _, _ => trivial
  | t :: ts, o, j => by
    refine ⟨?_, NoPtrs.paramLocsSig ts _ _⟩
    cases cw j <;> cases bw j <;> rfl

/-- A parameter kept in a frame slot arrives as a word that the body keeps in a slot. -/
theorem paramLocsSig_isSlot : ∀ (ps : List Ty) (o j i : Nat),
    ((paramLocsSig cw bw ps o j).getD i default).isSlot = true → cw (j + i) = true ∧ bw (j + i) = true
  | [], o, j, i, h => by
    rw [show paramLocsSig cw bw [] o j = [] from rfl] at h
    cases i <;> first | simp [Loc.isSlot] at h | exact absurd h (by decide)
  | t :: ts, o, j, 0, h => by
    revert h
    simp only [Flat.paramLocsSig, List.getD_cons_zero, Nat.add_zero]
    cases cw j <;> cases bw j <;> simp [Loc.isSlot]
  | t :: ts, o, j, i + 1, h => by
    simp only [Flat.paramLocsSig, List.getD_cons_succ] at h
    have := paramLocsSig_isSlot ts _ (j + 1) i h
    rwa [show j + (i + 1) = j + 1 + i by omega]

/-- No parameter has a hole or an extent. -/
theorem sigParamS_none (B : Nat) : ∀ (ps : List Ty) (ws : List UInt64) (o j i : Nat),
    ((sigParamS cw B ps ws o j).getD i default).hole = none ∧
      ((sigParamS cw B ps ws o j).getD i default).ext = none
  | [], _, _, _, i => by cases i <;> exact ⟨rfl, rfl⟩
  | _ :: _, [], _, _, i => by cases i <;> exact ⟨rfl, rfl⟩
  | t :: ts, w :: ws, o, j, 0 => by simp only [sigParamS, List.getD_cons_zero]; split <;> simp
  | t :: ts, w :: ws, o, j, i + 1 => by
    simp only [sigParamS, List.getD_cons_succ]; exact sigParamS_none B ts ws _ _ i

/-- The parameters from offset `o'` are away from `[o, o + sz)` when that range ends at `o'` and
the copies are apart from it. -/
theorem Away.sigParams (B : Nat) {o sz : Nat} : ∀ (ps : List Ty) (ws : List UInt64) (o' j : Nat),
    o + sz ≤ o' → CopiesOut cw (B + o) sz ps ws j →
    Away B o sz ps (paramLocsSig cw bw ps o' j) (sigParamS cw B ps ws o' j)
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _ => by simp only [Flat.paramLocsSig, sigParamS]; trivial
  | t :: ts, w :: ws, o', j, ho, hc => by
    have ih := Away.sigParams B ts ws (o' + if cw j then t.size else 8) (j + 1)
      (by split <;> omega) hc.tail
    cases hj : cw j
    · have hd := hc.head hj
      simp only [Bool.false_eq_true, ↓reduceIte, Flat.paramLocsSig, sigParamS, hj] at ih ⊢
      exact ⟨Or.inl (by simp only [Loc.off]; omega), by simpa using hd, by simpa using ih⟩
    · cases hb : bw j <;> simp only [Bool.false_eq_true, ↓reduceIte, Flat.paramLocsSig, sigParamS, hj, hb] at ih ⊢ <;>
        exact ⟨Or.inl (by simp only [Loc.off]; omega),
          by simp only [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega, by simpa using ih⟩

/-- Every parameter's storage is outside a range apart from the parameters' bytes and the copies. -/
theorem OutAll.sigParams (B : Nat) {A sz : Nat} : ∀ (ps : List Ty) (ws : List UInt64) (o j : Nat),
    CopiesOut cw A sz ps ws j → Disj A sz (B + o) (ptrFrame cw ps j) →
    OutAll A sz ps (sigParamS cw B ps ws o j)
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _ => by simp only [sigParamS]; trivial
  | t :: ts, w :: ws, o, j, hc, hd => by
    simp only [ptrFrame] at hd
    have ih := OutAll.sigParams B ts ws (o + if cw j then t.size else 8) (j + 1) hc.tail
      (by revert hd; unfold Disj; cases cw j <;> simp <;> omega)
    cases hj : cw j <;> simp only [Bool.false_eq_true, ↓reduceIte, sigParamS, hj] at ih hd ⊢
    · exact ⟨by simpa [Disj] using hc.head hj, by simpa using ih⟩
    · exact ⟨by simp only [SI.Out_mk, SI.sz_mk_none]; unfold Disj at *; omega, by simpa using ih⟩

/-- The parameters form a layout for any choice of writable variables: a word the body keeps in a
slot or in memory has its bytes at its offset, and any other parameter has the address of its
copy in a slot, the copies apart from one another and from the parameters' bytes. -/
theorem Lay.sigParams (B : Nat) : ∀ (ps : List Ty) (ws : List UInt64) (o j : Nat) (W : List Bool),
    ws.length = ps.length →
    (copyRanges cw ps ws j).Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) →
    CopiesOut cw (B + o) (ptrFrame cw ps j) ps ws j →
    Lay B (o + ptrFrame cw ps j) ps (paramLocsSig cw bw ps o j) (sigParamS cw B ps ws o j) W
  | [], [], _, _, _, _, _, _ => trivial
  | t :: ts, w :: ws, o, j, W, hl, hp, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [copyRanges_cons, List.pairwise_append] at hp
    have hct : CopiesOut cw (B + (o + if cw j then t.size else 8))
        (ptrFrame cw ts (j + 1)) ts ws (j + 1) :=
      hc.tail.mono (by split <;> omega) (by simp only [ptrFrame]; split <;> omega)
    have ih := Lay.sigParams B ts ws (o + if cw j then t.size else 8) (j + 1) W.tail hl hp.2.1 hct
    have ha := Away.sigParams cw bw B (o := o) (sz := if cw j then t.size else 8) ts ws
      (o + if cw j then t.size else 8) (j + 1) (Nat.le_refl _)
      (hc.tail.mono (Nat.le_refl _) (by simp only [ptrFrame]; omega))
    cases hj : cw j
    · -- a parameter passed by address: its address in a slot, its value in the caller's copy
      simp only [Bool.false_eq_true, ↓reduceIte, hj] at ih ha hct
      have hd := hc.head hj
      simp only [ptrFrame, hj, ite_false, Bool.false_eq_true] at hd
      have hout : OutAll w.toNat t.size ts (sigParamS cw B ts ws (o + 8) (j + 1)) :=
        OutAll.sigParams cw B ts ws _ _ (fun x hx => by
          have := hp.2.2 (w.toNat, t.size) (by simp [hj]) x hx
          unfold Disj; omega) (by unfold Disj at hd ⊢; omega)
      have := Lay.pushAref (bp := B) (n := o + 8 + ptrFrame cw ts (j + 1)) t (W.headD false)
        (K := FR + slotsIn (paramLocsSig cw bw ts (o + 8) (j + 1))) ih ha
        (by unfold Disj at hd ⊢; omega) hout (NoPtrs.paramLocsSig cw bw ts _ _)
        (by omega) (Nat.le_refl _)
      simp only [Flat.paramLocsSig, sigParamS, ptrFrame, hj, ite_false, Bool.false_eq_true]
      rw [show o + (8 + ptrFrame cw ts (j + 1)) = o + 8 + ptrFrame cw ts (j + 1) by omega]
      cases W <;> exact this
    · -- a word, kept in a slot or in memory at its offset
      simp only [↓reduceIte, hj] at ih ha hct
      have hlo : ∀ l : Loc, (l = .own o ∨ ∃ K w, l = .slot o K w) →
          Lay B (o + t.size + ptrFrame cw ts (j + 1)) (t :: ts) (l :: paramLocsSig cw bw ts (o + t.size) (j + 1))
            (⟨B + o, none, none⟩ :: sigParamS cw B ts ws (o + t.size) (j + 1)) (W.headD false :: W.tail) :=
        fun l hl => Lay.pushAtL t (W.headD false) hl ih ha (by omega) (Nat.le_refl _)
      simp only [Flat.paramLocsSig, sigParamS, ptrFrame, hj, ite_true]
      rw [show o + (t.size + ptrFrame cw ts (j + 1)) = o + t.size + ptrFrame cw ts (j + 1) by omega]
      cases hb : bw j <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · have := hlo (.own o) (Or.inl rfl); cases W <;> exact this
      · have := hlo (.slot o (FR + slotsIn (paramLocsSig cw bw ts (o + t.size) (j + 1))) 1)
          (Or.inr ⟨_, _, rfl⟩)
        cases W <;> exact this

/-- The parameters' storage is live in the callee's pushed block state and outside its free part:
a word kept at its offset in the callee's block below the watermark, and a copy in the caller's
blocks. -/
theorem LiveS.sigParams {bl : Blocks} {d n' : Nat} (hs : (bl.push d).Sep) (hn' : n' ≤ d) :
    ∀ (ps : List Ty) (ws : List UInt64) (o j : Nat), o + ptrFrame cw ps j ≤ n' →
      (∀ x ∈ copyRanges cw ps ws j, bl.Covers x.1 (x.1 + x.2)) →
      LiveS (bl.push d) ((bl.calleeBase d).toNat + n') ps (sigParamS cw (bl.calleeBase d).toNat ps ws o j)
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _ => by simp only [sigParamS]; trivial
  | t :: ts, w :: ws, o, j, ho, hcov => by
    have hb : (bl.push d).cur.base.toNat = (bl.calleeBase d).toNat := by simp [Blocks.push]
    have hsz : (bl.push d).cur.size = d := by simp [Blocks.push]
    have ih := LiveS.sigParams hs hn' ts ws (o + if cw j then t.size else 8) (j + 1)
      (by simp only [ptrFrame] at ho; omega)
      (fun x hx => hcov x (by rw [copyRanges_cons]; exact List.mem_append_right _ hx))
    simp only [ptrFrame] at ho
    cases hj : cw j <;> simp only [Bool.false_eq_true, ↓reduceIte, sigParamS, hj] at ih ho ⊢
    · -- a copy in the caller's blocks, outside the callee's block
      have hA : bl.Covers w.toNat (w.toNat + t.size) := hcov (w.toNat, t.size) (by rw [copyRanges_cons, hj]; simp)
      refine ⟨⟨?_, ?_⟩, ih⟩
      · show (bl.push d).Covers w.toNat (w.toNat + SI.sz _ t); rw [SI.sz_mk_none]; exact hA.push d
      · have := Blocks.Covers.out_callee hs hA
        rw [SI.Out_mk, SI.sz_mk_none, hb, hsz]; unfold Disj; omega
    · exact ⟨SI.Live.own hb (by omega) (by omega), ih⟩

/-- The arguments' words arrive in the frame slots from `FR`, the last parameter's word in `FR`. -/
def Arrived (G : Frame) (ws : List UInt64) : Prop := ∀ i, i < ws.length → G (FR + i) = ws.reverse[i]?.getD 0

theorem Arrived.tail {G : Frame} {w : UInt64} {ws : List UInt64} (h : Arrived G (w :: ws)) :
    Arrived G ws := fun i hi => by
  rw [h i (by simp; omega)]
  simp [List.getElem?_append_left, hi]

theorem Arrived.head {G : Frame} {w : UInt64} {ws : List UInt64} (h : Arrived G (w :: ws)) :
    G (FR + ws.length) = w := by
  rw [h ws.length (by simp)]; simp

/-- The entry code writes only the parameters' bytes `[B + o, B + o + ptrFrame)` of the function's
block at `B`, because each word it stores is a one-word scalar stored at its offset. -/
theorem entryMem_out (G : Frame) (B : Nat) (hbp : G BP = UInt64.ofNat B) (h : Heap) :
    ∀ (ps : List Ty) (penv : Env ps) (ws : List UInt64) (o j : Nat) (h₀ : Heap),
    ArgsHold cw h₀ penv ws j → Arrived G ws →
    (∀ i, cw (j + i) = true → (ps.getD i .unit).wordTy = true) →
    B + o + ptrFrame cw ps j ≤ 2 ^ 64 →
    ∀ a, a < 2 ^ 64 → ¬ (B + o ≤ a ∧ a < B + o + ptrFrame cw ps j) →
      entryMem cw bw (G BP) G ps o j h (UInt64.ofNat a) = h (UInt64.ofNat a)
  | [], .nil, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: _, .cons _ _, [], _, _, _, hA, _, _, _, _, _, _ => hA.elim
  | t :: ts, .cons v env, w :: ws, o, j, h₀, hA, hG, hwt, hB, a, ha, hout => by
    have hl : ws.length = ts.length := hA.2.length
    have hwt' : ∀ i, cw (j + 1 + i) = true → (ts.getD i .unit).wordTy = true := fun i hi => by
      have := hwt (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi); simpa using this
    simp only [ptrFrame] at hB hout
    have ih := entryMem_out G B hbp h ts env ws (o + if cw j then t.size else 8) (j + 1) h₀ hA.2
      hG.tail hwt' (by revert hB; cases cw j <;> simp <;> omega) a ha (by revert hout; cases cw j <;> simp <;> omega)
    have hS : UInt64.size = 2 ^ 64 := rfl
    simp only [entryMem]
    cases hc : cw j <;> cases hb : bw j <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Bool.not_true,
        Bool.not_false] at ih hout hB ⊢
    · exact ih
    · exact ih
    · -- a word that the body addresses is stored at its offset
      have hW : WordRel t v w := by have := hA.1; simpa [hc] using this
      have ht : t.wordTy = true := by simpa using hwt 0 (by simpa using hc)
      obtain ⟨Bs, hlen, -, he⟩ := store_wordRel ht hW
        (entryMem cw bw (G BP) G ts (o + t.size) (j + 1) h) (B + o)
      rw [show G BP + UInt64.ofNat o = UInt64.ofNat (B + o) by rw [hbp, ofNat_add_ofNat], ← hl, hG.head, he, wr_out (by rw [hS, hlen]; omega) (by rw [hS]; omega)
        (by rw [hlen]; omega)]
      exact ih
    · exact ih

/-- Every byte that the parameters' representation reads lies in the parameters' bytes of the
function's block or in a copy. -/
theorem vis_sigParams (B : Nat) : ∀ (ps : List Ty) (ws : List UInt64) (o j x : Nat),
    Vis B ps (paramLocsSig cw bw ps o j) (sigParamS cw B ps ws o j) x →
    (B + o ≤ x ∧ x < B + o + ptrFrame cw ps j) ∨ ∃ y ∈ copyRanges cw ps ws j, y.1 ≤ x ∧ x < y.1 + y.2
  | [], _, _, _, _, hv => hv.elim
  | _ :: _, [], _, _, _, hv => hv.elim
  | t :: ts, w :: ws, o, j, x, hv => by
    rw [show ptrFrame cw (t :: ts) j = (if cw j then t.size else 8) + ptrFrame cw ts (j + 1) from rfl,
      copyRanges_cons]
    rcases hv with ⟨hin, -⟩ | ⟨o', w', hp, -⟩ | hv
    · cases hc : cw j
      · right; refine ⟨(w.toNat, t.size), by simp, ?_⟩
        simp [hc, InR] at hin; omega
      · left; simp [hc, InR] at hin; simp only [↓reduceIte]; omega
    · revert hp; cases cw j <;> cases bw j <;> simp
    · rcases vis_sigParams B ts ws _ (j + 1) x hv with h | ⟨y, hy, h⟩
      · left; revert h; cases cw j <;> simp <;> omega
      · right; exact ⟨y, List.mem_append_right _ hy, h⟩

/-- The memory after the entry code represents every parameter kept in memory: a word that the
body addresses at its offset, where the entry code stored it, and a parameter passed by address
in the caller's copy, which the entry code leaves alone. -/
theorem MEnvRel.sigParams (G : Frame) (B : Nat) (hbp : G BP = UInt64.ofNat B) :
    ∀ (ps : List Ty) (penv : Env ps) (ws : List UInt64) (o j : Nat) (h : Heap),
    ArgsHold cw h penv ws j → Arrived G ws →
    (∀ i, cw (j + i) = true → (ps.getD i .unit).wordTy = true) →
    B + o + ptrFrame cw ps j ≤ 2 ^ 64 → CopiesOut cw (B + o) (ptrFrame cw ps j) ps ws j →
    (∀ x ∈ copyRanges cw ps ws j, x.1 + x.2 ≤ 2 ^ 64) →
    MEnvRel (entryMem cw bw (G BP) G ps o j h) B penv (paramLocsSig cw bw ps o j) (sigParamS cw B ps ws o j)
  | [], .nil, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ :: _, .cons _ _, [], _, _, _, hA, _, _, _, _, _ => hA.elim
  | t :: ts, .cons v env, w :: ws, o, j, h, hA, hG, hwt, hB, hc, hcb => by
    have hl : ws.length = ts.length := hA.2.length
    have hwt' : ∀ i, cw (j + 1 + i) = true → (ts.getD i .unit).wordTy = true := fun i hi => by
      have := hwt (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi); simpa using this
    have hcb' : ∀ x ∈ copyRanges cw ts ws (j + 1), x.1 + x.2 ≤ 2 ^ 64 :=
      fun x hx => hcb x (by rw [copyRanges_cons]; exact List.mem_append_right _ hx)
    have hct := hc.tail
    simp only [ptrFrame] at hB hct
    have ih := MEnvRel.sigParams G B hbp ts env ws (o + if cw j then t.size else 8) (j + 1) h hA.2
      hG.tail hwt' (by revert hB; cases cw j <;> simp <;> omega)
      (hct.mono (by split <;> omega) (by split <;> omega)) hcb'
    have hS : UInt64.size = 2 ^ 64 := rfl
    simp only [entryMem, Flat.paramLocsSig, sigParamS]
    cases hcw : cw j
    · -- a parameter passed by address: its value is the caller's copy, which the entry leaves
      have hd := hc.head hcw
      simp only [ptrFrame, hcw, Bool.false_eq_true, ↓reduceIte] at hd hB
      have hcw8 := hcb (w.toNat, t.size) (by rw [copyRanges_cons, hcw]; simp)
      simp only [hcw, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at ih ⊢
      refine ⟨fun _ => VarRel.of_exact ?_, trivial, ih⟩
      show Data.reprBytes v (rd _ w.toNat t.size)
      rw [rd_congr fun i hi => entryMem_out cw bw G B hbp h ts env ws (o + 8) (j + 1) h hA.2 hG.tail hwt'
        (by omega) _ (by simp only at hcw8; omega) (by unfold Disj at hd; omega)]
      have := hA.1; simpa [hcw] using this
    · have ht : t.wordTy = true := by simpa using hwt 0 (by simpa using hcw)
      have hW : WordRel t v w := by have := hA.1; simpa [hcw] using this
      simp only [hcw, ↓reduceIte] at ih hB hct ⊢
      cases hbw : bw j <;> simp only [Bool.not_false, Bool.not_true, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · -- a word that the body addresses: stored at its offset
        obtain ⟨Bs, hlen, hrep, he⟩ := store_wordRel ht hW
          (entryMem cw bw (G BP) G ts (o + t.size) (j + 1) h) (B + o)
        rw [show G BP + UInt64.ofNat o = UInt64.ofNat (B + o) by rw [hbp, ofNat_add_ofNat], ← hl, hG.head, he]
        refine ⟨fun _ => VarRel.of_exact ?_, trivial, ih.congr fun x hx => ?_⟩
        · show Data.reprBytes v (rd _ (B + o) t.size)
          rw [← hlen, rd_wr _ _ _ (by rw [hS, hlen]; omega)]; exact hrep
        · have hx := vis_sigParams cw bw B ts ws _ (j + 1) x hx
          have hxl : x < 2 ^ 64 ∧ ¬ (B + o ≤ x ∧ x < B + o + Bs.length) := by
            rw [hlen]
            rcases hx with hx | ⟨y, hy, hx⟩
            · omega
            · have := hct y hy; have := hcb' y hy; unfold Disj at *; omega
          exact wr_out (by rw [hS, hlen]; omega) (by rw [hS]; exact hxl.1) hxl.2
      · -- a word that the body keeps in a slot: nothing in memory
        exact ⟨fun hh => by simp [Loc.isSlot, Ty.wordTy_slotTy ht] at hh, trivial, ih⟩

/-- The frame after the entry code represents every parameter kept in a slot: a word in its slot,
and the address of a copy in its slot. -/
theorem FEnvRel.sigParams (G G' : Frame) (B : Nat) :
    ∀ (ps : List Ty) (penv : Env ps) (ws : List UInt64) (o j : Nat) (h : Heap),
    ArgsHold cw h penv ws j → Arrived G ws →
    (∀ i, cw (j + i) = true → (ps.getD i .unit).wordTy = true) → EntrySlots cw bw G G' ps o j →
    FEnvRel G' penv (paramLocsSig cw bw ps o j) (sigParamS cw B ps ws o j)
  | [], .nil, _, _, _, _, _, _, _, _ => rfl
  | _ :: _, .cons _ _, [], _, _, _, hA, _, _, _ => hA.elim
  | t :: ts, .cons v env, w :: ws, o, j, h, hA, hG, hwt, hes => by
    have hl : ws.length = ts.length := hA.2.length
    have hwt' : ∀ i, cw (j + 1 + i) = true → (ts.getD i .unit).wordTy = true := fun i hi => by
      have := hwt (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi); simpa using this
    have ih := FEnvRel.sigParams G G' B ts env ws (o + if cw j then t.size else 8) (j + 1) h hA.2
      hG.tail hwt' hes.2
    have hk := hes.1
    rw [← hl, hG.head] at hk
    simp only [FEnvRel, Flat.paramLocsSig, sigParamS, List.headD_cons, List.tail_cons]
    refine ⟨?_, ih⟩
    cases hcw : cw j
    · simp only [hcw, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hk ⊢
      exact ⟨Nat.le_add_right _ _, by rw [hk trivial, UInt64.ofNat_toNat]⟩
    · have ht : t.wordTy = true := by simpa using hwt 0 (by simpa using hcw)
      have hW : WordRel t v w := by have := hA.1; simpa [hcw] using this
      cases hbw : bw j <;> simp only [hcw, hbw, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
        Bool.and_false] at hk ⊢
      all_goals first
        | trivial
        | exact ⟨Nat.le_add_right _ _, Ty.wordTy_slotTy ht, (Ty.wordTy_slotN ht).symm,
            (wordsRel_one (Ty.wordTy_slotN ht)).2 (by rw [hk trivial]; exact hW)⟩

end lists

/-! ## The entry -/

/-- The static facts about the body of a function compiled by its convention `c`, in tail mode
`tm`, that its entry needs: the convention fits the types, the body can produce its value in `tm`
from the frame `fnFrameSig` gives, writing only its parameters, and its building blocks obey the
lowering's rules. This is proof-only evidence. -/
structure SigBodyOk (c : SigConv) {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) (tm : Tl) : Prop where
  /-- the convention fits the parameter and result types -/
  fits : c.Fits ps r
  /-- the body can produce its value in tail mode `tm` -/
  conf : body.Conf tm = true
  /-- the tail mode fits the body's frame -/
  tmOk : tm.Ok (allW ps) (fnFrameSig c body).paramLocs
  /-- the tail mode hands back no variable in place -/
  vars : tm.vars = []
  /-- the destination of the tail mode fits in the result's bytes -/
  dsz : tm.dsz r ≤ r.size
  /-- the body writes only its parameters -/
  restr : body.Restr (allW ps)
  /-- the body's building blocks are lawful -/
  lawful : body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : body.Frozen

/-- The run-time facts at the entry of a function compiled by its convention `c`, called from the
block state `bl` with argument words `ws` arriving in frame `G` and memory `h` at world `w`: the
words hold the parameters' values `penv`, the copies are apart and live in the caller's blocks, the
pushed block holds the frame base in `BP`, and the body is safe at `penv`. This is proof-only
evidence. -/
structure SigEntryAt (run : RunSetting) (bl : Blocks) (c : SigConv) {ps : List Ty} {r : Ty}
    (body : Exp fnSigs ps r) (penv : Env ps) (ws : List UInt64) (G : Frame) (h : Heap) (w : World)
    (cs : Callees fnSigs) : Prop where
  /-- the argument words and memory hold the parameters' values -/
  args : ArgsHold c.wordParam h penv ws 0
  /-- the copies passed by address are apart and none wraps -/
  apart : RangesApart (copyRanges c.wordParam ps ws 0)
  /-- the copies lie in the caller's live blocks -/
  live : ∀ x ∈ copyRanges c.wordParam ps ws 0, bl.Covers x.1 (x.1 + x.2)
  /-- the blocks with the callee's pushed are apart -/
  sep : (bl.push (fnFrameSig c body).data).Sep
  /-- slot `BP` holds the callee block's base -/
  bp : G BP = (bl.push (fnFrameSig c body).data).cur.base
  /-- the argument words arrive in the slots from `FR` -/
  arrived : Arrived G ws
  /-- the body is safe at the parameters' values, with well-formed call arguments -/
  safe : body.safeArgs run.oracle cs.sems penv w
  /-- the program has not halted -/
  notHalted : w.halted = false

/-- A function compiled by its convention meets the lowering's hypotheses at its entry. From the
callee's pushed block with the argument words in the slots from `FR` and the parameters' values in
them (`SigEntryAt`), the entry code `paramEntry` runs to a frame and memory at which the body has
`MHyp` in the frame `FrameShape.sigCallee`, with its destination after the parameters' bytes.

The proof runs the entry by `paramEntry_reaches` and builds each field of `MHyp` from the
parameter lemmas above: the layout from `Lay.sigParams`, the memory from `MEnvRel.sigParams`, the
slots from `FEnvRel.sigParams` and liveness from `LiveS.sigParams`. -/
theorem fnSigEntry_mhyp {run : RunSetting} {bl : Blocks} {c : SigConv} {ps : List Ty} {r : Ty}
    {body : Exp fnSigs ps r} {tm : Tl} {penv : Env ps} {ws : List UInt64} {G : Frame} {h : Heap}
    {w : World} {cs : Callees fnSigs} (O : SigBodyOk c body tm) (E : SigEntryAt run bl c body penv ws G h w cs) :
    ∃ G' h', Reaches run (bl.push (fnFrameSig c body).data)
        (paramEntry c.wordParam body.wordParam ps 0 0) G h G' h' ∧
      MHyp run (bl.push (fnFrameSig c body).data) body tm
        (FrameShape.sigCallee c body ws (bl.calleeBase (fnFrameSig c body).data).toNat)
        (fnFrameSig c body).paramBytes penv G' h' w cs := by
  -- the callee's block, its size and the parameters' bytes in it
  have hb : (bl.push (fnFrameSig c body).data).cur.base.toNat = (bl.calleeBase (fnFrameSig c body).data).toNat := by
    simp [Blocks.push]
  have hsz : (bl.push (fnFrameSig c body).data).cur.size = (fnFrameSig c body).data := by simp [Blocks.push]
  have hpb : (fnFrameSig c body).paramBytes = ptrFrame c.wordParam ps 0 + (if c.retPtr then 8 else 0) := rfl
  have hdd : (fnFrameSig c body).data = (fnFrameSig c body).paramBytes + r.size + body.ownData := rfl
  have hpf : ptrFrame c.wordParam ps 0 ≤ (fnFrameSig c body).data := by rw [hdd, hpb]; omega
  have hS : UInt64.size = 2 ^ 64 := rfl
  obtain ⟨hcov, hle⟩ := Blocks.cov_cur hb E.sep (Nat.le_refl _)
  rw [hsz] at hcov hle
  have hlt := E.sep.2 _ List.mem_cons_self
  rw [hb, hsz] at hlt
  have hGB : (G BP).toNat = (bl.calleeBase (fnFrameSig c body).data).toNat := by rw [E.bp]; exact hb
  have hGB' : G BP = UInt64.ofNat (bl.calleeBase (fnFrameSig c body).data).toNat := by
    rw [E.bp, ← hb, UInt64.ofNat_toNat]
  have hwt : ∀ i, c.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true :=
    fun i hi => O.fits.words i (by simpa using hi)
  -- run the entry code
  obtain ⟨G', hr, hout, hes⟩ := paramEntry_reaches (run := run) (bl := bl.push (fnFrameSig c body).data)
    c.wordParam body.wordParam ps 0 0 G h hwt
    (by rw [hGB]; exact hcov.mono (by omega) (by omega)) (by rw [hGB]; omega)
  have hbp' : G' BP = G BP := hout _ (Or.inl (by decide))
  have hl : ws.length = ps.length := E.args.length
  -- the copies lie outside the callee's block
  have hco : CopiesOut c.wordParam ((bl.calleeBase (fnFrameSig c body).data).toNat + 0)
      (ptrFrame c.wordParam ps 0) ps ws 0 := fun x hx => by
    have := Blocks.Covers.out_callee E.sep (E.live x hx); unfold Disj; omega
  have hlay := Lay.sigParams c.wordParam body.wordParam _ ps ws 0 0 (allW ps) hl E.apart.1 hco
  simp only [Nat.zero_add] at hlay
  have hlive := LiveS.sigParams c.wordParam E.sep hpf ps ws 0 0 (by omega) E.live
  have hlive' := LiveS.sigParams c.wordParam E.sep
    (show (fnFrameSig c body).paramBytes + r.size ≤ _ by rw [hdd]; omega) ps ws 0 0
    (by rw [hpb]; omega) E.live
  refine ⟨G', _, hr,
    { conf := O.conf, tmOk := O.tmOk, restr := O.restr, lawful := O.lawful, frozen := O.frozen
      hole := HoleAv.none_of fun i => (sigParamS_none c.wordParam _ ps ws 0 0 i).1
      lay := hlay.mono (by show _ ≤ (fnFrameSig c body).paramBytes + r.size; rw [hpb]; omega)
      dn := by show _ ≤ (fnFrameSig c body).paramBytes + r.size; have := O.dsz; omega
      away := Lay.away hb (by rw [hpb]; omega) (by rw [hsz, hdd]; have := O.dsz; omega) hlay hlive
      base := hb
      sep := E.sep
      bpOk := by rw [hbp', hGB']; rfl
      envRel := MEnvRel.sigParams c.wordParam body.wordParam G _ hGB' ps penv ws 0 0 h E.args E.arrived
        hwt (by rw [hS] at hle; omega) hco E.apart.2
      safe := E.safe
      notHalted := E.notHalted
      room := by rw [hsz]; exact Nat.le_of_eq hdd.symm
      vs := VS.of_none fun i => (sigParamS_none c.wordParam _ ps ws 0 0 i).2
      sl := ⟨SlotsOk.paramLocsSig c.wordParam body.wordParam ps 0 0,
        FEnvRel.sigParams c.wordParam body.wordParam G G' _ ps penv ws 0 0 h E.args E.arrived hwt hes,
        fun i hi => by
          have := (paramLocsSig_isSlot c.wordParam body.wordParam ps 0 0 i hi).2
          simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at this
          exact ⟨this.2, by rw [O.vars]; exact List.not_mem_nil⟩⟩
      live := hlive' }⟩

end Millipede.Flat
