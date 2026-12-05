module

public import Millipede.Compile.LowerExt
public import Millipede.Compile.LowerFill

@[expose] public section

/-!
# The memory refinement of calls, constructors and `Slots`

This module proves the case lemmas for `call`, `mk`, `put` and `take` under the memory lowering.

A call copies its owned arguments into the callee's region. A one-word parameter that the callee
never takes the address of is passed instead as a word into a slot of the callee's frame. A
result that the callee computes in tail mode `Tl.word` is returned as words, and any other result
is left at the callee's destination. In an open run that hooks the callee (`calleeOf`), the call
runs in one step instead, and the hook's contract `HookSound` stands for the callee's simulation
(`MSim.hook_step`, the hooked branch of `call_sim`).

A constructor copies each argument to its placements and then writes the tag byte. In a tail mode
that hands back references, it writes only the first argument, because the others are the
references themselves and are already in place. In tail mode `word`, it writes the tag word and
the arguments' words into the slots. `put` writes a cell of a `Slots` place, and `take` copies a
cell out and empties it logically.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

variable {bl : Blocks}

section
variable {run : RunSetting}

/-! ## Calls -/

/-- The first `m ≤ cur.size` bytes of the running block, which starts at `bp`, are covered and do
not wrap. -/
theorem Blocks.cov_cur {bp m : Nat} (hb : bl.cur.base.toNat = bp) (hsep : bl.Sep)
    (hm : m ≤ bl.cur.size) : bl.Covers bp (bp + m) ∧ bp + m ≤ UInt64.size := by
  have := hsep.2 bl.cur List.mem_cons_self
  exact ⟨Blocks.Covers.cur (by omega) (by omega), by simp only [UInt64.size]; omega⟩

/-- The run-time knowledge of a plain call's callee's parameters, number `j` first, in the callee's
region at `bp'` from offset `o`. A word parameter's reserved bytes are at its offset, and a pointer
parameter's value is the caller's temporary at `A`, the temporaries following one another. -/
def paramS (wp : Nat → Bool) (bp' : Nat) : List Ty → Nat → Nat → Nat → List SI
  | [], _, _, _ => []
  | t :: ts, o, A, j =>
    (if wp j then ⟨bp' + o, none, none⟩ else ⟨A, none, none⟩) ::
      paramS wp bp' ts (o + if wp j then t.size else 8) (A + if wp j then 0 else t.size) (j + 1)

/-- No location is a pointer slot. -/
def NoPtrs : List Loc → Prop
  | [] => True
  | l :: ls => l.ptr = none ∧ NoPtrs ls

/-- Every variable's storage is outside `[A, A + sz)`. -/
def OutAll (A sz : Nat) : List Ty → List SI → Prop
  | t :: ts, s :: S => s.Out t A sz ∧ OutAll A sz ts S
  | _, _ => True

/-- A fresh variable whose address is in frame slot `K`, with its 8 reserved bytes at `o` away from
every variable and its value at `[A, A + s.size)` outside every variable's storage. -/
theorem Lay.pushAref {bp n : Nat} (s : Ty) (b : Bool) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {o m A K : Nat} (hl : Lay bp n varTypes locs S W) (ha : Away bp o 8 varTypes locs S)
    (hd : Disj (bp + o) 8 A s.size) (hout : OutAll A s.size varTypes S)
    (hrs : NoPtrs locs) (ho : o + 8 ≤ m) (hn : n ≤ m) :
    Lay bp m (s :: varTypes) (.aref o K :: locs) (⟨A, none, none⟩ :: S) (b :: W) := by
  refine ⟨⟨by simp only [Loc.off, Loc.size]; omega, by simpa using hd,
    fun _ => rfl, fun H h => by cases h⟩, ?_, hl.mono hn⟩
  show CompatAll bp s (.aref o K) ⟨A, none, none⟩ b varTypes locs S W
  induction varTypes generalizing locs S W with
  | nil => trivial
  | cons t ts ih =>
    cases locs with
    | nil => trivial
    | cons l' locs =>
      cases S with
      | nil => trivial
      | cons s' S =>
        obtain ⟨ha1, ha2, ha3⟩ := ha
        refine ⟨⟨.inl (by simpa [Loc.off, Loc.size] using ha1), (fun o' w e => by simp [Loc.ptr] at e),
          (fun o' w e => by rw [hrs.1] at e; cases e),
          (fun _ x hx hx' => ?_), (fun _ x hx hx' => ?_)⟩, ih hl.2.2 ha3 hout.2 hrs.2⟩
        · exfalso; rw [SI.In_mk, SI.sz_mk_none] at hx; exact hout.1.not_In hx hx'
        · exfalso; rw [SI.In_mk, SI.sz_mk_none] at hx'; exact hout.1.not_In hx' hx

/-- The callee's parameters are outside a range apart from the callee's reserved bytes and below
the temporaries that follow it. -/
theorem OutAll.paramS (wp : Nat → Bool) {bp' A sz : Nat} : ∀ (ps : List Ty) (o A' j : Nat),
    A + sz ≤ A' → Disj A sz (bp' + o) (ptrFrame wp ps j) → OutAll A sz ps (paramS wp bp' ps o A' j)
  | [], _, _, _, _, _ => trivial
  | t :: ts, o, A', j, h1, h2 => by
    show OutAll A sz (t :: ts) (_ :: _)
    simp only [ptrFrame, Flat.paramS] at h2 ⊢
    unfold Disj at h2
    cases hj : wp j <;> simp only [hj, ite_true, ite_false, Bool.false_eq_true] at h2 ⊢ <;>
      exact ⟨by simp only [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega,
        OutAll.paramS wp ts _ _ _ (by omega) (by unfold Disj; omega)⟩

/-- A plain call's callee's parameters have no pointer slots. -/
theorem NoPtrs.paramLocs (wp : Nat → Bool) :
    ∀ (ps : List Ty) (o j : Nat), NoPtrs (paramLocs wp ps o j)
  | [], _, _ => trivial
  | t :: ts, o, j => by
    simp only [Flat.paramLocs, NoPtrs]
    exact ⟨by split <;> rfl, NoPtrs.paramLocs wp ts _ _⟩

/-- The parameters at offsets from `o' ≥ o + sz`, with their temporaries apart from
`[bp' + o, +sz)`, are away from `[o, o + sz)`. -/
theorem Away.paramLocs (wp : Nat → Bool) {bp' o sz : Nat} :
    ∀ (ps : List Ty) (o' A j : Nat), o + sz ≤ o' → Disj (bp' + o) sz A (tempBytes wp ps j) →
      Away bp' o sz ps (paramLocs wp ps o' j) (paramS wp bp' ps o' A j)
  | [], _, _, _, _, _ => trivial
  | t :: ts, o', A, j, ho, hA => by
    have ih := Away.paramLocs wp (bp' := bp') (o := o) (sz := sz) ts
      (o' + if wp j then t.size else 8) (A + if wp j then 0 else t.size) (j + 1)
    simp only [Flat.paramLocs, Flat.paramS, tempBytes] at hA ⊢
    unfold Disj at hA ih
    cases hj : wp j <;> simp only [hj, ite_true, ite_false, Bool.false_eq_true] at hA ih ⊢ <;>
      exact ⟨Or.inl (by simp only [Loc.off]; omega),
        by simp only [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega, ih (by omega) (by omega)⟩

/-- The callee's parameters form a layout for any choice of writable variables: each word
parameter slot-resident with its reserved bytes at its offset, and each pointer parameter with its
address in a slot and its value in the caller's temporary apart from the callee's reserved bytes. -/
theorem Lay.paramLocs (wp : Nat → Bool) (bp' : Nat) : ∀ (ps : List Ty) (o A j : Nat) (W : List Bool),
    Disj A (tempBytes wp ps j) (bp' + o) (ptrFrame wp ps j) →
    Lay bp' (o + ptrFrame wp ps j) ps (paramLocs wp ps o j) (paramS wp bp' ps o A j) W
  | [], _, _, _, _, _ => trivial
  | t :: ts, o, A, j, W, hA => by
    have ih := Lay.paramLocs wp bp' ts (o + if wp j then t.size else 8)
      (A + if wp j then 0 else t.size) (j + 1) W.tail
    have ha := Away.paramLocs wp (bp' := bp') (o := o) (sz := if wp j then t.size else 8) ts
      (o + if wp j then t.size else 8) (A + if wp j then 0 else t.size) (j + 1) (Nat.le_refl _)
    simp only [Flat.paramLocs, Flat.paramS, ptrFrame, tempBytes] at hA ⊢
    unfold Disj at hA ih ha
    cases hj : wp j <;> simp only [hj, ite_true, ite_false, Bool.false_eq_true] at hA ih ha ⊢
    · -- a pointer parameter: its address in a slot, its value in the caller's temporary
      have := Lay.pushAref (bp := bp') (n := o + 8 + ptrFrame wp ts (j + 1)) t (W.headD false)
        (K := FR + slotsIn (Flat.paramLocs wp ts (o + 8) (j + 1))) (ih (by omega)) (ha (by omega))
        (by unfold Disj; omega)
        (OutAll.paramS wp ts _ _ _ (Nat.le_refl _) (by unfold Disj; omega)) (NoPtrs.paramLocs wp ts _ _)
        (by omega) (Nat.le_refl _)
      rw [show o + (8 + ptrFrame wp ts (j + 1)) = o + 8 + ptrFrame wp ts (j + 1) by omega]
      cases W <;> exact this
    · -- a word parameter, slot-resident
      have := Lay.pushAtL (n := o + t.size + ptrFrame wp ts (j + 1))
        (m := o + t.size + ptrFrame wp ts (j + 1)) t (W.headD false)
        (l := .slot o (FR + slotsIn (Flat.paramLocs wp ts (o + t.size) (j + 1))) 1)
        (Or.inr ⟨_, _, rfl⟩) (ih (by omega)) (ha (by omega)) (by omega) (Nat.le_refl _)
      rw [show o + (t.size + ptrFrame wp ts (j + 1)) = o + t.size + ptrFrame wp ts (j + 1) by omega]
      cases W <;> exact this

/-- Each argument's word is in its scratch slot, counting from parameter number `j`: a word
parameter's value, and for any other parameter the address of its temporary, the temporaries
following one another from `A`. -/
def _root_.Millipede.Args.Words {varTypes : List Ty} (wp : Nat → Bool) (env : Env varTypes) (f : Frame) :
    {ps : List Ty} → Args varTypes ps → Nat → Nat → Prop
  | _, .nil, _, _ => True
  | _, .cons (t := t) a as, A, j =>
    (wp j = true → WordRel t (a.denote env) (f (REXT + j))) ∧
      (wp j = false → f (REXT + j) = UInt64.ofNat A) ∧
      Args.Words wp env f as (A + if wp j then 0 else t.size) (j + 1)

theorem _root_.Millipede.Args.Words.congr {varTypes : List Ty} {wp : Nat → Bool} {env : Env varTypes}
    {f f' : Frame} : ∀ {ps : List Ty} {args : Args varTypes ps} {A j : Nat}, args.Words wp env f A j →
      (∀ j', j ≤ j' → f' (REXT + j') = f (REXT + j')) → args.Words wp env f' A j
  | _, .nil, _, _, _, _ => trivial
  | _, .cons _ _, _, j, h, hf => ⟨fun hw => by rw [hf j (Nat.le_refl _)]; exact h.1 hw,
      fun hw => by rw [hf j (Nat.le_refl _)]; exact h.2.1 hw,
      Args.Words.congr h.2.2 fun j' hj' => hf j' (by omega)⟩

/-- `argsPass`, starting at parameter number `j`, puts each word parameter's word into its scratch
slot `REXT + j`, and copies every other argument into a temporary at the caller's offsets from
`n + o` and puts the temporary's address there. Only `RT`, `RP` and the scratch slots `REXT + j'`
for `j' ≥ j` change in the frame, and only the temporaries in memory. Any memory that agrees with
the result on the temporaries represents the callee's parameters, wherever its region is. -/
theorem argsPass_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (wp : Nat → Bool) (hl : Lay bp n varTypes locs S W) :
    ∀ {ps : List Ty} (args : Args varTypes ps) (o j : Nat) (f : Frame) (h : Heap),
      (∀ i, wp (j + i) = true → (ps.getD i .unit).wordTy = true) → REXT + j + ps.length ≤ FR →
      bl.cur.base.toNat = bp → n + o + tempBytes wp ps j ≤ bl.cur.size → f BP = UInt64.ofNat bp →
      MEnvRel h bp env locs S → FEnvRel f env locs S → args.NoHole S → args.NoExt S →
      LiveS bl (bp + n) varTypes S → bl.Sep →
      ∃ f' h', Runs run bl (argsPass wp args locs (n + o) j) f h f' h' ∧ f' BP = f BP ∧
        (∀ x, x ≠ RT → x ≠ RP → (∀ j', j ≤ j' → x ≠ REXT + j') → f' x = f x) ∧
        (∀ a, a < UInt64.size → ¬ (bp + n + o ≤ a ∧ a < bp + n + o + tempBytes wp ps j) →
          h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
        (∀ h'' : Heap, (∀ a, bp + n + o ≤ a → a < bp + n + o + tempBytes wp ps j →
            h'' (UInt64.ofNat a) = h' (UInt64.ofNat a)) → ∀ bp' o',
          MEnvRel h'' bp' (args.denote env) (paramLocs wp ps o' j) (paramS wp bp' ps o' (bp + n + o) j)) ∧
        args.Words wp env f' (bp + n + o) j
  | _, .nil, _, _, f, h, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨f, h, Runs.skip _ _, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => trivial, trivial⟩
  | _, .cons (t := t) a as, o, j, f, h, hwp, hjF, hbase, hroom, hf, henv, hfe, hnh, hne, hab, hsep => by
    simp only [tempBytes, List.length_cons] at hroom hjF
    have hl' := hl.length
    obtain ⟨hbL, hb⟩ := Blocks.cov_cur hbase hsep hroom
    obtain ⟨hnL, hn⟩ := Blocks.cov_cur hbase hsep (show n ≤ bl.cur.size by omega)
    -- the head: a word into `REXT + j`, or a copy into its temporary and the temporary's address
    obtain ⟨f₁, h₁, hr₁, hf₁, hk₁, hm₁, hv₁, hw₁, ha₁⟩ : ∃ f₁ h₁,
        Runs run bl (if wp j then atomWord a locs (REXT + j) else .seq (atomTo a locs (n + o))
          (.bin .add (REXT + j) (.slot BP) (.imm (UInt64.ofNat (n + o))))) f h f₁ h₁ ∧
        f₁ BP = f BP ∧ (∀ x, x ≠ RT → x ≠ RP → x ≠ REXT + j → f₁ x = f x) ∧
        (∀ a', a' < UInt64.size → ¬ (bp + n + o ≤ a' ∧ a' < bp + n + o + (if wp j then 0 else t.size)) →
          h₁ (UInt64.ofNat a') = h (UInt64.ofNat a')) ∧
        (wp j = false → VarRel h₁ t (a.denote env) ⟨bp + n + o, none, none⟩) ∧
        (wp j = true → WordRel t (a.denote env) (f₁ (REXT + j))) ∧
        (wp j = false → f₁ (REXT + j) = UInt64.ofNat (bp + n + o)) := by
      cases hj : wp j
      · simp only [hj, Bool.false_eq_true, ite_false] at hroom hb hbL
        obtain ⟨f₀, B, hf₀, hBl, hBr, hr₀⟩ := atomTo_runs (run := run) a
          (d := n + o) hl (Lay.away hbase (by omega) (by omega) hl hab) (by omega) (by omega) hf henv hfe hnh.1
          (hbL.mono (Nat.le_refl _) (by omega)) hnL hne.1 hab hsep
        have hlt : REXT + j < FR := by omega
        refine ⟨f₀.set (REXT + j) (BinOp.add.eval ((Operand.slot BP).eval f₀)
            ((Operand.imm (UInt64.ofNat (n + o))).eval f₀)), wr h (bp + (n + o)) B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ite_false]; exact Runs.seq hr₀ (Runs.bin _ _ _ _ _ _ hlt)
        · rw [Frame.set_ne _ _ (by simp only [REXT, BP]; omega)]; exact hf₀ BP (by decide) (by decide)
        · intro x h1 h2 h3; rw [Frame.set_ne _ _ h3]; exact hf₀ x h1 h2
        · intro x hx hn; exact wr_out (by omega) hx (by simp only [Bool.false_eq_true, ite_false] at hn; omega)
        · intro _
          have e : rd (wr h (bp + (n + o)) B) (bp + n + o) t.size = B := by
            rw [← hBl, ← Nat.add_assoc, rd_wr _ _ _ (by omega)]
          exact VarRel.of_exact (by show Data.reprBytes _ (rd _ (bp + n + o) t.size); rw [e]; exact hBr)
        · intro e; cases e
        · intro _; simp only [Frame.set_same, eval_slot, eval_imm, BinOp.eval, hf₀ BP (by decide) (by decide),
            hf, ofNat_add_ofNat, Nat.add_assoc]
      · have hts := hwp 0 (by simpa using hj)
        obtain ⟨v, hv, hr⟩ := atomWord_word (run := run) a (REXT + j) hf henv hfe hl
          hnh.1 hnL hn (by simpa using hts) hab hsep
        refine ⟨f.set (REXT + j) v, h, ⟨(fun k w c hw => by simpa using hr k w c hw), fun x hx => Frame.set_ne _ _ (by
          omega)⟩, Frame.set_ne _ _ (by simp only [REXT, BP]; omega),
          fun x _ _ h3 => Frame.set_ne _ _ h3, fun _ _ _ => rfl, (fun e => by cases e),
          (fun _ => by simpa using hv), fun e => by cases e⟩
    obtain ⟨f', h', hr, hb', hk', hout, hrel, hws⟩ := argsPass_runs wp hl as
      (o + if wp j then 0 else t.size) (j + 1) f₁ h₁
      (fun i hi => by
        have := hwp (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this)
      (by omega) hbase (by omega) (hf₁.trans hf)
      (henv.congr fun x hx => by
        have hv := Lay.vis_live hbase (by omega) hl hab hx
        exact hm₁ x (hv.1.lt hsep) (by omega)) (hfe.keep hr₁.keep) hnh.2
      hne.2 hab hsep
    refine ⟨f', h', Runs.seq hr₁ (by
        rw [show n + o + (if wp j then 0 else t.size) = n + (o + if wp j then 0 else t.size) by omega]
        exact hr),
      hb'.trans hf₁, fun x h1 h2 h3 => (hk' x h1 h2 fun j' hj' => h3 j' (by omega)).trans
        (hk₁ x h1 h2 (h3 j (Nat.le_refl _))), fun x hx hn => ?_, fun h'' hh bp' o' => ?_,
      ⟨fun hw => ?_, fun hw => ?_, by simpa only [Nat.add_assoc] using hws⟩⟩
    · simp only [tempBytes] at hn
      rw [hout x hx (by omega)]; exact hm₁ x hx (by omega)
    · simp only [tempBytes] at hh
      simp only [Flat.paramLocs, paramS, Args.denote, MEnvRel]
      refine ⟨fun hs => ?_, by split <;> trivial, ?_⟩
      · cases hj : wp j
        · simp only [hj, Bool.false_eq_true, ite_false] at hh hout hroom hb ⊢
          exact (hv₁ hj).congr fun x hx _ => by
            simp only [SI.In_mk, SI.sz_mk_none, InR] at hx
            rw [hh x (by omega) (by omega), hout x (by omega) (by omega)]
        · have hts := hwp 0 (by simpa using hj)
          simp only [List.getD_cons_zero] at hts
          simp only [hj, ↓reduceIte, Loc.isSlot, Loc.slot?, Ty.wordTy_slotTy hts] at hs
          simp at hs
      · have := hrel h'' (fun a h1 h2 => hh a (by omega) (by omega)) bp' (o' + if wp j then t.size else 8)
        simpa only [Nat.add_assoc] using this
    · rw [hk' _ (by simp only [REXT, RT]; omega) (by simp only [REXT, RP]; omega)
        fun j' hj' => by omega]; exact hw₁ hw
    · rw [hk' _ (by simp only [REXT, RT]; omega) (by simp only [REXT, RP]; omega)
        fun j' hj' => by omega]; exact ha₁ hw

/-- `MPost` reads its block state only through the running, suspended and lent blocks. -/
theorem MPost.congr {α : Type} {s s' : State} {bl bl' : Blocks} {k : List Kont}
    {Q : α → Frame → Heap → Prop} {prot pf : Nat → Prop} {r : Out α}
    (hc : bl'.cur = bl.cur) (hs : bl'.saved = bl.saved) (hln : bl'.lent = bl.lent)
    (h : MPost s bl' k Q prot r pf s') : MPost s bl k Q prot r pf s' := by
  obtain ⟨hw, hcl, h3⟩ := h
  refine ⟨hw, hcl, h3.imp id fun ⟨a, b, c, d, e, g, g', gc, gs, gl⟩ => ⟨a, b, c, d, e,
    fun x hx hl => g x hx (hl.congr hc hs hln), g', gc.trans hc, gs.trans hs, gl.trans hln⟩⟩

/-- At a running hooked call in an open run, the caller's simulation may assume that the push of
the callee's block keeps the blocks apart, since the open run's guard asserts it there. -/
theorem MSimAt.withPushSep {α : Type} {hooks : Callee → Option CallHook} (hh : run.hooks = some hooks)
    {name : String} {fr data : Nat} {body : Stmt} {ret : List Operand}
    (hc : (hooks ⟨name, fr, body, ret⟩).isSome)
    {ops : List Operand} {dst : Nat} {k₀ k : List Kont} {c₂ : Stmt} {f : Frame} {h : Heap} {w : World}
    {cl : Nat} {Q : α → Frame → Heap → Prop} {prot pf : Nat → Prop} {r : Out α}
    (hw : w.halted = false)
    (H : ∀ bl' : Blocks, bl'.cur = bl.cur → bl'.saved = bl.saved → bl'.lent = bl.lent → (bl'.push data).Sep →
      MSimAt run bl' ⟨.seq (.call name fr body ret ops dst data) c₂, k₀, f, h, w, cl, Blocks.any⟩
        k Q prot r pf) :
    MSimAt run bl ⟨.seq (.call name fr body ret ops dst data) c₂, k₀, f, h, w, cl, Blocks.any⟩
      k Q prot r pf := by
  intro bl' hbc hbs hbln
  by_cases hp : (bl'.push data).Sep
  · exact (H bl' hbc hbs hbln hp bl' rfl rfl rfl).mono fun _ => MPost.congr hbc hbs hbln
  · -- the run's guard fails at the call, so the run holds vacuously from there
    refine ReachLG.step' hw ?_
    simp only [exec1]
    exact ReachLG.withHookSep hh fun hs => absurd (hs hw hc) hp

/-- A call of a hooked callee in an open run, in one step. The hook writes its returned words to
`dst…` and leaves its memory and world, and the caller continues with `c₂`. The hook costs at most
`n₁`, so the continuation may start from the caller's clock plus `n₁`.
When the hook leaves the world running, the hook keeps the protected live bytes and the written
frame keeps `BP` and the protected slots. -/
theorem MSimAt.hook_step {β : Type} {hooks : Callee → Option CallHook} (hh : run.hooks = some hooks)
    {name : String} {fr data : Nat} {body : Stmt} {ret : List Operand} {hk : CallHook}
    (hc : hooks ⟨name, fr, body, ret⟩ = some hk)
    {ops : List Operand} {dst : Nat} {k : List Kont} {c₂ : Stmt} {f : Frame} {h : Heap} {w : World}
    {cl n₁ : Nat} {Q : β → Frame → Heap → Prop} {prot pf : Nat → Prop} {r₂ : Out β}
    (hw : w.halted = false) (hpre : hk.pre (ops.map (Operand.eval f)) h w)
    (hcost : hk.cost (ops.map (Operand.eval f)) h w ≤ n₁)
    (hhalt : (hk.out (ops.map (Operand.eval f)) h w).world.halted = true →
      r₂.world = (hk.out (ops.map (Operand.eval f)) h w).world)
    (hm : (hk.out (ops.map (Operand.eval f)) h w).world.halted = false →
      ∀ a, prot a → InLive bl a →
        (hk.out (ops.map (Operand.eval f)) h w).mem (UInt64.ofNat a) = h (UInt64.ofNat a))
    (hbp : (hk.out (ops.map (Operand.eval f)) h w).world.halted = false →
      (f.writes dst (hk.out (ops.map (Operand.eval f)) h w).rets) BP = f BP)
    (hpf : (hk.out (ops.map (Operand.eval f)) h w).world.halted = false → ∀ x, FR ≤ x → pf x →
      (f.writes dst (hk.out (ops.map (Operand.eval f)) h w).rets) x = f x)
    (h₂ : (hk.out (ops.map (Operand.eval f)) h w).world.halted = false →
      MSimAt run bl ⟨c₂, k, f.writes dst (hk.out (ops.map (Operand.eval f)) h w).rets,
        (hk.out (ops.map (Operand.eval f)) h w).mem, (hk.out (ops.map (Operand.eval f)) h w).world,
        cl + n₁, Blocks.any⟩ k Q prot r₂ pf) :
    MSimAt run bl ⟨.seq (.call name fr body ret ops dst data) c₂, k, f, h, w, cl, Blocks.any⟩ k Q prot
      ⟨r₂.val, r₂.world, n₁ + r₂.steps⟩ pf := by
  intro bl' hbc hbs hbln
  -- the run up to the end of the hooked call, with the end's clock the caller's plus `n₁`
  have hent : ReachLG run
      { (⟨.seq (.call name fr body ret ops dst data) c₂, k, f, h, w, cl, Blocks.any⟩ : State) with
        blocks := bl' }
      (· = ⟨.skip, .seq c₂ :: k, f.writes dst (hk.out (ops.map (Operand.eval f)) h w).rets,
        (hk.out (ops.map (Operand.eval f)) h w).mem, (hk.out (ops.map (Operand.eval f)) h w).world,
        cl + n₁, { bl' with calls := bl'.calls + 1 }⟩) :=
    ReachLG.step' hw (by
      simp only [exec1]
      exact ReachLG.hook (hk := hk) (args := ops) (d := dst) hh hw (by simp [hookAt, hc]) hpre trivial
        (ReachLG.erase hh rfl (fun s' e => ⟨_, by subst e; simp [eraseClock, CallHook.step],
          by subst e; simp only [CallHook.step]; omega, rfl⟩) (ReachLG.refl rfl)))
  cases hh' : (hk.out (ops.map (Operand.eval f)) h w).world.halted with
  | true =>
    refine hent.mono fun _ e => e ▸ ⟨(hhalt hh').symm, by simp only; omega, Or.inl ?_⟩
    simp only; rw [hhalt hh']; exact hh'
  | false =>
    -- the continuation, from the clock the hooked call left
    refine hent.bind ?_
    rintro _ rfl
    refine ReachLG.step' hh' ((h₂ hh' { bl' with calls := bl'.calls + 1 } hbc hbs hbln).mono ?_)
    rintro s₂ ⟨hw₂, hc₂, h5⟩
    refine ⟨hw₂, by simp only at hc₂ ⊢; omega, ?_⟩
    rcases h5 with h | ⟨a, b, cl', d', e, g, g', gc, gs⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, by simp only at cl' ⊢; omega, d'.trans (hbp hh'), e,
        fun x hx hl => (g x hx hl).trans (hm hh' x hx hl), fun x hx hp => (g' x hx hp).trans (hpf hh' x hx hp),
        gc, gs⟩

/-- A variable of a plain call's callee lies in its temporary, in the `tempBytes` from `A`, or in
its reserved bytes in the callee's region at `bp' + o`. -/
theorem InW.paramS_ge (wp : Nat → Bool) {bp' x : Nat} : ∀ {ps : List Ty} {o A j : Nat} {W : List Bool},
    InW ps (paramS wp bp' ps o A j) W x →
      (A ≤ x ∧ x < A + tempBytes wp ps j) ∨ (bp' + o ≤ x ∧ x < bp' + o + ptrFrame wp ps j)
  | _ :: _, o, A, j, W, h => by
    simp only [paramS] at h
    simp only [tempBytes, ptrFrame]
    rcases h with ⟨_, h⟩ | h
    · split at h <;> rename_i hj <;> simp only [SI.In_mk, SI.sz_mk_none, InR] at h <;>
        simp only [hj, ite_true, ite_false, Bool.false_eq_true] <;> omega
    · have := InW.paramS_ge wp h
      cases hj : wp j <;> simp only [hj, ite_true, ite_false, Bool.false_eq_true] at this ⊢ <;> omega
  | [], _, _, _, _, h => (h : False).elim

theorem HoleAv.none_of {varTypes : List Ty} {t : Ty} {e : Exp fnSigs varTypes t} {S : List SI}
    (h : ∀ i, (S.getD i default).hole = none) : HoleAv e S :=
  fun i H hH => by rw [h i] at hH; cases hH

theorem paramS_hole (wp : Nat → Bool) (bp' : Nat) :
    ∀ (ps : List Ty) (o A j i : Nat), ((paramS wp bp' ps o A j).getD i default).hole = none
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, j, 0 => by simp only [paramS, List.getD_cons_zero]; split <;> rfl
  | _ :: ts, _, _, _, i + 1 => by
    simp only [paramS, List.getD_cons_succ]; exact paramS_hole wp bp' ts _ _ _ i

theorem paramS_ext (wp : Nat → Bool) (bp' : Nat) :
    ∀ (ps : List Ty) (o A j i : Nat), ((paramS wp bp' ps o A j).getD i default).ext = none
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, j, 0 => by simp only [paramS, List.getD_cons_zero]; split <;> rfl
  | _ :: ts, _, _, _, i + 1 => by
    simp only [paramS, List.getD_cons_succ]; exact paramS_ext wp bp' ts _ _ _ i

/-- A covered range of the caller's blocks lies outside the block that a call pushes, when the
pushed blocks are apart. -/
theorem Blocks.Covers.out_callee {x y d : Nat} (hs : (bl.push d).Sep) (h : bl.Covers x y) :
    y ≤ (bl.calleeBase d).toNat ∨ (bl.calleeBase d).toNat + d ≤ x := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  have hap := (List.pairwise_cons.1 (Blocks.reach_push bl d ▸ hs.1)).1 blk hm
  simp only [Blocks.push, Block.Apart] at hap
  omega

/-- The parameters of a plain call's callee are live in the callee's blocks and outside its free
part: a word parameter's reserved bytes lie in the callee's block below its watermark `n'`, and a
pointer parameter's value is the caller's temporary, which a caller's block covers. -/
theorem LiveS.paramS (wp : Nat → Bool) {d n' : Nat} (hs : (bl.push d).Sep) (hn' : n' ≤ d) :
    ∀ (ps : List Ty) (o A j : Nat), o + ptrFrame wp ps j ≤ n' → bl.Covers A (A + tempBytes wp ps j) →
      LiveS (bl.push d) ((bl.calleeBase d).toNat + n') ps (paramS wp (bl.calleeBase d).toNat ps o A j)
  | [], _, _, _, _, _ => trivial
  | t :: ts, o, A, j, ho, hA => by
    have hb : (bl.push d).cur.base.toNat = (bl.calleeBase d).toNat := by simp [Blocks.push]
    have hsz : (bl.push d).cur.size = d := by simp [Blocks.push]
    simp only [ptrFrame, tempBytes] at ho hA
    cases hj : wp j <;> simp only [Flat.paramS, hj, ite_true, ite_false, Bool.false_eq_true] at ho hA ⊢
    · -- a pointer parameter: the caller's temporary, outside the callee's block
      refine ⟨⟨?_, ?_⟩, by simpa [hj] using (LiveS.paramS wp hs hn' ts (o + 8) (A + t.size) (j + 1)
        (by omega) (hA.mono (by omega) (by omega)))⟩
      · show (bl.push d).Covers A (A + SI.sz _ t); rw [SI.sz_mk_none]
        exact (hA.mono (Nat.le_refl _) (by omega)).push d
      · have := Blocks.Covers.out_callee hs (hA.mono (Nat.le_refl _) (show A + t.size ≤ _ by omega))
        rw [SI.Out_mk, SI.sz_mk_none, hb, hsz]; unfold Disj; omega
    · exact ⟨SI.Live.own hb (by omega) (by omega),
        by simpa [hj] using (LiveS.paramS wp hs hn' ts (o + t.size) A (j + 1) (by omega) (by simpa using hA))⟩

theorem VS.of_none {S : List SI} {P : Nat → Bool} (h : ∀ i, (S.getD i default).ext = none) :
    VS S P := fun i hi => absurd (h i) hi

theorem paramWords_true_length : ∀ (ps : List Ty) (j : Nat),
    (paramWords (fun _ => true) ps j).length = ps.length
  | [], _ => rfl
  | _ :: ts, j => by simp [paramWords, paramWords_true_length ts (j + 1)]

/-- The callee's frame represents its parameters when its slots from `FR` hold the parameters'
words, parameter number `j`'s word taken from the caller's scratch slot `REXT + j`: a word
parameter's value, or the address of the caller's temporary for any other. -/
theorem FEnvRel.params {varTypes : List Ty} {env : Env varTypes} (wp : Nat → Bool) (f G : Frame)
    (bp' : Nat) :
    ∀ {ps : List Ty} (args : Args varTypes ps) (o A j : Nat),
      (∀ i, wp (j + i) = true → (ps.getD i .unit).wordTy = true) → args.Words wp env f A j →
      (∀ i, i < ps.length → G (FR + i) = ((paramWords (fun _ => true) ps j).getD i (.imm 0)).eval f) →
      FEnvRel G (args.denote env) (paramLocs wp ps o j) (paramS wp bp' ps o A j)
  | _, .nil, _, _, _, _, _, _ => rfl
  | _, .cons (t := t) (ts := ts) a as, o, A, j, hts, hw, hG => by
    have hk : G (FR + ts.length) = f (REXT + j) := by
      rw [hG ts.length (by simp)]
      simp [paramWords, List.getD_eq_getElem?_getD, paramWords_true_length]
    have hts' : ∀ i, wp (j + 1 + i) = true → (ts.getD i .unit).wordTy = true := fun i hi => by
      have := hts (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
      simpa using this
    simp only [Flat.paramLocs, paramS, Args.denote, FEnvRel, slotsIn_paramLocs, List.headD_cons,
      List.tail_cons]
    refine ⟨?_, FEnvRel.params wp f G bp' as (o + if wp j then t.size else 8)
      (A + if wp j then 0 else t.size) (j + 1) hts' hw.2.2 fun i hi => ?_⟩
    · cases hj : wp j
      · simp only [Bool.false_eq_true, ite_false, SlotRel]
        exact ⟨Nat.le_add_right _ _, hk.trans (hw.2.1 hj)⟩
      · have := hts 0 (by simpa using hj)
        simp only [List.getD_cons_zero] at this
        simp only [ite_true, SlotRel]
        exact ⟨Nat.le_add_right _ _, Ty.wordTy_slotTy this, (Ty.wordTy_slotN this).symm,
          (wordsRel_one (Ty.wordTy_slotN this)).2 (by rw [hk]; exact hw.1 hj)⟩
    · rw [hG i (by simp; omega)]
      simp only [paramWords, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [paramWords_true_length]; exact hi)]

/-- A frame whose `q` slots from `FR` are moved down by one, as `shiftDown FR q` leaves it. -/
def shiftFrame (q : Nat) (F : Frame) : Frame := fun x => if FR ≤ x ∧ x < FR + q then F (x + 1) else F x

/-- `shiftDown k n` moves the `n` slots from `k + 1` down by one. -/
theorem shiftDown_reaches {run : RunSetting} (k : Nat) : ∀ (n : Nat) (F : Frame) (h : Heap),
    Reaches run bl (shiftDown k n) F h (fun x => if k ≤ x ∧ x < k + n then F (x + 1) else F x) h
  | 0, F, h => Reaches.congr (Runs.skip F h).run (by funext x; simp; omega) rfl
  | n + 1, F, h => by
    refine Reaches.congr (Reaches.seq (Reaches.mov k (.slot (k + 1)) F h)
      (shiftDown_reaches (k + 1) n _ h)) ?_ rfl
    funext x
    simp only [Frame.set, eval_slot]
    split <;> split <;> (try split) <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- A slot-resident parameter is a word parameter. -/
theorem paramLocs_slot (wp : Nat → Bool) :
    ∀ (ps : List Ty) (o j i : Nat), ((paramLocs wp ps o j).getD i default).isSlot = true →
      wp (j + i) = true
  | [], _, _, i, h => by simp [Flat.paramLocs, Loc.isSlot] at h
  | _ :: ts, o, j, 0, h => by
    simp only [Flat.paramLocs, List.getD_cons_zero] at h; split at h
    · simpa using ‹wp j = true›
    · simp [Loc.isSlot, Loc.slot?] at h
  | _ :: ts, o, j, i + 1, h => by
    simp only [Flat.paramLocs, List.getD_cons_succ] at h
    rw [show j + (i + 1) = j + 1 + i by omega]; exact paramLocs_slot wp ts _ _ i h

/-- The callee's tail mode for a word result is its slot `FR + q`, above the parameters'. -/
theorem word_ok_params {ps : List Ty} (wp : Nat → Bool) :
    (Tl.word (FR + slotsIn (paramLocs wp ps 0 0))).Ok (allW ps) (paramLocs wp ps 0 0) :=
  Tl.Ok.word_top _ (SlotsOk.paramLocs wp ps 0 0)

/-- The frame of a callee `body` whose caller's frame is `shape` and whose own block starts at
`base`: the caller's temporaries lie at the caller's watermark, the callee's block holds its
parameters' reserved bytes and then its result, and every parameter is one word in a frame slot. -/
def FrameShape.callee (shape : FrameShape) {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) (base : Nat) :
    FrameShape :=
  { locations := paramLocs body.wordParam ps 0 0
    slotInfo := paramS body.wordParam base ps 0 (shape.frameBase + shape.frameBytes) 0
    writable := allW ps
    frameBase := base
    frameBytes := (callFrame body).paramBytes + r.size }

/-- A plain call's temporaries take at most the bytes of its parameters. -/
theorem tempBytes_le_ctxBytes (wp : Nat → Bool) : ∀ (ps : List Ty) (j : Nat),
    tempBytes wp ps j ≤ ctxBytes ps
  | [], _ => Nat.le_refl _
  | t :: ts, j => by
    have := tempBytes_le_ctxBytes wp ts (j + 1)
    simp only [tempBytes, ctxBytes]; split <;> omega

/-- `MSimAt` reads its block state only through the running, suspended and lent blocks. -/
theorem MSimAt.congr {α : Type} {bl' : Blocks} {s : State} {k : List Kont}
    {Q : α → Frame → Heap → Prop} {prot pf : Nat → Prop} {r : Out α}
    (h : MSimAt run bl s k Q prot r pf) (hc : bl'.cur = bl.cur) (hs : bl'.saved = bl.saved)
    (hln : bl'.lent = bl.lent) : MSimAt run bl' s k Q prot r pf := fun b hbc hbs hbln =>
  (h b (hbc.trans hc) (hbs.trans hs) (hbln.trans hln)).mono fun _ => MPost.congr hc.symm hs.symm hln.symm

/-- Whether a term's tails compute into slots does not depend on the slots. -/
theorem _root_.Millipede.Exp.conf_word {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (k k' : Nat) :
    e.Conf (.word k) = e.Conf (.word k') := by
  induction e
  all_goals try exact nomatch (‹FMem _ []›)
  all_goals simp_all [Exp.Conf, Tl.up]

theorem Frame.writes_out : ∀ (f : Frame) (d : Nat) (vs : List UInt64) (x : Nat),
    (x < d ∨ d + vs.length ≤ x) → f.writes d vs x = f x
  | _, _, [], _, _ => rfl
  | f, d, v :: vs, x, h => by
    simp only [Frame.writes, List.length_cons] at h ⊢
    rw [Frame.writes_out _ _ _ _ (by omega), Frame.set_ne _ _ (by omega)]

theorem Frame.writes_at : ∀ (f : Frame) (d : Nat) (vs : List UInt64) (j : Nat),
    j < vs.length → f.writes d vs (d + j) = vs.getD j 0
  | f, d, v :: vs, 0, _ => by
    simp only [Frame.writes, Nat.add_zero]
    rw [Frame.writes_out _ _ _ _ (by omega)]; simp
  | f, d, v :: vs, j + 1, h => by
    simp only [Frame.writes]
    rw [show d + (j + 1) = d + 1 + j by omega, Frame.writes_at _ _ _ j (by simpa using h)]; simp

theorem retSlots_eval (f : Frame) (k n : Nat) :
    ((retSlots k n).map (Operand.eval f)).length = n ∧
      ∀ j, j < n → ((retSlots k n).map (Operand.eval f)).getD j 0 = f (k + j) := by
  simp [retSlots, List.getD_eq_getElem?_getD]
  intro j hj; simp [hj]

/-- Every word of `paramWords` is a scratch slot `REXT + j'` with `j' ≥ j`. -/
theorem paramWords_slot (wp : Nat → Bool) : ∀ (ps : List Ty) (j : Nat) (o : Operand),
    o ∈ paramWords wp ps j → ∃ j', j ≤ j' ∧ o = .slot (REXT + j')
  | [], _, _, h => by simp [paramWords] at h
  | _ :: ts, j, o, h => by
    simp only [paramWords, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j', h1, h2⟩ := paramWords_slot wp ts (j + 1) o h; exact ⟨j', by omega, h2⟩
    · split at h <;> simp at h; exact ⟨j, Nat.le_refl _, h⟩

/-! ## Constructors -/

/-- `x` lies in one of the placements, whose offsets are relative to `A`. -/
def InPl (A : Nat) (places : List (Nat × Nat)) (x : Nat) : Prop := ∃ q ∈ places, A + q.1 ≤ x ∧ x < A + q.1 + q.2

/-- Copying an atom to several disjoint offsets inside the destination. -/
theorem copies_runs {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n d Sz bp : Nat} {env : Env varTypes} (hl : Lay bp n varTypes locs S W)
    (hd : Away bp d Sz varTypes locs S) (hdS : d + Sz ≤ n) (hbase : bl.cur.base.toNat = bp)
    (hfit : n ≤ bl.cur.size)
    (hnh : ∀ m, a = .var m → (S.getD m.idx default).hole = none)
    (hne : ∀ m, a = .var m → (S.getD m.idx default).ext = none) (hab : LiveS bl (bp + n) varTypes S)
    (hsep : bl.Sep) :
    ∀ (os : List Nat) (f : Frame) (h : Heap), f BP = UInt64.ofNat bp → MEnvRel h bp env locs S →
      FEnvRel f env locs S → (∀ o ∈ os, o + t.size ≤ Sz) →
      (os.map fun o => (o, t.size)).Pairwise (fun a b => Disj a.1 a.2 b.1 b.2) →
      ∃ f' h', Runs run bl (os.foldr (fun o c => .seq (atomTo a locs (d + o)) c) .skip) f h f' h' ∧
        f' BP = f BP ∧ MEnvRel h' bp env locs S ∧
        (∀ x, x < UInt64.size → ¬ InPl (bp + d) (os.map fun o => (o, t.size)) x →
          h' (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
        ∀ o ∈ os, Data.reprBytes (a.denote env) (rd h' (bp + d + o) t.size)
  | [], f, h, _, henv, _, _, _ => ⟨f, h, Runs.skip _ _, rfl, henv, fun _ _ _ => rfl, fun _ h => by cases h⟩
  | o :: os, f, h, hf, henv, hfe, hin, hpw => by
    have ho := hin o (by simp)
    have layout : FrameLayout bl varTypes ⟨locs, S, W, bp, n⟩ := ⟨hl, hbase, hfit, hsep, hab⟩
    have hnL : bl.Covers bp (bp + n) := layout.inSpan
    have hbn : bp + n ≤ UInt64.size := by
      have : bp + bl.cur.size ≤ UInt64.size := layout.noWrap; omega
    obtain ⟨f₁, B, hf₁, hBl, hBr, hr₁⟩ := atomTo_runs (run := run) a (d := d + o) hl
      (hd.sub (by omega) (by omega)) (by omega) hbn hf henv hfe hnh
      (hnL.mono (Nat.le_refl _) (by omega)) hnL hne hab hsep
    have henv₁ : MEnvRel (wr h (bp + (d + o)) B) bp env locs S :=
      henv.wr_away (d := d + o) (shape := ⟨locs, S, W, bp, n⟩) layout B
      (by rw [hBl]; exact hd.sub (by omega) (by omega)) (by show bp + (d + o) + B.length ≤ _; omega)
    rw [List.map_cons, List.pairwise_cons] at hpw
    obtain ⟨f', h', hr, hb', henv', hout, hrep⟩ := copies_runs a hl hd hdS hbase hfit hnh hne hab hsep os f₁ _
      ((hf₁ BP (by decide) (by decide)).trans hf) henv₁ (hfe.keep hr₁.keep)
      (fun o' h' => hin o' (by simp [h'])) hpw.2
    refine ⟨f', h', Runs.seq hr₁ hr, hb'.trans (hf₁ BP (by decide) (by decide)), henv',
      fun x hx hn => ?_, ?_⟩
    · rw [hout x hx fun ⟨q, hq, h1, h2⟩ => hn ⟨q, by simp [hq], h1, h2⟩]
      exact wr_out (by omega) hx fun ⟨h1, h2⟩ => hn ⟨(o, t.size), by simp, by omega, by omega⟩
    · intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · have e1 : rd h' (bp + d + o') t.size = rd (wr h (bp + (d + o')) B) (bp + d + o') t.size :=
          rd_congr fun i hi => hout _ (by omega) (by
            rintro ⟨q, hq, h1, h2⟩
            obtain ⟨o'', ho'', rfl⟩ := List.mem_map.mp hq
            have := hpw.1 _ (List.mem_map_of_mem ho'')
            simp only [Disj] at this h1 h2; omega)
        have e2 : rd (wr h (bp + (d + o')) B) (bp + d + o') t.size = B := by
          rw [← hBl, show bp + d + o' = bp + (d + o') by omega, rd_wr _ _ _ (by omega)]
        rw [e1, e2]; exact hBr
      · exact hrep o' ho'

theorem argsTo_nil {varTypes : List Ty} (locs : List Loc) (d : Nat) :
    ∀ {ps : List Ty} (args : Args varTypes ps), argsTo args [] locs d = .skip
  | _, .nil => rfl
  | _, .cons _ as => argsTo_nil locs d as

/-- The arguments that a plan copies, those with offsets, read no variable with an extent. -/
def _root_.Millipede.Args.NoExtFor {varTypes : List Ty} (S : List SI) :
    {ps : List Ty} → Args varTypes ps → List (List Nat) → Prop
  | _, .cons a as, _ :: oss =>
    (∀ m, a = .var m → (S.getD m.idx default).ext = none) ∧ Args.NoExtFor S as oss
  | _, _, _ => True

theorem _root_.Millipede.Args.NoExt.noExtFor {varTypes : List Ty} {S : List SI} :
    {ps : List Ty} → {as : Args varTypes ps} → as.NoExt S → ∀ oss, as.NoExtFor S oss
  | _, .nil, _, oss => by cases oss <;> trivial
  | _, .cons _ as, h, [] => trivial
  | _, .cons _ as, h, _ :: oss => ⟨h.1, Args.NoExt.noExtFor (as := as) h.2 oss⟩

/-- Copying constructor arguments to their placements. -/
theorem argsTo_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}
    {n d Sz bp : Nat} {env : Env varTypes}
    (hl : Lay bp n varTypes locs S W) (hd : Away bp d Sz varTypes locs S) (hdS : d + Sz ≤ n)
    (hbase : bl.cur.base.toNat = bp) (hfit : n ≤ bl.cur.size) (hab : LiveS bl (bp + n) varTypes S)
    (hsep : bl.Sep) :
    ∀ {ps : List Ty} (args : Args varTypes ps) (oss : List (List Nat)) (f : Frame) (h : Heap),
      f BP = UInt64.ofNat bp → MEnvRel h bp env locs S → FEnvRel f env locs S → args.NoHole S →
      args.NoExtFor S oss →
      (∀ q ∈ placements ps oss, q.1 + q.2 ≤ Sz) →
      (placements ps oss).Pairwise (fun a b => Disj a.1 a.2 b.1 b.2) →
      ∃ f' h', Runs run bl (argsTo args oss locs d) f h f' h' ∧ f' BP = f BP ∧
        (∀ x, x < UInt64.size → ¬ InPl (bp + d) (placements ps oss) x →
          h' (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
        ArgsAt oss (args.denote env) (rd h' (bp + d) Sz)
  | _, .nil, oss, f, h, _, _, _, _, _, _, _ =>
    ⟨f, h, by cases oss <;> exact Runs.skip _ _, rfl, fun _ _ _ => rfl, by cases oss <;> trivial⟩
  | _, .cons a as, [], f, h, _, _, _, _, _, _, _ =>
    ⟨f, h, by rw [argsTo_nil]; exact Runs.skip _ _, rfl, fun _ _ _ => rfl, trivial⟩
  | _, .cons (t := t) (ts := ts) a as, os :: oss, f, h, hf, henv, hfe, hnh, hne, hin, hpw => by
    simp only [placements] at hin hpw
    rw [List.pairwise_append] at hpw
    obtain ⟨f₁, h₁, hr₁, hb₁, henv₁, hout₁, hrep₁⟩ := copies_runs (run := run) a hl hd hdS hbase
      hfit hnh.1 hne.1 hab hsep os f h hf henv hfe
      (fun o ho => hin (o, t.size) (List.mem_append_left _ (List.mem_map_of_mem ho))) hpw.1
    obtain ⟨f', h', hr, hb', hout, hargs⟩ := argsTo_runs hl hd hdS hbase hfit hab hsep as oss f₁ h₁
      ((hb₁).trans hf) henv₁ (hfe.keep hr₁.keep) hnh.2 hne.2
      (fun q hq => hin q (List.mem_append_right _ hq)) hpw.2.1
    refine ⟨f', h', Runs.seq hr₁ hr, hb'.trans hb₁, fun x hx hn => ?_, ⟨fun o ho => ?_, hargs⟩⟩
    · have m2 : ∀ q, q ∈ placements ts oss → q ∈ placements (t :: ts) (os :: oss) := fun q hq => by
        simp only [placements]; exact List.mem_append_right _ hq
      have m1 : ∀ q, q ∈ os.map (fun o => (o, t.size)) → q ∈ placements (t :: ts) (os :: oss) :=
        fun q hq => by simp only [placements]; exact List.mem_append_left _ hq
      rw [hout x hx fun ⟨q, hq, h1, h2⟩ => hn ⟨q, m2 q hq, h1, h2⟩]
      exact hout₁ x hx fun ⟨q, hq, h1, h2⟩ => hn ⟨q, m1 q hq, h1, h2⟩
    · have hoS := hin (o, t.size) (List.mem_append_left _ (List.mem_map_of_mem ho))
      rw [← rd_slice _ _ _ _ _ hoS]
      have hbn : bp + n ≤ UInt64.size := by
        have : bp + bl.cur.size ≤ UInt64.size := (show FrameLayout bl varTypes ⟨locs, S, W, bp, n⟩ from
          ⟨hl, hbase, hfit, hsep, hab⟩).noWrap
        omega
      have e : rd h' (bp + d + o) t.size = rd h₁ (bp + d + o) t.size := rd_congr fun i hi =>
        hout _ (by omega) fun ⟨q, hq, h1, h2⟩ => by
          have := hpw.2.2 (o, t.size) (List.mem_map_of_mem ho) q hq
          simp only [Disj] at this; omega
      rw [e]; exact hrep₁ o ho

/-! ## Patching bytes -/

/-- Splice segments into a byte list, in order. -/
def patchAll (bs : List UInt8) : List (Nat × List UInt8) → List UInt8
  | [] => bs
  | q :: l => patchAll (splice bs q.1 q.2) l

theorem patchAll_length : ∀ (bs : List UInt8) (l : List (Nat × List UInt8)),
    (∀ q ∈ l, q.1 + q.2.length ≤ bs.length) → (patchAll bs l).length = bs.length
  | _, [], _ => rfl
  | bs, q :: l, h => by
    have hq := h q (by simp)
    have hs := splice_length bs q.1 q.2 hq
    rw [patchAll, patchAll_length _ l fun q' hq' => by rw [hs]; exact h q' (by simp [hq']), hs]

theorem patchAll_other : ∀ (bs : List UInt8) (l : List (Nat × List UInt8)) (o m : Nat),
    (∀ q ∈ l, q.1 + q.2.length ≤ bs.length) → (∀ q ∈ l, Disj o m q.1 q.2.length) →
    slice (patchAll bs l) o m = slice bs o m
  | _, [], _, _, _, _ => rfl
  | bs, q :: l, o, m, h, hd => by
    have hq := h q (by simp)
    have hs := splice_length bs q.1 q.2 hq
    rw [patchAll, patchAll_other _ l o m (fun q' hq' => by rw [hs]; exact h q' (by simp [hq']))
      fun q' hq' => hd q' (by simp [hq'])]
    rcases hd q (by simp) with e | e
    · exact slice_splice_of_le _ _ _ _ _ e (by omega)
    · exact slice_splice_of_ge _ _ _ _ _ e (by omega)

theorem patchAll_slice : ∀ (bs : List UInt8) (l : List (Nat × List UInt8)),
    (∀ q ∈ l, q.1 + q.2.length ≤ bs.length) →
    (l.map fun q => (q.1, q.2.length)).Pairwise (fun a b => Disj a.1 a.2 b.1 b.2) →
    ∀ q ∈ l, slice (patchAll bs l) q.1 q.2.length = q.2
  | _, [], _, _, _, h => by cases h
  | bs, q :: l, h, hp, q', hq' => by
    have hq := h q (by simp)
    have hs := splice_length bs q.1 q.2 hq
    rw [List.map_cons, List.pairwise_cons] at hp
    rcases List.mem_cons.mp hq' with rfl | hq'
    · rw [patchAll, patchAll_other _ l _ _ (fun q'' h'' => by rw [hs]; exact h q'' (by simp [h'']))
        fun q'' h'' => hp.1 _ (List.mem_map_of_mem h''), slice_splice_same _ _ _ hq]
    · exact patchAll_slice _ l (fun q'' h'' => by rw [hs]; exact h q'' (by simp [h''])) hp.2 q' hq'

/-! ## Constructors in a tail mode -/

theorem _root_.Millipede.Mem.ofIdx : ∀ (varTypes : List Ty) (i : Nat), i < varTypes.length →
    ∃ (T : Ty) (m : Mem T varTypes), m.idx = i
  | [], _, h => by simp at h
  | s :: _, 0, _ => ⟨s, .here, rfl⟩
  | _ :: varTypes, i + 1, h => by
    obtain ⟨T, m, hm⟩ := Mem.ofIdx varTypes i (by simp at h; omega)
    exact ⟨T, .there m, by simp [Mem.idx, hm]⟩

theorem placements_cs : ∀ {ps : List Ty} (cs : List (Nat × Nat × Nat)),
    tySizes ps = cs.map (·.2.2) →
    placements ps (cs.map fun c => [c.2.1]) = cs.map fun c => (c.2.1, c.2.2)
  | [], [], _ => rfl
  | t :: ts, c :: cs, h => by
    simp only [tySizes, List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, placements, List.map_nil, List.singleton_append, h.1]
    rw [placements_cs cs (by simpa [tySizes] using h.2)]
  | [], _ :: _, h => by simp [tySizes] at h
  | _ :: _, [], h => by simp [tySizes] at h

/-- The in-place arguments of a tail constructor are represented by bytes that agree with each
variable's location, which is its storage or the word in its frame slot. -/
theorem argsAt_vars {varTypes : List Ty} {env : Env varTypes} {h : Heap} {f : Frame} {bp : Nat} {locs : List Loc}
    {S : List SI} (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S) :
    ∀ {ps : List Ty} (rest : Args varTypes ps) (cs : List (Nat × Nat × Nat)),
      rest.areVars (cs.map (·.1)) = true → tySizes ps = cs.map (·.2.2) →
      (∀ c ∈ cs, (S.getD c.1 default).hole = none) →
      ∃ Ls : List ((Nat × Nat × Nat) × List UInt8), Ls.map Prod.fst = cs ∧
        (∀ q ∈ Ls, q.2.length = q.1.2.2 ∧ ∀ bs, slice bs q.1.2.1 q.1.2.2 = q.2 →
          CompAt bs f h (locs.getD q.1.1 default) (S.getD q.1.1 default) q.1.2.1 q.1.2.2) ∧
        ∀ bs, (∀ q ∈ Ls, slice bs q.1.2.1 q.1.2.2 = q.2) →
          ArgsAt (cs.map fun c => [c.2.1]) (rest.denote env) bs
  | [], .nil, [], _, _, _ => ⟨[], rfl, fun _ hq => absurd hq List.not_mem_nil, fun _ _ => trivial⟩
  | t :: ts, .cons (.var m) rest, c :: cs, hv, hs, hnh => by
    simp only [List.map_cons, Args.areVars, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [tySizes, List.map_cons, List.cons.injEq] at hs
    obtain ⟨Ls, hLs, hq, ha⟩ := argsAt_vars henv hfe rest cs hv.2 (by simpa [tySizes] using hs.2)
      (fun c' h' => hnh c' (by simp [h']))
    have hcs : c.2.2 = t.size := hs.1.symm
    -- the component's bytes: its memory representation, or the word in its slot
    obtain ⟨B, hB, hc⟩ : ∃ B : List UInt8, Data.reprBytes (env.get m) B ∧ ∀ bs,
        slice bs c.2.1 c.2.2 = B → CompAt bs f h (locs.getD c.1 default) (S.getD c.1 default) c.2.1 c.2.2 := by
      rw [← hv.1]
      cases hk : (locs.getD m.idx default).slot? with
      | some k =>
        obtain ⟨_, hn, B, hB, hw⟩ := hfe.get m hk
        exact ⟨B, hB, fun bs e => by simp only [CompAt, hk]; rw [e, hn]; exact hw⟩
      | none =>
        obtain ⟨B, hB, hm, _⟩ := (henv.get m (by unfold Loc.isSlot; rw [hk]; rfl)).1
        have hnoh : (S.getD m.idx default).hole = none := by rw [hv.1]; exact hnh c (by simp)
        have hBl := Data.reprBytes_length hB
        refine ⟨B, hB, fun bs e => (CompAt.mem hk).2 ?_⟩
        have hlim := (S.getD m.idx default).lim_le t.size
        rw [hcs] at e ⊢
        rw [show slice bs c.2.1 ((S.getD m.idx default).lim t.size) =
          slice (slice bs c.2.1 t.size) 0 ((S.getD m.idx default).lim t.size) by
            rw [slice_slice _ _ _ _ _ (by omega), Nat.add_zero], e]
        refine (rdS_of_getD (by rw [slice_length_of_le (by rw [hBl]; simpa using hlim)])
          fun i hi => ?_).symm
        rw [hm i (by simpa [SI.sz] using hi) (by unfold SI.inHole; rw [hnoh]; exact id)]
        simp only [slice, List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take]
        rw [ite_eq_left_iff.mpr (fun h => absurd (by simpa using hi) h)]
    refine ⟨(c, B) :: Ls, by simp [hLs], fun q hq' => ?_, fun bs hbs => ⟨fun o ho => ?_, ha bs fun q hq' =>
      hbs q (by simp [hq'])⟩⟩
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨by rw [Data.reprBytes_length hB, hcs], hc⟩
      · exact hq q hq'
    · simp only [List.mem_singleton] at ho; subst ho
      have e := hbs (c, B) (by simp)
      simp only at e
      rw [← hs.1] at e
      rw [e]; exact hB
  | _, .cons (.lit _) _, _ :: _, hv, _, _ => by simp [Args.areVars] at hv
  | _, .nil, _ :: _, hv, _, _ => by simp [Args.areVars] at hv
  | _, .cons _ _, [], hv, _, _ => by simp [Args.areVars] at hv

/-- What `bigVar?` found: a variable in memory whose placement splits the others' into `A` and
`B`, and which, written at its placement, completes the arguments that `argsTo` writes when its
offsets are left out. -/
theorem bigVar?_spec {varTypes : List Ty} {locs : List Loc} :
    ∀ {ps : List Ty} (args : Args varTypes ps) (oss : List (List Nat)) {j o o1 sz : Nat},
      bigVar? args oss locs = some (j, o, o1, sz) →
      ∃ (e : Ty) (m : Mem e varTypes), e.size = sz ∧ locs.getD m.idx default = .own o ∧ sz % 8 = 0 ∧
        sz < UInt64.size ∧
        (∃ A B, placements ps oss = A ++ (o1, sz) :: B ∧ placements ps (oss.set j []) = A ++ B) ∧
        (∀ S, args.NoHole S → (S.getD m.idx default).hole = none) ∧
        (∀ S, args.NoExtFor S oss →
          (S.getD m.idx default).ext = none ∧ args.NoExtFor S (oss.set j [])) ∧
        ∀ (env : Env varTypes) (bs : List UInt8), ArgsAt (oss.set j []) (args.denote env) bs →
          Data.reprBytes (env.get m) (slice bs o1 sz) → ArgsAt oss (args.denote env) bs
  | _, .nil, _, _, _, _, _, h => by simp [bigVar?] at h
  | _, .cons _ _, [], _, _, _, _, h => by simp [bigVar?] at h
  | _, .cons (t := e) (ts := ts) a as, os :: oss, j, o, o1, sz, h => by
    simp only [bigVar?] at h
    split at h
    · rename_i r hr
      simp only [Option.some.injEq] at h; subst h
      split at hr
      · rename_i m o1' 
        split at hr
        · rename_i o' hρ
          split at hr
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
            refine ⟨e, m, rfl, hρ, hc.1, hc.2.2, ⟨[], placements ts oss, by simp [placements], by
              simp [placements]⟩, fun S hn => hn.1 m rfl, fun S hn => ⟨hn.1 m rfl, hn⟩,
              fun env bs ha hv => ⟨fun o ho => ?_, ha.2⟩⟩
            simp only [List.mem_singleton] at ho; subst ho; exact hv
          · simp at hr
        · simp at hr
      · simp at hr
    · obtain ⟨⟨j', o', o1', sz'⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      obtain ⟨e', m, hsz, hρ, h8, hU, ⟨A, B, h1, h2⟩, hnh, hne, hargs⟩ := bigVar?_spec as oss hr
      refine ⟨e', m, hsz, hρ, h8, hU, ⟨os.map (fun o => (o, e.size)) ++ A, B, ?_, ?_⟩,
        fun S hn => hnh S hn.2, fun S hn => ⟨(hne S hn.2).1, hn.1, (hne S hn.2).2⟩,
        fun env bs ha hv => ⟨ha.1, hargs env bs ha.2 hv⟩⟩
      · simp [placements, h1]
      · simp [placements, h2]

/-- A constructor whose arguments repeat one 8-byte word, lowered with no tail mode, runs as a loop
that stores the word over the destination, so its code simulates `exec`. -/
theorem msound_mk_fill {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps)
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {k : List Kont} {f : Frame} {h : Heap}
    {w : World} {cl : Nat} {code : Stmt}
    (H : MHyp run bl (.mk c args) .none shape d env f h w cs) (hfc : fillCode? c args d (Tl.none.hb.mkW ps t) = some code) :
    MSimFrom run bl (.mk c args) .none shape d env k f h w cl cs := by
  unfold MSimFrom
  have hC := H.conf; have hdn := H.dn; have hd := H.away; have hb := H.noWrap; have hbL := H.inSpan; have hab := H.live; have hsep := H.sep
  obtain ⟨hpl, hpw, htag1, hbuild⟩ := H.lawful
  have hnh := Args.noHole args fun i H' h' => H.hole i H' h'
  simp only [Tl.dsz] at hdn hd ⊢
  obtain ⟨k, w, P, T, rfl, hkw, htg, hsz, hk8, hargs⟩ := fillCode?_spec hfc
  have hcode : lowerM (fnSigs := fnSigs) (.mk c args) .none (shape.code d) cs.targets = .seq (.tick (.ctor (Tl.none.hb.mkW ps t - k * w)))
      (.seq (fillLoop d k P w) (writeB (.slot BP) (d + 8 * k) T)) := by
    simp only [lowerM, mkCode?, hfc]
  rw [hcode]
  have hX : rd (wr h (shape.frameBase + d) (reps k (natBytes 8 P.toNat) ++ T)) (shape.frameBase + d) t.size =
      reps k (natBytes 8 P.toNat) ++ T := by
    have := rd_wr h (shape.frameBase + d) (reps k (natBytes 8 P.toNat) ++ T) (by simp; omega)
    simpa [hsz, Nat.mul_comm 8] using this
  refine fillCode_msim H.notHalted H.bpOk hkw hk8 (by omega) (hbL.mono (by omega) (by omega)) rfl
    (by simp [Exp.exec, Tick.cost]) (fun f' _ _ => ?_) (fun x hx hlx => ?_)
  · exact hbuild _ _ (rd_length _ _ _) (by rw [htg]; trivial) (by rw [hX]; exact hargs env)
  · unfold Prot InR at hx
    exact wr_out (by simp; omega) (hlx.lt64 hsep) (by simp; omega)

/-- A constructor whose large first argument is a variable in memory, lowered with no tail mode,
copies that variable to the destination with a loop and then writes the other arguments, so its code
simulates `exec`. -/
theorem msound_mk_copy {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps)
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {k : List Kont} {f : Frame} {h : Heap}
    {w : World} {cl : Nat} {code : Stmt}
    (H : MHyp run bl (.mk c args) .none shape d env f h w cs) (hfc : fillCode? c args d (Tl.none.hb.mkW ps t) = none)
    (hcc : copyCode? c args shape.locations d (Tl.none.hb.mkW ps t) = some code) :
    MSimFrom run bl (.mk c args) .none shape d env k f h w cl cs := by
  unfold MSimFrom
  have hC := H.conf; have hdn := H.dn; have hd := H.away; have hb := H.noWrap; have hbL := H.inSpan; have hab := H.live; have hsep := H.sep
  obtain ⟨hpl, hpw, htag1, hbuild⟩ := H.lawful
  have hnh := Args.noHole args fun i H' h' => H.hole i H' h'
  simp only [Tl.dsz] at hdn hd ⊢
  -- a large first argument in memory, copied by a loop
  have hcode : lowerM (fnSigs := fnSigs) (.mk c args) .none (shape.code d) cs.targets = code := by simp only [lowerM, mkCode?, hfc, hcc]
  rw [hcode]
  have hne := (Args.noExt H.vs args fun i h => by
    cases args <;> simpa [Exp.VSafe] using h).noExtFor c.plan.1
  simp only [copyCode?] at hcc
  split at hcc
  · rename_i oss hpl'
    split at hcc
    · rename_i j o o1 sz hbv
      split at hcc
      · rename_i hkW
        simp only [Option.some.injEq] at hcc; subst hcc
        obtain ⟨e, m, rfl, hρ, h8, hsU, ⟨A, B, hP, hP'⟩, hnhm, hnem, hargsAt⟩ :=
          bigVar?_spec args oss hbv
        rw [hpl'] at hne hpl hpw
        obtain ⟨hnem1, hne'⟩ := hnem shape.slotInfo hne
        have hl := H.lay
        have hsing := hl.var m
        have hlen := hl.length
        have hA : (shape.slotInfo.getD m.idx default).A = shape.frameBase + o := by
          have := hsing.2.1; rw [hρ] at this; exact this.1
        have hs : o + e.size ≤ shape.frameBytes := by have := hsing.slotLe; rw [hρ] at this; exact this
        have hv := (H.envRel.get m (by rw [hρ]; rfl)).1.exact (hnhm shape.slotInfo hnh) hnem1
        rw [hA] at hv
        have hq0 : o1 + e.size ≤ t.size := (hpl (o1, e.size) (by rw [hP]; simp)).1
        have hd1 : Away shape.frameBase (d + o1) e.size varTypes shape.locations shape.slotInfo := hd.sub (by omega) (by omega)
        have hdj := Away.var m hd1 hlen.1 hlen.2
        rw [SI.Out_iff] at hdj
        have hdj1 : Disj (d + o1) e.size o e.size := by
          have := hdj.1; rw [hρ] at this; simpa only [Loc.off, Loc.size] using this
        have hk8 : 8 * (e.size / 8) = e.size := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)
        rw [hP] at hpw
        have hpw' : (A ++ B).Pairwise (fun a b => Disj a.1 a.2 b.1 b.2) :=
          hpw.sublist (List.Sublist.append_left (List.sublist_cons_self _ B) A)
        have hsepq : ∀ q ∈ A ++ B, Disj o1 e.size q.1 q.2 := by
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · have := (List.pairwise_append.mp hpw).2.2 q hq (o1, e.size) (by simp)
            unfold Disj at this ⊢; omega
          · exact List.rel_of_pairwise_cons (List.pairwise_append.mp hpw).2.1 hq
        refine tickLoop_msim (h₁ := wr h (shape.frameBase + (d + o1)) (rd h (shape.frameBase + o) (8 * (e.size / 8))))
          H.notHalted hkW rfl (by simp [Exp.exec, Tick.cost])
          (fun c' bl' hc hs hln => copyLoop_reach o (d + o1) (e.size / 8) 1 shape.frameBase (by rw [hk8]; omega)
            (by rw [hk8]; omega) (by rw [hk8]; omega) (by unfold Disj at hdj1; omega)
            ((hbL.congr hc hs hln).mono (by omega) (by rw [hk8]; omega))
            ((hbL.congr hc hs hln).mono (by omega) (by rw [hk8]; omega)) _ k w H.notHalted f h c' H.bpOk)
          (fun f₁ hB₁ hk => ?_)
        rw [hk8]
        have henv₁ := H.envRel.wr_away H.layout (rd h (shape.frameBase + o) e.size)
          (by rw [rd_length]; exact hd1) (by rw [rd_length]; omega)
        rw [← Nat.add_assoc] at henv₁ ⊢
        obtain ⟨f₂, h₂, hr₂, hb₂, hout₂, hargs₂⟩ := argsTo_runs (run := run)
          (Sz := t.size) hl hd hdn H.base H.layout.fits hab H.sep args (oss.set j []) f₁ _
          (hB₁.trans H.bpOk) henv₁
          (H.sl.rel.keep hk) hnh hne'
          (fun q hq => (hpl q (by
            rw [hP]; rw [hP'] at hq
            rcases List.mem_append.mp hq with hq | hq <;> simp [hq])).1)
          (by rw [hP']; exact hpw')
        have hfirst : rd h₂ (shape.frameBase + d + o1) e.size = rd h (shape.frameBase + o) e.size := by
          rw [rd_congr (h' := h₂) (fun i hi => hout₂ _ (by omega) fun ⟨q, hq, h1, h2⟩ => by
            rw [hP'] at hq
            have := hsepq q hq
            unfold Disj at this; omega)]
          have := rd_wr h (shape.frameBase + d + o1) (rd h (shape.frameBase + o) e.size) (by rw [rd_length]; omega)
          rwa [rd_length] at this
        refine ⟨f₂, h₂, hr₂, hb₂, ?_, fun x hx hlx => ?_⟩
        · refine hbuild _ _ (rd_length _ _ _) (by rw [hpl']; trivial) ?_
          rw [hpl']
          exact hargsAt env _ hargs₂ (by rw [← rd_slice _ _ _ _ _ hq0, hfirst]; exact hv)
        · unfold Prot InR at hx
          have hx64 := hlx.lt64 H.sep
          rw [hout₂ x hx64 fun ⟨q, hq, h1, h2⟩ => by
            have := (hpl q (by
              rw [hP]; rw [hP'] at hq
              rcases List.mem_append.mp hq with hq | hq <;> simp [hq])).1; omega]
          exact wr_out (by rw [rd_length]; omega) hx64 (by rw [rd_length]; omega)
      · simp at hcc
    · simp at hcc
  · simp at hcc

/-- A constructor lowered with no tail mode and neither a fill loop nor a copy loop writes each
argument to its placement and then the tag byte, so its code simulates `exec`. -/
theorem msound_mk_args {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps)
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {k : List Kont} {f : Frame} {h : Heap}
    {w : World} {cl : Nat}
    (H : MHyp run bl (.mk c args) .none shape d env f h w cs) (hfc : fillCode? c args d (Tl.none.hb.mkW ps t) = none)
    (hcc : copyCode? c args shape.locations d (Tl.none.hb.mkW ps t) = none) :
    MSimFrom run bl (.mk c args) .none shape d env k f h w cl cs := by
  unfold MSimFrom
  have hC := H.conf; have hdn := H.dn; have hd := H.away; have hb := H.noWrap; have hbL := H.inSpan; have hab := H.live; have hsep := H.sep
  obtain ⟨hpl, hpw, htag1, hbuild⟩ := H.lawful
  have hnh := Args.noHole args fun i H' h' => H.hole i H' h'
  simp only [Tl.dsz] at hdn hd ⊢
  obtain ⟨f₁, h₁, hr₁, hb₁, hout₁, hargs⟩ := argsTo_runs (run := run) (Sz := t.size)
    H.lay hd hdn H.base H.layout.fits hab hsep args c.plan.1 f h H.bpOk H.envRel H.sl.rel hnh
    ((Args.noExt H.vs args fun i h => by
      cases args <;> simpa [Exp.VSafe] using h).noExtFor _) (fun q hq => (hpl q hq).1) hpw
  have hprot₁ : ∀ x, Prot shape.frameBase shape.frameBytes bl.cur.size d t.size varTypes shape.slotInfo
      shape.writable x → InLive bl x → h₁ (UInt64.ofNat x) = h (UInt64.ofNat x) :=
    fun x hx hlx => hout₁ x (hlx.lt64 hsep) fun ⟨q, hq, h1, h2⟩ => by
      have := (hpl q hq).1; unfold Prot InR at hx; omega
  cases htg : c.plan.2 with
  | none =>
    have hcode : lowerM (fnSigs := fnSigs) (.mk c args) .none (shape.code d) cs.targets =
        .seq (.tick (.ctor (Tl.none.hb.mkW ps t))) (.seq (argsTo args c.plan.1 shape.locations d) .skip) := by
      simp only [lowerM, mkCode?, htg, hfc, hcc]
    rw [hcode]
    refine MSimAt.tick_done H.notHalted (Runs.seq hr₁ (Runs.skip _ _)) rfl (by simp [Exp.exec, Tick.cost])
      hb₁ ?_ hprot₁
    exact hbuild _ _ (rd_length _ _ _) (by rw [htg]; trivial) hargs
  | some i =>
    have hcode : lowerM (fnSigs := fnSigs) (.mk c args) .none (shape.code d) cs.targets =
        .seq (.tick (.ctor (Tl.none.hb.mkW ps t))) (.seq (argsTo args c.plan.1 shape.locations d)
          (.store .w8 (.slot BP) (UInt64.ofNat d) (.imm (UInt64.ofNat i)))) := by
      simp only [lowerM, mkCode?, htg, hfc, hcc]
    rw [hcode]
    have h1t := htag1 (by rw [htg]; rfl)
    let b : UInt8 := (UInt64.ofNat i).toUInt8
    have hst : Runs run bl (.store .w8 (.slot BP) (UInt64.ofNat d) (.imm (UInt64.ofNat i))) f₁ h₁ f₁
        (wr h₁ (shape.frameBase + d) [b]) :=
      Runs.congr (Runs.store _ _ _ _ _ _
        (acc_off (b := 1) (hbL.mono (by omega) (by omega)) (by omega) (hb₁.trans H.bpOk))) rfl (by
        simp only [eval_slot, eval_imm, hb₁, H.bpOk, ofNat_add_ofNat]; rfl)
    refine MSimAt.tick_done H.notHalted (Runs.seq hr₁ hst) rfl (by simp [Exp.exec, Tick.cost])
      hb₁ ?_ (fun x hx hlx => ?_)
    · refine hbuild _ _ (rd_length _ _ _) ?_ (hargs.congr _ _ fun q hq => ?_)
      · rw [htg]; show (rd _ (shape.frameBase + d) t.size).head? = some b
        cases ht : t.size with
        | zero => omega
        | succ m => simp [rd, wr, Heap.store8, b]
      · have hq1 := (hpl q hq).2 (by rw [htg]; rfl)
        have hq2 := (hpl q hq).1
        rw [← rd_slice _ _ _ _ _ hq2, ← rd_slice _ _ _ _ _ hq2]
        exact rd_congr fun j hj => wr_out (by simp; omega) (by omega) (by simp; omega)
    · unfold Prot InR at hx
      rw [wr_out (by simp; omega) (hlx.lt64 hsep) (by simp; omega)]
      exact hprot₁ x ⟨hx.1, hx.2.1, hx.2.2⟩ hlx

/-- A constructor lowered in the word tail mode computes its value into the frame slots, so its
code simulates `exec`. -/
theorem msound_mk_word {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps)
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {k : List Kont} {f : Frame} {h : Heap}
    {w : World} {cl : Nat} {K : Nat}
    (H : MHyp run bl (.mk c args) (.word K) shape d env f h w cs) :
    MSimFrom run bl (.mk c args) (.word K) shape d env k f h w cl cs := by
  unfold MSimFrom
  have hC := H.conf; have hdn := H.dn; have hd := H.away; have hb := H.noWrap; have hbL := H.inSpan; have hab := H.live; have hsep := H.sep
  obtain ⟨hpl, hpw, htag1, hbuild⟩ := H.lawful
  have hnh := Args.noHole args fun i H' h' => H.hole i H' h'
  -- a constructor computed into the slots from `K`
  have hok : c.slotOk = true := hC
  have hcode : lowerM (fnSigs := fnSigs) (.mk c args) (.word K) (shape.code d) cs.targets =
      .seq (.tick (.ctor ((Tl.word K).hb.mkW ps t))) (ctorCode args c.plan shape.locations K t.slotN) := by
    simp only [lowerM, hok, ↓reduceIte]
  simp only [Ctor.slotOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hts, hfit⟩, hsz⟩ := hok
  obtain ⟨f', hr, hfb, hout, B, hBl, hBt, hBa, hW⟩ := ctorCode_reach (run := run)
    args c.plan K t.slotN t.size (Ty.slotN_pos hts) (Ty.slotN_le hts) H.tmOk.1 H.bpOk H.envRel
    H.sl.rel H.lay H.inSpan H.noWrap hab hsep (fun i k hk => (H.sl.ok.range i k hk).1) hfit
    (by rcases Ty.slotTy_cases hts with ⟨h1, h2, _⟩ | ⟨h1, _, _⟩
        · right; refine ⟨h1, h2, ?_⟩; rw [h1] at hsz; simpa using hsz
        · left; exact h1)
    (fun q hq => (hpl q hq).1) hnh
    ((Args.noExt H.vs args fun i h => by cases args <;> simpa [Exp.VSafe] using h))
  rw [hcode]
  exact MSimAt.tick_word H.notHalted hr rfl (by simp [Exp.exec, Tick.cost]) hfb
    (fun y hy hy' => hout y hy (Or.inl hy'))
    ⟨B, hbuild _ B hBl hBt hBa, hW⟩ fun x hx => SProt.lt_word H.tmOk hx

/-- A constructor lowered in a split tail mode writes only its first argument, because the other
components are already in place in the variables the mode names, so its code simulates `exec`. -/
theorem msound_mk_split {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps)
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {k : List Kont} {f : Frame} {h : Heap}
    {w : World} {cl : Nat} {f0 : Nat} {splits : List (Nat × Nat × Nat)}
    (H : MHyp run bl (.mk c args) (.split f0 splits) shape d env f h w cs) :
    MSimFrom run bl (.mk c args) (.split f0 splits) shape d env k f h w cl cs := by
  unfold MSimFrom
  have hC := H.conf; have hdn := H.dn; have hd := H.away; have hb := H.noWrap; have hbL := H.inSpan; have hab := H.live; have hsep := H.sep
  obtain ⟨hpl, hpw, htag1, hbuild⟩ := H.lawful
  have hnh := Args.noHole args fun i H' h' => H.hole i H' h'
  simp only [Tl.dsz] at hdn hd ⊢
  cases args with
  | nil => simp [Exp.Conf] at hC
  | @cons p0 ps' a rest =>
    simp only [Exp.Conf, Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨⟨⟨⟨hnone, hf0⟩, hplan⟩, hvars⟩, hsizes⟩ := hC
    have htake : c.plan.1.take 1 = [[0]] := by rw [hplan]; rfl
    have hcode : lowerM (fnSigs := fnSigs) (.mk c (.cons a rest)) (.split f0 splits) (shape.code d) cs.targets =
        .seq (.tick (.ctor ((Tl.split f0 splits).hb.mkW (p0 :: ps') t))) (.seq (argsTo (.cons a rest) [[0]] shape.locations d) .skip) := by
      simp only [lowerM, htake, hnone]
    rw [hcode]
    have hpl0 : placements (p0 :: ps') [[0]] = [(0, p0.size)] := by
      simp [placements]
    obtain ⟨f₁, h₁, hr₁, hb₁, hout₁, hargs⟩ := argsTo_runs (run := run) (Sz := f0)
      H.lay hd hdn H.base H.layout.fits hab hsep
        (.cons a rest) [[0]] f h H.bpOk H.envRel H.sl.rel hnh
      ⟨H.vs.atom a fun i h => by simpa [Exp.VSafe] using h, by cases rest <;> trivial⟩
      (fun q hq => by rw [hpl0] at hq; simp at hq; subst hq; simp; omega)
      (by rw [hpl0]; simp)
    have hout₁' : ∀ x, x < UInt64.size → ¬ InR (shape.frameBase + d) f0 x → h₁ (UInt64.ofNat x) = h (UInt64.ofNat x) :=
      fun x hx hn => hout₁ x hx fun ⟨q, hq, h1, h2⟩ => by
        rw [hpl0] at hq; simp at hq; subst hq; exact hn ⟨by omega, by simp at h2; omega⟩
    have henv₁ : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo := H.envRel.congr fun x hx => hout₁' x
      ((H.layout.vis hx).1.lt64 hsep) fun hin => hd.not_vis hin hx
    -- the in-place components have no hole: they are writable
    have hcnh : ∀ c' ∈ splits, (shape.slotInfo.getD c'.1 default).hole = none := by
      intro c' hc'
      have hw' := H.tmOk c' hc'
      have hlen := H.lay.length
      by_cases hlt : c'.1 < varTypes.length
      · obtain ⟨T, m, hm⟩ := Mem.ofIdx varTypes c'.1 hlt
        rw [← hm] at hw' ⊢
        exact (H.lay.var m).2.2.1 hw'
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show shape.slotInfo.length ≤ c'.1 by omega)]
        rfl
    -- the bytes representing the value: the first argument and the in-place components
    obtain ⟨Ls, hLs, hLq, hLa⟩ := argsAt_vars henv₁ (H.sl.rel.keep hr₁.keep) rest splits hvars
      hsizes hcnh
    let segs : List (Nat × List UInt8) := (0, rd h₁ (shape.frameBase + d) f0) ::
      Ls.map fun q => (q.1.2.1, q.2)
    have hsegs : segs.map (fun q => (q.1, q.2.length)) = placements (p0 :: ps') c.plan.1 := by
      rw [hplan]
      simp only [segs, List.map_cons, List.map_map, rd_length, placements, List.map_nil,
        List.singleton_append, hf0]
      rw [placements_cs splits hsizes, ← hLs]
      congr 1
      simp only [List.map_map]
      apply List.map_congr_left; intro q hq; simp [(hLq q hq).1]
    let bs := patchAll (List.replicate t.size 0) segs
    have hin : ∀ q ∈ segs, q.1 + q.2.length ≤ (List.replicate t.size (0 : UInt8)).length := by
      intro q hq
      have := (hpl (q.1, q.2.length) (by rw [← hsegs]; exact List.mem_map_of_mem hq)).1
      simpa using this
    have hbl : bs.length = t.size := by rw [patchAll_length _ _ hin]; simp
    have hsl := patchAll_slice _ _ hin (by rw [hsegs]; exact hpw)
    have hs0 : slice bs 0 f0 = rd h₁ (shape.frameBase + d) f0 := by
      have := hsl (0, rd h₁ (shape.frameBase + d) f0) (by simp [segs]); rwa [rd_length] at this
    have hsq : ∀ q ∈ Ls, slice bs q.1.2.1 q.1.2.2 = q.2 := by
      intro q hq
      have := hsl (q.1.2.1, q.2) (by
        simp only [segs, List.mem_cons, List.mem_map]; exact Or.inr ⟨q, hq, rfl⟩)
      rwa [(hLq q hq).1] at this
    have hsc : ∀ c' ∈ splits, CompAt bs f₁ h₁ (shape.locations.getD c'.1 default) (shape.slotInfo.getD c'.1 default) c'.2.1
        c'.2.2 := by
      intro c' hc'
      rw [← hLs] at hc'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc'
      exact (hLq q hq).2 bs (hsq q hq)
    refine MSimAt.tick_done H.notHalted (Runs.seq hr₁ (Runs.skip _ _)) rfl (by simp [Exp.exec, Tick.cost])
      hb₁ ⟨bs, ?_, hs0, hsc⟩
      (fun x hx hlx => hout₁' x (hlx.lt64 hsep) hx.2.1)
    refine hbuild _ _ hbl (by rw [hnone]; trivial) ?_
    rw [hplan]
    refine ⟨fun o ho => ?_, hLa bs hsq⟩
    simp only [List.mem_singleton] at ho; subst ho
    rw [hf0, hs0]
    have := hargs.1 0 (by simp)
    rw [← hf0, slice_full _ _ (rd_length _ _ _)] at this
    rw [← hf0]; exact this

/-- The case of a constructor, which copies the arguments to their placements and then writes the
tag byte. In a tail mode it writes only the first argument, because the others are the in-place
references. -/
theorem msound_mk {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) :
    MSoundAt run (.mk c args) cs := by
  -- one lemma per tail mode, and with no tail mode one per kind of code `mkCode?` chooses
  refine fun tm shape d env k f h w cl bl H => ?_
  cases tm with
  | none =>
    cases hfc : fillCode? c args d (Tl.none.hb.mkW ps t) with
    | some code => exact msound_mk_fill c args H hfc
    | none =>
    cases hcc : copyCode? c args shape.locations d (Tl.none.hb.mkW ps t) with
    | some code => exact msound_mk_copy c args H hfc hcc
    | none => exact msound_mk_args c args H hfc hcc
  | whole x => have hC := H.conf; simp [Exp.Conf] at hC
  | word K => exact msound_mk_word c args H
  | split f0 splits => exact msound_mk_split c args H

/-! ## `Slots` -/

/-- Writing cell `j` puts bytes representing `v` over that cell and nowhere else in the `Slots`. -/
theorem slots_write_repr {τ : Ty} {n' j : Nat} (sv : Slots τ.carrier n') {v : τ.carrier}
    {h h' : Heap} {X : Nat}
    (hj : j < n') (hX : X + n' * τ.size ≤ UInt64.size)
    (hr : Data.reprBytes (α := Slots τ.carrier n') sv (rd h X (n' * τ.size)))
    (hout : ∀ a, a < UInt64.size → ¬ (X + j * τ.size ≤ a ∧ a < X + j * τ.size + τ.size) →
      h' (UInt64.ofNat a) = h (UInt64.ofNat a))
    (hv : Data.reprBytes v (rd h' (X + j * τ.size) τ.size)) :
    Data.reprBytes (α := Slots τ.carrier n') (Slots.setCell sv j (some v)) (rd h' X (n' * τ.size)) := by
  refine ⟨rd_length _ _ _, fun k hk => ?_⟩
  show Slots.cellRepr _ (slice (rd h' X (n' * τ.size)) (k * τ.size) τ.size)
  have hkb : k * τ.size + τ.size ≤ n' * τ.size := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hjb : j * τ.size + τ.size ≤ n' * τ.size := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  rw [← rd_slice _ _ _ _ _ hkb]
  simp only [Slots.setCell, Slots.cells, vset, hj, ↓reduceDIte]
  erw [Vector.getElem_set hj hk]
  split
  · rename_i hjk; subst hjk; exact hv
  · rename_i hjk
    have hk' : k ≠ j := fun e => hjk e.symm
    have e1 : rd h' (X + k * τ.size) τ.size = rd h (X + k * τ.size) τ.size := rd_congr fun x hx => by
      refine hout _ (by omega) ?_
      rintro ⟨h1, h2⟩
      have := elem_disj_of_ne (A := 0) (sz := τ.size) hk'; unfold Disj at this; omega
    rw [e1, rd_slice _ _ (n' * τ.size) _ _ hkb]
    exact hr.2 k hk

/-- Emptying a cell keeps the bytes, because an empty cell's bytes are arbitrary. -/
theorem slots_clear_repr {τ : Ty} {n' : Nat} (sv : Slots τ.carrier n') (j : Nat) (bs : List UInt8)
    (hr : Data.reprBytes (α := Slots τ.carrier n') sv bs) :
    Data.reprBytes (α := Slots τ.carrier n') (Slots.setCell sv j none) bs := by
  refine ⟨hr.1, fun k hk => ?_⟩
  by_cases hj : j < n'
  · simp only [Slots.setCell, Slots.cells, vset, hj, ↓reduceDIte]
    erw [Vector.getElem_set hj hk]
    split
    · trivial
    · exact hr.2 k hk
  · simp only [Slots.setCell, Slots.cells, vset, hj, ↓reduceDIte]
    exact hr.2 k hk

theorem slots_cell_repr {τ : Ty} {n' : Nat} (sv : Slots τ.carrier n') {j : Nat} {x : τ.carrier}
    {h : Heap} {X : Nat} (hc : Slots.cell sv j = some x)
    (hr : Data.reprBytes (α := Slots τ.carrier n') sv (rd h X (n' * τ.size))) :
    j < n' ∧ Data.reprBytes x (rd h (X + j * τ.size) τ.size) := by
  have hj : j < n' := by
    rcases Nat.lt_or_ge j n' with hj | hj
    · exact hj
    · simp [Slots.cell, vget, Nat.not_lt.mpr hj] at hc
  refine ⟨hj, ?_⟩
  have hjb : j * τ.size + τ.size ≤ n' * τ.size := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have := hr.2 j hj
  simp only [Slots.cell, vget, hj, ↓reduceDIte] at hc
  have hc' : sv.cells[j] = some x := hc
  simp only [Slots.cells] at hc'
  rw [hc'] at this
  rw [rd_slice _ _ (n' * τ.size) _ _ hjb]; exact this

theorem conf_k {varTypes : List Ty} {t u : Ty} {e : Exp fnSigs varTypes t} {k : Exp fnSigs varTypes u} {tm : Tl}
    (hk : ∀ tm', tm' ≠ .none → e.Conf tm' = k.Conf tm')
    (hC : e.Conf tm = true) : k.Conf tm = true := by
  cases tm with
  | none => exact k.conf_none
  | whole _ | split _ _ => rw [← hk _ (fun h => by cases h)]; exact hC
  | word k => rw [← hk _ (fun h => by cases h)]; exact hC

/-- The case of `s.put i a; k`. -/
theorem msound_put {varTypes : List Ty} {t : Ty} {n' : Nat} {u : Ty} (p : Place varTypes (.slots t n'))
    (i : Atom varTypes .usize) (a : Atom varTypes t) (k : Exp fnSigs varTypes u) (hc : p.contig = true)
    (ih : MSoundAt run k cs) :
    MSoundAt run (.put p i a k) cs := by
  refine fun tm shape d env kk f h w c bl H => ?_
  have hb := H.size; have hbL := H.room; have hbase := H.base; have hab := H.live; have hsep := H.sep
  simp only [Exp.ownData] at hb hbL
  have A : SubOk (.put p i a k) k tm shape.writable :=
    { conf := conf_k (fun tm' h' => by cases tm' <;> first | rfl | exact absurd rfl h') H.conf,
      restr := H.restr.2, lawful := H.lawful.2, frozen := H.frozen,
      avoids := fun _ _ h => h.2.2.2 }
  obtain ⟨⟨hok, hvac⟩, hsk⟩ := H.safe
  have hmt := Nat.le_max_left t.size k.ownData
  have hmk := Nat.le_max_right t.size k.ownData
  have hnhp := p.nh_of .write fun i' H' h' => (H.hole i' H' h').2.2.1
  generalize hjj : (i.denote env).toNat = j at hvac hsk
  have hj : j < n' := by simp [Slots.isVacant] at hvac; exact hvac.1
  have hpv : p.ExtOk shape.slotInfo := VS.place p H.vs fun i h => by
    simp only [Exp.VSafe, Bool.and_eq_true] at h; exact Place.VSafe_isVarAt h.1.1.1
  obtain ⟨f₁, B, hf₁, hBl, hBr, hr₁⟩ := atomTo_runs (run := run) a (d := shape.frameBytes) H.lay
    (Lay.away H.base (Nat.le_refl _) (by omega) H.lay hab) (by omega) (by omega) H.bpOk H.envRel H.sl.rel
    (a.noHole fun i' H' h' => (H.hole i' H' h').2.1)
    ((H.cov (m := shape.frameBytes + t.size) (by omega)).1.mono (Nat.le_refl _) (by omega)) H.inSpan
    (H.vs.atom a fun i h => by
      simp only [Exp.VSafe, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.2) hab hsep
  have henv₁ : MEnvRel (wr h (shape.frameBase + shape.frameBytes) B) shape.frameBase env shape.locations shape.slotInfo :=
    H.envRel.above H.layout fun x hl hx => wr_out (by omega) (hl.lt64 hsep) (by omega)
  have hfb₁ : f₁ BP = UInt64.ofNat shape.frameBase := (hf₁ BP (by decide) (by decide)).trans H.bpOk
  have hns : (shape.locations.getD p.root default).isSlot = false := H.sl.ns_of_addr (by simp [Exp.noAddr])
  obtain ⟨f₂, hr₂, hb₂, ha₂, _⟩ := placeAddr_runs (run := run) p hc hfb₁ henv₁
    (H.sl.rel.keep hr₁.keep) H.lay hnhp.1 H.lawful.1 H.inSpan H.noWrap hab hsep
  obtain ⟨f₃, hr₃, hb₃, ha₃, _⟩ := elemAddr_runs (run := run) i t.size _
    (hb₂.trans hfb₁) ha₂ henv₁ (H.sl.rel.keep fun x hx => (hr₂.keep x hx).trans (hr₁.keep x hx))
    H.lay (i.noHole fun i' H' h' => (H.hole i' H' h').1) H.inSpan H.noWrap hab hsep
  rw [hjj] at ha₃
  have hg := place_get p hc H.lawful.1 hok henv₁ H.lay hnhp.2 hpv hns
  have hsz : (Ty.slots t n').size = n' * t.size := rfl
  -- the slots lie in one live block, apart from the stash at the watermark
  have hpc := place_cov p hc H.lawful.1 hok henv₁ H.lay hpv hab
  have hpU := hpc.le hsep
  have hfree := place_free p hc H.lawful.1 hok henv₁ H.lay hpv hab (Nat.le_refl _)
    (len := t.size) (by omega)
  rw [hsz] at hpc hpU hfree
  have hjb : j * t.size + t.size ≤ n' * t.size := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  obtain ⟨f₄, hf₄, hr₄, hH'', hHout⟩ := stash_copy (run := run) (h := h) (n := shape.frameBytes)
    (hb₃.trans (hb₂.trans hfb₁)) (by rw [Nat.sub_zero]; exact ha₃) (Nat.zero_le _) hBl (by omega)
    (by omega) ((H.cov (m := shape.frameBytes + t.size) (by omega)).1.mono (Nat.le_refl _) (by omega))
    (hpc.mono (by omega) (by omega)) (by show _ ≤ 2 ^ 64; omega)
  generalize hH' : wr (wr h (shape.frameBase + shape.frameBytes) B) ((placeA p shape.slotInfo env) + j * t.size) B = H₁ at hr₄ hH'' hHout
  have hg2 : Data.reprBytes (p.get env) (rd (wr h (shape.frameBase + shape.frameBytes) B)
      (placeA p shape.slotInfo env) (n' * t.size)) := hg
  have hrepS := slots_write_repr (τ := t) (v := a.denote env) (p.get env) hj
    (by show _ ≤ 2 ^ 64; omega) hg2 hHout
    (by
      rw [← hH']
      have e := rd_wr (wr h (shape.frameBase + shape.frameBytes) B) (placeA p shape.slotInfo env + j * t.size) B (by rw [hBl]; show _ ≤ 2 ^ 64; omega)
      rw [hBl] at e; rw [e]; exact hBr)
  have henv₂ := place_set p hc H.lawful.1 hok henv₁ H.lay H.restr.1 H.base (by omega) hab hpv hns H₁ _
    (fun x hl _ hn => hHout x (hl.lt64 hsep) (by
      intro ⟨h1, h2⟩; apply hn; unfold InR; constructor <;> omega)) hrepS
  have hK := ih.app (H.cont A
    (hf₄.trans (hb₃.trans (hb₂.trans hfb₁))) henv₂
    ((H.sl.rel.keep fun x hx => (hr₄.keep x hx).trans ((hr₃.keep x hx).trans ((hr₂.keep x hx).trans
      (hr₁.keep x hx)))).place_set p hns _) (by rw [← hjj] at hsk ⊢; exact hsk)) kk
    (c + (Tick.mem (p.depth + 1) (width t)).cost run.costModel)
  have hlen := H.lay.length
  refine (MSimAt.tick (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u) (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable) H.notHalted
    (MSimAt.runs H.notHalted hr₁
    (hf₁ BP (by decide) (by decide)) (fun x hx hlv => wr_out (by omega) (hlv.lt64 hsep)
      (by unfold Prot at hx; omega))
    (MSimAt.runs H.notHalted hr₂ hb₂ (fun _ _ _ => rfl) (MSimAt.runs H.notHalted hr₃ hb₃ (fun _ _ _ => rfl)
      (MSimAt.runs H.notHalted hr₄ hf₄ (fun x hx hlv => ?_) ?_))))).of_eq rfl rfl
    (by simp [Exp.exec, Tick.cost, hjj])
  · obtain ⟨hx1, hx2, hx3⟩ := hx
    refine hHout x (hlv.lt64 hsep) fun ⟨h1, h2⟩ => hx3 (InW.place p H.restr.1 ?_ hlen.2)
    exact place_in p hc H.lawful.1 hok henv₁ H.lay hpv (by unfold InR; omega)
  · simp only [hjj] at hK ⊢
    exact hK

/-- The case of `let x := s.take i; k`. -/
theorem msound_take {varTypes : List Ty} {t : Ty} {n' : Nat} {u : Ty} [Inhabited t.carrier]
    (p : Place varTypes (.slots t n')) (i : Atom varTypes .usize) (k : Exp fnSigs (t :: varTypes) u) (hc : p.contig = true)
    (ih : MSoundAt run k cs) : MSoundAt run (.take p i k) cs := by
  refine fun tm shape d env kk f h w c bl H => ?_
  have hb := H.size; have hbL := H.room; have hbase := H.base; have hab := H.live; have hsep := H.sep
  simp only [Exp.ownData] at hb hbL
  have A : ArmOk (.take p i k) k tm shape.writable :=
    { conf := by cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using H.conf,
      restr := H.restr.2, lawful := H.lawful.2, frozen := H.frozen,
      avoids := fun _ _ h => h.2.2 }
  obtain ⟨⟨hok, hfull⟩, hsk⟩ := H.safe
  have hnhp := p.nh_of .write fun i' H' h' => (H.hole i' H' h').2.1
  generalize hjj : (i.denote env).toNat = j at hfull hsk
  obtain ⟨x, hx⟩ : ∃ x, Slots.cell (p.get env) j = some x := by
    simp only [Slots.isFull] at hfull; exact Option.isSome_iff_exists.mp hfull
  have hpv : p.ExtOk shape.slotInfo := VS.place p H.vs fun i h => by
    simp only [Exp.VSafe, Bool.and_eq_true] at h; exact Place.VSafe_isVarAt h.1.1
  have hns : (shape.locations.getD p.root default).isSlot = false := H.sl.ns_of_addr (by simp [Exp.noAddr])
  obtain ⟨f₂, hr₂, hb₂, ha₂, _⟩ := placeAddr_runs (run := run) p hc H.bpOk H.envRel
    H.sl.rel H.lay hnhp.1 H.lawful.1 H.inSpan H.noWrap hab hsep
  obtain ⟨f₃, hr₃, hb₃, ha₃, _⟩ := elemAddr_runs (run := run) i t.size _
    (hb₂.trans H.bpOk) ha₂ H.envRel (H.sl.rel.keep hr₂.keep) H.lay
    (i.noHole fun i' H' h' => (H.hole i' H' h').1) H.inSpan H.noWrap hab hsep
  rw [hjj] at ha₃
  have hg := place_get p hc H.lawful.1 hok H.envRel H.lay hnhp.2 hpv hns
  have hsz : (Ty.slots t n').size = n' * t.size := rfl
  -- the slots lie in one live block, apart from the binder's memory at the watermark
  have hpc := place_cov p hc H.lawful.1 hok H.envRel H.lay hpv hab
  have hpU := hpc.le hsep
  have hfree := place_free p hc H.lawful.1 hok H.envRel H.lay hpv hab (Nat.le_refl _)
    (len := t.size) (by omega)
  rw [hsz] at hpc hpU hfree
  obtain ⟨hj, hxr⟩ := slots_cell_repr (τ := t) (p.get env) hx hg
  have hjb : j * t.size + t.size ≤ n' * t.size := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have henvC := place_set p hc H.lawful.1 hok H.envRel H.lay H.restr.1 H.base (by omega) hab hpv hns h _
    (fun _ _ _ _ => rfl)
    (slots_clear_repr (τ := t) _ j _ hg)
  have hval : ((Slots.cell (p.get env) j).getD default : t.carrier) = x := by rw [hx]; rfl
  have hfe₃ := (H.sl.rel.keep fun x hx => (hr₃.keep x hx).trans (hr₂.keep x hx)).place_set p hns
    (Slots.setCell (p.get env) j none)
  have hf₃ : f₃ BP = UInt64.ofNat shape.frameBase := hb₃.trans (hb₂.trans H.bpOk)
  have hdn := H.dn
  -- the cell: loaded into the binder's frame slot, or copied to the binder's memory at `shape.frameBytes`
  have hrest : MSimAt run bl ⟨if k.slotBind then
        .seq (ldSlots (scalarWidth t.size) (FR + slotsIn shape.locations) (.slot RA) 0 t.slotN)
          (lowerM k tm.up ⟨.slot shape.frameBytes (FR + slotsIn shape.locations) t.slotN :: shape.locations, shape.frameBytes + t.size, d⟩ cs.targets)
      else .seq (copyB (.slot RA) 0 (.slot BP) shape.frameBytes t.size) (lowerM k tm.up ⟨.own shape.frameBytes :: shape.locations, shape.frameBytes + t.size, d⟩ cs.targets),
      kk, f₃, h, w, c + (Tick.mem (p.depth + 1) (width t)).cost run.costModel, Blocks.any⟩ kk (TQ tm shape.frameBase d shape.locations shape.slotInfo u)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable)
      (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons ((Slots.cell (p.get env) j).getD default)
        (p.set env (Slots.setCell (p.get env) j none))) w) (SProt shape.locations shape.writable) := by
    split
    · rename_i hsb
      obtain ⟨f', hld, -, hlo, hword⟩ := load_words (run := run)
        (K := FR + slotsIn shape.locations) (o := 0) (Ty.slotTy_of_bind hsb) ha₃ (by decide)
        (Nat.le_add_right _ _) (by simpa using hxr)
        (by rw [Nat.add_zero]; exact hpc.mono (by omega) (by omega))
        (by rw [Nat.add_zero]; show _ ≤ 2 ^ 64; omega)
      exact slot_step k ih H A _ hld hlo hsb (by rw [hval]; exact hword) (Nat.le_refl _)
        (by omega) hf₃ henvC hfe₃ hsk
    · obtain ⟨f₄, hf₄, hr₄⟩ := copyB_runs (run := run) (.slot RA) (.slot BP)
        (by decide) (by decide) t.size 0 shape.frameBytes ((placeA p shape.slotInfo env) + j * t.size) shape.frameBase f₃ h ha₃ hf₃
        (by show _ ≤ 2 ^ 64; omega) (by omega) (by omega)
        (by rw [Nat.add_zero]; exact hpc.mono (by omega) (by omega))
        ((H.cov (m := shape.frameBytes + t.size) (by omega)).1.mono (by omega) (by omega))
      simp only [Nat.add_zero] at hr₄
      have hv : Data.reprBytes ((Slots.cell (p.get env) j).getD default)
          (rd (wr h (shape.frameBase + shape.frameBytes) (rd h ((placeA p shape.slotInfo env) + j * t.size) t.size)) (shape.frameBase + shape.frameBytes) t.size) := by
        have := rd_wr h (shape.frameBase + shape.frameBytes) (rd h ((placeA p shape.slotInfo env) + j * t.size) t.size) (by simp; omega)
        rw [rd_length] at this; rw [this, hval]; exact hxr
      exact MSimAt.runs H.notHalted hr₄ (hf₄ BP (by decide))
        (fun y hy hlv => wr_out (by simp; omega) (hlv.lt64 hsep)
          (by unfold Prot at hy; simp; omega))
        (.unpush (Nat.le_refl _) (by omega) (ih.app (H.push A _ (Nat.le_refl _) (by omega)
          ((hf₄ BP (by decide)).trans hf₃)
          (henvC.above H.layout fun y hl hy => wr_out (by simp; omega) (hl.lt64 hsep) (by simp; omega))
          (hfe₃.keep hr₄.keep) hv hsk H.notHalted) kk _))
  refine (MSimAt.tick (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u) (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable) H.notHalted
    (MSimAt.runs H.notHalted hr₂ hb₂ (fun _ _ _ => rfl) (MSimAt.runs H.notHalted hr₃ hb₃ (fun _ _ _ => rfl)
      hrest))).of_eq ?_ ?_ ?_ <;>
    simp [Exp.exec, Tick.cost, hjj, Tl.hb_up]

end

end Millipede.Flat
