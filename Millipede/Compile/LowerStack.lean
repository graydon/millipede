module

public import Millipede.Compile.LinearizeProof
public import Millipede.Compile.LowerFacts
public import Millipede.Compile.OwnData
public import Millipede.Compile.LowerSig
public import Millipede.Core.StackSig

@[expose] public section

/-!
# The stack bound of the pipeline

`lower` keeps every Core value in its activation's own stack block, except small values that are
never addressed, which it keeps in frame slots. Each activation, the main code or a call, has the
`Flat.FR = 16` scratch slots, and above them `Exp.slotNeed` slots for its slot-resident binders.
Core's stack measure with own data charges every activation `frameWords w = scratchWords + w`
slots, with `FR = scratchWords`, and each callee's block rounded up to words, and a term needs no
more slots or block bytes than Core charges. The static Lin stack bound of a lowered program is
therefore within `Program.stackOwn`, for every frame model `frameModel`. The main theorems are the
following:

* `lowerM_callBytes`: the Flat call measure of `lowerM e` is at most
  `e.ownStackBytesSig frameModel stacks`, because each callee's frame and block are within Core's
  charge (`callFrame_data_le`, `callRefFrame_data_le`, `callOpsR_length`), and a call by signature
  pushes only its target's frame (`callSigCode_cb`), which the stack that `stacks` declares for the
  callee covers (`StackCovers`);
* `linearize_stackOwn`: `(linearize (lowerProg p) p.mainData).stackBytes frameModel ≤
  p.stackOwn frameModel`;
* `lower_linearize_stackOwn`: the same for `lower`'s output, which is what `compile` links,
  so no stack check runs on the program.

The module also proves that lowered code stays within its frame slots, by the decidable
`Lin.withinB`, so that its linearization is well formed (`lowerM_within`); a call by signature does
when its target's convention fits its types (`TargetsFit`, `within_callSig`). The stack measure is described in
doc/design/resources.md.
-/

namespace Millipede.Flat

open Lin (Stmt.callBytes)

variable (frameModel : FrameModel) {fnSigs : List FSig}

/-! ## Straight-line helpers make no calls -/

@[simp] theorem copyB_cb (sb : Operand) (so : Nat) (db : Operand) (d len : Nat) :
    Stmt.callBytes frameModel (copyB sb so db d len) = 0 := by
  induction so, d, len using copyB.induct <;>
    simp_all [copyB.eq_2, copyB.eq_3, copyB, Stmt.callBytes]

@[simp] theorem writeB1_cb (db : Operand) (d : Nat) (bs : List UInt8) :
    Stmt.callBytes frameModel (writeB1 db d bs) = 0 := by
  induction bs generalizing d <;> simp_all [writeB1, Stmt.callBytes]

@[simp] theorem writeB_cb (db : Operand) (d : Nat) (bs : List UInt8) :
    Stmt.callBytes frameModel (writeB db d bs) = 0 := by
  induction d, bs using writeB.induct <;> simp_all [writeB, Stmt.callBytes]

@[simp] theorem varAddr_cb (l : Loc) (x : Nat) : Stmt.callBytes frameModel (varAddr l x) = 0 := by
  cases l <;> rfl

@[simp] theorem cntTest_cb (lc : Loc) (a N : Nat) : Stmt.callBytes frameModel (cntTest lc a N) = 0 := by
  cases lc <;> rfl

@[simp] theorem cntEnter_cb (lc : Loc) (a : Nat) : Stmt.callBytes frameModel (cntEnter lc a) = 0 := by
  cases lc <;> rfl

@[simp] theorem cntNext_cb (lc : Loc) (a : Nat) : Stmt.callBytes frameModel (cntNext lc a) = 0 := by
  cases lc <;> rfl

@[simp] theorem cntInit_cb (lc : Loc) (a : Nat) : Stmt.callBytes frameModel (cntInit lc a) = 0 := by
  cases lc <;> rfl

@[simp] theorem ldSlots_cb (w : Width) (k : Nat) (b : Operand) (o n : Nat) :
    Stmt.callBytes frameModel (ldSlots w k b o n) = 0 := by
  induction n generalizing k o <;> simp_all [ldSlots, Stmt.callBytes]

@[simp] theorem stSlots_cb (w : Width) (b : Operand) (o k n : Nat) :
    Stmt.callBytes frameModel (stSlots w b o k n) = 0 := by
  induction n generalizing k o <;> simp_all [stSlots, Stmt.callBytes]

@[simp] theorem movSlots_cb (k k' n : Nat) : Stmt.callBytes frameModel (movSlots k k' n) = 0 := by
  induction n generalizing k k' <;> simp_all [movSlots, Stmt.callBytes]

@[simp] theorem immSlots_cb (k : Nat) (vs : List UInt64) : Stmt.callBytes frameModel (immSlots k vs) = 0 := by
  induction vs generalizing k <;> simp_all [immSlots, Stmt.callBytes]

@[simp] theorem accNext_cb (la lb : Loc) (sz : Nat) : Stmt.callBytes frameModel (accNext la lb sz) = 0 := by
  cases la <;> cases lb <;> simp [accNext]

@[simp] theorem flagLoad_cb (tmc : Tl) (a : Nat) : Stmt.callBytes frameModel (flagLoad tmc a) = 0 := by
  cases tmc <;> rfl

@[simp] theorem atomTo_cb {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (d : Nat) :
    Stmt.callBytes frameModel (atomTo a locs d) = 0 := by
  cases a <;> simp only [atomTo] <;> try split
  all_goals simp [Stmt.callBytes]

@[simp] theorem atomWord_cb {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (x : Nat) :
    Stmt.callBytes frameModel (atomWord a locs x) = 0 := by
  cases a <;> simp only [atomWord] <;> try split
  all_goals simp [Stmt.callBytes]

@[simp] theorem atomSlots_cb {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (x cnt : Nat) :
    Stmt.callBytes frameModel (atomSlots a locs x cnt) = 0 := by
  cases a <;> simp only [atomSlots] <;> try split
  all_goals simp [Stmt.callBytes]

@[simp] theorem atomSlotsS_cb {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (x cnt : Nat) :
    Stmt.callBytes frameModel (atomSlotsS a locs x cnt) = 0 := by
  unfold atomSlotsS; split
  · split <;> simp [Stmt.callBytes]
  · simp

@[simp] theorem argsSlots_cb {varTypes : List Ty} (locs : List Loc) (x n : Nat) : ∀ {ps : List Ty}
    (args : Args varTypes ps) (oss : List (List Nat)), Stmt.callBytes frameModel (argsSlots locs x n args oss) = 0
  | _, .nil, _ => by cases ‹List (List Nat)› <;> rfl
  | _, .cons _ _, [] => rfl
  | _, .cons _ as, _ :: oss => by
    simp only [argsSlots, Stmt.callBytes, argsSlots_cb locs x n as oss]; split <;> simp [Stmt.callBytes]

@[simp] theorem ctorCode_cb {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat)
    (locs : List Loc) (k n : Nat) : Stmt.callBytes frameModel (ctorCode args plan locs k n) = 0 := by
  unfold ctorCode ctorSlots; split <;> (try split) <;> simp [Stmt.callBytes]

@[simp] theorem resultCode_cb {varTypes : List Ty} {p : Ty} (ε α : Ty) (a : Atom varTypes p) (tag : Nat)
    (tm : Tl) (locs : List Loc) (d : Nat) : Stmt.callBytes frameModel (resultCode ε α a tag tm locs d) = 0 := by
  unfold resultCode; split <;> try split
  all_goals simp [Stmt.callBytes]

@[simp] theorem accInit_cb {varTypes : List Ty} {s : Ty} (la : Loc) (init : Atom varTypes s) (locs : List Loc) :
    Stmt.callBytes frameModel (accInit la init locs) = 0 := by
  cases la <;> simp [accInit]

@[simp] theorem elemAddr_cb {varTypes : List Ty} (i : Atom varTypes .usize) (locs : List Loc) (size : Nat) :
    Stmt.callBytes frameModel (elemAddr i locs size) = 0 := by
  simp [elemAddr, Stmt.callBytes]

@[simp] theorem placeAddr_cb {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) :
    Stmt.callBytes frameModel (placeAddr p locs) = 0 := by
  induction p <;> simp_all [placeAddr, pairAddrCode, Stmt.callBytes]

@[simp] theorem placeAddrD_cb {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) :
    Stmt.callBytes frameModel (placeAddrD p locs).1 = 0 := by
  induction p <;> simp_all [placeAddrD, Stmt.callBytes]

@[simp] theorem refStore_cb (n : Nat) : Stmt.callBytes frameModel (refStore n) = 0 := by
  simp [refStore, Stmt.callBytes]

@[simp] theorem borrowSet_cb {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (n : Nat) :
    Stmt.callBytes frameModel (borrowSet p locs n) = 0 := by
  unfold borrowSet; split <;> simp [Stmt.callBytes]

@[simp] theorem placeRead_cb {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (d : Nat) :
    Stmt.callBytes frameModel (placeRead p locs d) = 0 := by
  cases p <;> simp [placeRead, Stmt.callBytes]

@[simp] theorem placeWrite_cb {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (d : Nat) :
    Stmt.callBytes frameModel (placeWrite p locs d) = 0 := by
  cases p <;> simp [placeWrite, Stmt.callBytes]

@[simp] theorem assignW_cb {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (a : Atom varTypes t) (locs : List Loc)
    (n : Nat) : Stmt.callBytes frameModel (assignW p a locs n) = 0 := by
  unfold assignW; split <;> (try split) <;> simp [Stmt.callBytes]

theorem placeCheck_cb {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) :
    ∀ c, placeCheck p locs = some c → Stmt.callBytes frameModel c = 0 := by
  induction p <;> intro c hc <;> simp only [placeCheck] at hc
  all_goals first
    | (simp only [Option.some.injEq] at hc; subst hc; rfl)
    | cases hc
    | (split at hc
       · obtain ⟨c', h', rfl⟩ := Option.map_eq_some_iff.mp hc
         simp_all [Stmt.callBytes]
       · cases hc)
    | simp_all

@[simp] theorem guardCode_cb {varTypes : List Ty} (g : Guard varTypes) (locs : List Loc) (d : Nat) :
    Stmt.callBytes frameModel (guardCode g locs d) = 0 := by
  cases g with
  | valid p _ =>
    cases h : placeCheck p locs with
    | none => simp [guardCode, h, Stmt.callBytes]
    | some c => simp [guardCode, h, Stmt.callBytes, placeCheck_cb frameModel p locs c h]

@[simp] theorem primLoad_cb {varTypes : List Ty} {ps : List Ty} (args : Args varTypes ps) (locs : List Loc) :
    Stmt.callBytes frameModel (primLoad args locs) = 0 := by
  rcases args with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp [primLoad, Stmt.callBytes]

@[simp] theorem scrutPre_cb {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (n : Nat) :
    Stmt.callBytes frameModel (scrutPre a locs n) = 0 := by
  cases a <;> simp only [scrutPre] <;> try split
  all_goals simp [Stmt.callBytes]

@[simp] theorem restCode_cb (tag ls po n' po' m : Nat) :
    Stmt.callBytes frameModel (restCode tag ls po n' po' m) = 0 := by
  simp [restCode, Stmt.callBytes]

@[simp] theorem extArgs_cb {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) (locs : List Loc)
    (x : Nat) : Stmt.callBytes frameModel (extArgs args locs x).code = 0 := by
  induction args generalizing x
  case bufIn b _ ih => cases b <;> simp_all [extArgs, extArgs.sliceArg, Stmt.callBytes]
  all_goals simp_all [extArgs, extArgs.sliceArg, Stmt.callBytes]

@[simp] theorem argsTo_cb {varTypes : List Ty} {ps : List Ty} (args : Args varTypes ps) (oss : List (List Nat))
    (locs : List Loc) (d : Nat) : Stmt.callBytes frameModel (argsTo args oss locs d) = 0 := by
  induction args generalizing oss with
  | nil => rfl
  | cons a _ ih =>
    cases oss with
    | nil => simp [argsTo, ih]
    | cons os oss =>
      have : ∀ os : List Nat, Stmt.callBytes frameModel
          (os.foldr (fun o c => .seq (atomTo a locs (d + o)) c) .skip) = 0 := by
        intro os; induction os <;> simp_all [Stmt.callBytes]
      simp [argsTo, Stmt.callBytes, this, ih]

@[simp] theorem argsPass_cb {varTypes : List Ty} {ps : List Ty} (wp : Nat → Bool) (args : Args varTypes ps)
    (locs : List Loc) (d j : Nat) : Stmt.callBytes frameModel (argsPass wp args locs d j) = 0 := by
  induction args generalizing d j <;> simp only [argsPass, Stmt.callBytes] <;> try split
  all_goals simp_all [Stmt.callBytes]

@[simp] theorem shiftDown_cb : ∀ (k n : Nat), Stmt.callBytes frameModel (shiftDown k n) = 0
  | _, 0 => rfl
  | k, n + 1 => by simp [shiftDown, Stmt.callBytes, shiftDown_cb (k + 1) n]

@[simp] theorem rargsCopy_cb {varTypes : List Ty} {ps os : List Ty} (wp : Nat → Bool) (args : RArgs varTypes ps os)
    (locs : List Loc)
    (d j : Nat) : Stmt.callBytes frameModel (rargsCopy wp args locs d j) = 0 := by
  induction args generalizing d j <;> simp only [rargsCopy, Stmt.callBytes] <;> try split
  all_goals simp_all [Stmt.callBytes]

@[simp] theorem rargsWords_cb {varTypes : List Ty} {ps os : List Ty} (wp : Nat → Bool) (args : RArgs varTypes ps os)
    (locs : List Loc) (d j : Nat) :
    Stmt.callBytes frameModel (rargsWords wp args locs d j) = 0 := by
  induction args generalizing d j <;> simp only [rargsWords, Stmt.callBytes] <;> try split
  all_goals simp_all [Stmt.callBytes, refWord]

@[simp] theorem rargsPass_cb {varTypes : List Ty} {ps os : List Ty} (wp : Nat → Bool) (args : RArgs varTypes ps os)
    (locs : List Loc)
    (d : Nat) : Stmt.callBytes frameModel (rargsPass wp args locs d) = 0 := by
  simp [rargsPass, Stmt.callBytes]

/-! ## Terms -/

/-- The frame slots of a slot-resident type are those that Core charges its binder. -/
theorem slotN_le_slotW {t : Ty} (h : t.slotTy = true) : t.slotN ≤ t.slotW := by
  have : t.slotN ≤ 4 := Ty.slotN_le h
  rcases Ty.slotTy_cases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    unfold Ty.slotW slotCap <;> unfold Ty.slotN at * <;> split <;> omega

/-- A slot-resident binder's slots are within those that Core charges it. -/
theorem slotBind_slotW {varTypes : List Ty} {s t : Ty} {e : Exp fnSigs (s :: varTypes) t} :
    (if e.slotBind then e.slotNeed + s.slotN else e.slotNeed) ≤ s.slotW + e.slotNeed := by
  split
  · rename_i h
    have := slotN_le_slotW (t := s) (by simp only [Exp.slotBind, Bool.and_eq_true] at h; exact h.1.1)
    omega
  · omega

/-- A term's slot-resident binders need no more frame slots than its slot words. -/
theorem _root_.Millipede.Exp.slotNeed_le_slotWords {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    e.slotNeed ≤ e.slotWords := by
  induction e
  case let_ s _ e₁ e₂ ih₁ ih₂ =>
    have := slotBind_slotW (e := e₂)
    simp only [Exp.slotNeed, Exp.slotWords]
    split <;> simp_all <;> omega
  case loop s _ _ _ _ c body k ihc ihb ihk =>
    have hbA : Exp.bodyW c body k = true → Exp.accSlot c body k = true := fun h => by
      simp only [Exp.bodyW, Bool.and_eq_true] at h; exact h.1.1.1.1
    have hsw : Exp.accSlot c body k = true → s.slotN ≤ s.slotW := fun hA =>
      slotN_le_slotW (by simp only [Exp.accSlot, Bool.and_eq_true] at hA; exact hA.1.1.1)
    simp only [Exp.slotNeed, Exp.slotWords]
    cases hA : Exp.accSlot c body k <;> cases hB : Exp.bodyW c body k <;>
      cases Exp.cntSlot c body <;> cases c.Conf (.word FR) <;> simp_all <;> omega
  case match_ ε α _ _ eE eO ihE ihO =>
    have := slotBind_slotW (e := eE); have := slotBind_slotW (e := eO)
    simp only [Exp.slotNeed, Exp.slotWords]; omega
  case case t p q _ _ _ eP eQ ihP ihQ =>
    have := slotBind_slotW (e := eP); have := slotBind_slotW (e := eQ)
    simp only [Exp.slotNeed, Exp.slotWords] at *; omega
  case take t _ _ _ _ _ k ih =>
    have := slotBind_slotW (e := k)
    simp only [Exp.slotNeed, Exp.slotWords] at *; omega
  case extMut u sig _ k ih =>
    simp only [Exp.slotNeed, Exp.slotWords]; split <;> omega
  all_goals try exact nomatch ‹FMem _ []›
  all_goals simp only [Exp.slotNeed, Exp.slotWords]; omega

/-- A callee's parameters take at most the slots that Core charges them: each is one word in a
frame slot, and Core charges every parameter at least one. -/
theorem paramSlotW_ge_length : ∀ ps : List Ty, ps.length ≤ paramSlotW ps
  | [] => Nat.le_refl _
  | t :: ts => by
    have := paramSlotW_ge_length ts
    simp only [List.length_cons, paramSlotW_cons, Ty.paramW]; omega

theorem wordParams_le {ps : List Ty} {t : Ty} (body : Exp fnSigs ps t) :
    slotsIn (paramLocs body.wordParam ps 0 0) ≤ paramSlotW ps := by
  rw [slotsIn_paramLocs]; exact paramSlotW_ge_length ps

/-- A parameter that a callee receives as a word is a one-word scalar, of at most 8 bytes. -/
theorem wordParam_size {ps : List Ty} {t : Ty} (body : Exp fnSigs ps t) {i : Nat}
    (h : body.wordParam i = true) : (ps.getD i .unit).size ≤ 8 := by
  simp only [Exp.wordParam, Bool.and_eq_true] at h
  rcases Ty.wordTy_size h.1.2 with h' | h' <;> omega

/-- A plain callee's saved parameter words take at most 8 bytes per parameter, when every
parameter that `wp` keeps by value is at most a word. -/
theorem ptrFrame_le (wp : Nat → Bool) :
    ∀ (ps : List Ty) (j : Nat), (∀ i, wp (j + i) = true → (ps.getD i .unit).size ≤ 8) →
      ptrFrame wp ps j ≤ 8 * ps.length
  | [], _, _ => by simp [ptrFrame]
  | t :: ts, j, hw => by
    have := ptrFrame_le wp ts (j + 1) (fun i h => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))
    have h0 := hw 0
    simp only [ptrFrame, Nat.add_zero, List.getD_cons_zero, List.length_cons] at h0 ⊢
    split <;> simp_all <;> omega

/-- A plain callee's block, its saved parameter words, the saved result pointer, its result and
its body's own data, is within the block that Core charges it. -/
theorem callFrame_data_le {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) :
    (callFrame body).data ≤ 8 * ps.length + 8 + r.size + body.ownData := by
  have := ptrFrame_le body.wordParam ps 0 (fun i h => wordParam_size body (by simpa using h))
  dsimp only; split <;> omega

/-- A reference callee's block is within the block that Core charges it. -/
theorem callRefFrame_data_le {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) :
    (callRefFrame body args).data ≤ args.ptrBytes + 8 + r.size + body.ownData := by
  have := args.frame_le_ptrBytes body.wordParam 0
    (fun i h => wordParam_size body (by simpa using h))
  dsimp only; split <;> omega

theorem paramWords_true_len : ∀ (ps : List Ty) (j : Nat),
    (paramWords (fun _ => true) ps j).length = ps.length
  | [], _ => rfl
  | _ :: ts, j => by simp [paramWords, paramWords_true_len ts (j + 1)]

/-- A reference call passes at most `FR` fixed words, the result pointer and one word per
parameter. -/
theorem callOpsR_length (r : Ty) (ps : List Ty) : (callOpsR r ps).length ≤ FR + 1 + ps.length := by
  have := paramWords_true_len ps 0
  simp only [callOpsR, List.length_append, List.length_replicate] at this ⊢
  split <;> simp only [List.length_singleton, List.length_nil] <;> omega

/-- A callee's frame, `FR` scratch slots, its word parameters and then its slot-resident binders, is
within the slots that Core charges its activation. -/
theorem callee_frame_le' {ps : List Ty} {t : Ty} (body : Exp fnSigs ps t) :
    frameModel.frame (FR + slotsIn (paramLocs body.wordParam ps 0 0) + body.slotNeed) ≤
      frameModel.frame (frameWords (calleeWords body)) :=
  frameModel.mono (by
    have := body.slotNeed_le_slotWords; have := wordParams_le body
    have := ctxSlotW_le_paramSlotW ps
    simp only [calleeWords, frameWords, FR, scratchWords]; omega)

/-- A reference call's word parameters take at most the slots that Core charges its parameters. -/
theorem slotsIn_rlocs_le {varTypes : List Ty} (wp wq : Nat → Bool) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (o j k : Nat),
      slotsIn (slotW wp (as.locs wq o j) k) ≤ paramSlotW ps
  | _, _, .nil, _, _, _ => by simp [RArgs.locs, slotW, slotsIn]
  | _, _, .own (t := t) _ as, o, j, k => by
    have ih := slotsIn_rlocs_le wp wq as (o + if wq j then t.size else 8) (j + 1) (k + 1)
    simp only [RArgs.locs, slotW, slotsIn_cons, paramSlotW_cons, Ty.paramW]
    split
    · simp only [Loc.nw_toW]; omega
    · have : (if wq j = true then Loc.own o else Loc.ref o).nw = 0 := by split <;> rfl
      omega
  | _, _, .shr (t := t) _ as, o, j, k | _, _, .mut (t := t) _ as, o, j, k => by
    have ih := slotsIn_rlocs_le wp wq as (o + 8) (j + 1) (k + 1)
    simp only [RArgs.locs, slotW, slotsIn_cons, paramSlotW_cons, Ty.paramW]
    split
    · simp only [Loc.nw_toW]; omega
    · simp only [Loc.nw_ref]; omega

theorem rlocs_le {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : slotsIn (rlocs body args) ≤ paramSlotW ps :=
  slotsIn_rlocs_le _ _ args 0 0 0

/-- A reference call's callee frame, `FR` scratch slots, its word parameters and then its
slot-resident binders, is within the slots that Core charges its activation. -/
theorem callee_frame_le_r {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) :
    frameModel.frame (FR + slotsIn (rlocs body args) + body.slotNeed) ≤
      frameModel.frame (frameWords (calleeWords body)) :=
  frameModel.mono (by
    have := body.slotNeed_le_slotWords; have := rlocs_le body args
    simp only [calleeWords, frameWords, FR, scratchWords]; omega)

/-- A callee whose body returns words in tail mode `word` declares its result's slots, and stays
within the slots that Core charges, which include its result's slots. -/
theorem callee_frame_le_word {ps : List Ty} {t : Ty} (body : Exp fnSigs ps t) {k : Nat}
    (hw : body.Conf (.word k) = true) :
    frameModel.frame (FR + slotsIn (paramLocs body.wordParam ps 0 0) + max t.slotN body.slotNeed) ≤
      frameModel.frame (frameWords (calleeWords body)) :=
  frameModel.mono (by
    have := body.slotNeed_le_slotWords; have := wordParams_le body
    have := slotN_le_slotW (body.slotTy_of_word hw); have := ctxSlotW_le_paramSlotW ps
    simp only [calleeWords, frameWords, FR, scratchWords]; omega)

/-- A callee that returns its result through a hidden pointer declares one slot more than its
parameters for the pointer's arrival, or its binders' slots if more, within Core's charge. -/
theorem callee_frame_le_sret {ps : List Ty} {t : Ty} (body : Exp fnSigs ps t) :
    frameModel.frame (FR + slotsIn (paramLocs body.wordParam ps 0 0) + max 1 body.slotNeed) ≤
      frameModel.frame (frameWords (calleeWords body)) :=
  frameModel.mono (by
    have := body.slotNeed_le_slotWords; have := wordParams_le body
    simp only [calleeWords, frameWords, FR, scratchWords]; omega)

/-- The loop code of a large constructor makes no call. -/
theorem mkCode?_callBytes {varTypes ps : List Ty} {t : Ty} {c : Ctor ps t} {args : Args varTypes ps}
    {locs : List Loc} {d W : Nat} {code : Stmt} (h : mkCode? c args locs d W = some code) :
    Stmt.callBytes frameModel code = 0 := by
  unfold mkCode? at h
  split at h
  · rename_i hfc
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨k, w, P, T, rfl, -⟩ := fillCode?_spec hfc
    simp [Stmt.callBytes]
  · unfold copyCode? at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          simp [Stmt.callBytes]
        · simp at h
      · simp at h
    · simp at h

/-- The declared stack of each member of the callee signatures covers the frame that a call of
the member's target pushes. This is proof-only evidence. -/
def StackCovers (stacks : StackEnv fnSigs) (targets : List CallTarget) : Prop :=
  ∀ {s : FSig} (m : FMem s fnSigs),
    frameModel.frame (sigFrame (targets.getD m.idx default).conv s.params s.ret) ≤ stacks.get m

/-- A pair takes at least the bytes of its first component. -/
theorem _root_.Millipede.Ty.size_le_pair (r o : Ty) : r.size ≤ (Ty.pair r o).size := by
  simp only [Ty.size, Data.shape, Shape.size, Shape.prodEnd, Fields.shapes, List.map_cons,
    List.map_nil, Field.shape]
  have := le_alignUp 0 (Data.shape r.carrier).align (Shape.align_pos _)
  have := le_alignUp (alignUp 0 (Data.shape r.carrier).align + (Data.shape r.carrier).size)
    (Data.shape o.carrier).align (Shape.align_pos _)
  have := le_alignUp (alignUp (alignUp 0 (Data.shape r.carrier).align + (Data.shape r.carrier).size)
    (Data.shape o.carrier).align + (Data.shape o.carrier).size)
    (Shape.alignMax [Data.shape r.carrier, Data.shape o.carrier]) (Shape.alignMax_pos _)
  omega

/-- The frame of a call by signature with result `r` is within the frame with a result that pairs
`r` with more, such as a call with reference arguments' Core result. -/
theorem sigFrame_le_pair (c : SigConv) (ps : List Ty) (r o : Ty) :
    sigFrame c ps r ≤ sigFrame c ps (.pair r o) := by
  have := Ty.size_le_pair r o
  simp only [sigFrame, Ty.slotN]; omega

/-- Over no signatures, every stack environment covers every target. -/
theorem StackCovers.nil (targets : List CallTarget) : StackCovers frameModel .nil targets :=
  fun m => nomatch m

/-- The Flat call measure of a call by signature is the frame that it pushes, since its callee's
body is empty. -/
@[simp] theorem callSigCode_cb (tg : CallTarget) {varTypes ps : List Ty} (r : Ty)
    (args : Args varTypes ps) (tm : Tl) (pos : CodePos) :
    Stmt.callBytes frameModel (callSigCode tg r args tm pos) = frameModel.frame (sigFrame tg.conv ps r) := by
  simp only [callSigCode]
  split <;> cases tm <;> simp [Stmt.callBytes]

/-- The Flat call measure of lowered code is within Core's stack measure with own data, when each
call by signature counts the stack that `stacks` declares for its callee and that declaration covers
the frame the call pushes. Every lowered call by body declares the scratch frame `FR`, its argument
words and its body's slot-resident binders, and a block of its saved parameters, result and own
data, which `Exp.ownStackBytesSig` charges at least. -/
theorem lowerM_callBytes {stacks : StackEnv fnSigs} {targets : List CallTarget}
    (hcov : StackCovers frameModel stacks targets) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (tm : Tl) (locs : List Loc) (n d : Nat),
      Stmt.callBytes frameModel (lowerM (targets := targets) e tm ⟨locs, n, d⟩) ≤
        e.ownStackBytesSig frameModel stacks := by
  induction e <;> intro tm locs n d
  case call ps r req m args =>
    -- the call pushes its target's frame, which the callee's declared stack covers
    simpa [lowerM, Exp.ownStackBytesSig] using hcov m
  case callRef ps os r u req m args k ihk =>
    -- the call pushes its target's frame, which the callee's declared stack covers, and the
    -- continuation runs in the caller's frame
    have := Nat.le_trans (frameModel.mono (sigFrame_le_pair (targets.getD m.idx default).conv ps r
      (.tup os))) (hcov m)
    have := ihk tm.up (.own (n + args.temps (targets.getD m.idx default).conv.wordParam 0) :: locs)
      (n + args.temps (targets.getD m.idx default).conv.wordParam 0 + r.size) d
    simp only [lowerM, Exp.ownStackBytesSig]
    split <;> simp only [Stmt.callBytes, rargsPass_cb, stSlots_cb] <;> omega
  case callB ps r _ body _ ih =>
    -- the callee's frame is within Core's charge on both return paths
    have := callee_frame_le_sret frameModel body
    have := callFrame_data_le body
    have := ih .none (callFrame body).paramLocs ((callFrame body).paramBytes + r.size)
      (callFrame body).paramBytes
    have := ih (.word (callFrame body).firstFree) (callFrame body).paramLocs
      ((callFrame body).paramBytes + r.size) (callFrame body).paramBytes
    simp only [lowerM, Exp.ownStackBytesSig]; split
    · rename_i hw
      have := callee_frame_le_word frameModel body (k := FR) (by
        simp only [Exp.wordRet, Bool.and_eq_true] at hw; exact hw.1)
      simp only [hw, ↓reduceIte, slotsIn_paramLocs, Nat.add_zero] at *
      cases tm <;> simp [Stmt.callBytes] at * <;> omega
    · rename_i hw
      simp only [Bool.not_eq_true] at hw
      simp only [hw, Bool.false_eq_true, ↓reduceIte, slotsIn_paramLocs] at *
      cases tm <;> simp [Stmt.callBytes, sretBody, shiftDown_cb] at * <;> omega
  case let_ s _ e₁ e₂ ih₁ ih₂ =>
    have h1 := ih₁ .none locs (n + s.size) n
    have h1' := ih₁ (.word (FR + slotsIn locs)) locs (n + s.size) n
    simp only [lowerM, Exp.ownStackBytesSig]
    split
    · have h2 := ih₂ tm.up (.slot n (FR + slotsIn locs) s.slotN :: locs) (n + s.size) d
      split <;> simp only [Stmt.callBytes, ldSlots_cb] <;> omega
    · have := ih₂ tm.up (.own n :: locs) (n + s.size) d
      simp only [Stmt.callBytes]; omega
  case callRefB ps os r u _ _ body args k ihb ihk =>
    -- the callee's frame holds its argument words and its slots, and its block is within Core's
    -- charge; the continuation runs in the caller's frame
    have hfr : frameModel.frame (max (callOpsR r ps).length
        ((callRefFrame body args).firstFree + body.slotNeed)) ≤
          frameModel.frame (frameWords (calleeWords body)) := frameModel.mono (by
      have := callOpsR_length r ps; have := paramSlotW_ge_length ps
      have := body.slotNeed_le_slotWords; have := rlocs_le body args
      simp only [calleeWords, frameWords, FR, scratchWords] at *; omega)
    have h1 := callRefFrame_data_le body args
    have h2 := ihb (callTl r args) (callRefFrame body args).paramLocs
      ((callRefFrame body args).paramBytes + r.size) (callRefFrame body args).paramBytes
    have := ihk tm.up (.own (n + args.temps body.wordParam 0) :: locs)
      (n + args.temps body.wordParam 0 + r.size) d
    have := ihk tm.up (.own (n + args.temps body.wordParam 0) :: locs)
      (n + args.temps body.wordParam 0) d
    simp only [lowerM, Exp.ownStackBytesSig]
    cases hr : resPtr r <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2 hfr ⊢ <;>
      (try split) <;>
      simp only [Stmt.callBytes, sretBody, shiftDown_cb, copyB_cb, rargsPass_cb, ldSlots_cb,
        stSlots_cb] <;> omega
  case mk c args =>
    simp only [lowerM]
    split
    · rename_i hfc
      rw [mkCode?_callBytes frameModel hfc]; omega
    · (repeat' split) <;> simp [Stmt.callBytes]
  case borrowMut2 t u _ p body k ihb ihk =>
    have := ihb (borrowTl2 u t) (.ref (n + 8) :: .ref n :: locs) (n + 16 + u.size) (n + 16)
    have := ihk tm.up (.own (n + 16) :: locs) (n + 16 + u.size) d
    simp only [lowerM, Exp.ownStackBytesSig, Stmt.callBytes, placeAddr_cb, pairStore]; omega
  all_goals (try simp [lowerM, memArm, slotArm, restArm, Stmt.callBytes, Exp.ownStackBytesSig])
  all_goals first | grind | (repeat' split) <;> simp [Stmt.callBytes] <;> grind

/-- The Flat call measure of a lowered program is within the larger of `init`'s and `step`'s
callees' stack with own data. -/
theorem lowerProg_callBytes (p : Program) :
    Stmt.callBytes frameModel (lowerProg p).main ≤
      max (p.init.ownStackBytes frameModel) (p.step.ownStackBytes frameModel) := by
  have hc : StackCovers frameModel .nil [] := StackCovers.nil frameModel []
  have := lowerM_callBytes frameModel hc p.init .none [] p.State.size 0
  have := lowerM_callBytes frameModel hc p.step (.whole 0) [.own 0] p.State.size 0
  have := lowerM_callBytes frameModel hc p.step .none [.own 0] (p.State.size + p.State.size) p.State.size
  simp only [Exp.ownStackBytesSig_nil] at *
  simp only [lowerProg, stepCode, Stmt.callBytes]
  split <;> simp [Stmt.callBytes] <;> omega

end Millipede.Flat

namespace Millipede.Lin

/-- The stack bound of the pipeline, for every frame model `frameModel`: the static Lin stack bound
of a lowered program, linearized with `main`'s block of `p.mainData` bytes, is within the source
bound with own data, `Program.stackOwn`. The main activation and every call have the scratch frame
`Flat.FR` and their slot-resident binders' slots, which Core charges at least, and each callee's
block is within the block that Core charges it. -/
theorem linearize_stackOwn (frameModel : FrameModel) (p : Program) :
    (linearize (Flat.lowerProg p) p.mainData).stackBytes frameModel ≤ p.stackOwn frameModel := by
  rw [linearize_stackBytes]
  have h₁ := Flat.lowerProg_callBytes frameModel p
  have h₂ : frameModel.frame (Flat.lowerProg p).frame ≤
      frameModel.frame (frameWords (max p.init.slotWords p.step.slotWords)) := by
    have := p.init.slotNeed_le_slotWords; have := p.step.slotNeed_le_slotWords
    exact frameModel.mono (by simp only [Flat.lowerProg, frameWords, Flat.FR, scratchWords]; omega)
  simp only [Program.stackOwn]
  omega

/-- The pipeline up to Lin, which `compile` selects and links, has its stack bound within
`p.stackOwn frameModel`, when `main`'s block is `p.mainData` bytes. -/
theorem lower_linearize_stackOwn (frameModel : FrameModel) {p : Program} {fp : Flat.Prog}
    (hl : Flat.lower p = .ok fp) :
    (linearize fp p.mainData).stackBytes frameModel ≤ p.stackOwn frameModel := by
  unfold Flat.lower at hl
  split at hl
  · cases hl; exact linearize_stackOwn frameModel p
  · cases hl

end Millipede.Lin

/-! ## Frames: lowered code stays within its scratch frame -/

namespace Millipede.Flat

variable {fnSigs : List FSig} {targets : List CallTarget}

open Lin (withinB opsBelowB)

/-- The scratch registers lie in the frame. -/
theorem regs_lt_FR : BP < FR ∧ RA < FR ∧ RB < FR ∧ RT < FR ∧ RX < FR ∧ RY < FR ∧ RP < FR := by
  decide

/-- An extern argument's operands are slots below `m`. -/
def extArgBelow (m : Nat) : ExtArg → Bool
  | .word o => opsBelowB [o] m
  | .bytes _ => true
  | .mem a l => opsBelowB [a, l] m
  | .out _ => true
  | .outMem a l => opsBelowB [a, l] m
  | .wordOut a => opsBelowB [a] m

theorem copyB_within (x so y d len : Nat) (hx : x < FR) (hy : y < FR) :
    withinB (copyB (.slot x) so (.slot y) d len) FR = true := by
  induction so, d, len using copyB.induct <;>
    simp_all [copyB.eq_2, copyB.eq_3, copyB, withinB, opsBelowB, regs_lt_FR]

theorem writeB1_within (y d : Nat) (bs : List UInt8) (hy : y < FR) :
    withinB (writeB1 (.slot y) d bs) FR = true := by
  induction bs generalizing d <;> simp_all [writeB1, withinB, opsBelowB]

theorem writeB_within (y d : Nat) (bs : List UInt8) (hy : y < FR) :
    withinB (writeB (.slot y) d bs) FR = true := by
  induction d, bs using writeB.induct <;> simp_all [writeB, withinB, opsBelowB, writeB1_within]

theorem restCode_within (tag ls po n' po' m : Nat) :
    withinB (restCode tag ls po n' po' m) FR = true := by
  simp [restCode, withinB, opsBelowB, copyB_within, regs_lt_FR]

theorem opsBelowB_mono {ops : List Operand} {n n' : Nat} (h : opsBelowB ops n = true) (hn : n ≤ n') :
    opsBelowB ops n' = true :=
  List.all_eq_true.2 fun o ho => by
    have := List.all_eq_true.1 h o ho
    cases o <;> simp_all; omega

/-- A statement within `n` slots is within any larger frame. -/
theorem withinB_mono : ∀ {s : Stmt} {n n' : Nat}, withinB s n = true → n ≤ n' → withinB s n' = true
  | .skip, _, _, _, _ => rfl
  | .seq a b, _, _, h, hn => by
    simp only [withinB, Bool.and_eq_true] at h ⊢; exact ⟨withinB_mono h.1 hn, withinB_mono h.2 hn⟩
  | .mov _ _, _, _, h, hn | .load _ _ _ _, _, _, h, hn => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, opsBelowB_mono h.2 hn⟩
  | .bin _ _ _ _, _, _, h, hn => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, opsBelowB_mono h.2 hn⟩
  | .store _ _ _ _, _, _, h, hn => opsBelowB_mono h hn
  | .ite _ _ _, _, _, h, hn => by
    simp only [withinB, Bool.and_eq_true] at h ⊢
    exact ⟨⟨opsBelowB_mono h.1.1 hn, withinB_mono h.1.2 hn⟩, withinB_mono h.2 hn⟩
  | .while _ _ _, _, _, h, hn => by
    simp only [withinB, Bool.and_eq_true] at h ⊢
    exact ⟨⟨withinB_mono h.1.1 hn, opsBelowB_mono h.1.2 hn⟩, withinB_mono h.2 hn⟩
  | .call _ _ _ _ _ _ _, _, _, h, hn => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, opsBelowB_mono h.1.2 hn⟩, by omega⟩
  | .ext _ _ _ args _, _, _, h, hn => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨by omega, List.all_eq_true.2 fun a ha => ?_⟩
    have := List.all_eq_true.1 h.2 a ha
    cases a <;> simp_all [opsBelowB_mono _ hn] <;> exact opsBelowB_mono this hn
  | .tick _, _, _, _, _ => rfl
  | .block _, _, _, h, hn => by simp only [withinB, decide_eq_true_eq] at h ⊢; omega

theorem copyB_within' {m : Nat} (hm : FR ≤ m) (x so y d len : Nat) (hx : x < FR) (hy : y < FR) :
    withinB (copyB (.slot x) so (.slot y) d len) m = true :=
  withinB_mono (copyB_within x so y d len hx hy) hm

/-- `copyB_within'` with a source base slot anywhere below `m`. -/
theorem copyB_within_m {m : Nat} (hm : FR ≤ m) (x so y d len : Nat) (hx : x < m) (hy : y < FR) :
    withinB (copyB (.slot x) so (.slot y) d len) m = true := by
  have := regs_lt_FR
  induction so, d, len using copyB.induct <;>
    simp_all [copyB.eq_2, copyB.eq_3, copyB, withinB, opsBelowB] <;> omega

theorem writeB_within' {m : Nat} (hm : FR ≤ m) (y d : Nat) (bs : List UInt8) (hy : y < FR) :
    withinB (writeB (.slot y) d bs) m = true :=
  withinB_mono (writeB_within y d bs hy) hm

/-- The frame slots of a context's slot-resident variables are below `m`: each starts below `m`
and ends at most at `m`. -/
def SlotsBelow (locs : List Loc) (m : Nat) : Prop :=
  ∀ i k, (locs.getD i default).base? = some k → k < m ∧ k + (locs.getD i default).nw ≤ m

theorem SlotsBelow.cons {locs : List Loc} {m : Nat} {l : Loc} (h : SlotsBelow locs m)
    (hl : ∀ k, l.base? = some k → k < m ∧ k + l.nw ≤ m) : SlotsBelow (l :: locs) m
  | 0, k, hk => hl k (by simpa using hk)
  | i + 1, k, hk => by simpa using h i k (by simpa using hk)

theorem SlotsBelow.of_none {locs : List Loc} {m : Nat} (h : ∀ i, (locs.getD i default).base? = none) :
    SlotsBelow locs m := fun i k hk => by rw [h i] at hk; cases hk

/-- A slot-resident variable's slots are all below `m`. -/
theorem SlotsBelow.slots {locs : List Loc} {m : Nat} (h : SlotsBelow locs m) {i k n o : Nat}
    (hk : locs.getD i default = .slot o k n) : ∀ j, j < n → k + j < m := fun j hj => by
  have := h i k (by rw [hk]; rfl); rw [hk] at this; simp only [Loc.nw_slot] at this; omega

theorem varAddr_within {l : Loc} {m x : Nat} (hl : ∀ k, l.base? = some k → k < m) (hm : FR ≤ m)
    (hx : x < FR) : withinB (varAddr l x) m = true := by
  cases l <;> simp [varAddr, withinB, opsBelowB] at hl ⊢ <;> simp only [FR, BP] at * <;> omega

/-- A callee's parameters have their slots below `FR` plus its word parameters' slots. -/
theorem SlotsBelow.paramLocs (wp : Nat → Bool) (ps : List Ty) {m : Nat}
    (hm : FR + slotsIn (paramLocs wp ps 0 0) ≤ m) : SlotsBelow (paramLocs wp ps 0 0) m :=
  fun i k hk => by
    have := (SlotsOk.paramLocs wp ps 0 0).range i k hk
    have h1 := paramLocs_nw wp ps 0 0 i hk
    exact ⟨by omega, by omega⟩

theorem ldSlots_within (w : Width) (b : Nat) (o : Nat) {m : Nat} (hb : b < m) :
    ∀ (n k : Nat), (∀ j, j < n → k + j < m) → withinB (ldSlots w k (.slot b) o n) m = true
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have := h 0 (by omega)
    simp only [ldSlots, withinB, opsBelowB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
      List.all_nil, Bool.and_true]
    refine ⟨⟨by omega, by simpa using hb⟩, ldSlots_within w b (o + 8) hb n (k + 1) fun j hj => ?_⟩
    have := h (j + 1) (by omega); omega

theorem stSlots_within (w : Width) (b : Nat) (o : Nat) {m : Nat} (hb : b < m) :
    ∀ (n k : Nat), (∀ j, j < n → k + j < m) → withinB (stSlots w (.slot b) o k n) m = true
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have := h 0 (by omega)
    simp only [stSlots, withinB, opsBelowB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
      List.all_nil, Bool.and_true]
    refine ⟨⟨by simpa using hb, by simpa using this⟩, stSlots_within w b (o + 8) hb n (k + 1)
      fun j hj => ?_⟩
    have := h (j + 1) (by omega); omega

theorem movSlots_within {m : Nat} : ∀ (n k k' : Nat), (∀ j, j < n → k + j < m) →
    (∀ j, j < n → k' + j < m) → withinB (movSlots k k' n) m = true
  | 0, _, _, _, _ => rfl
  | n + 1, k, k', h, h' => by
    have := h 0 (by omega); have := h' 0 (by omega)
    simp only [movSlots, withinB, opsBelowB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
      List.all_nil, Bool.and_true]
    refine ⟨⟨by omega, by simpa using this⟩, movSlots_within n (k + 1) (k' + 1)
      (fun j hj => by have := h (j + 1) (by omega); omega)
      (fun j hj => by have := h' (j + 1) (by omega); omega)⟩

theorem immSlots_within {m : Nat} : ∀ (vs : List UInt64) (k : Nat),
    (∀ j, j < vs.length → k + j < m) → withinB (immSlots k vs) m = true
  | [], _, _ => rfl
  | v :: vs, k, h => by
    simp only [immSlots, withinB, opsBelowB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
      List.all_nil, Bool.and_true]
    exact ⟨by have := h 0 (by simp); omega, immSlots_within vs (k + 1) fun j hj => by
      have := h (j + 1) (by simp; omega); omega⟩

section
variable {m : Nat} (hm : FR ≤ m)
include hm

theorem regs_lt : BP < m ∧ RA < m ∧ RB < m ∧ RT < m ∧ RX < m ∧ RY < m ∧ RP < m := by
  simp only [FR, BP, RA, RB, RT, RX, RY, RP] at *; omega

theorem atomTo_within {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} (hρ : SlotsBelow locs m)
    (d : Nat) : withinB (atomTo a locs d) m = true := by
  have hr := regs_lt hm
  have hc := fun x y so d len (hx : x < FR) (hy : y < FR) =>
    withinB_mono (copyB_within x so y d len hx hy) hm
  cases a with
  | var x =>
    simp only [atomTo]; split
    · exact hc _ _ _ _ _ (by decide) (by decide)
    · simp [withinB, opsBelowB, hr, hc _ _ _ _ _ (by decide : RP < FR) (by decide : BP < FR)]
    · rename_i k w heq
      exact stSlots_within _ BP d hr.1 w k (hρ.slots heq)
    · rename_i k heq
      exact copyB_within_m hm _ _ _ _ _ (hρ x.idx k (by rw [heq]; rfl)).1 (by decide)
  | lit v => exact withinB_mono (writeB_within _ _ _ (by decide)) hm

theorem atomWord_within {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} (hρ : SlotsBelow locs m)
    (x : Nat) (hx : x < m) : withinB (atomWord a locs x) m = true := by
  have hr := regs_lt hm
  cases a with
  | var y =>
    simp only [atomWord]; split
    all_goals try simp [withinB, opsBelowB, hr, hx]
    · rename_i k w heq
      exact (hρ y.idx k (by rw [heq]; rfl)).1
    · rename_i k heq
      exact (hρ y.idx k (by rw [heq]; rfl)).1
  | lit v => simp [atomWord, withinB, opsBelowB, hx]

theorem atomSlots_within {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) (x cnt : Nat) (hx : ∀ j, j < cnt → x + j < m) :
    withinB (atomSlots a locs x cnt) m = true := by
  have hr := regs_lt hm
  cases a with
  | var y =>
    simp only [atomSlots]; split
    · exact ldSlots_within _ BP _ hr.1 cnt x hx
    · simp only [withinB, opsBelowB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
        List.all_nil, Bool.and_true]
      exact ⟨⟨hr.2.2.2.2.2.2, by simpa using hr.1⟩, ldSlots_within _ RP _ hr.2.2.2.2.2.2 cnt x hx⟩
    · rename_i k w heq
      exact movSlots_within _ x k (fun j hj => hx j (by have := Nat.min_le_right w cnt; omega))
        fun j hj =>
        hρ.slots heq j (by have := Nat.min_le_left w cnt; omega)
    · rename_i k heq
      simp only [withinB, opsBelowB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
        List.all_nil, Bool.and_true]
      exact ⟨⟨hr.2.2.2.2.2.2, (hρ y.idx k (by rw [heq]; rfl)).1⟩,
        ldSlots_within _ RP _ hr.2.2.2.2.2.2 cnt x hx⟩
  | lit v => exact immSlots_within _ x fun j hj => hx j (by rw [chunks_length] at hj; exact hj)

theorem atomSlotsS_within {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) (x cnt : Nat) (hx : ∀ j, j < cnt → x + j < m) (hc : REXT + cnt ≤ FR) :
    withinB (atomSlotsS a locs x cnt) m = true := by
  unfold atomSlotsS; split
  · split
    · exact atomSlots_within hm a hρ x cnt hx
    · simp only [withinB, Bool.and_eq_true]
      exact ⟨atomSlots_within hm a hρ REXT cnt (fun j hj => by omega),
        movSlots_within _ _ _ hx fun j hj => by omega⟩
  · exact atomSlots_within hm a hρ x cnt hx

theorem elemAddr_within {varTypes : List Ty} (i : Atom varTypes .usize) {locs : List Loc} (hρ : SlotsBelow locs m)
    (size : Nat) : withinB (elemAddr i locs size) m = true := by
  have hr := regs_lt hm
  simp [elemAddr, withinB, opsBelowB, atomWord_within hm i hρ, hr]

theorem placeAddr_within {varTypes : List Ty} {t : Ty} (p : Place varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) : withinB (placeAddr p locs) m = true := by
  have hr := regs_lt hm
  have hv := fun i => varAddr_within (l := locs.getD i default) (x := RA) (fun k hk => (hρ i k hk).1) hm
    (by decide)
  induction p <;> simp_all [placeAddr, pairAddrCode, withinB, opsBelowB, elemAddr_within hm _ hρ,
    atomWord_within hm _ hρ]

theorem placeAddrD_within {varTypes : List Ty} {t : Ty} (p : Place varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) : withinB (placeAddrD p locs).1 m = true := by
  induction p with
  | field p l ih => simpa [placeAddrD] using ih
  | index p i ih | slot p i ih => simp [placeAddrD, withinB, ih, elemAddr_within hm _ hρ]
  | _ => exact placeAddr_within hm _ hρ

theorem refStore_within (n : Nat) : withinB (refStore n) m = true := by
  have hr := regs_lt hm
  simp [refStore, withinB, opsBelowB, hr]

theorem borrowSet_within {varTypes : List Ty} {t : Ty} (p : Place varTypes t) {locs : List Loc} (hρ : SlotsBelow locs m)
    (n : Nat) : withinB (borrowSet p locs n) m = true := by
  unfold borrowSet; split
  · rfl
  · simp [withinB, placeAddr_within hm _ hρ, refStore_within hm n]

theorem placeRead_within {varTypes : List Ty} {t : Ty} (p : Place varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) (d : Nat) : withinB (placeRead p locs d) m = true := by
  have hr := regs_lt hm
  have hc := fun x y so d len (hx : x < FR) (hy : y < FR) =>
    withinB_mono (copyB_within x so y d len hx hy) hm
  cases p <;> simp [placeRead, withinB, opsBelowB, placeAddr_within hm _ hρ, hc, hr, regs_lt_FR,
    atomWord_within hm _ hρ RX hr.2.2.2.2.1, placeAddrD_within hm _ hρ]

theorem placeWrite_within {varTypes : List Ty} {t : Ty} (p : Place varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) (d : Nat) : withinB (placeWrite p locs d) m = true := by
  have hr := regs_lt hm
  have hc := fun x y so d len (hx : x < FR) (hy : y < FR) =>
    withinB_mono (copyB_within x so y d len hx hy) hm
  cases p <;> simp [placeWrite, withinB, opsBelowB, placeAddr_within hm _ hρ, hc, hr, regs_lt_FR,
    atomWord_within hm _ hρ RX hr.2.2.2.2.1, placeAddrD_within hm _ hρ]

theorem assignW_within {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (a : Atom varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) (n : Nat) : withinB (assignW p a locs n) m = true := by
  have hr := regs_lt hm
  unfold assignW
  split
  · split
    · rename_i k w heq
      simp [withinB, placeAddrD_within hm _ hρ, stSlots_within _ RA _ hr.2.1 w k
        (hρ.slots (by simpa [List.getD_eq_getElem?_getD] using heq))]
    all_goals simp [withinB, atomTo_within hm _ hρ, placeWrite_within hm _ hρ]
  · simp [withinB, placeAddrD_within hm _ hρ, withinB_mono (writeB_within RA _ _ (by decide)) hm]

theorem placeCheck_within {varTypes : List Ty} {t : Ty} (p : Place varTypes t) {locs : List Loc}
    (hρ : SlotsBelow locs m) : ∀ c, placeCheck p locs = some c → withinB c m = true := by
  have hr := regs_lt hm
  induction p <;> intro c hc <;> simp only [placeCheck] at hc
  all_goals first
    | (simp only [Option.some.injEq] at hc; subst hc; simp [withinB, opsBelowB, hr])
    | cases hc
    | (split at hc
       · obtain ⟨c', h', rfl⟩ := Option.map_eq_some_iff.mp hc
         simp_all [withinB, opsBelowB, atomWord_within hm _ hρ RX hr.2.2.2.2.1,
           atomWord_within hm _ hρ RT hr.2.2.2.1]
       · cases hc)
    | simp_all

theorem guardCode_within {varTypes : List Ty} (g : Guard varTypes) {locs : List Loc} (hρ : SlotsBelow locs m)
    (d : Nat) : withinB (guardCode g locs d) m = true := by
  have hr := regs_lt hm
  cases g with
  | valid p _ =>
    cases h : placeCheck p locs with
    | none => simp [guardCode, h, withinB, opsBelowB, hr]
    | some c => simp [guardCode, h, withinB, opsBelowB, hr, placeCheck_within hm p hρ c h]

theorem primLoad_within {varTypes : List Ty} {ps : List Ty} (args : Args varTypes ps) {locs : List Loc}
    (hρ : SlotsBelow locs m) : withinB (primLoad args locs) m = true := by
  have hr := regs_lt hm
  rcases args with _ | ⟨a, _ | ⟨b, _⟩⟩ <;>
    simp [primLoad, withinB, atomWord_within hm _ hρ, hr]

theorem scrutPre_within {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) {locs : List Loc} (hρ : SlotsBelow locs m)
    (n : Nat) : withinB (scrutPre a locs n) m = true := by
  cases a <;> simp only [scrutPre] <;> try split
  all_goals simp [withinB, atomTo_within hm _ hρ, withinB_mono (writeB_within BP _ _ (by decide)) hm]

theorem argsTo_within {varTypes : List Ty} {ps : List Ty} (args : Args varTypes ps) (oss : List (List Nat))
    {locs : List Loc} (hρ : SlotsBelow locs m) (d : Nat) : withinB (argsTo args oss locs d) m = true := by
  induction args generalizing oss with
  | nil => rfl
  | cons a _ ih =>
    cases oss with
    | nil => simp [argsTo, ih]
    | cons os oss =>
      have : ∀ os : List Nat,
          withinB (os.foldr (fun o c => .seq (atomTo a locs (d + o)) c) .skip) m = true := by
        intro os; induction os <;> simp_all [withinB, atomTo_within hm _ hρ]
      simp [argsTo, withinB, this, ih]

theorem argsPass_within {varTypes : List Ty} {ps : List Ty} (wp : Nat → Bool) (args : Args varTypes ps)
    {locs : List Loc} (hρ : SlotsBelow locs m) (d j : Nat) (hj : REXT + j + ps.length ≤ FR) :
    withinB (argsPass wp args locs d j) m = true := by
  induction args generalizing d j with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons] at hj
    simp only [argsPass, withinB, Bool.and_eq_true]
    refine ⟨?_, ih _ _ (by omega)⟩
    split
    · exact atomWord_within hm _ hρ _ (by omega)
    · simp only [withinB, Bool.and_eq_true, opsBelowB, List.all_cons, List.all_nil,
        decide_eq_true_eq]
      exact ⟨atomTo_within hm _ hρ _, by omega, by simp [regs_lt hm]⟩

theorem rargsPass_within {varTypes : List Ty} {ps os : List Ty} (wp : Nat → Bool) (args : RArgs varTypes ps os)
    {locs : List Loc} (hρ : SlotsBelow locs m) (d : Nat)
    (hq : REXT + ps.length ≤ FR) : withinB (rargsPass wp args locs d) m = true := by
  have hc : ∀ {ps os : List Ty} (args : RArgs varTypes ps os) d j,
      withinB (rargsCopy wp args locs d j) m = true := by
    intro ps os args; induction args <;> intro d j <;> simp only [rargsCopy, withinB] <;>
      (try split) <;> simp_all [withinB, atomTo_within hm _ hρ]
  -- every argument's word goes to scratch slot `REXT + j`, below `FR`
  have hw : ∀ {ps os : List Ty} (args : RArgs varTypes ps os) d j, REXT + j + ps.length ≤ FR →
      withinB (rargsWords wp args locs d j) m = true := by
    intro ps os args
    induction args with
    | nil => intro _ _ _; rfl
    | own a as ih | shr a as ih | «mut» a as ih =>
      intro d j hj
      simp only [List.length_cons] at hj
      have hr := regs_lt hm
      simp only [rargsWords, withinB, Bool.and_eq_true]
      refine ⟨?_, ih _ _ (by omega)⟩
      (try split) <;> (try simp only [refWord, withinB, opsBelowB, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq, placeAddr_within hm _ hρ, true_and])
      all_goals first
        | exact atomWord_within hm _ hρ _ (by omega)
        | (simp only [FR, REXT] at hj hm; simp only [REXT]; omega)
        | (simp only [FR, REXT, BP] at hj hm ⊢; omega)
        | (simp [hr]; simp only [FR, REXT] at hj hm ⊢; omega)
  simp [rargsPass, withinB, hc, hw args d 0 (by omega)]

end

/-- The extern argument code stays in the frame, and the argument operands are slots below `FR`,
when the argument slots `x … x + wordCount - 1` are. -/
theorem extArgs_within {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) {locs : List Loc}
    {m : Nat} (hm : FR ≤ m) (hρ : SlotsBelow locs m) (x : Nat) (h : x + args.wordCount ≤ FR) :
    withinB (extArgs args locs x).code m = true ∧ ∀ a ∈ (extArgs args locs x).record, extArgBelow FR a = true := by
  have hr := regs_lt hm
  induction args generalizing x
  case bufIn b _ ih =>
    cases b with
    | const =>
      obtain ⟨h1, h2⟩ := ih x (by simpa only [EArgs.wordCount] using h)
      simp only [extArgs, List.mem_cons, forall_eq_or_imp]; exact ⟨h1, rfl, h2⟩
    | slice a lo len =>
      simp only [EArgs.wordCount] at h
      have := ih (x + 2) (by omega)
      have := atomWord_within hm len hρ (x + 1) (by omega)
      simp_all [extArgs, extArgs.sliceArg, withinB, opsBelowB, extArgBelow,
        placeAddr_within hm _ hρ]
      omega
  case sliceOut a lo len _ ih =>
    simp only [EArgs.wordCount] at h
    have := ih (x + 2) (by omega)
    have := atomWord_within hm len hρ (x + 1) (by omega)
    simp_all [extArgs, extArgs.sliceArg, withinB, opsBelowB, extArgBelow, placeAddr_within hm _ hρ]
    omega
  case word a _ ih =>
    simp only [EArgs.wordCount] at h
    have := ih (x + 1) (by omega)
    have := atomWord_within hm a hρ x (by omega)
    simp_all [extArgs, withinB, opsBelowB, extArgBelow]
    omega
  case bufOut _ ih =>
    obtain ⟨h1, h2⟩ := ih x (by simpa only [EArgs.wordCount] using h)
    simp only [extArgs, List.mem_cons, forall_eq_or_imp]; exact ⟨h1, rfl, h2⟩
  case wordOut _ _ ih =>
    simp only [EArgs.wordCount] at h
    have := ih (x + 1) (by omega)
    simp_all [extArgs, withinB, opsBelowB, extArgBelow, placeAddr_within hm _ hρ]
    omega
  case nil => simp [extArgs, withinB]

theorem getD_below {l : List Operand} {n : Nat} (h : OpsBelow l n) (i : Nat) :
    OpsBelow [l.getD i (.imm 0)] n := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => intro x hx; simp at hx
  | some o => intro x hx; simp at hx; subst hx; exact h x (List.mem_of_getElem? hi)

theorem primCode_below {ps : List Ty} {r : Ty} (p : Prim ps r) {as : List Operand} {n : Nat}
    (h : OpsBelow as n) :
    OpsBelow [(primCode p as).2.2.1, (primCode p as).2.2.2] n := by
  have h0 := getD_below h 0
  have h1 := getD_below h 1
  have himm : ∀ w, OpsBelow [Operand.imm w] n := fun w x hx => by simp at hx
  have pair : ∀ a b : Operand, OpsBelow [a] n → OpsBelow [b] n → OpsBelow [a, b] n :=
    fun a b ha hb => by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact ha x (by simp [hx])
      · exact hb x (by simp [hx])
  cases p <;> simp only [primCode] <;> first
    | exact pair _ _ h0 h1 | exact pair _ _ h1 h0 | exact pair _ _ h0 (himm _)

theorem opsBelowB_of {ops : List Operand} {n : Nat} (h : OpsBelow ops n) :
    opsBelowB ops n = true :=
  List.all_eq_true.2 fun o ho => by
    cases o with
    | slot x => simp [h x ho]
    | imm _ => rfl

theorem withinB_seq (a b : Stmt) (n : Nat) : withinB (.seq a b) n = (withinB a n && withinB b n) :=
  rfl

/-- An extern call with the arguments that `extArgs` builds stays in the frame. -/
theorem ext_within {varTypes : List Ty} {ps : List ExtParam} (args : EArgs varTypes ps) {locs : List Loc}
    {m : Nat} (hm : FR ≤ m) (hρ : SlotsBelow locs m)
    (sym : String) (nr : Bool) (cs : Option Nat) (h : REXT + args.wordCount ≤ FR) (x : Nat)
    (hx : x < m) :
    withinB (extArgs args locs REXT).code m = true ∧
    withinB (.ext sym nr x (extArgs args locs REXT).record cs) m = true := by
  obtain ⟨h1, h2⟩ := extArgs_within args hm hρ REXT h
  refine ⟨h1, ?_⟩
  simp only [withinB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hx, fun a ha => ?_⟩
  have := h2 a ha
  cases a <;> simp_all [extArgBelow] <;> exact opsBelowB_mono this hm

@[simp] theorem slotsIn_locs {varTypes : List Ty} {ps os : List Ty} (wq : Nat → Bool)
    (as : RArgs varTypes ps os) (o j : Nat) : slotsIn (as.locs wq o j) = 0 := by
  induction as generalizing o j <;> simp_all [RArgs.locs, slotsIn] <;> split <;> rfl

/-- The slot bound of a tail mode for a value of type `t`, which needs `k + t.slotN` slots for its
slots from `k`. -/
def Tl.wk (t : Ty) : Tl → Nat
  | .word k => k + t.slotN
  | _ => 0

@[simp] theorem Tl.wk_up (t : Ty) (tm : Tl) : tm.up.wk t = tm.wk t := by cases tm <;> rfl
@[simp] theorem Tl.wk_none (t : Ty) : Tl.none.wk t = 0 := rfl
@[simp] theorem Tl.wk_split (t : Ty) (f0 : Nat) (cs : List (Nat × Nat × Nat)) :
    (Tl.split f0 cs).wk t = 0 := rfl

/-- The frame bound of a term: its code stays within `m` frame slots when its context's slots and
`Exp.slotNeed` more are within `m`, and so is its word destination. -/
abbrev WithinAll (fnSigs : List FSig) (targets : List CallTarget) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : Prop :=
  ∀ (tm : Tl) (locs : List Loc) (n d m : Nat), FR + slotsIn locs + e.slotNeed ≤ m → SlotsBelow locs m →
    tm.wk t ≤ m → withinB (lowerM (targets := targets) e tm ⟨locs, n, d⟩) m = true

/-- The frame bound for a term under more binders in memory. -/
theorem within_push {varTypes : List Ty} {t s : Ty} {e : Exp fnSigs (s :: varTypes) t} (ih : WithinAll fnSigs targets e)
    {locs : List Loc} {m : Nat} (hm : FR + slotsIn locs + e.slotNeed ≤ m) (hρ : SlotsBelow locs m) :
    ∀ (l : Loc), l.base? = none → ∀ tm n d, tm.wk t ≤ m → withinB (lowerM (targets := targets) e tm ⟨l :: locs, n, d⟩) m = true :=
  fun l hl tm n d hw => ih tm _ n d m (by
    have : l.nw = 0 := by cases l <;> simp_all
    simp [this]; omega) (hρ.cons fun k hk => by rw [hl] at hk; cases hk) hw

/-- A slot-resident binder's type has at least one slot. -/
theorem _root_.Millipede.Exp.slotBind_pos {varTypes : List Ty} {s t : Ty} {e : Exp fnSigs (s :: varTypes) t}
    (h : e.slotBind = true) : 1 ≤ s.slotN :=
  Ty.slotN_pos (by simp only [Exp.slotBind, Bool.and_eq_true] at h; exact h.1.1)

/-- An arm or continuation under a fresh binder at `n'`, which is slot-resident in the slots from
`FR + slotsIn locs` after the code `P` that gives it its value, or in memory after `X`. -/
theorem slotArm_within {varTypes : List Ty} {s t : Ty} {e : Exp fnSigs (s :: varTypes) t} (ih : WithinAll fnSigs targets e)
    {locs : List Loc} {m : Nat}
    (hm : FR + slotsIn locs + (if e.slotBind then e.slotNeed + s.slotN else e.slotNeed) ≤ m)
    (hρ : SlotsBelow locs m) (tm : Tl) (hw : tm.wk t ≤ m) (P X : Stmt) (n' n'' d : Nat)
    (hP : FR + slotsIn locs + s.slotN ≤ m → withinB P m = true) (hX : withinB X m = true) :
    withinB (if e.slotBind then .seq P (lowerM (targets := targets) e tm ⟨.slot n' (FR + slotsIn locs) s.slotN :: locs, n'', d⟩)
      else .seq X (lowerM (targets := targets) e tm ⟨.own n' :: locs, n'', d⟩)) m = true := by
  split
  · rename_i hb; simp only [hb, ↓reduceIte] at hm
    have := Exp.slotBind_pos hb
    rw [withinB_seq, hP (by omega), ih tm _ n'' d m (by simp; omega)
      (hρ.cons fun k hk => by simp at hk ⊢; omega) hw]; rfl
  · rename_i hb; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm
    rw [withinB_seq, hX, ih tm _ n'' d m (by simp; omega) (hρ.cons fun k hk => by simp at hk) hw]
    rfl

/-! ### The frame bound, construct by construct -/

section
variable {varTypes : List Ty} {locs : List Loc} {n d m : Nat}

theorem within_atom {t : Ty} (a : Atom varTypes t) : WithinAll fnSigs targets (.atom a) := by
  intro tm locs n d m hm hρ hw
  have hm' : FR ≤ m := by simp only [Exp.slotNeed] at hm; omega
  simp only [lowerM]; split
  · simp [withinB]
  · simp only [Tl.wk] at hw
    simp [withinB]; exact atomSlots_within hm' _ hρ _ _ fun j hj => by omega
  · simp [withinB, atomTo_within hm' _ hρ]

theorem within_ext {sig : ExtSig} (args : EArgs varTypes sig.params)
    (h : (Exp.ext (fnSigs := []) sig args).memOk = true) : WithinAll fnSigs targets (.ext sig args) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq, Exp.slotNeed] at h hm
  have hm' : FR ≤ m := by omega
  have hx := fun x (hx : x < m) => Flat.ext_within args hm' hρ sig.sym sig.noreturn sig.flatC
    (by simp only [REXT, FR] at h ⊢; omega) x hx
  simp only [lowerM]; split
  · rename_i k
    simp only [Tl.wk, show Ty.u64.slotN = 1 from rfl] at hw
    rw [withinB_seq, withinB_seq, withinB_seq, (hx k (by omega)).1, (hx k (by omega)).2]; rfl
  · rw [withinB_seq, withinB_seq, withinB_seq, (hx RX (regs_lt hm').2.2.2.2.1).1,
      (hx RX (regs_lt hm').2.2.2.2.1).2]
    simp [withinB, opsBelowB, regs_lt hm']

theorem within_extMut {sig : ExtSig} {u : Ty} (args : EArgs varTypes sig.params) (k : Exp fnSigs (.u64 :: varTypes) u)
    (h : (Exp.extMut sig args k).memOk = true) (ih : WithinAll fnSigs targets k) :
    WithinAll fnSigs targets (.extMut sig args k) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq, Exp.slotNeed] at h hm
  have hm' : FR ≤ m := by split at hm <;> omega
  have hx := fun x (hx : x < m) => Flat.ext_within args hm' hρ sig.sym sig.noreturn sig.flatC
    (by simp only [REXT, FR] at h ⊢; omega) x hx
  simp only [lowerM]; split
  · rename_i hb; simp only [hb, ↓reduceIte] at hm
    rw [withinB_seq, withinB_seq, withinB_seq, (hx RX (regs_lt hm').2.2.2.2.1).1,
      (hx _ (by omega)).2, ih tm.up _ _ d m (by simp; omega)
        (hρ.cons fun k hk => by simp at hk ⊢; omega) (by simpa using hw)]; rfl
  · rename_i hb; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm
    rw [withinB_seq, withinB_seq, withinB_seq, withinB_seq, (hx RX (regs_lt hm').2.2.2.2.1).1,
      (hx RX (regs_lt hm').2.2.2.2.1).2, ih tm.up (.own n :: locs) _ d m (by simp; omega)
        (hρ.cons fun k hk => by simp at hk) (by simpa using hw)]
    simp [withinB, opsBelowB, regs_lt hm']

theorem within_prim {ps : List Ty} {r : Ty} (p : Prim ps r) (args : Args varTypes ps) :
    WithinAll fnSigs targets (.prim p args) := by
  intro tm locs n d m hm hρ hw
  have hm' : FR ≤ m := by simp only [Exp.slotNeed] at hm; omega
  have hb := opsBelowB_of (primCode_below p (as := [.slot RX, .slot RY]) (n := m)
    (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> simp [regs_lt hm']))
  simp only [opsBelowB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  simp only [lowerM]; split
  · simp [withinB, opsBelowB, hb, primLoad_within hm' _ hρ]
    simp [Tl.wk, Ty.wordTy_slotN p.wordTy] at hw; omega
  · simp [withinB, opsBelowB, hb, primLoad_within hm' _ hρ, regs_lt hm']

theorem within_read {t : Ty} (p : Place varTypes t) : WithinAll fnSigs targets (.read p) := by
  intro tm locs n d m hm hρ hw
  have hm' : FR ≤ m := by simp only [Exp.slotNeed] at hm; omega
  simp only [lowerM]; split
  · rename_i K nw hsf
    obtain ⟨s, y, l, o, k, nn, rfl, hρy, -, -, -, rfl, rfl⟩ := Place.slotField_some hsf
    have hs := hρ.slots hρy
    have hc := Nat.min_le_right t.slotN (nn - lensOff l / 8)
    have hc' := Nat.min_le_left t.slotN (nn - lensOff l / 8)
    split
    · simp only [Tl.wk] at hw
      simp only [withinB, Bool.true_and]
      exact movSlots_within _ _ _ (fun j hj => by omega)
        fun j hj => by have := hs (lensOff l / 8 + j) (by omega); omega
    · simp only [withinB, Bool.true_and]
      exact stSlots_within _ BP _ (regs_lt hm').1 _ _ fun j hj => by
        have := hs (lensOff l / 8 + j) (by omega); omega
  · split
    · rename_i k
      simp only [Tl.wk] at hw
      simp [withinB, placeAddrD_within hm' p hρ]
      exact ldSlots_within _ RA _ (regs_lt hm').2.1 _ k fun j hj => by omega
    · simp [withinB, placeRead_within hm' _ hρ]

theorem within_let {s t : Ty} (e₁ : Exp fnSigs varTypes s) (e₂ : Exp fnSigs (s :: varTypes) t) (ih₁ : WithinAll fnSigs targets e₁)
    (ih₂ : WithinAll fnSigs targets e₂) : WithinAll fnSigs targets (.let_ e₁ e₂) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have hm' : FR ≤ m := by split at hm <;> omega
  simp only [lowerM]
  split
  · rename_i hsb
    simp only [hsb, ↓reduceIte] at hm
    have hpos := Exp.slotBind_pos hsb
    have hmx := Nat.le_max_left e₁.slotNeed (e₂.slotNeed + s.slotN)
    have hmy := Nat.le_max_right e₁.slotNeed (e₂.slotNeed + s.slotN)
    have hρ' : SlotsBelow (.slot n (FR + slotsIn locs) s.slotN :: locs) m :=
      hρ.cons fun k hk => by simp at hk ⊢; omega
    have hi : withinB (if e₁.Conf (.word (FR + slotsIn locs)) then
        lowerM (targets := targets) e₁ (.word (FR + slotsIn locs)) ⟨locs, n + s.size, n⟩
      else .seq (lowerM (targets := targets) e₁ .none ⟨locs, n + s.size, n⟩)
        (ldSlots (scalarWidth s.size) (FR + slotsIn locs) (.slot BP) n s.slotN)) m = true := by
      split
      · exact ih₁ _ _ _ _ _ (by omega) hρ (by simp only [Tl.wk]; omega)
      · rw [withinB_seq, ih₁ .none locs (n + s.size) n m (by omega) hρ (by simp),
          ldSlots_within _ BP _ (regs_lt hm').1 _ _ fun j hj => by omega]; rfl
    rw [withinB_seq, withinB_seq, hi, ih₂ tm.up _ (n + s.size) d m (by simp; omega) hρ'
      (by simpa using hw)]; rfl
  · rename_i hsb
    simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hm
    simp [withinB, ih₁ .none locs (n + s.size) n m (by omega) hρ (by simp),
      ih₂ tm.up (.own n :: locs) (n + s.size) d m (by simp; omega)
        (hρ.cons fun k hk => by simp at hk) (by simpa using hw)]

theorem shiftDown_within {m : Nat} : ∀ (n k : Nat), k + n < m → withinB (shiftDown k n) m = true
  | 0, _, _ => rfl
  | n + 1, k, h => by
    simp only [shiftDown, withinB, opsBelowB, Bool.and_eq_true, List.all_cons, List.all_nil,
      decide_eq_true_eq]
    exact ⟨⟨by omega, by simp; omega⟩, shiftDown_within n (k + 1) (by omega)⟩

theorem paramWords_true_below : ∀ (ps : List Ty) (j : Nat), REXT + j + ps.length ≤ FR →
    ∀ x, Operand.slot x ∈ paramWords (fun _ => true) ps j → x < FR
  | [], _, _, _, hx => by simp [paramWords] at hx
  | _ :: ts, j, h, x, hx => by
    simp only [paramWords, List.mem_append, ite_true, List.mem_singleton, List.length_cons] at hx h
    rcases hx with hx | hx
    · exact paramWords_true_below ts (j + 1) (by omega) x hx
    · cases hx; omega

theorem callOpsB_below (rp : Bool) (ps : List Ty) {m : Nat} (hm : FR ≤ m)
    (hq : REXT + ps.length ≤ FR) : opsBelowB (callOpsB rp ps) m = true := by
  simp only [opsBelowB, callOpsB, List.all_cons, List.all_append, Bool.and_eq_true,
    List.all_eq_true]
  refine ⟨fun o ho => by rw [List.eq_of_mem_replicate ho], fun o ho => ?_, fun o ho => ?_⟩
  · split at ho
    · simp only [List.mem_singleton] at ho; subst ho; simp [RRES, regs_lt hm]
    · simp at ho
  · cases o with
    | slot x => have := paramWords_true_below ps 0 (by omega) x ho; simp; omega
    | imm _ => rfl

theorem callOpsB_length (rp : Bool) (ps : List Ty) :
    (callOpsB rp ps).length = FR + (if rp then 1 else 0) + ps.length := by
  simp only [callOpsB, List.length_cons, List.length_append, List.length_replicate,
    paramWords_true_len]
  split <;> simp [FR] <;> omega

theorem within_call {ps : List Ty} {r : Ty} (name : String) (body : Exp fnSigs ps r) (args : Args varTypes ps)
    (h6 : ps.length + (if body.wordRet then 0 else 1) ≤ ABIW)
    (ih : WithinAll fnSigs targets body) : WithinAll fnSigs targets (.callB name body args) := by
  intro tm locs n d m hm hρ hw
  -- the caller's code: the arguments, the callee's base pointer and the result pointer
  have hm' : FR ≤ m := by simp only [Exp.slotNeed] at hm; omega
  have hq : REXT + ps.length ≤ FR := by simp only [REXT, FR, ABIW] at h6 ⊢; split at h6 <;> omega
  have hq' := wordParams_le body
  have hsl := slotsIn_paramLocs body.wordParam ps 0 0
  have := regs_lt hm'
  have hA := argsPass_within hm' body.wordParam args hρ n 0 (by omega)
  have hops := fun rp => callOpsB_below rp ps hm' hq
  have hlen := fun rp => callOpsB_length rp ps
  simp only [lowerM]
  split
  · -- the word path: the callee computes its result into slots and returns them
    rename_i hwr
    have hwc : body.Conf (.word FR) = true := by
      simp only [Exp.wordRet, Bool.and_eq_true] at hwr; exact hwr.1
    have hts := body.slotTy_of_word hwc
    have hcap := Ty.slotN_le hts
    have hW := fun n d => ih (.word (FR + slotsIn (paramLocs body.wordParam ps 0 0)))
      (paramLocs body.wordParam ps 0 0) n d
      (FR + slotsIn (paramLocs body.wordParam ps 0 0) + max r.slotN body.slotNeed) (by omega)
      (SlotsBelow.paramLocs _ _ (by omega)) (by simp [Tl.wk]; omega)
    have hrb : opsBelowB (retSlots (FR + slotsIn (paramLocs body.wordParam ps 0 0)) r.slotN)
        (FR + slotsIn (paramLocs body.wordParam ps 0 0) + max r.slotN body.slotNeed) = true := by
      simp only [opsBelowB, retSlots, List.all_map, List.all_eq_true, List.mem_range]
      intro j hj; simp only [Function.comp, decide_eq_true_eq]; omega
    have hrl : (retSlots (FR + slotsIn (paramLocs body.wordParam ps 0 0)) r.slotN).length =
        r.slotN := by simp [retSlots]
    have h1 := hops false; have h2 := hlen false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h2
    split <;> simp only [withinB, Bool.and_eq_true, decide_eq_true_eq, hrl] <;> and_intros
    all_goals first
      | rfl | exact hW _ _ | exact h1 | exact hA | exact hrb | omega
      | (simp only [BP, FR]; omega)
      | (simp only [Tl.wk] at hw; omega)
      | (exact stSlots_within _ BP _ (regs_lt hm').1 _ _ fun j hj => by
          simp only [REXT, FR, SLOT_CAP] at *; omega)
      | trivial
      | (simp only [REXT]; simp only [FR, SLOT_CAP] at hm' hcap; omega)
      | (simp [opsBelowB, regs_lt hm'] <;> omega)
      | (simp at h2 ⊢; omega)
  · -- the result pointer: the callee saves it, shifts its parameters down, and copies through it
    have hN := fun n d => ih .none (paramLocs body.wordParam ps 0 0) n d
      (FR + slotsIn (paramLocs body.wordParam ps 0 0) + max 1 body.slotNeed) (by omega)
      (SlotsBelow.paramLocs _ _ (by omega)) (by simp)
    have hS := shiftDown_within (m := FR + slotsIn (paramLocs body.wordParam ps 0 0) +
      max 1 body.slotNeed) ps.length FR (by omega)
    have h1 := hops true; have h2 := hlen true
    simp only [↓reduceIte, FR] at h2 hsl
    split <;> simp only [withinB, sretBody, Bool.and_eq_true, decide_eq_true_eq] <;> and_intros
    all_goals first
      | rfl | exact hA | exact hN _ _ | exact hS | exact h1 | omega
      | (simp only [BP, FR] at *; omega)
      | exact copyB_within' (by omega) _ _ _ _ _ (by decide) (by decide)
      | (simp [opsBelowB, BP, FR, RA]; omega)
      | (simp [BP, RA]; done)
      | exact Nat.le_trans (by decide : REXT + 1 ≤ FR) hm'
      | (simp [regs_lt hm', RRES] <;> omega)
      | (simp at h2 ⊢; omega)
      | (rename_i k; simp only [Tl.wk] at hw
         exact ldSlots_within _ BP _ (regs_lt hm').1 _ k fun j hj => by omega)

theorem SlotsBelow.rlocs {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) {m : Nat} (hm : FR + slotsIn (rlocs body args) ≤ m) :
    SlotsBelow (rlocs body args) m := fun i k hk => by
  have hn := RArgs.locs_base? body.wordParam args 0 0
  have := (SlotsOk.slotW (fun _ => true) _ 0 hn).range i k hk
  have h1 := slotW_nw (fun _ => true) _ 0 hn i hk
  have h1' : ((Flat.rlocs body args).getD i default).nw = 1 := h1
  have hm' : FR + slotsIn (slotW (fun _ => true)
    (args.locs body.wordParam 0 0) 0) ≤ m := hm
  exact ⟨by omega, by omega⟩

/-- An argument word of `paramWords` from parameter `j` is a scratch slot below `REXT + j` plus the
number of parameters. -/
theorem paramWords_mem_lt (wp : Nat → Bool) :
    ∀ (ps : List Ty) (j x : Nat), Operand.slot x ∈ paramWords wp ps j → x < REXT + j + ps.length
  | [], _, _, hx => by simp [paramWords] at hx
  | _ :: ts, j, x, hx => by
    simp only [paramWords, List.mem_append] at hx
    rcases hx with hx | hx
    · have := paramWords_mem_lt wp ts (j + 1) x hx; simp; omega
    · split at hx <;> simp at hx; simp; omega

/-- A reference call's argument words are slots below `FR`, when its parameters fit the scratch
slots from `REXT`. -/
theorem callOpsR_below (r : Ty) (ps : List Ty) {m : Nat} (hm : FR ≤ m) (hq : REXT + ps.length ≤ FR) :
    opsBelowB (callOpsR r ps) m = true := by
  simp only [opsBelowB, callOpsR, List.all_append, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun o ho => by rw [List.eq_of_mem_replicate ho], fun o ho => ?_, fun o ho => ?_⟩
  · split at ho
    · simp only [List.mem_singleton] at ho; subst ho; simp [RRES, regs_lt hm]
    · simp at ho
  · cases o with
    | slot x => have := paramWords_mem_lt _ ps 0 x ho; simp; omega
    | imm _ => rfl

set_option maxHeartbeats 400000 in
theorem within_callRef {ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp fnSigs ps (.tup (r :: os))) (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u)
    (h6 : ps.length + (if resPtr r then 1 else 0) ≤ ABIW)
    (ihb : WithinAll fnSigs targets body) (ihk : WithinAll fnSigs targets k) : WithinAll fnSigs targets (.callRefB name req body args k) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have hm' : FR ≤ m := by omega
  have hq : REXT + ps.length ≤ FR := by simp only [REXT, FR, ABIW] at h6 ⊢; split at h6 <;> omega
  have hr := regs_lt hm'
  -- the caller's code: the arguments and their words, then the continuation
  have hops := callOpsR_below r ps hm' hq
  have hA := rargsPass_within hm' body.wordParam args hρ n hq
  have hk := fun x => ihk tm.up (.own (n + args.temps body.wordParam 0) :: locs)
    x d m (by simp; omega) (hρ.cons fun k hk => by simp at hk) (by simpa using hw)
  -- the callee's frame: its argument words and its slots
  have hlenR : (callOpsR r ps).length = FR + (if resPtr r then 1 else 0) +
      (paramWords (fun _ => true) ps 0).length := by
    simp only [callOpsR, List.length_append, List.length_replicate]
    split <;> simp only [List.length_singleton, List.length_nil] <;> omega
  have hF : (callOpsR r ps).length ≤
      max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed) :=
    Nat.le_max_left _ _
  have hF1 : resPtr r = true →
      FR < max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed) :=
    fun hrp => by rw [ite_eq_left_of_eq_true _ _ (eq_true hrp)] at hlenR; omega
  have hBF : resPtr r = true → opsBelowB [.slot BP, .slot FR]
      (max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed)) = true :=
    fun hrp => by
      have := hF1 hrp
      first | (simp [opsBelowB, BP] at this ⊢; omega) | (simp only [opsBelowB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, BP]; omega) | (simp [opsBelowB, BP, FR] at *; omega)
  have hb := fun x y => ihb (callTl r args) (rlocs body args) x y
    (max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed))
    (by omega) (SlotsBelow.rlocs body args (by omega)) (by simp)
  have hS : resPtr r = true → withinB (shiftDown FR ((callOpsR r ps).length - FR - 1))
      (max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed)) = true :=
    fun hrp => shiftDown_within _ _ (by rw [ite_eq_left_of_eq_true _ _ (eq_true hrp)] at hlenR; omega)
  -- a result returned as words: at most two, loaded into and returned from the scratch slots from
  -- `RX`, and stored from those from `REXT`
  have hFR : FR ≤ max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed) :=
    Nat.le_trans (by rw [hlenR]; omega) hF
  have hw2 : refWordRet r = true → r.slotN ≤ 2 := fun h => by
    simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  have hL : refWordRet r = true → ∀ o, withinB (ldSlots (scalarWidth r.size) RX (.slot BP) o r.slotN)
      (max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed)) = true :=
    fun h _ => ldSlots_within _ BP _ (Nat.lt_of_lt_of_le (by decide) hFR) _ _
      fun j hj => by have := hw2 h; simp only [RX, FR] at *; omega
  have hRet : refWordRet r = true → opsBelowB (retSlots RX r.slotN)
      (max (callOpsR r ps).length (FR + slotsIn (rlocs body args) + body.slotNeed)) = true :=
    fun h => by
      have := hw2 h
      simp only [opsBelowB, retSlots, List.all_map, List.all_eq_true, List.mem_range]
      intro j hj; simp only [Function.comp, decide_eq_true_eq, RX, FR] at *; omega
  have hSt : refWordRet r = true → withinB (stSlots (scalarWidth r.size) (.slot BP)
      (n + args.temps body.wordParam 0) REXT r.slotN) m = true :=
    fun h => stSlots_within _ BP _ (by simp only [BP]; omega) _ _ fun j hj => by
      have := hw2 h; simp only [REXT, FR] at *; omega
  have hWR : r.slotTy = true ∧ r.slotN ≤ 2 → refWordRet r = true := fun h => by
    simp [refWordRet, h.1, h.2]
  have hRl : (retSlots RX r.slotN).length = r.slotN := by simp [retSlots]
  simp only [lowerM, withinB, Bool.and_eq_true, decide_eq_true_eq]
  split <;> (try split) <;> simp only [withinB, sretBody, Bool.and_eq_true, decide_eq_true_eq, hRl] <;>
    and_intros
  all_goals first
    | trivial | exact hA | exact hops | exact hb _ _ | exact hS ‹_› | exact hk _ | omega
    | exact hL (hWR ‹_›) _ | exact hRet (hWR ‹_›) | exact hSt (hWR ‹_›)
    | (have := hw2 (hWR ‹_›); simp only [REXT, FR] at hm' ⊢; omega)
    | exact hBF (by simp only [resPtr, Bool.and_eq_true, decide_eq_true_eq]; exact ‹_›)
    | exact hS (by simp only [resPtr, Bool.and_eq_true, decide_eq_true_eq]; exact ‹_›)
    | (simp only [BP, FR] at *; omega)
    | exact copyB_within' (by omega) _ _ _ _ _ (by decide) (by decide)
    | (simp only [List.length_singleton]; exact Nat.le_trans (by decide : REXT + 1 ≤ FR) hm')
    | (simp [opsBelowB, regs_lt hm', BP, FR, RA, RRES] <;> omega)
    | (simp [BP, RA]; done)

theorem within_ite {t : Ty} (c : Atom varTypes .bool) (e₁ e₂ : Exp fnSigs varTypes t) (ih₁ : WithinAll fnSigs targets e₁)
    (ih₂ : WithinAll fnSigs targets e₂) : WithinAll fnSigs targets (.ite c e₁ e₂) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have hm' : FR ≤ m := by omega
  have := Nat.le_max_left e₁.slotNeed e₂.slotNeed; have := Nat.le_max_right e₁.slotNeed e₂.slotNeed
  simp [lowerM, withinB, opsBelowB, regs_lt hm', atomWord_within hm' _ hρ RT (regs_lt hm').2.2.2.1,
    ih₁ tm locs n d m (by omega) hρ hw, ih₂ tm locs n d m (by omega) hρ hw]

/-- One arm of a `match` or `case` on a slot-resident scrutinee, which moves the slots from `src`
into the binder's slots or to memory. At most `cnt` slots are moved, which keeps the bound
syntactic. -/
theorem matchArm_within {p t : Ty} {e : Exp fnSigs (p :: varTypes) t} (ih : WithinAll fnSigs targets e) {src cnt : Nat}
    (hk : src + cnt ≤ m) (hm' : FR ≤ m)
    (hm : FR + slotsIn locs + (if e.slotBind then e.slotNeed + p.slotN else e.slotNeed) ≤ m)
    (hρ : SlotsBelow locs m) (tm : Tl) (hw : tm.wk t ≤ m) (n' d : Nat) :
    withinB (slotArm e.slotBind p (FR + slotsIn locs) src cnt n'
      fun l => lowerM (targets := targets) e tm ⟨l :: locs, n' + p.size, d⟩) m = true := by
  have h1 := Nat.min_le_left p.slotN cnt; have h2 := Nat.min_le_right p.slotN cnt
  exact slotArm_within ih hm hρ tm hw _ _ n' _ d
    (fun hK => movSlots_within _ _ _ (fun j hj => by omega) fun j hj => by omega)
    (stSlots_within _ BP _ (regs_lt hm').1 _ _ fun j hj => by omega)

/-- One arm of a `match`, `case` or `take` whose payload is in memory at `b + lp`, where `b` is a
scratch slot. -/
theorem memArm_within {p t : Ty} {e : Exp fnSigs (p :: varTypes) t} (ih : WithinAll fnSigs targets e) (hm' : FR ≤ m)
    (hm : FR + slotsIn locs + (if e.slotBind then e.slotNeed + p.slotN else e.slotNeed) ≤ m)
    (hρ : SlotsBelow locs m) (tm : Tl) (hw : tm.wk t ≤ m) {b : Nat} (hb : b < FR) (lp n' d : Nat) :
    withinB (memArm e.slotBind p (FR + slotsIn locs) b lp n'
      fun l => lowerM (targets := targets) e tm ⟨l :: locs, n' + p.size, d⟩) m = true :=
  slotArm_within ih hm hρ tm hw _ _ n' _ d
    (fun hK => ldSlots_within _ b _ (by omega) _ _ fun j hj => by omega)
    (copyB_within' hm' _ _ _ _ _ hb (by decide))

/-- The arm of a `case` on a scrutinee in memory whose variant is not the tested one. -/
theorem restArm_within {q t : Ty} {e : Exp fnSigs (q :: varTypes) t} (ih : WithinAll fnSigs targets e) (hm' : FR ≤ m)
    (hm : FR + slotsIn locs + (if e.slotBind then e.slotNeed + q.slotN else e.slotNeed) ≤ m)
    (hρ : SlotsBelow locs m) (tm : Tl) (hw : tm.wk t ≤ m) (mode : RestMode) (tag ls po n' d : Nat) :
    withinB (restArm mode e.slotBind q (FR + slotsIn locs) tag ls po n'
      fun l => lowerM (targets := targets) e tm ⟨l :: locs, n' + q.size, d⟩) m = true := by
  cases mode
  · exact memArm_within ih hm' hm hρ tm hw (by decide) _ _ _
  · have : e.slotNeed ≤ if e.slotBind then e.slotNeed + q.slotN else e.slotNeed := by
      split <;> omega
    simp only [restArm, withinB, withinB_mono (restCode_within _ _ _ _ _ _) hm', Bool.true_and]
    exact within_push ih (by omega) hρ (.own _) rfl _ _ _ hw
  · exact memArm_within ih hm' hm hρ tm hw (by decide) _ _ _

theorem within_match {ε α t : Ty} (sc : Atom varTypes (.result ε α)) (eE : Exp fnSigs (ε :: varTypes) t)
    (eO : Exp fnSigs (α :: varTypes) t) (ihE : WithinAll fnSigs targets eE) (ihO : WithinAll fnSigs targets eO) :
    WithinAll fnSigs targets (.match_ sc eE eO) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have := Nat.le_max_left (if eE.slotBind then eE.slotNeed + ε.slotN else eE.slotNeed)
    (if eO.slotBind then eO.slotNeed + α.slotN else eO.slotNeed)
  have := Nat.le_max_right (if eE.slotBind then eE.slotNeed + ε.slotN else eE.slotNeed)
    (if eO.slotBind then eO.slotNeed + α.slotN else eO.slotNeed)
  have hm' : FR ≤ m := by omega
  have hw' : tm.up.wk t ≤ m := by simpa using hw
  simp only [lowerM]
  split
  · rename_i k hk
    obtain ⟨y, rfl, hy⟩ : ∃ y, sc = .var y ∧ (locs.getD y.idx default).slot? = some k := by
      cases sc with
      | var y => exact ⟨y, rfl, hk⟩
      | lit v => simp [Atom.slotOf] at hk
    have hkm := hρ y.idx k (Loc.base?_of_slot? hy)
    have hk' : k + 1 + ((Atom.var y).slotNw locs - 1) ≤ m := by have := hkm.2; simp only [Atom.slotNw] at *; omega
    have hO := matchArm_within ihO hk' hm' (by omega) hρ _ hw' (n + (Ty.result ε α).size) d
    have hE := matchArm_within ihE hk' hm' (by omega) hρ _ hw' (n + (Ty.result ε α).size) d
    simp only [withinB, hO, hE]
    simp [opsBelowB, regs_lt hm', hkm.1]
  · have hO := memArm_within ihO hm' (by omega) hρ _ hw' (b := BP) (by decide)
      (scrutLoc sc locs n + payloadOff (Data.shape (Except ε.carrier α.carrier)))
      (n + (Ty.result ε α).size) d
    have hE := memArm_within ihE hm' (by omega) hρ _ hw' (b := BP) (by decide)
      (scrutLoc sc locs n + payloadOff (Data.shape (Except ε.carrier α.carrier)))
      (n + (Ty.result ε α).size) d
    simp only [withinB, hO, hE]
    simp [opsBelowB, regs_lt hm', scrutPre_within hm' _ hρ]

/-- The arguments' words into the `N` slots from `x`. -/
theorem argsSlots_within {x N : Nat} (hm' : FR ≤ m) (hρ : SlotsBelow locs m) (hx : x + N ≤ m) :
    ∀ {ps : List Ty} (args : Args varTypes ps) (oss : List (List Nat)),
    withinB (argsSlots locs x N args oss) m = true
  | _, .nil, oss => by cases oss <;> rfl
  | _, .cons _ _, [] => rfl
  | _, .cons a as, os :: oss => by
    simp only [argsSlots, withinB_seq, argsSlots_within hm' hρ hx as oss, Bool.and_true]
    split
    · exact atomSlots_within hm' a hρ _ _ fun j hj => by
        have := Nat.min_le_right (Ty.slotN ‹_›) (N - os.headD 0 / 8); omega
    · rfl

/-- A constructor into the `N` slots from `x`, at most `SLOT_CAP` of them. -/
theorem ctorCode_within {ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat)
    {x N : Nat} (hm' : FR ≤ m) (hρ : SlotsBelow locs m) (hN1 : 1 ≤ N) (hN : N ≤ SLOT_CAP)
    (hx : x + N ≤ m) : withinB (ctorCode args plan locs x N) m = true := by
  have hS : withinB (ctorSlots args plan locs REXT N) m = true := by
    unfold ctorSlots
    rw [withinB_seq, argsSlots_within hm' hρ (by simp only [REXT, FR, SLOT_CAP] at *; omega)]
    split <;> simp [withinB, opsBelowB] <;> simp only [REXT, FR] at *; omega
  unfold ctorCode; split
  · unfold ctorSlots
    rw [withinB_seq, argsSlots_within hm' hρ hx]
    split <;> simp [withinB, opsBelowB]; omega
  · rw [withinB_seq, hS, movSlots_within _ _ _ (fun j hj => by omega)
      (fun j hj => by simp only [REXT, FR, SLOT_CAP] at *; omega)]; rfl

/-- An `ok` or `err` constructor. -/
theorem resultCode_within {p : Ty} (ε α : Ty) (a : Atom varTypes p) (tag : Nat)
    (tm : Tl) (hρ : SlotsBelow locs m) (hm' : FR ≤ m) (hw : tm.wk (.result ε α) ≤ m) :
    withinB (resultCode ε α a tag tm locs d) m = true := by
  unfold resultCode; split
  · simp only [Tl.wk] at hw
    split
    · rename_i hs
      have hres := (slotSum_facts hs).1
      exact ctorCode_within _ _ hm' hρ (Ty.slotN_pos hres) (Ty.slotN_le hres) hw
    · rfl
  all_goals simp [withinB, opsBelowB, regs_lt hm', atomTo_within hm' _ hρ]

theorem within_ok {ε α : Ty} (a : Atom varTypes α) : WithinAll fnSigs targets (Exp.ok (ε := ε) a) := by
  intro tm locs n d m hm hρ hw
  simp only [lowerM, withinB, Bool.true_and]
  exact resultCode_within ε α a 1 tm hρ (by simp only [Exp.slotNeed] at hm; omega) hw

theorem within_err {ε α : Ty} (a : Atom varTypes ε) : WithinAll fnSigs targets (Exp.err (α := α) a) := by
  intro tm locs n d m hm hρ hw
  simp only [lowerM, withinB, Bool.true_and]
  exact resultCode_within ε α a 0 tm hρ (by simp only [Exp.slotNeed] at hm; omega) hw

/-- The loop code of a large constructor uses only scratch slots and slots of `locs`. -/
theorem mkCode?_within {ps : List Ty} {t : Ty} {c : Ctor ps t} {args : Args varTypes ps}
    {locs : List Loc} {d W m : Nat} {code : Stmt} (hm : FR ≤ m) (hρ : SlotsBelow locs m)
    (h : mkCode? c args locs d W = some code) : withinB code m = true := by
  unfold mkCode? at h
  split at h
  · rename_i hfc
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨k, w, P, T, rfl, -⟩ := fillCode?_spec hfc
    simp [withinB, opsBelowB, regs_lt hm, writeB_within' hm]
  · unfold copyCode? at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          simp [withinB, opsBelowB, regs_lt hm, argsTo_within hm _ _ hρ]
        · simp at h
      · simp at h
    · simp at h

theorem within_mk {ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) :
    WithinAll fnSigs targets (.mk c args) := by
  intro tm locs n d m hm hρ hw
  have hm' : FR ≤ m := by simp only [Exp.slotNeed] at hm; omega
  cases tm
  case word k =>
    simp only [Tl.wk] at hw
    simp only [lowerM, withinB, Bool.true_and]
    split
    · rename_i hok
      have hts : t.slotTy = true := by simp only [Ctor.slotOk, Bool.and_eq_true] at hok; exact hok.1.1
      exact ctorCode_within _ _ hm' hρ (Ty.slotN_pos hts) (Ty.slotN_le hts) hw
    · rfl
  case none =>
    simp only [lowerM]
    split
    · rename_i hfc
      exact mkCode?_within hm' hρ hfc
    · split <;> simp [withinB, opsBelowB, regs_lt hm', argsTo_within hm' _ _ hρ]
  all_goals simp only [lowerM]; split <;> simp [withinB, opsBelowB, regs_lt hm', argsTo_within hm' _ _ hρ]

theorem within_assign {t u : Ty} (p : Place varTypes t) (a : Atom varTypes t) (k : Exp fnSigs varTypes u) (ih : WithinAll fnSigs targets k) :
    WithinAll fnSigs targets (.assign p a k) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have hm' : FR ≤ m := by omega
  simp only [lowerM]; split
  · rename_i x hx
    obtain ⟨y, rfl, hy⟩ := Place.slotOf_some hx
    have := hρ _ _ (Loc.base?_of_slot? hy)
    simp [withinB, ih tm locs n d m hm hρ hw]
    have h2 := this.2
    exact atomSlots_within hm' _ hρ x _ fun j hj => by
      simp [List.getD_eq_getElem?_getD, Place.root] at hj h2 ⊢; omega
  · split
    · rename_i K nw hsf
      obtain ⟨s, y, l, o, k, nn, rfl, hρy, -, -, hts, rfl, rfl⟩ := Place.slotField_some hsf
      have hs := hρ.slots hρy
      have hcap := Ty.slotN_le hts
      simp [withinB, ih tm locs n d m hm hρ hw]
      exact atomSlotsS_within hm' _ hρ _ _ (fun j hj => by
        have := Nat.lt_min.mp hj
        have := hs (lensOff l / 8 + j) (by omega); omega)
        (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _)
          (by simp only [REXT, FR, SLOT_CAP] at *; omega))
    · simp [withinB, assignW_within hm' _ _ hρ, ih tm locs n d m hm hρ hw]

theorem within_case {t p q u : Ty} (sc : Atom varTypes t) (sp : Split t p q) (eP : Exp fnSigs (p :: varTypes) u)
    (eQ : Exp fnSigs (q :: varTypes) u) (ihP : WithinAll fnSigs targets eP) (ihQ : WithinAll fnSigs targets eQ) :
    WithinAll fnSigs targets (.case sc sp eP eQ) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have := Nat.le_max_left (if eP.slotBind then eP.slotNeed + p.slotN else eP.slotNeed)
    (if eQ.slotBind then eQ.slotNeed + q.slotN else eQ.slotNeed)
  have := Nat.le_max_right (if eP.slotBind then eP.slotNeed + p.slotN else eP.slotNeed)
    (if eQ.slotBind then eQ.slotNeed + q.slotN else eQ.slotNeed)
  have hm' : FR ≤ m := by omega
  have hw' : tm.up.wk u ≤ m := by simpa using hw
  simp only [lowerM]
  split
  · rename_i k hk
    obtain ⟨y, rfl, hy⟩ : ∃ y, sc = .var y ∧ (locs.getD y.idx default).slot? = some k := by
      cases sc with
      | var y => exact ⟨y, rfl, hk⟩
      | lit v => simp [Atom.slotOf] at hk
    have hkm := hρ y.idx k (Loc.base?_of_slot? hy)
    have hr : sp.restOff ≤ 1 := by unfold Split.restOff; split <;> omega
    have hP := matchArm_within ihP (src := k + 1) (cnt := (Atom.var y).slotNw locs - 1)
      (by have := hkm.2; simp only [Atom.slotNw] at *; omega) hm' (by omega) hρ _ hw' (n + t.size) d
    have hQ := matchArm_within ihQ (src := k + sp.restOff)
      (cnt := (Atom.var y).slotNw locs - sp.restOff)
      (by have := hkm.2; simp only [Atom.slotNw] at *; omega) hm' (by omega) hρ _ hw' (n + t.size) d
    simp only [withinB, hP, hQ]
    simp [opsBelowB, regs_lt hm', hkm.1]
  have hP := memArm_within ihP hm' (by omega) hρ tm.up hw' (b := BP) (by decide)
    (scrutLoc sc locs n + payloadOff t.data.shape) (n + t.size) d
  have hQ := restArm_within ihQ hm' (by omega) hρ tm.up hw' sp.mode sp.tag (scrutLoc sc locs n)
    (payloadOff t.data.shape) (n + t.size) d
  simp only [withinB, hP, hQ]
  simp [opsBelowB, regs_lt hm', scrutPre_within hm' _ hρ]

theorem within_take {t u : Ty} {N : Nat} {dflt : Inhabited t.carrier} (p : Place varTypes (.slots t N))
    (i : Atom varTypes .usize) (k : Exp fnSigs (t :: varTypes) u) (ih : WithinAll fnSigs targets k) :
    WithinAll fnSigs targets (Exp.take (dflt := dflt) p i k) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have hm' : FR ≤ m := by split at hm <;> omega
  have hk := memArm_within ih hm' hm hρ tm.up (by simpa using hw) (b := RA) (by decide) 0 n d
  simp only [lowerM]
  simp only [withinB_seq, hk]
  simp [withinB, placeAddr_within hm' _ hρ, elemAddr_within hm' _ hρ]

theorem within_put {t u : Ty} {N : Nat} (p : Place varTypes (.slots t N))
    (i : Atom varTypes .usize) (a : Atom varTypes t) (k : Exp fnSigs varTypes u) (ih : WithinAll fnSigs targets k) :
    WithinAll fnSigs targets (.put p i a k) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  have hm' : FR ≤ m := by omega
  simp [lowerM, withinB, atomTo_within hm' _ hρ, placeAddr_within hm' _ hρ,
    elemAddr_within hm' _ hρ, copyB_within' hm', regs_lt_FR, ih tm locs n d m hm hρ hw]

/-- A borrow `&p` or `&mut p`: the body under the reference's location, and the continuation under
its result's. -/
theorem within_borrow {t u v : Ty} (p : Place varTypes t) {body : Exp fnSigs (t :: varTypes) u'} {k : Exp fnSigs (u :: varTypes) v}
    {tmb : Tl} (ihb : WithinAll fnSigs targets body) (ihk : WithinAll fnSigs targets k) (hb : tmb.wk u' = 0)
    (hm : FR + slotsIn ρ + max body.slotNeed k.slotNeed ≤ m) (hρ : SlotsBelow ρ m) (tm : Tl)
    (hw : tm.wk v ≤ m) (n d : Nat) :
    withinB (.seq (.tick (.ref p.depth)) (.seq (borrowSet p ρ n)
      (.seq (lowerM (targets := targets) body tmb ⟨p.bindLoc ρ n :: ρ, n + 8 + u.size, n + 8⟩)
        (lowerM (targets := targets) k tm.up ⟨.own (n + 8) :: ρ, n + 8 + u.size, d⟩)))) m = true := by
  have := Nat.le_max_left body.slotNeed k.slotNeed; have := Nat.le_max_right body.slotNeed k.slotNeed
  have hm' : FR ≤ m := by omega
  simp [withinB, borrowSet_within hm' _ hρ,
    within_push ihb (by omega) hρ _ (Place.bindLoc_base? _ _ _) tmb _ _ (by omega)]
  exact within_push ihk (by omega) hρ (.own _) rfl _ _ _ (by simpa using hw)

/-- A borrow of two places: the body under the two references' locations, and the continuation
under its result's. -/
theorem within_borrow2 {T u v : Ty} (p : Place varTypes (.pair T T))
    {body : Exp fnSigs (T :: T :: varTypes) (.pair u (.pair T T))} {k : Exp fnSigs (u :: varTypes) v}
    (ihb : WithinAll fnSigs targets body) (ihk : WithinAll fnSigs targets k)
    (hm : FR + slotsIn ρ + max body.slotNeed k.slotNeed ≤ m) (hρ : SlotsBelow ρ m) (tm : Tl)
    (hw : tm.wk v ≤ m) (n d : Nat) :
    withinB (lowerM (targets := targets) (.borrowMut2 p body k) tm ⟨ρ, n, d⟩) m = true := by
  have := Nat.le_max_left body.slotNeed k.slotNeed; have := Nat.le_max_right body.slotNeed k.slotNeed
  have hm' : FR ≤ m := by omega
  have hr := regs_lt hm'
  have hb := ihb (borrowTl2 u T) (.ref (n + 8) :: .ref n :: ρ) (n + 16 + u.size) (n + 16) m
    (by simp [slotsIn]; omega) ((hρ.cons fun _ h => by cases h).cons fun _ h => by cases h) (by simp)
  simp [lowerM, withinB, placeAddr_within hm' _ hρ, pairStore, opsBelowB, hr, hb]
  exact within_push ihk (by omega) hρ (.own _) rfl _ _ _ (by simpa using hw)

/-- The parts of a loop's frame bound. -/
theorem loop_bound {B A C X Y K m : Nat} (h : B + max (A + C + max X Y) (A + K) ≤ m) :
    B + A + C + X ≤ m ∧ B + A + C + Y ≤ m ∧ B + A + K ≤ m := by
  have := Nat.le_max_left (A + C + max X Y) (A + K); have := Nat.le_max_right (A + C + max X Y) (A + K)
  have := Nat.le_max_left X Y; have := Nat.le_max_right X Y
  omega

theorem within_loop {ts : List Ty} {s u : Ty} (N : Nat) (cs : Carry varTypes ts) (init : Atom varTypes s)
    (c : Exp fnSigs (.usize :: s :: varTypes) .bool) (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts)))
    (k : Exp fnSigs (s :: varTypes) u) (ihc : WithinAll fnSigs targets c) (ihb : WithinAll fnSigs targets body) (ihk : WithinAll fnSigs targets k) :
    WithinAll fnSigs targets (.loop N cs init c body k) := by
  intro tm locs n d m hm hρ hw
  simp only [Exp.slotNeed] at hm
  obtain ⟨hm₁, hm₂, hm₃⟩ := loop_bound hm
  have := Nat.le_max_left 1 c.slotNeed; have := Nat.le_max_right 1 c.slotNeed
  have := Nat.le_max_left s.slotN body.slotNeed; have := Nat.le_max_right s.slotN body.slotNeed
  have hm' : FR ≤ m := by omega
  have hr := regs_lt hm'
  have hwu := (Tl.wk_up _ tm) ▸ hw
  have hbA : Exp.bodyW c body k = true → Exp.accSlot c body k = true := fun h => by
    simp only [Exp.bodyW, Bool.and_eq_true] at h; exact h.1.1.1.1
  have hN : Exp.bodyW c body k = true → (Ty.pair s (.tup ts)).slotN = s.slotN := fun h => by
    simp only [Exp.bodyW, Bool.and_eq_true, decide_eq_true_eq] at h; unfold Ty.slotN; rw [h.1.1.2]
  have hpos : Exp.accSlot c body k = true → 1 ≤ s.slotN := fun hA =>
    Ty.slotN_pos (by simp only [Exp.accSlot, Bool.and_eq_true] at hA; exact hA.1.1.1)
  cases hA : Exp.accSlot c body k <;> cases hC : Exp.cntSlot c body <;>
    cases hB : Exp.bodyW c body k <;> cases hW : c.Conf (.word FR)
  all_goals try (have h' := hbA hB; rw [hA] at h'; cases h')
  all_goals try have := hpos hA
  all_goals
    simp only [hA, hC, hB, hW, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm₁ hm₂ hm₃
    simp only [lowerM, hA, hC, hB, hW, accLoc, cntLoc, bodyTl, flagTl, bodyLoc,
      Bool.false_eq_true, ↓reduceIte]
    simp [withinB, opsBelowB, cntTest, cntEnter, cntNext, cntInit, accNext, accInit, flagLoad,
      hr, atomTo_within hm' _ hρ, copyB_within' hm', Loc.off]
  all_goals and_intros
  all_goals first
    | omega
    | exact atomSlots_within hm' _ hρ _ _ fun j hj => by omega
    | exact ldSlots_within _ BP _ hr.1 _ _ fun j hj => by omega
    | exact movSlots_within _ _ _ (fun j hj => by omega) fun j hj => by omega
    | refine ihc _ _ _ _ _ ?_ ?_ (by simp [Tl.wk, show Ty.bool.slotN = 1 from rfl] <;> omega)
    | refine ihb _ _ _ _ _ ?_ ?_ (by
        first | (simp [Tl.wk]; done) | (simp only [Tl.wk, hN hB]; omega))
    | refine ihk _ _ _ _ _ ?_ ?_ hwu
  all_goals first
    | (simp; omega)
    | (refine SlotsBelow.cons (SlotsBelow.cons hρ ?_) ?_ <;> intro k hk <;>
        simp at hk ⊢ <;> omega)
    | (refine SlotsBelow.cons hρ ?_; intro k hk; simp at hk ⊢ <;> omega)

end

/-- Each target's convention fits its member's types (`SigConv.Fits`), so that every call by
signature passes its argument words through scratch slots. This is proof-only evidence. -/
def TargetsFit (targets : List CallTarget) : Prop :=
  ∀ {s : FSig} (m : FMem s fnSigs), (targets.getD m.idx default).conv.Fits s.params s.ret

/-- Over no signatures, every list of targets fits. -/
theorem TargetsFit.nil (targets : List CallTarget) : TargetsFit (fnSigs := []) targets :=
  fun m => nomatch m

/-- A call by signature whose convention fits its types stays within the frame: its argument
words are scratch slots below `FR`, and its result lands in scratch slots or at a word destination
that the tail mode's bound covers. -/
theorem within_callSig {varTypes ps : List Ty} {r : Ty} {tg : CallTarget} (args : Args varTypes ps)
    (hfit : tg.conv.Fits ps r) (tm : Tl) (locs : List Loc) (n d m : Nat) (hm : FR + slotsIn locs ≤ m)
    (hρ : SlotsBelow locs m) (hw : tm.wk r ≤ m) :
    withinB (callSigCode tg r args tm ⟨locs, n, d⟩) m = true := by
  have hm' : FR ≤ m := by omega
  have hq := hfit.slots
  have := regs_lt hm'
  have hA := argsPass_within hm' tg.conv.wordParam args hρ n 0 (by omega)
  have hops : opsBelowB (sigOps tg.conv ps) m = true := callOpsB_below tg.conv.retPtr ps hm' hq
  have hlen : (sigOps tg.conv ps).length = FR + (if tg.conv.retPtr then 1 else 0) + ps.length :=
    callOpsB_length _ _
  -- a result in words has at most two slots
  have hret : tg.conv.retPtr = false → r.slotN ≤ 2 := fun h => by
    rcases hfit.ret h with h' | h'
    · simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.2
    · simp [Ty.slotN, h']
  -- the callee returns through operands of its own frame
  have hrs : opsBelowB (sigRet tg.conv r) ((sigOps tg.conv ps).length + r.slotN) = true := by
    simp only [sigRet, hlen]; split
    · simp [opsBelowB, RA, FR]; omega
    · simp only [opsBelowB, retSlots, List.all_map, List.all_eq_true, List.mem_range]
      intro j hj; simp only [Function.comp, decide_eq_true_eq]; omega
  have hrl : (sigRet tg.conv r).length = if tg.conv.retPtr then 1 else r.slotN := by
    simp only [sigRet]; split <;> simp [retSlots]
  cases hr : tg.conv.retPtr <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, true_implies]
      at hret hlen hrl <;>
    cases tm <;> simp only [Tl.wk] at hw <;>
    simp only [callSigCode, hr, sigFrame, withinB, Bool.and_eq_true, decide_eq_true_eq, hA, hrs,
      hops, hrl, true_and, and_true, Bool.false_eq_true, ↓reduceIte] <;>
    (try simp only [opsBelowB, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]) <;>
    (try simp only [RRES, RY, REXT, FR, BP] at *) <;> (try omega)
  all_goals (repeat' constructor) <;> (try simp only [RRES, RY, REXT, FR] at *) <;> first
    | omega
    | exact ldSlots_within _ BP _ (by simp only [BP] at *; omega) _ _ fun j hj => by omega
    | exact stSlots_within _ BP _ (by simp only [BP] at *; omega) _ _ fun j hj => by omega

/-- A call with reference arguments by signature stays within the caller's frame, as its
continuation does, when its target's convention fits the member's types. -/
theorem within_callRefSig {varTypes ps os : List Ty} {r u : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs) (args : RArgs varTypes ps os)
    (k : Exp fnSigs (r :: varTypes) u)
    (hfit : (targets.getD m.idx default).conv.Fits ps (.pair r (.tup os)))
    (ihk : WithinAll fnSigs targets k) : WithinAll fnSigs targets (.callRef m args k) := by
  intro tm locs n d mm hm hρ hw
  simp only [Exp.slotNeed] at hm
  have hm' : FR ≤ mm := by omega
  have hq := hfit.slots
  have := regs_lt hm'
  generalize hc : (targets.getD m.idx default).conv = c at hfit
  have hA := rargsPass_within hm' c.wordParam args hρ n hq
  have hops : opsBelowB (sigOps c ps) mm = true := callOpsB_below c.retPtr ps hm' hq
  have hlen : (sigOps c ps).length = FR + (if c.retPtr then 1 else 0) + ps.length :=
    callOpsB_length _ _
  have hk := fun x => ihk tm.up (.own (n + args.temps c.wordParam 0) :: locs)
    x d mm (by simp; omega) (hρ.cons fun k hk => by simp at hk) (by simpa using hw)
  -- a result in words has at most two slots, as the Core result that pairs it with more does
  have hret : c.retPtr = false → r.slotN ≤ 2 := fun h => by
    have := Ty.size_le_pair r (.tup os)
    rcases hfit.ret h with h' | h'
    · have hle : r.slotN ≤ (Ty.pair r (.tup os)).slotN :=
        Nat.div_le_div_right (Nat.add_le_add_right this 7)
      simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact Nat.le_trans hle h'.2
    · simp only [Ty.slotN]; omega
  -- the callee returns through operands of its own frame
  have hrs : opsBelowB (sigRet c r) ((sigOps c ps).length + r.slotN) = true := by
    simp only [sigRet, hlen]; split
    · simp [opsBelowB, RA, FR]; omega
    · simp only [opsBelowB, retSlots, List.all_map, List.all_eq_true, List.mem_range]
      intro j hj; simp only [Function.comp, decide_eq_true_eq]; omega
  have hrl : (sigRet c r).length = if c.retPtr then 1 else r.slotN := by
    simp only [sigRet]; split <;> simp [retSlots]
  simp only [lowerM, hc]
  cases hr : c.retPtr <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, true_implies]
      at hret hlen hrl <;>
    simp only [sigFrame, withinB, Bool.and_eq_true, decide_eq_true_eq, hA, hrs, hops, hrl, true_and,
      and_true, Bool.false_eq_true, ↓reduceIte] <;>
    (try simp only [opsBelowB, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]) <;>
    and_intros <;> (try simp only [RRES, RY, REXT, FR, BP] at *) <;> first
    | trivial
    | exact hk _
    | omega
    | exact stSlots_within _ BP _ (by simp only [BP] at *; omega) _ _ fun j hj => by omega

/-- Lowered code stays within its frame: the scratch slots `FR`, the slots of the slot-resident
variables in context, and `Exp.slotNeed` more for its own slot-resident binders. Every call
declares `FR` and its body's `slotNeed`, and its body stays within them. This holds for every term
in the lowered fragment, where extern calls take at most `FR - REXT` argument words. -/
theorem lowerM_within (hfit : TargetsFit (fnSigs := fnSigs) targets) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (h : e.memOk = true) : WithinAll fnSigs targets e := by
  induction e <;> try (simp only [Exp.memOk, Bool.and_eq_true] at h)
  case call m args =>
    intro tm locs n d m' hm hρ hw
    exact within_callSig args (hfit m) tm locs n d m' (by simpa [Exp.slotNeed] using hm) hρ hw
  case callRef m args k ihk =>
    exact within_callRefSig m args k (hfit m) (ihk h.2)
  case atom a => exact within_atom a
  case let_ e₁ e₂ ih₁ ih₂ => exact within_let e₁ e₂ (ih₁ h.1) (ih₂ h.2)
  case ite c e₁ e₂ ih₁ ih₂ => exact within_ite c e₁ e₂ (ih₁ h.1) (ih₂ h.2)
  case prim p args => exact within_prim p args
  case callB name body args ih => exact within_call name body args (by simpa using h.2) (ih h.1)
  case ok a => exact within_ok a
  case err a => exact within_err a
  case match_ sc eE eO ihE ihO => exact within_match sc eE eO (ihE h.1) (ihO h.2)
  case ext sig args => exact within_ext args (by simp [Exp.memOk, h])
  case extMut sig args k ih => exact within_extMut args k (by simp [Exp.memOk, h]) (ih h.2)
  case mk c args => exact within_mk c args
  case read p => exact within_read p
  case assign p a k ih => exact within_assign p a k (ih h.2)
  case case sc sp eP eQ ihP ihQ => exact within_case sc sp eP eQ (ihP h.1.2) (ihQ h.2)
  case put p i a k ih => exact within_put p i a k (ih h.2)
  case take _ _ _ dflt p i k ih => exact within_take (dflt := dflt) p i k (ih h.2)
  case borrowShr p body k ihb ihk =>
    intro tm locs n d m hm hρ hw
    exact within_borrow p (ihb h.1.2) (ihk h.2) rfl hm hρ tm hw n d
  case borrowMut p body k ihb ihk =>
    intro tm locs n d m hm hρ hw
    exact within_borrow p (ihb h.1.2) (ihk h.2) rfl hm hρ tm hw n d
  case borrowMut2 p body k ihb ihk =>
    intro tm locs n d m hm hρ hw
    exact within_borrow2 p (ihb h.1.2) (ihk h.2) hm hρ tm hw n d
  case callRefB name req body args k ihb ihk =>
    exact within_callRef name req body args k (by simpa using h.1.2) (ihb h.1.1.2) (ihk h.2)
  case guard g =>
    intro tm locs n d m hm hρ hw
    have hm' : FR ≤ m := by simp only [Exp.slotNeed] at hm; omega
    simp [lowerM, withinB, guardCode_within hm' _ hρ]
  case loop N cs init c body k ihc ihb ihk =>
    exact within_loop N cs init c body k (ihc h.1.1.2) (ihb h.1.2) (ihk h.2)

end Millipede.Flat

namespace Millipede.Lin

/-- The main statement of a lowered program stays within its scratch frame. -/
theorem lowerProg_within (p : Program) (hi : p.init.memOk = true) (hs : p.step.memOk = true) :
    withinB (Flat.lowerProg p).main (Flat.lowerProg p).frame = true := by
  have hm : Flat.FR ≤ Flat.FR + max p.init.slotNeed p.step.slotNeed := Nat.le_add_right _ _
  have hρ : Flat.SlotsBelow [.own 0] (Flat.FR + max p.init.slotNeed p.step.slotNeed) :=
    Flat.SlotsBelow.of_none fun i => by cases i <;> rfl
  have := Nat.le_max_left p.init.slotNeed p.step.slotNeed
  have := Nat.le_max_right p.init.slotNeed p.step.slotNeed
  have h1 := Flat.lowerM_within (Flat.TargetsFit.nil []) _ hi .none [] p.State.size 0
    (Flat.FR + max p.init.slotNeed p.step.slotNeed) (by simp [Flat.slotsIn]; omega)
    (Flat.SlotsBelow.of_none fun _ => rfl) (by simp)
  have h2 := Flat.lowerM_within (Flat.TargetsFit.nil []) _ hs (.whole 0) [.own 0] p.State.size 0
    (Flat.FR + max p.init.slotNeed p.step.slotNeed) (by simp [Flat.slotsIn]; omega) hρ
    (by simp [Flat.Tl.wk])
  have h3 := Flat.lowerM_within (Flat.TargetsFit.nil []) _ hs .none [.own 0] (p.State.size + p.State.size) p.State.size
    (Flat.FR + max p.init.slotNeed p.step.slotNeed) (by simp [Flat.slotsIn]; omega) hρ (by simp)
  have hbp : Flat.BP < Flat.FR + max p.init.slotNeed p.step.slotNeed := by
    simp only [Flat.BP, Flat.FR]; omega
  simp only [Flat.lowerProg, Flat.stepCode]
  split <;> simp [withinB, opsBelowB, h1, h2, h3, hbp, Flat.copyB_within' hm]


/-- Lowered code stays within its frames, so its linearization is well formed, as `select`
assumes. -/
theorem lower_linearize_wf {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp)
    (M : Nat) : (linearize fp M).Wf := by
  unfold Flat.lower at hl
  split at hl
  · rename_i hok
    cases hl
    simp only [Bool.and_eq_true] at hok
    exact linearize_wf _ M (withinB_spec _ _ (lowerProg_within p hok.1 hok.2))
  · cases hl

end Millipede.Lin
