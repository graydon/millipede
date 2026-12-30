module

public import Millipede.Compile.LowerSimSyscall
import Millipede.Core.SemSteps

/-!
# The simulation of a call

`call_sim` proves that a call simulates, whether it calls a Millipede function, a C function or
a system call. The code of the arguments leaves words that represent the passed values,
`callView_holds`. The callee is reached only through what `Callees` says of it, `Realises`,
`RealisesC` or `syscall_perform`, which gives an outcome that answers the call as Core does,
`StmtAnswers`; `call_step` follows the call statement from any such answer. The final values
are written back, `writeBack_inv`, and the result words, or the hidden result buffer, are stored
at the destination.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Slots and memory after a call -/

/-- `n` fresh slots are the next `n` slots. -/
private theorem freshSlots_ok {α : Type} :
    ∀ (l : List α) {a a' : Alloc} {ds : List Nat},
      l.mapM (fun _ => freshSlot) a = .ok (ds, a') →
        ds = (List.range l.length).map (a.nextSlot + ·) ∧
          a' = { a with nextSlot := a.nextSlot + l.length }
  | [], a, a', ds, h => by
    simp only [List.mapM_nil, M.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _ :: l, a, a', ds, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨_, a₁, hBind₁⟩ := M.bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind₁.1
    obtain ⟨ds', _, hBind₂⟩ := M.bind_ok.1 hBind₁.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hBind₂.2
    obtain ⟨rfl, rfl⟩ := freshSlots_ok l hBind₂.1
    refine ⟨?_, by simp [Nat.add_assoc, Nat.add_comm 1]⟩
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
    exact
      congrArg (_ :: ·)
        (List.map_congr_left fun _ _ => by
          simp
          omega)

/-- Setting slots to a list of words changes only those slots. -/
private theorem setAll_slots {w : Nat} :
    ∀ (frame : Flat.Frame w) (ns : List Nat) (vs : List (Word w)) (k : Nat),
      k ∉ ns → (frame.setAll ns vs).slots k = frame.slots k
  | _, [], _, _, _ | _, _ :: _, [], _, _ => rfl
  | frame, n :: ns, v :: vs, k, h => by
    simp only [List.mem_cons, not_or] at h
    rw [Flat.Frame.setAll, setAll_slots _ ns vs k h.2]
    simp [Frame.set_slots, h.1]

/-- Setting distinct slots to as many words puts each word in its slot. -/
private theorem setAll_map {w : Nat} :
    ∀ (frame : Flat.Frame w) (ns : List Nat) (vs : List (Word w)),
      ns.Nodup → ns.length = vs.length → ns.map (frame.setAll ns vs).slots = vs
  | _, [], [], _, _ => rfl
  | frame, n :: ns, v :: vs, nd, len => by
    rw [List.nodup_cons] at nd
    simp [Flat.Frame.setAll, setAll_slots _ ns vs n nd.1,
      setAll_map _ ns vs nd.2 (by simpa using len)]
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp at h

/-- Setting slots via `setAll` preserves the frame's data block base address. -/
@[simp]
private theorem setAll_dataAddr' {w : Nat} :
    ∀ (frame : Flat.Frame w) (ns : List Nat) (vs : List (Word w)),
      (frame.setAll ns vs).dataAddr = frame.dataAddr
  | _, [], _ | _, _ :: _, [] => rfl
  | frame, n :: ns, v :: vs => by
    rw [Flat.Frame.setAll, setAll_dataAddr' _ ns vs]
    rfl

/-- Hypotheses establishing `Inv` after a call from an `InvStateCtx`. This is proof-only
evidence. -/
private structure AfterCallIn {width : Width} (c : InvStateCtx width)
    (fstAfter : Flat.State width.bits) (steps : Nat) : Prop where
  /-- state invariant before the call -/
  inv : Inv c.run c.scope c.alloc c.state c.flatState
  /-- allocated slots are preserved -/
  slots : ∀ n, n < c.alloc.nextSlot → fstAfter.frame.slots n = c.flatState.frame.slots n
  /-- data block base address is preserved -/
  dataAddr : fstAfter.frame.dataAddr = c.flatState.frame.dataAddr
  /-- memory regions are preserved -/
  regions : fstAfter.mem.regions = c.flatState.mem.regions
  /-- cell bytes and non-free bytes are preserved -/
  bytes :
    ∀ a,
      (c.run.free a = false ∨
          ∃ cell ∈ cellsOf c.run c.scope, ∃ s, cell.span width = some s ∧ s.contains a = true) →
        fstAfter.mem.bytes a = c.flatState.mem.bytes a
  /-- step bound covers pre-call cost -/
  stepsLe : c.flatState.cost ≤ (c.run.work + 1) * steps
  /-- call cost is preserved -/
  costEq : fstAfter.cost = c.flatState.cost

/-- `Inv` holds after a call that keeps the slots allocated before and the regions, changes no
byte of a cell or outside the free stack, and makes the events those of the Core call. -/
private theorem inv_afterCall {width : Width} {c : InvStateCtx width}
    {fstAfter : Flat.State width.bits} {steps : Nat} (inp : AfterCallIn c fstAfter steps) :
    Inv c.run c.scope c.alloc
      { c.state with
        world := fstAfter.world, steps }
      fstAfter :=
  ({ inp.inv with
          cost := inp.stepsLe
          cells :=
            ⟨inp.inv.cells.1, fun i cell v hc hv =>
              (inp.inv.cells.2 i cell v hc hv).congrMem rfl fun s hs a ha =>
                inp.bytes a (.inr ⟨cell, List.mem_of_getElem? hc, s, hs, ha⟩)⟩
          spans := by
            simpa only [SpansOk, Memory.readable, Memory.writable, inp.regions] using inp.inv.spans
          hiddenBuf := by
            simpa only [HiddenOk, Memory.writable, inp.regions] using inp.inv.hiddenBuf
          regions := inp.regions.trans inp.inv.regions, world := rfl
          untouched := fun a free notSpans =>
            (inp.bytes a (.inl free)).trans (inp.inv.untouched a free notSpans) } :
        Inv c.run c.scope c.alloc
          { c.state with
            world := fstAfter.world, steps }
          { c.flatState with
            mem := fstAfter.mem, world := fstAfter.world }).frame
    ⟨fun n mem =>
      inp.slots n (mem.elim (inp.inv.allocated.slots n · |>.1) (inp.inv.allocated.hidden n)), rfl,
      rfl, inp.dataAddr, inp.costEq⟩

/-! ## Reaching the callee -/

/-- Witness that a call statement answers Core's call with outcomes `raw` and `out`. This is
proof-only evidence. -/
private structure StmtAnswersOut {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (stmt : Flat.Stmt) (dsts : List Nat)
    (fst : Flat.State width.bits) (r : CallResult) (raw out : CallOutcome width.bits) : Prop where
  /-- statement reaches the post-call Flat state -/
  reaches :
    Reaches run.flat stmt fst
      { fst with
        frame := fst.frame.setAll dsts raw.results, mem := raw.mem, world := raw.world }
  /-- raw result count matches destination slot count -/
  resultsLen : raw.results.length = dsts.length
  /-- raw and cut outcomes answer Core's call -/
  answers : Answers run sig conv passed words fst.mem r raw out

/-- Spec that `stmt` answers a call from `fst` as Core's call answers it with `r`, writing the
result words into `dsts` and adopting the matching outcome's memory and events. Proof-only
evidence. -/
private def StmtAnswers {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (stmt : Flat.Stmt) (dsts : List Nat)
    (fst : Flat.State width.bits) (r : CallResult) : Prop :=
  ∃ raw out, StmtAnswersOut run sig conv passed words stmt dsts fst r raw out

/-- Whether a callee uses the C calling convention. -/
private def calleeIsC : Callee → Bool
  | .externC _ => true
  | _ => false

/-- A call of a Millipede function or a C function that the Core call answers gives back, through
`Callees` alone, a `StmtAnswers` witness for `.call`. -/
private theorem callee_stmt_answers {width : Width} {run : Run width} {callee : Callee}
    {sig : Sig} :
    ∀ {args : List Atom} {sym : String} {conv : Convention} {passed : List Val}
      {result : CallResult} {hidden words : List Flat.Operand} {base : Nat}
      {fst : Flat.State width.bits},
      Callees run (.call callee sig args) →
        (callee = .fn sym ∨ callee = .externC sym) →
        CallInput run sig conv passed
          ((hidden.map fun op => (op.eval fst.frame).toNat) ++
            words.map fun op => (op.eval fst.frame).toNat)
          fst.mem →
        run.core.call callee sig passed fst.world = some result →
        StmtAnswers run sig conv passed
          ((hidden.map fun op => (op.eval fst.frame).toNat) ++
            words.map fun op => (op.eval fst.frame).toNat)
          (.call sym (hidden ++ words) ((List.range conv.resultWords).map (base + ·))
            (calleeIsC callee))
          ((List.range conv.resultWords).map (base + ·)) fst result := by
  intro args sym conv passed result hidden words base fst callees hsym input core
  let ws :=
    (hidden.map fun op => (op.eval fst.frame).toNat) ++
      words.map fun op => (op.eval fst.frame).toNat
  let dsts := (List.range conv.resultWords).map (base + ·)
  have opsBV : ws.map (BitVec.ofNat width.bits) = (hidden ++ words).map (·.eval fst.frame) := by
    simp [ws, List.map_append, Function.comp_def]
  have finish :
    ∀ {isC : Bool} {raw out : CallOutcome width.bits},
      run.flat.env sym fst.world (ws.map (BitVec.ofNat width.bits)) fst.mem = some raw →
        Represents width (calleeFree run) sig conv ws fst.mem
          (callView width sig conv passed ws fst.mem).spans result out →
        raw.mem = out.mem →
        raw.world = out.world →
        CutTo width sig raw.results out.results →
        StmtAnswers run sig conv passed ws (.call sym (hidden ++ words) dsts isC) dsts fst result :=
    @fun isC raw out env rep same world cut => by
      have rawLen : raw.results.length = conv.result.wordCount :=
        cut.1.trans
          ((List.length_map ..).symm.trans
            (resultRepresents_length
              ⟨width, conv.result, sig.result, result.result, ws, out.results.map BitVec.toNat,
                out.mem⟩
              rep.result))
      have dstLen : raw.results.length = dsts.length := by
        simpa [dsts, Convention.resultWords] using rawLen
      rw [opsBV, List.map_append] at env
      exact
        ⟨raw, out, ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, env, dstLen]⟩, dstLen,
          rep, same, world, by
          simpa only [Convention.resultWords, List.take_of_length_le (Nat.le_of_eq rawLen)] using
            cut⟩
  rcases hsym with rfl | rfl
  · obtain ⟨out, env, rep⟩ :=
      callees.fns sym sig (by simp [callSites]) conv input.convOk passed fst.world result ws fst.mem
        input.bounded input.view input.free core
    exact
      finish env rep rfl rfl
        ⟨rfl, fun k x y hx hy => by
          rw [hx] at hy
          cases hy
          rfl⟩
  · obtain ⟨out, hRaw, rep⟩ :=
      callees.externs sym sig (by simp [externSites]) conv input.convOk passed fst.world result ws
        fst.mem input.bounded input.view input.free core
    obtain ⟨raw, env, rfl⟩ := hRaw
    exact finish env rep rfl rfl (cutTo_cutResults sig raw.results)

/-! ## The hidden result buffer -/

/-- Properties of a fresh hidden result buffer allocated for a call whose result class is
`.hidden bytes`. This is proof-only evidence. -/
private structure HiddenBufInfo {width : Width} (run : Run width) (scope : Scope) (sig : Sig)
    (a₁ a₂ : Alloc) (fst : Flat.State width.bits) (bytes : Nat) (dest : Dest) (hidden : Hidden)
    (baseSlot : Nat) (mid : Alloc) (off : Nat) : Prop where
  /-- `copy` lowers `hidden.copyOut` from the hidden buffer to `dest` -/
  copyOk : copy scope.width sig.result (.mem baseSlot 0) dest mid = .ok (hidden.copyOut, a₂)
  /-- base address slot is fresh above `a₁` -/
  slotGe : a₁.nextSlot ≤ baseSlot
  /-- base address slot lies below `mid` -/
  slotLt : baseSlot < mid.nextSlot
  /-- `mid` is at or above `a₁` -/
  midGe : a₁.nextSlot ≤ mid.nextSlot
  /-- hidden pointer word evaluates to `run.dataAddr + off` -/
  wordsEq : hidden.words.map (fun op => (op.eval fst.frame).toNat) = [run.dataAddr + off]
  /-- base address slot holds `run.dataAddr + off` -/
  slotVal : (fst.frame.slots baseSlot).toNat = run.dataAddr + off
  /-- buffer starts at or above `a₁.dataTop` -/
  offGe : a₁.dataTop ≤ off
  /-- buffer ends within `a₂.dataTop` -/
  offFits : off + bytes ≤ a₂.dataTop
  /-- result type size equals `bytes` -/
  sizeEq : sig.result.size width = bytes

/-- Post-state produced by a call's hidden result pointer code, either empty when unused or a
fresh data-block buffer whose address is held in the pointer word and slot `t₀` together with the
lowered copy code to `dest`. Proof-only evidence. -/
private def HiddenAfter {width : Width} (run : Run width) (scope : Scope) (sig : Sig)
    (a₁ a₂ : Alloc) (fst : Flat.State width.bits) (cls : ResultClass) (dest : Dest)
    (hidden : Hidden) : Prop :=
  match cls with
  | .hidden bytes =>
    hidden.dest = .none ∧
      ∃ baseSlot mid off, HiddenBufInfo run scope sig a₁ a₂ fst bytes dest hidden baseSlot mid off
  | _ => hidden = ⟨.skip, [], .skip, dest⟩ ∧ a₂ = a₁

/-- `tempFor` on a type returning via a hidden result buffer allocates a frame slot and address. -/
private theorem tempFor_of_hidden {width : Width} {ty : Ty} (noRef : Lower.Ty.holdsRef ty = false)
    (big : 2 * width.bytes < ty.size width) :
    tempFor width ty =
      (do
        let off ← allocData width ty
        let t ← freshSlot
        return (.frameAddr t off, .mem t 0, .mem t 0)) := by
  cases ty with
  | unit => simp [Ty.size, Ty.shape] at big
  | scalar s =>
    have hLe8 := (Scalar.bytes_le width s).2.2
    simp [Ty.size, Ty.shape] at big
    cases width.valid with
    | inl h =>
      simp [Width.bytes, h] at big
      omega
    | inr h =>
      simp [Width.bytes, h] at big
      omega
  | ref _ _
  | slice _ _ => simp [Lower.Ty.holdsRef] at noRef
  | _ => simp [tempFor]

/-- Computes a hidden result buffer's address into two consecutive fresh slots as a `FreshPhase`. -/
private theorem hiddenAddr_phase {width : Width} {c : InvStateCtx width}
    (hData : c.flatState.frame.dataAddr = c.run.dataAddr) :
    ∀ {after : Alloc} {slot off : Nat},
      c.alloc.nextSlot ≤ slot →
        Alloc.Grows c.alloc after →
        FreshPhase c.run.flat c.alloc after
          (.seq (.frameAddr slot off) (.bin (slot + 1) .add (.slot slot) (.imm 0))) c.flatState
          fun fst₂ =>
          fst₂.frame.slots slot = BitVec.ofNat width.bits (c.run.dataAddr + off) ∧
            fst₂.frame.slots (slot + 1) = BitVec.ofNat width.bits (c.run.dataAddr + off) :=
  fun {after} {slot off} hAbove growsH =>
  (FreshPhase.of_frameAddr (dst := slot) (off := off) (post := fun fst₁ =>
        fst₁.frame.slots slot = BitVec.ofNat width.bits (c.run.dataAddr + off)) hAbove
        (Alloc.Grows.refl _) (by simp [Frame.set_slots, hData])).seq
    fun _ _ hSlot0 =>
    FreshPhase.of_bin (dst := slot + 1) (op := .add) (lhs := .slot slot) (rhs := .imm 0) (by omega)
      growsH (by simp [Frame.set_slots, Flat.Operand.eval, Flat.BinOp.eval, hSlot0])

/-- Unpacks `tempFor` for a hidden-buffer result type into its frame allocation and slot. -/
private theorem hiddenOf_temp_unpack {width : Width} {ty : Ty} {bytes : Nat} :
    ∀ {before a3 : Alloc} {c1 : Flat.Stmt} {d : Dest} {src : Src},
      ResultClass.ofTy width ty = .ok (.hidden bytes) →
        tempFor width ty before = .ok ((c1, d, src), a3) →
        ∃ off a',
          allocData width ty before = .ok (off, a') ∧
            ((c1, d, src), a3) =
              ((.frameAddr a'.nextSlot off, .mem a'.nextSlot 0, .mem a'.nextSlot 0),
                { a' with nextSlot := a'.nextSlot + 1 }) := by
  intro before a3 c1 d src clsOk tempOk
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, big⟩ <;> try simp at h
  rw [tempFor_of_hidden noRef big] at tempOk
  obtain ⟨off, a', hT1⟩ := simBind_ok tempOk
  obtain ⟨_, _, hT2⟩ := simBind_ok hT1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hT2.1
  obtain ⟨hTrip, hA3⟩ := M.pure_ok.1 hT2.2
  exact ⟨off, a', hT1.1, Prod.ext hTrip.symm hA3.symm⟩

/-- Hidden-buffer branch of `hiddenOf_ready`, returning a `FreshPhase` with `HiddenWords` and
`HiddenAfter`. -/
private theorem hiddenOf_ready_hidden {width : Width} {c : InvStateCtx width} :
    ∀ {after : Alloc} {sig : Sig} {bytes : Nat} {dest : Dest} {hidden : Hidden},
      Inv c.run c.scope c.alloc c.state c.flatState →
        ResultClass.ofTy width sig.result = .ok (.hidden bytes) →
        hiddenOf c.scope sig (.hidden bytes) dest c.alloc = .ok (hidden, after) →
        after.dataMax ≤ c.run.dataBytes →
        FreshPhase c.run.flat c.alloc after hidden.code c.flatState fun fst' =>
          HiddenWords c.run c.scope fst'.mem (.hidden bytes)
              (hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
            HiddenAfter c.run c.scope sig c.alloc after fst' (.hidden bytes) dest hidden := by
  intro after sig bytes dest hidden inv clsOk lowered fits
  have growsH := grows_hiddenOf c.scope sig (.hidden bytes) dest c.alloc hidden after lowered
  obtain ⟨-, shape⟩ := ofTy_ok clsOk
  rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, big⟩ <;> simp at h
  subst h
  unfold hiddenOf at lowered
  obtain ⟨w1, _, h1⟩ := simBind_ok lowered
  rcases w1 with ⟨c1, d, src⟩
  obtain ⟨w2, a4, h2⟩ := simBind_ok h1.2
  rcases w2 with ⟨a, o⟩
  obtain ⟨_, _, h3⟩ := simBind_ok h2.2
  obtain ⟨out, a6, h4⟩ := simBind_ok h3.2
  obtain ⟨hHidEq, hAfterEq⟩ := M.pure_ok.1 h4.2
  subst hHidEq hAfterEq
  have tempOk := h1.1
  have copyOk := h4.1
  rw [inv.scopeWidth] at tempOk copyOk
  obtain ⟨off, hTemp⟩ := hiddenOf_temp_unpack clsOk tempOk
  obtain ⟨a', hAlloc, hTempEq⟩ := hTemp
  obtain ⟨hTrip, hA3⟩ := Prod.mk.inj hTempEq
  subst hA3
  obtain ⟨rfl, hPair⟩ := Prod.mk.inj hTrip
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  obtain ⟨hMemPair, hA4⟩ : _ ∧ _ := by simpa only [memDest, M.pure_ok] using h2.1
  subst hA4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hMemPair
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h3.1
  obtain ⟨lo, top, slotsEq⟩ := allocData_ok hAlloc
  have hCopyTop : a'.dataTop ≤ a6.dataTop :=
    (grows_copy width sig.result (.mem a'.nextSlot 0) dest { a' with nextSlot := a'.nextSlot + 2 }
        out a6 copyOk).top
  have home : FreshHome c.run c.alloc a6 ⟨sig.result, .frame off, true⟩ :=
    ⟨growsH, fits, by simp [varCell, Cell.slots], fun o h => by
      cases h
      dsimp only
      omega⟩
  obtain ⟨hApart, -, hSpanRest⟩ :=
    home.span inv (s := ⟨c.run.dataAddr + off, sig.result.size width, true⟩)
      (by simp [varCell, Cell.span])
  obtain ⟨hSpanFits, -, hWrRest⟩ := hSpanRest
  have hLt : c.run.dataAddr + off < 2 ^ width.bits :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) big)) hSpanFits
  obtain ⟨fst₂, r⟩ :=
    hiddenAddr_phase inv.dataAddr (slot := a'.nextSlot) (off := off) (by omega) growsH
  refine ⟨fst₂, ⟨r.reaches, r.fresh, growsH, ?_, ?_⟩⟩
  · exact
      ⟨c.run.dataAddr + off, by simp [Flat.Operand.eval, r.post.2, Nat.mod_eq_of_lt hLt], hSpanFits,
        by simpa [r.fresh.mem] using hWrRest.1, fun cell hc t ht => by
        rw [Span.disjoint_comm]
        exact hApart cell hc t ht⟩
  · exact
      ⟨rfl, a'.nextSlot, { a' with nextSlot := a'.nextSlot + 2 }, off, by
        simpa only [inv.scopeWidth] using copyOk, by simp [slotsEq],
        Nat.lt_add_of_pos_right (by decide), show c.alloc.nextSlot ≤ a'.nextSlot + 2 by omega, by
        simp [Flat.Operand.eval, r.post.2, Nat.mod_eq_of_lt hLt], by
        simp [r.post.1, Nat.mod_eq_of_lt hLt], lo, by omega, rfl⟩

/-- The code of a call's hidden result pointer changes only temporaries and leaves words that
`HiddenWords` accepts, a fresh buffer when the result goes through one. -/
private theorem hiddenOf_ready {width : Width} {c : InvStateCtx width} :
    ∀ {after : Alloc} {sig : Sig} {cls : ResultClass} {dest : Dest} {hidden : Hidden},
      Inv c.run c.scope c.alloc c.state c.flatState →
        ResultClass.ofTy width sig.result = .ok cls →
        hiddenOf c.scope sig cls dest c.alloc = .ok (hidden, after) →
        after.dataMax ≤ c.run.dataBytes →
        FreshPhase c.run.flat c.alloc after hidden.code c.flatState fun fst' =>
          HiddenWords c.run c.scope fst'.mem cls
              (hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
            HiddenAfter c.run c.scope sig c.alloc after fst' cls dest hidden := by
  intro after sig cls dest hidden inv clsOk lowered fits
  cases cls with
  | hidden bytes => exact hiddenOf_ready_hidden inv clsOk lowered fits
  | none
  | words _ _ =>
    obtain ⟨hHidEq, hAfterEq⟩ := M.pure_ok.1 lowered
    subst hAfterEq
    exact
      ⟨c.flatState,
        ⟨by
          rw [← hHidEq]
          exact Reaches.skip c.flatState, OnlyFresh.refl _ _, Alloc.Grows.refl _, by
          rw [← hHidEq]
          simp [HiddenWords], by
          rw [← hHidEq]
          simp [HiddenAfter]⟩⟩

/-! ## The call itself -/

/-- A byte of a cell lies in the data block below its top, or outside the free stack. -/
private theorem cell_byte {width : Width} {c : InvStateCtx width} :
    ∀ {cell : Cell} {span : Span} {addr : Nat},
      Inv c.run c.scope c.alloc c.state c.flatState →
        cell ∈ cellsOf c.run c.scope →
        cell.span width = some span →
        span.contains addr = true →
        c.run.dataAddr ≤ addr ∧ addr < c.run.dataAddr + c.alloc.dataTop ∨
          c.run.free addr = false := by
  intro cell span addr inv hc hs ha
  simp only [cellsOf, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨v, hv, hCell⟩ | target
  · rw [← hCell] at hs
    obtain ⟨off, home, hSpan⟩ := varCell_span hs
    rw [hSpan] at ha
    have hAlloc := inv.allocated.data v hv off home
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact .inl (by omega)
  · exact .inr (inv.runOk.targets cell target span hs addr ha)

/-- Pre-state of a lowered call statement, relating Core and Flat states, hidden result pointer
and argument words, fresh hidden buffer storage, and the borrow checker's guarantee. Proof-only
evidence. -/
private structure CallStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst : Flat.State width.bits) (sig : Sig) (conv : Convention) (vals : List Val)
    {cCall : Bool} (hw ws : List Nat) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the data block holds what was allocated -/
  fits : alloc.dataMax ≤ run.dataBytes
  /-- the convention is the signature's -/
  convOk : Convention.ofSig width sig = .ok conv
  /-- the arguments' words -/
  args : ArgsHold width (homeIn run scope) cCall conv.params sig.params vals ws
  /-- the hidden result pointer's words -/
  hidden : HiddenWords run scope fst.mem conv.result hw
  /-- the hidden buffer lies in the data block above the term's storage -/
  hiddenFresh :
    ∀ s ∈ (hiddenSpan conv (hw ++ ws)).toList,
      ∀ a, s.contains a = true → run.dataAddr + alloc.dataTop ≤ a ∧ a < run.dataAddr + run.dataBytes
  /-- the borrow checker's guarantee at the call -/
  sound : Borrow.NoAlias.apart (Borrow.NoAlias.argSpans sig.params vals) = true

/-- Context for stepping a call statement via `call_step`. This is data. -/
private structure CallStepCtx (width : Width) where
  /-- state invariant context before the call statement -/
  invCtx : InvStateCtx width
  /-- Core state after writing back finals -/
  stAfter : State
  /-- call signature -/
  sig : Sig
  /-- calling convention -/
  conv : Convention
  /-- evaluated argument values -/
  vals : List Val
  /-- passed argument values -/
  passed : List Val
  /-- C calling convention flag -/
  cCall : Bool
  /-- hidden pointer words -/
  hiddenWords : List Nat
  /-- argument words -/
  argWords : List Nat
  /-- callee being called -/
  callee : Callee
  /-- Core call result -/
  result : CallResult
  /-- Flat call statement -/
  stmt : Flat.Stmt
  /-- destination slots written by the call statement -/
  dsts : List Nat
  /-- Core step count -/
  steps : Nat

/-- Hypotheses for `call_step`. This is proof-only evidence. -/
private structure CallStepIn {width : Width} (c : CallStepCtx width) : Prop where
  /-- call start invariants -/
  start :
    CallStart c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState c.sig
      c.conv c.vals (cCall := c.cCall) c.hiddenWords c.argWords
  /-- Core `passArgs` produces `c.passed` -/
  passOk : c.invCtx.state.passArgs c.sig.params c.vals = some c.passed
  /-- Core call produces `c.result` -/
  callOk : c.invCtx.run.core.call c.callee c.sig c.passed c.invCtx.state.world = some c.result
  /-- Core `writeBack` produces `c.stAfter` -/
  backOk : c.invCtx.state.writeBack c.sig.params c.vals c.result.finals = some c.stAfter
  /-- destination slots are distinct and fresh above `c.invCtx.alloc` -/
  dstsOk : c.dsts.Nodup ∧ ∀ d ∈ c.dsts, c.invCtx.alloc.nextSlot ≤ d
  /-- all call words fit in target machine words -/
  bounded : ∀ w ∈ c.hiddenWords ++ c.argWords, w < 2 ^ width.bits
  /-- the call statement answers Core's call -/
  answers :
    CallInput c.invCtx.run c.sig c.conv c.passed (c.hiddenWords ++ c.argWords)
        c.invCtx.flatState.mem →
      c.invCtx.run.core.call c.callee c.sig c.passed c.invCtx.flatState.world = some c.result →
      StmtAnswers c.invCtx.run c.sig c.conv c.passed (c.hiddenWords ++ c.argWords) c.stmt c.dsts
        c.invCtx.flatState c.result
  /-- Core step count equals `c.steps` -/
  stepsEq : c.invCtx.state.steps = c.steps

/-- Postcondition of `call_step`. This is proof-only evidence. -/
private structure CallStepOut {width : Width} (c : CallStepCtx width)
    (fst' : Flat.State width.bits) : Prop where
  /-- call statement reaches `fst'` -/
  reach : Reaches c.invCtx.run.flat c.stmt c.invCtx.flatState fst'
  /-- state invariant holds after the call -/
  inv :
    Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc
      { c.stAfter with
        world := c.result.world, steps := c.steps }
      fst'
  /-- cost is unchanged by the call statement -/
  cost : fst'.cost = c.invCtx.flatState.cost
  /-- slots outside `c.dsts` are unchanged -/
  slots : ∀ n, n ∉ c.dsts → fst'.frame.slots n = c.invCtx.flatState.frame.slots n
  /-- non-cell bytes in the caller's data block are unchanged -/
  bytes :
    ∀ a,
      c.invCtx.run.dataAddr ≤ a →
        a < c.invCtx.run.dataAddr + c.invCtx.alloc.dataTop →
        (∀ cell ∈ cellsOf c.invCtx.run c.invCtx.scope,
          ∀ s, cell.span width = some s → s.contains a = false) →
        fst'.mem.bytes a = c.invCtx.flatState.mem.bytes a
  /-- result words cut to represented result words -/
  outs :
    ∃ outs : List (Word width.bits),
      resultRepresents width c.conv.result c.sig.result c.result.result
            (c.hiddenWords ++ c.argWords) (outs.map (·.toNat)) fst'.mem =
          true ∧
        CutTo width c.sig ((c.dsts.map fst'.frame.slots).take c.conv.resultWords) outs

/-- `CallStart` and a verified `callView` equation yield `CallInput`. -/
private theorem callInput_of_start {width : Width} {c : CallStepCtx width} (inp : CallStepIn c)
    (view :
      callView width c.sig c.conv c.passed (c.hiddenWords ++ c.argWords) c.invCtx.flatState.mem =
        ⟨true,
          argSpans width (homeIn c.invCtx.run c.invCtx.scope) c.sig.params c.vals ++
            (hiddenSpan c.conv (c.hiddenWords ++ c.argWords)).toList⟩) :
    CallInput c.invCtx.run c.sig c.conv c.passed (c.hiddenWords ++ c.argWords)
      c.invCtx.flatState.mem :=
  { convOk := inp.start.convOk, bounded := inp.bounded, view := by rw [view]
    free := fun a h => by
      simp only [calleeFree, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
        decide_eq_true_eq] at h
      have hf := inp.start.inv.runOk.free a h.1
      simp only [List.any_eq_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq, not_and,
        Nat.not_lt] at hf
      by_cases lo : c.invCtx.run.dataAddr ≤ a <;>
        simp [inp.start.inv.regions, frameRegion, Region.contains, lo, h.2] <;>
        exact hf }

/-- Bytes outside the free stack or below `c.invCtx.alloc.dataTop` and apart from exclusive argument
spans remain unchanged across a call outcome. -/
private theorem call_step_key {width : Width} {c : CallStepCtx width} {memOut : Memory}
    (inp : CallStepIn c)
    (untouched :
      ∀ a,
        calleeFree c.invCtx.run a = false →
          (∀
            S ∈
              argSpans width (homeIn c.invCtx.run c.invCtx.scope) c.sig.params c.vals ++
                (hiddenSpan c.conv (c.hiddenWords ++ c.argWords)).toList,
            S.exclusive = true → S.contains a = false) →
          memOut.bytes a = c.invCtx.flatState.mem.bytes a) :
    ∀ a,
      (c.invCtx.run.free a = false ∨
          c.invCtx.run.dataAddr ≤ a ∧ a < c.invCtx.run.dataAddr + c.invCtx.alloc.dataTop) →
        (∀ S ∈ argSpans width (homeIn c.invCtx.run c.invCtx.scope) c.sig.params c.vals,
          S.exclusive = true → S.contains a = false) →
        memOut.bytes a = c.invCtx.flatState.mem.bytes a := by
  have inv := inp.start.inv
  have top := inv.allocated.top
  have fits := inp.start.fits
  intro a outside args
  refine untouched a ?_ fun S mem ex => Bool.eq_false_iff.2 fun h => ?_
  · rcases outside with h | h
    · simp [calleeFree, h]
    · simp [calleeFree]
      omega
  · rcases List.mem_append.1 mem with m | hid
    · rw [args S m ex] at h
      cases h
    · obtain ⟨lo, hi⟩ := inp.start.hiddenFresh S hid a h
      rcases outside with free | ⟨_, hi'⟩
      · simp [inv.runOk.block a (by omega) hi] at free
      · omega

/-- Bytes below `c.invCtx.alloc.dataTop` outside every cell of `cellsOf` remain unchanged across a
call outcome. -/
private theorem call_step_bytes_apart {width : Width} {c : CallStepCtx width} {memOut : Memory}
    (inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState)
    (key :
      ∀ a,
        (c.invCtx.run.free a = false ∨
            c.invCtx.run.dataAddr ≤ a ∧ a < c.invCtx.run.dataAddr + c.invCtx.alloc.dataTop) →
          (∀ S ∈ argSpans width (homeIn c.invCtx.run c.invCtx.scope) c.sig.params c.vals,
            S.exclusive = true → S.contains a = false) →
          memOut.bytes a = c.invCtx.flatState.mem.bytes a) :
    ∀ a,
      c.invCtx.run.dataAddr ≤ a →
        a < c.invCtx.run.dataAddr + c.invCtx.alloc.dataTop →
        (∀ cell ∈ cellsOf c.invCtx.run c.invCtx.scope,
          ∀ s, cell.span width = some s → s.contains a = false) →
        memOut.bytes a = c.invCtx.flatState.mem.bytes a := by
  intro a lo hi cells
  refine key a (.inr ⟨lo, hi⟩) fun S mem _ => Bool.eq_false_iff.2 fun h => ?_
  rw [argSpans_filterMap] at mem
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 mem
  have hPos : 0 < S.len := by
    simp [Span.contains] at h
    omega
  obtain ⟨cell, cs, cellOut⟩ := (spanIn_cell (q := ⟨c.invCtx, p.2, p.1, S⟩) inv hp).2 hPos
  have hCell := cells cell cellOut.mem cs cellOut.spanEq
  have hLo : cs.addr ≤ S.addr := cellOut.loLe
  have hHi : S.addr + S.len ≤ cs.addr + cs.len := cellOut.hiLe
  simp [Span.contains] at h hCell
  omega

/-- The call statement of a call finishes with `Inv` of Core's state after the call, changes only
the slots it writes, no byte of the data block below its top outside the cells, and leaves result
words that agree with words that represent the result, when the statement answers the call as
`StmtAnswers` says. -/
private theorem call_step {width : Width} {c : CallStepCtx width} (inp : CallStepIn c) :
    ∃ fst', CallStepOut c fst' := by
  have inv := inp.start.inv
  obtain ⟨passed', passOk', view⟩ :=
    callView_holds (c := c.invCtx) inv (call :=
      ⟨c.cCall, c.sig, c.conv, c.vals, c.argWords, c.hiddenWords⟩)
      ⟨inp.start.convOk, inp.start.args, inp.start.hidden, inp.start.sound⟩
  rw [inp.passOk] at passOk'
  cases passOk'
  have input := callInput_of_start inp view
  have answer := inp.callOk
  rw [← inv.world] at answer
  obtain ⟨raw, out, stmtOut⟩ := inp.answers input answer
  have rep := stmtOut.answers.rep
  rw [view] at rep
  let fst' : Flat.State width.bits :=
    { c.invCtx.flatState with
      frame := c.invCtx.flatState.frame.setAll c.dsts raw.results, mem := raw.mem,
      world := raw.world }
  obtain ⟨regions, untouched⟩ := rep.untouched
  have key := call_step_key inp untouched
  have invWB :=
    writeBack_inv (ctx :=
      ⟨c.invCtx.run, c.invCtx.scope, c.invCtx.alloc, out.mem, c.cCall,
        (hiddenSpan c.conv (c.hiddenWords ++ c.argWords)).toList⟩)
      c.sig.params c.vals c.result.finals inv (.mk (ofSig_parts inp.start.convOk).1 inp.start.args)
      rep.finals inp.backOk
  have hCostLe : c.invCtx.flatState.cost ≤ (c.invCtx.run.work + 1) * c.steps := by
    rw [← inp.stepsEq]
    exact inv.cost
  have invAfter :=
    inv_afterCall (c := ⟨c.invCtx.run, c.invCtx.scope, c.invCtx.alloc, c.stAfter, _⟩) (fstAfter :=
      fst') (steps := c.steps)
      ⟨invWB, fun n lt =>
        setAll_slots _ _ _ n fun h => by
          have hDst : c.invCtx.alloc.nextSlot ≤ n := inp.dstsOk.2 n h
          have hLt : n < c.invCtx.alloc.nextSlot := lt
          omega,
        by simp [fst'], by simp only [fst', stmtOut.answers.mem, regions, (copyBack_bytes _ _ _).1],
        fun a cond => by
        dsimp only [fst']
        rw [stmtOut.answers.mem, (copyBack_bytes _ _ _).2]
        split
        · rfl
        · next hnot =>
            exact
              key a (cond.elim .inl fun ⟨cell, hc, cs, hcs, ha⟩ => (cell_byte inv hc hcs ha).symm)
                (fun S mem ex => Bool.eq_false_iff.2 fun h => hnot ⟨S, mem, ex, h⟩),
        hCostLe, rfl⟩
  rw [show fst'.world = c.result.world from stmtOut.answers.world.trans rep.world] at invAfter
  refine
    ⟨fst', stmtOut.reaches, invAfter, rfl, fun n h => setAll_slots _ _ _ n h, fun a lo hi cells =>
      by
      dsimp only [fst']
      rw [stmtOut.answers.mem]
      exact call_step_bytes_apart inv key a lo hi cells, out.results, by
      simpa only [fst', stmtOut.answers.mem] using rep.result, ?_⟩
  rw [setAll_map _ _ _ inp.dstsOk.1 stmtOut.resultsLen.symm]
  exact stmtOut.answers.cut

/-- Result slots that agree with represented result words leave the result's bytes as
`ResultSlots` says. -/
private theorem resultSlots_of {width : Width} {sig : Sig} {fst : Flat.State width.bits}
    {dsts : List Nat} :
    ∀ {outs : List (Word width.bits)} {count size : Nat} {val : Val} {words : List Nat}
      {mem : Memory} {bytes : List UInt8},
      resultRepresents width (.words count size) sig.result val words (outs.map (·.toNat)) mem =
          true →
        sig.result.encode width val = some bytes →
        CutTo width sig (dsts.map fst.frame.slots) outs → ResultSlots fst dsts bytes := by
  intro outs count size val words mem bytes rep enc cut k d hd
  simp only [resultRepresents, enc, beq_iff_eq] at rep
  have blen := (Layout.roundTrip width _ _ _ enc).1
  have hx : (dsts.map fst.frame.slots)[k]? = some (fst.frame.slots d) := by simp [hd]
  have lt : k < outs.length := by
    have hLt := (List.getElem?_eq_some_iff.1 hx).1
    rw [← cut.1]
    exact hLt
  have wb : width.bits / 8 = width.bytes := rfl
  rw [wb, blen, cut.2 k _ _ hx (List.getElem?_eq_getElem lt)]
  have wlen :
    (Layout.window bytes (width.bytes * k) width.bytes).length =
      min width.bytes (sig.result.size width - width.bytes * k) := by
    simp [Layout.window, blen]
  have wlt := bytesToNat_lt (Layout.window bytes (width.bytes * k) width.bytes)
  rw [wlen,
    show
      (256 : Nat) ^ min width.bytes (sig.result.size width - width.bytes * k) =
        2 ^ (8 * min width.bytes (sig.result.size width - width.bytes * k))
      by rw [Nat.pow_mul]] at wlt
  have hAt := congrArg (·[k]?) rep
  by_cases h32 :
    width.bits = 64 ∧ count = 1 ∧ (sig.result = .scalar .i32 ∨ sig.result = .scalar .u32)
  · obtain ⟨h64, rfl, w32⟩ := h32
    have hw64 : width = .w64 := by
      cases width
      subst h64
      rfl
    subst hw64
    have sz4 : sig.result.size .w64 = 4 := by
      rcases w32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
    have ltOne : outs.length = 1 := by
      have hLen := congrArg List.length rep
      simp [resultWordsFor, w32, show Width.w64.bits = 64 from rfl] at hLen
      exact hLen
    have hk : k = 0 := by omega
    subst hk
    have lt32 : Layout.bytesToNat bytes < 2 ^ 32 := by
      simpa [blen, sz4, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt bytes
    have winEq : Layout.window bytes 0 8 = bytes := by
      simpa only [Layout.window, List.drop_zero] using
        List.take_of_length_le
          (by
            rw [blen, sz4]
            omega)
    rw [sz4, show Width.w64.bytes = 8 from rfl]
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, resultWordsFor, w32,
      show Width.w64.bits = 64 from rfl, and_self, ↓reduceIte, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq] at hAt
    simp only [Nat.mul_zero, winEq, hAt, show 2 ^ (8 * min 8 4) = 2 ^ 32 by decide,
      sext32_word_mod lt32]
  · simp only [List.getElem?_map, List.getElem?_eq_getElem lt, resultWordsFor, h32, ↓reduceIte,
      resultWords,
      List.getElem?_range
          (show k < count by
            have hLen := congrArg List.length rep
            simp [resultWordsFor, h32, resultWords] at hLen
            omega),
      Option.map_some, Option.some.injEq] at hAt
    simp only [hAt, Nat.mod_eq_of_lt wlt]

/-! ## The whole call -/

/-- The checker gives a call its signature's result type, and its arguments the parameters'. -/
public theorem typed_call {ctx : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {ty : Option Ty} (h : Check.typeOf ctx (.call callee sig args) = .ok ty) :
    ty = some sig.result ∧ Check.checkArgs ctx sig.params args = .ok () := by
  simp only [Check.typeOf] at h
  split at h <;>
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at h
  (repeat' split at h) <;> simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h <;>
    first
    | contradiction
    | ( cases h
        exact ⟨rfl, by assumption⟩)

/-- The statement of a system call passes its number and the argument words and writes the one
result slot, or a fresh slot when the result has no word. -/
private theorem callStmtOf_syscall {scope : Scope} {number : Nat}
    {hidden words : List Flat.Operand} :
    ∀ {dsts : List Nat} {before after : Alloc} {stmt : Flat.Stmt},
      callStmtOf scope (.syscall number) hidden words dsts before = .ok (stmt, after) →
        number < 2 ^ scope.width.bits ∧
          dsts.length ≤ 1 ∧
          stmt = .syscall (.imm number :: words) (dsts.headD before.nextSlot) := by
  intro dsts before after stmt h
  simp only [callStmtOf] at h
  split at h
  · simp at h
  · match dsts with
    | [] =>
      obtain ⟨_, _, hBind⟩ := M.bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind.1
      obtain ⟨hEq, _⟩ := M.pure_ok.1 hBind.2
      exact ⟨by omega, by simp, by simp [hEq]⟩
    | [_] =>
      obtain ⟨hEq, _⟩ := M.pure_ok.1 h
      exact ⟨by omega, by simp, by simp [hEq]⟩
    | _ :: _ :: _ => simp only [M.refuse_ok] at h

/-- Unpacked lowered components of a call expression. This is data. -/
private structure LoweredCallParts where
  /-- call code after the leading `.tick 1` -/
  callCode : Flat.Stmt
  /-- calling convention -/
  conv : Convention
  /-- argument evaluation code -/
  argCode : Flat.Stmt
  /-- argument operands -/
  words : List Flat.Operand
  /-- allocator after `argsWords` -/
  allocArgs : Alloc
  /-- lowered hidden pointer data -/
  hidden : Hidden
  /-- allocator after `hiddenOf` -/
  allocHid : Alloc
  /-- result destination slots -/
  dsts : List Nat
  /-- call statement -/
  callStmt : Flat.Stmt
  /-- allocator after `callStmtOf` -/
  allocStmt : Alloc
  /-- result extraction code -/
  resultCode : Flat.Stmt
  /-- final allocator after `resultCodeOf` -/
  allocRes : Alloc

/-- Proof obligations linking `LoweredCallParts` to `lowerExp`. This is proof-only evidence. -/
private structure LoweredCallOk (width : Width) (scope : Scope) (dest : Dest) (before after : Alloc)
    (code : Flat.Stmt) (callee : Callee) (sig : Sig) (args : List Atom) (p : LoweredCallParts) :
    Prop where
  /-- overall code is `.seq (.tick 1) p.callCode` -/
  codeEq : code = .seq (.tick 1) p.callCode
  /-- calling convention matches `sig` -/
  convOk : Convention.ofSig width sig = .ok p.conv
  /-- `argsWords` lowers `args` -/
  argsOk :
    argsWords scope (calleeIsC callee) p.conv.params args before =
      .ok ((p.argCode, p.words), p.allocArgs)
  /-- `hiddenOf` lowers the hidden buffer setup -/
  hidOk : hiddenOf scope sig p.conv.result dest p.allocArgs = .ok (p.hidden, p.allocHid)
  /-- destination slots are contiguous from `p.allocHid.nextSlot` -/
  dstsEq : p.dsts = (List.range p.conv.resultWords).map (p.allocHid.nextSlot + ·)
  /-- `callStmtOf` lowers the call statement -/
  stmtOk :
    callStmtOf scope callee p.hidden.words p.words p.dsts
        { p.allocHid with nextSlot := p.allocHid.nextSlot + p.conv.resultWords } =
      .ok (p.callStmt, p.allocStmt)
  /-- `resultCodeOf` lowers the result extraction -/
  resOk :
    resultCodeOf width sig.result p.conv.result p.dsts p.hidden.dest p.allocStmt =
      .ok (p.resultCode, p.allocRes)
  /-- `p.callCode` sequences arguments, hidden setup, call, and result handling -/
  callEq :
    seqs
        [p.argCode, p.hidden.code, p.callStmt,
          seqs [maskOf width sig.result p.dsts, p.resultCode, p.hidden.copyOut]] =
      p.callCode
  /-- final allocator matches `after` -/
  afterEq : p.allocRes = after

/-- Lowering a `.call` expression unpacks into `LoweredCallParts`. -/
private theorem unpack_lowerCall {width : Width} {low : Lowered} :
    ∀ {callee : Callee} {sig : Sig} {args : List Atom},
      low.scope.width = width →
        lowerExp low.scope (.call callee sig args) low.dest low.before = .ok (low.code, low.after) →
        ∃ p : LoweredCallParts,
          LoweredCallOk width low.scope low.dest low.before low.after low.code callee sig args
            p := by
  intro callee sig args scopeWidth lowered
  rw [lowerExp_call] at lowered
  obtain ⟨callCode, _, hCall⟩ := simBind_ok lowered
  obtain ⟨codeEq, hAfter₁⟩ := M.pure_ok.1 hCall.2
  have callOk := hCall.1
  unfold lowerCall at callOk
  rw [scopeWidth] at callOk
  cases convOk : Convention.ofSig width sig with
  | error e => simp only [convOk, M.bind_ok, M.refuse_ok, false_and, exists_false] at callOk
  | ok conv =>
    simp only [convOk] at callOk
    obtain ⟨_, _, hSkip⟩ := simBind_ok callOk
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hSkip.1
    obtain ⟨argPair, aArgs, hArgs⟩ := simBind_ok hSkip.2
    obtain ⟨argCode, words⟩ := argPair
    obtain ⟨hidden, aHid, hHid⟩ := simBind_ok hArgs.2
    obtain ⟨dsts, _, hDsts⟩ := simBind_ok hHid.2
    obtain ⟨callStmt, aStmt, hStmt⟩ := simBind_ok hDsts.2
    obtain ⟨resultCode, aRes, hRes⟩ := simBind_ok hStmt.2
    obtain ⟨callEq, hAfterEq⟩ := M.pure_ok.1 hRes.2
    obtain ⟨dstsEq, rfl⟩ := freshSlots_ok _ hDsts.1
    have stmtOk := hStmt.1
    simp only [List.length_range] at dstsEq stmtOk
    have argsOk :
      argsWords low.scope (calleeIsC callee) conv.params args low.before =
        .ok ((argCode, words), aArgs) := by
      cases hCal : callee <;> simpa [hCal, calleeIsC] using hArgs.1
    exact
      ⟨⟨callCode, conv, argCode, words, aArgs, hidden, aHid, dsts, callStmt, aStmt, resultCode,
          aRes⟩,
        codeEq.symm, convOk, argsOk, hHid.1, dstsEq, stmtOk, hRes.1, callEq, hAfterEq.trans hAfter₁⟩

/-- Witness that the call statement writes distinct fresh slots `wdsts` and answers Core's call.
This is proof-only evidence. -/
private structure CallDispatchOut {width : Width} (run : Run width) (callee : Callee) (sig : Sig)
    (parts : LoweredCallParts) (fstPre : Flat.State width.bits) (wdsts : List Nat) : Prop where
  /-- written destination slots are distinct -/
  nodup : wdsts.Nodup
  /-- written destination slots are fresh above `parts.allocHid` -/
  fresh : ∀ d ∈ wdsts, parts.allocHid.nextSlot ≤ d
  /-- taking `conv.resultWords` recovers `parts.dsts` -/
  takeEq : wdsts.take parts.conv.resultWords = parts.dsts
  /-- statement answers any Core call -/
  answers :
    ∀ passed r,
      CallInput run sig parts.conv passed
          ((parts.hidden.words.map fun op => (op.eval fstPre.frame).toNat) ++
            parts.words.map fun op => (op.eval fstPre.frame).toNat)
          fstPre.mem →
        run.core.call callee sig passed fstPre.world = some r →
        StmtAnswers run sig parts.conv passed
          ((parts.hidden.words.map fun op => (op.eval fstPre.frame).toNat) ++
            parts.words.map fun op => (op.eval fstPre.frame).toNat)
          parts.callStmt wdsts fstPre r

/-- A lowered system-call statement writes a fresh slot and answers Core's syscall. -/
private theorem call_dispatch_syscall {width : Width} {base : ExpSimCtx width} {number : Nat}
    {sig : Sig} :
    ∀ {args : List Atom} {vals : List Val} {parts : LoweredCallParts}
      {fstPre : Flat.State width.bits},
      Before base.run base.low base.chk (.call (.syscall number) sig args) base.state
          base.flatState →
        LoweredCallOk width base.low.scope base.low.dest base.low.before base.low.after
          base.low.code (.syscall number) sig args parts →
        HiddenAfter base.run base.low.scope sig parts.allocArgs parts.allocHid fstPre
          parts.conv.result base.low.dest parts.hidden →
        ArgsHold width (homeIn base.run base.low.scope) false parts.conv.params sig.params vals
          (parts.words.map fun op => (op.eval fstPre.frame).toNat) →
        ∃ wdsts : List Nat, CallDispatchOut base.run (.syscall number) sig parts fstPre wdsts := by
  intro args vals parts fstPre before pOk hiddenAfter holdsPre
  obtain ⟨hFits, hShortLen, hStmtEq⟩ := callStmtOf_syscall pOk.stmtOk
  have hShort : parts.conv.resultWords ≤ 1 := by simpa [pOk.dstsEq] using hShortLen
  have ⟨first, take⟩ :
    parts.dsts.head?.getD (parts.allocHid.nextSlot + parts.conv.resultWords) =
        parts.allocHid.nextSlot ∧
      [parts.allocHid.nextSlot].take parts.conv.resultWords = parts.dsts :=
    by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hShort with h | h <;> simp [pOk.dstsEq, h]
  refine ⟨[parts.allocHid.nextSlot], by simp, by simp, take, fun passed r input core => ?_⟩
  have resOut :=
    syscall_result (q := ⟨parts.conv, base.run.core, number, sig, passed, fstPre.world, r⟩) hShort
      core pOk.convOk
  dsimp only at resOut
  have noHidden : parts.hidden.words = [] := by
    rcases resOut.shape with ⟨h, -⟩ | ⟨_, sr⟩
    · rw [h] at hiddenAfter
      rw [hiddenAfter.1]
    · rw [sr.resEq] at hiddenAfter
      rw [hiddenAfter.1]
  simp only [noHidden, List.map_nil, List.nil_append] at input ⊢
  obtain ⟨raw, out, perfOut⟩ :=
    syscall_perform (c :=
      ⟨base.run, number, sig, args, parts.conv, passed,
        parts.words.map fun op => (op.eval fstPre.frame).toNat, fstPre.mem, fstPre.world, r⟩)
      before.callees
      ⟨input, ⟨_, _, holdsPre⟩, core, by rwa [before.inv.scopeWidth] at hFits,
        before.inv.runOk.coreWidth, hShort⟩
  have perform :
    base.run.flat.syscalls.perform base.run.flat.oracle fstPre.world fstPre.mem
        (BitVec.ofNat width.bits number :: parts.words.map (Flat.Operand.eval fstPre.frame)) =
      some raw := by
    simpa [Function.comp_def] using perfOut.performed
  refine ⟨raw, out, ?_, by simp [perfOut.resultsLen], perfOut.answers⟩
  rw [hStmtEq]
  exact
    ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, perform, first, perfOut.resultsLen]⟩

/-- The lowered call statement answers Core's call for syscalls, Millipede functions, and extern C
functions. -/
private theorem call_dispatch_answers {width : Width} {base : ExpSimCtx width} {callee : Callee}
    {sig : Sig} :
    ∀ {args : List Atom} {vals : List Val} {parts : LoweredCallParts}
      {fstPre : Flat.State width.bits},
      Before base.run base.low base.chk (.call callee sig args) base.state base.flatState →
        LoweredCallOk width base.low.scope base.low.dest base.low.before base.low.after
          base.low.code callee sig args parts →
        HiddenAfter base.run base.low.scope sig parts.allocArgs parts.allocHid fstPre
          parts.conv.result base.low.dest parts.hidden →
        ArgsHold width (homeIn base.run base.low.scope) (calleeIsC callee) parts.conv.params
          sig.params vals (parts.words.map fun op => (op.eval fstPre.frame).toNat) →
        ∃ wdsts : List Nat, CallDispatchOut base.run callee sig parts fstPre wdsts := by
  intro args vals parts fstPre before pOk hiddenAfter holdsPre
  cases hCal : callee with
  | syscall number =>
    rw [hCal] at before pOk holdsPre
    exact call_dispatch_syscall before pOk hiddenAfter holdsPre
  | fn sym
  | externC sym =>
    have stmtOk := pOk.stmtOk
    rw [hCal] at stmtOk
    obtain ⟨hStmtEq, -⟩ := M.pure_ok.1 stmtOk
    refine
      ⟨parts.dsts, by
        rw [pOk.dstsEq]
        exact
          List.Pairwise.map (fun x => parts.allocHid.nextSlot + x)
            (fun _ _ h e => h (Nat.add_left_cancel e)) List.nodup_range,
        fun d h => by
        rw [pOk.dstsEq] at h
        simp at h
        omega, List.take_of_length_le (by simp [pOk.dstsEq]), fun passed r input core => ?_⟩
    rw [← hStmtEq, pOk.dstsEq]
    have hCore' : base.run.core.call callee sig passed fstPre.world = some r := by
      simpa [hCal] using core
    have hStmt :=
      callee_stmt_answers (sym := sym) (base := parts.allocHid.nextSlot) before.callees
        (by simp [hCal]) input hCore'
    simpa [hCal, calleeIsC] using hStmt

/-- Unpacked Core evaluation data of a `.call` expression. This is data. -/
private structure CallEvalData where
  /-- evaluated argument values -/
  vals : List Val
  /-- values passed to the callee -/
  passed : List Val
  /-- Core call result -/
  result : CallResult
  /-- Core state after write-back -/
  stAfter : State

/-- Proof obligations linking `CallEvalData` to `Exp.eval`. This is proof-only evidence. -/
private structure CallEvalOk {width : Width} (run : Run width) (callee : Callee) (sig : Sig)
    (args : List Atom) (st : State) (out : Outcome) (d : CallEvalData) : Prop where
  /-- argument atoms evaluate to `d.vals` -/
  valsEq : args.mapM (Atom.eval width st.cells) = some d.vals
  /-- `passArgs` produces `d.passed` -/
  passEq : st.passArgs sig.params d.vals = some d.passed
  /-- Core callee returns `d.result` -/
  callEq : run.core.call callee sig d.passed st.world = some d.result
  /-- `writeBack` produces `d.stAfter` -/
  backEq : st.writeBack sig.params d.vals d.result.finals = some d.stAfter
  /-- overall Core outcome matches `d.result` and `d.stAfter` -/
  outEq :
    out =
      { signal := .normal d.result.result,
        state :=
          { d.stAfter with
            world := d.result.world, steps := st.steps + 1 } }

/-- Evaluation of a `.call` expression unpacks into `CallEvalData`. -/
private theorem call_eval_unpack {width : Width} {run : Run width} {callee : Callee} {sig : Sig} :
    ∀ {args : List Atom} {st : State} {out : Outcome},
      run.core.width = width →
        Exp.eval run.core (.call callee sig args) st = some out →
        ∃ d : CallEvalData, CallEvalOk run callee sig args st out d := by
  intro args st out coreWidth eval
  simp only [Exp.eval, coreWidth] at eval
  cases hvals : List.mapM (Atom.eval width st.cells) args <;> simp only [hvals] at eval
  · cases eval
  rename_i vals
  cases hpass : st.passArgs sig.params vals <;> simp only [hpass] at eval
  · cases eval
  rename_i passed
  cases hr : run.core.call callee sig passed st.world <;> simp only [hr] at eval
  · cases eval
  rename_i r
  obtain ⟨st', hback, hOutEq⟩ := Option.map_eq_some_iff.1 eval
  exact ⟨⟨vals, passed, r, st'⟩, hvals, hpass, hr, hback, hOutEq.symm⟩

/-- Intermediate state of `call_sim` right before running the call statement. This is data. -/
private structure CallSimMid (width : Width) where
  /-- base expression simulation context -/
  base : ExpSimCtx width
  /-- Core outcome -/
  out : Outcome
  /-- callee -/
  callee : Callee
  /-- call signature -/
  sig : Sig
  /-- argument atoms -/
  args : List Atom
  /-- unpacked lowering parts -/
  parts : LoweredCallParts
  /-- unpacked Core evaluation data -/
  evalData : CallEvalData
  /-- Flat state after evaluating arguments -/
  fstArgs : Flat.State width.bits
  /-- Flat state after hidden setup -/
  fstHid : Flat.State width.bits
  /-- destination slots written by the call statement -/
  wdsts : List Nat

/-- Proof obligations at the midpoint of `call_sim`, right before `call_step`. This is proof-only
evidence. -/
private structure CallSimMidIn {width : Width} (m : CallSimMid width) : Prop where
  /-- initial simulation bundle -/
  before :
    Before m.base.run m.base.low m.base.chk (.call m.callee m.sig m.args) m.base.state
      m.base.flatState
  /-- checker result type equals `some m.sig.result` -/
  tyEq : m.base.chk.ty = some m.sig.result
  /-- unpacked lowering obligations -/
  partsOk :
    LoweredCallOk width m.base.low.scope m.base.low.dest m.base.low.before m.base.low.after
      m.base.low.code m.callee m.sig m.args m.parts
  /-- unpacked evaluation obligations -/
  evalOk : CallEvalOk m.base.run m.callee m.sig m.args m.base.state m.out m.evalData
  /-- result class matches `m.sig.result` -/
  clsOk : ResultClass.ofTy width m.sig.result = .ok m.parts.conv.result
  /-- borrow-checker non-aliasing guarantee on arguments -/
  apart : Borrow.NoAlias.apart (Borrow.NoAlias.argSpans m.sig.params m.evalData.vals) = true
  /-- allocator grows across arguments -/
  growsArgs : m.base.low.before.Grows m.parts.allocArgs
  /-- allocator grows across hidden setup -/
  growsHid : m.parts.allocArgs.Grows m.parts.allocHid
  /-- allocator grows across call statement -/
  growsStmt :
    Alloc.Grows
      { m.parts.allocHid with nextSlot := m.parts.allocHid.nextSlot + m.parts.conv.resultWords }
      m.parts.allocStmt
  /-- allocator grows across call statement and result code -/
  growsRes :
    Alloc.Grows
      { m.parts.allocHid with nextSlot := m.parts.allocHid.nextSlot + m.parts.conv.resultWords }
      m.parts.allocRes
  /-- argument words evaluation output -/
  argsOut :
    ArgsWordsOut m.base.run m.base.low.before m.parts.allocArgs m.parts.argCode m.parts.words
      { m.base.flatState with cost := m.base.flatState.cost + 1 } m.fstArgs
      (ArgsHold width (homeIn m.base.run m.base.low.scope) (calleeIsC m.callee) m.parts.conv.params
        m.sig.params m.evalData.vals)
  /-- hidden pointer setup output -/
  hidOut :
    FreshPhaseRun m.base.run.flat m.parts.allocArgs m.parts.allocHid m.parts.hidden.code
      (fun fst' =>
        HiddenWords m.base.run m.base.low.scope fst'.mem m.parts.conv.result
            (m.parts.hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
          HiddenAfter m.base.run m.base.low.scope m.sig m.parts.allocArgs m.parts.allocHid fst'
            m.parts.conv.result m.base.low.dest m.parts.hidden)
      m.fstArgs m.fstHid
  /-- call dispatch output -/
  dispOut : CallDispatchOut m.base.run m.callee m.sig m.parts m.fstHid m.wdsts
  /-- argument words hold in `m.fstHid` -/
  holdsPre :
    ArgsHold width (homeIn m.base.run m.base.low.scope) (calleeIsC m.callee) m.parts.conv.params
      m.sig.params m.evalData.vals (m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat)
  /-- `m.parts.allocHid.dataMax` fits in `m.base.run.dataBytes` -/
  hidMaxFits : m.parts.allocHid.dataMax ≤ m.base.run.dataBytes
  /-- `m.parts.allocHid.dataTop` fits in `m.base.run.dataBytes` -/
  hidTopFits : m.parts.allocHid.dataTop ≤ m.base.run.dataBytes

/-- Postcondition of storing a call's result into `m.base.low.dest`. This is proof-only
evidence. -/
private structure CallResultStoreOut {width : Width} (m : CallSimMid width)
    (fstPost fstFinal : Flat.State width.bits) (charged : Nat) : Prop where
  /-- work charged stays within `m.parts.allocRes.work` -/
  workLe : charged ≤ m.parts.allocRes.work
  /-- result extraction code reaches `fstFinal` with `charged` extra cost -/
  reach :
    Reaches m.base.run.flat
      (seqs [maskOf width m.sig.result m.parts.dsts, m.parts.resultCode, m.parts.hidden.copyOut])
      fstPost { fstFinal with cost := fstFinal.cost + charged }
  /-- destination holds the result value -/
  stored :
    Stored (homeIn m.base.run m.base.low.scope) m.parts.allocArgs m.sig.result
      m.evalData.result.result fstPost fstFinal m.base.low.dest
  /-- result value encodes to bytes -/
  enc : ∃ bytes, m.sig.result.encode width m.evalData.result.result = some bytes

/-- A type requiring a hidden return buffer cannot fit in a wide register pair destination. -/
private theorem hidden_copy_pair_impossible {width : Width} {ty : Ty} {sa : Nat} :
    destFits width ty (.pair sa) = true →
      Lower.Ty.holdsRef ty = false → 2 * width.bytes < ty.size width → False := by
  intro fits noRef big
  have wide := destFits_pair fits noRef
  cases ty with
  | scalar s =>
    simp [Lower.Ty.isWide, Ty.size, Ty.shape] at wide big
    cases s <;> simp [Scalar.bytes] at wide big
    all_goals
      cases width.valid with
      | inl hv => simp [Width.bytes, hv] at big
      | inr hv => simp [Width.bytes, hv] at big
  | _ => simp [Lower.Ty.isWide] at wide

/-- A hidden result buffer is disjoint from any memory destination of the call. -/
private theorem hidden_copy_mem_apart {width : Width} {m : CallSimMid width}
    {fstPost : Flat.State width.bits} :
    ∀ {bytes baseSlot off b p : Nat} {mid : Alloc},
      StoreReady m.base.run m.base.low.scope m.parts.allocArgs
          { m.evalData.stAfter with
            world := m.evalData.result.world, steps := m.base.state.steps + 1 }
          fstPost m.sig.result m.base.low.dest →
        HiddenBufInfo m.base.run m.base.low.scope m.sig m.parts.allocArgs m.parts.allocHid m.fstHid
          bytes m.base.low.dest m.parts.hidden baseSlot mid off →
        fstPost.frame.slots baseSlot = m.fstHid.frame.slots baseSlot →
        m.base.low.dest = .mem b p →
        (fstPost.frame.slots baseSlot).toNat + 0 + m.sig.result.size width ≤
            (fstPost.frame.slots b).toNat + p ∨
          (fstPost.frame.slots b).toNat + p + m.sig.result.size width ≤
            (fstPost.frame.slots baseSlot).toNat + 0 := by
  intro bytes baseSlot off b p mid ready hInfo t₀Same hd
  by_cases pos : 0 < m.sig.result.size width
  · have hDestCell :
      destCell fstPost m.sig.result m.base.low.dest =
        some ⟨m.sig.result, .mem (effectiveAddr (fstPost.frame.slots b) p), true⟩ := by
      rw [hd]
      rfl
    obtain ⟨lo', hi', -⟩ := ready.dest.fresh.2 _ hDestCell _ rfl pos
    simp only [effectiveAddr_ofNat (ready.dest.noWrap b p hd pos) rfl] at lo' hi'
    have hOffGe := hInfo.offGe
    rw [t₀Same, hInfo.slotVal]
    omega
  · omega

/-- Masking the single dummy result slot of a hidden-buffer call is a no-op. -/
private theorem hidden_mask_skip {width : Width} {ty : Ty} {dsts : List Nat} {base : Nat}
    (hDsts : dsts = (List.range 1).map (base + ·)) (big : 2 * width.bytes < ty.size width) :
    maskOf width ty dsts = .skip := by
  rw [hDsts]
  simp only [List.range_one, List.map]
  cases ty <;> try rfl
  rename_i s
  have hLe8 := (Scalar.bytes_le width s).2.2
  simp [Ty.size, Ty.shape] at big
  rcases width.valid with h | h <;> simp [Width.bytes, h] at big <;> omega

/-- A hidden-buffer call result has no references and exceeds two words in size. -/
private theorem hidden_result_big {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∀ {bytes : Nat},
      m.parts.conv.result = .hidden bytes →
        Lower.Ty.holdsRef m.sig.result = false ∧ 2 * width.bytes < m.sig.result.size width := by
  intro bytes hCls
  have clsOk := inp.clsOk
  rw [hCls] at clsOk
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  refine ⟨noRef, ?_⟩
  rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, h⟩ <;>
    first
    | simp at h
    | exact h

/-- For a hidden-buffer call, both result masking and `resultCode` are `.skip`. -/
private theorem hidden_result_skips {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∀ {bytes : Nat},
      m.parts.conv.result = .hidden bytes →
        maskOf width m.sig.result m.parts.dsts = .skip ∧ m.parts.resultCode = .skip := by
  intro bytes hCls
  obtain ⟨-, big⟩ := hidden_result_big inp hCls
  have resOk := inp.partsOk.resOk
  have hiddenAfter := inp.hidOut.post.2
  rw [hCls] at resOk hiddenAfter
  rw [hiddenAfter.1] at resOk
  obtain ⟨hResCode, -⟩ :=
    M.pure_ok.1
      (show resultCodeOf width m.sig.result (.hidden bytes) m.parts.dsts .none _ = _ from resOk)
  refine ⟨?_, hResCode.symm⟩
  exact
    hidden_mask_skip
      (by simpa [Convention.resultWords, hCls, ResultClass.wordCount] using inp.partsOk.dstsEq) big

/-- The hidden result buffer lies within the frame and is readable in `fstPost`. -/
private theorem hidden_copy_bounds {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∀ {fstPost : Flat.State width.bits} {bytes baseSlot off len : Nat} {mid : Alloc},
      StoreReady m.base.run m.base.low.scope m.parts.allocArgs
          { m.evalData.stAfter with
            world := m.evalData.result.world, steps := m.base.state.steps + 1 }
          fstPost m.sig.result m.base.low.dest →
        HiddenBufInfo m.base.run m.base.low.scope m.sig m.parts.allocArgs m.parts.allocHid m.fstHid
          bytes m.base.low.dest m.parts.hidden baseSlot mid off →
        len = m.sig.result.size width →
        fstPost.mem.readable (m.base.run.dataAddr + off) len = true ∧
          m.base.run.dataAddr + off + len ≤ 2 ^ width.bits := by
  intro fstPost bytes baseSlot off len mid ready hInfo hLen
  have hEnd : m.base.run.dataAddr + off + len ≤ m.base.run.dataAddr + m.base.run.dataBytes := by
    rw [Nat.add_assoc]
    exact
      Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq (hLen.trans hInfo.sizeEq)) off)
          (Nat.le_trans hInfo.offFits inp.hidTopFits))
        m.base.run.dataAddr
  obtain ⟨readable, -⟩ :=
    frame_access ready.inv.regions (mem := fstPost.mem) (addr := m.base.run.dataAddr + off) (len :=
      len) (Nat.le_add_right _ _) hEnd
  exact ⟨readable, Nat.le_trans hEnd ready.inv.runOk.blockEnd⟩

/-- The hidden result buffer's base slot is unchanged by the call step. -/
private theorem hidden_copy_slot_same {width : Width} {m : CallSimMid width}
    (inp : CallSimMidIn m) :
    ∀ {fstPost : Flat.State width.bits} {bytes baseSlot off : Nat} {mid : Alloc},
      HiddenBufInfo m.base.run m.base.low.scope m.sig m.parts.allocArgs m.parts.allocHid m.fstHid
          bytes m.base.low.dest m.parts.hidden baseSlot mid off →
        (∀ n, n ∉ m.wdsts → fstPost.frame.slots n = m.fstHid.frame.slots n) →
        fstPost.frame.slots baseSlot = m.fstHid.frame.slots baseSlot := by
  intro fstPost bytes baseSlot off mid hInfo slotsKept
  have copyOk := hInfo.copyOk
  rw [inp.before.inv.scopeWidth] at copyOk
  have hCopySlots :=
    (grows_copy width m.sig.result (.mem baseSlot 0) m.base.low.dest mid m.parts.hidden.copyOut
        m.parts.allocHid copyOk).slots
  exact
    slotsKept baseSlot fun hMem =>
      Nat.not_le.2 (Nat.lt_of_lt_of_le hInfo.slotLt hCopySlots) (inp.dispOut.fresh baseSlot hMem)

/-- A call result returned through a hidden buffer is stored in `m.base.low.dest`. -/
private theorem call_store_hidden {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∀ {fstPost : Flat.State width.bits} {bytes : Nat},
      StoreReady m.base.run m.base.low.scope m.parts.allocArgs
          { m.evalData.stAfter with
            world := m.evalData.result.world, steps := m.base.state.steps + 1 }
          fstPost m.sig.result m.base.low.dest →
        CallStepOut
          ⟨⟨m.base.run, m.base.low.scope, m.parts.allocArgs, m.base.state.tick, m.fstHid⟩,
            m.evalData.stAfter.tick, m.sig, m.parts.conv, m.evalData.vals, m.evalData.passed,
            calleeIsC m.callee, m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat,
            m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat, m.callee, m.evalData.result,
            m.parts.callStmt, m.wdsts, m.base.state.steps + 1⟩
          fstPost →
        m.parts.conv.result = .hidden bytes →
        ∃ fstFinal charged, CallResultStoreOut m fstPost fstFinal charged := by
  intro fstPost bytes ready stepOut hCls
  have hiddenAfter := inp.hidOut.post.2
  obtain ⟨_, resRep, _⟩ := stepOut.outs
  dsimp only at resRep
  rw [hCls] at hiddenAfter resRep
  obtain ⟨_, baseSlot, hBuf⟩ := hiddenAfter
  obtain ⟨mid, off, hInfo⟩ := hBuf
  unfold resultRepresents at resRep
  simp only [hInfo.wordsEq, List.singleton_append] at resRep
  split at resRep
  case h_2 => simp at resRep
  next bs addr rest enc eq =>
    obtain ⟨rfl, -⟩ := List.cons.inj eq
    simp only [Bool.and_eq_true, beq_iff_eq] at resRep
    obtain ⟨noRef, big⟩ := hidden_result_big inp hCls
    obtain ⟨maskSkip, resSkip⟩ := hidden_result_skips inp hCls
    have copyOk := hInfo.copyOk
    rw [inp.before.inv.scopeWidth] at copyOk
    have t₀Same := hidden_copy_slot_same inp hInfo stepOut.slots
    obtain ⟨readable, hEnd⟩ :=
      hidden_copy_bounds inp ready hInfo (Layout.roundTrip width _ _ _ enc).1
    obtain ⟨fstFinal, charged, cOut⟩ :=
      copy_stored_view
        ⟨m.base.run.flat, homeIn m.base.run m.base.low.scope, mid, m.parts.allocHid, m.sig.result,
          m.evalData.result.result, .mem baseSlot 0, m.base.low.dest, m.parts.hidden.copyOut,
          fstPost⟩
        (pre := m.parts.allocArgs)
        { grows := hInfo.midGe
          holds :=
            ⟨bs, (Ty.encodeIn_eq width _ _ noRef _).trans enc, fun _ => by
              simpa only [t₀Same, hInfo.slotVal, Nat.add_zero] using hEnd, by
              simpa only [t₀Same, hInfo.slotVal, Nat.add_zero] using readable, by
              simpa only [t₀Same, hInfo.slotVal, Nat.add_zero] using resRep.2⟩
          srcBelow := by simp [srcSlots, hInfo.slotLt]
          destBelow := fun n hMem => Nat.lt_of_lt_of_le (ready.dest.reads n hMem) hInfo.midGe
          fits := ready.dest.fits
          room := fun b p hEq pos =>
            DestOk.room
              (Eq.mp
                (congrArg (StoreReady m.base.run m.base.low.scope m.parts.allocArgs _ fstPost _)
                  hEq)
                ready)
              pos
          pairApart :=
            ⟨nofun, nofun, fun a b c d h₂ _ =>
              (hidden_copy_pair_impossible
                  (Eq.mp (congrArg (fun dest => destFits width m.sig.result dest = true) h₂)
                    ready.dest.fits)
                  noRef big).elim⟩
          memApart := fun _ _ b p hs hd => by
            cases hs
            exact (hidden_copy_mem_apart ready hInfo t₀Same hd).imp_right Or.inl }
        copyOk
    refine
      ⟨fstFinal, charged,
        Nat.le_trans (Nat.le_trans (Nat.le_add_left charged mid.work) cOut.workLe)
          inp.growsRes.work,
        ?_, cOut.stored, bs, enc⟩
    rw [maskSkip, resSkip]
    exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons cOut.reach)

/-- A zero-sized `Unit` call result with class `.none` is stored in `m.base.low.dest`. -/
private theorem call_store_none {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∀ {fstPost : Flat.State width.bits},
      StoreReady m.base.run m.base.low.scope m.parts.allocArgs
          { m.evalData.stAfter with
            world := m.evalData.result.world, steps := m.base.state.steps + 1 }
          fstPost m.sig.result m.base.low.dest →
        (∃ outs : List (Word width.bits),
          resultRepresents width m.parts.conv.result m.sig.result m.evalData.result.result
              ((m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat) ++
                m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat)
              (outs.map (·.toNat)) fstPost.mem =
            true) →
        m.parts.conv.result = .none →
        ∃ fstFinal charged, CallResultStoreOut m fstPost fstFinal charged := by
  intro fstPost ready resRep hCls
  have clsOk := inp.clsOk
  have resOk := inp.partsOk.resOk
  have hiddenAfter := inp.hidOut.post.2
  obtain ⟨outs, resRep⟩ := resRep
  rw [hCls] at clsOk resOk hiddenAfter resRep
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  obtain ⟨hHidEq, _⟩ := hiddenAfter
  have hCopyOut : m.parts.hidden.copyOut = .skip := by rw [hHidEq]
  have hHidDest : m.parts.hidden.dest = m.base.low.dest := by rw [hHidEq]
  simp only [resultRepresents, Bool.and_eq_true, beq_iff_eq] at resRep
  have empty : m.parts.dsts = [] := by
    simp [inp.partsOk.dstsEq, Convention.resultWords, hCls, ResultClass.wordCount]
  rw [empty, hHidDest] at resOk
  obtain ⟨hResCode, -⟩ :=
    M.pure_ok.1 (show resultCodeOf width m.sig.result .none [] m.base.low.dest _ = _ from resOk)
  refine ⟨fstPost, 0, Nat.zero_le _, ?_, ?_, [], resRep.2⟩
  · rw [empty, show maskOf width m.sig.result [] = .skip by cases m.sig.result <;> rfl, ← hResCode,
      hCopyOut]
    exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons (Reaches.skip _))
  · have fits := ready.dest.fits
    rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
    cases hd : m.base.low.dest <;> rw [hd] at fits
    · exact OnlyFresh.refl _ _
    · obtain ⟨s, hs⟩ := destFits_slot fits noRef
      rw [hs] at zero
      cases s <;> simp [Ty.size, Ty.shape, Scalar.bytes] at zero
      rcases width.valid with h | h <;> simp [Width.bytes, h] at zero
    · have wide := destFits_pair fits noRef
      cases hty : m.sig.result with
      | scalar s =>
        simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at wide zero
        cases s <;> simp [Scalar.bytes] at wide zero
      | _ => simp [hty, Lower.Ty.isWide] at wide
    · simp only [destFits] at fits
      cases hty : m.sig.result with
      | scalar s =>
        simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at fits zero
        cases s <;> simp [Scalar.bytes] at fits zero
      | _ => simp [hty, Lower.Ty.isWide] at fits
    · exact
        ⟨[], by
          rw [Ty.encodeIn_eq width _ _ noRef]
          exact resRep.2, by simpa [writeBytes_nil] using OnlyFresh.refl _ fstPost⟩

/-- A call's result is stored into `m.base.low.dest` across all result classes. -/
private theorem call_store_result {width : Width} {m : CallSimMid width}
    {fstPost : Flat.State width.bits} (inp : CallSimMidIn m)
    (ready :
      StoreReady m.base.run m.base.low.scope m.parts.allocArgs
        { m.evalData.stAfter with
          world := m.evalData.result.world, steps := m.base.state.steps + 1 }
        fstPost m.sig.result m.base.low.dest)
    (stepOut :
      CallStepOut
        ⟨⟨m.base.run, m.base.low.scope, m.parts.allocArgs, m.base.state.tick, m.fstHid⟩,
          m.evalData.stAfter.tick, m.sig, m.parts.conv, m.evalData.vals, m.evalData.passed,
          calleeIsC m.callee, m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat,
          m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat, m.callee, m.evalData.result,
          m.parts.callStmt, m.wdsts, m.base.state.steps + 1⟩
        fstPost) :
    ∃ fstFinal charged, CallResultStoreOut m fstPost fstFinal charged := by
  cases hc : m.parts.conv.result with
  | hidden bytes => exact call_store_hidden inp ready stepOut hc
  | none =>
    obtain ⟨outs, resRep, _⟩ := stepOut.outs
    exact call_store_none inp ready ⟨outs, resRep⟩ hc
  | words n size =>
    obtain ⟨outs, resRep, cut⟩ := stepOut.outs
    dsimp only at resRep cut
    rw [← List.map_take, inp.dispOut.takeEq] at cut
    have clsOk := inp.clsOk
    have resOk := inp.partsOk.resOk
    have hiddenAfter := inp.hidOut.post.2
    rw [hc] at clsOk resOk hiddenAfter resRep
    simp only [HiddenAfter] at hiddenAfter
    obtain ⟨hHidEq, hHidAlloc⟩ := hiddenAfter
    have hCopyOut : m.parts.hidden.copyOut = .skip := by rw [hHidEq]
    have hHidDest : m.parts.hidden.dest = m.base.low.dest := by rw [hHidEq]
    rw [hHidDest] at resOk
    simp only [resultRepresents] at resRep
    split at resRep
    case h_2 => simp at resRep
    next bytes enc =>
      have hGrowsSlots := inp.growsStmt.slots
      simp only [Convention.resultWords, hc, ResultClass.wordCount] at hGrowsSlots
      have hDstsRange : m.parts.dsts = (List.range n).map (m.parts.allocArgs.nextSlot + ·) := by
        rw [inp.partsOk.dstsEq, hHidAlloc]
        simp [Convention.resultWords, hc, ResultClass.wordCount]
      have hMidSlots : m.parts.allocArgs.nextSlot + n ≤ m.parts.allocStmt.nextSlot := by
        rw [← hHidAlloc]
        exact hGrowsSlots
      have hResWords :
        resultRepresents width (.words n size) m.sig.result m.evalData.result.result []
            (outs.map (·.toNat)) fstPost.mem =
          true := by
        simpa [resultRepresents, enc] using resRep
      obtain ⟨fst₄, reach, stored⟩ :=
        resultCode_stored
          ⟨⟨m.base.run, m.base.low.scope, m.parts.allocArgs,
              { m.evalData.stAfter with
                world := m.evalData.result.world, steps := m.base.state.steps + 1 },
              fstPost⟩,
            m.parts.allocStmt, m.parts.allocRes, m.sig.result, m.evalData.result.result,
            m.base.low.dest, n, size, bytes, m.parts.dsts, m.parts.resultCode⟩
          ⟨ready, clsOk, enc, resultSlots_of hResWords enc cut, hDstsRange, hMidSlots, resOk⟩
      refine ⟨fst₄, 0, Nat.zero_le _, ?_, stored, bytes, enc⟩
      rw [hCopyOut]
      exact Reaches.seqs_append (xs := [_, _]) (ys := [.skip]) reach (Reaches.skip _)

/-- Any hidden result span from `HiddenAfter` lies in the fresh data block above
`allocArgs.dataTop`. -/
private theorem call_hidden_fresh {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∀
      S ∈
        (hiddenSpan m.parts.conv
            ((m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat) ++
              m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat)).toList,
      ∀ a,
        S.contains a = true →
          m.base.run.dataAddr + m.parts.allocArgs.dataTop ≤ a ∧
            a < m.base.run.dataAddr + m.base.run.dataBytes := by
  intro S mem a h
  cases hc : m.parts.conv.result with
  | hidden bytes =>
    have hAfter := inp.hidOut.post.2
    simp only [HiddenAfter, hc] at hAfter
    obtain ⟨-, _, hBuf⟩ := hAfter
    obtain ⟨_, off, hInfo⟩ := hBuf
    simp only [hiddenSpan, hc, hInfo.wordsEq, List.singleton_append, Option.toList_some,
      List.mem_singleton] at mem
    rw [mem] at h
    have hOffGe := hInfo.offGe
    have hOffFits := hInfo.offFits
    have hTopFit := inp.hidTopFits
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  | none
  | words _ _ => simp [hiddenSpan, hc] at mem

/-- Running the call statement from `CallSimMidIn` yields `CallStepOut` and `Keeps`. -/
private theorem call_sim_run_step {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∃ fst₃,
      CallStepOut
          ⟨⟨m.base.run, m.base.low.scope, m.parts.allocArgs, m.base.state.tick, m.fstHid⟩,
            m.evalData.stAfter.tick, m.sig, m.parts.conv, m.evalData.vals, m.evalData.passed,
            calleeIsC m.callee, m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat,
            m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat, m.callee, m.evalData.result,
            m.parts.callStmt, m.wdsts, m.base.state.steps + 1⟩
          fst₃ ∧
        Keeps m.base.run m.base.low.scope m.base.low.before none .none
          { m.base.flatState with cost := m.base.flatState.cost + 1 } fst₃ := by
  have start := inp.before.start inp.tyEq
  have inv₁ := (inp.argsOut.fresh.inv start.inv).realloc (start.inv.allocated.grow inp.growsArgs)
  have hDispFresh : ∀ d ∈ m.wdsts, m.parts.allocHid.nextSlot ≤ d := inp.dispOut.fresh
  have hHidSize := inp.growsHid.size
  have hHidMax := inp.hidMaxFits
  obtain ⟨fst₃, stepOut⟩ :=
    call_step (c :=
      ⟨⟨m.base.run, m.base.low.scope, m.parts.allocArgs, m.base.state.tick, m.fstHid⟩,
        m.evalData.stAfter.tick, m.sig, m.parts.conv, m.evalData.vals, m.evalData.passed,
        calleeIsC m.callee, m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat,
        m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat, m.callee, m.evalData.result,
        m.parts.callStmt, m.wdsts, m.base.state.steps + 1⟩)
      ⟨⟨inp.hidOut.fresh.inv inv₁, show m.parts.allocArgs.dataMax ≤ m.base.run.dataBytes by omega,
          inp.partsOk.convOk, inp.holdsPre, inp.hidOut.post.1, call_hidden_fresh inp, inp.apart⟩,
        (State.addSteps_passArgs (st := m.base.state) (d := 1) _ _).trans inp.evalOk.passEq,
        inp.evalOk.callEq,
        (State.addSteps_writeBack (d := 1) m.base.state _ _ _).trans
          (by simp [inp.evalOk.backEq, State.tick, State.addSteps]),
        ⟨inp.dispOut.nodup, fun d h =>
          show m.parts.allocArgs.nextSlot ≤ d
            by
            have hF := hDispFresh d h
            have hS := inp.growsHid.slots
            omega⟩,
        fun w h => by
        rw [← List.map_append] at h
        obtain ⟨op, -, rfl⟩ := List.mem_map.1 h
        exact (op.eval _).isLt, inp.dispOut.answers m.evalData.passed m.evalData.result, rfl⟩
  have hStepSlots := stepOut.slots
  have hStepBytes := stepOut.bytes
  have hHidSlots := inp.hidOut.fresh.slots
  have hHidMem := inp.hidOut.fresh.mem
  refine ⟨fst₃, stepOut, fun n lt _ _ => ?_, fun a lo hi cells _ => ?_⟩
  · have hArgsS := inp.growsArgs.slots
    have hHidS := inp.growsHid.slots
    rw [hStepSlots n fun h => by
        have hF := hDispFresh n h
        omega,
      hHidSlots n (by omega), inp.argsOut.fresh.slots n lt]
  · have hArgsTop := inp.growsArgs.top
    rw [hStepBytes a lo (show a < m.base.run.dataAddr + m.parts.allocArgs.dataTop by omega) cells,
      hHidMem, inp.argsOut.fresh.mem]

/-- A unit-typed encoded result value is `Val.unit`. -/
private theorem call_result_unit_eq {width : Width} {ty : Ty} {val : Val} {bytes : List UInt8}
    (enc : Ty.encode width ty val = some bytes) (hUnit : ty = .unit) : val = .unit := by
  rw [hUnit] at enc
  simp only [Ty.encode] at enc
  cases hv : val <;> rw [hv] at enc <;>
    first
    | exact hv
    | cases enc

/-- Running the call statement and storing its result finishes `call_sim`. -/
private theorem call_sim_finish {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∃ fuel,
      Finish m.base.run m.base.low.scope m.base.low.before m.base.chk.ty m.base.low.dest
        m.base.flatState m.out
        (Flat.exec m.base.run.flat fuel m.base.low.code m.base.flatState) := by
  have start := inp.before.start inp.tyEq
  obtain ⟨fst₃, stepOut, keepsT⟩ := call_sim_run_step inp
  obtain ⟨destOk₃, destKept⟩ := start.dest.keep keepsT inp.growsArgs
  have ready :
    StoreReady m.base.run m.base.low.scope m.parts.allocArgs
      { m.evalData.stAfter with
        world := m.evalData.result.world, steps := m.base.state.steps + 1 }
      fst₃ m.sig.result m.base.low.dest :=
    ⟨stepOut.inv, destOk₃, Nat.le_trans inp.growsHid.size inp.hidMaxFits⟩
  obtain ⟨fst₄, charged, resOut⟩ := call_store_result inp ready stepOut
  obtain ⟨bytes, enc⟩ := resOut.enc
  have finish :=
    (stored_finish ready resOut.stored (call_result_unit_eq enc)).after
      ⟨keepsT, inp.growsArgs, start.inv.allocated, fun _ _ => destKept⟩
  have reach :
    Reaches m.base.run.flat m.parts.callCode
      { m.base.flatState with cost := m.base.flatState.cost + 1 }
      { fst₄ with cost := fst₄.cost + charged } := by
    rw [← inp.partsOk.callEq]
    exact
      inp.argsOut.reach.seqs_cons
        (Reaches.seqs_cons inp.hidOut.reaches (stepOut.reach.seqs_cons resOut.reach))
  have hOutEq := inp.evalOk.outEq
  rw [inp.partsOk.codeEq, inp.tyEq, hOutEq]
  refine
    finish_after_tick
      ⟨m.base.run, m.base.low.scope, m.base.low.before, some m.sig.result, m.base.low.dest,
        m.base.flatState, { fst₄ with cost := fst₄.cost + charged },
        { signal := .normal m.evalData.result.result,
          state :=
            { m.evalData.stAfter with
              world := m.evalData.result.world, steps := m.base.state.steps + 1 } },
        m.parts.callCode⟩
      reach (finish.charge ?_)
  have hLeWork : charged ≤ m.base.low.after.work := by
    rw [← inp.partsOk.afterEq]
    exact resOut.workLe
  simpa [resOut.stored.cost, stepOut.cost, inp.hidOut.fresh.cost, inp.argsOut.fresh.cost,
    State.tick] using charge_le inp.before.inv.cost (Nat.le_trans hLeWork inp.before.workFits)

/-- A call simulates, of a Millipede function, a C function or a system call. -/
public theorem call_sim (width : Width) (callee : Callee) (sig : Sig) (args : List Atom) :
    ExpSim width (.call callee sig args) := by
  intro run low chk st fst out before eval
  obtain ⟨tyEq, checked⟩ := typed_call before.typed
  have scopeWidth := before.inv.scopeWidth
  obtain ⟨p, pOk⟩ := unpack_lowerCall scopeWidth before.lowered
  obtain ⟨ev, evOk⟩ := call_eval_unpack before.inv.runOk.coreWidth eval
  have sound := (before.sound _ (visits_self run.core _ st)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, evOk.valsEq] at sound
  have growsArgs :=
    grows_argsWords low.scope (calleeIsC callee) p.conv.params args low.before (p.argCode, p.words)
      p.allocArgs pOk.argsOk
  have growsHid :=
    grows_hiddenOf low.scope sig p.conv.result low.dest p.allocArgs p.hidden p.allocHid pOk.hidOk
  have growsStmt :=
    grows_callStmtOf low.scope callee p.hidden.words p.words p.dsts _ p.callStmt p.allocStmt
      pOk.stmtOk
  have growsRes :=
    growsStmt.trans
      (grows_resultCodeOf sig.result p.conv.result p.dsts p.hidden.dest p.allocStmt p.resultCode
        p.allocRes pOk.resOk)
  have hResSize := growsRes.size
  have hBeforeFits := before.fits
  rw [← pOk.afterEq] at hBeforeFits
  simp at hResSize
  obtain ⟨paramsOk, clsOk⟩ := ofSig_parts pOk.convOk
  have start := before.start tyEq
  obtain ⟨fst₁, argsOut⟩ :=
    argsWords_holds ⟨start.inv, ⟨chk.ctx, before.agrees, checked⟩, ⟨0, paramsOk⟩, evOk.valsEq⟩
      pOk.argsOk
  have inv₁ := (argsOut.fresh.inv start.inv).realloc (start.inv.allocated.grow growsArgs)
  obtain ⟨fst₂, hidOut⟩ :=
    hiddenOf_ready (c := ⟨run, low.scope, p.allocArgs, st.tick, fst₁⟩) inv₁ clsOk pOk.hidOk
      (show p.allocHid.dataMax ≤ run.dataBytes by omega)
  have holdsPre :
    ArgsHold width (homeIn run low.scope) (calleeIsC callee) p.conv.params sig.params ev.vals
      (p.words.map fun op => (op.eval fst₂.frame).toNat) := by
    rw [hidOut.fresh.operands argsOut.below]
    exact argsOut.holds
  obtain ⟨wdsts, dispOut⟩ :=
    call_dispatch_answers (base := ⟨run, low, chk, st, fst⟩) before pOk hidOut.post.2 holdsPre
  have hTopFit : p.allocHid.dataTop ≤ run.dataBytes := by
    have hFit := growsHid.fit (growsArgs.fit before.inv.allocated.top)
    omega
  exact
    call_sim_finish (m :=
      ⟨⟨run, low, chk, st, fst⟩, out, callee, sig, args, p, ev, fst₁, fst₂, wdsts⟩)
      ⟨before, tyEq, pOk, evOk, clsOk, sound.2, growsArgs, growsHid, growsStmt, growsRes, argsOut,
        hidOut, dispOut, holdsPre, show p.allocHid.dataMax ≤ run.dataBytes by omega, hTopFit⟩

end Millipede.Lower.Sim
