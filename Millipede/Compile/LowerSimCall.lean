module

public import Millipede.Compile.LowerSimSyscall
import Millipede.Core.SemSteps

/-!
# The simulation of a call

`call_sim` proves that a call simulates, whether it calls a Millipede function, a C function or
a system call. The code of the arguments leaves words that represent the passed values,
`callView_holds`, and the hidden result pointer runs as a `FreshPhase`, `hiddenOf_ready`. The
callee is reached only through what `Callees` says of it, `Realises`, `RealisesC` or
`syscall_perform`, which gives an outcome that answers the call as Core does, `StmtAnswers`;
`call_step` follows the call statement from any such answer. The final values are written back,
`writeBack_inv`, and the result words, or the hidden result buffer, are stored at the destination.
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
  | x :: l, a, a', ds, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨ds', a₂, hBind₂⟩ := M.bind_ok.1 (freshSlot_bind_ok h)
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

/-- `Inv` holds after a call that keeps the slots allocated before and the regions, changes no
byte of a cell or outside the free stack, and makes the events those of the Core call. -/
private theorem inv_afterCall {width : Width} {invCtx : InvStateCtx width}
    {fstAfter : Flat.State width.bits} {steps : Nat} :
    Inv invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState →
      (∀ n, n < invCtx.alloc.nextSlot → fstAfter.frame.slots n = invCtx.flatState.frame.slots n) →
      fstAfter.frame.dataAddr = invCtx.flatState.frame.dataAddr →
      fstAfter.mem.regions = invCtx.flatState.mem.regions →
      (∀ a,
        (invCtx.run.free a = false ∨
            ∃ cell ∈ cellsOf invCtx.run invCtx.scope,
              ∃ s, cell.span width = some s ∧ s.contains a = true) →
          fstAfter.mem.bytes a = invCtx.flatState.mem.bytes a) →
      invCtx.flatState.cost ≤ (invCtx.run.work + 1) * steps →
      fstAfter.cost = invCtx.flatState.cost →
      Inv invCtx.run invCtx.scope invCtx.alloc
        { invCtx.state with
          world := fstAfter.world, steps }
        fstAfter :=
  fun inv slots dataAddr regions bytes stepsLe costEq =>
  ({ inv with
          cost := stepsLe
          cells :=
            ⟨inv.cells.1, fun i cell v hc hv =>
              (inv.cells.2 i cell v hc hv).congrMem rfl fun s hs a ha =>
                bytes a (.inr ⟨cell, List.mem_of_getElem? hc, s, hs, ha⟩)⟩
          spans := by
            simpa only [SpansOk, Memory.readable, Memory.writable, regions] using inv.spans
          hiddenBuf := by simpa only [HiddenOk, Memory.writable, regions] using inv.hiddenBuf
          regions := regions.trans inv.regions, world := rfl
          untouched := fun a free notSpans =>
            (bytes a (.inl free)).trans (inv.untouched a free notSpans) } :
        Inv invCtx.run invCtx.scope invCtx.alloc
          { invCtx.state with
            world := fstAfter.world, steps }
          { invCtx.flatState with
            mem := fstAfter.mem, world := fstAfter.world }).frame
    ⟨fun n mem => slots n (mem.elim (inv.allocated.slots n · |>.1) (inv.allocated.hidden n)), rfl,
      rfl, dataAddr, costEq⟩

/-! ## Reaching the callee -/

/-- A call of a Millipede function or a C function that the Core call answers gives back, through
`Callees` alone, an outcome of as many result words as the convention returns that answers the
call as Core does. -/
private theorem callee_outcome {width : Width} {run : Run width} {callee : Callee} {sig : Sig}
    {args : List Atom} (callees : Callees run (.call callee sig args)) :
    ∀ {sym : String} {conv : Convention} {passed : List Val} {world : World} {result : CallResult}
      {words : List Nat} {mem : Memory},
      (callee = .fn sym ∨ callee = .externC sym) →
        CallInput run sig conv passed words mem →
        run.core.call callee sig passed world = some result →
        ∃ raw out,
          run.flat.env sym world (words.map (BitVec.ofNat width.bits)) mem = some raw ∧
            (raw.results.length = conv.resultWords ∧
              Answers run sig conv passed words mem result raw out) := by
  intro sym conv passed world result words mem hsym input core
  have answers :
    ∀ {raw out : CallOutcome width.bits},
      Represents width (calleeFree run) sig conv words mem
          (callView width sig conv passed words mem).spans result out →
        raw.mem = out.mem →
        raw.world = out.world →
        CutTo width sig raw.results out.results →
        raw.results.length = conv.resultWords ∧
          Answers run sig conv passed words mem result raw out :=
    @fun raw out rep same worldEq cut =>
      have rawLen :=
        cut.1.trans
          ((List.length_map ..).symm.trans
            (resultRepresents_length
              ⟨width, conv.result, sig.result, result.result, words, out.results.map BitVec.toNat,
                out.mem⟩
              rep.result))
      ⟨rawLen, rep, same, worldEq, by
        simpa only [Convention.resultWords, List.take_of_length_le (Nat.le_of_eq rawLen)] using cut⟩
  rcases hsym with rfl | rfl
  · obtain ⟨out, env, rep⟩ :=
      callees.fns sym sig (by simp [callSites]) conv input.convOk passed world result words mem
        input.bounded input.view input.free core
    exact
      ⟨out, out, env,
        answers rep rfl rfl
          ⟨rfl, fun k x y hx hy => by
            rw [hx] at hy
            cases hy
            rfl⟩⟩
  · obtain ⟨out, hRaw, rep⟩ :=
      callees.externs sym sig (by simp [externSites]) conv input.convOk passed world result words
        mem input.bounded input.view input.free core
    obtain ⟨raw, env, rfl⟩ := hRaw
    exact ⟨raw, _, env, answers (raw := raw) rep rfl rfl (cutTo_cutResults sig raw.results)⟩

/-- Spec that `stmt` answers a call from `fst` as Core's call answers it with `r`, writing the
result words into `dsts` and adopting the matching outcome's memory and events. Proof-only
evidence. -/
private def StmtAnswers {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (stmt : Flat.Stmt) (dsts : List Nat)
    (fst : Flat.State width.bits) (r : CallResult) : Prop :=
  ∃ raw out : CallOutcome width.bits,
    Reaches run.flat stmt fst
        { fst with
          frame := fst.frame.setAll dsts raw.results, mem := raw.mem, world := raw.world } ∧
      (raw.results.length = dsts.length ∧ Answers run sig conv passed words fst.mem r raw out)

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
fresh data-block buffer whose address is held in the pointer word and slot `baseSlot` together with
the lowered copy code to `dest`. Proof-only evidence. -/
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

/-- Lowering `hiddenOf` on a `.hidden bytes` result class unpacks into its `allocData` offset,
post-alloc state, and `copyOut` statement. -/
private theorem hiddenOf_unpack {width : Width} {scope : Scope} {sig : Sig} {dest : Dest} :
    ∀ {alloc after : Alloc} {hidden : Hidden} {bytes : Nat},
      scope.width = width →
        ResultClass.ofTy width sig.result = .ok (.hidden bytes) →
        hiddenOf scope sig (.hidden bytes) dest alloc = .ok (hidden, after) →
        ∃ (off : Nat) (a' : Alloc) (copyOut : Flat.Stmt),
          (allocData width sig.result alloc = .ok (off, a') ∧
              copy width sig.result (.mem a'.nextSlot 0) dest
                  { a' with nextSlot := a'.nextSlot + 2 } =
                .ok (copyOut, after)) ∧
            ({
                  code :=
                    (Flat.Stmt.frameAddr a'.nextSlot off).seq
                      (.bin (a'.nextSlot + 1) .add (.slot a'.nextSlot) (.imm 0)),
                  words := [.slot (a'.nextSlot + 1)], copyOut, dest := .none } =
                hidden ∧
              sig.result.size width = bytes ∧ 2 * width.bytes < sig.result.size width) := by
  intro alloc after hidden bytes scopeWidth clsOk lowered
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, big⟩ <;> simp at h
  subst h
  unfold hiddenOf at lowered
  obtain ⟨tempRes, a₃, hBind₁⟩ := simBind_ok lowered
  obtain ⟨cd, d, src⟩ := tempRes
  obtain ⟨memPair, a₄, hBind₂⟩ := simBind_ok hBind₁.2
  obtain ⟨b, o⟩ := memPair
  obtain ⟨out, a₆, hBind₄⟩ := simBind_ok (freshSlot_bind_ok hBind₂.2)
  obtain ⟨hHidEq, hAfterEq⟩ := M.pure_ok.1 hBind₄.2
  subst hAfterEq
  have tempOk := hBind₁.1
  have copyOk := hBind₄.1
  rw [scopeWidth] at tempOk copyOk
  rw [tempFor_of_hidden noRef big] at tempOk
  obtain ⟨off, a', hTemp₁⟩ := simBind_ok tempOk
  have hTempF := freshSlot_bind_ok hTemp₁.2
  obtain ⟨hTrip, hA3⟩ := M.pure_ok.1 hTempF
  subst hA3
  obtain ⟨rfl, hPair⟩ := Prod.mk.inj hTrip
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hMemPure : (a'.nextSlot, 0) = (b, o) ∧ { a' with nextSlot := a'.nextSlot + 1 } = a₄ := by
    simpa only [memDest, M.pure_ok] using hBind₂.1
  obtain ⟨hMemPair, hA4⟩ := hMemPure
  subst hA4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hMemPair
  exact ⟨off, a', out, ⟨hTemp₁.1, copyOk⟩, hHidEq, rfl, big⟩

/-- Hidden-buffer branch of `hiddenOf_ready` expressed as a `FreshPhase`. -/
private theorem hiddenOf_ready_hidden {width : Width} {c : InvStateCtx width} {sig : Sig}
    {dest : Dest} :
    ∀ {after : Alloc} {hidden : Hidden} {bytes : Nat},
      Inv c.run c.scope c.alloc c.state c.flatState →
        ResultClass.ofTy width sig.result = .ok (.hidden bytes) →
        hiddenOf c.scope sig (.hidden bytes) dest c.alloc = .ok (hidden, after) →
        after.dataMax ≤ c.run.dataBytes →
        FreshPhase c.run.flat c.alloc after hidden.code c.flatState fun fst' =>
          HiddenWords c.run c.scope fst'.mem (.hidden bytes)
              (hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
            HiddenAfter c.run c.scope sig c.alloc after fst' (.hidden bytes) dest hidden := by
  intro after hidden bytes inv clsOk lowered fits
  have growsH := grows_hiddenOf c.scope sig (.hidden bytes) dest c.alloc hidden after lowered
  obtain ⟨off, a', hUnpack⟩ := hiddenOf_unpack inv.scopeWidth clsOk lowered
  obtain ⟨copyOut, hLow, hRest⟩ := hUnpack
  obtain ⟨hHidEq, hSizeEq, hBig⟩ := hRest
  obtain ⟨lo, top, slotsEq⟩ := allocData_ok hLow.1
  have hCopyTop : a'.dataTop ≤ after.dataTop :=
    (grows_copy width sig.result (.mem a'.nextSlot 0) dest { a' with nextSlot := a'.nextSlot + 2 }
        copyOut after hLow.2).top
  have home : FreshHome c.run c.alloc after ⟨sig.result, .frame off, true⟩ :=
    ⟨growsH, fits, by simp [varCell, Cell.slots], fun o h => by
      cases h
      dsimp only
      omega⟩
  have hSpan :=
    home.span inv (s := ⟨c.run.dataAddr + off, sig.result.size width, true⟩)
      (by simp [varCell, Cell.span])
  have hSpanFits : c.run.dataAddr + off + sig.result.size width ≤ 2 ^ width.bits := hSpan.2.2.1
  have hLt : c.run.dataAddr + off < 2 ^ width.bits := by omega
  have p₁ :=
    FreshPhase.of_frameAddr (ctx := c.run.flat) (a := c.alloc) (b := c.alloc) (dst := a'.nextSlot)
      (off := off) (fst := c.flatState) (by omega) (Alloc.Grows.refl _) (post := fun s =>
      s.frame.slots a'.nextSlot = BitVec.ofNat width.bits (c.run.dataAddr + off) ∧
        s.mem = c.flatState.mem)
      ⟨by simp [inv.dataAddr], rfl⟩
  have p₂ :=
    p₁.seq fun s₁ _ h₁ =>
      FreshPhase.of_bin (ctx := c.run.flat) (a := c.alloc) (b := after) (dst := a'.nextSlot + 1)
        (op := .add) (lhs := .slot a'.nextSlot) (rhs := .imm 0) (fst := s₁) (by omega) growsH
        (post := fun s₂ =>
        s₂.frame.slots (a'.nextSlot + 1) = BitVec.ofNat width.bits (c.run.dataAddr + off) ∧
          s₂.frame.slots a'.nextSlot = BitVec.ofNat width.bits (c.run.dataAddr + off) ∧
          s₂.mem = c.flatState.mem)
        ⟨by simp [Flat.BinOp.eval, h₁.1], by simp [h₁.1], h₁.2⟩
  obtain ⟨fst₂, out₂⟩ := p₂.castCode (congrArg Hidden.code hHidEq) rfl
  obtain ⟨hS1, hS0, hMem⟩ := out₂.post
  refine ⟨fst₂, out₂.reaches, out₂.fresh, growsH, ?_, ?_⟩
  · rw [← hHidEq]
    exact
      ⟨c.run.dataAddr + off, by simp [hS1, Nat.mod_eq_of_lt hLt], by
        rw [← hSizeEq]
        exact hSpan.2.2.1, by simpa [hMem, ← hSizeEq] using hSpan.2.2.2.2.1, fun cell hc t ht => by
        rw [Span.disjoint_comm]
        simpa [← hSizeEq] using hSpan.1 cell hc t ht⟩
  · rw [← hHidEq]
    exact
      ⟨rfl, a'.nextSlot, { a' with nextSlot := a'.nextSlot + 2 }, off, by
        simpa only [inv.scopeWidth] using hLow.2, by simp [slotsEq],
        Nat.lt_add_of_pos_right (by decide), show c.alloc.nextSlot ≤ a'.nextSlot + 2 by omega, by
        simp [hS1, Nat.mod_eq_of_lt hLt], by simp [hS0, Nat.mod_eq_of_lt hLt], lo,
        show off + bytes ≤ after.dataTop by omega, hSizeEq⟩

/-- The code of a call's hidden result pointer changes only temporaries and leaves words that
`HiddenWords` accepts, a fresh buffer when the result goes through one, as a `FreshPhase`. -/
private theorem hiddenOf_ready {width : Width} {c : InvStateCtx width} {sig : Sig} {dest : Dest} :
    ∀ {cls : ResultClass} {after : Alloc} {hidden : Hidden},
      Inv c.run c.scope c.alloc c.state c.flatState →
        ResultClass.ofTy width sig.result = .ok cls →
        hiddenOf c.scope sig cls dest c.alloc = .ok (hidden, after) →
        after.dataMax ≤ c.run.dataBytes →
        FreshPhase c.run.flat c.alloc after hidden.code c.flatState fun fst' =>
          HiddenWords c.run c.scope fst'.mem cls
              (hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
            HiddenAfter c.run c.scope sig c.alloc after fst' cls dest hidden := by
  intro cls after hidden inv clsOk lowered fits
  cases cls with
  | hidden bytes => exact hiddenOf_ready_hidden inv clsOk lowered fits
  | none =>
    obtain ⟨hHidEq, hAfterEq⟩ := M.pure_ok.1 lowered
    subst hAfterEq
    subst hHidEq
    exact FreshPhase.skip (by simp [HiddenWords, HiddenAfter])
  | words _ _ =>
    obtain ⟨hHidEq, hAfterEq⟩ := M.pure_ok.1 lowered
    subst hAfterEq
    subst hHidEq
    exact FreshPhase.skip (by simp [HiddenWords, HiddenAfter])

/-! ## The call itself -/

/-- A byte of a cell lies in the data block below its top, or outside the free stack. -/
private theorem cell_byte {width : Width} {invCtx : InvStateCtx width}
    (inv : Inv invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState) :
    ∀ {cell : Cell} {span : Span} {addr : Nat},
      cell ∈ cellsOf invCtx.run invCtx.scope →
        cell.span width = some span →
        span.contains addr = true →
        invCtx.run.dataAddr ≤ addr ∧ addr < invCtx.run.dataAddr + invCtx.alloc.dataTop ∨
          invCtx.run.free addr = false := by
  intro cell span addr hc hs ha
  simp only [cellsOf, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨v, hv, hCell⟩ | target
  · rw [← hCell] at hs
    obtain ⟨off, home, hSpan⟩ := varCell_span hs
    rw [hSpan] at ha
    have hAlloc := inv.allocated.data v hv off home
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact .inl (by omega)
  · exact .inr (inv.runOk.targets cell target span hs addr ha)

/-- A span of the hidden result pointer's words is the buffer its first word points at. -/
private theorem hiddenSpan_mem {conv : Convention} {words : List Nat} {S : Span}
    (h : S ∈ (hiddenSpan conv words).toList) :
    ∃ (bytes addr : Nat) (rest : List Nat),
      conv.result = .hidden bytes ∧ (words = addr :: rest ∧ S = ⟨addr, bytes, true⟩) := by
  cases hc : conv.result with
  | hidden bytes =>
    cases hw : words with
    | nil => simp [hiddenSpan, hc, hw] at h
    | cons addr
      rest =>
      simp only [hiddenSpan, hc, hw, Option.toList_some, List.mem_singleton] at h
      exact ⟨bytes, addr, rest, rfl, rfl, h⟩
  | _ => simp [hiddenSpan, hc] at h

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

/-- Postcondition of `call_step`. This is proof-only evidence. -/
private structure CallStepOut {width : Width} (invCtx : InvStateCtx width) (stAfter : State)
    (sig : Sig) (conv : Convention) (hiddenWords argWords : List Nat) (result : CallResult)
    (stmt : Flat.Stmt) (dsts : List Nat) (steps : Nat) (fst' : Flat.State width.bits) : Prop where
  /-- call statement reaches `fst'` -/
  reach : Reaches invCtx.run.flat stmt invCtx.flatState fst'
  /-- state invariant holds after the call -/
  inv :
    Inv invCtx.run invCtx.scope invCtx.alloc
      { stAfter with
        world := result.world, steps }
      fst'
  /-- cost is unchanged by the call statement -/
  cost : fst'.cost = invCtx.flatState.cost
  /-- slots outside `dsts` are unchanged -/
  slots : ∀ n, n ∉ dsts → fst'.frame.slots n = invCtx.flatState.frame.slots n
  /-- non-cell bytes in the caller's data block are unchanged -/
  bytes :
    ∀ a,
      invCtx.run.dataAddr ≤ a →
        a < invCtx.run.dataAddr + invCtx.alloc.dataTop →
        (∀ cell ∈ cellsOf invCtx.run invCtx.scope,
          ∀ s, cell.span width = some s → s.contains a = false) →
        fst'.mem.bytes a = invCtx.flatState.mem.bytes a
  /-- result words cut to represented result words -/
  outs :
    ∃ outs : List (Word width.bits),
      resultRepresents width conv.result sig.result result.result (hiddenWords ++ argWords)
            (outs.map (·.toNat)) fst'.mem =
          true ∧
        CutTo width sig ((dsts.map fst'.frame.slots).take conv.resultWords) outs

/-- `CallStart` and a verified `callView` equation yield `CallInput`. -/
private theorem callInput_of_start {width : Width} {invCtx : InvStateCtx width} {sig : Sig}
    {conv : Convention} :
    ∀ {vals passed : List Val} {cCall : Bool} {hiddenWords argWords : List Nat},
      CallStart invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState sig conv vals
          (cCall := cCall) hiddenWords argWords →
        (∀ w ∈ hiddenWords ++ argWords, w < 2 ^ width.bits) →
        callView width sig conv passed (hiddenWords ++ argWords) invCtx.flatState.mem =
          ⟨true,
            argSpans width (homeIn invCtx.run invCtx.scope) sig.params vals ++
              (hiddenSpan conv (hiddenWords ++ argWords)).toList⟩ →
        CallInput invCtx.run sig conv passed (hiddenWords ++ argWords) invCtx.flatState.mem :=
  fun start bounded view =>
  { convOk := start.convOk, bounded, view := by rw [view]
    free := fun a h => by
      simp only [calleeFree, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
        decide_eq_true_eq] at h
      have hf := start.inv.runOk.free a h.1
      simp only [List.any_eq_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq, not_and,
        Nat.not_lt] at hf
      by_cases lo : invCtx.run.dataAddr ≤ a <;>
        simp [start.inv.regions, frameRegion, Region.contains, lo, h.2] <;>
        exact hf }

/-- Bytes outside the free stack or below `invCtx.alloc.dataTop` and apart from exclusive argument
spans remain unchanged across a call outcome. -/
private theorem call_step_key {width : Width} {invCtx : InvStateCtx width} {sig : Sig}
    {conv : Convention} :
    ∀ {vals : List Val} {cCall : Bool} {hiddenWords argWords : List Nat} {memOut : Memory},
      CallStart invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState sig conv vals
          (cCall := cCall) hiddenWords argWords →
        (∀ a,
          calleeFree invCtx.run a = false →
            (∀
              S ∈
                argSpans width (homeIn invCtx.run invCtx.scope) sig.params vals ++
                  (hiddenSpan conv (hiddenWords ++ argWords)).toList,
              S.exclusive = true → S.contains a = false) →
            memOut.bytes a = invCtx.flatState.mem.bytes a) →
        ∀ a,
          (invCtx.run.free a = false ∨
              invCtx.run.dataAddr ≤ a ∧ a < invCtx.run.dataAddr + invCtx.alloc.dataTop) →
            (∀ S ∈ argSpans width (homeIn invCtx.run invCtx.scope) sig.params vals,
              S.exclusive = true → S.contains a = false) →
            memOut.bytes a = invCtx.flatState.mem.bytes a := by
  intro vals cCall hiddenWords argWords memOut start untouched a outside args
  have inv := start.inv
  have top := inv.allocated.top
  have fits := start.fits
  refine untouched a ?_ fun S mem ex => Bool.eq_false_iff.2 fun h => ?_
  · rcases outside with h | h
    · simp [calleeFree, h]
    · simp [calleeFree]
      omega
  · rcases List.mem_append.1 mem with m | hid
    · rw [args S m ex] at h
      cases h
    · obtain ⟨lo, hi⟩ := start.hiddenFresh S hid a h
      rcases outside with free | ⟨_, hi'⟩
      · simp [inv.runOk.block a (by omega) hi] at free
      · omega

/-- Bytes below `invCtx.alloc.dataTop` outside every cell of `cellsOf` remain unchanged across a
call outcome. -/
private theorem call_step_bytes_apart {width : Width} {invCtx : InvStateCtx width} {sig : Sig}
    {vals : List Val} :
    ∀ {memOut : Memory},
      Inv invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState →
        (∀ a,
          (invCtx.run.free a = false ∨
              invCtx.run.dataAddr ≤ a ∧ a < invCtx.run.dataAddr + invCtx.alloc.dataTop) →
            (∀ S ∈ argSpans width (homeIn invCtx.run invCtx.scope) sig.params vals,
              S.exclusive = true → S.contains a = false) →
            memOut.bytes a = invCtx.flatState.mem.bytes a) →
        ∀ a,
          invCtx.run.dataAddr ≤ a →
            a < invCtx.run.dataAddr + invCtx.alloc.dataTop →
            (∀ cell ∈ cellsOf invCtx.run invCtx.scope,
              ∀ s, cell.span width = some s → s.contains a = false) →
            memOut.bytes a = invCtx.flatState.mem.bytes a := by
  intro memOut inv key a lo hi cells
  refine key a (.inr ⟨lo, hi⟩) fun S mem _ => Bool.eq_false_iff.2 fun h => ?_
  rw [argSpans_filterMap] at mem
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 mem
  have hPos : 0 < S.len := by
    simp [Span.contains] at h
    omega
  obtain ⟨cell, cs, cellOut⟩ := (spanIn_cell (q := ⟨invCtx, p.2, p.1, S⟩) inv hp).2 hPos
  have hCell := cells cell cellOut.mem cs cellOut.spanEq
  have hLo : cs.addr ≤ S.addr := cellOut.loLe
  have hHi : S.addr + S.len ≤ cs.addr + cs.len := cellOut.hiLe
  simp [Span.contains] at h hCell
  omega

/-- An address contained in a cell's span lies either outside `run.free` or inside the caller's
data block below `alloc.dataTop`. -/
private theorem cell_byte_of_exists {width : Width} {invCtx : InvStateCtx width} {a : Nat}
    (inv : Inv invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState)
    (h :
      ∃ cell ∈ cellsOf invCtx.run invCtx.scope,
        ∃ s, cell.span width = some s ∧ s.contains a = true) :
    invCtx.run.free a = false ∨
      invCtx.run.dataAddr ≤ a ∧ a < invCtx.run.dataAddr + invCtx.alloc.dataTop := by
  obtain ⟨cell, hc, hSpan⟩ := h
  obtain ⟨cs, hcs, ha⟩ := hSpan
  exact (cell_byte inv hc hcs ha).symm

/-- The call statement of a call finishes with `Inv` of Core's state after the call, changes only
the slots it writes, no byte of the data block below its top outside the cells, and leaves result
words that agree with words that represent the result, when the statement answers the call as
`StmtAnswers` says. -/
private theorem call_step {width : Width} {invCtx : InvStateCtx width} {sig : Sig}
    {conv : Convention} :
    ∀ {stAfter : State} {vals : List Val} {cCall : Bool} {hiddenWords argWords : List Nat}
      {callee : Callee} {result : CallResult} {stmt : Flat.Stmt} {dsts : List Nat} {steps : Nat},
      CallStart invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState sig conv vals
          (cCall := cCall) hiddenWords argWords →
        (∃ passed,
          invCtx.state.passArgs sig.params vals = some passed ∧
            invCtx.run.core.call callee sig passed invCtx.state.world = some result) →
        invCtx.state.writeBack sig.params vals result.finals = some stAfter →
        (dsts.Nodup ∧ ∀ d ∈ dsts, invCtx.alloc.nextSlot ≤ d) →
        (∀ w ∈ hiddenWords ++ argWords, w < 2 ^ width.bits) →
        (∀ passed,
          CallInput invCtx.run sig conv passed (hiddenWords ++ argWords) invCtx.flatState.mem →
            invCtx.run.core.call callee sig passed invCtx.flatState.world = some result →
            StmtAnswers invCtx.run sig conv passed (hiddenWords ++ argWords) stmt dsts
              invCtx.flatState result) →
        invCtx.state.steps = steps →
        ∃ fst',
          CallStepOut invCtx stAfter sig conv hiddenWords argWords result stmt dsts steps fst' := by
  intro stAfter vals cCall hiddenWords argWords callee result stmt dsts steps start coreAnswer
    coreBack dstsOk bounded answers stepsEq
  have inv := start.inv
  obtain ⟨passed, passOk, answer⟩ := coreAnswer
  obtain ⟨passed', passOk', view⟩ :=
    callView_holds (c := invCtx) inv (call := ⟨cCall, sig, conv, vals, argWords, hiddenWords⟩)
      ⟨start.convOk, start.args, start.hidden, start.sound⟩
  rw [passOk] at passOk'
  cases passOk'
  have input := callInput_of_start start bounded view
  rw [← inv.world] at answer
  obtain ⟨raw, out, hStmt⟩ := answers passed input answer
  obtain ⟨hReach, hResLen, hAns⟩ := hStmt
  have rep := hAns.rep
  rw [view] at rep
  let fst' : Flat.State width.bits :=
    { invCtx.flatState with
      frame := invCtx.flatState.frame.setAll dsts raw.results, mem := raw.mem, world := raw.world }
  obtain ⟨regions, untouched⟩ := rep.untouched
  have key := call_step_key start untouched
  have invWB :=
    writeBack_inv (ctx :=
      ⟨invCtx.run, invCtx.scope, invCtx.alloc, out.mem, cCall,
        (hiddenSpan conv (hiddenWords ++ argWords)).toList⟩)
      sig.params vals result.finals inv (.mk (ofSig_parts start.convOk).1 start.args) rep.finals
      coreBack
  have hCostLe : invCtx.flatState.cost ≤ (invCtx.run.work + 1) * steps := by
    rw [← stepsEq]
    exact inv.cost
  have invAfter :=
    inv_afterCall (invCtx := ⟨invCtx.run, invCtx.scope, invCtx.alloc, stAfter, _⟩) (fstAfter :=
      fst') (steps := steps) invWB
      (fun n lt =>
        setAll_slots _ _ _ n fun h => by
          have hDst : invCtx.alloc.nextSlot ≤ n := dstsOk.2 n h
          have hLt : n < invCtx.alloc.nextSlot := lt
          omega)
      (by simp [fst']) (by simp only [fst', hAns.mem, regions, (copyBack_bytes _ _ _).1])
      (fun a cond => by
        dsimp only [fst']
        rw [hAns.mem, (copyBack_bytes _ _ _).2]
        split
        · rfl
        · next hnot =>
            exact
              key a (cond.elim .inl (cell_byte_of_exists (invCtx := invCtx) inv))
                (fun S mem ex => Bool.eq_false_iff.2 fun h => hnot ⟨S, mem, ex, h⟩))
      hCostLe rfl
  rw [show fst'.world = result.world from hAns.world.trans rep.world] at invAfter
  refine
    ⟨fst', hReach, invAfter, rfl, fun n h => setAll_slots _ _ _ n h, fun a lo hi cells => by
      dsimp only [fst']
      rw [hAns.mem]
      exact call_step_bytes_apart inv key a lo hi cells, out.results, by
      simpa only [fst', hAns.mem] using rep.result, ?_⟩
  rw [setAll_map _ _ _ dstsOk.1 hResLen.symm]
  exact hAns.cut

/-- 32-bit scalar branch of `resultSlots_of` on a 64-bit target. -/
private theorem resultSlots_of_w64_32 {sig : Sig} {outs : List (Word Width.w64.bits)}
    {bytes : List UInt8} {k : Nat} :
    ∀ {count : Nat} (lt : k < outs.length),
      count = 1 →
        (sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) →
        outs.map (·.toNat) = resultWordsFor .w64 sig.result bytes count →
        bytes.length = sig.result.size .w64 →
        (outs[k]'lt).toNat %
            2 ^ (8 * min Width.w64.bytes (sig.result.size .w64 - Width.w64.bytes * k)) =
          Layout.bytesToNat (Layout.window bytes (Width.w64.bytes * k) Width.w64.bytes) := by
  intro count lt countEq is32 rep blen
  have sz4 : sig.result.size .w64 = 4 := by
    rcases is32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
  have ltOne : outs.length = 1 := by
    have hLen := congrArg List.length rep
    simp [resultWordsFor, countEq, is32, show Width.w64.bits = 64 from rfl] at hLen
    exact hLen
  have hk : k = 0 := by omega
  subst hk
  have lt32 : Layout.bytesToNat bytes < 2 ^ 32 := by
    simpa [blen, sz4, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt bytes
  have w64bits : Width.w64.bits = 64 := rfl
  have wb8 : Width.w64.bytes = 8 := rfl
  have modEq :
    Scalar.word .w64 .i32 (Layout.bytesToNat bytes) % 2 ^ 32 = Layout.bytesToNat bytes := by
    simp only [Scalar.word, w64bits]
    split <;> omega
  have winEq : Layout.window bytes 0 8 = bytes := by
    simpa only [Layout.window, List.drop_zero] using
      List.take_of_length_le
        (by
          rw [blen, sz4]
          omega)
  have hy := List.getElem?_eq_getElem lt
  have hAt := congrArg (·[0]?) rep
  rw [sz4, wb8]
  simp only [List.getElem?_map, hy, resultWordsFor, is32, w64bits, countEq, and_self, ↓reduceIte,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hAt
  simp only [Nat.mul_zero, winEq, hAt, show 2 ^ (8 * min 8 4) = 2 ^ 32 by decide, modEq]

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
  rw [wb]
  have hy := List.getElem?_eq_getElem lt
  rw [blen, cut.2 k _ _ hx hy]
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
  · obtain ⟨hw64bits, hCount, w32⟩ := h32
    have hw64 : width = .w64 := by
      cases width
      subst hw64bits
      rfl
    subst hw64
    exact resultSlots_of_w64_32 lt hCount w32 rep blen
  · simp only [List.getElem?_map, hy, resultWordsFor, h32, ↓reduceIte, resultWords,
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
  · cases hDsts : dsts with
    | nil =>
      rw [hDsts] at h
      have hF := freshSlot_bind_ok h
      obtain ⟨hEq, _⟩ := M.pure_ok.1 hF
      exact ⟨by omega, by simp, by simp [hEq]⟩
    | cons d rest =>
      cases rest with
      | nil =>
        rw [hDsts] at h
        obtain ⟨hEq, _⟩ := M.pure_ok.1 h
        exact ⟨by omega, by simp, by simp [hEq]⟩
      | cons e rest' =>
        rw [hDsts] at h
        simp only [M.refuse_ok] at h

/-- Whether a callee uses the C calling convention. -/
private def calleeIsC : Callee → Bool
  | .externC _ => true
  | _ => false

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
private theorem unpack_lowerCall {width : Width} {low : Lowered} {callee : Callee} {sig : Sig}
    {args : List Atom} :
    low.scope.width = width →
      lowerExp low.scope (.call callee sig args) low.dest low.before = .ok (low.code, low.after) →
      ∃ p : LoweredCallParts,
        LoweredCallOk width low.scope low.dest low.before low.after low.code callee sig args p := by
  intro scopeWidth lowered
  rw [lowerExp_call] at lowered
  obtain ⟨callCode, a₁, hCall⟩ := simBind_ok lowered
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
    obtain ⟨dsts, aDsts, hDsts⟩ := simBind_ok hHid.2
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

/-- Syscall result conventions never use a hidden return buffer. -/
private theorem syscall_no_hidden {width : Width} {run : Run width} {scope : Scope} {sig : Sig} :
    ∀ {parts : LoweredCallParts} {dest : Dest} {fstPre : Flat.State width.bits},
      SyscallResultOut width sig parts.conv →
        HiddenAfter run scope sig parts.allocArgs parts.allocHid fstPre parts.conv.result dest
          parts.hidden →
        parts.hidden.words = [] := by
  intro parts dest fstPre resOut hHiddenAfter
  rcases resOut.shape with ⟨h, -⟩ | ⟨_, sr⟩
  · rw [h] at hHiddenAfter
    rw [hHiddenAfter.1]
  · rw [sr.resEq] at hHiddenAfter
    rw [hHiddenAfter.1]

/-- A lowered system-call statement writes fresh slots and answers Core's syscall. -/
private theorem call_dispatch_syscall {width : Width} {run : Run width} {scope : Scope}
    {sig : Sig} :
    ∀ {number : Nat} {dest : Dest} {args : List Atom} {vals : List Val} {parts : LoweredCallParts}
      {fstPre : Flat.State width.bits},
      Callees run (.call (.syscall number) sig args) →
        scope.width = width →
        run.core.width = width →
        Convention.ofSig width sig = .ok parts.conv →
        parts.dsts = (List.range parts.conv.resultWords).map (parts.allocHid.nextSlot + ·) →
        callStmtOf scope (.syscall number) parts.hidden.words parts.words parts.dsts
            { parts.allocHid with nextSlot := parts.allocHid.nextSlot + parts.conv.resultWords } =
          .ok (parts.callStmt, parts.allocStmt) →
        HiddenAfter run scope sig parts.allocArgs parts.allocHid fstPre parts.conv.result dest
          parts.hidden →
        ArgsHold width (homeIn run scope) false parts.conv.params sig.params vals
          (parts.words.map fun op => (op.eval fstPre.frame).toNat) →
        ∃ wdsts : List Nat, CallDispatchOut run (.syscall number) sig parts fstPre wdsts := by
  intro number dest args vals parts fstPre callees scopeWidth coreWidth convOk dstsEq stmtOk
    hiddenAfter holdsPre
  obtain ⟨hFits, hShortLen, hStmtEq⟩ := callStmtOf_syscall stmtOk
  have hShort : parts.conv.resultWords ≤ 1 := by simpa [dstsEq] using hShortLen
  have ⟨first, take⟩ :
    parts.dsts.head?.getD (parts.allocHid.nextSlot + parts.conv.resultWords) =
        parts.allocHid.nextSlot ∧
      [parts.allocHid.nextSlot].take parts.conv.resultWords = parts.dsts :=
    by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hShort with h | h <;> simp [dstsEq, h]
  refine ⟨[parts.allocHid.nextSlot], by simp, by simp, take, fun passed r input core => ?_⟩
  have resOut :=
    syscall_result (q := ⟨parts.conv, run.core, number, sig, passed, fstPre.world, r⟩) hShort core
      convOk
  have noHidden := syscall_no_hidden resOut hiddenAfter
  simp only [noHidden, List.map_nil, List.nil_append] at input ⊢
  have fitsN : number < 2 ^ width.bits := by rwa [scopeWidth] at hFits
  obtain ⟨raw, out, perfOut⟩ :=
    syscall_perform (c :=
      ⟨run, number, sig, args, parts.conv, passed,
        parts.words.map fun op => (op.eval fstPre.frame).toNat, fstPre.mem, fstPre.world, r⟩)
      callees ⟨input, ⟨_, _, holdsPre⟩, core, fitsN, coreWidth, hShort⟩
  have perform :
    run.flat.syscalls.perform run.flat.oracle fstPre.world fstPre.mem
        (BitVec.ofNat width.bits number :: parts.words.map (Flat.Operand.eval fstPre.frame)) =
      some raw := by
    simpa [Function.comp_def] using perfOut.performed
  refine ⟨raw, out, ?_, by simp [perfOut.resultsLen], perfOut.answers⟩
  rw [hStmtEq]
  exact
    ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, perform, first, perfOut.resultsLen]⟩

/-- The lowered call statement answers Core's call for syscalls, Millipede functions, and extern C
functions. -/
private theorem call_dispatch_answers {width : Width} {run : Run width} {scope : Scope}
    {sig : Sig} :
    ∀ {callee : Callee} {dest : Dest} {args : List Atom} {vals : List Val}
      {parts : LoweredCallParts} {fstPre : Flat.State width.bits},
      Callees run (.call callee sig args) →
        scope.width = width →
        run.core.width = width →
        Convention.ofSig width sig = .ok parts.conv →
        parts.dsts = (List.range parts.conv.resultWords).map (parts.allocHid.nextSlot + ·) →
        callStmtOf scope callee parts.hidden.words parts.words parts.dsts
            { parts.allocHid with nextSlot := parts.allocHid.nextSlot + parts.conv.resultWords } =
          .ok (parts.callStmt, parts.allocStmt) →
        HiddenAfter run scope sig parts.allocArgs parts.allocHid fstPre parts.conv.result dest
          parts.hidden →
        ArgsHold width (homeIn run scope) (calleeIsC callee) parts.conv.params sig.params vals
          (parts.words.map fun op => (op.eval fstPre.frame).toNat) →
        ∃ wdsts : List Nat, CallDispatchOut run callee sig parts fstPre wdsts := by
  intro callee dest args vals parts fstPre callees scopeWidth coreWidth convOk dstsEq stmtOk
    hiddenAfter holdsPre
  have opsBV :
    ∀ ops : List Flat.Operand,
      (ops.map fun op => (op.eval fstPre.frame).toNat).map (BitVec.ofNat width.bits) =
        ops.map (·.eval fstPre.frame) :=
    fun ops => by simp
  cases callee with
  | syscall number =>
    exact
      call_dispatch_syscall callees scopeWidth coreWidth convOk dstsEq stmtOk hiddenAfter holdsPre
  | fn sym
  | externC sym =>
    obtain ⟨hStmtEq, -⟩ := M.pure_ok.1 stmtOk
    refine
      ⟨parts.dsts, by
        rw [dstsEq]
        exact
          List.Pairwise.map (fun x => parts.allocHid.nextSlot + x)
            (fun _ _ h e => h (Nat.add_left_cancel e)) List.nodup_range,
        fun d h => by
        rw [dstsEq] at h
        simp at h
        omega, List.take_of_length_le (by simp [dstsEq]), fun passed r input core => ?_⟩
    obtain ⟨raw, out, hOut⟩ := callee_outcome callees (sym := sym) (by simp) input core
    obtain ⟨env, hResLen, hAns⟩ := hOut
    have len : raw.results.length = parts.dsts.length := by
      rw [hResLen, dstsEq]
      simp
    simp only [List.map_append, opsBV] at env
    refine ⟨raw, out, ?_, len, hAns⟩
    rw [← hStmtEq]
    exact ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, env, len]⟩

/-- Postcondition of storing a call's result into `dest`. This is proof-only evidence. -/
private structure CallResultStoreOut {width : Width} (run : Run width) (scope : Scope) (dest : Dest)
    (sig : Sig) (parts : LoweredCallParts) (result : CallResult)
    (fstPost fstFinal : Flat.State width.bits) (charged : Nat) : Prop where
  /-- work charged stays within `parts.allocRes.work` -/
  workLe : charged ≤ parts.allocRes.work
  /-- result extraction code reaches `fstFinal` with `charged` extra cost -/
  reach :
    Reaches run.flat
      (seqs [maskOf width sig.result parts.dsts, parts.resultCode, parts.hidden.copyOut]) fstPost
      { fstFinal with cost := fstFinal.cost + charged }
  /-- destination holds the result value -/
  stored : Stored (homeIn run scope) parts.allocArgs sig.result result.result fstPost fstFinal dest
  /-- result value encodes to bytes -/
  enc : ∃ bytes, sig.result.encode width result.result = some bytes

/-- A type requiring a hidden return buffer cannot fit in a wide register pair destination. -/
private theorem hidden_copy_pair_impossible {width : Width} {ty : Ty} {sa : Nat}
    (fits : destFits width ty (.pair sa) = true) (noRef : Lower.Ty.holdsRef ty = false)
    (big : 2 * width.bytes < ty.size width) : False := by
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

/-- The hidden return buffer is disjoint from any memory destination of the call. -/
private theorem hidden_copy_mem_apart {width : Width} {run : Run width} {scope : Scope}
    {sig : Sig} :
    ∀ {dest : Dest} {parts : LoweredCallParts} {stAfter : State} {result : CallResult}
      {steps bytes baseSlot off b p : Nat} {mid : Alloc} {fstPre fstPost : Flat.State width.bits},
      StoreReady run scope parts.allocArgs
          { stAfter with
            world := result.world, steps }
          fstPost sig.result dest →
        HiddenBufInfo run scope sig parts.allocArgs parts.allocHid fstPre bytes dest parts.hidden
          baseSlot mid off →
        2 * width.bytes < sig.result.size width →
        fstPost.frame.slots baseSlot = fstPre.frame.slots baseSlot →
        dest = .mem b p →
        (fstPost.frame.slots baseSlot).toNat + 0 + sig.result.size width ≤
            (fstPost.frame.slots b).toNat + p ∨
          (fstPost.frame.slots b).toNat + p + sig.result.size width ≤
            (fstPost.frame.slots baseSlot).toNat + 0 := by
  intro dest parts stAfter result steps bytes baseSlot off b p mid fstPre fstPost ready bufInfo big
    t₀Same hd
  have hSizeEq := bufInfo.sizeEq
  have pos : 0 < sig.result.size width := by omega
  have hDestCell :
    destCell fstPost sig.result dest =
      some ⟨sig.result, .mem (effectiveAddr (fstPost.frame.slots b) p), true⟩ := by
    rw [hd]
    rfl
  obtain ⟨lo', hi', -⟩ := ready.dest.fresh.2 _ hDestCell _ rfl pos
  simp only [effectiveAddr_ofNat (ready.dest.noWrap b p hd pos) rfl] at lo' hi'
  have hOffGe := bufInfo.offGe
  rw [t₀Same, bufInfo.slotVal]
  omega

/-- Copying a call's hidden-buffer result into `dest` stores `result.result` and bounds work. -/
private theorem call_store_hidden_copy {width : Width} {run : Run width} {scope : Scope}
    {sig : Sig} :
    ∀ {dest : Dest} {parts : LoweredCallParts} {stAfter : State} {result : CallResult}
      {steps bytes baseSlot off : Nat} {mid : Alloc} {fstPre fstPost : Flat.State width.bits}
      {wdsts : List Nat} {encoded : List UInt8},
      scope.width = width →
        StoreReady run scope parts.allocArgs
          { stAfter with
            world := result.world, steps }
          fstPost sig.result dest →
        HiddenBufInfo run scope sig parts.allocArgs parts.allocHid fstPre bytes dest parts.hidden
          baseSlot mid off →
        (∀ n, n ∉ wdsts → fstPost.frame.slots n = fstPre.frame.slots n) →
        (∀ d ∈ wdsts, parts.allocHid.nextSlot ≤ d) →
        parts.allocHid.dataTop ≤ run.dataBytes →
        Lower.Ty.holdsRef sig.result = false →
        2 * width.bytes < sig.result.size width →
        sig.result.encode width result.result = some encoded →
        fstPost.mem.readBytes (run.dataAddr + off) encoded.length = encoded →
        ∃ fstFinal charged,
          (charged ≤ parts.allocHid.work ∧
              Reaches run.flat parts.hidden.copyOut fstPost
                { fstFinal with cost := fstFinal.cost + charged }) ∧
            Stored (homeIn run scope) parts.allocArgs sig.result result.result fstPost fstFinal
              dest := by
  intro dest parts stAfter result steps bytes baseSlot off mid fstPre fstPost wdsts encoded
    scopeWidth ready bufInfo slotsKept wdstsFresh hidDataFits noRef big enc readMem
  have copyOk := bufInfo.copyOk
  rw [scopeWidth] at copyOk
  have blen := (Layout.roundTrip width _ _ _ enc).1
  have hCopySlots :=
    (grows_copy width sig.result (.mem baseSlot 0) dest mid parts.hidden.copyOut parts.allocHid
        copyOk).slots
  have hSlotLt := bufInfo.slotLt
  have t₀Same : fstPost.frame.slots baseSlot = fstPre.frame.slots baseSlot :=
    slotsKept baseSlot fun hMem => by
      have hF := wdstsFresh baseSlot hMem
      omega
  have blockEnd := ready.inv.runOk.blockEnd
  have hOffFits : off + bytes ≤ parts.allocHid.dataTop := bufInfo.offFits
  have hSizeEq : sig.result.size width = bytes := bufInfo.sizeEq
  have hSlotVal := bufInfo.slotVal
  obtain ⟨readable, -⟩ :=
    frame_access ready.inv.regions (mem := fstPost.mem) (addr := run.dataAddr + off) (len :=
      encoded.length) (by omega) (by omega)
  have hEncIn : Ty.encodeIn width (homeIn run scope) sig.result result.result = some encoded := by
    rw [Ty.encodeIn_eq width _ _ noRef]
    exact enc
  obtain ⟨fstFinal, charged, cOut⟩ :=
    copy_stored_view
      ⟨run.flat, homeIn run scope, mid, parts.allocHid, sig.result, result.result, .mem baseSlot 0,
        dest, parts.hidden.copyOut, fstPost⟩
      (pre := parts.allocArgs)
      { grows := bufInfo.midGe
        holds :=
          ⟨encoded, hEncIn, fun _ => by
            rw [t₀Same, hSlotVal]
            omega, by
            rw [t₀Same, hSlotVal]
            exact readable, by
            rw [t₀Same, hSlotVal]
            exact readMem⟩
        srcBelow := by simp [srcSlots, hSlotLt]
        destBelow := fun n hMem => Nat.lt_of_lt_of_le (ready.dest.reads n hMem) bufInfo.midGe
        fits := ready.dest.fits
        room := fun b p hEq pos => by
          dsimp only at hEq pos ⊢
          rw [hEq] at ready
          exact DestOk.room ready pos
        pairApart :=
          ⟨nofun, nofun, fun a o b s h₂ _ => by
            dsimp only at h₂
            have hFits := ready.dest.fits
            rw [h₂] at hFits
            exact (hidden_copy_pair_impossible hFits noRef big).elim⟩
        memApart := fun a o b p hs hd => by
          dsimp only at hs hd
          cases hs
          exact (hidden_copy_mem_apart ready bufInfo big t₀Same hd).imp_right Or.inl }
      copyOk
  have costLe := cOut.workLe
  dsimp only at costLe
  exact ⟨fstFinal, charged, ⟨by omega, cOut.reach⟩, cOut.stored⟩

/-- A call result returned through a hidden buffer is stored in `dest`. -/
private theorem call_store_hidden {width : Width} {run : Run width} {scope : Scope} {sig : Sig} :
    ∀ {dest : Dest} {parts : LoweredCallParts} {stAfter : State} {result : CallResult}
      {steps bytes : Nat} {fstPre fstPost : Flat.State width.bits} {wdsts : List Nat}
      {outs : List (Word width.bits)},
      scope.width = width →
        StoreReady run scope parts.allocArgs
          { stAfter with
            world := result.world, steps }
          fstPost sig.result dest →
        parts.conv.result = .hidden bytes →
        ResultClass.ofTy width sig.result = .ok (.hidden bytes) →
        parts.dsts = (List.range parts.conv.resultWords).map (parts.allocHid.nextSlot + ·) →
        resultCodeOf width sig.result (.hidden bytes) parts.dsts parts.hidden.dest parts.allocStmt =
          .ok (parts.resultCode, parts.allocRes) →
        HiddenAfter run scope sig parts.allocArgs parts.allocHid fstPre (.hidden bytes) dest
          parts.hidden →
        (∀ n, n ∉ wdsts → fstPost.frame.slots n = fstPre.frame.slots n) →
        (∀ d ∈ wdsts, parts.allocHid.nextSlot ≤ d) →
        Alloc.Grows
          { parts.allocHid with nextSlot := parts.allocHid.nextSlot + parts.conv.resultWords }
          parts.allocRes →
        resultRepresents width (.hidden bytes) sig.result result.result
            ((parts.hidden.words.map fun op => (op.eval fstPre.frame).toNat) ++
              parts.words.map fun op => (op.eval fstPre.frame).toNat)
            (outs.map (·.toNat)) fstPost.mem =
          true →
        parts.allocHid.dataTop ≤ run.dataBytes →
        ∃ fstFinal charged,
          CallResultStoreOut run scope dest sig parts result fstPost fstFinal charged := by
  intro dest parts stAfter result steps bytes fstPre fstPost wdsts outs scopeWidth ready hCls clsOk
    dstsEq resOk hiddenAfter slotsKept wdstsFresh growsRes resRep hidDataFits
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  obtain ⟨hdest, hBuf⟩ := hiddenAfter
  obtain ⟨baseSlot, mid, hOff⟩ := hBuf
  obtain ⟨off, hInfo⟩ := hOff
  have big : 2 * width.bytes < sig.result.size width := by
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, h⟩ <;>
      first
      | simp at h
      | exact h
  rw [hdest] at resOk
  obtain ⟨hResCode, -⟩ :=
    M.pure_ok.1
      (show resultCodeOf width sig.result (.hidden bytes) parts.dsts .none _ = _ from resOk)
  unfold resultRepresents at resRep
  simp only [hInfo.wordsEq, List.singleton_append] at resRep
  split at resRep
  case h_2 => simp at resRep
  next bs addr rest enc eq =>
    obtain ⟨rfl, -⟩ := List.cons.inj eq
    simp only [Bool.and_eq_true, beq_iff_eq] at resRep
    obtain ⟨fst₄, charged, hCopy⟩ :=
      call_store_hidden_copy scopeWidth ready hInfo slotsKept wdstsFresh hidDataFits noRef big enc
        resRep.2
    obtain ⟨hWorkReach, stored⟩ := hCopy
    have hWork := growsRes.work
    have maskSkip : maskOf width sig.result parts.dsts = .skip := by
      rw [dstsEq]
      simp only [Convention.resultWords, hCls, ResultClass.wordCount, List.range_one, List.map]
      cases hty : sig.result <;> try rfl
      have hLe8 := (Scalar.bytes_le width ‹_›).2.2
      simp [hty, Ty.size, Ty.shape] at big
      cases width.valid with
      | inl h =>
        simp [Width.bytes, h] at big
        omega
      | inr h =>
        simp [Width.bytes, h] at big
        omega
    refine ⟨fst₄, charged, ?_, ?_, stored, bs, enc⟩
    · simp at hWork
      omega
    · rw [maskSkip, ← hResCode]
      exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons hWorkReach.2)

/-- A zero-sized `Unit` call result with class `.none` is stored in `dest`. -/
private theorem call_store_none {width : Width} {run : Run width} {scope : Scope} {sig : Sig} :
    ∀ {dest : Dest} {parts : LoweredCallParts} {stAfter : State} {result : CallResult} {steps : Nat}
      {fstPre fstPost : Flat.State width.bits} {outs : List (Word width.bits)},
      StoreReady run scope parts.allocArgs
          { stAfter with
            world := result.world, steps }
          fstPost sig.result dest →
        parts.conv.result = .none →
        ResultClass.ofTy width sig.result = .ok .none →
        parts.dsts = (List.range parts.conv.resultWords).map (parts.allocHid.nextSlot + ·) →
        resultCodeOf width sig.result .none parts.dsts parts.hidden.dest parts.allocStmt =
          .ok (parts.resultCode, parts.allocRes) →
        HiddenAfter run scope sig parts.allocArgs parts.allocHid fstPre .none dest parts.hidden →
        resultRepresents width .none sig.result result.result
            ((parts.hidden.words.map fun op => (op.eval fstPre.frame).toNat) ++
              parts.words.map fun op => (op.eval fstPre.frame).toNat)
            (outs.map (·.toNat)) fstPost.mem =
          true →
        ∃ fstFinal charged,
          CallResultStoreOut run scope dest sig parts result fstPost fstFinal charged := by
  intro dest parts stAfter result steps fstPre fstPost outs ready hCls clsOk dstsEq resOk
    hiddenAfter resRep
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  obtain ⟨hHidEq, _⟩ := hiddenAfter
  have hCopyOut : parts.hidden.copyOut = .skip := by rw [hHidEq]
  have hHidDest : parts.hidden.dest = dest := by rw [hHidEq]
  simp only [resultRepresents, Bool.and_eq_true, beq_iff_eq] at resRep
  have empty : parts.dsts = [] := by
    simp [dstsEq, Convention.resultWords, hCls, ResultClass.wordCount]
  rw [empty, hHidDest] at resOk
  obtain ⟨hResCode, -⟩ :=
    M.pure_ok.1 (show resultCodeOf width sig.result .none [] dest _ = _ from resOk)
  refine ⟨fstPost, 0, Nat.zero_le _, ?_, ?_, [], resRep.2⟩
  · rw [empty, show maskOf width sig.result [] = .skip by cases sig.result <;> rfl, ← hResCode,
      hCopyOut]
    exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons (Reaches.skip _))
  · have fits := ready.dest.fits
    rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
    cases hd : dest <;> rw [hd] at fits
    · exact OnlyFresh.refl _ _
    · obtain ⟨s, hs⟩ := destFits_slot fits noRef
      rw [hs] at zero
      cases s <;> simp [Ty.size, Ty.shape, Scalar.bytes] at zero
      cases width.valid with
      | inl h => simp [Width.bytes, h] at zero
      | inr h => simp [Width.bytes, h] at zero
    · have wide := destFits_pair fits noRef
      cases hty : sig.result with
      | scalar s =>
        simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at wide zero
        cases s <;> simp [Scalar.bytes] at wide zero
      | _ => simp [hty, Lower.Ty.isWide] at wide
    · simp only [destFits] at fits
      cases hty : sig.result with
      | scalar s =>
        simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at fits zero
        cases s <;> simp [Scalar.bytes] at fits zero
      | _ => simp [hty, Lower.Ty.isWide] at fits
    · exact
        ⟨[], by
          rw [Ty.encodeIn_eq width _ _ noRef]
          exact resRep.2, by simpa [writeBytes_nil] using OnlyFresh.refl _ fstPost⟩

/-- A call's result is stored into `dest` across all result classes. -/
private theorem call_store_result {width : Width} {run : Run width} {scope : Scope} {sig : Sig} :
    ∀ {dest : Dest} {parts : LoweredCallParts} {stAfter : State} {result : CallResult} {steps : Nat}
      {fstPre fstPost : Flat.State width.bits} {wdsts : List Nat} {outs : List (Word width.bits)},
      scope.width = width →
        StoreReady run scope parts.allocArgs
          { stAfter with
            world := result.world, steps }
          fstPost sig.result dest →
        ResultClass.ofTy width sig.result = .ok parts.conv.result →
        parts.dsts = (List.range parts.conv.resultWords).map (parts.allocHid.nextSlot + ·) →
        resultCodeOf width sig.result parts.conv.result parts.dsts parts.hidden.dest
            parts.allocStmt =
          .ok (parts.resultCode, parts.allocRes) →
        HiddenAfter run scope sig parts.allocArgs parts.allocHid fstPre parts.conv.result dest
          parts.hidden →
        (∀ n, n ∉ wdsts → fstPost.frame.slots n = fstPre.frame.slots n) →
        (∀ d ∈ wdsts, parts.allocHid.nextSlot ≤ d) →
        Alloc.Grows
          { parts.allocHid with nextSlot := parts.allocHid.nextSlot + parts.conv.resultWords }
          parts.allocStmt →
        Alloc.Grows
          { parts.allocHid with nextSlot := parts.allocHid.nextSlot + parts.conv.resultWords }
          parts.allocRes →
        resultRepresents width parts.conv.result sig.result result.result
            ((parts.hidden.words.map fun op => (op.eval fstPre.frame).toNat) ++
              parts.words.map fun op => (op.eval fstPre.frame).toNat)
            (outs.map (·.toNat)) fstPost.mem =
          true →
        parts.allocHid.dataTop ≤ run.dataBytes →
        CutTo width sig (parts.dsts.map fstPost.frame.slots) outs →
        ∃ fstFinal charged,
          CallResultStoreOut run scope dest sig parts result fstPost fstFinal charged := by
  intro dest parts stAfter result steps fstPre fstPost wdsts outs scopeWidth ready clsOk dstsEq
    resOk hiddenAfter slotsKept wdstsFresh growsStmt growsRes resRep hidDataFits cut
  cases hc : parts.conv.result with
  | hidden bytes =>
    rw [hc] at clsOk resOk hiddenAfter resRep
    exact
      call_store_hidden scopeWidth ready hc clsOk dstsEq resOk hiddenAfter slotsKept wdstsFresh
        growsRes resRep hidDataFits
  | none =>
    rw [hc] at clsOk resOk hiddenAfter resRep
    exact call_store_none ready hc clsOk dstsEq resOk hiddenAfter resRep
  | words n size =>
    rw [hc] at clsOk resOk hiddenAfter resRep
    simp only [HiddenAfter] at hiddenAfter
    obtain ⟨hHidEq, hHidAlloc⟩ := hiddenAfter
    have hCopyOut : parts.hidden.copyOut = .skip := by rw [hHidEq]
    have hHidDest : parts.hidden.dest = dest := by rw [hHidEq]
    rw [hHidDest] at resOk
    simp only [resultRepresents] at resRep
    split at resRep
    case h_2 => simp at resRep
    next bytes enc =>
      have hGrowsSlots := growsStmt.slots
      simp only [Convention.resultWords, hc, ResultClass.wordCount] at hGrowsSlots
      have hDstsRange : parts.dsts = (List.range n).map (parts.allocArgs.nextSlot + ·) := by
        rw [dstsEq, hHidAlloc]
        simp [Convention.resultWords, hc, ResultClass.wordCount]
      have hMidSlots : parts.allocArgs.nextSlot + n ≤ parts.allocStmt.nextSlot := by
        rw [← hHidAlloc]
        exact hGrowsSlots
      have hResWords :
        resultRepresents width (.words n size) sig.result result.result [] (outs.map (·.toNat))
            fstPost.mem =
          true := by
        simpa [resultRepresents, enc] using resRep
      obtain ⟨fst₄, reach, stored⟩ :=
        resultCode_stored
          ⟨⟨run, scope, parts.allocArgs,
              { stAfter with
                world := result.world, steps },
              fstPost⟩,
            parts.allocStmt, parts.allocRes, sig.result, result.result, dest, n, size, bytes,
            parts.dsts, parts.resultCode⟩
          ⟨ready, clsOk, enc, resultSlots_of hResWords enc cut, hDstsRange, hMidSlots, resOk⟩
      refine ⟨fst₄, 0, Nat.zero_le _, ?_, stored, bytes, enc⟩
      rw [hCopyOut]
      exact Reaches.seqs_append (xs := [_, _]) (ys := [.skip]) reach (Reaches.skip _)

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

/-- Evaluation of a `.call` expression unpacks into `CallEvalData`. -/
private theorem call_eval_unpack {width : Width} {run : Run width} {callee : Callee} {sig : Sig} :
    ∀ {args : List Atom} {st : State} {out : Outcome},
      run.core.width = width →
        Exp.eval run.core (.call callee sig args) st = some out →
        ∃ d : CallEvalData,
          (args.mapM (Atom.eval width st.cells) = some d.vals ∧
              st.passArgs sig.params d.vals = some d.passed ∧
              run.core.call callee sig d.passed st.world = some d.result) ∧
            (st.writeBack sig.params d.vals d.result.finals = some d.stAfter ∧
              out =
                { signal := .normal d.result.result,
                  state :=
                    { d.stAfter with
                      world := d.result.world, steps := st.steps + 1 } }) := by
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
  exact ⟨⟨vals, passed, r, st'⟩, ⟨rfl, hpass, hr⟩, hback, hOutEq.symm⟩

/-- Any hidden result span from `HiddenAfter` lies in the fresh data block above
`allocArgs.dataTop`. -/
private theorem call_hidden_fresh {width : Width} {run : Run width} {scope : Scope} {sig : Sig} :
    ∀ {parts : LoweredCallParts} {dest : Dest} {fstHid : Flat.State width.bits},
      HiddenAfter run scope sig parts.allocArgs parts.allocHid fstHid parts.conv.result dest
          parts.hidden →
        parts.allocHid.dataTop ≤ run.dataBytes →
        ∀
          S ∈
            (hiddenSpan parts.conv
                ((parts.hidden.words.map fun op => (op.eval fstHid.frame).toNat) ++
                  parts.words.map fun op => (op.eval fstHid.frame).toNat)).toList,
          ∀ a,
            S.contains a = true →
              run.dataAddr + parts.allocArgs.dataTop ≤ a ∧ a < run.dataAddr + run.dataBytes := by
  intro parts dest fstHid hAfter hTopFit S mem a h
  obtain ⟨bytes, addr, hMemRest⟩ := hiddenSpan_mem mem
  obtain ⟨rest, hRes, hWS⟩ := hMemRest
  simp only [HiddenAfter, hRes] at hAfter
  obtain ⟨-, baseSlot, hBuf⟩ := hAfter
  obtain ⟨mid, off, hInfo⟩ := hBuf
  have hW := hWS.1
  rw [hInfo.wordsEq] at hW
  have hAddr : addr = run.dataAddr + off := (List.cons.inj hW).1.symm
  rw [hWS.2, hAddr] at h
  have hOffGe := hInfo.offGe
  have hOffFits := hInfo.offFits
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- A unit-typed encoded result value is `Val.unit`. -/
private theorem call_result_unit_eq {width : Width} {ty : Ty} {val : Val} {bytes : List UInt8}
    (enc : Ty.encode width ty val = some bytes) (hUnit : ty = .unit) : val = .unit := by
  rw [hUnit] at enc
  simp only [Ty.encode] at enc
  cases hv : val <;> rw [hv] at enc <;>
    first
    | exact hv
    | cases enc

/-- Runs the lowered call statement from the midpoint of `call_sim` and establishes `Keeps`. -/
private theorem call_sim_run_step {width : Width} {base : ExpSimCtx width} {callee : Callee}
    {sig : Sig} :
    ∀ {args : List Atom} {p : LoweredCallParts} {ev : CallEvalData}
      {fstArgs fstHid : Flat.State width.bits} {wdsts : List Nat},
      Before base.run base.low base.chk (.call callee sig args) base.state base.flatState →
        base.chk.ty = some sig.result →
        Convention.ofSig width sig = .ok p.conv →
        (base.state.passArgs sig.params ev.vals = some ev.passed ∧
          base.run.core.call callee sig ev.passed base.state.world = some ev.result ∧
          base.state.writeBack sig.params ev.vals ev.result.finals = some ev.stAfter) →
        Borrow.NoAlias.apart (Borrow.NoAlias.argSpans sig.params ev.vals) = true →
        (base.low.before.Grows p.allocArgs ∧ p.allocArgs.Grows p.allocHid) →
        ArgsWordsOut base.run base.low.before p.allocArgs p.argCode p.words
          { base.flatState with cost := base.flatState.cost + 1 } fstArgs
          (ArgsHold width (homeIn base.run base.low.scope) (calleeIsC callee) p.conv.params
            sig.params ev.vals) →
        FreshPhaseRun base.run.flat p.allocArgs p.allocHid p.hidden.code
          (fun fst' =>
            HiddenWords base.run base.low.scope fst'.mem p.conv.result
                (p.hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
              HiddenAfter base.run base.low.scope sig p.allocArgs p.allocHid fst' p.conv.result
                base.low.dest p.hidden)
          fstArgs fstHid →
        CallDispatchOut base.run callee sig p fstHid wdsts →
        ArgsHold width (homeIn base.run base.low.scope) (calleeIsC callee) p.conv.params sig.params
          ev.vals (p.words.map fun op => (op.eval fstHid.frame).toNat) →
        (p.allocHid.dataMax ≤ base.run.dataBytes ∧ p.allocHid.dataTop ≤ base.run.dataBytes) →
        ∃ fst₃,
          CallStepOut ⟨base.run, base.low.scope, p.allocArgs, base.state.tick, fstHid⟩
              ev.stAfter.tick sig p.conv (p.hidden.words.map fun op => (op.eval fstHid.frame).toNat)
              (p.words.map fun op => (op.eval fstHid.frame).toNat) ev.result p.callStmt wdsts
              (base.state.steps + 1) fst₃ ∧
            Keeps base.run base.low.scope base.low.before none .none
              { base.flatState with cost := base.flatState.cost + 1 } fst₃ := by
  intro args p ev fstArgs fstHid wdsts before tyEq convOk evOk apart grows12 argsOut hidOut dispOut
    holdsPre hidFits
  have start := before.start tyEq
  have inv₁ := (argsOut.fresh.inv start.inv).realloc (start.inv.allocated.grow grows12.1)
  have hDispFresh := dispOut.fresh
  have hHidSize := grows12.2.size
  obtain ⟨fst₃, stepOut⟩ :=
    call_step (invCtx := ⟨base.run, base.low.scope, p.allocArgs, base.state.tick, fstHid⟩)
      (stAfter := ev.stAfter.tick) (sig := sig) (conv := p.conv) (cCall := calleeIsC callee)
      ⟨hidOut.fresh.inv inv₁, show p.allocArgs.dataMax ≤ base.run.dataBytes by omega, convOk,
        holdsPre, hidOut.post.1, call_hidden_fresh hidOut.post.2 hidFits.2, apart⟩
      ⟨ev.passed, (State.addSteps_passArgs (st := base.state) (d := 1) _ _).trans evOk.1, evOk.2.1⟩
      ((State.addSteps_writeBack (d := 1) base.state _ _ _).trans
        (by simp [evOk.2.2, State.tick, State.addSteps]))
      ⟨dispOut.nodup, fun d h => by
        have hF := hDispFresh d h
        have hS := grows12.2.slots
        show p.allocArgs.nextSlot ≤ d
        omega⟩
      (fun w h => by
        rw [← List.map_append] at h
        obtain ⟨op, -, rfl⟩ := List.mem_map.1 h
        exact (op.eval _).isLt)
      (fun passed => dispOut.answers passed ev.result) rfl
  refine ⟨fst₃, stepOut, fun n lt _ _ => ?_, fun a lo hi cells _ => ?_⟩
  · have hArgsS := grows12.1.slots
    have hHidS := grows12.2.slots
    rw [stepOut.slots n fun h => by
        have hF := hDispFresh n h
        omega,
      hidOut.fresh.slots n (by omega), argsOut.fresh.slots n lt]
  · have hArgsTop := grows12.1.top
    rw [stepOut.bytes a lo (show a < base.run.dataAddr + p.allocArgs.dataTop by omega) cells,
      hidOut.fresh.mem, argsOut.fresh.mem]

/-- Running the call statement and storing its result finishes `call_sim`. -/
private theorem call_sim_finish {width : Width} {base : ExpSimCtx width} {callee : Callee}
    {sig : Sig} :
    ∀ {args : List Atom} {out : Outcome} {p : LoweredCallParts} {ev : CallEvalData}
      {fstArgs fstHid : Flat.State width.bits} {wdsts : List Nat},
      Before base.run base.low base.chk (.call callee sig args) base.state base.flatState →
        base.chk.ty = some sig.result →
        LoweredCallOk width base.low.scope base.low.dest base.low.before base.low.after
          base.low.code callee sig args p →
        ((base.state.passArgs sig.params ev.vals = some ev.passed ∧
            base.run.core.call callee sig ev.passed base.state.world = some ev.result) ∧
          base.state.writeBack sig.params ev.vals ev.result.finals = some ev.stAfter ∧
          out =
            { signal := .normal ev.result.result,
              state :=
                { ev.stAfter with
                  world := ev.result.world, steps := base.state.steps + 1 } }) →
        ResultClass.ofTy width sig.result = .ok p.conv.result →
        Borrow.NoAlias.apart (Borrow.NoAlias.argSpans sig.params ev.vals) = true →
        (base.low.before.Grows p.allocArgs ∧ p.allocArgs.Grows p.allocHid) →
        (Alloc.Grows { p.allocHid with nextSlot := p.allocHid.nextSlot + p.conv.resultWords }
            p.allocStmt ∧
          Alloc.Grows { p.allocHid with nextSlot := p.allocHid.nextSlot + p.conv.resultWords }
            p.allocRes) →
        ArgsWordsOut base.run base.low.before p.allocArgs p.argCode p.words
          { base.flatState with cost := base.flatState.cost + 1 } fstArgs
          (ArgsHold width (homeIn base.run base.low.scope) (calleeIsC callee) p.conv.params
            sig.params ev.vals) →
        FreshPhaseRun base.run.flat p.allocArgs p.allocHid p.hidden.code
          (fun fst' =>
            HiddenWords base.run base.low.scope fst'.mem p.conv.result
                (p.hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
              HiddenAfter base.run base.low.scope sig p.allocArgs p.allocHid fst' p.conv.result
                base.low.dest p.hidden)
          fstArgs fstHid →
        CallDispatchOut base.run callee sig p fstHid wdsts →
        ArgsHold width (homeIn base.run base.low.scope) (calleeIsC callee) p.conv.params sig.params
          ev.vals (p.words.map fun op => (op.eval fstHid.frame).toNat) →
        (p.allocHid.dataMax ≤ base.run.dataBytes ∧ p.allocHid.dataTop ≤ base.run.dataBytes) →
        ∃ fuel,
          Finish base.run base.low.scope base.low.before base.chk.ty base.low.dest base.flatState
            out (Flat.exec base.run.flat fuel base.low.code base.flatState) := by
  intro args out p ev fstArgs fstHid wdsts before tyEq pOk evOk clsOk apart grows12 grows34 argsOut
    hidOut dispOut holdsPre hidFits
  have start := before.start tyEq
  obtain ⟨fst₃, stepOut, keepsT⟩ :=
    call_sim_run_step before tyEq pOk.convOk ⟨evOk.1.1, evOk.1.2, evOk.2.1⟩ apart grows12 argsOut
      hidOut dispOut holdsPre hidFits
  obtain ⟨outs, resRep, cut⟩ := stepOut.outs
  rw [← List.map_take, dispOut.takeEq] at cut
  obtain ⟨destOk₃, destKept⟩ := start.dest.keep keepsT grows12.1
  have ready :
    StoreReady base.run base.low.scope p.allocArgs
      { ev.stAfter with
        world := ev.result.world, steps := base.state.steps + 1 }
      fst₃ sig.result base.low.dest :=
    ⟨stepOut.inv, destOk₃, Nat.le_trans grows12.2.size hidFits.1⟩
  obtain ⟨fst₄, charged, resOut⟩ :=
    call_store_result before.inv.scopeWidth ready clsOk pOk.dstsEq pOk.resOk hidOut.post.2
      stepOut.slots dispOut.fresh grows34.1 grows34.2 resRep hidFits.2 cut
  obtain ⟨bytes, enc⟩ := resOut.enc
  have finish :=
    (stored_finish ready resOut.stored (call_result_unit_eq enc)).after
      ⟨keepsT, grows12.1, start.inv.allocated, fun _ _ => destKept⟩
  have reach :
    Reaches base.run.flat p.callCode { base.flatState with cost := base.flatState.cost + 1 }
      { fst₄ with cost := fst₄.cost + charged } := by
    rw [← pOk.callEq]
    exact
      argsOut.reach.seqs_cons
        (Reaches.seqs_cons hidOut.reaches (stepOut.reach.seqs_cons resOut.reach))
  rw [pOk.codeEq, tyEq, evOk.2.2]
  refine
    finish_after_tick
      ⟨base.run, base.low.scope, base.low.before, some sig.result, base.low.dest, base.flatState,
        { fst₄ with cost := fst₄.cost + charged },
        { signal := .normal ev.result.result,
          state :=
            { ev.stAfter with
              world := ev.result.world, steps := base.state.steps + 1 } },
        p.callCode⟩
      reach (finish.charge ?_)
  have hLeWork : charged ≤ base.low.after.work := by
    rw [← pOk.afterEq]
    exact resOut.workLe
  simpa [resOut.stored.cost, stepOut.cost, hidOut.fresh.cost, argsOut.fresh.cost, State.tick] using
    charge_le before.inv.cost (Nat.le_trans hLeWork before.workFits)

/-- A call simulates, of a Millipede function, a C function or a system call. -/
public theorem call_sim (width : Width) (callee : Callee) (sig : Sig) (args : List Atom) :
    ExpSim width (.call callee sig args) := by
  intro run low chk st fst out before eval
  obtain ⟨tyEq, checked⟩ := typed_call before.typed
  have scopeWidth := before.inv.scopeWidth
  obtain ⟨p, pOk⟩ := unpack_lowerCall scopeWidth before.lowered
  obtain ⟨ev, evFront, evBack⟩ := call_eval_unpack before.inv.runOk.coreWidth eval
  have sound := (before.sound _ (visits_self run.core _ st)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, evFront.1] at sound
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
    argsWords_holds ⟨start.inv, ⟨chk.ctx, before.agrees, checked⟩, ⟨0, paramsOk⟩, evFront.1⟩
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
    call_dispatch_answers before.callees scopeWidth before.inv.runOk.coreWidth pOk.convOk pOk.dstsEq
      pOk.stmtOk hidOut.post.2 holdsPre
  have hTopFit : p.allocHid.dataTop ≤ run.dataBytes := by
    have hFit := growsHid.fit (growsArgs.fit before.inv.allocated.top)
    omega
  exact
    call_sim_finish (base := ⟨run, low, chk, st, fst⟩) before tyEq pOk ⟨evFront.2, evBack⟩ clsOk
      sound.2 ⟨growsArgs, growsHid⟩ ⟨growsStmt, growsRes⟩ argsOut hidOut dispOut holdsPre
      ⟨show p.allocHid.dataMax ≤ run.dataBytes by omega, hTopFit⟩

end Millipede.Lower.Sim
