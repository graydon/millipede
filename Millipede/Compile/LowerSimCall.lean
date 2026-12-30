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
  | x :: l, a, a', ds, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨d, a₁, hBind₁⟩ := M.bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind₁.1
    obtain ⟨ds', a₂, hBind₂⟩ := M.bind_ok.1 hBind₁.2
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

/-- State bundle for re-establishing `Inv` across a call. This is data. -/
private structure AfterCallCtx (width : Width) where
  /-- state invariant context before the call -/
  invCtx : InvStateCtx width
  /-- Flat state after the call -/
  fstAfter : Flat.State width.bits
  /-- Core step count after the call -/
  steps : Nat

/-- Hypotheses establishing `Inv` after a call. This is proof-only evidence. -/
private structure AfterCallIn {width : Width} (c : AfterCallCtx width) : Prop where
  /-- state invariant before the call -/
  inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState
  /-- allocated slots are preserved -/
  slots :
    ∀ n, n < c.invCtx.alloc.nextSlot → c.fstAfter.frame.slots n = c.invCtx.flatState.frame.slots n
  /-- data block base address is preserved -/
  dataAddr : c.fstAfter.frame.dataAddr = c.invCtx.flatState.frame.dataAddr
  /-- memory regions are preserved -/
  regions : c.fstAfter.mem.regions = c.invCtx.flatState.mem.regions
  /-- cell bytes and non-free bytes are preserved -/
  bytes :
    ∀ a,
      (c.invCtx.run.free a = false ∨
          ∃ cell ∈ cellsOf c.invCtx.run c.invCtx.scope,
            ∃ s, cell.span width = some s ∧ s.contains a = true) →
        c.fstAfter.mem.bytes a = c.invCtx.flatState.mem.bytes a
  /-- step bound covers pre-call cost -/
  stepsLe : c.invCtx.flatState.cost ≤ (c.invCtx.run.work + 1) * c.steps
  /-- call cost is preserved -/
  costEq : c.fstAfter.cost = c.invCtx.flatState.cost

/-- `Inv` holds after a call that keeps the slots allocated before and the regions, changes no
byte of a cell or outside the free stack, and makes the events those of the Core call. -/
private theorem inv_afterCall {width : Width} {c : AfterCallCtx width} (inp : AfterCallIn c) :
    Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc
      { c.invCtx.state with
        world := c.fstAfter.world, steps := c.steps }
      c.fstAfter :=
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
        Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc
          { c.invCtx.state with
            world := c.fstAfter.world, steps := c.steps }
          { c.invCtx.flatState with
            mem := c.fstAfter.mem, world := c.fstAfter.world }).frame
    ⟨fun n mem =>
      inp.slots n (mem.elim (inp.inv.allocated.slots n · |>.1) (inp.inv.allocated.hidden n)), rfl,
      rfl, inp.dataAddr, inp.costEq⟩

/-! ## Reaching the callee -/

/-- Context for looking up a Millipede or C callee outcome via `Callees`. This is data. -/
private structure CalleeOutcomeCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- callee being invoked -/
  callee : Callee
  /-- call signature -/
  sig : Sig
  /-- call argument atoms -/
  args : List Atom
  /-- symbol name of the callee -/
  sym : String
  /-- calling convention -/
  conv : Convention
  /-- passed Core values -/
  passed : List Val
  /-- event world before the call -/
  world : World
  /-- Core call result -/
  result : CallResult
  /-- argument words -/
  words : List Nat
  /-- Flat memory before the call -/
  mem : Memory

/-- Outcome produced by `callee_outcome`. This is proof-only evidence. -/
private structure CalleeOutcomeOut {width : Width} (c : CalleeOutcomeCtx width)
    (raw out : CallOutcome width.bits) : Prop where
  /-- environment lookup produces `raw` -/
  envEq : c.run.flat.env c.sym c.world (c.words.map (BitVec.ofNat width.bits)) c.mem = some raw
  /-- raw result count matches the convention -/
  resultsLen : raw.results.length = c.conv.resultWords
  /-- raw and cut outcomes answer Core's call -/
  answers : Answers c.run c.sig c.conv c.passed c.words c.mem c.result raw out

/-- A call of a Millipede function or a C function that the Core call answers gives back, through
`Callees` alone, an outcome of as many result words as the convention returns that answers the
call as Core does. -/
private theorem callee_outcome {width : Width} {c : CalleeOutcomeCtx width}
    (callees : Callees c.run (.call c.callee c.sig c.args))
    (hsym : c.callee = .fn c.sym ∨ c.callee = .externC c.sym)
    (input : CallInput c.run c.sig c.conv c.passed c.words c.mem)
    (core : c.run.core.call c.callee c.sig c.passed c.world = some c.result) :
    ∃ raw out, CalleeOutcomeOut c raw out := by
  have answers :
    ∀ {raw out : CallOutcome width.bits},
      Represents width (calleeFree c.run) c.sig c.conv c.words c.mem
          (callView width c.sig c.conv c.passed c.words c.mem).spans c.result out →
        raw.mem = out.mem →
        raw.world = out.world →
        CutTo width c.sig raw.results out.results →
        raw.results.length = c.conv.resultWords ∧
          Answers c.run c.sig c.conv c.passed c.words c.mem c.result raw out :=
    @fun raw out rep same world cut =>
      have rawLen :=
        cut.1.trans
          ((List.length_map ..).symm.trans
            (resultRepresents_length
              ⟨width, c.conv.result, c.sig.result, c.result.result, c.words,
                out.results.map BitVec.toNat, out.mem⟩
              rep.result))
      ⟨rawLen, rep, same, world, by
        simpa only [Convention.resultWords, List.take_of_length_le (Nat.le_of_eq rawLen)] using cut⟩
  rcases hsym with hCal | hCal
  · rw [hCal] at callees core
    obtain ⟨out, env, rep⟩ :=
      callees.fns c.sym c.sig (by simp [callSites]) c.conv input.convOk c.passed c.world c.result
        c.words c.mem input.bounded input.view input.free core
    have hAns :=
      answers rep rfl rfl
        ⟨rfl, fun k x y hx hy => by
          rw [hx] at hy
          cases hy
          rfl⟩
    exact ⟨out, out, env, hAns.1, hAns.2⟩
  · rw [hCal] at callees core
    obtain ⟨out, hRaw, rep⟩ :=
      callees.externs c.sym c.sig (by simp [externSites]) c.conv input.convOk c.passed c.world
        c.result c.words c.mem input.bounded input.view input.free core
    obtain ⟨raw, env, rfl⟩ := hRaw
    have hAns := answers (raw := raw) rep rfl rfl (cutTo_cutResults c.sig raw.results)
    exact ⟨raw, _, env, hAns.1, hAns.2⟩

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

/-! ## The hidden result buffer -/

/-- Allocation location for a fresh hidden result buffer. This is data. -/
private structure HiddenBufLoc where
  /-- base address slot -/
  baseSlot : Nat
  /-- allocator passed to `copy` -/
  mid : Alloc
  /-- byte offset in the frame data block -/
  off : Nat

/-- Properties of a fresh hidden result buffer allocated for a call whose result class is
`.hidden bytes`. This is proof-only evidence. -/
private structure HiddenBufInfo {width : Width} (run : Run width) (scope : Scope) (sig : Sig)
    (a₁ a₂ : Alloc) (fst : Flat.State width.bits) (bytes : Nat) (dest : Dest) (hidden : Hidden)
    (loc : HiddenBufLoc) : Prop where
  /-- `copy` lowers `hidden.copyOut` from the hidden buffer to `dest` -/
  copyOk : copy scope.width sig.result (.mem loc.baseSlot 0) dest loc.mid = .ok (hidden.copyOut, a₂)
  /-- base address slot is fresh above `a₁` -/
  slotGe : a₁.nextSlot ≤ loc.baseSlot
  /-- base address slot lies below `loc.mid` -/
  slotLt : loc.baseSlot < loc.mid.nextSlot
  /-- `loc.mid` is at or above `a₁` -/
  midGe : a₁.nextSlot ≤ loc.mid.nextSlot
  /-- hidden pointer word evaluates to `run.dataAddr + loc.off` -/
  wordsEq : hidden.words.map (fun op => (op.eval fst.frame).toNat) = [run.dataAddr + loc.off]
  /-- base address slot holds `run.dataAddr + loc.off` -/
  slotVal : (fst.frame.slots loc.baseSlot).toNat = run.dataAddr + loc.off
  /-- buffer starts at or above `a₁.dataTop` -/
  offGe : a₁.dataTop ≤ loc.off
  /-- buffer ends within `a₂.dataTop` -/
  offFits : loc.off + bytes ≤ a₂.dataTop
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
      ∃ loc : HiddenBufLoc, HiddenBufInfo run scope sig a₁ a₂ fst bytes dest hidden loc
  | _ => hidden = ⟨.skip, [], .skip, dest⟩ ∧ a₂ = a₁

/-- Context for `hiddenOf_ready`. This is data. -/
private structure HiddenReadyCtx (width : Width) where
  /-- state invariant context before `hiddenOf` -/
  invCtx : InvStateCtx width
  /-- allocator after `hiddenOf` -/
  after : Alloc
  /-- call signature -/
  sig : Sig
  /-- result class of `sig.result` -/
  cls : ResultClass
  /-- call destination -/
  dest : Dest
  /-- lowered hidden pointer structure -/
  hidden : Hidden

/-- Postcondition of `hiddenOf_ready`. This is proof-only evidence. -/
private structure HiddenReadyOut {width : Width} (c : HiddenReadyCtx width)
    (fst' : Flat.State width.bits) : Prop where
  /-- hidden setup code reaches `fst'` -/
  reach : Reaches c.invCtx.run.flat c.hidden.code c.invCtx.flatState fst'
  /-- only temporaries above `c.invCtx.alloc` change -/
  fresh : OnlyFresh c.invCtx.alloc c.invCtx.flatState fst'
  /-- hidden words satisfy `HiddenWords` -/
  hiddenWords :
    HiddenWords c.invCtx.run c.invCtx.scope fst'.mem c.cls
      (c.hidden.words.map fun op => (op.eval fst'.frame).toNat)
  /-- post-setup buffer facts hold -/
  hiddenAfter :
    HiddenAfter c.invCtx.run c.invCtx.scope c.sig c.invCtx.alloc c.after fst' c.cls c.dest c.hidden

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

/-- Unpacked parts of `hiddenOf` when the result class is `.hidden bytes`. This is data. -/
private structure HiddenUnpackParts where
  /-- frame offset allocated for the hidden buffer -/
  off : Nat
  /-- allocator after `allocData` -/
  afterAlloc : Alloc
  /-- copy-out statement lowered by `copy` -/
  copyOut : Flat.Stmt

/-- Proof obligations linking `HiddenUnpackParts` to `hiddenOf`. This is proof-only evidence. -/
private structure HiddenUnpackOk {width : Width} (c : HiddenReadyCtx width) (bytes : Nat)
    (u : HiddenUnpackParts) : Prop where
  /-- `allocData` allocates `u.off` -/
  offOk : allocData width c.sig.result c.invCtx.alloc = .ok (u.off, u.afterAlloc)
  /-- `copy` lowers `u.copyOut` -/
  copyOk :
    copy width c.sig.result (.mem u.afterAlloc.nextSlot 0) c.dest
        { u.afterAlloc with nextSlot := u.afterAlloc.nextSlot + 2 } =
      .ok (u.copyOut, c.after)
  /-- lowered hidden structure matches the frame address, pointer slot, and copy-out -/
  hidEq :
    {
        code :=
          (Flat.Stmt.frameAddr u.afterAlloc.nextSlot u.off).seq
            (.bin (u.afterAlloc.nextSlot + 1) .add (.slot u.afterAlloc.nextSlot) (.imm 0)),
        words := [.slot (u.afterAlloc.nextSlot + 1)], copyOut := u.copyOut, dest := .none } =
      c.hidden
  /-- result type size equals `bytes` -/
  sizeEq : c.sig.result.size width = bytes
  /-- result type is larger than two machine words -/
  big : 2 * width.bytes < c.sig.result.size width

/-- Lowering `hiddenOf` on a `.hidden bytes` result class unpacks into `HiddenUnpackParts`. -/
private theorem hiddenOf_unpack {width : Width} {c : HiddenReadyCtx width} {bytes : Nat}
    (scopeWidth : c.invCtx.scope.width = width)
    (clsOk : ResultClass.ofTy width c.sig.result = .ok (.hidden bytes))
    (lowered :
      hiddenOf c.invCtx.scope c.sig (.hidden bytes) c.dest c.invCtx.alloc =
        .ok (c.hidden, c.after)) :
    ∃ u : HiddenUnpackParts, HiddenUnpackOk c bytes u := by
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, big⟩ <;> simp at h
  subst h
  unfold hiddenOf at lowered
  obtain ⟨tempRes, a₃, hBind₁⟩ := simBind_ok lowered
  obtain ⟨cd, d, src⟩ := tempRes
  obtain ⟨memPair, a₄, hBind₂⟩ := simBind_ok hBind₁.2
  obtain ⟨b, o⟩ := memPair
  obtain ⟨t, a₅, hBind₃⟩ := simBind_ok hBind₂.2
  obtain ⟨out, a₆, hBind₄⟩ := simBind_ok hBind₃.2
  obtain ⟨hHidEq, hAfterEq⟩ := M.pure_ok.1 hBind₄.2
  subst hAfterEq
  have tempOk := hBind₁.1
  have copyOk := hBind₄.1
  rw [scopeWidth] at tempOk copyOk
  rw [tempFor_of_hidden noRef big] at tempOk
  obtain ⟨off, a', hTemp₁⟩ := simBind_ok tempOk
  obtain ⟨t', a'', hTemp₂⟩ := simBind_ok hTemp₁.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hTemp₂.1
  obtain ⟨hTrip, hA3⟩ := M.pure_ok.1 hTemp₂.2
  subst hA3
  obtain ⟨rfl, hPair⟩ := Prod.mk.inj hTrip
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hMemPure : (a'.nextSlot, 0) = (b, o) ∧ { a' with nextSlot := a'.nextSlot + 1 } = a₄ := by
    simpa only [memDest, M.pure_ok] using hBind₂.1
  obtain ⟨hMemPair, hA4⟩ := hMemPure
  subst hA4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hMemPair
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind₃.1
  exact ⟨⟨off, a', out⟩, hTemp₁.1, copyOk, hHidEq, rfl, big⟩

/-- Bundled hypotheses for `hiddenOf_ready_hidden`. This is proof-only evidence. -/
private structure HiddenReadyIn {width : Width} (c : HiddenReadyCtx width) (bytes : Nat) :
    Prop where
  /-- state invariant holds -/
  inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState
  /-- result class is `.hidden bytes` -/
  clsEq : c.cls = .hidden bytes
  /-- result class matches `c.sig.result` -/
  clsOk : ResultClass.ofTy width c.sig.result = .ok c.cls
  /-- `hiddenOf` lowered `c.hidden` -/
  lowered : hiddenOf c.invCtx.scope c.sig c.cls c.dest c.invCtx.alloc = .ok (c.hidden, c.after)
  /-- allocated data fits in `c.invCtx.run.dataBytes` -/
  fits : c.after.dataMax ≤ c.invCtx.run.dataBytes

/-- Named projection of `FreshHome.span` for a hidden result buffer. This is proof-only evidence. -/
private structure HiddenSpanInfo {width : Width} (c : HiddenReadyCtx width) (off : Nat) : Prop where
  /-- hidden buffer is disjoint from every live cell span -/
  apart :
    ∀ cell ∈ cellsOf c.invCtx.run c.invCtx.scope,
      ∀ s,
        cell.span width = some s →
          Span.disjoint ⟨c.invCtx.run.dataAddr + off, c.sig.result.size width, true⟩ s = true
  /-- hidden buffer ends within the address space -/
  fits : c.invCtx.run.dataAddr + off + c.sig.result.size width ≤ 2 ^ width.bits
  /-- hidden buffer is writable in `c.invCtx.flatState.mem` -/
  writable :
    c.invCtx.flatState.mem.writable (c.invCtx.run.dataAddr + off) (c.sig.result.size width) = true

/-- `FreshHome.span` on a fresh frame-allocated hidden result buffer yields `HiddenSpanInfo`. -/
private theorem hiddenSpan_info {width : Width} {c : HiddenReadyCtx width} {off : Nat}
    (inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState)
    (home : FreshHome c.invCtx.run c.invCtx.alloc c.after ⟨c.sig.result, .frame off, true⟩) :
    HiddenSpanInfo c off := by
  have hSpan :=
    home.span inv (s := ⟨c.invCtx.run.dataAddr + off, c.sig.result.size width, true⟩)
      (by simp [varCell, Cell.span])
  constructor <;> grind

/-- Computes the hidden result buffer address into two consecutive fresh slots as a `FreshPhase`. -/
private theorem hiddenAddr_phase {width : Width} {c : HiddenReadyCtx width} {u : HiddenUnpackParts}
    (hData : c.invCtx.flatState.frame.dataAddr = c.invCtx.run.dataAddr)
    (hAbove : c.invCtx.alloc.nextSlot ≤ u.afterAlloc.nextSlot)
    (growsH : Alloc.Grows c.invCtx.alloc c.after) :
    FreshPhase c.invCtx.run.flat c.invCtx.alloc c.after
      (.seq (.frameAddr u.afterAlloc.nextSlot u.off)
        (.bin (u.afterAlloc.nextSlot + 1) .add (.slot u.afterAlloc.nextSlot) (.imm 0)))
      c.invCtx.flatState fun fst₂ =>
      fst₂.frame.slots u.afterAlloc.nextSlot =
          BitVec.ofNat width.bits (c.invCtx.run.dataAddr + u.off) ∧
        fst₂.frame.slots (u.afterAlloc.nextSlot + 1) =
          BitVec.ofNat width.bits (c.invCtx.run.dataAddr + u.off) :=
  (FreshPhase.of_frameAddr (dst := u.afterAlloc.nextSlot) (off := u.off) (post := fun fst₁ =>
        fst₁.frame.slots u.afterAlloc.nextSlot =
          BitVec.ofNat width.bits (c.invCtx.run.dataAddr + u.off))
        hAbove (Alloc.Grows.refl _) (by simp [Frame.set_slots, hData])).seq
    fun _ _ hSlot0 =>
    FreshPhase.of_bin (dst := u.afterAlloc.nextSlot + 1) (op := .add) (lhs :=
      .slot u.afterAlloc.nextSlot) (rhs := .imm 0) (by omega) growsH
      (by simp [Frame.set_slots, Flat.Operand.eval, Flat.BinOp.eval, hSlot0])

/-- Hidden-buffer branch of `hiddenOf_ready`. -/
private theorem hiddenOf_ready_hidden {width : Width} {c : HiddenReadyCtx width} {bytes : Nat}
    (inp : HiddenReadyIn c bytes) : ∃ fst', HiddenReadyOut c fst' := by
  have clsOk := inp.clsOk
  have lowered := inp.lowered
  rw [inp.clsEq] at clsOk lowered
  have growsH :=
    grows_hiddenOf c.invCtx.scope c.sig (.hidden bytes) c.dest c.invCtx.alloc c.hidden c.after
      lowered
  obtain ⟨u, uOk⟩ := hiddenOf_unpack inp.inv.scopeWidth clsOk lowered
  obtain ⟨lo, top, slotsEq⟩ := allocData_ok uOk.offOk
  have hCopyTop : u.afterAlloc.dataTop ≤ c.after.dataTop :=
    (grows_copy width c.sig.result (.mem u.afterAlloc.nextSlot 0) c.dest
        { u.afterAlloc with nextSlot := u.afterAlloc.nextSlot + 2 } u.copyOut c.after
        uOk.copyOk).top
  have home : FreshHome c.invCtx.run c.invCtx.alloc c.after ⟨c.sig.result, .frame u.off, true⟩ :=
    ⟨growsH, inp.fits, by simp [varCell, Cell.slots], fun o h => by
      cases h
      dsimp only
      omega⟩
  have hSpan := hiddenSpan_info inp.inv home
  have hBig := uOk.big
  have hLt : c.invCtx.run.dataAddr + u.off < 2 ^ width.bits := by
    have := hSpan.fits
    omega
  have hSizeEq : c.sig.result.size width = bytes := uOk.sizeEq
  obtain ⟨fst₂, r⟩ := hiddenAddr_phase (u := u) inp.inv.dataAddr (by omega) growsH
  refine ⟨fst₂, ?_, r.fresh, ?_, ?_⟩
  · rw [← uOk.hidEq]
    exact r.reaches
  · rw [inp.clsEq, ← uOk.hidEq]
    exact
      ⟨c.invCtx.run.dataAddr + u.off, by simp [Flat.Operand.eval, r.post.2, Nat.mod_eq_of_lt hLt],
        by
        rw [← hSizeEq]
        exact hSpan.fits, by simpa [r.fresh.mem, ← hSizeEq] using hSpan.writable,
        fun cell hc t ht => by
        rw [Span.disjoint_comm]
        simpa [← hSizeEq] using hSpan.apart cell hc t ht⟩
  · rw [inp.clsEq, ← uOk.hidEq]
    exact
      ⟨rfl,
        ⟨u.afterAlloc.nextSlot, { u.afterAlloc with nextSlot := u.afterAlloc.nextSlot + 2 }, u.off⟩,
        by simpa only [inp.inv.scopeWidth] using uOk.copyOk, by simp [slotsEq],
        Nat.lt_add_of_pos_right (by decide),
        show c.invCtx.alloc.nextSlot ≤ u.afterAlloc.nextSlot + 2 by omega, by
        simp [Flat.Operand.eval, r.post.2, Nat.mod_eq_of_lt hLt], by
        simp [r.post.1, Nat.mod_eq_of_lt hLt], lo, show u.off + bytes ≤ c.after.dataTop by omega,
        hSizeEq⟩

/-- The code of a call's hidden result pointer changes only temporaries and leaves words that
`HiddenWords` accepts, a fresh buffer when the result goes through one. -/
private theorem hiddenOf_ready {width : Width} {c : HiddenReadyCtx width}
    (inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState)
    (clsOk : ResultClass.ofTy width c.sig.result = .ok c.cls)
    (lowered : hiddenOf c.invCtx.scope c.sig c.cls c.dest c.invCtx.alloc = .ok (c.hidden, c.after))
    (fits : c.after.dataMax ≤ c.invCtx.run.dataBytes) : ∃ fst', HiddenReadyOut c fst' := by
  cases hCls : c.cls with
  | hidden bytes => exact hiddenOf_ready_hidden ⟨inv, hCls, clsOk, lowered, fits⟩
  | _ =>
    rw [hCls] at lowered
    obtain ⟨hHidEq, hAfterEq⟩ := M.pure_ok.1 lowered
    refine ⟨c.invCtx.flatState, ?_, OnlyFresh.refl _ _, ?_, ?_⟩
    · rw [← hHidEq]
      exact Reaches.skip c.invCtx.flatState
    · rw [hCls, ← hHidEq]
      simp [HiddenWords]
    · rw [hCls, ← hHidEq, ← hAfterEq]
      simp [HiddenAfter]

/-! ## The call itself -/

/-- Query for classifying a byte belonging to a cell of `cellsOf`. This is data. -/
private structure CellByteQuery (width : Width) where
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- cell containing the byte -/
  cell : Cell
  /-- Flat span of `cell` -/
  span : Span
  /-- byte address -/
  addr : Nat

/-- A byte of a cell lies in the data block below its top, or outside the free stack. -/
private theorem cell_byte {width : Width} {q : CellByteQuery width}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (hc : q.cell ∈ cellsOf q.invCtx.run q.invCtx.scope) (hs : q.cell.span width = some q.span)
    (ha : q.span.contains q.addr = true) :
    q.invCtx.run.dataAddr ≤ q.addr ∧ q.addr < q.invCtx.run.dataAddr + q.invCtx.alloc.dataTop ∨
      q.invCtx.run.free q.addr = false := by
  simp only [cellsOf, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨v, hv, hCell⟩ | target
  · rw [← hCell] at hs
    obtain ⟨off, home, hSpan⟩ := varCell_span hs
    rw [hSpan] at ha
    have hAlloc := inv.allocated.data v hv off home
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact .inl (by omega)
  · exact .inr (inv.runOk.targets q.cell target q.span hs q.addr ha)

/-- Unpacked witness data of a hidden result span. This is data. -/
private structure HiddenSpanLoc where
  /-- buffer byte length -/
  bytes : Nat
  /-- buffer base address -/
  addr : Nat
  /-- remaining argument words after the hidden pointer -/
  rest : List Nat

/-- Unpacked witness of a hidden result span. This is proof-only evidence. -/
private structure HiddenSpanOut (conv : Convention) (words : List Nat) (span : Span)
    (loc : HiddenSpanLoc) : Prop where
  /-- result class is `.hidden loc.bytes` -/
  resEq : conv.result = .hidden loc.bytes
  /-- words start with `loc.addr` -/
  wordsEq : words = loc.addr :: loc.rest
  /-- span is `⟨loc.addr, loc.bytes, true⟩` -/
  spanEq : span = ⟨loc.addr, loc.bytes, true⟩

/-- A span of the hidden result pointer's words is the buffer its first word points at. -/
private theorem hiddenSpan_mem {conv : Convention} {words : List Nat} {S : Span}
    (h : S ∈ (hiddenSpan conv words).toList) :
    ∃ loc : HiddenSpanLoc, HiddenSpanOut conv words S loc := by
  cases hc : conv.result with
  | hidden bytes =>
    cases hw : words with
    | nil => simp [hiddenSpan, hc, hw] at h
    | cons addr
      rest =>
      simp only [hiddenSpan, hc, hw, Option.toList_some, List.mem_singleton] at h
      exact ⟨⟨bytes, addr, rest⟩, hc, rfl, h⟩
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

/-- Passed values, callee answer, and post-write-back state produced by Core's call. Proof-only
evidence. -/
private structure CoreCall (core : Core.Ctx) (callee : Callee) (sig : Sig) (st : State)
    (vals : List Val) (r : CallResult) (st' : State) : Prop where
  /-- the values passed and the callee's answer -/
  answer :
    ∃ passed,
      st.passArgs sig.params vals = some passed ∧ core.call callee sig passed st.world = some r
  /-- the final values written back -/
  back : st.writeBack sig.params vals r.finals = some st'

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
  /-- Core call result and write-back -/
  core : CoreCall c.invCtx.run.core c.callee c.sig c.invCtx.state c.vals c.result c.stAfter
  /-- destination slots are distinct and fresh above `c.invCtx.alloc` -/
  dstsOk : c.dsts.Nodup ∧ ∀ d ∈ c.dsts, c.invCtx.alloc.nextSlot ≤ d
  /-- all call words fit in target machine words -/
  bounded : ∀ w ∈ c.hiddenWords ++ c.argWords, w < 2 ^ width.bits
  /-- the call statement answers Core's call -/
  answers :
    ∀ passed,
      CallInput c.invCtx.run c.sig c.conv passed (c.hiddenWords ++ c.argWords)
          c.invCtx.flatState.mem →
        c.invCtx.run.core.call c.callee c.sig passed c.invCtx.flatState.world = some c.result →
        StmtAnswers c.invCtx.run c.sig c.conv passed (c.hiddenWords ++ c.argWords) c.stmt c.dsts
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
    {passed : List Val}
    (view :
      callView width c.sig c.conv passed (c.hiddenWords ++ c.argWords) c.invCtx.flatState.mem =
        ⟨true,
          argSpans width (homeIn c.invCtx.run c.invCtx.scope) c.sig.params c.vals ++
            (hiddenSpan c.conv (c.hiddenWords ++ c.argWords)).toList⟩) :
    CallInput c.invCtx.run c.sig c.conv passed (c.hiddenWords ++ c.argWords)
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
  exact (cell_byte (q := ⟨invCtx, cell, cs, a⟩) inv hc hcs ha).symm

/-- The call statement of a call finishes with `Inv` of Core's state after the call, changes only
the slots it writes, no byte of the data block below its top outside the cells, and leaves result
words that agree with words that represent the result, when the statement answers the call as
`StmtAnswers` says. -/
private theorem call_step {width : Width} {c : CallStepCtx width} (inp : CallStepIn c) :
    ∃ fst', CallStepOut c fst' := by
  have inv := inp.start.inv
  obtain ⟨passed, passOk, answer⟩ := inp.core.answer
  obtain ⟨passed', passOk', view⟩ :=
    callView_holds (c := c.invCtx) inv (call :=
      ⟨c.cCall, c.sig, c.conv, c.vals, c.argWords, c.hiddenWords⟩)
      ⟨inp.start.convOk, inp.start.args, inp.start.hidden, inp.start.sound⟩
  rw [passOk] at passOk'
  cases passOk'
  have input := callInput_of_start inp view
  rw [← inv.world] at answer
  obtain ⟨raw, out, stmtOut⟩ := inp.answers passed input answer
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
      rep.finals inp.core.back
  have hCostLe : c.invCtx.flatState.cost ≤ (c.invCtx.run.work + 1) * c.steps := by
    rw [← inp.stepsEq]
    exact inv.cost
  have invAfter :=
    inv_afterCall (c :=
      ⟨⟨c.invCtx.run, c.invCtx.scope, c.invCtx.alloc, c.stAfter, _⟩, fst', c.steps⟩)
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
              key a (cond.elim .inl (cell_byte_of_exists (invCtx := c.invCtx) inv))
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

/-- Context for converting represented result words into `ResultSlots`. This is data. -/
private structure ResultSlotsCtx (width : Width) where
  /-- call signature -/
  sig : Sig
  /-- Flat state holding the destination slots -/
  fst : Flat.State width.bits
  /-- destination slots written by the call -/
  dsts : List Nat
  /-- represented result words -/
  outs : List (Word width.bits)
  /-- result word count -/
  count : Nat
  /-- result byte size -/
  size : Nat
  /-- Core result value -/
  val : Val
  /-- call input words -/
  words : List Nat
  /-- Flat memory after the call -/
  mem : Memory
  /-- encoded bytes of `val` -/
  bytes : List UInt8

/-- Hypotheses for the 64-bit, 32-bit-scalar branch of `resultSlots_of`. This is proof-only
evidence. -/
private structure ResultSlots32In (c : ResultSlotsCtx .w64) (k : Nat) : Prop where
  /-- the result occupies a single word -/
  countEq : c.count = 1
  /-- the result type is a 32-bit scalar -/
  is32 : c.sig.result = .scalar .i32 ∨ c.sig.result = .scalar .u32
  /-- output words match `resultWordsFor` -/
  rep : c.outs.map (·.toNat) = resultWordsFor .w64 c.sig.result c.bytes c.count
  /-- encoded bytes have the result type's size -/
  blen : c.bytes.length = c.sig.result.size .w64
  /-- slot index is within `c.outs` -/
  lt : k < c.outs.length

/-- 32-bit scalar branch of `resultSlots_of` on a 64-bit target. -/
private theorem resultSlots_of_w64_32 {c : ResultSlotsCtx .w64} {k : Nat}
    (inp : ResultSlots32In c k) :
    (c.outs[k]'inp.lt).toNat %
        2 ^ (8 * min Width.w64.bytes (c.sig.result.size .w64 - Width.w64.bytes * k)) =
      Layout.bytesToNat (Layout.window c.bytes (Width.w64.bytes * k) Width.w64.bytes) := by
  have sz4 : c.sig.result.size .w64 = 4 := by
    rcases inp.is32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
  have ltOne : c.outs.length = 1 := by
    have hLen := congrArg List.length inp.rep
    simp [resultWordsFor, inp.countEq, inp.is32, show Width.w64.bits = 64 from rfl] at hLen
    exact hLen
  have hLt := inp.lt
  have hk : k = 0 := by omega
  subst hk
  have lt32 : Layout.bytesToNat c.bytes < 2 ^ 32 := by
    simpa [inp.blen, sz4, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt c.bytes
  have w64bits : Width.w64.bits = 64 := rfl
  have wb8 : Width.w64.bytes = 8 := rfl
  have modEq :
    Scalar.word .w64 .i32 (Layout.bytesToNat c.bytes) % 2 ^ 32 = Layout.bytesToNat c.bytes := by
    simp only [Scalar.word, w64bits]
    split <;> omega
  have winEq : Layout.window c.bytes 0 8 = c.bytes := by
    simpa only [Layout.window, List.drop_zero] using
      List.take_of_length_le
        (by
          rw [inp.blen, sz4]
          omega)
  have hy := List.getElem?_eq_getElem inp.lt
  have hAt := congrArg (·[0]?) inp.rep
  rw [sz4, wb8]
  simp only [List.getElem?_map, hy, resultWordsFor, inp.is32, w64bits, inp.countEq, and_self,
    ↓reduceIte, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hAt
  simp only [Nat.mul_zero, winEq, hAt, show 2 ^ (8 * min 8 4) = 2 ^ 32 by decide, modEq]

/-- Result slots that agree with represented result words leave the result's bytes as
`ResultSlots` says. -/
private theorem resultSlots_of {width : Width} {c : ResultSlotsCtx width}
    (rep :
      resultRepresents width (.words c.count c.size) c.sig.result c.val c.words
          (c.outs.map (·.toNat)) c.mem =
        true)
    (enc : c.sig.result.encode width c.val = some c.bytes)
    (cut : CutTo width c.sig (c.dsts.map c.fst.frame.slots) c.outs) :
    ResultSlots c.fst c.dsts c.bytes := by
  intro k d hd
  simp only [resultRepresents, enc, beq_iff_eq] at rep
  have blen := (Layout.roundTrip width _ _ _ enc).1
  have hx : (c.dsts.map c.fst.frame.slots)[k]? = some (c.fst.frame.slots d) := by simp [hd]
  have lt : k < c.outs.length := by
    have hLt := (List.getElem?_eq_some_iff.1 hx).1
    rw [← cut.1]
    exact hLt
  have wb : width.bits / 8 = width.bytes := rfl
  rw [wb]
  have hy := List.getElem?_eq_getElem lt
  rw [blen, cut.2 k _ _ hx hy]
  have wlen :
    (Layout.window c.bytes (width.bytes * k) width.bytes).length =
      min width.bytes (c.sig.result.size width - width.bytes * k) := by
    simp [Layout.window, blen]
  have wlt := bytesToNat_lt (Layout.window c.bytes (width.bytes * k) width.bytes)
  rw [wlen,
    show
      (256 : Nat) ^ min width.bytes (c.sig.result.size width - width.bytes * k) =
        2 ^ (8 * min width.bytes (c.sig.result.size width - width.bytes * k))
      by rw [Nat.pow_mul]] at wlt
  have hAt := congrArg (·[k]?) rep
  by_cases h32 :
    width.bits = 64 ∧ c.count = 1 ∧ (c.sig.result = .scalar .i32 ∨ c.sig.result = .scalar .u32)
  · obtain ⟨hw64bits, hCount, w32⟩ := h32
    have hw64 : width = .w64 := by
      cases width
      subst hw64bits
      rfl
    subst hw64
    exact resultSlots_of_w64_32 ⟨hCount, w32, rep, blen, lt⟩
  · simp only [List.getElem?_map, hy, resultWordsFor, h32, ↓reduceIte, resultWords,
      List.getElem?_range
          (show k < c.count by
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

/-- Query for unpacking `callStmtOf` on a system call. This is data. -/
private structure SyscallStmtQuery where
  /-- lowering scope -/
  scope : Scope
  /-- syscall number -/
  number : Nat
  /-- hidden pointer operands -/
  hidden : List Flat.Operand
  /-- argument operands -/
  words : List Flat.Operand
  /-- destination slots -/
  dsts : List Nat
  /-- allocator before `callStmtOf` -/
  before : Alloc
  /-- allocator after `callStmtOf` -/
  after : Alloc
  /-- lowered syscall statement -/
  stmt : Flat.Stmt

/-- Unpacked facts about a lowered system call statement. This is proof-only evidence. -/
private structure SyscallStmtOut (q : SyscallStmtQuery) : Prop where
  /-- syscall number fits in a machine word -/
  fits : q.number < 2 ^ q.scope.width.bits
  /-- at most one destination slot -/
  short : q.dsts.length ≤ 1
  /-- statement is `.syscall (.imm q.number :: q.words) (q.dsts.headD q.before.nextSlot)` -/
  stmtEq : q.stmt = .syscall (.imm q.number :: q.words) (q.dsts.headD q.before.nextSlot)

/-- The statement of a system call passes its number and the argument words and writes the one
result slot, or a fresh slot when the result has no word. -/
private theorem callStmtOf_syscall {q : SyscallStmtQuery}
    (h :
      callStmtOf q.scope (.syscall q.number) q.hidden q.words q.dsts q.before =
        .ok (q.stmt, q.after)) :
    SyscallStmtOut q := by
  simp only [callStmtOf] at h
  split at h
  · simp at h
  · cases hDsts : q.dsts with
    | nil =>
      rw [hDsts] at h
      obtain ⟨_, _, hBind⟩ := M.bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind.1
      obtain ⟨hEq, _⟩ := M.pure_ok.1 hBind.2
      exact ⟨by omega, by simp [hDsts], by simp [hDsts, hEq]⟩
    | cons d rest =>
      cases rest with
      | nil =>
        rw [hDsts] at h
        obtain ⟨hEq, _⟩ := M.pure_ok.1 h
        exact ⟨by omega, by simp [hDsts], by simp [hDsts, hEq]⟩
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

/-- Query for unpacking `lowerExp` on a call expression. This is data. -/
private structure UnpackCallQuery where
  /-- target machine width -/
  width : Width
  /-- lowered expression bundle -/
  low : Lowered
  /-- callee being invoked -/
  callee : Callee
  /-- call signature -/
  sig : Sig
  /-- argument atoms -/
  args : List Atom

/-- Lowering a `.call` expression unpacks into `LoweredCallParts`. -/
private theorem unpack_lowerCall {q : UnpackCallQuery} (scopeWidth : q.low.scope.width = q.width)
    (lowered :
      lowerExp q.low.scope (.call q.callee q.sig q.args) q.low.dest q.low.before =
        .ok (q.low.code, q.low.after)) :
    ∃ p : LoweredCallParts,
      LoweredCallOk q.width q.low.scope q.low.dest q.low.before q.low.after q.low.code q.callee
        q.sig q.args p := by
  rw [lowerExp_call] at lowered
  obtain ⟨callCode, a₁, hCall⟩ := simBind_ok lowered
  obtain ⟨codeEq, hAfter₁⟩ := M.pure_ok.1 hCall.2
  have callOk := hCall.1
  unfold lowerCall at callOk
  rw [scopeWidth] at callOk
  cases convOk : Convention.ofSig q.width q.sig with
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
      argsWords q.low.scope (calleeIsC q.callee) conv.params q.args q.low.before =
        .ok ((argCode, words), aArgs) := by
      cases hCal : q.callee <;> simpa [hCal, calleeIsC] using hArgs.1
    exact
      ⟨⟨callCode, conv, argCode, words, aArgs, hidden, aHid, dsts, callStmt, aStmt, resultCode,
          aRes⟩,
        codeEq.symm, convOk, argsOk, hHid.1, dstsEq, stmtOk, hRes.1, callEq, hAfterEq.trans hAfter₁⟩

/-- Context for dispatching the call statement across syscalls, Millipede functions, and C
functions. This is data. -/
private structure CallDispatchCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowering scope -/
  scope : Scope
  /-- destination -/
  dest : Dest
  /-- callee -/
  callee : Callee
  /-- call signature -/
  sig : Sig
  /-- argument atoms -/
  args : List Atom
  /-- evaluated argument values -/
  vals : List Val
  /-- unpacked call lowering parts -/
  parts : LoweredCallParts
  /-- Flat state right before the call statement -/
  fstPre : Flat.State width.bits

/-- Witness that the call statement writes distinct fresh slots `wdsts` and answers Core's call.
This is proof-only evidence. -/
private structure CallDispatchOut {width : Width} (c : CallDispatchCtx width) (wdsts : List Nat) :
    Prop where
  /-- written destination slots are distinct -/
  nodup : wdsts.Nodup
  /-- written destination slots are fresh above `c.parts.allocHid` -/
  fresh : ∀ d ∈ wdsts, c.parts.allocHid.nextSlot ≤ d
  /-- taking `conv.resultWords` recovers `c.parts.dsts` -/
  takeEq : wdsts.take c.parts.conv.resultWords = c.parts.dsts
  /-- statement answers any Core call -/
  answers :
    ∀ passed r,
      CallInput c.run c.sig c.parts.conv passed
          ((c.parts.hidden.words.map fun op => (op.eval c.fstPre.frame).toNat) ++
            c.parts.words.map fun op => (op.eval c.fstPre.frame).toNat)
          c.fstPre.mem →
        c.run.core.call c.callee c.sig passed c.fstPre.world = some r →
        StmtAnswers c.run c.sig c.parts.conv passed
          ((c.parts.hidden.words.map fun op => (op.eval c.fstPre.frame).toNat) ++
            c.parts.words.map fun op => (op.eval c.fstPre.frame).toNat)
          c.parts.callStmt wdsts c.fstPre r

/-- Hypotheses for `call_dispatch_answers`. This is proof-only evidence. -/
private structure CallDispatchIn {width : Width} (c : CallDispatchCtx width) : Prop where
  /-- callee meanings hold -/
  callees : Callees c.run (.call c.callee c.sig c.args)
  /-- scope width matches `width` -/
  scopeWidth : c.scope.width = width
  /-- Core width matches `width` -/
  coreWidth : c.run.core.width = width
  /-- calling convention matches `c.sig` -/
  convOk : Convention.ofSig width c.sig = .ok c.parts.conv
  /-- destination slots match the contiguous range -/
  dstsEq : c.parts.dsts = (List.range c.parts.conv.resultWords).map (c.parts.allocHid.nextSlot + ·)
  /-- `callStmtOf` lowered `c.parts.callStmt` -/
  stmtOk :
    callStmtOf c.scope c.callee c.parts.hidden.words c.parts.words c.parts.dsts
        { c.parts.allocHid with nextSlot := c.parts.allocHid.nextSlot + c.parts.conv.resultWords } =
      .ok (c.parts.callStmt, c.parts.allocStmt)
  /-- hidden buffer post-setup facts -/
  hiddenAfter :
    HiddenAfter c.run c.scope c.sig c.parts.allocArgs c.parts.allocHid c.fstPre c.parts.conv.result
      c.dest c.parts.hidden
  /-- argument words satisfy `ArgsHold` at `c.fstPre` -/
  holdsPre :
    ArgsHold width (homeIn c.run c.scope) (calleeIsC c.callee) c.parts.conv.params c.sig.params
      c.vals (c.parts.words.map fun op => (op.eval c.fstPre.frame).toNat)

/-- Syscall result conventions never use a hidden return buffer. -/
private theorem syscall_no_hidden {width : Width} {c : CallDispatchCtx width}
    (resOut : SyscallResultOut width c.sig c.parts.conv)
    (hHiddenAfter :
      HiddenAfter c.run c.scope c.sig c.parts.allocArgs c.parts.allocHid c.fstPre
        c.parts.conv.result c.dest c.parts.hidden) :
    c.parts.hidden.words = [] := by
  rcases resOut.shape with ⟨h, -⟩ | ⟨_, sr⟩
  · rw [h] at hHiddenAfter
    rw [hHiddenAfter.1]
  · rw [sr.resEq] at hHiddenAfter
    rw [hHiddenAfter.1]

/-- A lowered system-call statement writes fresh slots and answers Core's syscall. -/
private theorem call_dispatch_syscall {width : Width} {c : CallDispatchCtx width} {number : Nat}
    (inp : CallDispatchIn c) (hCal : c.callee = .syscall number) :
    ∃ wdsts : List Nat, CallDispatchOut c wdsts := by
  have stmtOk := inp.stmtOk
  have callees := inp.callees
  have holdsPre := inp.holdsPre
  rw [hCal] at stmtOk callees holdsPre
  have sysOut :=
    callStmtOf_syscall (q :=
      ⟨c.scope, number, c.parts.hidden.words, c.parts.words, c.parts.dsts,
        { c.parts.allocHid with nextSlot := c.parts.allocHid.nextSlot + c.parts.conv.resultWords },
        c.parts.allocStmt, c.parts.callStmt⟩)
      stmtOk
  have hShort : c.parts.conv.resultWords ≤ 1 := by
    have hLen := sysOut.short
    simpa [inp.dstsEq] using hLen
  have ⟨first, take⟩ :
    c.parts.dsts.head?.getD (c.parts.allocHid.nextSlot + c.parts.conv.resultWords) =
        c.parts.allocHid.nextSlot ∧
      [c.parts.allocHid.nextSlot].take c.parts.conv.resultWords = c.parts.dsts :=
    by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hShort with h | h <;> simp [inp.dstsEq, h]
  refine ⟨[c.parts.allocHid.nextSlot], by simp, by simp, take, fun passed r input core => ?_⟩
  rw [hCal] at core
  have resOut :=
    syscall_result (q := ⟨c.parts.conv, c.run.core, number, c.sig, passed, c.fstPre.world, r⟩)
      hShort core inp.convOk
  have noHidden := syscall_no_hidden resOut inp.hiddenAfter
  simp only [noHidden, List.map_nil, List.nil_append] at input ⊢
  have fitsN : number < 2 ^ width.bits := by
    have hFits := sysOut.fits
    rwa [inp.scopeWidth] at hFits
  obtain ⟨raw, out, perfOut⟩ :=
    syscall_perform (c :=
      ⟨c.run, number, c.sig, c.args, c.parts.conv, passed,
        c.parts.words.map fun op => (op.eval c.fstPre.frame).toNat, c.fstPre.mem, c.fstPre.world,
        r⟩)
      callees ⟨input, ⟨_, _, holdsPre⟩, core, fitsN, inp.coreWidth, hShort⟩
  have perform :
    c.run.flat.syscalls.perform c.run.flat.oracle c.fstPre.world c.fstPre.mem
        (BitVec.ofNat width.bits number :: c.parts.words.map (Flat.Operand.eval c.fstPre.frame)) =
      some raw := by
    simpa [Function.comp_def] using perfOut.performed
  have hStmtEq :
    c.parts.callStmt =
      .syscall (.imm number :: c.parts.words)
        (c.parts.dsts.headD (c.parts.allocHid.nextSlot + c.parts.conv.resultWords)) :=
    sysOut.stmtEq
  refine ⟨raw, out, ?_, by simp [perfOut.resultsLen], perfOut.answers⟩
  rw [hStmtEq]
  exact
    ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, perform, first, perfOut.resultsLen]⟩

/-- The lowered call statement answers Core's call for syscalls, Millipede functions, and extern C
functions. -/
private theorem call_dispatch_answers {width : Width} {c : CallDispatchCtx width}
    (inp : CallDispatchIn c) : ∃ wdsts : List Nat, CallDispatchOut c wdsts := by
  have opsBV :
    ∀ ops : List Flat.Operand,
      (ops.map fun op => (op.eval c.fstPre.frame).toNat).map (BitVec.ofNat width.bits) =
        ops.map (·.eval c.fstPre.frame) :=
    fun ops => by simp
  cases hCal : c.callee with
  | syscall number => exact call_dispatch_syscall inp hCal
  | fn sym
  | externC sym =>
    have stmtOk := inp.stmtOk
    have callees := inp.callees
    rw [hCal] at stmtOk
    obtain ⟨hStmtEq, -⟩ := M.pure_ok.1 stmtOk
    refine
      ⟨c.parts.dsts, by
        rw [inp.dstsEq]
        exact
          List.Pairwise.map (fun x => c.parts.allocHid.nextSlot + x)
            (fun _ _ h e => h (Nat.add_left_cancel e)) List.nodup_range,
        fun d h => by
        rw [inp.dstsEq] at h
        simp at h
        omega, List.take_of_length_le (by simp [inp.dstsEq]), fun passed r input core => ?_⟩
    obtain ⟨raw, out, outOk⟩ :=
      callee_outcome (c :=
        ⟨c.run, c.callee, c.sig, c.args, sym, c.parts.conv, passed, c.fstPre.world, r,
          (c.parts.hidden.words.map fun op => (op.eval c.fstPre.frame).toNat) ++
            c.parts.words.map fun op => (op.eval c.fstPre.frame).toNat,
          c.fstPre.mem⟩)
        callees (by simp [hCal]) input core
    have len : raw.results.length = c.parts.dsts.length := by
      rw [outOk.resultsLen, inp.dstsEq]
      simp
    have env := outOk.envEq
    simp only [List.map_append, opsBV] at env
    refine ⟨raw, out, ?_, len, outOk.answers⟩
    rw [← hStmtEq]
    exact ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, env, len]⟩

/-- Context for storing a call's result into `dest` after the call statement finishes. This is
data. -/
private structure CallResultStoreCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowering scope -/
  scope : Scope
  /-- call destination -/
  dest : Dest
  /-- call signature -/
  sig : Sig
  /-- unpacked call lowering parts -/
  parts : LoweredCallParts
  /-- Core state after write-back -/
  stAfter : State
  /-- Core call result -/
  result : CallResult
  /-- Core step count after the call -/
  steps : Nat
  /-- Flat state before the call statement -/
  fstPre : Flat.State width.bits
  /-- Flat state right after the call statement -/
  fstPost : Flat.State width.bits
  /-- destination slots written by the call statement -/
  wdsts : List Nat
  /-- represented result words -/
  outs : List (Word width.bits)

/-- Postcondition of storing a call's result into `dest`. This is proof-only evidence. -/
private structure CallResultStoreOut {width : Width} (c : CallResultStoreCtx width)
    (fstFinal : Flat.State width.bits) (charged : Nat) : Prop where
  /-- work charged stays within `c.parts.allocRes.work` -/
  workLe : charged ≤ c.parts.allocRes.work
  /-- result extraction code reaches `fstFinal` with `charged` extra cost -/
  reach :
    Reaches c.run.flat
      (seqs [maskOf width c.sig.result c.parts.dsts, c.parts.resultCode, c.parts.hidden.copyOut])
      c.fstPost { fstFinal with cost := fstFinal.cost + charged }
  /-- destination holds the result value -/
  stored :
    Stored (homeIn c.run c.scope) c.parts.allocArgs c.sig.result c.result.result c.fstPost fstFinal
      c.dest
  /-- result value encodes to bytes -/
  enc : ∃ bytes, c.sig.result.encode width c.result.result = some bytes

/-- Hypotheses for storing a call's result. This is proof-only evidence. -/
private structure CallResultStoreIn {width : Width} (c : CallResultStoreCtx width) : Prop where
  /-- scope width matches `width` -/
  scopeWidth : c.scope.width = width
  /-- destination is ready to receive `c.sig.result` -/
  ready :
    StoreReady c.run c.scope c.parts.allocArgs
      { c.stAfter with
        world := c.result.world, steps := c.steps }
      c.fstPost c.sig.result c.dest
  /-- result class matches `c.sig.result` -/
  clsOk : ResultClass.ofTy width c.sig.result = .ok c.parts.conv.result
  /-- destination slots match the contiguous range -/
  dstsEq : c.parts.dsts = (List.range c.parts.conv.resultWords).map (c.parts.allocHid.nextSlot + ·)
  /-- `resultCodeOf` lowered `c.parts.resultCode` -/
  resOk :
    resultCodeOf width c.sig.result c.parts.conv.result c.parts.dsts c.parts.hidden.dest
        c.parts.allocStmt =
      .ok (c.parts.resultCode, c.parts.allocRes)
  /-- hidden buffer post-setup facts -/
  hiddenAfter :
    HiddenAfter c.run c.scope c.sig c.parts.allocArgs c.parts.allocHid c.fstPre c.parts.conv.result
      c.dest c.parts.hidden
  /-- call statement kept slots outside `c.wdsts` -/
  slotsKept : ∀ n, n ∉ c.wdsts → c.fstPost.frame.slots n = c.fstPre.frame.slots n
  /-- written slots are fresh above `c.parts.allocHid` -/
  wdstsFresh : ∀ d ∈ c.wdsts, c.parts.allocHid.nextSlot ≤ d
  /-- allocator grows across `callStmtOf` -/
  growsStmt :
    Alloc.Grows
      { c.parts.allocHid with nextSlot := c.parts.allocHid.nextSlot + c.parts.conv.resultWords }
      c.parts.allocStmt
  /-- allocator grows across `callStmtOf` and `resultCodeOf` -/
  growsRes :
    Alloc.Grows
      { c.parts.allocHid with nextSlot := c.parts.allocHid.nextSlot + c.parts.conv.resultWords }
      c.parts.allocRes
  /-- `c.outs` represents `c.result.result` -/
  resRep :
    resultRepresents width c.parts.conv.result c.sig.result c.result.result
        ((c.parts.hidden.words.map fun op => (op.eval c.fstPre.frame).toNat) ++
          c.parts.words.map fun op => (op.eval c.fstPre.frame).toNat)
        (c.outs.map (·.toNat)) c.fstPost.mem =
      true
  /-- hidden buffer allocation stays within `c.run.dataBytes` -/
  hidDataFits : c.parts.allocHid.dataTop ≤ c.run.dataBytes
  /-- destination slots cut to `c.outs` -/
  cut : CutTo width c.sig (c.parts.dsts.map c.fstPost.frame.slots) c.outs

/-- Context for copying a hidden call result into its destination. This is data. -/
private structure HiddenCopyCtx (width : Width) where
  /-- result store context -/
  store : CallResultStoreCtx width
  /-- hidden buffer byte length -/
  bytes : Nat
  /-- hidden buffer location -/
  loc : HiddenBufLoc
  /-- encoded bytes of the result -/
  encoded : List UInt8

/-- Hypotheses for `call_store_hidden_copy`. This is proof-only evidence. -/
private structure HiddenCopyIn {width : Width} (h : HiddenCopyCtx width) : Prop where
  /-- result store hypotheses -/
  storeIn : CallResultStoreIn h.store
  /-- hidden buffer properties -/
  bufInfo :
    HiddenBufInfo h.store.run h.store.scope h.store.sig h.store.parts.allocArgs
      h.store.parts.allocHid h.store.fstPre h.bytes h.store.dest h.store.parts.hidden h.loc
  /-- result type holds no reference -/
  noRef : Lower.Ty.holdsRef h.store.sig.result = false
  /-- result type exceeds two machine words -/
  big : 2 * width.bytes < h.store.sig.result.size width
  /-- result value encodes to `h.encoded` -/
  enc : h.store.sig.result.encode width h.store.result.result = some h.encoded
  /-- hidden buffer memory holds `h.encoded` -/
  readMem :
    h.store.fstPost.mem.readBytes (h.store.run.dataAddr + h.loc.off) h.encoded.length = h.encoded

/-- Outcome of copying a hidden call result into its destination. This is proof-only evidence. -/
private structure HiddenCopyOut {width : Width} (c : CallResultStoreCtx width)
    (fstFinal : Flat.State width.bits) (charged : Nat) : Prop where
  /-- work charged stays within `c.parts.allocHid.work` -/
  workLe : charged ≤ c.parts.allocHid.work
  /-- copy-out statement reaches `fstFinal` with `charged` extra cost -/
  reach :
    Reaches c.run.flat c.parts.hidden.copyOut c.fstPost
      { fstFinal with cost := fstFinal.cost + charged }
  /-- destination holds the result value -/
  stored :
    Stored (homeIn c.run c.scope) c.parts.allocArgs c.sig.result c.result.result c.fstPost fstFinal
      c.dest

/-- A type requiring a hidden return buffer cannot fit in a wide register pair destination. -/
private theorem hidden_copy_pair_impossible {width : Width} {h : HiddenCopyCtx width} {sa : Nat}
    (inp : HiddenCopyIn h) (hDest : h.store.dest = .pair sa) : False := by
  have fits := inp.storeIn.ready.dest.fits
  rw [hDest] at fits
  have wide := destFits_pair fits inp.noRef
  have hBig := inp.big
  cases hty : h.store.sig.result with
  | scalar s =>
    simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at wide hBig
    cases s <;> simp [Scalar.bytes] at wide hBig
    all_goals
      cases width.valid with
      | inl hv => simp [Width.bytes, hv] at hBig
      | inr hv => simp [Width.bytes, hv] at hBig
  | _ => simp [hty, Lower.Ty.isWide] at wide

/-- The hidden return buffer is disjoint from any memory destination of the call. -/
private theorem hidden_copy_mem_apart {width : Width} {h : HiddenCopyCtx width}
    (inp : HiddenCopyIn h)
    (t₀Same :
      h.store.fstPost.frame.slots h.loc.baseSlot = h.store.fstPre.frame.slots h.loc.baseSlot)
    (b p : Nat) (hd : h.store.dest = .mem b p) :
    (h.store.fstPost.frame.slots h.loc.baseSlot).toNat + 0 + h.store.sig.result.size width ≤
        (h.store.fstPost.frame.slots b).toNat + p ∨
      (h.store.fstPost.frame.slots b).toNat + p + h.store.sig.result.size width ≤
        (h.store.fstPost.frame.slots h.loc.baseSlot).toNat + 0 := by
  have hBig := inp.big
  have hSizeEq := inp.bufInfo.sizeEq
  have pos : 0 < h.store.sig.result.size width := by omega
  have hDestCell :
    destCell h.store.fstPost h.store.sig.result h.store.dest =
      some ⟨h.store.sig.result, .mem (effectiveAddr (h.store.fstPost.frame.slots b) p), true⟩ := by
    rw [hd]
    rfl
  obtain ⟨lo', hi', -⟩ := inp.storeIn.ready.dest.fresh.2 _ hDestCell _ rfl pos
  simp only [effectiveAddr_ofNat (inp.storeIn.ready.dest.noWrap b p hd pos) rfl] at lo' hi'
  have hOffGe := inp.bufInfo.offGe
  rw [t₀Same, inp.bufInfo.slotVal]
  omega

/-- Copying a call's hidden-buffer result into `h.store.dest` yields `HiddenCopyOut`. -/
private theorem call_store_hidden_copy {width : Width} {h : HiddenCopyCtx width}
    (inp : HiddenCopyIn h) : ∃ fstFinal charged, HiddenCopyOut h.store fstFinal charged := by
  have copyOk := inp.bufInfo.copyOk
  rw [inp.storeIn.scopeWidth] at copyOk
  have blen := (Layout.roundTrip width _ _ _ inp.enc).1
  have hCopySlots :=
    (grows_copy width h.store.sig.result (.mem h.loc.baseSlot 0) h.store.dest h.loc.mid
        h.store.parts.hidden.copyOut h.store.parts.allocHid copyOk).slots
  have hSlotLt := inp.bufInfo.slotLt
  have t₀Same :
    h.store.fstPost.frame.slots h.loc.baseSlot = h.store.fstPre.frame.slots h.loc.baseSlot :=
    inp.storeIn.slotsKept h.loc.baseSlot fun hMem => by
      have hF := inp.storeIn.wdstsFresh h.loc.baseSlot hMem
      omega
  have blockEnd := inp.storeIn.ready.inv.runOk.blockEnd
  have hOffFits : h.loc.off + h.bytes ≤ h.store.parts.allocHid.dataTop := inp.bufInfo.offFits
  have hSizeEq : h.store.sig.result.size width = h.bytes := inp.bufInfo.sizeEq
  have hHidTopFits : h.store.parts.allocHid.dataTop ≤ h.store.run.dataBytes :=
    inp.storeIn.hidDataFits
  have hSlotVal := inp.bufInfo.slotVal
  obtain ⟨readable, -⟩ :=
    frame_access inp.storeIn.ready.inv.regions (mem := h.store.fstPost.mem) (addr :=
      h.store.run.dataAddr + h.loc.off) (len := h.encoded.length) (by omega) (by omega)
  have hEncIn :
    Ty.encodeIn width (homeIn h.store.run h.store.scope) h.store.sig.result h.store.result.result =
      some h.encoded := by
    rw [Ty.encodeIn_eq width _ _ inp.noRef]
    exact inp.enc
  obtain ⟨fstFinal, charged, cOut⟩ :=
    copy_stored_view
      ⟨h.store.run.flat, homeIn h.store.run h.store.scope, h.loc.mid, h.store.parts.allocHid,
        h.store.sig.result, h.store.result.result, .mem h.loc.baseSlot 0, h.store.dest,
        h.store.parts.hidden.copyOut, h.store.fstPost⟩
      (pre := h.store.parts.allocArgs)
      { grows := inp.bufInfo.midGe
        holds :=
          ⟨h.encoded, hEncIn, fun _ => by
            rw [t₀Same, hSlotVal]
            omega, by
            rw [t₀Same, hSlotVal]
            exact readable, by
            rw [t₀Same, hSlotVal]
            exact inp.readMem⟩
        srcBelow := by simp [srcSlots, hSlotLt],
        destBelow := fun n hMem =>
          Nat.lt_of_lt_of_le (inp.storeIn.ready.dest.reads n hMem) inp.bufInfo.midGe
        fits := inp.storeIn.ready.dest.fits,
        room := fun b p hEq pos => by
          dsimp only at hEq pos ⊢
          have r := inp.storeIn.ready
          rw [hEq] at r
          exact DestOk.room r pos
        pairApart := ⟨nofun, nofun, fun a b c d h₂ _ => (hidden_copy_pair_impossible inp h₂).elim⟩
        memApart := fun a o b p hs hd => by
          dsimp only at hs hd
          cases hs
          exact (hidden_copy_mem_apart inp t₀Same b p hd).imp_right Or.inl }
      copyOk
  have costLe := cOut.workLe
  dsimp only at costLe
  exact ⟨fstFinal, charged, by omega, cOut.reach, cOut.stored⟩

/-- A call result returned through a hidden buffer is stored in `c.dest`. -/
private theorem call_store_hidden {width : Width} {c : CallResultStoreCtx width} {bytes : Nat}
    (inp : CallResultStoreIn c) (hCls : c.parts.conv.result = .hidden bytes) :
    ∃ fstFinal charged, CallResultStoreOut c fstFinal charged := by
  have clsOk := inp.clsOk
  have resOk := inp.resOk
  have hiddenAfter := inp.hiddenAfter
  have resRep := inp.resRep
  rw [hCls] at clsOk resOk hiddenAfter resRep
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  obtain ⟨hdest, loc, hInfo⟩ := hiddenAfter
  have big : 2 * width.bytes < c.sig.result.size width := by
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, h⟩ <;>
      first
      | simp at h
      | exact h
  rw [hdest] at resOk
  obtain ⟨hResCode, -⟩ :=
    M.pure_ok.1
      (show resultCodeOf width c.sig.result (.hidden bytes) c.parts.dsts .none _ = _ from resOk)
  unfold resultRepresents at resRep
  simp only [hInfo.wordsEq, List.singleton_append] at resRep
  split at resRep
  case h_2 => simp at resRep
  next bs addr rest enc eq =>
    obtain ⟨rfl, -⟩ := List.cons.inj eq
    simp only [Bool.and_eq_true, beq_iff_eq] at resRep
    obtain ⟨fst₄, charged, copyOut⟩ :=
      call_store_hidden_copy (h := ⟨c, bytes, loc, bs⟩) ⟨inp, hInfo, noRef, big, enc, resRep.2⟩
    have hWork := inp.growsRes.work
    have hCopyWork : charged ≤ c.parts.allocHid.work := copyOut.workLe
    have maskSkip : maskOf width c.sig.result c.parts.dsts = .skip := by
      rw [inp.dstsEq]
      simp only [Convention.resultWords, hCls, ResultClass.wordCount, List.range_one, List.map]
      cases hty : c.sig.result <;> try rfl
      have hLe8 := (Scalar.bytes_le width ‹_›).2.2
      simp [hty, Ty.size, Ty.shape] at big
      cases width.valid with
      | inl h =>
        simp [Width.bytes, h] at big
        omega
      | inr h =>
        simp [Width.bytes, h] at big
        omega
    refine ⟨fst₄, charged, ?_, ?_, copyOut.stored, bs, enc⟩
    · simp at hWork
      omega
    · rw [maskSkip, ← hResCode]
      exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons copyOut.reach)

/-- A zero-sized `Unit` call result with class `.none` is stored in `c.dest`. -/
private theorem call_store_none {width : Width} {c : CallResultStoreCtx width}
    (inp : CallResultStoreIn c) (hCls : c.parts.conv.result = .none) :
    ∃ fstFinal charged, CallResultStoreOut c fstFinal charged := by
  have clsOk := inp.clsOk
  have resOk := inp.resOk
  have hiddenAfter := inp.hiddenAfter
  have resRep := inp.resRep
  rw [hCls] at clsOk resOk hiddenAfter resRep
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  obtain ⟨hHidEq, _⟩ := hiddenAfter
  have hCopyOut : c.parts.hidden.copyOut = .skip := by rw [hHidEq]
  have hHidDest : c.parts.hidden.dest = c.dest := by rw [hHidEq]
  simp only [resultRepresents, Bool.and_eq_true, beq_iff_eq] at resRep
  have empty : c.parts.dsts = [] := by
    simp [inp.dstsEq, Convention.resultWords, hCls, ResultClass.wordCount]
  rw [empty, hHidDest] at resOk
  obtain ⟨hResCode, -⟩ :=
    M.pure_ok.1 (show resultCodeOf width c.sig.result .none [] c.dest _ = _ from resOk)
  refine ⟨c.fstPost, 0, Nat.zero_le _, ?_, ?_, [], resRep.2⟩
  · rw [empty, show maskOf width c.sig.result [] = .skip by cases c.sig.result <;> rfl, ← hResCode,
      hCopyOut]
    exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons (Reaches.skip _))
  · have fits := inp.ready.dest.fits
    rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
    cases hd : c.dest <;> rw [hd] at fits
    · exact OnlyFresh.refl _ _
    · obtain ⟨s, hs⟩ := destFits_slot fits noRef
      rw [hs] at zero
      cases s <;> simp [Ty.size, Ty.shape, Scalar.bytes] at zero
      cases width.valid with
      | inl h => simp [Width.bytes, h] at zero
      | inr h => simp [Width.bytes, h] at zero
    · have wide := destFits_pair fits noRef
      cases hty : c.sig.result with
      | scalar s =>
        simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at wide zero
        cases s <;> simp [Scalar.bytes] at wide zero
      | _ => simp [hty, Lower.Ty.isWide] at wide
    · simp only [destFits] at fits
      cases hty : c.sig.result with
      | scalar s =>
        simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at fits zero
        cases s <;> simp [Scalar.bytes] at fits zero
      | _ => simp [hty, Lower.Ty.isWide] at fits
    · exact
        ⟨[], by
          rw [Ty.encodeIn_eq width _ _ noRef]
          exact resRep.2, by simpa [writeBytes_nil] using OnlyFresh.refl _ c.fstPost⟩

/-- A call's result is stored into `c.dest` across all result classes. -/
private theorem call_store_result {width : Width} {c : CallResultStoreCtx width}
    (inp : CallResultStoreIn c) : ∃ fstFinal charged, CallResultStoreOut c fstFinal charged := by
  cases hc : c.parts.conv.result with
  | hidden bytes => exact call_store_hidden inp hc
  | none => exact call_store_none inp hc
  | words n size =>
    have clsOk := inp.clsOk
    have resOk := inp.resOk
    have hiddenAfter := inp.hiddenAfter
    have resRep := inp.resRep
    rw [hc] at clsOk resOk hiddenAfter resRep
    simp only [HiddenAfter] at hiddenAfter
    obtain ⟨hHidEq, hHidAlloc⟩ := hiddenAfter
    have hCopyOut : c.parts.hidden.copyOut = .skip := by rw [hHidEq]
    have hHidDest : c.parts.hidden.dest = c.dest := by rw [hHidEq]
    rw [hHidDest] at resOk
    simp only [resultRepresents] at resRep
    split at resRep
    case h_2 => simp at resRep
    next bytes enc =>
      have hGrowsSlots := inp.growsStmt.slots
      simp only [Convention.resultWords, hc, ResultClass.wordCount] at hGrowsSlots
      have hDstsRange : c.parts.dsts = (List.range n).map (c.parts.allocArgs.nextSlot + ·) := by
        rw [inp.dstsEq, hHidAlloc]
        simp [Convention.resultWords, hc, ResultClass.wordCount]
      have hMidSlots : c.parts.allocArgs.nextSlot + n ≤ c.parts.allocStmt.nextSlot := by
        rw [← hHidAlloc]
        exact hGrowsSlots
      have hResWords :
        resultRepresents width (.words n size) c.sig.result c.result.result []
            (c.outs.map (·.toNat)) c.fstPost.mem =
          true := by
        simpa [resultRepresents, enc] using resRep
      obtain ⟨fst₄, reach, stored⟩ :=
        resultCode_stored
          ⟨⟨c.run, c.scope, c.parts.allocArgs,
              { c.stAfter with
                world := c.result.world, steps := c.steps },
              c.fstPost⟩,
            c.parts.allocStmt, c.parts.allocRes, c.sig.result, c.result.result, c.dest, n, size,
            bytes, c.parts.dsts, c.parts.resultCode⟩
          ⟨inp.ready, clsOk, enc,
            resultSlots_of (c :=
              ⟨c.sig, c.fstPost, c.parts.dsts, c.outs, n, size, c.result.result, [], c.fstPost.mem,
                bytes⟩)
              hResWords enc inp.cut,
            hDstsRange, hMidSlots, resOk⟩
      refine ⟨fst₄, 0, Nat.zero_le _, ?_, stored, bytes, enc⟩
      rw [hCopyOut]
      exact Reaches.seqs_append (xs := [_, _]) (ys := [.skip]) reach (Reaches.skip _)

/-- Query for unpacking `Exp.eval` on a `.call` expression. This is data. -/
private structure CallEvalQuery (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- callee being invoked -/
  callee : Callee
  /-- call signature -/
  sig : Sig
  /-- argument atoms -/
  args : List Atom
  /-- Core state before the call -/
  st : State
  /-- Core outcome -/
  out : Outcome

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
private structure CallEvalOk {width : Width} (q : CallEvalQuery width) (d : CallEvalData) :
    Prop where
  /-- argument atoms evaluate to `d.vals` -/
  valsEq : q.args.mapM (Atom.eval width q.st.cells) = some d.vals
  /-- `passArgs` produces `d.passed` -/
  passEq : q.st.passArgs q.sig.params d.vals = some d.passed
  /-- Core callee returns `d.result` -/
  callEq : q.run.core.call q.callee q.sig d.passed q.st.world = some d.result
  /-- `writeBack` produces `d.stAfter` -/
  backEq : q.st.writeBack q.sig.params d.vals d.result.finals = some d.stAfter
  /-- overall Core outcome matches `d.result` and `d.stAfter` -/
  outEq :
    q.out =
      { signal := .normal d.result.result,
        state :=
          { d.stAfter with
            world := d.result.world, steps := q.st.steps + 1 } }

/-- Evaluation of a `.call` expression unpacks into `CallEvalData`. -/
private theorem call_eval_unpack {width : Width} {q : CallEvalQuery width}
    (coreWidth : q.run.core.width = width)
    (eval : Exp.eval q.run.core (.call q.callee q.sig q.args) q.st = some q.out) :
    ∃ d : CallEvalData, CallEvalOk q d := by
  simp only [Exp.eval, coreWidth] at eval
  cases hvals : List.mapM (Atom.eval width q.st.cells) q.args <;> simp only [hvals] at eval
  · cases eval
  rename_i vals
  cases hpass : q.st.passArgs q.sig.params vals <;> simp only [hpass] at eval
  · cases eval
  rename_i passed
  cases hr : q.run.core.call q.callee q.sig passed q.st.world <;> simp only [hr] at eval
  · cases eval
  rename_i r
  obtain ⟨st', hback, hOutEq⟩ := Option.map_eq_some_iff.1 eval
  exact ⟨⟨vals, passed, r, st'⟩, hvals, hpass, hr, hback, hOutEq.symm⟩

/-- Query for proving a hidden result span lies in fresh data-block storage. This is data. -/
private structure HiddenFreshQuery (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowering scope -/
  scope : Scope
  /-- call signature -/
  sig : Sig
  /-- unpacked lowering parts -/
  parts : LoweredCallParts
  /-- call destination -/
  dest : Dest
  /-- Flat state after hidden setup -/
  fstHid : Flat.State width.bits

/-- Any hidden result span from `HiddenAfter` lies in the fresh data block above
`allocArgs.dataTop`. -/
private theorem call_hidden_fresh {width : Width} {q : HiddenFreshQuery width}
    (hAfter :
      HiddenAfter q.run q.scope q.sig q.parts.allocArgs q.parts.allocHid q.fstHid
        q.parts.conv.result q.dest q.parts.hidden)
    (hTopFit : q.parts.allocHid.dataTop ≤ q.run.dataBytes) :
    ∀
      S ∈
        (hiddenSpan q.parts.conv
            ((q.parts.hidden.words.map fun op => (op.eval q.fstHid.frame).toNat) ++
              q.parts.words.map fun op => (op.eval q.fstHid.frame).toNat)).toList,
      ∀ a,
        S.contains a = true →
          q.run.dataAddr + q.parts.allocArgs.dataTop ≤ a ∧
            a < q.run.dataAddr + q.run.dataBytes := by
  intro S mem a h
  obtain ⟨hLoc, hsOut⟩ := hiddenSpan_mem mem
  simp only [HiddenAfter, hsOut.resEq] at hAfter
  obtain ⟨-, bLoc, hInfo⟩ := hAfter
  have hW := hsOut.wordsEq
  rw [hInfo.wordsEq] at hW
  have hAddr : hLoc.addr = q.run.dataAddr + bLoc.off := (List.cons.inj hW).1.symm
  rw [hsOut.spanEq, hAddr] at h
  have hOffGe := hInfo.offGe
  have hOffFits := hInfo.offFits
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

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
  evalOk : CallEvalOk ⟨m.base.run, m.callee, m.sig, m.args, m.base.state, m.out⟩ m.evalData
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
    HiddenReadyOut
      ⟨⟨m.base.run, m.base.low.scope, m.parts.allocArgs, m.base.state.tick, m.fstArgs⟩,
        m.parts.allocHid, m.sig, m.parts.conv.result, m.base.low.dest, m.parts.hidden⟩
      m.fstHid
  /-- call dispatch output -/
  dispOut :
    CallDispatchOut
      ⟨m.base.run, m.base.low.scope, m.base.low.dest, m.callee, m.sig, m.args, m.evalData.vals,
        m.parts, m.fstHid⟩
      m.wdsts
  /-- argument words hold in `m.fstHid` -/
  holdsPre :
    ArgsHold width (homeIn m.base.run m.base.low.scope) (calleeIsC m.callee) m.parts.conv.params
      m.sig.params m.evalData.vals (m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat)
  /-- `m.parts.allocHid.dataMax` fits in `m.base.run.dataBytes` -/
  hidMaxFits : m.parts.allocHid.dataMax ≤ m.base.run.dataBytes
  /-- `m.parts.allocHid.dataTop` fits in `m.base.run.dataBytes` -/
  hidTopFits : m.parts.allocHid.dataTop ≤ m.base.run.dataBytes

/-- Running the call statement from `CallSimMidIn` yields `CallStepOut` and `Keeps`. -/
private theorem call_sim_run_step {width : Width} {m : CallSimMid width} (inp : CallSimMidIn m) :
    ∃ fst₃,
      CallStepOut
          ⟨⟨m.base.run, m.base.low.scope, m.parts.allocArgs, m.base.state.tick, m.fstHid⟩,
            m.evalData.stAfter.tick, m.sig, m.parts.conv, m.evalData.vals, calleeIsC m.callee,
            m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat,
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
        m.evalData.stAfter.tick, m.sig, m.parts.conv, m.evalData.vals, calleeIsC m.callee,
        m.parts.hidden.words.map fun op => (op.eval m.fstHid.frame).toNat,
        m.parts.words.map fun op => (op.eval m.fstHid.frame).toNat, m.callee, m.evalData.result,
        m.parts.callStmt, m.wdsts, m.base.state.steps + 1⟩)
      ⟨⟨inp.hidOut.fresh.inv inv₁, show m.parts.allocArgs.dataMax ≤ m.base.run.dataBytes by omega,
          inp.partsOk.convOk, inp.holdsPre, inp.hidOut.hiddenWords,
          call_hidden_fresh (q :=
            ⟨m.base.run, m.base.low.scope, m.sig, m.parts, m.base.low.dest, m.fstHid⟩)
            inp.hidOut.hiddenAfter inp.hidTopFits,
          inp.apart⟩,
        ⟨⟨m.evalData.passed,
            (State.addSteps_passArgs (st := m.base.state) (d := 1) _ _).trans inp.evalOk.passEq,
            inp.evalOk.callEq⟩,
          (State.addSteps_writeBack (d := 1) m.base.state _ _ _).trans
            (by simp [inp.evalOk.backEq, State.tick, State.addSteps])⟩,
        ⟨inp.dispOut.nodup, fun d h =>
          show m.parts.allocArgs.nextSlot ≤ d
            by
            have hF := hDispFresh d h
            have hS := inp.growsHid.slots
            omega⟩,
        fun w h => by
        rw [← List.map_append] at h
        obtain ⟨op, -, rfl⟩ := List.mem_map.1 h
        exact (op.eval _).isLt, fun passed => inp.dispOut.answers passed m.evalData.result, rfl⟩
  have hStepSlots : ∀ n, n ∉ m.wdsts → fst₃.frame.slots n = m.fstHid.frame.slots n := stepOut.slots
  have hStepBytes := stepOut.bytes
  have hHidSlots :
    ∀ n, n < m.parts.allocArgs.nextSlot → m.fstHid.frame.slots n = m.fstArgs.frame.slots n :=
    inp.hidOut.fresh.slots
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
  obtain ⟨outs, resRep, cut⟩ := stepOut.outs
  rw [← List.map_take, inp.dispOut.takeEq] at cut
  obtain ⟨destOk₃, destKept⟩ := start.dest.keep keepsT inp.growsArgs
  have ready :
    StoreReady m.base.run m.base.low.scope m.parts.allocArgs
      { m.evalData.stAfter with
        world := m.evalData.result.world, steps := m.base.state.steps + 1 }
      fst₃ m.sig.result m.base.low.dest :=
    ⟨stepOut.inv, destOk₃, Nat.le_trans inp.growsHid.size inp.hidMaxFits⟩
  obtain ⟨fst₄, charged, resOut⟩ :=
    call_store_result (c :=
      ⟨m.base.run, m.base.low.scope, m.base.low.dest, m.sig, m.parts, m.evalData.stAfter,
        m.evalData.result, m.base.state.steps + 1, m.fstHid, fst₃, m.wdsts, outs⟩)
      ⟨inp.before.inv.scopeWidth, ready, inp.clsOk, inp.partsOk.dstsEq, inp.partsOk.resOk,
        inp.hidOut.hiddenAfter, stepOut.slots, inp.dispOut.fresh, inp.growsStmt, inp.growsRes,
        resRep, inp.hidTopFits, cut⟩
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
        (inp.hidOut.reach.seqs_cons (stepOut.reach.seqs_cons resOut.reach))
  have hOutEq :
    m.out =
      { signal := .normal m.evalData.result.result,
        state :=
          { m.evalData.stAfter with
            world := m.evalData.result.world, steps := m.base.state.steps + 1 } } :=
    inp.evalOk.outEq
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
  obtain ⟨p, pOk⟩ :=
    unpack_lowerCall (q := ⟨width, low, callee, sig, args⟩) scopeWidth before.lowered
  obtain ⟨ev, evOk⟩ :=
    call_eval_unpack (q := ⟨run, callee, sig, args, st, out⟩) before.inv.runOk.coreWidth eval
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
    hiddenOf_ready (c :=
      ⟨⟨run, low.scope, p.allocArgs, st.tick, fst₁⟩, p.allocHid, sig, p.conv.result, low.dest,
        p.hidden⟩)
      inv₁ clsOk pOk.hidOk (show p.allocHid.dataMax ≤ run.dataBytes by omega)
  have holdsPre :
    ArgsHold width (homeIn run low.scope) (calleeIsC callee) p.conv.params sig.params ev.vals
      (p.words.map fun op => (op.eval fst₂.frame).toNat) := by
    rw [hidOut.fresh.operands argsOut.below]
    exact argsOut.holds
  obtain ⟨wdsts, dispOut⟩ :=
    call_dispatch_answers (c := ⟨run, low.scope, low.dest, callee, sig, args, ev.vals, p, fst₂⟩)
      ⟨before.callees, scopeWidth, before.inv.runOk.coreWidth, pOk.convOk, pOk.dstsEq, pOk.stmtOk,
        hidOut.hiddenAfter, holdsPre⟩
  have hTopFit : p.allocHid.dataTop ≤ run.dataBytes := by
    have hFit := growsHid.fit (growsArgs.fit before.inv.allocated.top)
    omega
  exact
    call_sim_finish (m :=
      ⟨⟨run, low, chk, st, fst⟩, out, callee, sig, args, p, ev, fst₁, fst₂, wdsts⟩)
      ⟨before, tyEq, pOk, evOk, clsOk, sound.2, growsArgs, growsHid, growsStmt, growsRes, argsOut,
        hidOut, dispOut, holdsPre, show p.allocHid.dataMax ≤ run.dataBytes by omega, hTopFit⟩

end Millipede.Lower.Sim
