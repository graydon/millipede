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
    simp only [List.mapM_nil, M.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | x :: l, a, a', ds, h => by
    simp only [List.mapM_cons, M.bind_ok, freshSlot_ok, M.pure_ok] at h
    obtain ⟨d, a₁, ⟨rfl, rfl⟩, ds', a₂, rest, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := freshSlots_ok l rest
    exact
      ⟨by
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
          List.map_map];
        exact
          congrArg (_ :: ·)
            (List.map_congr_left fun _ _ => by
              simp; omega),
        by simp [Nat.add_assoc, Nat.add_comm 1]⟩

/-- Setting slots to a list of words changes only those slots. -/
private theorem setAll_slots {w : Nat} :
    ∀ (frame : Flat.Frame w) (ns : List Nat) (vs : List (Word w)) (k : Nat),
      k ∉ ns → (frame.setAll ns vs).slots k = frame.slots k
  | _, [], _, _, _ | _, _ :: _, [], _, _ => rfl
  | frame, n :: ns, v :: vs, k, h => by
    simp only [List.mem_cons, not_or] at h
    rw [Flat.Frame.setAll, setAll_slots _ ns vs k h.2]; simp [Frame.set_slots, h.1]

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

@[simp]
private theorem setAll_dataAddr' {w : Nat} :
    ∀ (frame : Flat.Frame w) (ns : List Nat) (vs : List (Word w)),
      (frame.setAll ns vs).dataAddr = frame.dataAddr
  | _, [], _ | _, _ :: _, [] => rfl
  | frame, n :: ns, v :: vs => by
    rw [Flat.Frame.setAll, setAll_dataAddr' _ ns vs]; rfl

/-- `Inv` holds after a call that keeps the slots allocated before and the regions, changes no
byte of a cell or outside the free stack, and makes the events those of the Core call. -/
public theorem Inv.afterCall {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {F G : Flat.State width.bits} (inv : Inv run scope alloc st F)
    (slots : ∀ n, n < alloc.nextSlot → G.frame.slots n = F.frame.slots n)
    (dataAddr : G.frame.dataAddr = F.frame.dataAddr) (regions : G.mem.regions = F.mem.regions)
    (bytes :
      ∀ a,
        (run.free a = false ∨
            ∃ c ∈ cellsOf run scope, ∃ s, c.span width = some s ∧ s.contains a = true) →
          G.mem.bytes a = F.mem.bytes a)
    {k : Nat} (steps : F.cost ≤ (run.work + 1) * k) (cost : G.cost = F.cost) :
    Inv run scope alloc
      { st with
        world := G.world, steps := k }
      G :=
  ({ inv with
          cost := steps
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
        Inv run scope alloc
          { st with
            world := G.world, steps := k }
          { F with
            mem := G.mem, world := G.world }).frame
    (fun n mem => slots n (mem.elim (inv.allocated.slots n · |>.1) (inv.allocated.hidden n))) rfl
    rfl dataAddr cost

/-! ## Reaching the callee -/

/-- A call of a Millipede function or a C function that the Core call answers gives back, through
`Callees` alone, an outcome of as many result words as the convention returns that answers the
call as Core does. -/
private theorem callee_outcome {width : Width} {run : Run width} {callee : Callee} {sig : Sig}
    {args : List Atom} (callees : Callees run (.call callee sig args)) {sym : String}
    (hsym : callee = .fn sym ∨ callee = .externC sym) {conv : Convention} {passed : List Val}
    {world : World} {r : CallResult} {words : List Nat} {mem : Memory}
    (input : CallInput run sig conv passed words mem)
    (core : run.core.call callee sig passed world = some r) :
    ∃ raw out,
      run.flat.env sym world (words.map (BitVec.ofNat width.bits)) mem = some raw ∧
        raw.results.length = conv.resultWords ∧
        Answers run sig conv passed words mem r raw out := by
  obtain ⟨convOk, bounded, view, free⟩ := input
  have answers :
    ∀ {raw out : CallOutcome width.bits},
      Represents width (calleeFree run) sig conv words mem
          (callView width sig conv passed words mem).spans r out →
        raw.mem = out.mem →
        raw.world = out.world →
        CutTo width sig raw.results out.results →
        raw.results.length = conv.resultWords ∧ Answers run sig conv passed words mem r raw out :=
    @fun raw out rep same world cut =>
      have rawLen :=
        cut.1.trans ((List.length_map ..).symm.trans (resultRepresents_length rep.result))
      ⟨rawLen, rep, same, world, by
        simpa only [Convention.resultWords, List.take_of_length_le (Nat.le_of_eq rawLen)] using cut⟩
  rcases hsym with rfl | rfl
  · obtain ⟨out, env, rep⟩ :=
      callees.fns sym sig (by simp [callSites]) conv convOk passed world r words mem bounded view
        free core
    exact
      ⟨out, out, env,
        answers rep rfl rfl
          ⟨rfl, fun k x y hx hy => by
            rw [hx] at hy; cases hy; rfl⟩⟩
  · obtain ⟨out, ⟨raw, env, rfl⟩, rep⟩ :=
      callees.externs sym sig (by simp [externSites]) conv convOk passed world r words mem bounded
        view free core
    exact ⟨raw, _, env, answers rep rfl rfl (cutTo_cutResults sig raw.results)⟩

/-- The call statement `stmt` answers a call from `fst` as Core's call answers it with `r`: it
sets the slots `dsts` to the result words of an outcome that `Answers` relates to Core's, and
takes that outcome's memory and events. Proof-only evidence. -/
@[expose] public def StmtAnswers {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (stmt : Flat.Stmt) (dsts : List Nat)
    (fst : Flat.State width.bits) (r : CallResult) : Prop :=
  ∃ raw out,
    Reaches run.flat stmt fst
        { fst with
          frame := fst.frame.setAll dsts raw.results, mem := raw.mem, world := raw.world } ∧
      raw.results.length = dsts.length ∧ Answers run sig conv passed words fst.mem r raw out

/-! ## The hidden result buffer -/

/-- What the code of a call's hidden result pointer leaves for the code after the call: nothing
when the result does not go through one, and else a fresh buffer of the data block above the
term's storage, whose address its pointer word and a slot `t₀` hold, and the code that copies
the result from it to the destination, lowered from `mid`. Proof-only evidence. -/
private def HiddenAfter {width : Width} (run : Run width) (scope : Scope) (sig : Sig) (a₁ a₂ : Alloc)
    (fst : Flat.State width.bits) (cls : ResultClass) (dest : Dest) (hidden : Hidden) : Prop :=
  match cls with
  | .hidden bytes =>
    hidden.dest = .none ∧
      ∃ t₀ mid off,
        copy scope.width sig.result (.mem t₀ 0) dest mid = .ok (hidden.copyOut, a₂) ∧
          a₁.nextSlot ≤ t₀ ∧
          t₀ < mid.nextSlot ∧
          a₁.nextSlot ≤ mid.nextSlot ∧
          hidden.words.map (fun op => (op.eval fst.frame).toNat) = [run.dataAddr + off] ∧
          (fst.frame.slots t₀).toNat = run.dataAddr + off ∧
          a₁.dataTop ≤ off ∧ off + bytes ≤ a₂.dataTop ∧ sig.result.size width = bytes
  | _ => hidden = ⟨.skip, [], .skip, dest⟩ ∧ a₂ = a₁

/-- The code of a call's hidden result pointer changes only temporaries and leaves words that
`HiddenWords` accepts, a fresh buffer when the result goes through one. -/
private theorem hiddenOf_ready {width : Width} {run : Run width} {scope : Scope} {a₁ a₂ : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope a₁ st fst) {sig : Sig}
    {cls : ResultClass} {dest : Dest} {hidden : Hidden}
    (clsOk : ResultClass.ofTy width sig.result = .ok cls)
    (lowered : hiddenOf scope sig cls dest a₁ = .ok (hidden, a₂))
    (fits : a₂.dataMax ≤ run.dataBytes) :
    ∃ fst',
      Reaches run.flat hidden.code fst fst' ∧
        OnlyFresh a₁ fst fst' ∧
        HiddenWords run scope fst'.mem cls (hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
        HiddenAfter run scope sig a₁ a₂ fst' cls dest hidden := by
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk; have growsH := grows_hiddenOf _ _ _ _ _ _ _ lowered
  cases cls with
  | hidden bytes =>
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, big⟩ <;> simp at h
    subst h; simp only [hiddenOf, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨⟨c, d, src⟩, a₃, tempOk, ⟨b, o⟩, a₄, memOk, t, a₅, tOk, out, a₆, copyOk, ⟨rfl⟩, rfl⟩ :=
      lowered
    rw [inv.scopeWidth] at tempOk copyOk
    have tempEq :
      tempFor width sig.result =
        (do
          let off ← allocData width sig.result;
          let t ← freshSlot
          return (.frameAddr t off, .mem t 0, .mem t 0)) := by
      cases hty : sig.result with
      | unit => simp [hty, Ty.size, Ty.shape] at big
      | scalar s =>
        have := (Scalar.bytes_le width s).2.2
        simp [hty, Ty.size, Ty.shape] at big
        cases width.valid with
        | inl h => simp [Width.bytes, h] at big; omega
        | inr h => simp [Width.bytes, h] at big; omega
      | ref _ _
      | slice _ _ => simp [hty, Lower.Ty.holdsRef] at noRef
      | _ => simp [tempFor]
    rw [tempEq] at tempOk; simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at tempOk
    obtain ⟨off, a', offOk, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := tempOk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa only [memDest, M.pure_ok] using memOk
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 tOk; obtain ⟨lo, top, slotsEq⟩ := allocData_ok offOk
    dsimp only at copyOk; have growsCopy := grows_copy _ _ _ _ _ _ _ copyOk
    have home : FreshHome run a₁ a₆ ⟨sig.result, .frame off, true⟩ :=
      ⟨growsH, fits, by simp [varCell, Cell.slots], fun o h => by
        cases h; have := growsCopy.top; simp at this ⊢; omega⟩
    obtain ⟨apart, -, fitsH, -, writable, -⟩ :=
      home.span inv (s := ⟨run.dataAddr + off, sig.result.size width, true⟩)
        (by simp [varCell, Cell.span])
    simp only at fitsH writable; have hLt : run.dataAddr + off < 2 ^ width.bits := by omega
    let fst₁ : Flat.State width.bits :=
      { fst with
        frame := fst.frame.set a'.nextSlot (BitVec.ofNat width.bits (fst.frame.dataAddr + off)) }
    refine
      ⟨_,
        (Reaches.frameAddr (ctx := run.flat) fst a'.nextSlot off).seq
          (Reaches.bin fst₁ (a'.nextSlot + 1) .add (.slot a'.nextSlot) (.imm 0)),
        (OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _),
        ⟨run.dataAddr + off, by simp [Flat.BinOp.eval, fst₁, inv.dataAddr, Nat.mod_eq_of_lt hLt],
          fitsH, by simpa [fst₁] using writable, fun c hc t ht => by
          rw [Span.disjoint_comm]; exact apart c hc t ht⟩,
        rfl, a'.nextSlot, _, off, inv.scopeWidth ▸ copyOk, by
        simp [slotsEq], by
        simp; omega, by
        simp [slotsEq]; omega, by simp [Flat.BinOp.eval, fst₁, inv.dataAddr, Nat.mod_eq_of_lt hLt],
        by simp [fst₁, inv.dataAddr, Nat.mod_eq_of_lt hLt], lo, by
        have := growsCopy.top; simp at this; omega, rfl⟩
  | _ =>
    obtain ⟨⟨rfl⟩, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp [HiddenWords], by simp [HiddenAfter]⟩

/-! ## The call itself -/

/-- A byte of a cell lies in the data block below its top, or outside the free stack. -/
private theorem Inv.cell_byte {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {c : Cell}
    (hc : c ∈ cellsOf run scope) {s : Span} (hs : c.span width = some s) {a : Nat}
    (ha : s.contains a = true) :
    run.dataAddr ≤ a ∧ a < run.dataAddr + alloc.dataTop ∨ run.free a = false := by
  simp only [cellsOf, List.mem_append, List.mem_map] at hc; rcases hc with ⟨v, hv, rfl⟩ | target
  · obtain ⟨off, home, rfl⟩ := varCell_span hs
    have := inv.allocated.data v hv off home
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha; exact .inl (by omega)
  · exact .inr (inv.runOk.targets c target s hs a ha)

/-- A span of the hidden result pointer's words is the buffer its first word points at. -/
private theorem hiddenSpan_mem {conv : Convention} {words : List Nat} {S : Span}
    (h : S ∈ (hiddenSpan conv words).toList) :
    ∃ bytes addr rest,
      conv.result = .hidden bytes ∧ words = addr :: rest ∧ S = ⟨addr, bytes, true⟩ := by
  cases hc : conv.result <;> cases hw : words <;>
    simp only [hiddenSpan, hc, hw, Option.toList_none, Option.toList_some, List.not_mem_nil,
      List.mem_singleton] at h
  rw [h]; exact ⟨_, _, _, rfl, rfl, rfl⟩

/-- What the call statement of a call starts from: the states are related, the words of the
hidden result pointer and of the arguments are as `HiddenWords` and `ArgsHold` say, the hidden
buffer is fresh storage of the data block, and the borrow checker's guarantee holds at the call.
Proof-only evidence. -/
public structure CallStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) (st : State)
    (fst : Flat.State width.bits) (sig : Sig) (conv : Convention) (vals : List Val) {cCall : Bool}
    (hw ws : List Nat) : Prop where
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

/-- What Core's call gives: the passed values, the callee's answer and the state with the final
values written back. Proof-only evidence. -/
public structure CoreCall (core : Core.Ctx) (callee : Callee) (sig : Sig) (st : State) (vals : List Val)
    (r : CallResult) (st' : State) : Prop where
  /-- the values passed and the callee's answer -/
  answer :
    ∃ passed,
      st.passArgs sig.params vals = some passed ∧ core.call callee sig passed st.world = some r
  /-- the final values written back -/
  back : st.writeBack sig.params vals r.finals = some st'

/-- The call statement of a call finishes with `Inv` of Core's state after the call, changes only
the slots it writes, no byte of the data block below its top outside the cells, and leaves result
words that agree with words that represent the result, when the statement answers the call as
`StmtAnswers` says. -/
public theorem call_step {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st st' : State}
    {fst : Flat.State width.bits} {sig : Sig} {conv : Convention} {vals : List Val} {cCall : Bool}
    {hw ws : List Nat}
    (start : CallStart run scope alloc st fst sig conv vals (cCall := cCall) hw ws)
    {callee : Callee} {r : CallResult} (core : CoreCall run.core callee sig st vals r st')
    {stmt : Flat.Stmt} {dsts : List Nat} (dstsOk : dsts.Nodup ∧ ∀ d ∈ dsts, alloc.nextSlot ≤ d)
    (bounded : ∀ w ∈ hw ++ ws, w < 2 ^ width.bits)
    (answers :
      ∀ passed,
        CallInput run sig conv passed (hw ++ ws) fst.mem →
          run.core.call callee sig passed fst.world = some r →
          StmtAnswers run sig conv passed (hw ++ ws) stmt dsts fst r)
    (k : Nat) (steps : st.steps = k) :
    ∃ fst',
      Reaches run.flat stmt fst fst' ∧
        Inv run scope alloc
          { st' with
            world := r.world, steps := k }
          fst' ∧
        fst'.cost = fst.cost ∧
        (∀ n, n ∉ dsts → fst'.frame.slots n = fst.frame.slots n) ∧
        (∀ a,
          run.dataAddr ≤ a →
            a < run.dataAddr + alloc.dataTop →
            (∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.contains a = false) →
            fst'.mem.bytes a = fst.mem.bytes a) ∧
        ∃ outs : List (Word width.bits),
          resultRepresents width conv.result sig.result r.result (hw ++ ws) (outs.map (·.toNat))
                fst'.mem =
              true ∧
            CutTo width sig ((dsts.map fst'.frame.slots).take conv.resultWords) outs := by
  obtain ⟨inv, fits, convOk, argsHold, hiddenW, hiddenFresh, sound⟩ := start
  obtain ⟨⟨passed, passOk, answer⟩, back⟩ := core
  obtain ⟨passed', passOk', view⟩ := callView_holds inv convOk argsHold hiddenW sound
  rw [passOk] at passOk'; cases passOk'; have top := inv.allocated.top
  have input : CallInput run sig conv passed (hw ++ ws) fst.mem :=
    { convOk, bounded, view := by rw [view]
      free := fun a h => by
        simp only [calleeFree, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
          decide_eq_true_eq] at h
        have hf := inv.runOk.free a h.1
        simp only [List.any_eq_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq, not_and,
          Nat.not_lt] at hf
        by_cases lo : run.dataAddr ≤ a <;>
          simp [inv.regions, frameRegion, Region.contains, lo, h.2] <;>
          exact hf }
  rw [← inv.world] at answer
  obtain ⟨raw, out, reach, rawLen, ⟨rep, rawMem, rawWorld, cut⟩⟩ := answers passed input answer
  rw [view] at rep
  let fst' : Flat.State width.bits :=
    { fst with
      frame := fst.frame.setAll dsts raw.results, mem := raw.mem, world := raw.world }
  obtain ⟨regions, untouched⟩ := rep.untouched
  have key :
    ∀ a,
      (run.free a = false ∨ run.dataAddr ≤ a ∧ a < run.dataAddr + alloc.dataTop) →
        (∀ S ∈ argSpans width (homeIn run scope) sig.params vals,
          S.exclusive = true → S.contains a = false) →
        out.mem.bytes a = fst.mem.bytes a :=
    fun a outside args =>
    untouched a
      (by
        rcases outside with h | h <;> simp [calleeFree, h]; omega)
      fun S mem ex =>
      Bool.eq_false_iff.2 fun h =>
        (List.mem_append.1 mem).elim
          (fun m => by
            rw [args S m ex] at h; cases h)
          fun hid => by
          obtain ⟨lo, hi⟩ := hiddenFresh S hid a h
          exact
            outside.elim (fun free => by simp [inv.runOk.block a (by omega) hi] at free)
              fun ⟨_, hi'⟩ => by omega
  have invAfter :=
    Inv.afterCall (G := fst') (k := k)
      (writeBack_inv sig.params vals r.finals inv ⟨_, _, _, (ofSig_parts convOk).1, argsHold⟩
        rep.finals back)
      (fun n lt =>
        setAll_slots _ _ _ n fun h => by
          have := dstsOk.2 n h; omega)
      (by simp [fst']) (by simp only [fst', rawMem, regions, (copyBack_bytes _ _ _).1])
      (fun a cond => by
        dsimp only [fst']; rw [rawMem, (copyBack_bytes _ _ _).2]; split; · rfl
        · next hnot =>
            exact
              key a (cond.elim .inl fun ⟨c, hc, cs, hcs, ha⟩ => (inv.cell_byte hc hcs ha).symm)
                (fun S mem ex => Bool.eq_false_iff.2 fun h => hnot ⟨S, mem, ex, h⟩))
      (steps ▸ inv.cost) rfl
  rw [show fst'.world = r.world from rawWorld.trans rep.world] at invAfter
  refine
    ⟨fst', reach, invAfter, rfl, fun n h => setAll_slots _ _ _ n h, fun a lo hi cells => by
      dsimp only [fst']; rw [rawMem]
      exact
        key a (.inr ⟨lo, hi⟩) fun S mem ex =>
          Bool.eq_false_iff.2 fun h => by
            rw [argSpans_filterMap] at mem; obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 mem
            obtain ⟨c, hc, cs, hcs, lo', hi'⟩ :=
              (spanIn_cell inv hp).2
                (by
                  simp [Span.contains] at h; omega)
            have := cells c hc cs hcs; simp [Span.contains] at h this; omega,
      out.results, by simpa only [fst', rawMem] using rep.result, by
      rw [setAll_map _ _ _ dstsOk.1 rawLen.symm]; exact cut⟩

/-- Result slots that agree with represented result words leave the result's bytes as
`ResultSlots` says. -/
private theorem resultSlots_of {width : Width} {sig : Sig} {fst : Flat.State width.bits} {dsts : List Nat}
    {outs : List (Word width.bits)} {count size : Nat} {v : Val} {words : List Nat} {mem : Memory}
    {bytes : List UInt8}
    (rep :
      resultRepresents width (.words count size) sig.result v words (outs.map (·.toNat)) mem = true)
    (enc : sig.result.encode width v = some bytes)
    (cut : CutTo width sig (dsts.map fst.frame.slots) outs) : ResultSlots fst dsts bytes := by
  intro k d hd; simp only [resultRepresents, enc, beq_iff_eq] at rep
  have blen := (Layout.roundTrip width _ _ _ enc).1
  have hx : (dsts.map fst.frame.slots)[k]? = some (fst.frame.slots d) := by simp [hd]
  have lt : k < outs.length := by
    have := (List.getElem?_eq_some_iff.1 hx).1; rw [← cut.1]; exact this
  have wb : width.bits / 8 = width.bytes := rfl
  rw [wb]
  have hy := List.getElem?_eq_getElem lt; rw [blen, cut.2 k _ _ hx hy]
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
  have := congrArg (·[k]?) rep
  by_cases h32 : width.bits = 64 ∧ count = 1 ∧ (sig.result = .scalar .i32 ∨ sig.result = .scalar .u32)
  · obtain ⟨hw64bits, rfl, w32⟩ := h32
    have hw64 : width = .w64 := by cases width; subst hw64bits; rfl
    subst hw64
    have sz4 : sig.result.size .w64 = 4 := by
      rcases w32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
    have ltOne : outs.length = 1 := by
      have := congrArg List.length rep
      simp [resultWordsFor, w32, show Width.w64.bits = 64 from rfl] at this
      exact this
    obtain rfl : k = 0 := by omega
    have lt32 : Layout.bytesToNat bytes < 4294967296 := by
      simpa [blen, sz4, show (256 : Nat) ^ 4 = 4294967296 by decide] using bytesToNat_lt bytes
    have w64bits : Width.w64.bits = 64 := rfl
    have wb8 : Width.w64.bytes = 8 := rfl
    have modEq :
      Scalar.word .w64 .i32 (Layout.bytesToNat bytes) % 4294967296 = Layout.bytesToNat bytes := by
      simp only [Scalar.word, w64bits]; split <;> omega
    have winEq : Layout.window bytes 0 8 = bytes := by
      simpa only [Layout.window, List.drop_zero] using
        List.take_of_length_le (by rw [blen, sz4]; omega)
    rw [sz4, wb8] at wlt ⊢
    simp only [List.getElem?_map, hy, resultWordsFor, w32, w64bits, and_self, ↓reduceIte,
      List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at this
    simp only [Nat.mul_zero, winEq, this, wb8, show 2 ^ (8 * min 8 4) = 4294967296 by decide,
      modEq]
  · simp only [List.getElem?_map, hy, resultWordsFor, h32, ↓reduceIte, resultWords,
      List.getElem?_range
          (show k < count by
            have := congrArg List.length rep; simp [resultWordsFor, h32, resultWords] at this;
            omega),
      Option.map_some, Option.some.injEq] at this
    simp only [this, Nat.mod_eq_of_lt wlt]

/-! ## The whole call -/

/-- The checker gives a call its signature's result type, and its arguments the parameters'. -/
public theorem typed_call {ctx : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {ty : Option Ty} (h : Check.typeOf ctx (.call callee sig args) = .ok ty) :
    ty = some sig.result ∧ Check.checkArgs ctx sig.params args = .ok () := by
  simp only [Check.typeOf] at h;
  split at h <;>
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at h
  (repeat' split at h) <;> simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h <;>
    first
    | contradiction
    | (cases h; exact ⟨rfl, by assumption⟩)

/-- The statement of a system call passes its number and the argument words and writes the one
result slot, or a fresh slot when the result has no word. -/
private theorem callStmtOf_syscall {scope : Scope} {number : Nat} {hidden words : List Flat.Operand}
    {dsts : List Nat} {a a' : Alloc} {stmt : Flat.Stmt}
    (h : callStmtOf scope (.syscall number) hidden words dsts a = .ok (stmt, a')) :
    number < 2 ^ scope.width.bits ∧
      dsts.length ≤ 1 ∧ stmt = .syscall (.imm number :: words) (dsts.headD a.nextSlot) := by
  simp only [callStmtOf] at h; split at h
  · simp [M.bind_ok] at h
  · refine ⟨by omega, ?_⟩
    rcases dsts with _ | ⟨d, _ | ⟨e, rest⟩⟩
    · simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at h; obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h;
      exact ⟨Nat.le_succ 0, rfl⟩
    · simp only [M.pure_ok, List.length_cons, List.length_nil, List.headD_cons] at h ⊢;
      obtain ⟨rfl, rfl⟩ := h; exact ⟨Nat.le_refl _, rfl⟩
    · simp only [M.refuse_ok] at h

/-- A call simulates, of a Millipede function, a C function or a system call. -/
public theorem call_sim (width : Width) (callee : Callee) (sig : Sig) (args : List Atom) :
    ExpSim width (.call callee sig args) := by
  intro run low chk st fst out before eval; obtain ⟨tyEq, checked⟩ := typed_call before.typed
  have scopeWidth := before.inv.scopeWidth
  -- the code: the arguments' words, the hidden pointer, the call, and the result
  obtain ⟨callCode, a₁, callOk, codeEq, rfl⟩ := by
    simpa only [lowerExp_call, M.bind_ok, M.pure_ok] using before.lowered
  delta Millipede.Lower.lowerCall at callOk; rw [scopeWidth] at callOk
  cases convOk : Convention.ofSig width sig with
  | error e => simp only [convOk, M.bind_ok, M.refuse_ok, false_and, exists_false] at callOk
  | ok conv =>
    simp only [convOk, M.bind_ok, M.pure_ok] at callOk
    obtain
      ⟨_, _, ⟨rfl, rfl⟩, ⟨argCode, words⟩, a₃, argsOk, hidden, a₄, hidOk, dsts, a₅, dstsM, callStmt,
        a₆, stmtOk, resultCode, a₇, resOk, callEq, rfl⟩ :=
      callOk
    obtain ⟨dstsEq, rfl⟩ := freshSlots_ok _ dstsM; simp only [List.length_range] at dstsEq
    simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
    cases hvals : List.mapM (Atom.eval width st.cells) args <;> simp only [hvals] at eval
    · cases eval
    rename_i vals; cases hpass : st.passArgs sig.params vals <;> simp only [hpass] at eval
    · cases eval
    rename_i passed; cases hr : run.core.call callee sig passed st.world <;> simp only [hr] at eval
    · cases eval
    rename_i r; obtain ⟨st', hback, rfl⟩ := Option.map_eq_some_iff.1 eval
    have sound := (before.sound _ (visits_self run.core _ st)).1
    simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hvals] at sound
    have growsArgs := grows_argsWords _ _ _ _ _ _ _ argsOk
    have growsHid := grows_hiddenOf low.scope sig conv.result low.dest _ _ _ hidOk
    have growsStmt := grows_callStmtOf low.scope callee hidden.words words dsts _ _ _ stmtOk
    have growsRes :=
      growsStmt.trans (grows_resultCodeOf width sig.result conv.result dsts hidden.dest _ _ _ resOk)
    have sizes := growsRes.size; have := growsHid.size; have := before.fits; simp at sizes
    obtain ⟨paramsOk, clsOk⟩ := ofSig_parts convOk; have start := before.start tyEq
    obtain ⟨fst₁, reach₁, fresh₁, below₁, holds₁⟩ :=
      argsWords_holds ⟨start.inv, ⟨chk.ctx, before.agrees, checked⟩, ⟨0, paramsOk⟩, hvals⟩ argsOk
    have inv₁ := (fresh₁.inv start.inv).realloc (start.inv.allocated.grow growsArgs)
    obtain ⟨fst₂, reach₂, fresh₂, hiddenW, hiddenAfter⟩ :=
      hiddenOf_ready inv₁ clsOk hidOk (by omega)
    have topFit : a₄.dataTop ≤ run.dataBytes := by
      have := growsHid.fit (growsArgs.fit before.inv.allocated.top); omega
    obtain ⟨wdsts, wNodup, wFresh, wTake, stmtAnswers⟩ :
      ∃ wdsts : List Nat,
        wdsts.Nodup ∧
          (∀ d ∈ wdsts, a₄.nextSlot ≤ d) ∧
          wdsts.take conv.resultWords = dsts ∧
          ∀ passed r,
            CallInput run sig conv passed
                ((hidden.words.map fun op => (op.eval fst₂.frame).toNat) ++
                  words.map fun op => (op.eval fst₂.frame).toNat)
                fst₂.mem →
              run.core.call callee sig passed fst₂.world = some r →
              StmtAnswers run sig conv passed
                ((hidden.words.map fun op => (op.eval fst₂.frame).toNat) ++
                  words.map fun op => (op.eval fst₂.frame).toNat)
                callStmt wdsts fst₂ r :=
      by
      have opsBV :
        ∀ ops : List Flat.Operand,
          (ops.map fun op => (op.eval fst₂.frame).toNat).map (BitVec.ofNat width.bits) =
            ops.map (·.eval fst₂.frame) :=
        fun ops => by simp
      cases callee with
      | syscall number =>
        obtain ⟨fitsN, short, rfl⟩ := callStmtOf_syscall stmtOk
        have ⟨first, take⟩ :
          dsts.head?.getD (a₄.nextSlot + conv.resultWords) = a₄.nextSlot ∧
            [a₄.nextSlot].take conv.resultWords = dsts :=
          by
          rcases
              Nat.le_one_iff_eq_zero_or_eq_one.1
                (show conv.resultWords ≤ 1 by simpa [dstsEq] using short) with
              h | h <;>
            simp [dstsEq, h]
        refine ⟨[a₄.nextSlot], by simp, by simp, take, fun passed r input core => ?_⟩
        have noHidden : hidden.words = [] := by
          rcases (syscall_result (by simpa [dstsEq] using short) core convOk).2 with
              ⟨h, -⟩ | ⟨_, -, h, -⟩ <;>
            simp only [HiddenAfter, h] at hiddenAfter <;>
            rw [hiddenAfter.1]
        simp only [noHidden, List.map_nil, List.nil_append] at input ⊢
        obtain ⟨raw, out, perform, rawLen, answers⟩ :=
          syscall_perform before.callees
            ⟨input,
              ⟨_, _, by
                rw [fresh₂.operands below₁]; exact holds₁⟩,
              core, by rwa [scopeWidth] at fitsN, before.inv.runOk.coreWidth,
              by simpa [dstsEq] using short⟩
        rw [opsBV] at perform
        exact
          ⟨raw, out,
            ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, perform, first, rawLen]⟩, by
            simp [rawLen], answers⟩
      | fn sym
      | externC sym =>
        obtain ⟨rfl, -⟩ := M.pure_ok.1 stmtOk
        refine
          ⟨dsts, by
            rw [dstsEq];
            exact
              List.Pairwise.map (fun x => a₄.nextSlot + x)
                (fun _ _ h e => h (Nat.add_left_cancel e)) List.nodup_range,
            fun d h => by
            rw [dstsEq] at h; simp at h; omega,
            List.take_of_length_le
              (by
                rw [dstsEq]; simp),
            fun passed r input core => ?_⟩
        obtain ⟨raw, out, env, rawLen, answers⟩ :=
          callee_outcome before.callees (sym := sym) (by simp) input core
        have len : raw.results.length = dsts.length := by
          rw [rawLen, dstsEq]; simp
        simp only [List.map_append, opsBV] at env
        exact
          ⟨raw, out, ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, env, len]⟩, len,
            answers⟩
    obtain ⟨fst₃, reach₃, inv₃, cost₃, slots₃, bytes₃, outs, resRep, cut⟩ :=
      call_step (cCall := _)
        ⟨fresh₂.inv inv₁, by omega, convOk, by
          rw [fresh₂.operands below₁]; exact holds₁, hiddenW, fun S mem a h => by
          obtain ⟨bytes, addr, rest, hcls, hws, rfl⟩ := hiddenSpan_mem mem
          simp only [HiddenAfter, hcls] at hiddenAfter
          obtain ⟨-, t₀, mid, off, -, -, -, -, wordsEq, -, lo, hi, -⟩ := hiddenAfter
          rw [wordsEq] at hws; cases hws;
          simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h; omega, sound.2⟩
        ⟨⟨passed, (State.addSteps_passArgs (st := st) (d := 1) _ _).trans hpass, hr⟩,
          (State.addSteps_writeBack (d := 1) st _ _ _).trans
            (by
              rw [hback]; rfl)⟩
        ⟨wNodup, fun d h => by
          have := wFresh d h; have := growsHid.slots; omega⟩
        (fun w h => by
          rw [← List.map_append] at h; obtain ⟨op, -, rfl⟩ := List.mem_map.1 h;
          exact (op.eval _).isLt)
        (fun passed => stmtAnswers passed r) (st.steps + 1) rfl
    rw [← List.map_take, wTake] at cut
    have keepsT :
      Keeps run low.scope low.before none .none { fst with cost := fst.cost + 1 } fst₃ :=
      ⟨fun n lt _ _ => by
        have := growsArgs.slots; have := growsHid.slots
        rw [slots₃ n fun h => by
            have := wFresh n h; omega,
          fresh₂.slots n (by omega), fresh₁.slots n lt],
        fun a lo hi cells _ => by
        rw [bytes₃ a lo
            (by
              have := growsArgs.top; omega)
            cells,
          fresh₂.mem, fresh₁.mem]⟩
    obtain ⟨destOk₃, destKept⟩ := start.dest.keep keepsT growsArgs
    have ready :
      StoreReady run low.scope a₃
        { st' with
          world := r.world, steps := st.steps + 1 }
        fst₃ sig.result low.dest :=
      ⟨inv₃, destOk₃, by omega⟩
    obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
    obtain ⟨fst₄, charged, le, reachR, stored, bytes, enc⟩ :
      ∃ fst₄ charged,
        charged ≤ low.after.work ∧
          Reaches run.flat (seqs [maskOf width sig.result dsts, resultCode, hidden.copyOut]) fst₃
            { fst₄ with cost := fst₄.cost + charged } ∧
          Stored (homeIn run low.scope) a₃ sig.result r.result fst₃ fst₄ low.dest ∧
          ∃ bytes, sig.result.encode width r.result = some bytes :=
      by
      unfold HiddenAfter at hiddenAfter; unfold resultRepresents at resRep; split at hiddenAfter
      · next bytes hcls =>
          rw [hcls] at resRep shape
          obtain ⟨hdest, t₀, mid, off, copyOk, t₀Above, t₀Below, midAbove, wordsEq, t₀At, lo, hi, size⟩ :=
            hiddenAfter
          rw [scopeWidth] at copyOk
          have big : 2 * width.bytes < sig.result.size width := by
            rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, h⟩ <;>
              first
              | simp at h
              | exact h
          rw [hcls, hdest] at resOk
          obtain ⟨rfl, -⟩ :=
            M.pure_ok.1
              (show resultCodeOf width sig.result (.hidden bytes) dsts .none _ = _ from resOk)
          simp only [wordsEq, List.singleton_append] at resRep
          split at resRep; case h_2 => simp at resRep
          next bs addr rest enc eq =>
            obtain ⟨rfl, -⟩ := List.cons.inj eq; simp only [Bool.and_eq_true, beq_iff_eq] at resRep
            have blen := (Layout.roundTrip width _ _ _ enc).1
            have t₀Same : fst₃.frame.slots t₀ = fst₂.frame.slots t₀ :=
              slots₃ t₀ fun h => by
                have := wFresh t₀ h; have := (grows_copy _ _ _ _ _ _ _ copyOk).slots; omega
            have blockEnd := inv₃.runOk.blockEnd
            obtain ⟨readable, -⟩ :=
              frame_access inv₃.regions (mem := fst₃.mem) (addr := run.dataAddr + off) (len :=
                bs.length) (by omega) (by omega)
            obtain ⟨fst₄, charged, le, reach, stored⟩ :=
              copy_stored (ctx := run.flat) (alloc := a₃) (mid := mid) (homeOf :=
                homeIn run low.scope) (fst := fst₃) (src := .mem t₀ 0) (v := r.result)
                { grows := midAbove
                  holds :=
                    ⟨bs, Ty.encodeIn_eq width _ _ noRef _ ▸ enc, fun _ => by
                      rw [t₀Same, t₀At]; omega, by
                      rw [t₀Same, t₀At]; exact readable, by
                      rw [t₀Same, t₀At]; exact resRep.2⟩
                  srcBelow := by simp [srcSlots, t₀Below],
                  destBelow := fun n h => Nat.lt_of_lt_of_le (ready.dest.reads n h) midAbove
                  fits := ready.dest.fits,
                  room := fun b p h pos => by
                    have r := ready; rw [h] at r; exact DestOk.room r pos
                  pairApart := ⟨nofun, nofun, fun _ _ _ _ h₂ _ => by
                    have fits := ready.dest.fits
                    rw [h₂] at fits
                    have wide := destFits_pair fits noRef
                    cases hty : sig.result with
                    | scalar s =>
                      simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at wide big
                      cases s <;> simp [Scalar.bytes] at wide big
                      all_goals
                        cases width.valid with
                        | inl h => simp [Width.bytes, h] at big
                        | inr h => simp [Width.bytes, h] at big
                    | _ => simp [hty, Lower.Ty.isWide] at wide⟩
                  memApart := fun a o b p hs hd => by
                    cases hs; have pos : 0 < sig.result.size width := by omega
                    obtain ⟨lo', hi', -⟩ :=
                      ready.dest.fresh.2 _
                        (by
                          rw [hd]; rfl)
                        _ rfl pos
                    simp only [effectiveAddr_ofNat (ready.dest.noWrap b p hd pos) rfl] at lo' hi';
                    rw [t₀Same, t₀At]; omega }
                copyOk
            have := growsRes.work
            refine
              ⟨fst₄, charged, by
                simp at this; omega, ?_, stored, bs, enc⟩
            rw [dstsEq];
            simp only [Convention.resultWords, hcls, ResultClass.wordCount, List.range_one,
              List.map]
            have maskSkip : maskOf width sig.result [a₄.nextSlot] = .skip := by
              cases hty : sig.result <;> try rfl
              have := (Scalar.bytes_le width ‹_›).2.2; simp [hty, Ty.size, Ty.shape] at big
              cases width.valid with
              | inl h => simp [Width.bytes, h] at big; omega
              | inr h => simp [Width.bytes, h] at big; omega
            exact (maskSkip ▸ Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons reach)
      · next hcls =>
          obtain ⟨rfl, rfl⟩ := hiddenAfter; simp only at resOk ⊢;
          cases hc : conv.result with
          | hidden bytes => exact absurd hc (hcls bytes)
          | none =>
            simp only [hc, Bool.and_eq_true, beq_iff_eq] at resRep; rw [hc] at shape
            have empty : dsts = [] := by
              simp [dstsEq, Convention.resultWords, hc, ResultClass.wordCount]
            subst empty; rw [hc] at resOk
            obtain ⟨rfl, -⟩ :=
              M.pure_ok.1 (show resultCodeOf width sig.result .none [] low.dest _ = _ from resOk)
            refine
              ⟨fst₃, 0, Nat.zero_le _, by
                rw [show maskOf width sig.result [] = .skip by cases sig.result <;> rfl]
                exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons (Reaches.skip _)), ?_,
                _, resRep.2⟩
            have fits := ready.dest.fits
            rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try simp at h
            cases hd : low.dest <;> rw [hd] at fits
            · exact OnlyFresh.refl _ _
            · obtain ⟨s, hs⟩ := destFits_slot fits noRef; rw [hs] at zero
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
                have wide := fits
                simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape] at wide zero
                cases s <;> simp [Scalar.bytes] at wide zero
              | _ => simp [hty, Lower.Ty.isWide] at fits
            · exact
                ⟨[], by
                  rw [Ty.encodeIn_eq width _ _ noRef]; exact resRep.2, by
                  simpa [writeBytes_nil] using OnlyFresh.refl _ fst₃⟩
          | words n size =>
            rw [hc] at resRep resOk; simp only at resRep; split at resRep;
            case h_2 => simp at resRep
            next bytes
              enc =>
              obtain ⟨fst₄, reach, stored⟩ :=
                resultCode_stored ready
                  (by
                    rw [← hc]; exact clsOk)
                  enc
                  (resultSlots_of (size := size) (words := []) (mem := fst₃.mem)
                    (by simpa [resultRepresents, enc] using resRep) enc cut)
                  ⟨by
                    rw [dstsEq]; simp [Convention.resultWords, hc, ResultClass.wordCount], by
                    have := growsStmt.slots;
                    simp [Convention.resultWords, hc, ResultClass.wordCount] at this ⊢; omega⟩
                  resOk
              exact
                ⟨fst₄, 0, Nat.zero_le _,
                  Reaches.seqs_append (xs := [_, _]) (ys := [.skip]) reach (Reaches.skip _), stored,
                  bytes, enc⟩
    have finish :=
      (stored_finish ready stored fun h => by
            rw [h] at enc; simp only [Ty.encode] at enc
            cases hv : r.result <;> rw [hv] at enc <;>
              first
              | exact hv
              | cases enc).after
        ⟨keepsT, growsArgs, start.inv.allocated, fun _ _ => destKept⟩
    have reach :
      Reaches run.flat callCode { fst with cost := fst.cost + 1 }
        { fst₄ with cost := fst₄.cost + charged } := by
      rw [← callEq]; exact reach₁.seqs_cons (reach₂.seqs_cons (reach₃.seqs_cons reachR))
    rw [← codeEq, tyEq]; refine finish_after_tick reach (finish.charge ?_)
    simpa [stored.cost, cost₃, fresh₂.cost, fresh₁.cost, State.tick] using
      charge_le before.inv.cost (Nat.le_trans le before.workFits)

end Millipede.Lower.Sim
