module

public import Millipede.Compile.LowerSimSyscall
import Millipede.Meta.ProofTactics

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

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Slots and memory after a call -/

/-- `n` fresh slots are the next `n` slots. -/
theorem freshSlots_ok {α : Type} : ∀ (l : List α) {a a' : Alloc} {ds : List Nat},
    l.mapM (fun _ => freshSlot) a = .ok (ds, a') →
      ds = (List.range l.length).map (a.nextSlot + ·) ∧ a' = { a with nextSlot := a.nextSlot + l.length }
  | [], a, a', ds, h => by
    simp only [List.mapM_nil, M.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | x :: l, a, a', ds, h => by
    simp only [List.mapM_cons, M.bind_ok, freshSlot_ok, M.pure_ok] at h
    obtain ⟨d, a₁, ⟨rfl, rfl⟩, ds', a₂, rest, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := freshSlots_ok l rest
    refine ⟨?_, by simp; omega⟩
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
    congr 1; apply List.map_congr_left; intro i _; simp; omega

/-- Setting slots to a list of words changes only those slots. -/
theorem setAll_slots {w : Nat} : ∀ (frame : Flat.Frame w) (ns : List Nat) (vs : List (Word w))
    (k : Nat), k ∉ ns → (frame.setAll ns vs).slots k = frame.slots k
  | _, [], _, _, _ | _, _ :: _, [], _, _ => rfl
  | frame, n :: ns, v :: vs, k, h => by
    simp only [List.mem_cons, not_or] at h
    rw [Flat.Frame.setAll, setAll_slots _ ns vs k h.2, Frame.set_slots]; simp [h.1]

/-- Setting distinct slots to a list of words puts each word in its slot. -/
theorem setAll_slots_at {w : Nat} : ∀ (frame : Flat.Frame w) (ns : List Nat) (vs : List (Word w))
    (i d : Nat) (v : Word w), ns.Nodup → ns[i]? = some d → vs[i]? = some v →
      (frame.setAll ns vs).slots d = v
  | _, [], _, _, _, _, _, h, _ | _, _ :: _, [], _, _, _, _, _, h => by simp at h
  | frame, n :: ns, v :: vs, 0, d, v', nd, hd, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hv; subst hd hv
    rw [Flat.Frame.setAll, setAll_slots _ ns vs _ (List.nodup_cons.1 nd).1, Frame.set_slots]
    simp
  | frame, n :: ns, v :: vs, i + 1, d, v', nd, hd, hv => by
    simp only [List.getElem?_cons_succ] at hd hv
    exact setAll_slots_at _ ns vs i d v' (List.nodup_cons.1 nd).2 hd hv

@[simp] theorem setAll_dataAddr' {w : Nat} : ∀ (frame : Flat.Frame w) (ns : List Nat)
    (vs : List (Word w)), (frame.setAll ns vs).dataAddr = frame.dataAddr
  | _, [], _ | _, _ :: _, [] => rfl
  | frame, n :: ns, v :: vs => by rw [Flat.Frame.setAll, setAll_dataAddr' _ ns vs]; rfl

/-- `Inv` holds after a call that keeps the slots allocated before and the regions, changes no
byte of a cell or outside the free stack, and makes the events those of the Core call. -/
theorem Inv.afterCall {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {F G : Flat.State width.bits} (inv : Inv run scope alloc st F)
    (slots : ∀ n, n < alloc.nextSlot → G.frame.slots n = F.frame.slots n)
    (dataAddr : G.frame.dataAddr = F.frame.dataAddr) (regions : G.mem.regions = F.mem.regions)
    (bytes : ∀ a, (run.free a = false ∨ ∃ c ∈ cellsOf run scope, ∃ s, c.span width = some s ∧
      s.contains a = true) → G.mem.bytes a = F.mem.bytes a) {k : Nat} :
    Inv run scope alloc { st with world := G.world, steps := k } G := by
  have inv' : Inv run scope alloc { st with world := G.world, steps := k }
      { F with mem := G.mem, world := G.world } :=
    { inv with
      cells := ⟨inv.cells.1, fun i cell v hc hv => (inv.cells.2 i cell v hc hv).congrMem rfl
        fun s hs a ha => bytes a (.inr ⟨cell, List.mem_of_getElem? hc, s, hs, ha⟩)⟩
      spans := by simpa only [SpansOk, Memory.readable, Memory.writable, regions] using inv.spans
      hiddenBuf := by simpa only [HiddenOk, Memory.writable, regions] using inv.hiddenBuf
      regions := regions.trans inv.regions
      untouched := fun a free notSpans => (bytes a (.inl free)).trans (inv.untouched a free notSpans)
      world := rfl }
  exact inv'.frame (fun n mem => slots n (mem.elim (inv.allocated.slots n · |>.1)
    (inv.allocated.hidden n))) rfl rfl dataAddr

/-! ## Reaching the callee -/

/-- A call of a Millipede function or a C function that the Core call answers gives back, through
`Callees` alone, an outcome of as many result words as the convention returns that answers the
call as Core does. -/
theorem callee_outcome {width : Width} {run : Run width} {callee : Callee} {sig : Sig}
    {args : List Atom} (callees : Callees run (.call callee sig args)) {sym : String}
    (hsym : callee = .fn sym ∨ callee = .externC sym) {conv : Convention} {passed : List Val}
    {world : World} {r : CallResult} {words : List Nat} {mem : Memory}
    (input : CallInput run sig conv passed words mem)
    (core : run.core.call callee sig passed world = some r) (bits : width.bits = 64) :
    ∃ raw out, run.flat.env sym world (words.map (BitVec.ofNat width.bits)) mem = some raw ∧
      raw.results.length = conv.resultWords ∧ Answers run sig conv passed words mem r raw out := by
  obtain ⟨convOk, bounded, view, free⟩ := input
  -- an outcome that represents the Core call's, with words that agree, answers the call
  have answers : ∀ {raw out : CallOutcome width.bits}, Represents width (calleeFree run) sig conv
      words mem (callView width sig conv passed words mem).spans r out → raw.mem = out.mem →
      raw.world = out.world → CutTo width sig raw.results out.results →
      raw.results.length = conv.resultWords ∧ Answers run sig conv passed words mem r raw out :=
    @fun raw out rep same world cut => by
      have len := resultRepresents_length rep.result
      simp only [List.length_map] at len
      have rawLen : raw.results.length = conv.resultWords := cut.1.trans len
      exact ⟨rawLen, rep, same, world, by rw [List.take_of_length_le (Nat.le_of_eq rawLen)]; exact cut⟩
  rcases hsym with rfl | rfl
  · obtain ⟨out, env, rep⟩ := callees.fns sym sig (by simp [callSites]) conv convOk passed world r
      words mem bounded view free core
    exact ⟨out, out, env, answers rep rfl rfl ⟨rfl, fun k x y hx hy => by rw [hx] at hy; cases hy; rfl⟩⟩
  · obtain ⟨out, ⟨raw, env, rfl⟩, rep⟩ := callees.externs sym sig (by simp [externSites]) conv
      convOk passed world r words mem bounded view free core
    exact ⟨raw, _, env, answers rep rfl rfl (cutTo_cutResults bits sig raw.results)⟩

/-- The call statement `stmt` answers a call from `fst` as Core's call answers it with `r`: it
sets the slots `dsts` to the result words of an outcome that `Answers` relates to Core's, and
takes that outcome's memory and events. Proof-only evidence. -/
def StmtAnswers {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (stmt : Flat.Stmt) (dsts : List Nat)
    (fst : Flat.State width.bits) (r : CallResult) : Prop :=
  ∃ raw out, Reaches run.flat stmt fst
      { fst with frame := fst.frame.setAll dsts raw.results, mem := raw.mem, world := raw.world } ∧
    raw.results.length = dsts.length ∧ Answers run sig conv passed words fst.mem r raw out

/-! ## The hidden result buffer -/

/-- What the code of a call's hidden result pointer leaves for the code after the call: nothing
when the result does not go through one, and else a fresh buffer of the data block above the
term's storage, whose address its pointer word and a slot `t₀` hold, and the code that copies
the result from it to the destination, lowered from `mid`. Proof-only evidence. -/
def HiddenAfter {width : Width} (run : Run width) (scope : Scope) (sig : Sig) (a₁ a₂ : Alloc)
    (fst : Flat.State width.bits) (cls : ResultClass) (dest : Dest) (hidden : Hidden) : Prop :=
  match cls with
  | .hidden bytes => hidden.dest = .none ∧ ∃ t₀ mid off,
      copy scope.width sig.result (.mem t₀ 0) dest mid = .ok (hidden.copyOut, a₂) ∧
      t₀ < mid.nextSlot ∧ a₁.nextSlot ≤ mid.nextSlot ∧
      hidden.words.map (fun op => (op.eval fst.frame).toNat) = [run.dataAddr + off] ∧
      (fst.frame.slots t₀).toNat = run.dataAddr + off ∧ a₁.dataTop ≤ off ∧
      off + bytes ≤ a₂.dataTop ∧ sig.result.size width = bytes
  | _ => hidden = ⟨.skip, [], .skip, dest⟩ ∧ a₂ = a₁

/-- The code of a call's hidden result pointer changes only temporaries and leaves words that
`HiddenWords` accepts, a fresh buffer when the result goes through one. -/
theorem hiddenOf_ready {width : Width} {run : Run width} {scope : Scope} {a₁ a₂ : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope a₁ st fst) {sig : Sig}
    {cls : ResultClass} {dest : Dest} {hidden : Hidden}
    (clsOk : ResultClass.ofTy width sig.result = .ok cls)
    (lowered : hiddenOf scope sig cls dest a₁ = .ok (hidden, a₂))
    (fits : a₂.dataMax ≤ run.dataBytes) :
    ∃ fst', Reaches run.flat hidden.code fst fst' ∧ OnlyFresh a₁ fst fst' ∧
      (∀ op ∈ hidden.words, ∀ n, op = .slot n → n < a₂.nextSlot) ∧
      HiddenWords run scope fst'.mem cls (hidden.words.map fun op => (op.eval fst'.frame).toNat) ∧
      HiddenAfter run scope sig a₁ a₂ fst' cls dest hidden := by
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  have growsH := (by grows : Grows (hiddenOf scope sig cls dest)) _ _ _ lowered
  cases cls with
  | hidden bytes =>
    have bits := inv.runOk.bits
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, big⟩ <;> simp at h
    subst h
    have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
    simp only [hiddenOf, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨⟨c, d, src⟩, a₃, tempOk, ⟨b, o⟩, a₄, memOk, t, a₅, tOk, out, a₆, copyOk, ⟨rfl⟩, rfl⟩ :=
      lowered
    rw [inv.scopeWidth] at tempOk copyOk
    -- the buffer is fresh bytes of the data block, whose address goes to two fresh slots
    have tempEq : tempFor width sig.result = (do
        let off ← allocData width sig.result
        let t ← freshSlot
        return (.frameAddr t off, .mem t 0, .mem t 0)) := by
      cases hty : sig.result <;> rw [hty] at big noRef <;>
        simp_all [tempFor, Lower.Ty.holdsRef, Ty.size, Ty.shape]
      rename_i s; cases s <;> simp [Scalar.bytes, bytes8] at big
    rw [tempEq] at tempOk
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at tempOk
    obtain ⟨off, a', offOk, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := tempOk
    simp only [memDest, M.pure_ok, Prod.mk.injEq] at memOk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := memOk
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 tOk
    obtain ⟨lo, top, slotsEq⟩ := allocData_ok offOk
    dsimp only at copyOk
    have growsCopy := grows_copy _ _ _ _ _ _ _ copyOk
    -- the buffer is new storage of the data block
    have home : FreshHome run a₁ a₆ ⟨sig.result, .frame off, true⟩ :=
      ⟨growsH, fits, by simp [varCell, Cell.slots], fun o h => by
        cases h; exact ⟨lo, show off + sig.result.size width ≤ a₆.dataTop by
          have := growsCopy.top; simp at this; omega⟩⟩
    obtain ⟨apart, -, fitsH, -, writable, -⟩ := home.span inv (s := ⟨run.dataAddr + off,
      sig.result.size width, true⟩) (by simp [varCell, Cell.span])
    simp only at fitsH writable
    have hLt : run.dataAddr + off < 2 ^ width.bits := by omega
    let fst₁ : Flat.State width.bits := { fst with frame := (fst.frame.set a'.nextSlot
      (BitVec.ofNat width.bits (fst.frame.dataAddr + off))) }
    have t₀Eq : (fst₁.frame.slots a'.nextSlot).toNat = run.dataAddr + off := by
      simp [fst₁, inv.dataAddr, Nat.mod_eq_of_lt hLt]
    have reach := (Reaches.frameAddr (ctx := run.flat) fst a'.nextSlot off).seq
      (Reaches.bin fst₁ (a'.nextSlot + 1) .add (.slot a'.nextSlot) (.imm 0))
    refine ⟨_, reach, (OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _),
      fun op h n e => ?_, ?_, ?_⟩
    · simp at h; subst h; cases e; have := growsCopy.slots; simp at this; omega
    · refine ⟨run.dataAddr + off, by simp [Flat.BinOp.eval, fst₁, inv.dataAddr, Nat.mod_eq_of_lt hLt], fitsH, ?_,
        fun c hc t ht => by rw [Span.disjoint_comm]; exact apart c hc t ht⟩
      simpa [fst₁] using writable
    · refine ⟨rfl, a'.nextSlot, _, off, by rw [inv.scopeWidth]; exact copyOk, by simp; omega,
        by simp [slotsEq]; omega, by
        simp [Flat.BinOp.eval, fst₁, inv.dataAddr, Nat.mod_eq_of_lt hLt], by simpa [fst₁] using t₀Eq, lo,
        by have := growsCopy.top; simp at this; omega, rfl⟩
  | _ =>
    obtain ⟨⟨rfl⟩, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp, by simp [HiddenWords],
      by simp [HiddenAfter]⟩

/-! ## The call itself -/

/-- A byte of a cell lies outside the free stack of a callee: the variables' bytes are in the data
block and the targets' outside the free stack. -/
theorem Inv.cell_notFree {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    (fits : alloc.dataMax ≤ run.dataBytes) {c : Cell} (hc : c ∈ cellsOf run scope) {s : Span}
    (hs : c.span width = some s) {a : Nat} (ha : s.contains a = true) : calleeFree run a = false := by
  simp only [cellsOf, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨v, hv, rfl⟩ | target
  · obtain ⟨off, home, rfl⟩ := varCell_span hs
    have := inv.allocated.data v hv off home
    have := inv.allocated.top
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp [calleeFree]; omega
  · simp [calleeFree, inv.runOk.targets c target s hs a ha]

/-- What the call statement of a call starts from: the states are related, the words of the
hidden result pointer and of the arguments are as `HiddenWords` and `ArgsHold` say, the hidden
buffer is fresh storage of the data block, and the borrow checker's guarantee holds at the call.
Proof-only evidence. -/
structure CallStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst : Flat.State width.bits) (sig : Sig) (conv : Convention) (vals : List Val)
    (hw ws : List Nat) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the data block holds what was allocated -/
  fits : alloc.dataMax ≤ run.dataBytes
  /-- the convention is the signature's -/
  convOk : Convention.ofSig width sig = .ok conv
  /-- the arguments' words -/
  args : ArgsHold width (homeIn run scope) conv.params sig.params vals ws
  /-- the hidden result pointer's words -/
  hidden : HiddenWords run scope fst.mem conv.result hw
  /-- the hidden buffer lies in the data block above the term's storage -/
  hiddenFresh : ∀ s ∈ (hiddenSpan conv (hw ++ ws)).toList, ∀ a, s.contains a = true →
    run.dataAddr + alloc.dataTop ≤ a ∧ a < run.dataAddr + run.dataBytes
  /-- the borrow checker's guarantee at the call -/
  sound : Borrow.NoAlias.apart (Borrow.NoAlias.argSpans sig.params vals) = true

/-- What Core's call gives: the passed values, the callee's answer and the state with the final
values written back. Proof-only evidence. -/
structure CoreCall (core : Core.Ctx) (callee : Callee) (sig : Sig) (st : State) (vals : List Val)
    (r : CallResult) (st' : State) : Prop where
  /-- the values passed and the callee's answer -/
  answer : ∃ passed, st.passArgs sig.params vals = some passed ∧
    core.call callee sig passed st.world = some r
  /-- the final values written back -/
  back : st.writeBack sig.params vals r.finals = some st'

/-- The call statement of a call finishes with `Inv` of Core's state after the call, changes only
the slots it writes, no byte of the data block below its top outside the cells, and leaves result
words that agree with words that represent the result, when the statement answers the call as
`StmtAnswers` says. -/
theorem call_step {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st st' : State}
    {fst : Flat.State width.bits} {sig : Sig} {conv : Convention} {vals : List Val} {hw ws : List Nat}
    (start : CallStart run scope alloc st fst sig conv vals hw ws) {callee : Callee} {r : CallResult}
    (core : CoreCall run.core callee sig st vals r st') {stmt : Flat.Stmt} {dsts : List Nat}
    (dstsOk : dsts.Nodup ∧ ∀ d ∈ dsts, alloc.nextSlot ≤ d) (bounded : ∀ w ∈ hw ++ ws, w < 2 ^ width.bits)
    (answers : ∀ passed, CallInput run sig conv passed (hw ++ ws) fst.mem →
      run.core.call callee sig passed fst.world = some r →
        StmtAnswers run sig conv passed (hw ++ ws) stmt dsts fst r) (k : Nat) :
    ∃ fst', Reaches run.flat stmt fst fst' ∧
      Inv run scope alloc { st' with world := r.world, steps := k } fst' ∧
      (∀ n, n ∉ dsts → fst'.frame.slots n = fst.frame.slots n) ∧
      fst'.frame.dataAddr = fst.frame.dataAddr ∧ fst'.cost = fst.cost ∧
      (∀ a, run.dataAddr ≤ a → a < run.dataAddr + alloc.dataTop →
        (∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.contains a = false) →
        fst'.mem.bytes a = fst.mem.bytes a) ∧
      ∃ outs : List (Word width.bits), resultRepresents width conv.result sig.result r.result
        (hw ++ ws) (outs.map (·.toNat)) fst'.mem = true ∧
        CutTo width sig ((dsts.map fst'.frame.slots).take conv.resultWords) outs := by
  obtain ⟨inv, fits, convOk, argsHold, hiddenW, hiddenFresh, sound⟩ := start
  obtain ⟨⟨passed, passOk, answer⟩, back⟩ := core
  obtain ⟨passed', passOk', view⟩ := callView_holds inv convOk argsHold hiddenW sound
  rw [passOk] at passOk'; cases passOk'
  have input : CallInput run sig conv passed (hw ++ ws) fst.mem :=
    { convOk, bounded, view := by rw [view]
      free := fun a h => by
        simp only [calleeFree, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
          decide_eq_true_eq] at h
        rw [inv.regions, List.any_cons, inv.runOk.free a h.1]
        obtain ⟨-, out⟩ := h
        simp only [frameRegion, Region.contains, Bool.or_false, Bool.and_eq_false_iff]
        by_cases lo : run.dataAddr ≤ a
        · exact .inr (out lo)
        · exact .inl (by simp [lo]) }
  rw [← inv.world] at answer
  -- the call statement sets the result slots, memory and events to the callee's
  obtain ⟨raw, out, reach, rawLen, ⟨rep, rawMem, rawWorld, cut⟩⟩ := answers passed input answer
  rw [view] at rep
  obtain ⟨nodup, dstsAbove⟩ := dstsOk
  let fst' : Flat.State width.bits :=
    { fst with frame := (fst.frame.setAll dsts raw.results), mem := raw.mem, world := raw.world }
  -- the callee changes no byte outside the free stack and the exclusive spans
  obtain ⟨regions, untouched⟩ := rep.untouched
  have argsOk : ArgsOk width (homeIn run scope) sig.params vals := by
    simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at convOk
    obtain ⟨params, paramsOk, _, -, rfl⟩ := convOk
    exact ⟨_, _, _, paramsOk, argsHold⟩
  have key : ∀ a, calleeFree run a = false →
      (∀ S ∈ argSpans width (homeIn run scope) sig.params vals, S.exclusive = true →
        S.contains a = false) →
      (∀ S ∈ (hiddenSpan conv (hw ++ ws)).toList, S.contains a = false) →
      out.mem.bytes a = fst.mem.bytes a := fun a free args hid =>
    untouched a free fun S mem ex => (List.mem_append.1 mem).elim (args S · ex) (hid S ·)
  have argCell : ∀ S ∈ argSpans width (homeIn run scope) sig.params vals, ∀ a,
      S.contains a = true → ∃ c ∈ cellsOf run scope, ∃ cs, c.span width = some cs ∧
        cs.contains a = true := fun S mem a h => by
    rw [argSpans_filterMap] at mem
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 mem
    have pos : 0 < S.len := by simp [Span.contains] at h; omega
    obtain ⟨c, hc, cs, hcs, lo, hi⟩ := (spanIn_cell inv hp).2 pos
    exact ⟨c, hc, cs, hcs, by simp [Span.contains] at h ⊢; omega⟩
  have hidFree : ∀ S ∈ (hiddenSpan conv (hw ++ ws)).toList, ∀ a, S.contains a = true →
      run.free a = true := fun S mem a h => by
    obtain ⟨lo, hi⟩ := hiddenFresh S mem a h
    exact inv.runOk.block a (by omega) hi
  have hidCell : ∀ S ∈ (hiddenSpan conv (hw ++ ws)).toList, ∀ a, S.contains a = true →
      ∀ c ∈ cellsOf run scope, ∀ cs, c.span width = some cs → cs.contains a = false := by
    intro S mem a h c hc cs hcs
    unfold HiddenWords at hiddenW
    revert mem
    unfold hiddenSpan
    split
    · next bytes addr rest eq₁ eq₂ =>
      rw [eq₁] at hiddenW
      obtain ⟨hh, rfl, -, -, apart⟩ := hiddenW
      simp only [List.singleton_append, List.cons.injEq] at eq₂
      obtain ⟨rfl, -⟩ := eq₂
      intro mem; simp at mem; subst mem
      have := apart c hc cs hcs
      simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.and_eq_true] at this h
      rw [Bool.eq_false_iff]; intro hcon
      simp [Span.contains] at hcon
      omega
    · simp
  -- the final values written back keep `Inv`, and so does the callee's memory
  have finals := rep.finals
  have invBack := writeBack_inv sig.params vals r.finals inv argsOk finals back
  have notDst : ∀ n, n < alloc.nextSlot → n ∉ dsts := fun n lt h => by
    have := dstsAbove n h; omega
  have world : fst'.world = r.world := rawWorld.trans rep.world
  have invAfter := Inv.afterCall (G := fst') (k := k) invBack
    (fun n lt => setAll_slots _ _ _ n (notDst n lt)) (by simp [fst'])
    (by simp only [fst', rawMem, regions, (copyBack_bytes _ _ _).1])
    (fun a cond => by
      simp only [fst', rawMem]
      rw [(copyBack_bytes _ _ _).2]
      split
      · rfl
      · next notArg =>
        refine key a ?_ (fun S mem ex => ?_) (fun S mem => ?_)
        · rcases cond with free | ⟨c, hc, cs, hcs, ha⟩
          · simp [calleeFree, free]
          · exact inv.cell_notFree fits hc hcs ha
        · cases h : S.contains a
          · rfl
          · exact absurd ⟨S, mem, ex, h⟩ notArg
        · cases h : S.contains a
          · rfl
          · rcases cond with free | ⟨c, hc, cs, hcs, ha⟩
            · simp [hidFree S mem a h] at free
            · simp [hidCell S mem a h c hc cs hcs] at ha)
  rw [world] at invAfter
  refine ⟨fst', reach, invAfter, fun n h => setAll_slots _ _ _ n h, by simp [fst'], rfl,
    fun a lo hi cells => ?_, out.results, by simpa only [fst', rawMem] using rep.result, ?_⟩
  · -- a byte of the data block below its top that lies in no cell is the caller's
    rw [show fst'.mem = out.mem from rawMem]
    refine key a ?_ (fun S mem ex => ?_) (fun S mem => ?_)
    · have := inv.allocated.top
      simp [calleeFree]; omega
    · cases h : S.contains a
      · rfl
      · obtain ⟨c, hc, cs, hcs, ha⟩ := argCell S mem a h
        simp [cells c hc cs hcs] at ha
    · cases h : S.contains a
      · rfl
      · have := (hiddenFresh S mem a h).1; omega
  · -- the result slots hold the callee's result words
    have slotsEq : dsts.map fst'.frame.slots = raw.results := by
      apply List.ext_getElem?
      intro i
      cases hd : dsts[i]? with
      | none =>
        have : dsts.length ≤ i := List.getElem?_eq_none_iff.1 hd
        simp [hd, List.getElem?_eq_none_iff.2 (show raw.results.length ≤ i by omega)]
      | some d =>
        obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 hd
        have hr := List.getElem?_eq_getElem (show i < raw.results.length by omega)
        simp only [List.getElem?_map, hd, Option.map_some, hr, Option.some.injEq]
        exact setAll_slots_at _ _ _ i d _ nodup hd hr
    rw [slotsEq]; exact cut

/-- Result slots that agree with represented result words leave the result's bytes as
`ResultSlots` says. -/
theorem resultSlots_of {width : Width} {sig : Sig} {fst : Flat.State width.bits} {dsts : List Nat}
    {outs : List (Word width.bits)} {count size : Nat} {v : Val} {words : List Nat} {mem : Memory}
    {bytes : List UInt8}
    (rep : resultRepresents width (.words count size) sig.result v words (outs.map (·.toNat)) mem =
      true) (enc : sig.result.encode width v = some bytes)
    (cut : CutTo width sig (dsts.map fst.frame.slots) outs) : ResultSlots fst dsts bytes := by
  intro k d hd
  simp only [resultRepresents, enc, beq_iff_eq] at rep
  have blen := (Layout.roundTrip width _ _ _ enc).1
  have hx : (dsts.map fst.frame.slots)[k]? = some (fst.frame.slots d) := by simp [hd]
  have lt : k < outs.length := by
    have := (List.getElem?_eq_some_iff.1 hx).1; rw [← cut.1]; exact this
  have hy := List.getElem?_eq_getElem lt
  rw [blen, cut.2 k _ _ hx hy]
  have wlen : (Layout.window bytes (8 * k) 8).length = min 8 (sig.result.size width - 8 * k) := by
    simp [Layout.window, blen]
  have wlt := bytesToNat_lt (Layout.window bytes (8 * k) 8)
  rw [wlen, show (256 : Nat) ^ min 8 (sig.result.size width - 8 * k) =
    2 ^ (8 * min 8 (sig.result.size width - 8 * k)) by rw [Nat.pow_mul]] at wlt
  have := congrArg (·[k]?) rep
  simp only [List.getElem?_map, hy, Option.map_some, resultWords] at this
  generalize hk : (List.range _)[k]? = o at this
  cases o with
  | none => simp at this
  | some j =>
  obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.1 hk
  simp only [List.getElem_range] at hj
  subst hj
  simp only [Option.map_some, Option.some.injEq] at this
  rw [this, Nat.mod_eq_of_lt wlt]

/-! ## The whole call -/

/-- The checker gives a call its signature's result type, and its arguments the parameters'. -/
theorem typed_call {ctx : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {ty : Option Ty} (h : Check.typeOf ctx (.call callee sig args) = .ok ty) :
    ty = some sig.result ∧ Check.checkArgs ctx sig.params args = .ok () := by
  simp only [Check.typeOf] at h
  split at h <;> simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
    reduceCtorEq] at h
  (repeat' split at h) <;> simp_all [pure, Except.pure]

/-- The statement of a system call passes its number and the argument words and writes the one
result slot, or a fresh slot when the result has no word. -/
theorem callStmtOf_syscall {scope : Scope} {number : Nat} {hidden words : List Flat.Operand}
    {dsts : List Nat} {a a' : Alloc} {stmt : Flat.Stmt}
    (h : callStmtOf scope (.syscall number) hidden words dsts a = .ok (stmt, a')) :
    number < 2 ^ scope.width.bits ∧ dsts.length ≤ 1 ∧
      stmt = .syscall (.imm number :: words) (dsts.headD a.nextSlot) := by
  simp only [callStmtOf] at h
  split at h
  · simp [M.bind_ok] at h
  · refine ⟨by omega, ?_⟩
    rcases dsts with _ | ⟨d, _ | ⟨e, rest⟩⟩ <;>
      simp_all [M.bind_ok, freshSlot, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, Except.pure, StateT.pure]
    all_goals obtain ⟨_, ⟨rfl, -⟩, rfl⟩ := h; rfl

/-- A call simulates, of a Millipede function, a C function or a system call. -/
theorem call_sim (width : Width) (callee : Callee) (sig : Sig) (args : List Atom) :
    ExpSim width (.call callee sig args) := by
  intro run low chk target st fst out before eval
  obtain ⟨tyEq, checked⟩ := typed_call before.typed
  have bits := before.inv.runOk.bits
  have scopeWidth := before.inv.scopeWidth
  -- the code: the arguments' words, the hidden pointer, the call, and the result
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok, M.pure_ok] at lowered
  obtain ⟨callCode, a₁, callOk, codeEq, rfl⟩ := lowered
  simp only [lowerCall, scopeWidth] at callOk
  cases convOk : Convention.ofSig width sig with
  | error e => simp [convOk, M.bind_ok] at callOk
  | ok conv =>
  simp only [convOk, M.bind_ok, M.pure_ok] at callOk
  obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨argCode, words⟩, a₃, argsOk, hidden, a₄, hidOk, dsts, a₅, dstsM,
    callStmt, a₆, stmtOk, resultCode, a₇, resOk, callEq, rfl⟩ := callOk
  obtain ⟨dstsEq, rfl⟩ := freshSlots_ok _ dstsM
  simp only [List.length_range] at dstsEq
  -- Core's call
  simp only [Exp.eval] at eval
  rw [before.inv.runOk.coreWidth] at eval
  cases hvals : args.mapM (Atom.eval width st.cells) with
  | none => simp [hvals] at eval
  | some vals =>
  cases hpass : st.passArgs sig.params vals with
  | none => simp [hvals, hpass] at eval
  | some passed =>
  cases hr : run.core.call callee sig passed st.world with
  | none => simp [hvals, hpass, hr] at eval
  | some r =>
  cases hback : st.writeBack sig.params vals r.finals with
  | none => simp [hvals, hpass, hr, hback] at eval
  | some st' =>
  simp only [hvals, hpass, hr, hback, Option.map_some, Option.some.injEq] at eval
  subst eval
  have sound := (before.sound _ (visits_self run.core _ st)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hvals] at sound
  -- the allocation grows from part to part, inside the data block
  have growsArgs := grows_argsWords _ _ _ _ _ _ argsOk
  have growsHid := (by grows : Grows (hiddenOf low.scope sig conv.result low.dest)) _ _ _ hidOk
  have growsStmt := (by grows : Grows (callStmtOf low.scope callee hidden.words words dsts))
    _ _ _ stmtOk
  have growsRes := growsStmt.trans
    ((by grows : Grows (resultCodeOf width sig.result conv.result dsts hidden.dest)) _ _ _ resOk)
  have fitsAll := before.fits
  have paramsOk : paramClasses width 0 sig.params = .ok conv.params := by
    simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at convOk
    obtain ⟨_, h, _, -, rfl⟩ := convOk; exact h
  have clsOk : ResultClass.ofTy width sig.result = .ok conv.result := by
    simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at convOk
    obtain ⟨_, -, _, h, rfl⟩ := convOk; exact h
  have start := before.start tyEq
  -- the arguments' words, then the hidden pointer's
  obtain ⟨fst₁, reach₁, fresh₁, below₁, holds₁⟩ := argsWords_holds
    ⟨start.inv, ⟨chk.ctx, before.agrees, checked⟩, ⟨0, paramsOk⟩, hvals⟩ argsOk
  have inv₁ := (fresh₁.inv start.inv).realloc (start.inv.allocated.grow growsArgs)
  obtain ⟨fst₂, reach₂, fresh₂, belowH, hiddenW, hiddenAfter⟩ := hiddenOf_ready inv₁ clsOk hidOk
    (by have := growsRes.size; simp at this; omega)
  have inv₂ : Inv run low.scope a₃ st fst₂ := { fresh₂.inv inv₁ with }
  have wordsKept := fresh₂.operands below₁
  have args₂ : ArgsHold width (homeIn run low.scope) conv.params sig.params vals
      (words.map fun op => (op.eval fst₂.frame).toNat) := by
    have := congrArg (List.map BitVec.toNat) wordsKept
    simp only [List.map_map] at this
    rw [show (fun op : Flat.Operand => (op.eval fst₂.frame).toNat) =
      BitVec.toNat ∘ (·.eval fst₂.frame) from rfl, this]; exact holds₁
  have topFit : a₄.dataTop ≤ run.dataBytes := by
    have := growsHid.fit (growsArgs.fit before.inv.allocated.top)
    have := growsRes.size; simp at this; omega
  have hiddenFresh : ∀ S ∈ (hiddenSpan conv ((hidden.words.map fun op => (op.eval fst₂.frame).toNat)
      ++ words.map fun op => (op.eval fst₂.frame).toNat)).toList, ∀ a, S.contains a = true →
      run.dataAddr + a₃.dataTop ≤ a ∧ a < run.dataAddr + run.dataBytes := by
    intro S mem a h
    unfold HiddenAfter at hiddenAfter
    unfold hiddenSpan at mem
    split at mem
    · next bytes addr rest eq₁ eq₂ =>
      rw [eq₁] at hiddenAfter
      obtain ⟨-, t₀, mid, off, -, -, -, wordsEq, -, lo, hi, -⟩ := hiddenAfter
      rw [wordsEq, List.singleton_append, List.cons.injEq] at eq₂
      obtain ⟨rfl, -⟩ := eq₂
      simp only [Option.toList_some, List.mem_singleton] at mem; subst mem
      simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · simp at mem
  -- the slots the call statement writes, the result slots first, and its answer to the call
  obtain ⟨wdsts, wNodup, wFresh, wTake, stmtAnswers⟩ : ∃ wdsts : List Nat, wdsts.Nodup ∧
      (∀ d ∈ wdsts, a₄.nextSlot ≤ d) ∧ wdsts.take conv.resultWords = dsts ∧
      ∀ passed r, CallInput run sig conv passed ((hidden.words.map fun op => (op.eval fst₂.frame).toNat)
          ++ words.map fun op => (op.eval fst₂.frame).toNat) fst₂.mem →
        run.core.call callee sig passed fst₂.world = some r →
        StmtAnswers run sig conv passed ((hidden.words.map fun op => (op.eval fst₂.frame).toNat)
          ++ words.map fun op => (op.eval fst₂.frame).toNat) callStmt wdsts fst₂ r := by
    have opsBV : ∀ ops : List Flat.Operand, (ops.map fun op => (op.eval fst₂.frame).toNat).map
        (BitVec.ofNat width.bits) = ops.map (·.eval fst₂.frame) := fun ops => by simp
    cases callee with
    | syscall number =>
      -- one word of a system call's result goes to the result slot, or to a fresh slot
      obtain ⟨fitsN, short, rfl⟩ := callStmtOf_syscall stmtOk
      have count : conv.resultWords ≤ 1 := by simpa [dstsEq] using short
      have first : dsts.head?.getD (a₄.nextSlot + conv.resultWords) = a₄.nextSlot := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 count with h | h <;> simp [dstsEq, h]
      refine ⟨[a₄.nextSlot], by simp, by simp, by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 count with h | h <;> simp [dstsEq, h],
        fun passed r input core => ?_⟩
      -- a system call's result has no hidden pointer
      have noHidden : hidden.words = [] := by
        obtain ⟨-, resultCls⟩ := syscall_result bits core convOk
        unfold HiddenAfter at hiddenAfter
        split at hiddenAfter
        · rcases resultCls with ⟨h, -⟩ | ⟨_, -, h, -⟩ <;> simp_all
        · rw [hiddenAfter.1]
      simp only [noHidden, List.map_nil, List.nil_append] at input ⊢
      obtain ⟨raw, out, perform, rawLen, answers⟩ := syscall_perform before.callees
        ⟨input, ⟨_, _, args₂⟩, core, by rwa [scopeWidth] at fitsN, before.inv.runOk.coreWidth,
          bits⟩
      rw [opsBV] at perform
      have imm : (Flat.Operand.imm number).eval fst₂.frame = BitVec.ofNat width.bits number := rfl
      exact ⟨raw, out, ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, imm, perform,
        rawLen, first]⟩, by simp [rawLen], answers⟩
    | fn sym | externC sym =>
      obtain ⟨rfl, -⟩ := M.pure_ok.1 stmtOk
      refine ⟨dsts, by
          rw [dstsEq]; exact List.Pairwise.map _ (fun a b h e => h (by omega)) List.nodup_range,
        fun d h => by rw [dstsEq] at h; simp at h; omega,
        List.take_of_length_le (by rw [dstsEq]; simp),
        fun passed r input core => ?_⟩
      obtain ⟨raw, out, env, rawLen, answers⟩ :=
        callee_outcome before.callees (sym := sym) (by simp) input core bits
      have len : raw.results.length = dsts.length := by rw [rawLen, dstsEq]; simp
      simp only [List.map_append, opsBV] at env
      exact ⟨raw, out, ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.finishCall, env, len]⟩, len,
        answers⟩
  obtain ⟨fst₃, reach₃, inv₃, slots₃, data₃, cost₃, bytes₃, outs, resRep, cut⟩ := call_step
    ⟨inv₂, by have := growsRes.size; have := growsHid.size; simp at *; omega, convOk, args₂,
      hiddenW, hiddenFresh, sound.2⟩ ⟨⟨passed, hpass, hr⟩, hback⟩
    ⟨wNodup, fun d h => by have := wFresh d h; have := growsHid.slots; omega⟩
    (fun w h => by
      rw [← List.map_append] at h; obtain ⟨op, -, rfl⟩ := List.mem_map.1 h
      exact (op.eval fst₂.frame).isLt)
    (fun passed => stmtAnswers passed r) (st.steps + 1)
  rw [← List.map_take, wTake] at cut
  -- what the code up to the call keeps, and the destination after it
  have dstsAbove : ∀ n, n < a₃.nextSlot → n ∉ wdsts := fun n lt h => by
    have := wFresh n h; have := growsHid.slots; omega
  have keepsT : Keeps run low.scope low.before none .none { fst with cost := fst.cost + 1 } fst₃ :=
    ⟨fun n lt _ _ => by
      rw [slots₃ n (dstsAbove n (Nat.lt_of_lt_of_le lt growsArgs.slots)),
        fresh₂.slots n (Nat.lt_of_lt_of_le lt growsArgs.slots), fresh₁.slots n lt],
     fun a lo hi cells _ => by
      rw [bytes₃ a lo (by have := growsArgs.top; omega) cells, fresh₂.mem, fresh₁.mem]⟩
  obtain ⟨destOk₃, destKept⟩ := start.dest.keep keepsT growsArgs
  have ready : StoreReady run low.scope a₃ { st' with world := r.world, steps := st.steps + 1 }
      fst₃ sig.result low.dest target :=
    ⟨inv₃, destOk₃, by have := growsRes.size; have := growsHid.size; simp at *; omega⟩
  have pre : Prefix run low.scope low.before a₃ (some sig.result) low.dest
      { fst with cost := fst.cost + 1 } fst₃ :=
    ⟨keepsT, growsArgs, start.inv.allocated, fun _ _ => destKept⟩
  -- the result goes to the destination
  obtain ⟨noRef, -⟩ := ofTy_ok clsOk
  obtain ⟨fst₄, reachR, stored, unit⟩ : ∃ fst₄, Reaches run.flat
      (seqs [maskOf width sig.result dsts, resultCode, hidden.copyOut]) fst₃ fst₄ ∧
      Stored (homeIn run low.scope) a₃ sig.result r.result fst₃ fst₄ low.dest ∧
      (sig.result = .unit → r.result = .unit) := by
    have unitOf : ∀ bytes, sig.result.encode width r.result = some bytes →
        sig.result = .unit → r.result = .unit := fun bytes enc h => by
      rw [h] at enc; cases hv : r.result <;> simp_all [Ty.encode]
    unfold HiddenAfter at hiddenAfter
    unfold resultRepresents at resRep
    split at hiddenAfter
    · -- a wider result is copied from the hidden buffer
      next bytes hcls =>
      rw [hcls] at resRep
      obtain ⟨hdest, t₀, mid, off, copyOk, t₀Below, midAbove, wordsEq, t₀At, lo, hi, size⟩ :=
        hiddenAfter
      rw [scopeWidth] at copyOk
      obtain ⟨-, shape⟩ := ofTy_ok clsOk
      rw [hcls] at shape
      have big : 16 < sig.result.size width := by
        have : width.bytes = 8 := by simp [Width.bytes, bits]
        rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, h⟩ <;> first | simp at h | omega
      -- nothing is masked or written before the copy out of the buffer
      have one : dsts = [a₄.nextSlot] := by
        rw [dstsEq]; simp [Convention.resultWords, hcls, ResultClass.wordCount]
      have noMask : maskOf width sig.result dsts = .skip := by
        rw [one]; cases hty : sig.result <;> simp [maskOf]
        rename_i s; rw [hty] at big; cases s <;> simp [Ty.size, Ty.shape, Scalar.bytes,
          Width.bytes, bits] at big
      rw [hcls, hdest] at resOk
      obtain ⟨rfl, -⟩ := M.pure_ok.1 (show resultCodeOf width sig.result (.hidden bytes) dsts .none _
        = _ from resOk)
      -- the buffer holds the result
      simp only [wordsEq, List.singleton_append] at resRep
      split at resRep
      · next bs addr rest enc eq =>
        simp only [List.cons.injEq] at eq
        obtain ⟨rfl, -⟩ := eq
        simp only [Bool.and_eq_true, beq_iff_eq] at resRep
        obtain ⟨-, read⟩ := resRep
        have blen := (Layout.roundTrip width _ _ _ enc).1
        have t₀Same : fst₃.frame.slots t₀ = fst₂.frame.slots t₀ :=
          slots₃ t₀ fun h => by
            have := wFresh t₀ h; have := (grows_copy _ _ _ _ _ _ _ copyOk).slots; omega
        have topFit₄ : a₄.dataTop ≤ run.dataBytes := topFit
        have blockEnd := inv₃.runOk.blockEnd
        obtain ⟨readable, -⟩ := frame_access inv₃.regions (mem := fst₃.mem)
          (addr := run.dataAddr + off) (len := bs.length) (by omega) (by omega)
        obtain ⟨fst₄, reach, stored⟩ := copy_stored (ctx := run.flat) (alloc := a₃) (mid := mid)
          (homeOf := homeIn run low.scope) (fst := fst₃) (src := .mem t₀ 0) (v := r.result)
          { bits, grows := midAbove
            holds := ⟨bs, by rw [Ty.encodeIn_eq width _ _ noRef]; exact enc,
              fun _ => by rw [t₀Same, t₀At]; omega, by rw [t₀Same, t₀At]; exact readable,
              by rw [t₀Same, t₀At]; exact read⟩
            srcBelow := by simp [srcSlots, t₀Below]
            destBelow := fun n h => Nat.lt_of_lt_of_le (ready.dest.reads n h) midAbove
            fits := ready.dest.fits
            room := fun b p h pos => by have r := ready; rw [h] at r; exact DestOk.room r pos
            pairApart := nofun
            memApart := fun a o b p hs hd => by
              cases hs
              have ready := ready
              rw [hd] at ready
              rw [t₀Same, t₀At]
              have pos : 0 < sig.result.size width := by omega
              have eff := effectiveAddr_of_fits pos ((DestOk.room ready pos).1)
              cases target with
              | fresh =>
                obtain ⟨lo', hi', -⟩ := (ready.dest.fresh rfl).2 _ rfl _ rfl pos
                simp only [eff] at lo' hi'
                omega
              | place path =>
                obtain ⟨_, home, at'⟩ := (ready.dest.place path rfl).1
                rw [← at' pos, eff] at home
                obtain ⟨j, ty₀, base, cell, lo', hi'⟩ := homeIn_within inv₃ home
                unfold HiddenWords at hiddenW
                rw [hcls] at hiddenW
                obtain ⟨h, hw, -, -, apart⟩ := hiddenW
                rw [wordsEq] at hw; cases hw
                have := apart _ (List.mem_of_getElem? cell) _ rfl
                simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq,
                  decide_eq_true_eq] at this lo' hi'
                omega } copyOk
        refine ⟨fst₄, ?_, stored, unitOf bs enc⟩
        rw [noMask]
        exact (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons reach)
      · simp at resRep
    · -- the result words go to the destination
      next hcls =>
      obtain ⟨rfl, rfl⟩ := hiddenAfter
      simp only at resOk ⊢
      have count : dsts.length = conv.resultWords := by rw [dstsEq]; simp
      cases hc : conv.result with
      | hidden bytes => exact absurd hc (hcls bytes)
      | none =>
        -- a result of no bytes: nothing is written
        rw [hc] at resRep
        simp only [Bool.and_eq_true, beq_iff_eq] at resRep
        obtain ⟨-, enc⟩ := resRep
        have empty : dsts = [] := by
          apply List.eq_nil_of_length_eq_zero; rw [count]; simp [Convention.resultWords, hc,
            ResultClass.wordCount]
        subst empty
        rw [hc] at resOk
        obtain ⟨rfl, -⟩ := M.pure_ok.1 (show resultCodeOf width sig.result .none [] low.dest _ = _
          from resOk)
        have noMask : maskOf width sig.result [] = .skip := by cases sig.result <;> rfl
        have reachS : Reaches run.flat (seqs [.skip, .skip, .skip]) fst₃ fst₃ :=
          (Reaches.skip _).seqs_cons ((Reaches.skip _).seqs_cons (Reaches.skip _))
        rw [noMask]
        refine ⟨fst₃, reachS, ?_, unitOf [] enc⟩
        have fits := ready.dest.fits
        cases hd : low.dest with
        | none => exact OnlyFresh.refl _ _
        | mem a o =>
          exact ⟨[], by rw [Ty.encodeIn_eq width _ _ noRef]; exact enc,
            by simpa [writeBytes_nil] using OnlyFresh.refl _ fst₃⟩
        | slot n =>
          rw [hd] at fits
          obtain ⟨-, shape⟩ := ofTy_ok clsOk
          rw [hc] at shape
          have zero : sig.result.size width = 0 := by
            rcases shape with ⟨-, zero⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact zero | simp at h
          cases hty : sig.result <;> simp [hty, destFits, Ty.isWord] at fits
          all_goals rw [hty] at zero
          · rename_i s; cases s <;> simp [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, bits] at zero
          · simp [hty, Lower.Ty.holdsRef] at noRef
        | pair n =>
          rw [hd] at fits
          cases hty : sig.result <;> simp [hty, destFits] at fits
          simp [hty, Lower.Ty.holdsRef] at noRef
      | words n size =>
        -- the result words are written as the result's bytes
        rw [hc] at resRep resOk
        simp only at resRep
        split at resRep
        · next bytes enc =>
          obtain ⟨fst₄, reach, stored⟩ := resultCode_stored ready (by rw [← hc]; exact clsOk) enc
            (resultSlots_of (size := size) (words := []) (mem := fst₃.mem)
              (by simpa [resultRepresents, enc] using resRep) enc cut)
            ⟨by rw [dstsEq]; simp [Convention.resultWords, hc, ResultClass.wordCount],
              by have := growsStmt.slots; simp [Convention.resultWords, hc, ResultClass.wordCount] at this ⊢; omega⟩
            resOk
          exact ⟨fst₄, Reaches.seqs_append (xs := [_, _]) (ys := [.skip]) reach (Reaches.skip _),
            stored, unitOf bytes enc⟩
        · simp at resRep
  have finish := (stored_finish ready stored unit).after pre
  have reach : Reaches run.flat callCode { fst with cost := fst.cost + 1 } fst₄ := by
    rw [← callEq]
    exact reach₁.seqs_cons (reach₂.seqs_cons (reach₃.seqs_cons reachR))
  rw [← codeEq, tyEq]
  exact finish_after_tick reach finish

end Millipede.Lower.Sim
