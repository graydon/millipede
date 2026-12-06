module

public import Millipede.Compile.LowerSimCallResult

/-!
# The simulation of a call

`call_sim` proves that a call of a Millipede function or a C function simulates. The code of
the arguments leaves words that represent the passed values, `callView_holds`; the callee is
reached only through what `Callees` says of it, `Realises` or `RealisesC`, which gives an outcome
that represents the Core call's; the final values are written back, `writeBack_inv`; and the
result words, or the hidden result buffer, are stored at the destination.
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

/-- Result words that agree with the words of a represented result on the bytes the result
carries, as a C function leaves them. Proof-only evidence. -/
def CutTo {bits : Nat} (width : Width) (sig : Sig) (raw out : List (Word bits)) : Prop :=
  raw.length = out.length ∧ ∀ k x y, raw[k]? = some x → out[k]? = some y →
    x.toNat % 2 ^ (8 * min 8 (sig.result.size width - 8 * k)) = y.toNat

/-- The result words of a represented result carry no bytes above the result's. -/
theorem represents_cut {width : Width} {free : Nat → Bool} {sig : Sig} {conv : Convention}
    {words : List Nat} {mem : Memory} {spans : List Span} {r : CallResult}
    {out : CallOutcome width.bits} (bits : width.bits = 64)
    (convOk : Convention.ofSig width sig = .ok conv)
    (rep : Represents width free sig conv words mem spans r out) : CutTo width sig out.results out.results := by
  refine ⟨rfl, fun k x y hx hy => ?_⟩
  rw [hx] at hy; cases hy
  simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at convOk
  obtain ⟨_, -, cls, clsOk, rfl⟩ := convOk
  have result := rep.result
  have xLt := x.isLt
  rw [show (2 : Nat) ^ width.bits = 2 ^ 64 by rw [bits]] at xLt
  obtain ⟨-, shape⟩ := ofTy_ok clsOk
  simp only [resultRepresents] at result
  split at result
  · simp at result; simp [result] at hx
  · split at result <;> try cases result
    next bytes enc =>
    have blen := (Layout.roundTrip width _ _ _ enc).1
    have := congrArg (·[k]?) (beq_iff_eq.1 result)
    simp only [List.getElem?_map, hx, Option.map_some, resultWords] at this
    generalize hk : (List.range _)[k]? = o at this
    cases o with
    | none => simp at this
    | some j =>
    obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.1 hk
    simp only [List.getElem_range] at hj
    subst hj
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this]
    have wlen : (Layout.window bytes (8 * k) 8).length = min 8 (sig.result.size width - 8 * k) := by
      simp [Layout.window, blen]
    have lt := bytesToNat_lt (Layout.window bytes (8 * k) 8)
    rw [wlen, show (256 : Nat) ^ min 8 (sig.result.size width - 8 * k) =
      2 ^ (8 * min 8 (sig.result.size width - 8 * k)) by rw [Nat.pow_mul]] at lt
    exact Nat.mod_eq_of_lt lt
  · split at result <;> simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at result
    have len := congrArg List.length result.1
    simp only [List.length_map, List.length_cons, List.length_nil] at len
    have : k = 0 := by have := (List.getElem?_eq_some_iff.1 hx).1; omega
    subst this
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, big⟩ <;> simp at h
    rw [show min 8 (sig.result.size width - 8 * 0) = 8 by
      have : width.bytes = 8 := by simp [Width.bytes, bits]
      omega]
    exact Nat.mod_eq_of_lt xLt

/-- What a call of a Millipede function or a C function needs of its input to reach the callee
through `Callees`: the words fit in a word and represent the passed values, and no region of
memory covers the callee's free stack. Proof-only evidence. -/
structure CallInput {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (mem : Memory) : Prop where
  /-- the convention is the signature's -/
  convOk : Convention.ofSig width sig = .ok conv
  /-- the words fit in a word -/
  bounded : ∀ w ∈ words, w < 2 ^ width.bits
  /-- the words represent the passed values -/
  view : (callView width sig conv passed words mem).represents = true
  /-- no region covers the callee's free stack -/
  free : ∀ a, calleeFree run a = true → (mem.regions.any fun region => region.contains a) = false

/-- A call of a Millipede function or a C function that the Core call answers gives back, through
`Callees` alone, an outcome whose words agree with those of an outcome that represents the Core
call's on the bytes the result carries. -/
theorem callee_outcome {width : Width} {run : Run width} {callee : Callee} {sig : Sig}
    {args : List Atom} (callees : Callees run (.call callee sig args)) {sym : String}
    (hsym : callee = .fn sym ∨ callee = .externC sym) {conv : Convention} {passed : List Val}
    {world : World} {r : CallResult} {words : List Nat} {mem : Memory}
    (input : CallInput run sig conv passed words mem)
    (core : run.core.call callee sig passed world = some r) (bits : width.bits = 64) :
    ∃ raw out, run.flat.env sym world (words.map (BitVec.ofNat width.bits)) mem = some raw ∧
      Represents width (calleeFree run) sig conv words mem
        (callView width sig conv passed words mem).spans r out ∧
      raw.mem = out.mem ∧ raw.world = out.world ∧ CutTo width sig raw.results out.results := by
  obtain ⟨convOk, bounded, view, free⟩ := input
  rcases hsym with rfl | rfl
  · obtain ⟨out, env, rep⟩ := callees.fns sym sig (by simp [callSites]) conv convOk passed world r
      words mem bounded view free core
    exact ⟨out, out, env, rep, rfl, rfl, represents_cut bits convOk rep⟩
  · obtain ⟨out, ⟨raw, env, rfl⟩, rep⟩ := callees.externs sym sig (by simp [externSites]) conv
      convOk passed world r words mem bounded view free core
    refine ⟨raw, _, env, rep, rfl, rfl, by simp [cutResults], fun k x y hx hy => ?_⟩
    simp only [cutResults, List.getElem?_mapIdx, hx, Option.map_some, Option.some.injEq] at hy
    subst hy
    rw [BitVec.toNat_ofNat]
    exact Eq.symm <| Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide)
        (show 8 * min 8 (sig.result.size width - 8 * k) ≤ width.bits by rw [bits]; omega)))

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

/-- A callee's final values are read from the spans of the arguments alone, whatever spans follow
them. -/
theorem finalsRepresent_append {width : Width} {homeOf : Path → Option PathHome} {M : Memory}
    (extra : List Span) : ∀ (tys : List Ty) (vals finals : List Val),
      ArgsOk width homeOf tys vals →
      finalsRepresent width M tys (argSpans width homeOf tys vals ++ extra) finals =
        finalsRepresent width M tys (argSpans width homeOf tys vals) finals
  | [], _, finals, _ => by cases finals <;> simp [finalsRepresent]
  | ty :: tys, v :: vs, finals, ⟨_, ws, i, classes, holds⟩ => by
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at classes
    obtain ⟨c, classOk, cs, csOk, rfl⟩ := classes
    obtain ⟨here, rest⟩ := holds
    have restOk : ArgsOk width homeOf tys vs := ⟨_, _, _, csOk, rest⟩
    have ih := finalsRepresent_append (width := width) (homeOf := homeOf) (M := M) extra tys vs
    cases ty with
    | ref ex t =>
      simp only [ParamClass.ofTy] at classOk
      split at classOk <;> cases classOk
      cases v <;> simp only [ArgHolds] at here
      rename_i path
      obtain ⟨home, hh, hty, w, -⟩ := here
      have span : argSpan width homeOf (.ref ex t) (.ref path) =
          some ⟨home.addr % 2 ^ width.bits, t.size width, ex⟩ := by
        simp [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, runIn, hty]
        cases ex <;> simp_all
      simp only [argSpans, span, Option.toList_some, List.cons_append,
        finalsRepresent]
      cases ex <;> cases finals <;> simp [ih _ restOk]
    | slice ex elem =>
      simp only [ParamClass.ofTy] at classOk
      split at classOk <;> cases classOk
      cases v <;> simp only [ArgHolds] at here
      rename_i array start len
      obtain ⟨home, count, hh, hty, fit, w, -, -⟩ := here
      have span : argSpan width homeOf (.slice ex elem) (.slice array start len) =
          some ⟨(home.addr + start * elem.size width) % 2 ^ width.bits, len * elem.size width,
            ex⟩ := by
        simp [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, runIn, hty,
          fit]
        cases ex <;> simp_all
      simp only [argSpans, span, Option.toList_some, List.cons_append,
        finalsRepresent]
      cases ex
      · simp [ih _ restOk]
      · rcases finals with _ | ⟨_ | _ | _ | _ | _ | _, finals⟩ <;> simp [ih _ restOk]
    | _ =>
      simp only [argSpans, argSpan, Ty.isByRef, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
        List.nil_append, finalsRepresent]
      exact ih _ restOk
  | _ :: _, [], _, ⟨_, _, _, _, holds⟩ => by simp [ArgsHold] at holds

end Millipede.Lower.Sim
